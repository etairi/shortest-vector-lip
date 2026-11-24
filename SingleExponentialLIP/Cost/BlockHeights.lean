import SingleExponentialLIP.Cost.ExecTree
import SingleExponentialLIP.Cost.ChainHeights

/-!
# Heights between lattice calls (Lemma 20) and across blocks (Theorem 3)

Lemma 20 of *Lattice Isomorphism in Single-Exponential Time via the Geometry of Shortest Vectors*
(*Heights between lattice calls*): "Suppose the rank-`D` input Grams of a lattice call have entry
height at most `H`. Every lattice restart within this block has Gram height at most
`2^{O(D)} (H + 1)`. All its finite comparisons receive data of total bit length at most
`2^{O(D)} (H + 1)`". This module proves the analogue for the executed Level-F recursion
`latticeF`/`shellF` (`Algorithm/RecursionF.lean`), where all data are ambient coordinates
(`Vec n`, metric the input Gram `G`), with explicit constants, and composes the blocks along the
recursion as in the proof of Theorem 3. Heights are of values (`ht` of reduced rationals), so a
datum equal to a canonical expression inherits its bound however it was computed.

## Inventory (item 1)

`htVec` (a point), `htPts` (a point list: configuration or basis), `htMat` (a rational matrix,
e.g. a Gram matrix), `htIntMat` (an integer matrix: a generator), `htCoset` (a compact coset:
reference basis `src`, representative images `rep`, generators `gens`), `htCall` (a lattice call
`(G, B)`), each with its `_le_iff` characterization. Squared radii are rationals (`ht`).

## Finite descendants (item 2)

* Span invariance: `projF_eq_of_span_rat_eq` (the exact projection depends only on the rational
  span), `ht_mem_basisF_le` and `length_basisF_le_finrank` (`basisF` is a short spanning list).
* **The nested projection identity** (proof of Lemma 20: "for `G ⊆ F`, the center of `G − o_F`
  equals `o_G − o_F`"): `center_image_sub_center` (Layer 2), `centerF_map_sub_centerF`,
  `centeredF_map_sub_centerF`, `centeredF_filter_centeredF` (Level F).
* `IsBlockPts HO VO G B X`: `X` is a chain shell `X(K_i)` of the lattice call on `B` or a centered
  sublist `T − o_T` of one. Closed under the centered fibers (Step 4) and levels (Step 5)
  (`IsBlockPts.centeredF_fiberF`, `IsBlockPts.centeredF_levelF`), whatever the depth of the finite
  recursion; size `≤ 2 (2^D − 1)` (`IsBlockPts.length_le`), dimension `≤ D`
  (`IsBlockPts.finrank_le`); centers through at most `D` differences (`ht_centerF_sublist_le`,
  Eq. (38)); points of height `≤ blockPtHt n D H ≤ 34000 n¹² D¹¹ (H + 1)` (`IsBlockPts.ht_le`,
  `blockPtHt_le`), radii `IsBlockPts.ht_headRho2F_le`.
* `BlockFinite PF HO VO SO G G' B B'`: the finite calls executed in the block of `L(ℤB, ℤB')`, at
  the call sites of the recursion (`latticeStepCallsF`; Step 4 fibers `step4CallsF`; Step 5 levels
  `step5LevelTriplesF`), for any solvers (an over-approximation of the executed calls).
  **`BlockFinite.ht_le`**: `D = |B|`, at most `2 (2^{|B|} − 1)` points per side, point entries of
  height `≤ blockPtHt n |B| H` (resp. `blockPtHt n' |B'| H'`), radii of height
  `≤ n² (3 blockPtHt n |B| H + 1) + 2`; `BlockFinite.shellCallInv` (the standing hypotheses).
* Generators of returned cosets (Lemma 8, Eq. (20)): `ht_entry_le_of_mem_group` bounds every
  element of the group of a valid coset in terms of its reference basis only.

## Lattice restarts (item 3)

* The cut of Step 2 through [FSG23] (`ShrunkSubspaceOracle.den`, `symm`, `idem`): projector
  entries in `[-1, 1]` (`abs_apply_le_one_of_symm_idem`), solved coordinates (`ht_coordsF_le`),
  integer inclusion matrices (`natAbs_inclInt_le`, `natAbs_dichotomyMatrices_le`), projector heights
  (`ht_run_dichotomyMatrices_le`), outputs (`ht_mem_dichotomyF_le`), cut basis
  (`ht_mem_starCutF_le`: `cutHt c A D h`, `A` the number of points).
* Restart bases of a configuration: `ht_mem_sectionBasis_restart_le`,
  `ht_mem_projBasis_restart_le` (Step 3), `ht_mem_labelBasis_le` (Step 4), `ht_mem_starBasis_le`
  (Step 5, span invariance of the projection away from the stars).
* `BlockRestart PF MO HO VO SO G G' B B'`: the lattice restarts of the block (Step 3 section and
  projection lattices, Step 4 label lattices, Step 5 star lattices at `step5TuplesF`).
  **`BlockRestart.ht_le`** (with a Hermite normal form oracle `N`): entries of the restart bases of
  height `≤ restartHt c n |B| H` (resp. `n'`, `B'`, `H'`), independence, `|B| = |B'| ≥ 1`.
  **`BlockRestart.ht_gramOf_le`**: Gram entries of height `≤ n² (3 restartHt c n |B| H + 1) + 2`.
  **`BlockRestart.three_mul_length_le`**: `3 |C| ≤ 2 |B|` (Eq. (18)).
* Closed form: **`restartHt_le_pow`**: `restartHt c n D H ≤ 2^54 t⁸² (H + 1)` for
  `n, D, 2^D, c + 1 ≤ t`, e.g. `t = n 2^D (c + 1)`: the per-block growth factor is
  `2^54 (n (c + 1))⁸² 2^{82 D}` (`finiteHt_le_pow` for the finite data).

## Across blocks (item 4)

* `ExecLattice … B₀ B₀' k C C'`: the lattice calls of the executed recursion from the root call,
  at block depth `k`.
* **`ExecLattice.ht_le`**: independence, `3^k |C| ≤ 2^k |B₀|`, and for some `S` with
  `S + 3 |C| ≤ 3 |B₀|`, entries of height `h` with
  `h + 1 ≤ blockFactor c n n'^k 2^{82 S} (b₀ + 1)`, `blockFactor c n n' = 2^55 ((n + n')(c + 1))⁸²`.
* **`ExecLattice.depth_le`** (`k ≤ 2 ⌊log₂ |B₀|⌋ + 2`), **`ExecLattice.ht_le_uniform`**
  (`h + 1 ≤ blockFactor c n n'^{2 ⌊log₂ |B₀|⌋ + 2} 2^{246 |B₀|} (b₀ + 1)`),
  **`ExecLattice.finite_ht_le`** (finite calls, exponent `2 ⌊log₂ |B₀|⌋ + 3`), and
  **`lipF_execLattice_ht_le`** (the recursion of `lipF`, `|B₀| = n`): a bound of the form
  `(c₁ n^{c₂})^{c₃ log₂ (n + 2)} 2^{c₄ n} (b₀ + 1)`.

## Notes

* **The per-block factor is `2^{O(D)} poly(n)`, not `poly(n, D)`.** The cut basis of Steps 3–4 is
  bounded through [FSG23]'s denominator bound, whose exponent is `(N + m + 1)^5 log(M N)` with
  `N = m = dim V · Σ dim U_z ≤ D² A`, `A = |X| ≤ 2 (2^D − 1)`; the integral bases `spanBasis` of
  `ℤX` and of the labels are bounded through their `A` generators. Both are polynomial in `A`, so
  in `2^D`, as in the paper's Lemma 20 (`(DA)^{O(1)} (H + 1)`, `2^{O(D)} (H + 1)`). The composition
  still gives `2^{O(n)} (b + 1)` because the block ranks satisfy `Σ D_i ≤ 3 n` (`S` above), and the
  polynomial factors occur over `O(log n)` blocks. (`docs/PLAN.md`'s Theorem 3 note, "height
  growth per lattice block is `poly(n, D) · (H + 1)`", holds for the chain and the finite
  descendants, `blockPtHt_le`, but not for the restarts of Steps 3–4.)
* Heights of `spanBasis` need a Hermite normal form oracle (`HO = N.toHermiteOracle`), as in
  `Cost/ChainHeights.lean`; the shells and the finite descendants do not.
* `BlockFinite` and `BlockRestart` quantify over the solvers, so they contain the executed calls
  of `latticeF`/`shellF` at every fuel (the solvers there are `shellF`, `latticeF` one level down);
  the call-site expressions are those of `execShellNode`.
* Not treated: the representative images `rep` and the reference bases `src` of the cosets returned
  by each step (the step-by-step identification `src = spanBasis H X`), and generator counts
  (available for merges and point filters: `length_gens_mergeWith_le_log`,
  `length_pointFilterF_le`).
-/

namespace SingleExponentialLIP

open scoped RealInnerProductSpace Matrix
open Algorithm Submodule Cslib.LinearAlgebra

/-! ### Inventory: height measures -/

section Measures

variable {n n' : ℕ}

/-- The height of a coordinate vector: the largest height of its entries (`0` for `n = 0`). -/
def htVec (x : Vec n) : ℕ := Finset.univ.sup fun k => ht (x k)

theorem htVec_le_iff {x : Vec n} {h : ℕ} : htVec x ≤ h ↔ ∀ k, ht (x k) ≤ h := by
  simp only [htVec, Finset.sup_le_iff, Finset.mem_univ, true_implies]

theorem ht_le_htVec (x : Vec n) (k : Fin n) : ht (x k) ≤ htVec x :=
  htVec_le_iff.1 le_rfl k

/-- The height of a list of points (a configuration or a lattice basis): the largest height of an
entry. -/
def htPts (X : List (Vec n)) : ℕ := (X.map htVec).foldr max 0

theorem htPts_le_iff {X : List (Vec n)} {h : ℕ} : htPts X ≤ h ↔ ∀ x ∈ X, ∀ k, ht (x k) ≤ h := by
  induction X with
  | nil => simp [htPts]
  | cons x X ih =>
    simp only [htPts, List.map_cons, List.foldr_cons, max_le_iff, List.mem_cons, forall_eq_or_imp]
    rw [← htVec_le_iff]
    exact and_congr Iff.rfl ih

/-- The height of a rational matrix (a Gram matrix): the largest height of an entry. -/
def htMat {m k : ℕ} (M : Matrix (Fin m) (Fin k) ℚ) : ℕ :=
  Finset.univ.sup fun p : Fin m × Fin k => ht (M p.1 p.2)

theorem htMat_le_iff {m k : ℕ} {M : Matrix (Fin m) (Fin k) ℚ} {h : ℕ} :
    htMat M ≤ h ↔ ∀ i j, ht (M i j) ≤ h := by
  simp only [htMat, Finset.sup_le_iff, Finset.mem_univ, true_implies, Prod.forall]

/-- The height of an integer matrix (a generator of a finite isometry group). -/
def htIntMat {m k : ℕ} (M : Matrix (Fin m) (Fin k) ℤ) : ℕ :=
  htMat (M.map (Int.cast : ℤ → ℚ))

theorem htIntMat_le_iff {m k : ℕ} {M : Matrix (Fin m) (Fin k) ℤ} {h : ℕ} :
    htIntMat M ≤ h ↔ ∀ i j, ht (M i j : ℚ) ≤ h := by
  simp only [htIntMat, htMat_le_iff, Matrix.map_apply]

/-- The height of a compact coset (`CosetF`): the largest height of an entry of its reference basis
`src`, of its representative images `rep`, and of its generator matrices `gens`. -/
def htCoset (C : CosetF n n') : ℕ :=
  max (Finset.univ.sup fun i => htVec (C.src i))
    (max (Finset.univ.sup fun i => htVec (C.rep i))
      ((C.gens.map fun g => htIntMat g.1).foldr max 0))

theorem htCoset_le_iff {C : CosetF n n'} {h : ℕ} :
    htCoset C ≤ h ↔ (∀ i k, ht (C.src i k) ≤ h) ∧ (∀ i k, ht (C.rep i k) ≤ h) ∧
      ∀ g ∈ C.gens, ∀ i j, ht (g.1 i j : ℚ) ≤ h := by
  have hg : ∀ l : List (GL (Fin C.d) ℤ),
      (l.map fun g => htIntMat g.1).foldr max 0 ≤ h ↔ ∀ g ∈ l, ∀ i j, ht (g.1 i j : ℚ) ≤ h := by
    intro l
    induction l with
    | nil => simp
    | cons g l ih =>
      simp only [List.map_cons, List.foldr_cons, max_le_iff, List.mem_cons, forall_eq_or_imp]
      rw [htIntMat_le_iff]
      exact and_congr Iff.rfl ih
  simp only [htCoset, max_le_iff, Finset.sup_le_iff, Finset.mem_univ, true_implies, htVec_le_iff,
    hg]

/-- The height of a lattice call `(G, B)`: the largest height of an entry of the metric `G` and of
the basis `B` (ambient coordinates). This is the quantity `H` of the statements below. -/
def htCall (G : Matrix (Fin n) (Fin n) ℚ) (B : List (Vec n)) : ℕ := max (htMat G) (htPts B)

theorem htCall_le_iff {G : Matrix (Fin n) (Fin n) ℚ} {B : List (Vec n)} {h : ℕ} :
    htCall G B ≤ h ↔ (∀ i j, ht (G i j) ≤ h) ∧ ∀ x ∈ B, ∀ k, ht (x k) ≤ h := by
  rw [htCall, max_le_iff, htMat_le_iff, htPts_le_iff]

end Measures

/-! ### Span invariance and short spanning lists -/

section Span

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}

/-- The real span of realized coordinate vectors depends only on their rational span. -/
theorem blockHt_span_realize_eq [Module ℚ E] [IsScalarTower ℚ ℝ E] (b : Fin n → E)
    {V V' : List (Vec n)} (h : span ℚ {x | x ∈ V} = span ℚ {x | x ∈ V'}) :
    span ℝ (realize b '' {x | x ∈ V}) = span ℝ (realize b '' {x | x ∈ V'}) := by
  have key : ∀ W : List (Vec n), span ℝ (realize b '' {x | x ∈ W}) =
      span ℝ ((span ℚ {x | x ∈ W}).map (realizeRat b) : Set E) := by
    intro W
    rw [Submodule.map_span, Submodule.span_span_of_tower]
    rfl
  rw [key V, key V', h]


variable [FiniteDimensional ℝ E] [Module ℚ E] [IsScalarTower ℚ ℝ E] {Q : Submodule ℚ E}
  {b : Fin n → E} {G : Matrix (Fin n) (Fin n) ℚ}

/-- **Span invariance of the exact projection**: `projF G V x` depends only on the rational span of
`V`. -/
theorem projF_eq_of_span_rat_eq (hQ : IsRationalForm Q) (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ))
    (hbQ : ∀ i, b i ∈ Q) (hbli : LinearIndependent ℝ b) {V V' : List (Vec n)}
    (h : span ℚ {x | x ∈ V} = span ℚ {x | x ∈ V'}) (x : Vec n) :
    projF G V x = projF G V' x := by
  apply realize_injective hbli
  rw [realize_projF hQ hb hbQ, realize_projF hQ hb hbQ]
  refine starProjection_congr_of_eq ?_ _
  rw [span_range_realize_get, span_range_realize_get]
  exact blockHt_span_realize_eq b h

/-- The rational span of `basisF L` is that of `L`, in set-builder form. -/
theorem span_rat_basisF (L : List (Vec n)) :
    span ℚ {x | x ∈ basisF L} = span ℚ {x | x ∈ L} := by
  rw [← span_basisF L, ← Set.range_list_get]

/-- An entry of the table of rows of `L` is an entry of a vector of `L`, or `0`. -/
theorem rowTable_entry_eq_zero_or (L : List (Vec n)) (i : ℕ) (j : Fin n) :
    (rowTable L).entry i j = 0 ∨ ∃ v ∈ L, (rowTable L).entry i j = v j := by
  by_cases hi : i < L.length
  · exact Or.inr ⟨L.get ⟨i, hi⟩, List.get_mem L ⟨i, hi⟩, rowTable_entry L ⟨i, hi⟩ j⟩
  · left
    have h1 : (rowTable L).rows.getD i [] = [] := by
      refine List.getD_eq_default _ _ ?_
      change (L.map fun v => List.ofFn v).length ≤ i
      rw [List.length_map]
      omega
    simp only [RatTable.entry, h1, List.getD_nil]

/-- **Heights of `basisF`**: its vectors are vectors of `L` (or have zero entries). -/
theorem ht_mem_basisF_le {L : List (Vec n)} {h : ℕ} (hL : ∀ v ∈ L, ∀ j, ht (v j) ≤ h)
    (h2 : 2 ≤ h) {v : Vec n} (hv : v ∈ basisF L) (j : Fin n) : ht (v j) ≤ h := by
  rw [basisF, List.mem_ofFn] at hv
  obtain ⟨a, rfl⟩ := hv
  have key : ∀ i : ℕ, ht ((rowTable L).entry i j) ≤ h := fun i => by
    rcases rowTable_entry_eq_zero_or L i j with h0 | ⟨w, hw, hwe⟩
    · rw [h0, ht_zero]
      exact h2
    · rw [hwe]
      exact hL w hw j
  exact key _

omit [FiniteDimensional ℝ E] [Module ℚ E] [IsScalarTower ℚ ℝ E] in
/-- The realization of a vector of the rational span of `L` lies in every real subspace containing
the realizations of `L`. -/
theorem realize_mem_of_mem_span_rat {L : List (Vec n)} {S : Submodule ℝ E}
    (hLS : ∀ v ∈ L, realize b v ∈ S) {x : Vec n} (hx : x ∈ span ℚ {y | y ∈ L}) :
    realize b x ∈ S := by
  induction hx using Submodule.span_induction with
  | mem y hy => exact hLS y hy
  | zero => rw [realize_zero]; exact S.zero_mem
  | add y z _ _ hy hz => rw [realize_add]; exact S.add_mem hy hz
  | smul q y _ hy => rw [realize_smul]; exact S.smul_mem _ hy

omit [Module ℚ E] [IsScalarTower ℚ ℝ E] in
/-- **Short spanning lists**: `basisF L` has at most `dim S` vectors for every real subspace `S`
containing the realizations of `L`. -/
theorem length_basisF_le_finrank (hbli : LinearIndependent ℝ b) {L : List (Vec n)}
    {S : Submodule ℝ E} (hLS : ∀ v ∈ L, realize b v ∈ S) :
    (basisF L).length ≤ Module.finrank ℝ S := by
  have hli := linearIndependent_realize hbli (linearIndependent_basisF L)
  have h₁ := finrank_span_eq_card hli
  rw [Fintype.card_fin] at h₁
  rw [← h₁]
  refine Submodule.finrank_mono (span_le.2 ?_)
  rintro _ ⟨a, rfl⟩
  refine realize_mem_of_mem_span_rat hLS ?_
  rw [← span_rat_basisF L]
  exact subset_span (List.get_mem _ a)

end Span

/-! ### The nested projection identity (proof of Lemma 20) -/

section Nested

open scoped Pointwise

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The direction of a translate is the direction of the set. -/
theorem direction_image_sub [DecidableEq E] (T : Finset E) (c : E) :
    direction (T.image fun y => y - c) = direction T := by
  rw [direction, direction, Finset.coe_image]
  have h : (fun y => y - c) '' (T : Set E) = (-c) +ᵥ (T : Set E) := by
    ext z
    simp only [Set.mem_image, Finset.mem_coe, Set.mem_vadd_set, vadd_eq_add]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y, hy, by abel⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y, hy, by abel⟩
  rw [h, vectorSpan_vadd]

/-- **The nested projection identity** (proof of Lemma 20: "For nested affine subspaces `T ⊆ P`,
`π_T π_P(0) = π_T(0)` … for `G ⊆ F`, the center of `G − o_F` equals `o_G − o_F`"): for finite sets
`T' ⊆ T` with `T'` nonempty, `center (T' − o_T) = o_{T'} − o_T`. -/
theorem center_image_sub_center [DecidableEq E] {T T' : Finset E} (hT' : T' ⊆ T)
    (hne : T'.Nonempty) :
    center (T'.image fun y => y - center T) = center T' - center T := by
  obtain ⟨x, hx⟩ := hne
  have hx' : x - center T ∈ T'.image fun y => y - center T := Finset.mem_image_of_mem _ hx
  have hperp : (direction T').starProjection (center T) = 0 := by
    rw [starProjection_apply_eq_zero_iff]
    exact orthogonal_le (vectorSpan_mono ℝ (Finset.coe_subset.2 hT')) (center_mem_orthogonal T)
  rw [center_eq_of_mem hx', center_eq_of_mem hx,
    starProjection_congr_of_eq (direction_image_sub T' (center T)), map_sub, hperp, sub_zero]
  abel

variable [FiniteDimensional ℝ E] [Module ℚ E] [IsScalarTower ℚ ℝ E] {Q : Submodule ℚ E} {n : ℕ}
  {b : Fin n → E} {G : Matrix (Fin n) (Fin n) ℚ}

/-- **The nested projection identity at Level F**: for a sublist `T'` of `T` (any list whose
points lie in `T`), nonempty, `centerF G (T' − o_T) = o_{T'} − o_T`. -/
theorem centerF_map_sub_centerF (hQ : IsRationalForm Q) (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ))
    (hbQ : ∀ i, b i ∈ Q) (hbli : LinearIndependent ℝ b) {T T' : List (Vec n)}
    (hT' : ∀ x ∈ T', x ∈ T) (hne : T' ≠ []) :
    centerF G (T'.map (· - centerF G T)) = centerF G T' - centerF G T := by
  classical
  apply realize_injective hbli
  have hc := realize_centerF hQ hb hbQ T
  have himg : ((T'.map (· - centerF G T)).map (realize b)).toFinset =
      (T'.map (realize b)).toFinset.image fun y => y - realize b (centerF G T) := by
    ext y
    simp only [List.map_map, List.mem_toFinset, List.mem_map, Function.comp_apply,
      Finset.mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨realize b x, ⟨x, hx, rfl⟩, (realize_sub b x _).symm⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x, hx, realize_sub b x _⟩
  rw [realize_centerF hQ hb hbQ, himg, realize_sub, realize_centerF hQ hb hbQ T', hc]
  refine center_image_sub_center ?_ ?_
  · intro y hy
    simp only [List.mem_toFinset, List.mem_map] at hy ⊢
    obtain ⟨x, hx, rfl⟩ := hy
    exact ⟨x, hT' x hx, rfl⟩
  · obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil T' hne
    exact ⟨realize b x, List.mem_toFinset.2 (List.mem_map.2 ⟨x, hx, rfl⟩)⟩

/-- **Nested centering at Level F**: centering a translate `T' − o_T` of a sublist `T'` of `T`
gives the centered sublist `T' − o_{T'}`, whatever the path of translations. -/
theorem centeredF_map_sub_centerF (hQ : IsRationalForm Q) (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ))
    (hbQ : ∀ i, b i ∈ Q) (hbli : LinearIndependent ℝ b) {T T' : List (Vec n)}
    (hT' : ∀ x ∈ T', x ∈ T) :
    centeredF G (T'.map (· - centerF G T)) = centeredF G T' := by
  rcases eq_or_ne T' [] with rfl | hne
  · rfl
  · rw [centeredF, centeredF, centerF_map_sub_centerF hQ hb hbQ hbli hT' hne, List.map_map]
    refine List.map_congr_left fun y _ => ?_
    simp only [Function.comp_apply]
    abel

/-- **A filtered centered list is a centered sublist** (the fibers of Step 4 and the levels of
Step 5 of a centered configuration `T − o_T`): `centeredF G ((T − o_T).filter p)` is the centered
sublist `centeredF G (T.filter (p ∘ (· − o_T)))`. -/
theorem centeredF_filter_centeredF (hQ : IsRationalForm Q) (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ))
    (hbQ : ∀ i, b i ∈ Q) (hbli : LinearIndependent ℝ b) (T : List (Vec n)) (p : Vec n → Bool) :
    centeredF G ((centeredF G T).filter p) =
      centeredF G (T.filter (p ∘ (· - centerF G T))) := by
  rw [show centeredF G T = T.map (· - centerF G T) from rfl, List.filter_map]
  exact centeredF_map_sub_centerF hQ hb hbQ hbli fun x hx => List.mem_of_mem_filter hx

end Nested

/-! ### The configurations of a block -/

section BlockPts

variable {n : ℕ}

/-- **The configurations of a block** (proof of Lemma 20: "Store each finite descendant as indices
of a subset `F` of the original shell"): `X` is a shell `X(K_i)` of the projection chain of the
lattice call on `B` (metric `G`), or the centered translate `F − o_F` of a sublist `F` of such a
shell. -/
def IsBlockPts (HO : HermiteOracle) (VO : VoronoiOracle) (G : Matrix (Fin n) (Fin n) ℚ)
    (B X : List (Vec n)) : Prop :=
  ∃ i, X = shellOf VO G (chainBasisF HO VO G B i) ∨
    ∃ T : List (Vec n), T.Sublist (shellOf VO G (chainBasisF HO VO G B i)) ∧ X = centeredF G T

/-- The shells of the chain are configurations of the block. -/
theorem isBlockPts_shellOf (HO : HermiteOracle) (VO : VoronoiOracle)
    (G : Matrix (Fin n) (Fin n) ℚ) (B : List (Vec n)) (i : ℕ) :
    IsBlockPts HO VO G B (shellOf VO G (chainBasisF HO VO G B i)) :=
  ⟨i, Or.inl rfl⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Module ℚ E] [IsScalarTower ℚ ℝ E] {Q : Submodule ℚ E} {b : Fin n → E}
  {G : Matrix (Fin n) (Fin n) ℚ} {HO : HermiteOracle} {VO : VoronoiOracle} {B X : List (Vec n)}

/-- **Closure under centered sub-configurations**: centering a filtered block configuration gives a
block configuration (the nested projection identity, `centeredF_filter_centeredF`). -/
theorem IsBlockPts.centeredF_filter (hQ : IsRationalForm Q)
    (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ)) (hbQ : ∀ i, b i ∈ Q) (hbli : LinearIndependent ℝ b)
    (hX : IsBlockPts HO VO G B X) (p : Vec n → Bool) :
    IsBlockPts HO VO G B (centeredF G (X.filter p)) := by
  obtain ⟨i, rfl | ⟨T, hT, rfl⟩⟩ := hX
  · exact ⟨i, Or.inr ⟨_, List.filter_sublist, rfl⟩⟩
  · rw [centeredF_filter_centeredF hQ hb hbQ hbli]
    exact ⟨i, Or.inr ⟨_, List.filter_sublist.trans hT, rfl⟩⟩

/-- **The centered fibers of Step 4** of a block configuration are block configurations. -/
theorem IsBlockPts.centeredF_fiberF (hQ : IsRationalForm Q)
    (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ)) (hbQ : ∀ i, b i ∈ Q) (hbli : LinearIndependent ℝ b)
    (hX : IsBlockPts HO VO G B X) (Eb : List (Vec n)) (y : Vec n) :
    IsBlockPts HO VO G B (centeredF G (fiberF G Eb X y)) :=
  hX.centeredF_filter hQ hb hbQ hbli _

/-- **The centered levels of Step 5** of a block configuration are block configurations. -/
theorem IsBlockPts.centeredF_levelF (hQ : IsRationalForm Q)
    (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ)) (hbQ : ∀ i, b i ∈ Q) (hbli : LinearIndependent ℝ b)
    (hX : IsBlockPts HO VO G B X) (rho2 a : ℚ) (z : Vec n) :
    IsBlockPts HO VO G B (centeredF G (levelF G X rho2 a z)) :=
  hX.centeredF_filter hQ hb hbQ hbli _

omit [FiniteDimensional ℝ E] [Module ℚ E] [IsScalarTower ℚ ℝ E] in
/-- **Size of a block configuration** (Lemma 2's count): at most `2 (2^D − 1)` points, `D = |B|`. -/
theorem IsBlockPts.length_le (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ)) (hbli : LinearIndependent ℝ b)
    (hB : LinearIndependent ℚ B.get) (hX : IsBlockPts HO VO G B X) :
    X.length ≤ 2 * (2 ^ B.length - 1) := by
  obtain ⟨i, hX⟩ := hX
  have h₁ := length_shellOf_le VO hb hbli (linearIndependent_chainBasisF (G := G) HO VO hB i)
  have h₂ : 2 * (2 ^ (chainBasisF HO VO G B i).length - 1) ≤ 2 * (2 ^ B.length - 1) :=
    Nat.mul_le_mul_left _ (Nat.sub_le_sub_right
      (Nat.pow_le_pow_right (by norm_num) (length_chainBasisF_le HO VO G B i)) _)
  rcases hX with rfl | ⟨T, hT, rfl⟩
  · exact h₁.trans h₂
  · rw [centeredF, List.length_map]
    exact hT.length_le.trans (h₁.trans h₂)

/-- **The realized span of a block configuration** lies in the realized span of a chain shell. -/
theorem IsBlockPts.realize_mem_span (hQ : IsRationalForm Q)
    (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ)) (hbQ : ∀ i, b i ∈ Q) (hX : IsBlockPts HO VO G B X) :
    ∃ i, ∀ x ∈ X, realize b x ∈
      span ℝ (realize b '' {y | y ∈ shellOf VO G (chainBasisF HO VO G B i)}) := by
  obtain ⟨i, hX⟩ := hX
  refine ⟨i, ?_⟩
  set S := span ℝ (realize b '' {y | y ∈ shellOf VO G (chainBasisF HO VO G B i)})
  have hmem : ∀ y ∈ shellOf VO G (chainBasisF HO VO G B i), realize b y ∈ S :=
    fun y hy => subset_span ⟨y, hy, rfl⟩
  rcases hX with rfl | ⟨T, hT, rfl⟩
  · exact hmem
  · intro x hx
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
    rw [realize_sub]
    refine S.sub_mem (hmem t (hT.subset ht)) ?_
    cases T with
    | nil => exact absurd ht List.not_mem_nil
    | cons t₀ T₁ =>
      have ht₀ := hmem t₀ (hT.subset List.mem_cons_self)
      change realize b (t₀ - projF G ((t₀ :: T₁).map (· - t₀)) t₀) ∈ S
      rw [realize_sub, realize_projF hQ hb hbQ]
      refine S.sub_mem ht₀ ?_
      refine span_le.2 ?_ (starProjection_apply_mem _ _)
      rintro _ ⟨j, rfl⟩
      change realize b (((t₀ :: T₁).map (· - t₀)).get j) ∈ S
      obtain ⟨s, hs, hse⟩ := List.mem_map.1 (List.get_mem _ j)
      rw [← hse, realize_sub]
      exact S.sub_mem (hmem s (hT.subset hs)) ht₀

/-- The realized span of a shell has dimension at most the length of the basis. -/
theorem finrank_span_realize_shellOf_le (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ))
    (hbli : LinearIndependent ℝ b) {B₀ : List (Vec n)} (hB₀ : LinearIndependent ℚ B₀.get) :
    Module.finrank ℝ (span ℝ (realize b '' {y | y ∈ shellOf VO G B₀})) ≤ B₀.length := by
  classical
  have h₁ := finrank_span_shellOf_le VO hb hbli hB₀
  have hS : span ℝ (((shellOf VO G B₀).map (realize b)).toFinset : Set E) =
      span ℝ (realize b '' {y | y ∈ shellOf VO G B₀}) := by
    congr 1
    ext y
    simp
  rwa [hS] at h₁

/-- **Dimension of a block configuration**: its realized span has dimension at most `D = |B|`. -/
theorem IsBlockPts.finrank_le (hQ : IsRationalForm Q) (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ))
    (hbQ : ∀ i, b i ∈ Q) (hbli : LinearIndependent ℝ b) (hB : LinearIndependent ℚ B.get)
    [DecidableEq E] (hX : IsBlockPts HO VO G B X) :
    Module.finrank ℝ (span ℝ ((X.map (realize b)).toFinset : Set E)) ≤ B.length := by
  obtain ⟨i, hi⟩ := hX.realize_mem_span hQ hb hbQ
  have h₁ := finrank_span_realize_shellOf_le (VO := VO) hb hbli
    (linearIndependent_chainBasisF (G := G) HO VO hB i)
  refine le_trans (Submodule.finrank_mono (span_le.2 ?_))
    (h₁.trans (length_chainBasisF_le HO VO G B i))
  intro y hy
  simp only [List.coe_toFinset, List.mem_map, Set.mem_ofPred_eq] at hy
  obtain ⟨x, hx, rfl⟩ := hy
  exact hi x hx

/-- `H ≤ chainProjHt n D H`. -/
theorem le_chainProjHt (n D H : ℕ) : H ≤ chainProjHt n D H := by
  have h := le_chainGenHt n D H
  unfold chainProjHt
  omega

/-- `2 ≤ chainProjHt n D H`. -/
theorem two_le_chainProjHt (n D H : ℕ) : 2 ≤ chainProjHt n D H := by
  unfold chainProjHt
  omega

/-- **The height bound for the points of a block** (Lemma 20): a point `x − o_F` of a centered
sub-configuration of a chain shell, with shell entries of height at most `h₁ = chainProjHt n D H`
and the center `o_F` computed through at most `D` differences of shell points (`ht_projF_le_poly`
with `m = n² D`). -/
def blockPtHt (n D H : ℕ) : ℕ :=
  2 * chainProjHt n D H + 32 * (n * n * D) ^ 4 * (2 * chainProjHt n D H + 2) + 2

/-- `chainProjHt n D H ≤ blockPtHt n D H`. -/
theorem chainProjHt_le_blockPtHt (n D H : ℕ) : chainProjHt n D H ≤ blockPtHt n D H := by
  unfold blockPtHt
  omega

/-- `H ≤ blockPtHt n D H`. -/
theorem le_blockPtHt (n D H : ℕ) : H ≤ blockPtHt n D H :=
  (le_chainProjHt n D H).trans (chainProjHt_le_blockPtHt n D H)

/-- **Heights of the centers** of sub-configurations of a chain shell (proof of Lemma 20, Eq. (38):
"Its minors give height `D^{O(1)} (H + 1)` for each centered coordinate"): for a sublist `T` of a
shell `X(K_i)`, the entries of `o_T` have height at most `h₁ + 32 (n² D)⁴ (2 h₁ + 2) + 1`,
`h₁ = chainProjHt n D H`, whatever the length of `T`. -/
theorem ht_centerF_sublist_le (hQ : IsRationalForm Q) (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ))
    (hbQ : ∀ i, b i ∈ Q) (hbli : LinearIndependent ℝ b) (hB : LinearIndependent ℚ B.get) {H : ℕ}
    (hG : ∀ i j, ht (G i j) ≤ H) (hBH : ∀ x ∈ B, ∀ j, ht (x j) ≤ H) {i : ℕ} {T : List (Vec n)}
    (hT : T.Sublist (shellOf VO G (chainBasisF HO VO G B i))) (hne : T ≠ []) (k : Fin n) :
    ht (centerF G T k) ≤ chainProjHt n B.length H +
      32 * (n * n * B.length) ^ 4 * (2 * chainProjHt n B.length H + 2) + 1 := by
  set h₁ := chainProjHt n B.length H with hh₁
  set S := span ℝ (realize b '' {y | y ∈ shellOf VO G (chainBasisF HO VO G B i)}) with hS
  have hsh : ∀ s ∈ T, ∀ k, ht (s k) ≤ h₁ := fun s hs k =>
    ht_mem_shellOf_chainBasisF_le HO VO hQ hb hbQ hbli hB hG hBH i (hT.subset hs) k
  have hmem : ∀ s ∈ T, realize b s ∈ S := fun s hs => subset_span ⟨s, hT.subset hs, rfl⟩
  cases T with
  | nil => exact absurd rfl hne
  | cons t₀ T₁ =>
    have ht₀ : t₀ ∈ t₀ :: T₁ := List.mem_cons_self
    have hD : 1 ≤ B.length :=
      one_le_length_of_mem_shellOf_chainBasisF HO VO hQ hb hbQ hbli hB (hT.subset ht₀)
    have hn : 1 ≤ n := Fin.pos k
    set V := (t₀ :: T₁).map (· - t₀) with hV
    -- the differences and the short spanning list `basisF V`
    have hVH : ∀ v ∈ V, ∀ k, ht (v k) ≤ 2 * h₁ + 1 := by
      intro v hv k
      obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hv
      have h₁' := ht_sub_le (s k) (t₀ k)
      have h₂ := hsh s hs k
      have h₃ := hsh t₀ ht₀ k
      change ht (s k - t₀ k) ≤ 2 * h₁ + 1
      omega
    have h2 : 2 ≤ 2 * h₁ + 1 := by
      have := two_le_chainProjHt n B.length H
      omega
    have hVS : ∀ v ∈ V, realize b v ∈ S := by
      intro v hv
      obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hv
      rw [realize_sub]
      exact S.sub_mem (hmem s hs) (hmem t₀ ht₀)
    have hlen : (basisF V).length ≤ B.length :=
      (length_basisF_le_finrank hbli hVS).trans
        ((finrank_span_realize_shellOf_le (VO := VO) hb hbli
          (linearIndependent_chainBasisF (G := G) HO VO hB i)).trans
          (length_chainBasisF_le HO VO G B i))
    have hBH' : ∀ v ∈ basisF V, ∀ k, ht (v k) ≤ 2 * h₁ + 1 := fun v hv k =>
      ht_mem_basisF_le hVH h2 hv k
    have hGH : ∀ i j, ht (G i j) ≤ 2 * h₁ + 1 := fun i j => by
      have := hG i j
      have := le_chainProjHt n B.length H
      omega
    have ht₀H : ∀ k, ht (t₀ k) ≤ 2 * h₁ + 1 := fun k => by
      have := hsh t₀ ht₀ k
      omega
    have hm : n * n ≤ n * n * B.length := Nat.le_mul_of_pos_right _ hD
    have hm' : (basisF V).length * n ≤ n * n * B.length := by
      calc (basisF V).length * n ≤ B.length * n := Nat.mul_le_mul_right _ hlen
        _ = 1 * n * B.length := by ring
        _ ≤ n * n * B.length := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hn)
    have hproj := ht_projF_le_poly hm hm' hGH hBH' ht₀H k
    have heq : centerF G (t₀ :: T₁) = t₀ - projF G (basisF V) t₀ := by
      change t₀ - projF G V t₀ = t₀ - projF G (basisF V) t₀
      rw [projF_eq_of_span_rat_eq hQ hb hbQ hbli (span_rat_basisF V).symm]
    rw [heq]
    change ht (t₀ k - projF G (basisF V) t₀ k) ≤ _
    have h₄ := ht_sub_le (t₀ k) (projF G (basisF V) t₀ k)
    have h₅ := hsh t₀ ht₀ k
    have h₆ : 2 * h₁ + 1 + 1 = 2 * h₁ + 2 := rfl
    rw [h₆] at hproj
    omega

/-- **Lemma 20, the points of a block**: every entry of every point of a block configuration has
height at most `blockPtHt n D H`, `D = |B|` (shell points, or differences of shell points and
centers, by the nested projection identity; no dependence on the depth of the finite recursion). -/
theorem IsBlockPts.ht_le (hQ : IsRationalForm Q) (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ))
    (hbQ : ∀ i, b i ∈ Q) (hbli : LinearIndependent ℝ b) (hB : LinearIndependent ℚ B.get) {H : ℕ}
    (hG : ∀ i j, ht (G i j) ≤ H) (hBH : ∀ x ∈ B, ∀ j, ht (x j) ≤ H) (hX : IsBlockPts HO VO G B X)
    {x : Vec n} (hx : x ∈ X) (k : Fin n) : ht (x k) ≤ blockPtHt n B.length H := by
  obtain ⟨i, rfl | ⟨T, hT, rfl⟩⟩ := hX
  · exact (ht_mem_shellOf_chainBasisF_le HO VO hQ hb hbQ hbli hB hG hBH i hx k).trans
      (chainProjHt_le_blockPtHt _ _ _)
  · obtain ⟨t, htT, rfl⟩ := List.mem_map.1 hx
    have hne : T ≠ [] := List.ne_nil_of_mem htT
    have h₁ := ht_mem_shellOf_chainBasisF_le HO VO hQ hb hbQ hbli hB hG hBH i (hT.subset htT) k
    have h₂ := ht_centerF_sublist_le hQ hb hbQ hbli hB hG hBH hT hne k
    have h₃ := ht_sub_le (t k) (centerF G T k)
    change ht (t k - centerF G T k) ≤ _
    unfold blockPtHt
    omega

/-- **Lemma 20, the radii of a block**: the squared radius `headRho2F G X` read off a block
configuration has height at most `n² (3 blockPtHt n D H + 1) + 2`. -/
theorem IsBlockPts.ht_headRho2F_le (hQ : IsRationalForm Q) (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ))
    (hbQ : ∀ i, b i ∈ Q) (hbli : LinearIndependent ℝ b) (hB : LinearIndependent ℚ B.get) {H : ℕ}
    (hG : ∀ i j, ht (G i j) ≤ H) (hBH : ∀ x ∈ B, ∀ j, ht (x j) ≤ H)
    (hX : IsBlockPts HO VO G B X) :
    ht (headRho2F G X) ≤ n * n * (3 * blockPtHt n B.length H + 1) + 2 := by
  cases X with
  | nil =>
    change ht (form G 0 0) ≤ _
    rw [show form G 0 0 = 0 by simp [form], ht_zero]
    omega
  | cons x X =>
    have hx := hX.ht_le hQ hb hbQ hbli hB hG hBH List.mem_cons_self
    exact ht_form_le (fun i j => (hG i j).trans (le_blockPtHt _ _ _)) hx hx

end BlockPts

/-! ### The finite calls of a block -/

section BlockCalls

variable {n n' : ℕ} (PF : PointFilter) (HO : HermiteOracle) (VO : VoronoiOracle)
  (SO : ShrunkSubspaceOracle) (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ)
  (B : List (Vec n)) (B' : List (Vec n'))

/-- **The finite calls executed in a block** (Lemma 20: "all its finite comparisons"): the calls
`Shell_D(X, X')` (as `(D, X, ρ, X', ρ')`, block `D`, squared radii `ρ`, `ρ'`) made between the
lattice call `L(ℤB, ℤB')` and its lattice restarts, for any finite and lattice solvers. They are
the call sites of `latticeF`/`shellF`, as in the executed call tree (`execShellNode`): the shell
calls `latticeStepCallsF` of the lattice step (block `|B|`); the centered fibers of Step 4 at the
pairs `step4CallsF`; the centered levels of Step 5 at the triples `step5LevelTriplesF` of the
executed greedy pivots. Quantifying over the solvers over-approximates the executed calls of
`latticeF`/`shellF` (whose solvers are `shellF` and `latticeF` one fuel level down). -/
inductive BlockFinite : ℕ → List (Vec n) → ℚ → List (Vec n') → ℚ → Prop
  /-- The shell calls of the lattice step (Algorithm 1.1, line 9). -/
  | chain (S : ℕ → List (Vec n) → ℚ → List (Vec n') → ℚ → Option (CosetF n n'))
      {X : List (Vec n)} {q : ℚ} {X' : List (Vec n')} {q' : ℚ}
      (h : ((X, q), (X', q')) ∈ latticeStepCallsF HO VO S G G' B B') :
      BlockFinite B.length X q X' q'
  /-- The fiber comparisons of Step 4 (`R_D` on the fibers, centered). -/
  | fiber (L : List (Vec n) → List (Vec n') → Option (CosetF n n')) {D : ℕ} {X : List (Vec n)}
      {ρ : ℚ} {X' : List (Vec n')} {ρ' : ℚ} {W : List (Vec n)} {W' : List (Vec n')}
      {p : Vec n × Vec n'} (h : BlockFinite D X ρ X' ρ')
      (hbr : branchF SO HO D G G' X X' ρ ρ' = .cut4 W W')
      (hp : p ∈ step4CallsF PF HO L G G' X X' W W') :
      BlockFinite D (step4SolverArgsF HO G G' X X' W W' p).1
        (headRho2F G (step4SolverArgsF HO G G' X X' W W' p).1)
        (step4SolverArgsF HO G G' X X' W W' p).2
        (headRho2F G' (step4SolverArgsF HO G G' X X' W W' p).2)
  /-- The level comparisons of Step 5 (`R_D` on the levels, centered). -/
  | level {D : ℕ} {X : List (Vec n)} {ρ : ℚ} {X' : List (Vec n')} {ρ' : ℚ}
      {q : ℕ × Vec n' × ℚ} (h : BlockFinite D X ρ X' ρ')
      (hbr : branchF SO HO D G G' X X' ρ ρ' = .stars)
      (hq : q ∈ step5LevelTriplesF G G' X X' ρ ρ' (greedyPivotsF G X ρ)) :
      BlockFinite D (step5SolverArgsF G G' X X' ρ ρ' (greedyPivotsF G X ρ) q).1
        (headRho2F G (step5SolverArgsF G G' X X' ρ ρ' (greedyPivotsF G X ρ) q).1)
        (step5SolverArgsF G G' X X' ρ ρ' (greedyPivotsF G X ρ) q).2
        (headRho2F G' (step5SolverArgsF G G' X X' ρ ρ' (greedyPivotsF G X ρ) q).2)

variable {PF HO VO SO G G' B B'}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Module ℚ E] [IsScalarTower ℚ ℝ E] {Q Q' : Submodule ℚ E} {b : Fin n → E} {b' : Fin n' → E}

/-- The shell calls of a lattice step are the shells of the two projection chains, at the same
level, with their squared minima. -/
theorem exists_eq_shellOf_of_mem_latticeStepCallsF
    {S : ℕ → List (Vec n) → ℚ → List (Vec n') → ℚ → Option (CosetF n n')} {X : List (Vec n)}
    {q : ℚ} {X' : List (Vec n')} {q' : ℚ}
    (h : ((X, q), (X', q')) ∈ latticeStepCallsF HO VO S G G' B B') :
    ∃ i, X = shellOf VO G (chainBasisF HO VO G B i) ∧ q = headRho2F G X ∧
      X' = shellOf VO G' (chainBasisF HO VO G' B' i) ∧ q' = headRho2F G' X' := by
  have hz := (latticeStepCallsF_isPrefix HO VO S G G' B B').subset h
  obtain ⟨j, hj, hje⟩ := List.mem_iff_getElem.1 hz
  rw [List.length_zip] at hj
  have hj₁ : j < (shellChainF HO VO G B.length B).length := lt_of_lt_of_le hj (Nat.min_le_left _ _)
  have hj₂ : j < (shellChainF HO VO G' B.length B').length :=
    lt_of_lt_of_le hj (Nat.min_le_right _ _)
  rw [List.getElem_zip, getElem_shellChainF HO VO G _ B j hj₁,
    getElem_shellChainF HO VO G' _ B' j hj₂] at hje
  simp only [Prod.mk.injEq] at hje
  obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := hje
  exact ⟨j, rfl, rfl, rfl, rfl⟩

/-- **The finite calls of a block are on block configurations** (both sides), with the squared
radii read off the configurations and the block `D = |B|`. -/
theorem BlockFinite.isBlockPts (hQ : IsRationalForm Q) (hQ' : IsRationalForm Q')
    (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ)) (hb' : ∀ i j, ⟪b' i, b' j⟫ = (G' i j : ℝ))
    (hbQ : ∀ i, b i ∈ Q) (hbQ' : ∀ i, b' i ∈ Q') (hbli : LinearIndependent ℝ b)
    (hbli' : LinearIndependent ℝ b') {D : ℕ} {X : List (Vec n)} {ρ : ℚ} {X' : List (Vec n')}
    {ρ' : ℚ} (h : BlockFinite PF HO VO SO G G' B B' D X ρ X' ρ') :
    IsBlockPts HO VO G B X ∧ IsBlockPts HO VO G' B' X' ∧ ρ = headRho2F G X ∧
      ρ' = headRho2F G' X' ∧ D = B.length := by
  induction h with
  | chain S hmem =>
    obtain ⟨i, rfl, rfl, rfl, rfl⟩ := exists_eq_shellOf_of_mem_latticeStepCallsF hmem
    exact ⟨isBlockPts_shellOf HO VO G B i, isBlockPts_shellOf HO VO G' B' i, rfl, rfl, rfl⟩
  | fiber L _ _ _ ih =>
    obtain ⟨hX, hX', -, -, hD⟩ := ih
    exact ⟨hX.centeredF_fiberF hQ hb hbQ hbli _ _, hX'.centeredF_fiberF hQ' hb' hbQ' hbli' _ _,
      rfl, rfl, hD⟩
  | level _ _ _ ih =>
    obtain ⟨hX, hX', -, -, hD⟩ := ih
    exact ⟨hX.centeredF_levelF hQ hb hbQ hbli _ _ _, hX'.centeredF_levelF hQ' hb' hbQ' hbli' _ _ _,
      rfl, rfl, hD⟩

/-- **Lemma 20, finite descendants** (points and radii, dimension form): every finite call
`(D, X, ρ, X', ρ')` executed in the block of `L(ℤB, ℤB')` has block `D = |B|`, at most
`2 (2^{|B|} − 1)` source points (and `2 (2^{|B'|} − 1)` target points), point entries of height at
most `blockPtHt n |B| H` (resp. `blockPtHt n' |B'| H'`), and squared radii of height at most
`n² (3 blockPtHt n |B| H + 1) + 2` (resp. with `n'`, `B'`, `H'`). Here `H` bounds the entries of
`G` and `B`, and `H'` those of `G'` and `B'`. -/
theorem BlockFinite.ht_le (hQ : IsRationalForm Q) (hQ' : IsRationalForm Q')
    (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ)) (hb' : ∀ i j, ⟪b' i, b' j⟫ = (G' i j : ℝ))
    (hbQ : ∀ i, b i ∈ Q) (hbQ' : ∀ i, b' i ∈ Q') (hbli : LinearIndependent ℝ b)
    (hbli' : LinearIndependent ℝ b') (hB : LinearIndependent ℚ B.get)
    (hB' : LinearIndependent ℚ B'.get) {H H' : ℕ} (hG : ∀ i j, ht (G i j) ≤ H)
    (hBH : ∀ x ∈ B, ∀ j, ht (x j) ≤ H) (hG' : ∀ i j, ht (G' i j) ≤ H')
    (hBH' : ∀ x ∈ B', ∀ j, ht (x j) ≤ H') {D : ℕ} {X : List (Vec n)} {ρ : ℚ}
    {X' : List (Vec n')} {ρ' : ℚ} (h : BlockFinite PF HO VO SO G G' B B' D X ρ X' ρ') :
    D = B.length ∧ X.length ≤ 2 * (2 ^ B.length - 1) ∧ X'.length ≤ 2 * (2 ^ B'.length - 1) ∧
      (∀ x ∈ X, ∀ k, ht (x k) ≤ blockPtHt n B.length H) ∧
      (∀ x ∈ X', ∀ k, ht (x k) ≤ blockPtHt n' B'.length H') ∧
      ht ρ ≤ n * n * (3 * blockPtHt n B.length H + 1) + 2 ∧
      ht ρ' ≤ n' * n' * (3 * blockPtHt n' B'.length H' + 1) + 2 := by
  obtain ⟨hX, hX', rfl, rfl, hD⟩ := h.isBlockPts hQ hQ' hb hb' hbQ hbQ' hbli hbli'
  exact ⟨hD, hX.length_le hb hbli hB, hX'.length_le hb' hbli' hB',
    fun x hx k => hX.ht_le hQ hb hbQ hbli hB hG hBH hx k,
    fun x hx k => hX'.ht_le hQ' hb' hbQ' hbli' hB' hG' hBH' hx k,
    hX.ht_headRho2F_le hQ hb hbQ hbli hB hG hBH,
    hX'.ht_headRho2F_le hQ' hb' hbQ' hbli' hB' hG' hBH'⟩

end BlockCalls

/-! ### Polynomial forms -/

section Poly

/-- **The point bound in polynomial form**: `blockPtHt n D H ≤ 34000 n¹² D¹¹ (H + 1)` for
`n, D ≥ 1`. -/
theorem blockPtHt_le {n D : ℕ} (hn : 1 ≤ n) (hD : 1 ≤ D) (H : ℕ) :
    blockPtHt n D H ≤ 34000 * n ^ 12 * D ^ 11 * (H + 1) := by
  have h₁ := chainProjHt_le hn hD H
  have hP₁ : n ^ 4 * D ^ 7 * (H + 1) ≤ n ^ 12 * D ^ 11 * (H + 1) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.pow_le_pow_right hn (by norm_num))
      (Nat.pow_le_pow_right hD (by norm_num)))
  have hP₂ : (n * n * D) ^ 4 ≤ n ^ 12 * D ^ 11 * (H + 1) :=
    calc (n * n * D) ^ 4 = n ^ 8 * D ^ 4 * 1 := by ring
      _ ≤ n ^ 12 * D ^ 11 * (H + 1) := Nat.mul_le_mul (Nat.mul_le_mul
          (Nat.pow_le_pow_right hn (by norm_num)) (Nat.pow_le_pow_right hD (by norm_num)))
          (by omega)
  have hP₃ : 1 ≤ n ^ 12 * D ^ 11 * (H + 1) := by
    have := Nat.one_le_pow 12 n hn
    have := Nat.one_le_pow 11 D hD
    calc 1 = 1 * 1 * 1 := by norm_num
      _ ≤ n ^ 12 * D ^ 11 * (H + 1) := Nat.mul_le_mul (Nat.mul_le_mul ‹_› ‹_›) (by omega)
  have hP₄ : (n * n * D) ^ 4 * (n ^ 4 * D ^ 7 * (H + 1)) = n ^ 12 * D ^ 11 * (H + 1) := by ring
  unfold blockPtHt
  calc 2 * chainProjHt n D H + 32 * (n * n * D) ^ 4 * (2 * chainProjHt n D H + 2) + 2
      ≤ 2 * (500 * n ^ 4 * D ^ 7 * (H + 1)) +
          32 * (n * n * D) ^ 4 * (2 * (500 * n ^ 4 * D ^ 7 * (H + 1)) + 2) + 2 := by
        gcongr
    _ = 1000 * (n ^ 4 * D ^ 7 * (H + 1)) +
          32000 * ((n * n * D) ^ 4 * (n ^ 4 * D ^ 7 * (H + 1))) + 64 * (n * n * D) ^ 4 + 2 := by
        ring
    _ ≤ 34000 * n ^ 12 * D ^ 11 * (H + 1) := by
        rw [hP₄]
        nlinarith

/-- `34000 n¹² D¹¹ (H + 1) ≤ 34000 (n D)¹² (H + 1)` for `D ≥ 1`. -/
theorem blockPt_poly_le_mul_pow {n D : ℕ} (hD : 1 ≤ D) (H : ℕ) :
    34000 * n ^ 12 * D ^ 11 * (H + 1) ≤ 34000 * (n * D) ^ 12 * (H + 1) :=
  calc 34000 * n ^ 12 * D ^ 11 * (H + 1) ≤ 34000 * n ^ 12 * D ^ 12 * (H + 1) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hD (by norm_num)))
    _ = 34000 * (n * D) ^ 12 * (H + 1) := by ring

end Poly



/-! ### Heights of the cut (Lemma 7 via [FSG23]) -/

section Cut

/-- **Projector entries** (proof of Lemma 7: "A projector has entry magnitudes at most one"): the
entries of a rational symmetric idempotent matrix are at most `1` in absolute value. -/
theorem abs_apply_le_one_of_symm_idem {N : ℕ} {P : Matrix (Fin N) (Fin N) ℚ} (hs : Pᵀ = P)
    (hi : P * P = P) (i j : Fin N) : |P i j| ≤ 1 := by
  have hjj : P j j = ∑ k, P k j ^ 2 := by
    have h := congrFun (congrFun hi j) j
    rw [Matrix.mul_apply] at h
    rw [← h]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hsym : P j k = P k j := by
      have h' := congrFun (congrFun hs k) j
      rwa [Matrix.transpose_apply] at h'
    rw [hsym, sq]
  have h₁ : P i j ^ 2 ≤ P j j := by
    rw [hjj]
    exact Finset.single_le_sum (f := fun k => P k j ^ 2) (fun k _ => sq_nonneg (P k j))
      (Finset.mem_univ i)
  have h₂ : P j j ^ 2 ≤ P j j := by
    conv_rhs => rw [hjj]
    exact Finset.single_le_sum (f := fun k => P k j ^ 2) (fun k _ => sq_nonneg (P k j))
      (Finset.mem_univ j)
  have h₀ : 0 ≤ P j j := le_trans (sq_nonneg _) h₂
  have h₃ : P j j ≤ 1 := by nlinarith
  exact sq_le_one_iff_abs_le_one (P i j) |>.1 (h₁.trans h₃)

/-- A rational number of absolute value at most `1` with denominator at most `2^e` has height at
most `e + 2`. -/
theorem ht_le_of_abs_le_one_of_den_le {z : ℚ} {e : ℕ} (hz : |z| ≤ 1) (hden : z.den ≤ 2 ^ e) :
    ht z ≤ e + 2 := by
  refine ht_le_of_le_two_pow ?_ hden
  have hnum : |(z.num : ℚ)| ≤ z.den := by
    rw [show (z.num : ℚ) = z * z.den from (Rat.mul_den_eq_num z).symm, abs_mul,
      abs_of_nonneg (Nat.cast_nonneg (α := ℚ) z.den)]
    exact mul_le_of_le_one_left (Nat.cast_nonneg _) hz
  have hnum₁ : |z.num| ≤ (z.den : ℤ) := by exact_mod_cast hnum
  have hnum' : z.num.natAbs ≤ z.den := by
    have h₃ : ((z.num.natAbs : ℕ) : ℤ) ≤ (z.den : ℤ) := by rw [Int.natCast_natAbs]; exact hnum₁
    exact_mod_cast h₃
  exact hnum'.trans hden

/-- The product of the denominators of a list of rationals (`rowDenomProd`, used to clear the
inclusion matrices of Lemma 7) is at most `2^(e |l|)` when every denominator is at most `2^e`. -/
theorem rowDenomProd_le {l : List ℚ} {e : ℕ} (hl : ∀ q ∈ l, q.den ≤ 2 ^ e) :
    rowDenomProd l ≤ 2 ^ (e * l.length) := by
  have key : ∀ (l : List ℚ) (a : ℕ), (∀ q ∈ l, q.den ≤ 2 ^ e) →
      l.foldl (fun acc q => acc * q.den) a ≤ a * 2 ^ (e * l.length) := by
    intro l
    induction l with
    | nil => intro a _; simp
    | cons q l ih =>
      intro a hq
      rw [List.foldl_cons]
      refine (ih (a * q.den) fun r hr => hq r (List.mem_cons_of_mem q hr)).trans ?_
      rw [List.length_cons, Nat.mul_succ, pow_add, mul_comm (2 ^ (e * l.length)) (2 ^ e),
        ← mul_assoc]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (hq q List.mem_cons_self))
  have h := key l 1 hl
  rwa [one_mul] at h


variable {n : ℕ}

/-- The height bound for the coordinates solved by `coordsF` with `r` reference vectors and entries
of height at most `h` (`ratSolve_entry_bounds`, `size_stageEntryBound_le`):
`(r + 2) ((r + 2) + (r + 2) h + 2) + 3`. -/
def coordsHt (r h : ℕ) : ℕ := (r + 2) * ((r + 2) + (r + 2) * h + 2) + 3

/-- **Heights of solved coordinates** (`coordsF`, cslib-frontier's Bareiss solver): if the entries
of the reference vectors `BV` and of `u` have height at most `h`, every coordinate returned by
`coordsF BV u` has height at most `coordsHt |BV| h`, whether or not `u ∈ ⟨BV⟩`. -/
theorem ht_coordsF_le {BV : List (Vec n)} {u : Vec n} {h : ℕ}
    (hBV : ∀ v ∈ BV, ∀ a, ht (v a) ≤ h) (hu : ∀ a, ht (u a) ≤ h) (k : Fin BV.length) :
    ht (coordsF BV u k) ≤ coordsHt BV.length h := by
  have hb := ratSolve_entry_bounds ⟨colTable BV, List.ofFn u⟩ (b := h)
    (fun i j => by
      change ((colTable BV).toMatrix i j).num.natAbs ≤ 2 ^ h ∧
        ((colTable BV).toMatrix i j).den ≤ 2 ^ h
      rw [RatTable.toMatrix_apply]
      have hij := colTable_entry BV i j
      rw [hij]
      have := hBV _ (List.get_mem BV j) i
      exact ⟨(natAbs_num_le_two_pow_ht _).trans (Nat.pow_le_pow_right (by norm_num) this),
        (den_le_two_pow_ht _).trans (Nat.pow_le_pow_right (by norm_num) this)⟩)
    (fun i => by
      change ((List.ofFn u).getD i 0).num.natAbs ≤ 2 ^ h ∧ ((List.ofFn u).getD i 0).den ≤ 2 ^ h
      have hi : (List.ofFn u).getD i 0 = u i := by simp
      rw [hi]
      exact ⟨(natAbs_num_le_two_pow_ht _).trans (Nat.pow_le_pow_right (by norm_num) (hu i)),
        (den_le_two_pow_ht _).trans (Nat.pow_le_pow_right (by norm_num) (hu i))⟩)
  have h2 : 2 ≤ coordsHt BV.length h := by unfold coordsHt; omega
  unfold coordsF
  rcases hsol : (ratSolve ⟨colTable BV, List.ofFn u⟩).solution with _ | x
  · simp only [Option.getD_none, List.getD_nil, ht_zero]
    exact h2
  · simp only [Option.getD_some]
    rw [List.getD_eq_getElem?_getD]
    rcases hq : x[(k : ℕ)]? with _ | q
    · simp only [Option.getD_none, ht_zero]
      exact h2
    · simp only [Option.getD_some]
      obtain ⟨h₁, h₂⟩ := hb x hsol q (List.mem_of_getElem? hq)
      have h₁' : q.num.natAbs ≤
          stageEntryBound n (BV.length + 1) (2 ^ ((BV.length + 2) * h)) := h₁
      have h₂' : q.den ≤ stageEntryBound n (BV.length + 1) (2 ^ ((BV.length + 2) * h)) := h₂
      refine (ht_le_size_add_one h₁' h₂').trans ?_
      have hs := size_stageEntryBound_le n (BV.length + 1) (2 ^ ((BV.length + 2) * h))
      have hmin : min n (BV.length + 1) + 1 ≤ BV.length + 2 := by omega
      have hs₁ : (min n (BV.length + 1) + 1).size ≤ BV.length + 2 :=
        (Nat.size_le_self _).trans hmin
      have hs₂ : (2 ^ ((BV.length + 2) * h) + 1).size ≤ (BV.length + 2) * h + 2 := by
        refine Nat.size_le.2 ?_
        have := Nat.one_le_two_pow (n := (BV.length + 2) * h)
        rw [pow_add]
        omega
      have h₃ : (min n (BV.length + 1) + 1) * ((min n (BV.length + 1) + 1).size +
          (2 ^ ((BV.length + 2) * h) + 1).size) ≤
          (BV.length + 2) * ((BV.length + 2) + (BV.length + 2) * h + 2) :=
        Nat.mul_le_mul hmin (by omega)
      unfold coordsHt
      omega


/-- The inclusion matrices of Lemma 7 have entries of height at most `coordsHt |BV| h`. -/
theorem ht_inclMat_le {BV : List (Vec n)} {Us : List (List (Vec n))} {h : ℕ} (h2 : 2 ≤ h)
    (hBV : ∀ v ∈ BV, ∀ a, ht (v a) ≤ h) (hUs : ∀ U ∈ Us, ∀ v ∈ U, ∀ a, ht (v a) ≤ h)
    (i : Fin Us.length) (l : Fin BV.length) (t : Fin (blockRank Us i)) :
    ht (inclMat BV Us i l t) ≤ coordsHt BV.length h :=
  ht_coordsF_le hBV (fun a => ht_mem_basisF_le (hUs _ (List.get_mem Us i)) h2
    (List.get_mem _ t) a) l

/-- The number of entries of an inclusion matrix. -/
theorem length_inclEntries (BV : List (Vec n)) (Us : List (List (Vec n))) (i : Fin Us.length) :
    (inclEntries BV Us i).length = BV.length * blockRank Us i := by
  simp [inclEntries, List.length_flatMap]

/-- **The integer inclusion matrices** (denominators cleared per matrix): every entry has absolute
value at most `2^(e (|BV| rᵢ + 1))`, `e = coordsHt |BV| h`. -/
theorem natAbs_inclInt_le {BV : List (Vec n)} {Us : List (List (Vec n))} {h : ℕ} (h2 : 2 ≤ h)
    (hBV : ∀ v ∈ BV, ∀ a, ht (v a) ≤ h) (hUs : ∀ U ∈ Us, ∀ v ∈ U, ∀ a, ht (v a) ≤ h)
    (i : Fin Us.length) (l : Fin BV.length) (t : Fin (blockRank Us i)) :
    (inclInt BV Us i l t).natAbs ≤
      2 ^ (coordsHt BV.length h * (BV.length * blockRank Us i + 1)) := by
  set e := coordsHt BV.length h
  have hden : inclDen BV Us i ≤ 2 ^ (e * (BV.length * blockRank Us i)) := by
    rw [← length_inclEntries BV Us i]
    refine rowDenomProd_le fun q hq => ?_
    simp only [inclEntries, List.mem_flatMap, List.mem_finRange, true_and, List.mem_ofFn] at hq
    obtain ⟨l', t', rfl⟩ := hq
    exact (den_le_two_pow_ht _).trans
      (Nat.pow_le_pow_right (by norm_num) (ht_inclMat_le h2 hBV hUs i l' t'))
  have hnum : (inclMat BV Us i l t).num.natAbs ≤ 2 ^ e :=
    (natAbs_num_le_two_pow_ht _).trans
      (Nat.pow_le_pow_right (by norm_num) (ht_inclMat_le h2 hBV hUs i l t))
  have hk : (Int.ofNat (inclDen BV Us i / (inclMat BV Us i l t).den)).natAbs =
      inclDen BV Us i / (inclMat BV Us i l t).den := Int.natAbs_natCast _
  rw [inclInt, Int.natAbs_mul, hk, Nat.mul_add, Nat.mul_one, pow_add, mul_comm
    (2 ^ (e * (BV.length * blockRank Us i))) (2 ^ e)]
  exact Nat.mul_le_mul hnum ((Nat.div_le_self _ _).trans hden)

/-- **The entries of the matrices passed to the [FSG23] oracle**: if every block rank is at most
`D`, they are at most `2^(e (|BV| D + 1))` in absolute value. -/
theorem natAbs_dichotomyMatrices_le {BV : List (Vec n)} {Us : List (List (Vec n))} {h D : ℕ}
    (h2 : 2 ≤ h) (hBV : ∀ v ∈ BV, ∀ a, ht (v a) ≤ h)
    (hUs : ∀ U ∈ Us, ∀ v ∈ U, ∀ a, ht (v a) ≤ h) (hr : ∀ i, blockRank Us i ≤ D)
    (g : Fin (Us.length * (BV.length * rankSum Us))) (r : Fin (rankSum Us * BV.length))
    (c : Fin (BV.length * rankSum Us)) :
    (dichotomyMatrices BV Us g r c).natAbs ≤
      2 ^ (coordsHt BV.length h * (BV.length * D + 1)) := by
  simp only [dichotomyMatrices, Matrix.submatrix_apply, blockMatrix, Matrix.of_apply]
  split_ifs
  · refine (natAbs_inclInt_le h2 hBV hUs _ _ _).trans (Nat.pow_le_pow_right (by norm_num) ?_)
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left _ (hr _)) 1)
  · simp

/-- The exponent of the [FSG23] denominator bound for the matrices of Lemma 7. -/
def cutDenExp (c r R e D : ℕ) : ℕ :=
  c * (2 * r * R + 1) ^ 5 * (e * (r * D + 1) + 2 * r * R + 3)

/-- **Heights of the projector returned by the [FSG23] oracle** for the matrices of Lemma 7
(`ShrunkSubspaceOracle.den`, entries at most `1` by `symm` and `idem`): every entry has height at
most `cutDenExp c |BV| R e D + 2`, `R = Σ rᵢ`, `e = coordsHt |BV| h`, `c` the oracle's constant. -/
theorem ht_run_dichotomyMatrices_le (SO : ShrunkSubspaceOracle) {BV : List (Vec n)}
    {Us : List (List (Vec n))} {h D : ℕ} (h2 : 2 ≤ h) (hBV : ∀ v ∈ BV, ∀ a, ht (v a) ≤ h)
    (hUs : ∀ U ∈ Us, ∀ v ∈ U, ∀ a, ht (v a) ≤ h) (hr : ∀ i, blockRank Us i ≤ D)
    (i j : Fin (BV.length * rankSum Us)) :
    ht (SO.run (dichotomyMatrices BV Us) i j) ≤
      cutDenExp SO.c BV.length (rankSum Us) (coordsHt BV.length h) D + 2 := by
  set M := 2 ^ (coordsHt BV.length h * (BV.length * D + 1)) with hM
  obtain ⟨Dd, hDd₀, hDd, hdvd⟩ := SO.den (dichotomyMatrices BV Us) M fun g r c => by
    rw [Int.abs_eq_natAbs]
    exact_mod_cast natAbs_dichotomyMatrices_le h2 hBV hUs hr g r c
  have habs := abs_apply_le_one_of_symm_idem (SO.symm (dichotomyMatrices BV Us))
    (SO.idem (dichotomyMatrices BV Us)) i j
  refine ht_le_of_abs_le_one_of_den_le habs ((Nat.le_of_dvd hDd₀ (hdvd i j)).trans
    (hDd.trans (Nat.pow_le_pow_right (by norm_num) ?_)))
  -- the exponent
  set K := BV.length * rankSum Us + rankSum Us * BV.length + 1 with hK
  have hK' : 2 * BV.length * rankSum Us + 1 = K := by rw [hK]; ring
  have hlog : Nat.log 2 ((M + 1) * K) + 1 ≤
      coordsHt BV.length h * (BV.length * D + 1) + 2 * BV.length * rankSum Us + 3 := by
    have h₁ : (M + 1) * K < 2 ^ (coordsHt BV.length h * (BV.length * D + 1) + 1 + K) := by
      rw [pow_add, pow_add, pow_one]
      have hK₁ : K < 2 ^ K := Nat.lt_two_pow_self
      have hM₁ : M + 1 ≤ M * 2 := by
        have := Nat.one_le_two_pow (n := coordsHt BV.length h * (BV.length * D + 1))
        rw [← hM] at this
        omega
      calc (M + 1) * K < (M * 2) * 2 ^ K := by
            calc (M + 1) * K ≤ (M * 2) * K := Nat.mul_le_mul_right _ hM₁
              _ < (M * 2) * 2 ^ K := Nat.mul_lt_mul_of_pos_left hK₁ (by positivity)
        _ = M * 2 * 2 ^ K := rfl
    have h₂ := Nat.log_lt_of_lt_pow (by positivity) h₁
    omega
  unfold cutDenExp
  rw [hK']
  exact Nat.mul_le_mul_left _ hlog


/-- Membership in the output of `dichotomyF`: the images of the projector's columns through the
inclusions. -/
theorem exists_eq_blockVec_of_mem_dichotomyF {SO : ShrunkSubspaceOracle} {BV : List (Vec n)}
    {Us : List (List (Vec n))} {v : Vec n} (hv : v ∈ dichotomyF SO BV Us) :
    ∃ c i j, v = blockVec BV Us (fun r => SO.run (dichotomyMatrices BV Us) r c) i j := by
  simp only [dichotomyF, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map] at hv
  obtain ⟨c, i, j, rfl⟩ := hv
  exact ⟨c, i, j, rfl⟩

/-- **Heights of the cut** (proof of Lemma 7: "A projector has entry magnitudes at most one.
Choosing independent columns after applying the inclusions gives the asserted height bound"):
every vector returned by `dichotomyF` has entries of height at most
`D (cutDenExp c |BV| R e D + h + 3) + 2`. -/
theorem ht_mem_dichotomyF_le (SO : ShrunkSubspaceOracle) {BV : List (Vec n)}
    {Us : List (List (Vec n))} {h D : ℕ} (h2 : 2 ≤ h) (hBV : ∀ v ∈ BV, ∀ a, ht (v a) ≤ h)
    (hUs : ∀ U ∈ Us, ∀ v ∈ U, ∀ a, ht (v a) ≤ h) (hr : ∀ i, blockRank Us i ≤ D) {v : Vec n}
    (hv : v ∈ dichotomyF SO BV Us) (a : Fin n) :
    ht (v a) ≤
      D * (cutDenExp SO.c BV.length (rankSum Us) (coordsHt BV.length h) D + h + 3) + 2 := by
  obtain ⟨c, i, j, rfl⟩ := exists_eq_blockVec_of_mem_dichotomyF hv
  set E := cutDenExp SO.c BV.length (rankSum Us) (coordsHt BV.length h) D
  simp only [blockVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have h₁ := ht_sum_le_of_le (s := (Finset.univ : Finset (Fin (blockRank Us i))))
    (f := fun t => SO.run (dichotomyMatrices BV Us) (inEquiv BV Us (j, ⟨i, t⟩)) c *
      (blockBasis Us i).get t a) (h := E + 2 + h) fun t _ => by
      have hx := ht_run_dichotomyMatrices_le SO h2 hBV hUs hr
        (inEquiv BV Us (j, ⟨i, t⟩)) c
      have hy := ht_mem_basisF_le (hUs _ (List.get_mem Us i)) h2 (List.get_mem _ t) a
      have := ht_mul_le (SO.run (dichotomyMatrices BV Us) (inEquiv BV Us (j, ⟨i, t⟩)) c)
        ((blockBasis Us i).get t a)
      omega
  rw [Finset.card_univ, Fintype.card_fin] at h₁
  have h₃ : E + 2 + h + 1 = E + h + 3 := by ring
  rw [h₃] at h₁
  have h₂ : blockRank Us i * (E + h + 3) ≤ D * (E + h + 3) := Nat.mul_le_mul_right _ (hr i)
  omega

/-- The realizations of the vectors returned by `dichotomyF` lie in every real subspace containing
the realizations of the lists `Us` (they are combinations of chosen vectors of the `Us[i]`). -/
theorem realize_mem_of_mem_dichotomyF {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {b : Fin n → E} {S : Submodule ℝ E} (SO : ShrunkSubspaceOracle) {BV : List (Vec n)}
    {Us : List (List (Vec n))} (hUs : ∀ U ∈ Us, ∀ v ∈ U, realize b v ∈ S) {v : Vec n}
    (hv : v ∈ dichotomyF SO BV Us) : realize b v ∈ S := by
  obtain ⟨c, i, j, rfl⟩ := exists_eq_blockVec_of_mem_dichotomyF hv
  rw [blockVec, realize_sum]
  refine S.sum_mem fun t _ => ?_
  rw [realize_smul]
  refine S.smul_mem _ ?_
  have ht : (blockBasis Us i).get t ∈ basisF (Us.get i) := List.get_mem _ t
  refine realize_mem_of_mem_span_rat (hUs _ (List.get_mem Us i)) ?_
  rw [← span_rat_basisF]
  exact subset_span ht

end Cut

/-! ### The cut of a configuration (Step 2) -/

section StarCut

variable {n : ℕ}

/-- The height bound for the cut basis `starCutF` (Lemma 7 at Level F) of a configuration of at most
`A` points spanning at most `D` dimensions, whose points and integral basis `spanBasis` have entries
of height at most `h`; `c` is the constant of [FSG23, Thm. 3.14] (`ShrunkSubspaceOracle.c`). -/
def cutHt (c A D h : ℕ) : ℕ := D * (cutDenExp c D (A * D) (coordsHt D h) D + h + 3) + 2

/-- `h ≤ cutHt c A D h` for `D ≥ 1`. -/
theorem le_cutHt {c A D h : ℕ} (hD : 1 ≤ D) : h ≤ cutHt c A D h := by
  unfold cutHt
  have : h ≤ D * (cutDenExp c D (A * D) (coordsHt D h) D + h + 3) :=
    le_trans (by omega) (Nat.le_mul_of_pos_left _ hD)
  omega

/-- The points of the stars lie in the configuration. -/
theorem mem_of_mem_starListsF {G : Matrix (Fin n) (Fin n) ℚ} {X : List (Vec n)} {rho2 s : ℚ}
    {U : List (Vec n)} (hU : U ∈ starListsF G X rho2 s) {v : Vec n} (hv : v ∈ U) : v ∈ X := by
  obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hU
  rcases List.mem_cons.1 hv with rfl | hv
  · exact List.mem_of_mem_filter hz
  · exact (mem_neighborsF.1 hv).1

/-- There are at most `|X|` stars. -/
theorem length_starListsF_le (G : Matrix (Fin n) (Fin n) ℚ) (X : List (Vec n)) (rho2 s : ℚ) :
    (starListsF G X rho2 s).length ≤ X.length := by
  rw [starListsF, List.length_map]
  exact List.length_filter_le _ _

/-- `cutDenExp` is monotone in the dimensions, the rank sum and the coordinate height. -/
theorem cutDenExp_mono {c r r' R R' e e' D : ℕ} (hr : r ≤ r') (hR : R ≤ R') (he : e ≤ e') :
    cutDenExp c r R e D ≤ cutDenExp c r' R' e' D := by
  unfold cutDenExp
  gcongr

/-- `coordsHt` is monotone. -/
theorem coordsHt_mono {r r' h h' : ℕ} (hr : r ≤ r') (hh : h ≤ h') :
    coordsHt r h ≤ coordsHt r' h' := by
  unfold coordsHt
  gcongr

/-- **Heights of the cut basis** of Step 2 (Lemma 7 at Level F, through the [FSG23] projector):
for a configuration `X` of at most `A` points whose entries, and those of `spanBasis HO X`, have
height at most `h ≥ 2`, if `spanBasis HO X` and every star basis have at most `D` vectors, every
vector of `starCutF SO HO G X rho2` has entries of height at most `cutHt c A D h`. -/
theorem ht_mem_starCutF_le (SO : ShrunkSubspaceOracle) (HO : HermiteOracle)
    {G : Matrix (Fin n) (Fin n) ℚ} {X : List (Vec n)} {rho2 : ℚ} {A D h : ℕ} (h2 : 2 ≤ h)
    (hA : X.length ≤ A) (hXH : ∀ x ∈ X, ∀ a, ht (x a) ≤ h)
    (hBVH : ∀ v ∈ spanBasis HO X, ∀ a, ht (v a) ≤ h) (hBV : (spanBasis HO X).length ≤ D)
    (hr : ∀ i, blockRank (starListsF G X rho2 (thresholdF G X rho2)) i ≤ D) {w : Vec n}
    (hw : w ∈ starCutF SO HO G X rho2) (a : Fin n) : ht (w a) ≤ cutHt SO.c A D h := by
  set Us := starListsF G X rho2 (thresholdF G X rho2)
  have hUs : ∀ U ∈ Us, ∀ v ∈ U, ∀ a, ht (v a) ≤ h := fun U hU v hv a =>
    hXH v (mem_of_mem_starListsF hU hv) a
  have hR : rankSum Us ≤ A * D := by
    calc rankSum Us = ∑ i, blockRank Us i := rfl
      _ ≤ ∑ _i : Fin Us.length, D := Finset.sum_le_sum fun i _ => hr i
      _ = Us.length * D := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      _ ≤ A * D := Nat.mul_le_mul_right _ ((length_starListsF_le G X rho2 _).trans hA)
  have hbound : D * (cutDenExp SO.c (spanBasis HO X).length (rankSum Us)
      (coordsHt (spanBasis HO X).length h) D + h + 3) + 2 ≤ cutHt SO.c A D h := by
    unfold cutHt
    have := cutDenExp_mono (c := SO.c) (D := D) hBV hR (coordsHt_mono hBV (le_refl h))
    gcongr
  have h2' : 2 ≤ cutHt SO.c A D h := by unfold cutHt; omega
  refine ht_mem_basisF_le (fun v hv a => ?_) h2' hw a
  exact (ht_mem_dichotomyF_le SO h2 hBVH hUs hr hv a).trans hbound

end StarCut

/-! ### The bases of the lattice restarts of a configuration (Steps 3–5) -/

section RestartBases

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Module ℚ E] [IsScalarTower ℚ ℝ E] {Q : Submodule ℚ E} {n : ℕ} {b : Fin n → E}
  {G : Matrix (Fin n) (Fin n) ℚ}

omit [FiniteDimensional ℝ E] [Module ℚ E] [IsScalarTower ℚ ℝ E] in
/-- The entries of the tuples `w` of Step 5 lie in the list of candidates. -/
theorem mem_of_mem_injTuplesF {α : Type*} [DecidableEq α] :
    ∀ {k : ℕ} {Z t : List α}, t ∈ injTuplesF k Z → ∀ x ∈ t, x ∈ Z
  | 0, Z, t, ht, x, hx => by
    simp only [injTuplesF, List.mem_singleton] at ht
    subst ht
    exact absurd hx List.not_mem_nil
  | k + 1, Z, t, ht, x, hx => by
    simp only [injTuplesF, List.mem_flatMap, List.mem_map] at ht
    obtain ⟨w, hw, t', ht', rfl⟩ := ht
    rcases List.mem_cons.1 hx with rfl | hx
    · exact hw
    · exact List.mem_of_mem_erase (mem_of_mem_injTuplesF ht' x hx)

omit [FiniteDimensional ℝ E] [Module ℚ E] [IsScalarTower ℚ ℝ E] in
/-- The concatenated stars of pivots of `X` lie in `X`. -/
theorem mem_of_mem_starsOfF {X zs : List (Vec n)} {rho2 s : ℚ} (hzs : ∀ z ∈ zs, z ∈ X)
    {v : Vec n} (hv : v ∈ starsOfF G X rho2 s zs) : v ∈ X := by
  obtain ⟨z, hz, hv⟩ := List.mem_flatMap.1 hv
  rcases List.mem_cons.1 hv with rfl | hv
  · exact hzs _ hz
  · exact (mem_neighborsF.1 hv).1

omit [FiniteDimensional ℝ E] [Module ℚ E] [IsScalarTower ℚ ℝ E] in
/-- The length of a projection basis is at most that of the generating list. -/
theorem length_projBasis_le' (HO : HermiteOracle) (B W : List (Vec n)) :
    (projBasis HO G B W).length ≤ B.length :=
  (length_spanBasis_le HO _).trans (le_of_eq (List.length_map _))

/-- **Step 3, section basis** (`K₁ = ℤX ∩ ⟨W⟩`): with `m = n² D`, if `G`, `spanBasis X` (at most `D`
vectors) and `W` (at most `D` vectors) have entries of height at most `h`, the basis has entries
of height at most `633 m¹⁰ (h + 1)` (Lemma 1). -/
theorem ht_mem_sectionBasis_restart_le (N : HNFOracle) {X W : List (Vec n)} {h D : ℕ}
    (hn : 1 ≤ n) (hD : 1 ≤ D) (hG : ∀ i j, ht (G i j) ≤ h)
    (hBV : ∀ v ∈ spanBasis N.toHermiteOracle X, ∀ a, ht (v a) ≤ h)
    (hBVlen : (spanBasis N.toHermiteOracle X).length ≤ D) (hW : ∀ w ∈ W, ∀ a, ht (w a) ≤ h)
    (hWlen : W.length ≤ D) {y : Vec n}
    (hy : y ∈ sectionBasis N.toHermiteOracle G (spanBasis N.toHermiteOracle X) W) (a : Fin n) :
    ht (y a) ≤ 633 * (n * n * D) ^ 10 * (h + 1) := by
  have hm : n * n ≤ n * n * D := Nat.le_mul_of_pos_right _ hD
  have hl : ∀ k, k ≤ D → k * n ≤ n * n * D := fun k hk =>
    calc k * n ≤ D * n := Nat.mul_le_mul_right _ hk
      _ = 1 * n * D := by ring
      _ ≤ n * n * D := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hn)
  exact ht_sectionBasis_le_poly N hm (hl _ hBVlen) (hl _ hWlen) hG hBV hW hy a

/-- **Step 3, projection basis** (`K₂ = π_{W⊥} ℤX`): under the hypotheses of
`ht_mem_sectionBasis_restart_le`, entries of height at most `102 m⁶ (h + 1)`, `m = n² D`. -/
theorem ht_mem_projBasis_restart_le (N : HNFOracle) {X W : List (Vec n)} {h D : ℕ}
    (hn : 1 ≤ n) (hD : 1 ≤ D) (hG : ∀ i j, ht (G i j) ≤ h)
    (hBV : ∀ v ∈ spanBasis N.toHermiteOracle X, ∀ a, ht (v a) ≤ h)
    (hBVlen : (spanBasis N.toHermiteOracle X).length ≤ D) (hW : ∀ w ∈ W, ∀ a, ht (w a) ≤ h)
    (hWlen : W.length ≤ D) {y : Vec n}
    (hy : y ∈ projBasis N.toHermiteOracle G (spanBasis N.toHermiteOracle X) W) (a : Fin n) :
    ht (y a) ≤ 102 * (n * n * D) ^ 6 * (h + 1) := by
  have hm : n * n ≤ n * n * D := Nat.le_mul_of_pos_right _ hD
  have hl : ∀ k, k ≤ D → k * n ≤ n * n * D := fun k hk =>
    calc k * n ≤ D * n := Nat.mul_le_mul_right _ hk
      _ = 1 * n * D := by ring
      _ ≤ n * n * D := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hn)
  exact ht_projBasis_le_poly N hm (hl _ hBVlen) (hl _ hWlen) hG hBV hW hy a

/-- The height bound of the label lattice basis of Step 4 (`ℤY`, `Y = π_E X`) for at most `A`
points, `m = n² D`: small side `102 m⁶ (h + 1)`, labels `32 m⁴ (· + 1)`, integral basis
`3 (A n)² (· + 1)`. -/
def labelBasisHt (n A D h : ℕ) : ℕ :=
  3 * (A * n) ^ 2 * (32 * (n * n * D) ^ 4 * (102 * (n * n * D) ^ 6 * (h + 1) + 1) + 1)

/-- **Step 4, label lattice basis** (`spanBasis` of the labels `Y = π_E X`, `E` the small side of
the cut): if `G`, `X` (at most `A` points), `spanBasis X` (at most `D` vectors) and the cut basis
`W` (at most `D` vectors) have entries of height at most `h`, the basis has entries of height at
most `labelBasisHt n A D h`. -/
theorem ht_mem_labelBasis_le (N : HNFOracle) {X W : List (Vec n)} {h A D : ℕ} (hn : 1 ≤ n)
    (hD : 1 ≤ D) (hG : ∀ i j, ht (G i j) ≤ h) (hX : ∀ x ∈ X, ∀ a, ht (x a) ≤ h)
    (hA : X.length ≤ A) (hBV : ∀ v ∈ spanBasis N.toHermiteOracle X, ∀ a, ht (v a) ≤ h)
    (hBVlen : (spanBasis N.toHermiteOracle X).length ≤ D) (hW : ∀ w ∈ W, ∀ a, ht (w a) ≤ h)
    (hWlen : W.length ≤ D) {y : Vec n}
    (hy : y ∈ spanBasis N.toHermiteOracle (labelsF G (smallSideF N.toHermiteOracle G X W) X))
    (a : Fin n) : ht (y a) ≤ labelBasisHt n A D h := by
  set m := n * n * D with hm
  set hE := 102 * m ^ 6 * (h + 1) with hhE
  have hm₁ : 1 ≤ m := le_trans (Nat.mul_le_mul hn hn) (Nat.le_mul_of_pos_right _ hD)
  have hhE₁ : h ≤ hE := le_trans (Nat.le_succ h)
    (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by norm_num) (Nat.pow_pos hm₁)))
  have hl : ∀ k, k ≤ D → k * n ≤ m := fun k hk =>
    calc k * n ≤ D * n := Nat.mul_le_mul_right _ hk
      _ = 1 * n * D := by ring
      _ ≤ n * n * D := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hn)
  -- the small side
  set Eb := smallSideF N.toHermiteOracle G X W with hEb
  have hEbH : ∀ v ∈ Eb, ∀ a, ht (v a) ≤ hE := by
    intro v hv a
    rw [hEb, smallSideF] at hv
    split_ifs at hv
    · exact (hW v hv a).trans hhE₁
    · exact ht_mem_projBasis_restart_le N hn hD hG hBV hBVlen hW hWlen hv a
  have hEblen : Eb.length ≤ D := by
    rw [hEb, smallSideF]
    split_ifs
    · exact hWlen
    · exact (length_projBasis_le' _ _ _).trans hBVlen
  -- the labels
  have hYH : ∀ v ∈ labelsF G Eb X, ∀ a, ht (v a) ≤ 32 * m ^ 4 * (hE + 1) := by
    intro v hv a
    rw [labelsF, List.mem_dedup] at hv
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hv
    exact ht_projF_le_poly (Nat.le_mul_of_pos_right _ hD) (hl _ hEblen)
      (fun i j => (hG i j).trans hhE₁) hEbH (fun a => (hX x hx a).trans hhE₁) a
  have hYlen : (labelsF G Eb X).length * n ≤ A * n := by
    refine Nat.mul_le_mul_right _ ?_
    rw [labelsF]
    exact (List.dedup_sublist _).length_le.trans ((List.length_map _).le.trans hA)
  exact ht_spanBasis_le_poly N hYlen hYH hy a

/-- The height bound of the star lattice bases of Step 5 (`π_{U⊥} ℤX`), `m = n² D`. -/
def starBasisHt (n D h : ℕ) : ℕ := 3 * (D * n) ^ 2 * (33 * (n * n * D) ^ 4 * (h + 1) + 1)

/-- **Step 5, star lattice bases** (`L_w = π_{U⊥} J` with `U` spanned by the stars of the pivots
`zs` of `X`): if `G`, `X` and `spanBasis X` (at most `D` vectors) have entries of height at most
`h ≥ 2` and the stars span at most `D` dimensions (through `basisF`), the basis has entries of
height at most `starBasisHt n D h`, whatever the number of star points (span invariance of the
projection). -/
theorem ht_mem_starBasis_le (N : HNFOracle) (hQ : IsRationalForm Q)
    (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ)) (hbQ : ∀ i, b i ∈ Q) (hbli : LinearIndependent ℝ b)
    {X zs : List (Vec n)} {rho2 s : ℚ} {h D : ℕ} (hn : 1 ≤ n) (hD : 1 ≤ D) (h2 : 2 ≤ h)
    (hG : ∀ i j, ht (G i j) ≤ h) (hX : ∀ x ∈ X, ∀ a, ht (x a) ≤ h)
    (hBV : ∀ v ∈ spanBasis N.toHermiteOracle X, ∀ a, ht (v a) ≤ h)
    (hBVlen : (spanBasis N.toHermiteOracle X).length ≤ D) (hzs : ∀ z ∈ zs, z ∈ X)
    (hrank : (basisF (starsOfF G X rho2 s zs)).length ≤ D) {y : Vec n}
    (hy : y ∈ projBasis N.toHermiteOracle G (spanBasis N.toHermiteOracle X)
      (starsOfF G X rho2 s zs)) (a : Fin n) : ht (y a) ≤ starBasisHt n D h := by
  set Us := starsOfF G X rho2 s zs
  set BV := spanBasis N.toHermiteOracle X
  have hl : ∀ k, k ≤ D → k * n ≤ n * n * D := fun k hk =>
    calc k * n ≤ D * n := Nat.mul_le_mul_right _ hk
      _ = 1 * n * D := by ring
      _ ≤ n * n * D := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hn)
  have heq : BV.map (projAwayF G Us) = BV.map (projAwayF G (basisF Us)) := by
    refine List.map_congr_left fun x _ => ?_
    rw [projAwayF, projAwayF, projF_eq_of_span_rat_eq hQ hb hbQ hbli (span_rat_basisF Us).symm]
  rw [projBasis, heq] at hy
  have hUsH : ∀ v ∈ basisF Us, ∀ a, ht (v a) ≤ h := fun v hv a =>
    ht_mem_basisF_le (fun u hu a => hX u (mem_of_mem_starsOfF hzs hu) a) h2 hv a
  have hPH : ∀ v ∈ BV.map (projAwayF G (basisF Us)), ∀ a,
      ht (v a) ≤ 33 * (n * n * D) ^ 4 * (h + 1) := by
    intro v hv a
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hv
    exact ht_projAwayF_le_poly (Nat.le_mul_of_pos_right _ hD) (hl _ hrank) hG hUsH (hBV x hx) a
  have hlen : (BV.map (projAwayF G (basisF Us))).length * n ≤ D * n := by
    rw [List.length_map]
    exact Nat.mul_le_mul_right _ hBVlen
  exact ht_spanBasis_le_poly N hlen hPH hy a

end RestartBases

/-! ### The lattice restarts of a block -/

section BlockRestarts

variable {n n' : ℕ} (PF : PointFilter) (MO : MembershipOracle) (HO : HermiteOracle)
  (VO : VoronoiOracle) (SO : ShrunkSubspaceOracle) (G : Matrix (Fin n) (Fin n) ℚ)
  (G' : Matrix (Fin n') (Fin n') ℚ) (B : List (Vec n)) (B' : List (Vec n'))

/-- **The lattice restarts made in a block** (Lemma 20: "every lattice restart within this block"):
the lattice calls `L(ℤC, ℤC')` made by the finite calls of the block of `L(ℤB, ℤB')` (for any
solvers), at the call sites of `shellStepF`/`execShellNode`: Step 3's section and projection
lattices `ℤX ∩ ⟨W⟩`, `π_{W⊥} ℤX` (`sectionBasis`, `projBasis`), Step 4's label lattice `ℤY`
(`step4LatticeArgsF`), and Step 5's star lattices `π_{U⊥} ℤX` at the executed tuples
(`step5LatticeArgsF`, `step5TuplesF`). -/
inductive BlockRestart : List (Vec n) → List (Vec n') → Prop
  /-- Step 3, the section lattices. -/
  | cut3sec {D : ℕ} {X : List (Vec n)} {ρ : ℚ} {X' : List (Vec n')} {ρ' : ℚ}
      {W : List (Vec n)} {W' : List (Vec n')} (h : BlockFinite PF HO VO SO G G' B B' D X ρ X' ρ')
      (hbr : branchF SO HO D G G' X X' ρ ρ' = .cut3 W W') :
      BlockRestart (sectionBasis HO G (spanBasis HO X) W) (sectionBasis HO G' (spanBasis HO X') W')
  /-- Step 3, the projection lattices. -/
  | cut3proj {D : ℕ} {X : List (Vec n)} {ρ : ℚ} {X' : List (Vec n')} {ρ' : ℚ}
      {W : List (Vec n)} {W' : List (Vec n')} (h : BlockFinite PF HO VO SO G G' B B' D X ρ X' ρ')
      (hbr : branchF SO HO D G G' X X' ρ ρ' = .cut3 W W') :
      BlockRestart (projBasis HO G (spanBasis HO X) W) (projBasis HO G' (spanBasis HO X') W')
  /-- Step 4, the label lattices. -/
  | cut4 {D : ℕ} {X : List (Vec n)} {ρ : ℚ} {X' : List (Vec n')} {ρ' : ℚ}
      {W : List (Vec n)} {W' : List (Vec n')} (h : BlockFinite PF HO VO SO G G' B B' D X ρ X' ρ')
      (hbr : branchF SO HO D G G' X X' ρ ρ' = .cut4 W W') :
      BlockRestart (step4LatticeArgsF HO G G' X X' W W').1 (step4LatticeArgsF HO G G' X X' W W').2
  /-- Step 5, the star lattices. -/
  | star (S : List (Vec n) → List (Vec n') → Option (CosetF n n')) {D : ℕ} {X : List (Vec n)}
      {ρ : ℚ} {X' : List (Vec n')} {ρ' : ℚ} {ws : List (Vec n')}
      (h : BlockFinite PF HO VO SO G G' B B' D X ρ X' ρ')
      (hbr : branchF SO HO D G G' X X' ρ ρ' = .stars)
      (hws : ws ∈ step5TuplesF PF MO HO S G G' X X' ρ ρ' (greedyPivotsF G X ρ)) :
      BlockRestart (step5LatticeArgsF HO G G' X X' ρ ρ' (greedyPivotsF G X ρ) ws).1
        (step5LatticeArgsF HO G G' X X' ρ ρ' (greedyPivotsF G X ρ) ws).2

variable {PF MO HO VO SO G G' B B'}

/-- A block with a finite call has bases of equal length (the rank test of Algorithm 1.1 passed). -/
theorem BlockFinite.length_eq {D : ℕ} {X : List (Vec n)} {ρ : ℚ} {X' : List (Vec n')} {ρ' : ℚ}
    (h : BlockFinite PF HO VO SO G G' B B' D X ρ X' ρ') : B.length = B'.length := by
  induction h with
  | chain S hmem =>
    by_contra hne
    rw [latticeStepCallsF, ite_eq_right hne] at hmem
    exact List.not_mem_nil hmem
  | fiber _ _ _ _ ih => exact ih
  | level _ _ _ ih => exact ih

/-- **The standing hypotheses hold at the finite calls of a block** (`ShellCallInv`: duplicate-free
spherical configurations, centered when small): the shells of the chain (`shellCallInv_shellOf`)
and the centered fibers and levels (`shellCallInv_centeredF`). -/
theorem BlockFinite.shellCallInv {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Module ℚ E] [IsScalarTower ℚ ℝ E] [DecidableEq E]
    {Q Q' : Submodule ℚ E} {b : Fin n → E} {b' : Fin n' → E} (hQ : IsRationalForm Q)
    (hQ' : IsRationalForm Q') (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ))
    (hb' : ∀ i j, ⟪b' i, b' j⟫ = (G' i j : ℝ)) (hbQ : ∀ i, b i ∈ Q) (hbQ' : ∀ i, b' i ∈ Q')
    (hbli : LinearIndependent ℝ b) (hbli' : LinearIndependent ℝ b')
    (hB : LinearIndependent ℚ B.get) (hB' : LinearIndependent ℚ B'.get) {D : ℕ}
    {X : List (Vec n)} {ρ : ℚ} {X' : List (Vec n')} {ρ' : ℚ}
    (h : BlockFinite PF HO VO SO G G' B B' D X ρ X' ρ') : ShellCallInv b b' G G' X ρ X' ρ' := by
  induction h with
  | chain S hmem =>
    have hz := (latticeStepCallsF_isPrefix HO VO S G G' B B').subset hmem
    obtain ⟨h₁, h₂⟩ := List.of_mem_zip hz
    obtain ⟨B₀, hB₀, hne, -, he⟩ := exists_of_mem_shellChainF HO VO hQ hb hbQ hbli hB h₁
    obtain ⟨B₀', hB₀', hne', -, he'⟩ := exists_of_mem_shellChainF HO VO hQ' hb' hbQ' hbli' hB' h₂
    simp only [Prod.mk.injEq] at he he'
    obtain ⟨rfl, rfl⟩ := he
    obtain ⟨rfl, rfl⟩ := he'
    exact shellCallInv_shellOf VO hb hb' hbli hbli' hB₀ hB₀' hne
  | fiber L _ _ _ ih =>
    exact shellCallInv_centeredF hQ hQ' hb hb' hbQ hbQ' (ih.nodup.filter _) (ih.nodup'.filter _)
      (fun x hx => ih.form_eq x (List.mem_of_mem_filter hx))
      (fun x hx => ih.form_eq' x (List.mem_of_mem_filter hx))
  | level _ _ _ ih =>
    exact shellCallInv_centeredF hQ hQ' hb hb' hbQ hbQ' (ih.nodup.filter _) (ih.nodup'.filter _)
      (fun x hx => ih.form_eq x (List.mem_of_mem_filter hx))
      (fun x hx => ih.form_eq' x (List.mem_of_mem_filter hx))

/-- A block with a finite call has a nonempty basis. -/
theorem BlockFinite.one_le_length {D : ℕ} {X : List (Vec n)} {ρ : ℚ} {X' : List (Vec n')}
    {ρ' : ℚ} (h : BlockFinite PF HO VO SO G G' B B' D X ρ X' ρ') : 1 ≤ B.length := by
  induction h with
  | chain S hmem =>
    by_contra h0
    have h0' : B.length = 0 := by omega
    rw [latticeStepCallsF] at hmem
    split_ifs at hmem with hlen
    · rw [h0'] at hmem
      exact List.not_mem_nil hmem
    · exact List.not_mem_nil hmem
  | fiber _ _ _ _ ih => exact ih
  | level _ _ _ ih => exact ih

end BlockRestarts

/-! ### Heights and ranks of the lattice restarts of a block -/

section RestartHeights

/-- The number of points of a block configuration is at most `blockA D = 2 (2^D − 1)`. -/
def blockA (D : ℕ) : ℕ := 2 * (2 ^ D - 1)

/-- The height bound for the points of a block configuration and for the entries of its integral
basis `spanBasis` (Lemma 1 with `|X| ≤ blockA D`). -/
def blockSpanHt (n D H : ℕ) : ℕ := 3 * (blockA D * n) ^ 2 * (blockPtHt n D H + 1)

/-- The height bound for the cut bases of a block (Lemma 7 through [FSG23], constant `c`). -/
def blockCutHt (c n D H : ℕ) : ℕ := cutHt c (blockA D) D (blockSpanHt n D H)

/-- **The height bound of Lemma 20 for the lattice restarts of a block** of rank `D` (entries of
the restart bases): Steps 3 (`633 m¹⁰ (h + 1)`, `m = n² D`), 4 (`labelBasisHt`) and 5
(`starBasisHt`) at `h = blockCutHt c n D H`. -/
def restartHt (c n D H : ℕ) : ℕ :=
  633 * (n * n * D) ^ 10 * (blockCutHt c n D H + 1) +
    labelBasisHt n (blockA D) D (blockCutHt c n D H) + starBasisHt n D (blockCutHt c n D H)

/-- `1 ≤ blockA D` for `D ≥ 1`. -/
theorem one_le_blockA {D : ℕ} (hD : 1 ≤ D) : 1 ≤ blockA D := by
  unfold blockA
  have : 2 ≤ 2 ^ D := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ D := Nat.pow_le_pow_right (by norm_num) hD
  omega

/-- `blockPtHt n D H ≤ blockSpanHt n D H` for `n, D ≥ 1`. -/
theorem blockPtHt_le_blockSpanHt {n D : ℕ} (hn : 1 ≤ n) (hD : 1 ≤ D) (H : ℕ) :
    blockPtHt n D H ≤ blockSpanHt n D H := by
  unfold blockSpanHt
  have h₁ : 1 ≤ blockA D * n := Nat.mul_le_mul (one_le_blockA hD) hn
  have h₂ : 1 ≤ 3 * (blockA D * n) ^ 2 := by
    have := Nat.one_le_pow 2 _ h₁
    omega
  calc blockPtHt n D H ≤ blockPtHt n D H + 1 := Nat.le_succ _
    _ ≤ 3 * (blockA D * n) ^ 2 * (blockPtHt n D H + 1) := Nat.le_mul_of_pos_left _ h₂

/-- `2 ≤ blockSpanHt n D H` for `n, D ≥ 1`. -/
theorem two_le_blockSpanHt {n D : ℕ} (hn : 1 ≤ n) (hD : 1 ≤ D) (H : ℕ) :
    2 ≤ blockSpanHt n D H := by
  have h₁ := blockPtHt_le_blockSpanHt hn hD H
  have h₂ : 2 ≤ blockPtHt n D H := (two_le_chainProjHt n D H).trans (chainProjHt_le_blockPtHt n D H)
  omega

/-- `blockSpanHt n D H ≤ blockCutHt c n D H` for `D ≥ 1`. -/
theorem blockSpanHt_le_blockCutHt {c n D : ℕ} (hD : 1 ≤ D) (H : ℕ) :
    blockSpanHt n D H ≤ blockCutHt c n D H :=
  le_cutHt hD

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Module ℚ E] [IsScalarTower ℚ ℝ E] {Q : Submodule ℚ E} {n : ℕ} {b : Fin n → E}
  {G : Matrix (Fin n) (Fin n) ℚ} {VO : VoronoiOracle} {B X : List (Vec n)}

/-- A real subspace of dimension at most `|B|` contains the realizations of a block
configuration. -/
theorem IsBlockPts.exists_span {HO : HermiteOracle} (hQ : IsRationalForm Q)
    (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ)) (hbQ : ∀ i, b i ∈ Q) (hbli : LinearIndependent ℝ b)
    (hB : LinearIndependent ℚ B.get) (hX : IsBlockPts HO VO G B X) :
    ∃ S : Submodule ℝ E, (∀ x ∈ X, realize b x ∈ S) ∧ Module.finrank ℝ S ≤ B.length := by
  obtain ⟨i, hi⟩ := hX.realize_mem_span hQ hb hbQ
  exact ⟨_, hi, (finrank_span_realize_shellOf_le (VO := VO) hb hbli
    (linearIndependent_chainBasisF (G := G) HO VO hB i)).trans (length_chainBasisF_le HO VO G B i)⟩

/-- **The data of a block configuration used by its lattice restarts** (with a Hermite normal form
oracle `N`): at most `blockA D` points; points and integral basis entries of height at most
`blockSpanHt n D H`; an integral basis of at most `D` vectors; and at most `D` vectors in `basisF`
of any list of points of `X`. -/
theorem IsBlockPts.restart_facts (N : HNFOracle) (hQ : IsRationalForm Q)
    (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ)) (hbQ : ∀ i, b i ∈ Q) (hbli : LinearIndependent ℝ b)
    (hB : LinearIndependent ℚ B.get) {H : ℕ} (hG : ∀ i j, ht (G i j) ≤ H)
    (hBH : ∀ x ∈ B, ∀ j, ht (x j) ≤ H) (hX : IsBlockPts N.toHermiteOracle VO G B X)
    (hn : 1 ≤ n) (hD : 1 ≤ B.length) :
    X.length ≤ blockA B.length ∧ (∀ x ∈ X, ∀ a, ht (x a) ≤ blockSpanHt n B.length H) ∧
      (∀ v ∈ spanBasis N.toHermiteOracle X, ∀ a, ht (v a) ≤ blockSpanHt n B.length H) ∧
      (spanBasis N.toHermiteOracle X).length ≤ B.length ∧
      ∀ L : List (Vec n), (∀ v ∈ L, v ∈ X) → (basisF L).length ≤ B.length := by
  obtain ⟨S, hS, hSD⟩ := hX.exists_span hQ hb hbQ hbli hB
  have hA : X.length ≤ blockA B.length := hX.length_le hb hbli hB
  have hXH : ∀ x ∈ X, ∀ a, ht (x a) ≤ blockPtHt n B.length H := fun x hx a =>
    hX.ht_le hQ hb hbQ hbli hB hG hBH hx a
  refine ⟨hA, fun x hx a => (hXH x hx a).trans (blockPtHt_le_blockSpanHt hn hD H), ?_, ?_, ?_⟩
  · intro v hv a
    exact ht_spanBasis_le_poly N (Nat.mul_le_mul_right _ hA) hXH hv a
  · rw [length_spanBasis N.toHermiteOracle hbli X, latticeOf, latticeSpan_closure]
    refine le_trans (Submodule.finrank_mono (span_le.2 ?_)) hSD
    rintro _ ⟨x, hx, rfl⟩
    exact hS x hx
  · intro L hL
    exact (length_basisF_le_finrank hbli fun v hv => hS v (hL v hv)).trans hSD

/-- **The cut basis of a block configuration** (Step 2): entries of height at most
`blockCutHt c n D H` and at most `D` vectors. -/
theorem IsBlockPts.starCutF_facts (N : HNFOracle) (SO : ShrunkSubspaceOracle)
    (hQ : IsRationalForm Q) (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ)) (hbQ : ∀ i, b i ∈ Q)
    (hbli : LinearIndependent ℝ b) (hB : LinearIndependent ℚ B.get) {H : ℕ}
    (hG : ∀ i j, ht (G i j) ≤ H) (hBH : ∀ x ∈ B, ∀ j, ht (x j) ≤ H)
    (hX : IsBlockPts N.toHermiteOracle VO G B X) (hn : 1 ≤ n) (hD : 1 ≤ B.length) (ρ : ℚ) :
    (∀ w ∈ starCutF SO N.toHermiteOracle G X ρ, ∀ a, ht (w a) ≤ blockCutHt SO.c n B.length H) ∧
      (starCutF SO N.toHermiteOracle G X ρ).length ≤ B.length := by
  obtain ⟨hA, hXH, hBVH, hBV, hbasis⟩ := hX.restart_facts N hQ hb hbQ hbli hB hG hBH hn hD
  obtain ⟨S, hS, hSD⟩ := hX.exists_span hQ hb hbQ hbli hB
  refine ⟨fun w hw a => ?_, ?_⟩
  · refine ht_mem_starCutF_le SO N.toHermiteOracle (two_le_blockSpanHt hn hD H) hA hXH hBVH hBV
      (fun i => ?_) hw a
    exact hbasis _ fun v hv => mem_of_mem_starListsF (List.get_mem _ i) hv
  · refine (length_basisF_le_finrank hbli fun v hv => ?_).trans hSD
    exact realize_mem_of_mem_dichotomyF SO (fun U hU v hv => hS v (mem_of_mem_starListsF hU hv)) hv

/-- **Step 3 restarts of a block configuration** (section lattice): entries of height at most
`restartHt c n D H`. -/
theorem IsBlockPts.ht_sectionBasis_le (N : HNFOracle) (SO : ShrunkSubspaceOracle)
    (hQ : IsRationalForm Q) (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ)) (hbQ : ∀ i, b i ∈ Q)
    (hbli : LinearIndependent ℝ b) (hB : LinearIndependent ℚ B.get) {H : ℕ}
    (hG : ∀ i j, ht (G i j) ≤ H) (hBH : ∀ x ∈ B, ∀ j, ht (x j) ≤ H)
    (hX : IsBlockPts N.toHermiteOracle VO G B X) (hD : 1 ≤ B.length) (ρ : ℚ) {y : Vec n}
    (hy : y ∈ sectionBasis N.toHermiteOracle G (spanBasis N.toHermiteOracle X)
      (starCutF SO N.toHermiteOracle G X ρ)) (a : Fin n) :
    ht (y a) ≤ restartHt SO.c n B.length H := by
  have hn : 1 ≤ n := Fin.pos a
  obtain ⟨hA, hXH, hBVH, hBV, hbasis⟩ := hX.restart_facts N hQ hb hbQ hbli hB hG hBH hn hD
  obtain ⟨hW, hWlen⟩ := hX.starCutF_facts N SO hQ hb hbQ hbli hB hG hBH hn hD ρ
  have hsc := blockSpanHt_le_blockCutHt (c := SO.c) (n := n) hD H
  have hGc : ∀ i j, ht (G i j) ≤ blockCutHt SO.c n B.length H := fun i j =>
    (hG i j).trans ((le_blockPtHt n B.length H).trans
      ((blockPtHt_le_blockSpanHt hn hD H).trans hsc))
  refine (ht_mem_sectionBasis_restart_le N hn hD hGc (fun v hv a => (hBVH v hv a).trans hsc) hBV
    hW hWlen hy a).trans ?_
  unfold restartHt
  omega

/-- **Step 3 restarts of a block configuration** (projection lattice): entries of height at most
`restartHt c n D H`. -/
theorem IsBlockPts.ht_projBasis_le (N : HNFOracle) (SO : ShrunkSubspaceOracle)
    (hQ : IsRationalForm Q) (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ)) (hbQ : ∀ i, b i ∈ Q)
    (hbli : LinearIndependent ℝ b) (hB : LinearIndependent ℚ B.get) {H : ℕ}
    (hG : ∀ i j, ht (G i j) ≤ H) (hBH : ∀ x ∈ B, ∀ j, ht (x j) ≤ H)
    (hX : IsBlockPts N.toHermiteOracle VO G B X) (hD : 1 ≤ B.length) (ρ : ℚ) {y : Vec n}
    (hy : y ∈ projBasis N.toHermiteOracle G (spanBasis N.toHermiteOracle X)
      (starCutF SO N.toHermiteOracle G X ρ)) (a : Fin n) :
    ht (y a) ≤ restartHt SO.c n B.length H := by
  have hn : 1 ≤ n := Fin.pos a
  obtain ⟨hA, hXH, hBVH, hBV, hbasis⟩ := hX.restart_facts N hQ hb hbQ hbli hB hG hBH hn hD
  obtain ⟨hW, hWlen⟩ := hX.starCutF_facts N SO hQ hb hbQ hbli hB hG hBH hn hD ρ
  have hsc := blockSpanHt_le_blockCutHt (c := SO.c) (n := n) hD H
  have hGc : ∀ i j, ht (G i j) ≤ blockCutHt SO.c n B.length H := fun i j =>
    (hG i j).trans ((le_blockPtHt n B.length H).trans
      ((blockPtHt_le_blockSpanHt hn hD H).trans hsc))
  refine (ht_mem_projBasis_restart_le N hn hD hGc (fun v hv a => (hBVH v hv a).trans hsc) hBV
    hW hWlen hy a).trans ?_
  have hm : 1 ≤ n * n * B.length := le_trans (Nat.mul_le_mul hn hn) (Nat.le_mul_of_pos_right _ hD)
  have h₁ : 102 * (n * n * B.length) ^ 6 * (blockCutHt SO.c n B.length H + 1) ≤
      633 * (n * n * B.length) ^ 10 * (blockCutHt SO.c n B.length H + 1) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_right hm (by norm_num)))
  unfold restartHt
  omega

/-- **Step 4 restarts of a block configuration** (label lattice): entries of height at most
`restartHt c n D H`. -/
theorem IsBlockPts.ht_labelBasis_le (N : HNFOracle) (SO : ShrunkSubspaceOracle)
    (hQ : IsRationalForm Q) (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ)) (hbQ : ∀ i, b i ∈ Q)
    (hbli : LinearIndependent ℝ b) (hB : LinearIndependent ℚ B.get) {H : ℕ}
    (hG : ∀ i j, ht (G i j) ≤ H) (hBH : ∀ x ∈ B, ∀ j, ht (x j) ≤ H)
    (hX : IsBlockPts N.toHermiteOracle VO G B X) (hD : 1 ≤ B.length) (ρ : ℚ) {y : Vec n}
    (hy : y ∈ spanBasis N.toHermiteOracle
      (labelsF G (smallSideF N.toHermiteOracle G X (starCutF SO N.toHermiteOracle G X ρ)) X))
    (a : Fin n) : ht (y a) ≤ restartHt SO.c n B.length H := by
  have hn : 1 ≤ n := Fin.pos a
  obtain ⟨hA, hXH, hBVH, hBV, hbasis⟩ := hX.restart_facts N hQ hb hbQ hbli hB hG hBH hn hD
  obtain ⟨hW, hWlen⟩ := hX.starCutF_facts N SO hQ hb hbQ hbli hB hG hBH hn hD ρ
  have hsc := blockSpanHt_le_blockCutHt (c := SO.c) (n := n) hD H
  have hGc : ∀ i j, ht (G i j) ≤ blockCutHt SO.c n B.length H := fun i j =>
    (hG i j).trans ((le_blockPtHt n B.length H).trans
      ((blockPtHt_le_blockSpanHt hn hD H).trans hsc))
  refine (ht_mem_labelBasis_le N hn hD hGc (fun x hx a => (hXH x hx a).trans hsc) hA
    (fun v hv a => (hBVH v hv a).trans hsc) hBV hW hWlen hy a).trans ?_
  unfold restartHt
  omega

/-- **Step 5 restarts of a block configuration** (star lattices, for pivots `zs` of `X`): entries
of height at most `restartHt c n D H`. -/
theorem IsBlockPts.ht_starBasis_le (N : HNFOracle) (SO : ShrunkSubspaceOracle)
    (hQ : IsRationalForm Q) (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ)) (hbQ : ∀ i, b i ∈ Q)
    (hbli : LinearIndependent ℝ b) (hB : LinearIndependent ℚ B.get) {H : ℕ}
    (hG : ∀ i j, ht (G i j) ≤ H) (hBH : ∀ x ∈ B, ∀ j, ht (x j) ≤ H)
    (hX : IsBlockPts N.toHermiteOracle VO G B X) (hD : 1 ≤ B.length) {zs : List (Vec n)}
    (hzs : ∀ z ∈ zs, z ∈ X) (ρ s : ℚ) {y : Vec n}
    (hy : y ∈ projBasis N.toHermiteOracle G (spanBasis N.toHermiteOracle X) (starsOfF G X ρ s zs))
    (a : Fin n) : ht (y a) ≤ restartHt SO.c n B.length H := by
  have hn : 1 ≤ n := Fin.pos a
  obtain ⟨hA, hXH, hBVH, hBV, hbasis⟩ := hX.restart_facts N hQ hb hbQ hbli hB hG hBH hn hD
  have hsc := blockSpanHt_le_blockCutHt (c := SO.c) (n := n) hD H
  have h2 : 2 ≤ blockCutHt SO.c n B.length H := (two_le_blockSpanHt hn hD H).trans hsc
  have hGc : ∀ i j, ht (G i j) ≤ blockCutHt SO.c n B.length H := fun i j =>
    (hG i j).trans ((le_blockPtHt n B.length H).trans
      ((blockPtHt_le_blockSpanHt hn hD H).trans hsc))
  refine (ht_mem_starBasis_le N hQ hb hbQ hbli hn hD h2 hGc (fun x hx a => (hXH x hx a).trans hsc)
    (fun v hv a => (hBVH v hv a).trans hsc) hBV hzs
    (hbasis _ fun v hv => mem_of_mem_starsOfF hzs hv) hy a).trans ?_
  unfold restartHt
  omega

end RestartHeights



/-! ### Lemma 20 for the lattice restarts of a block -/

section RestartBlock

variable {n n' : ℕ} {PF : PointFilter} {MO : MembershipOracle} {VO : VoronoiOracle}
  {SO : ShrunkSubspaceOracle} {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ}
  {B : List (Vec n)} {B' : List (Vec n')}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Module ℚ E] [IsScalarTower ℚ ℝ E] {Q Q' : Submodule ℚ E} {b : Fin n → E} {b' : Fin n' → E}

/-- **Lemma 20, lattice restarts** (heights; "Every lattice restart within this block has Gram
height at most `2^{O(D)} (H + 1)`"): with a Hermite normal form oracle `N`, every lattice restart
`L(ℤC, ℤC')` made in the block of `L(ℤB, ℤB')` has bases with entries of height at most
`restartHt c n |B| H` (resp. `restartHt c n' |B'| H'`), `c` the constant of [FSG23]; the bases are
independent, and the block passed its rank test (`|B| = |B'| ≥ 1`). -/
theorem BlockRestart.ht_le (N : HNFOracle) (hQ : IsRationalForm Q) (hQ' : IsRationalForm Q')
    (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ)) (hb' : ∀ i j, ⟪b' i, b' j⟫ = (G' i j : ℝ))
    (hbQ : ∀ i, b i ∈ Q) (hbQ' : ∀ i, b' i ∈ Q') (hbli : LinearIndependent ℝ b)
    (hbli' : LinearIndependent ℝ b') (hB : LinearIndependent ℚ B.get)
    (hB' : LinearIndependent ℚ B'.get) {H H' : ℕ} (hG : ∀ i j, ht (G i j) ≤ H)
    (hBH : ∀ x ∈ B, ∀ j, ht (x j) ≤ H) (hG' : ∀ i j, ht (G' i j) ≤ H')
    (hBH' : ∀ x ∈ B', ∀ j, ht (x j) ≤ H') {C : List (Vec n)} {C' : List (Vec n')}
    (h : BlockRestart PF MO N.toHermiteOracle VO SO G G' B B' C C') :
    (∀ y ∈ C, ∀ a, ht (y a) ≤ restartHt SO.c n B.length H) ∧
      (∀ y ∈ C', ∀ a, ht (y a) ≤ restartHt SO.c n' B'.length H') ∧
      LinearIndependent ℚ C.get ∧ LinearIndependent ℚ C'.get ∧ B.length = B'.length ∧
      1 ≤ B.length := by
  cases h with
  | cut3sec hfin hbr =>
    obtain ⟨hX, hX', -, -, -⟩ := hfin.isBlockPts hQ hQ' hb hb' hbQ hbQ' hbli hbli'
    obtain ⟨rfl, rfl⟩ := eq_starCutF_of_branchF_eq_cut3 hbr
    have hD := hfin.one_le_length
    have hlen := hfin.length_eq
    exact ⟨fun y hy a => hX.ht_sectionBasis_le N SO hQ hb hbQ hbli hB hG hBH hD _ hy a,
      fun y hy a => hX'.ht_sectionBasis_le N SO hQ' hb' hbQ' hbli' hB' hG' hBH' (hlen ▸ hD) _ hy a,
      linearIndependent_sectionBasis _ _ _ _, linearIndependent_sectionBasis _ _ _ _, hlen, hD⟩
  | cut3proj hfin hbr =>
    obtain ⟨hX, hX', -, -, -⟩ := hfin.isBlockPts hQ hQ' hb hb' hbQ hbQ' hbli hbli'
    obtain ⟨rfl, rfl⟩ := eq_starCutF_of_branchF_eq_cut3 hbr
    have hD := hfin.one_le_length
    have hlen := hfin.length_eq
    exact ⟨fun y hy a => hX.ht_projBasis_le N SO hQ hb hbQ hbli hB hG hBH hD _ hy a,
      fun y hy a => hX'.ht_projBasis_le N SO hQ' hb' hbQ' hbli' hB' hG' hBH' (hlen ▸ hD) _ hy a,
      linearIndependent_projBasis _ _ _ _, linearIndependent_projBasis _ _ _ _, hlen, hD⟩
  | cut4 hfin hbr =>
    obtain ⟨hX, hX', -, -, -⟩ := hfin.isBlockPts hQ hQ' hb hb' hbQ hbQ' hbli hbli'
    obtain ⟨rfl, rfl⟩ := eq_starCutF_of_branchF_eq_cut4 hbr
    have hD := hfin.one_le_length
    have hlen := hfin.length_eq
    exact ⟨fun y hy a => hX.ht_labelBasis_le N SO hQ hb hbQ hbli hB hG hBH hD _ hy a,
      fun y hy a => hX'.ht_labelBasis_le N SO hQ' hb' hbQ' hbli' hB' hG' hBH' (hlen ▸ hD) _ hy a,
      linearIndependent_spanBasis _ _, linearIndependent_spanBasis _ _, hlen, hD⟩
  | star S hfin hbr hws =>
    obtain ⟨hX, hX', -, -, -⟩ := hfin.isBlockPts hQ hQ' hb hb' hbQ hbQ' hbli hbli'
    have hD := hfin.one_le_length
    have hlen := hfin.length_eq
    refine ⟨fun y hy a => hX.ht_starBasis_le N SO hQ hb hbQ hbli hB hG hBH hD
      (fun z hz => List.mem_of_mem_filter ((greedyPivotsF_spec _ _ _).2 z hz)) _ _ hy a,
      fun y hy a => hX'.ht_starBasis_le N SO hQ' hb' hbQ' hbli' hB' hG' hBH' (hlen ▸ hD)
        (fun z hz => List.mem_of_mem_filter
          (mem_of_mem_injTuplesF (List.mem_of_mem_filter hws) z hz)) _ _ hy a,
      linearIndependent_projBasis _ _ _ _, linearIndependent_projBasis _ _ _ _, hlen, hD⟩

/-- **Lemma 20, the Gram matrices of the lattice restarts**: under the hypotheses of
`BlockRestart.ht_le`, the Gram matrix `gramOf G C` of every lattice restart has entries of height at
most `n² (3 restartHt c n |B| H + 1) + 2` (and likewise for `C'`). -/
theorem BlockRestart.ht_gramOf_le (N : HNFOracle) (hQ : IsRationalForm Q)
    (hQ' : IsRationalForm Q') (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ))
    (hb' : ∀ i j, ⟪b' i, b' j⟫ = (G' i j : ℝ)) (hbQ : ∀ i, b i ∈ Q) (hbQ' : ∀ i, b' i ∈ Q')
    (hbli : LinearIndependent ℝ b) (hbli' : LinearIndependent ℝ b')
    (hB : LinearIndependent ℚ B.get) (hB' : LinearIndependent ℚ B'.get) {H H' : ℕ}
    (hG : ∀ i j, ht (G i j) ≤ H) (hBH : ∀ x ∈ B, ∀ j, ht (x j) ≤ H)
    (hG' : ∀ i j, ht (G' i j) ≤ H') (hBH' : ∀ x ∈ B', ∀ j, ht (x j) ≤ H')
    {C : List (Vec n)} {C' : List (Vec n')}
    (h : BlockRestart PF MO N.toHermiteOracle VO SO G G' B B' C C') :
    (∀ j k, ht (gramOf G C j k) ≤ n * n * (3 * restartHt SO.c n B.length H + 1) + 2) ∧
      ∀ j k, ht (gramOf G' C' j k) ≤ n' * n' * (3 * restartHt SO.c n' B'.length H' + 1) + 2 := by
  obtain ⟨hC, hC', -, -, hlen, hD⟩ :=
    h.ht_le N hQ hQ' hb hb' hbQ hbQ' hbli hbli' hB hB' hG hBH hG' hBH'
  have hle : ∀ {m D H₀ : ℕ}, 1 ≤ m → 1 ≤ D → H₀ ≤ restartHt SO.c m D H₀ := by
    intro m D H₀ hm hD
    have h₁ := (le_blockPtHt m D H₀).trans ((blockPtHt_le_blockSpanHt hm hD H₀).trans
      (blockSpanHt_le_blockCutHt (c := SO.c) hD H₀))
    unfold restartHt
    have h₂ : blockCutHt SO.c m D H₀ ≤ 633 * (m * m * D) ^ 10 * (blockCutHt SO.c m D H₀ + 1) :=
      le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by norm_num)
        (Nat.pow_pos (Nat.mul_pos (Nat.mul_pos hm hm) hD))))
    omega
  refine ⟨fun j k => ?_, fun j k => ?_⟩
  · rw [gramOf_apply]
    refine ht_form_le (fun i l => (hG i l).trans (hle (Fin.pos i) hD)) (hC _ (List.getElem_mem _))
      (hC _ (List.getElem_mem _))
  · rw [gramOf_apply]
    refine ht_form_le (fun i l => (hG' i l).trans (hle (Fin.pos i) (hlen ▸ hD)))
      (hC' _ (List.getElem_mem _)) (hC' _ (List.getElem_mem _))

omit [FiniteDimensional ℝ E] [Module ℚ E] [IsScalarTower ℚ ℝ E] in
/-- The squared radius read off a configuration is nonnegative. -/
theorem headRho2F_nonneg (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ)) (X : List (Vec n)) :
    (0 : ℝ) ≤ (headRho2F G X : ℝ) := by
  rw [headRho2F, ← inner_realize hb]
  exact real_inner_self_nonneg

/-- **Eq. (18) for the lattice restarts of a block** (the rank decrease): every lattice restart
`L(ℤC, ℤC')` made in the block of `L(ℤB, ℤB')` has `3 |C| ≤ 2 |B|` (Step 3: `3 r < 2 d`;
Step 4: `3 r ≤ d`; Step 5: `2 r ≤ d`; with `d ≤ |B|`). -/
theorem BlockRestart.three_mul_length_le [DecidableEq E] (N : HNFOracle)
    (hQ : IsRationalForm Q) (hQ' : IsRationalForm Q')
    (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ)) (hb' : ∀ i j, ⟪b' i, b' j⟫ = (G' i j : ℝ))
    (hbQ : ∀ i, b i ∈ Q) (hbQ' : ∀ i, b' i ∈ Q') (hbli : LinearIndependent ℝ b)
    (hbli' : LinearIndependent ℝ b') (hB : LinearIndependent ℚ B.get)
    (hB' : LinearIndependent ℚ B'.get) {C : List (Vec n)} {C' : List (Vec n')}
    (h : BlockRestart PF MO N.toHermiteOracle VO SO G G' B B' C C') :
    3 * C.length ≤ 2 * B.length := by
  cases h with
  | cut3sec hfin hbr =>
    obtain ⟨hX, -, hρ, -, -⟩ := hfin.isBlockPts hQ hQ' hb hb' hbQ hbQ' hbli hbli'
    have hinv := hfin.shellCallInv hQ hQ' hb hb' hbQ hbQ' hbli hbli' hB hB'
    have hd := hX.finrank_le hQ hb hbQ hbli hB
    have hsq : Real.sqrt _ ^ 2 = _ := Real.sq_sqrt (hρ ▸ headRho2F_nonneg hb _)
    obtain ⟨-, h₁, -⟩ := step3_ranks_of_branchF_eq_cut3 SO N.toHermiteOracle hQ hb hbQ hbli hb'
      hbli' hinv.nodup hinv.nodup' hsq hbr
    omega
  | cut3proj hfin hbr =>
    obtain ⟨hX, -, hρ, -, -⟩ := hfin.isBlockPts hQ hQ' hb hb' hbQ hbQ' hbli hbli'
    have hinv := hfin.shellCallInv hQ hQ' hb hb' hbQ hbQ' hbli hbli' hB hB'
    have hd := hX.finrank_le hQ hb hbQ hbli hB
    have hsq : Real.sqrt _ ^ 2 = _ := Real.sq_sqrt (hρ ▸ headRho2F_nonneg hb _)
    obtain ⟨-, -, h₁⟩ := step3_ranks_of_branchF_eq_cut3 SO N.toHermiteOracle hQ hb hbQ hbli hb'
      hbli' hinv.nodup hinv.nodup' hsq hbr
    omega
  | cut4 hfin hbr =>
    obtain ⟨hX, -, hρ, -, -⟩ := hfin.isBlockPts hQ hQ' hb hb' hbQ hbQ' hbli hbli'
    have hinv := hfin.shellCallInv hQ hQ' hb hb' hbQ hbQ' hbli hbli' hB hB'
    have hd := hX.finrank_le hQ hb hbQ hbli hB
    have hsq : Real.sqrt _ ^ 2 = _ := Real.sq_sqrt (hρ ▸ headRho2F_nonneg hb _)
    obtain ⟨-, h₁, -⟩ := step4_ranks_of_branchF_eq_cut4 SO N.toHermiteOracle hQ hQ' hb hb' hbQ
      hbQ' hbli hbli' hinv.nodup hinv.nodup' hsq hbr
    omega
  | @star S D X ρ X' ρ' ws hfin hbr hws =>
    obtain ⟨hX, -, hρ, -, -⟩ := hfin.isBlockPts hQ hQ' hb hb' hbQ hbQ' hbli hbli'
    have hinv := hfin.shellCallInv hQ hQ' hb hb' hbQ hbQ' hbli hbli' hB hB'
    have hd := hX.finrank_le hQ hb hbQ hbli hB
    have hsq : Real.sqrt _ ^ 2 = _ := Real.sq_sqrt (hρ ▸ headRho2F_nonneg hb _)
    obtain ⟨-, h₁, -⟩ := step5_ranks_of_branchF_eq_stars SO N.toHermiteOracle hQ hQ' hb hb' hbQ
      hbQ' hbli hbli' hinv.nodup hinv.nodup' hsq hinv.form_eq hbr
    have h₂ := h₁ ws
    omega

end RestartBlock

/-! ### The restart bound in closed form -/

section ClosedForm

/-- `t^a ≤ t^b (H + 1)` for `1 ≤ t`, `a ≤ b`. -/
theorem pow_le_pow_mul_succ {t a b : ℕ} (ht : 1 ≤ t) (hab : a ≤ b) (H : ℕ) :
    t ^ a ≤ t ^ b * (H + 1) :=
  (Nat.pow_le_pow_right ht hab).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos H))

/-- `coordsHt r h ≤ 27 t² (h + 1)` for `r ≤ t`, `1 ≤ t`. -/
theorem coordsHt_le_pow {r t : ℕ} (ht : 1 ≤ t) (hr : r ≤ t) (h : ℕ) :
    coordsHt r h ≤ 27 * t ^ 2 * (h + 1) := by
  have h₁ : r + 2 ≤ 3 * t := by omega
  unfold coordsHt
  calc (r + 2) * ((r + 2) + (r + 2) * h + 2) + 3 ≤ (3 * t) * ((3 * t) + (3 * t) * h + 2) + 3 := by
        gcongr
    _ = 9 * (t ^ 2 * h) + 9 * t ^ 2 + 6 * t + 3 := by ring
    _ ≤ 27 * t ^ 2 * (h + 1) := by
        have : t ≤ t ^ 2 := by nlinarith
        have : 1 ≤ t ^ 2 := by nlinarith
        have e : 27 * t ^ 2 * (h + 1) = 27 * (t ^ 2 * h) + 27 * t ^ 2 := by ring
        rw [e]
        omega

variable {c n D t : ℕ}

/-- `blockA D ≤ 2 t` for `2^D ≤ t`. -/
theorem blockA_le (h2t : 2 ^ D ≤ t) : blockA D ≤ 2 * t := by
  unfold blockA
  omega

/-- `blockPtHt n D H ≤ 34000 t²³ (H + 1)` for `n, D ≥ 1`, `n, D ≤ t`. -/
theorem blockPtHt_le_pow (hn : 1 ≤ n) (hD : 1 ≤ D) (hnt : n ≤ t) (hDt : D ≤ t) (H : ℕ) :
    blockPtHt n D H ≤ 34000 * t ^ 23 * (H + 1) := by
  refine (blockPtHt_le hn hD H).trans ?_
  have h : n ^ 12 * D ^ 11 ≤ t ^ 23 :=
    calc n ^ 12 * D ^ 11 ≤ t ^ 12 * t ^ 11 :=
          Nat.mul_le_mul (Nat.pow_le_pow_left hnt 12) (Nat.pow_le_pow_left hDt 11)
      _ = t ^ 23 := by rw [← pow_add]
  calc 34000 * n ^ 12 * D ^ 11 * (H + 1) = 34000 * (n ^ 12 * D ^ 11) * (H + 1) := by ring
    _ ≤ 34000 * t ^ 23 * (H + 1) := by gcongr

/-- `blockSpanHt n D H ≤ 408012 t²⁷ (H + 1)` for `n, D ≥ 1`, `n, D, 2^D ≤ t`. -/
theorem blockSpanHt_le_pow (hn : 1 ≤ n) (hD : 1 ≤ D) (hnt : n ≤ t) (hDt : D ≤ t)
    (h2t : 2 ^ D ≤ t) (H : ℕ) : blockSpanHt n D H ≤ 408012 * t ^ 27 * (H + 1) := by
  have ht : 1 ≤ t := hn.trans hnt
  have hA : blockA D * n ≤ 2 * t ^ 2 :=
    calc blockA D * n ≤ (2 * t) * t := Nat.mul_le_mul (blockA_le h2t) hnt
      _ = 2 * t ^ 2 := by ring
  unfold blockSpanHt
  calc 3 * (blockA D * n) ^ 2 * (blockPtHt n D H + 1)
      ≤ 3 * (2 * t ^ 2) ^ 2 * (34000 * t ^ 23 * (H + 1) + 1) := by
        gcongr
        exact blockPtHt_le_pow hn hD hnt hDt H
    _ = 408000 * (t ^ 27 * (H + 1)) + 12 * t ^ 4 := by ring
    _ ≤ 408012 * t ^ 27 * (H + 1) := by
        have := pow_le_pow_mul_succ ht (show 4 ≤ 27 by norm_num) H
        have e : 408012 * t ^ 27 * (H + 1) = 408012 * (t ^ 27 * (H + 1)) := by ring
        rw [e]
        omega

/-- `blockCutHt c n D H ≤ 2^37 t⁴⁸ (H + 1)` for `n, D ≥ 1` and `n, D, 2^D, c + 1 ≤ t`. -/
theorem blockCutHt_le_pow (hn : 1 ≤ n) (hD : 1 ≤ D) (hnt : n ≤ t) (hDt : D ≤ t)
    (h2t : 2 ^ D ≤ t) (hct : c + 1 ≤ t) (H : ℕ) :
    blockCutHt c n D H ≤ 2 ^ 37 * t ^ 48 * (H + 1) := by
  have ht : 1 ≤ t := hn.trans hnt
  set h₀ := blockSpanHt n D H with hh₀
  have h₀le : h₀ ≤ 408012 * t ^ 27 * (H + 1) := blockSpanHt_le_pow hn hD hnt hDt h2t H
  set R := blockA D * D with hR
  have hRle : R ≤ 2 * t ^ 2 :=
    calc R ≤ (2 * t) * t := Nat.mul_le_mul (blockA_le h2t) hDt
      _ = 2 * t ^ 2 := by ring
  -- the coordinate height
  have he : coordsHt D h₀ ≤ 11016351 * t ^ 29 * (H + 1) := by
    refine (coordsHt_le_pow ht hDt h₀).trans ?_
    calc 27 * t ^ 2 * (h₀ + 1) ≤ 27 * t ^ 2 * (408012 * t ^ 27 * (H + 1) + 1) := by gcongr
      _ = 11016324 * (t ^ 29 * (H + 1)) + 27 * t ^ 2 := by ring
      _ ≤ 11016351 * t ^ 29 * (H + 1) := by
          have := pow_le_pow_mul_succ ht (show 2 ≤ 29 by norm_num) H
          have e : 11016351 * t ^ 29 * (H + 1) = 11016351 * (t ^ 29 * (H + 1)) := by ring
          rw [e]
          omega
  -- the two factors of the [FSG23] exponent
  have hf₁ : (2 * D * R + 1) ^ 5 ≤ 3125 * t ^ 15 := by
    have h₁ : 2 * D * R + 1 ≤ 5 * t ^ 3 := by
      have h₂ : 2 * D * R ≤ 2 * t * (2 * t ^ 2) := by gcongr
      have h₃ : 1 ≤ t ^ 3 := Nat.one_le_pow _ _ ht
      have e : 2 * t * (2 * t ^ 2) = 4 * t ^ 3 := by ring
      omega
    calc (2 * D * R + 1) ^ 5 ≤ (5 * t ^ 3) ^ 5 := Nat.pow_le_pow_left h₁ 5
      _ = 3125 * t ^ 15 := by ring
  have hf₂ : coordsHt D h₀ * (D * D + 1) + 2 * D * R + 3 ≤ 22032709 * t ^ 31 * (H + 1) := by
    have h₁ : coordsHt D h₀ * (D * D + 1) ≤ 11016351 * t ^ 29 * (H + 1) * (2 * t ^ 2) := by
      have : D * D + 1 ≤ 2 * t ^ 2 := by nlinarith
      exact Nat.mul_le_mul he this
    have h₂ : 2 * D * R + 3 ≤ 7 * t ^ 3 := by
      have h₂ : 2 * D * R ≤ 2 * t * (2 * t ^ 2) := by gcongr
      have h₃ : 1 ≤ t ^ 3 := Nat.one_le_pow _ _ ht
      have e : 2 * t * (2 * t ^ 2) = 4 * t ^ 3 := by ring
      omega
    have h₃ := pow_le_pow_mul_succ ht (show 3 ≤ 31 by norm_num) H
    have e₁ : 11016351 * t ^ 29 * (H + 1) * (2 * t ^ 2) = 22032702 * (t ^ 31 * (H + 1)) := by ring
    have e₂ : 22032709 * t ^ 31 * (H + 1) = 22032709 * (t ^ 31 * (H + 1)) := by ring
    rw [e₁] at h₁
    rw [e₂]
    omega
  have hE : cutDenExp c D R (coordsHt D h₀) D ≤ 68852215625 * t ^ 47 * (H + 1) := by
    unfold cutDenExp
    calc c * (2 * D * R + 1) ^ 5 * (coordsHt D h₀ * (D * D + 1) + 2 * D * R + 3)
        ≤ t * (3125 * t ^ 15) * (22032709 * t ^ 31 * (H + 1)) := by
          gcongr
          omega
      _ = 68852215625 * t ^ 47 * (H + 1) := by ring
  unfold blockCutHt cutHt
  rw [← hh₀, ← hR]
  calc D * (cutDenExp c D R (coordsHt D h₀) D + h₀ + 3) + 2
      ≤ t * (68852215625 * t ^ 47 * (H + 1) + 408012 * t ^ 27 * (H + 1) + 3) + 2 := by
        gcongr
    _ = 68852215625 * (t ^ 48 * (H + 1)) + 408012 * (t ^ 28 * (H + 1)) + 3 * t + 2 := by ring
    _ ≤ 2 ^ 37 * t ^ 48 * (H + 1) := by
        have h₁ := pow_le_pow_mul_succ ht (show 28 ≤ 48 by norm_num) H
        have h₂ : t ^ 28 * (H + 1) ≤ t ^ 48 * (H + 1) :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_right ht (by norm_num))
        have h₃ := pow_le_pow_mul_succ ht (show 1 ≤ 48 by norm_num) H
        have h₄ := pow_le_pow_mul_succ ht (show 0 ≤ 48 by norm_num) H
        rw [pow_one] at h₃
        rw [pow_zero] at h₄
        have e : 2 ^ 37 * t ^ 48 * (H + 1) = 137438953472 * (t ^ 48 * (H + 1)) := by norm_num; ring
        rw [e]
        omega

/-- **The restart bound in closed form**: `restartHt c n D H ≤ 2^54 t⁸² (H + 1)` for `n, D ≥ 1`
and `n, D, 2^D, c + 1 ≤ t`; for instance `t = n 2^D (c + 1)`, which gives the per-block factor
`2^54 (n (c + 1))⁸² 2^{82 D}` of Theorem 3. -/
theorem restartHt_le_pow (hn : 1 ≤ n) (hD : 1 ≤ D) (hnt : n ≤ t) (hDt : D ≤ t)
    (h2t : 2 ^ D ≤ t) (hct : c + 1 ≤ t) (H : ℕ) :
    restartHt c n D H ≤ 2 ^ 54 * t ^ 82 * (H + 1) := by
  have ht : 1 ≤ t := hn.trans hnt
  set hc := blockCutHt c n D H with hhc
  have hcle : hc + 1 ≤ (2 ^ 37 + 1) * t ^ 48 * (H + 1) := by
    have h₁ := blockCutHt_le_pow hn hD hnt hDt h2t hct H
    have h₂ := pow_le_pow_mul_succ ht (show 0 ≤ 48 by norm_num) H
    rw [pow_zero] at h₂
    have e : (2 ^ 37 + 1) * t ^ 48 * (H + 1) = 2 ^ 37 * t ^ 48 * (H + 1) + t ^ 48 * (H + 1) := by
      ring
    omega
  have hm : n * n * D ≤ t ^ 3 :=
    calc n * n * D ≤ t * t * t := Nat.mul_le_mul (Nat.mul_le_mul hnt hnt) hDt
      _ = t ^ 3 := by ring
  have hAn : blockA D * n ≤ 2 * t ^ 2 :=
    calc blockA D * n ≤ (2 * t) * t := Nat.mul_le_mul (blockA_le h2t) hnt
      _ = 2 * t ^ 2 := by ring
  have hDn : D * n ≤ t ^ 2 :=
    calc D * n ≤ t * t := Nat.mul_le_mul hDt hnt
      _ = t ^ 2 := by ring
  -- the three summands
  have hs₁ : 633 * (n * n * D) ^ 10 * (hc + 1) ≤ 633 * (2 ^ 37 + 1) * (t ^ 78 * (H + 1)) :=
    calc 633 * (n * n * D) ^ 10 * (hc + 1)
        ≤ 633 * (t ^ 3) ^ 10 * ((2 ^ 37 + 1) * t ^ 48 * (H + 1)) := by
          gcongr
      _ = 633 * (2 ^ 37 + 1) * (t ^ 78 * (H + 1)) := by ring
  have hs₂ : labelBasisHt n (blockA D) D hc ≤ 39564 * (2 ^ 37 + 1) * (t ^ 82 * (H + 1)) := by
    have hq : 1 ≤ hc + 1 := Nat.le_add_left 1 hc
    unfold labelBasisHt
    calc 3 * (blockA D * n) ^ 2 *
          (32 * (n * n * D) ^ 4 * (102 * (n * n * D) ^ 6 * (hc + 1) + 1) + 1)
        ≤ 3 * (2 * t ^ 2) ^ 2 * (32 * (t ^ 3) ^ 4 * (102 * (t ^ 3) ^ 6 * (hc + 1) + 1) + 1) := by
          gcongr
      _ = 39168 * (t ^ 34 * (hc + 1)) + 384 * t ^ 16 + 12 * t ^ 4 := by ring
      _ ≤ 39564 * (t ^ 34 * (hc + 1)) := by
          have h₁ : t ^ 16 ≤ t ^ 34 * (hc + 1) := pow_le_pow_mul_succ ht (by norm_num) hc
          have h₂ : t ^ 4 ≤ t ^ 34 * (hc + 1) := pow_le_pow_mul_succ ht (by norm_num) hc
          omega
      _ ≤ 39564 * (t ^ 34 * ((2 ^ 37 + 1) * t ^ 48 * (H + 1))) := by gcongr
      _ = 39564 * (2 ^ 37 + 1) * (t ^ 82 * (H + 1)) := by ring
  have hs₃ : starBasisHt n D hc ≤ 102 * (2 ^ 37 + 1) * (t ^ 64 * (H + 1)) := by
    unfold starBasisHt
    calc 3 * (D * n) ^ 2 * (33 * (n * n * D) ^ 4 * (hc + 1) + 1)
        ≤ 3 * (t ^ 2) ^ 2 * (33 * (t ^ 3) ^ 4 * (hc + 1) + 1) := by gcongr
      _ = 99 * (t ^ 16 * (hc + 1)) + 3 * t ^ 4 := by ring
      _ ≤ 102 * (t ^ 16 * (hc + 1)) := by
          have h₁ : t ^ 4 ≤ t ^ 16 * (hc + 1) := pow_le_pow_mul_succ ht (by norm_num) hc
          omega
      _ ≤ 102 * (t ^ 16 * ((2 ^ 37 + 1) * t ^ 48 * (H + 1))) := by gcongr
      _ = 102 * (2 ^ 37 + 1) * (t ^ 64 * (H + 1)) := by ring
  have hp₁ : t ^ 78 * (H + 1) ≤ t ^ 82 * (H + 1) :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right ht (by norm_num))
  have hp₂ : t ^ 64 * (H + 1) ≤ t ^ 82 * (H + 1) :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right ht (by norm_num))
  unfold restartHt
  rw [← hhc]
  have e : 2 ^ 54 * t ^ 82 * (H + 1) = 18014398509481984 * (t ^ 82 * (H + 1)) := by norm_num; ring
  rw [e]
  norm_num at hs₁ hs₂ hs₃
  omega

/-- **The finite-call bounds in closed form**: points `blockPtHt n D H` and squared radii
`n² (3 blockPtHt n D H + 1) + 2` are at most `2^54 t⁸² (H + 1)` under the hypotheses of
`restartHt_le_pow`. -/
theorem finiteHt_le_pow (hn : 1 ≤ n) (hD : 1 ≤ D) (hnt : n ≤ t) (hDt : D ≤ t) (H : ℕ) :
    blockPtHt n D H ≤ 2 ^ 54 * t ^ 82 * (H + 1) ∧
      n * n * (3 * blockPtHt n D H + 1) + 2 ≤ 2 ^ 54 * t ^ 82 * (H + 1) := by
  have ht : 1 ≤ t := hn.trans hnt
  have h₁ := blockPtHt_le_pow hn hD hnt hDt H
  have hp : t ^ 25 * (H + 1) ≤ t ^ 82 * (H + 1) :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right ht (by norm_num))
  have hp' : t ^ 23 * (H + 1) ≤ t ^ 82 * (H + 1) :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right ht (by norm_num))
  have hq := pow_le_pow_mul_succ ht (show 2 ≤ 25 by norm_num) H
  have hq' := pow_le_pow_mul_succ ht (show 0 ≤ 25 by norm_num) H
  rw [pow_zero] at hq'
  have e : 2 ^ 54 * t ^ 82 * (H + 1) = 18014398509481984 * (t ^ 82 * (H + 1)) := by norm_num; ring
  refine ⟨?_, ?_⟩
  · have e' : 34000 * t ^ 23 * (H + 1) = 34000 * (t ^ 23 * (H + 1)) := by ring
    rw [e]
    omega
  · have hnn : n * n ≤ t ^ 2 :=
      calc n * n ≤ t * t := Nat.mul_le_mul hnt hnt
        _ = t ^ 2 := by ring
    calc n * n * (3 * blockPtHt n D H + 1) + 2
        ≤ t ^ 2 * (3 * (34000 * t ^ 23 * (H + 1)) + 1) + 2 := by
          gcongr
      _ = 102000 * (t ^ 25 * (H + 1)) + t ^ 2 + 2 := by ring
      _ ≤ 2 ^ 54 * t ^ 82 * (H + 1) := by
          rw [e]
          omega

end ClosedForm

/-! ### Across blocks: the heights of the executed recursion (Theorem 3) -/

section Global

variable {n n' : ℕ} (PF : PointFilter) (MO : MembershipOracle) (HO : HermiteOracle)
  (VO : VoronoiOracle) (SO : ShrunkSubspaceOracle) (G : Matrix (Fin n) (Fin n) ℚ)
  (G' : Matrix (Fin n') (Fin n') ℚ) (B₀ : List (Vec n)) (B₀' : List (Vec n'))

/-- **The lattice calls of the executed recursion** from a root lattice call `L(ℤB₀, ℤB₀')`, with
their block depth `k` (the number of lattice blocks above them): the root, and the lattice restarts
(`BlockRestart`) of the blocks of reached calls. The finite calls of the recursion are the
`BlockFinite` calls of the blocks of reached lattice calls. -/
inductive ExecLattice : ℕ → List (Vec n) → List (Vec n') → Prop
  /-- The root call. -/
  | root : ExecLattice 0 B₀ B₀'
  /-- A lattice restart of the block of a reached call. -/
  | restart {k : ℕ} {B : List (Vec n)} {B' : List (Vec n')} {C : List (Vec n)}
      {C' : List (Vec n')} (h : ExecLattice k B B')
      (hr : BlockRestart PF MO HO VO SO G G' B B' C C') : ExecLattice (k + 1) C C'

/-- The per-block factor of Theorem 3 in our representation: `2^55 ((n + n') (c + 1))⁸²` (times
`2^{82 D}` for a block of rank `D`). -/
def blockFactor (c n n' : ℕ) : ℕ := 2 ^ 55 * ((n + n') * (c + 1)) ^ 82

/-- **The block depth is logarithmic** (Eq. (18), `D_{i+1} ≤ 2 D_i / 3`): if `3^k ≤ 2^k N` then
`k < 2 (⌊log₂ N⌋ + 1)`. -/
theorem lt_two_mul_log_of_three_pow_le {k N : ℕ} (h : 3 ^ k ≤ 2 ^ k * N) :
    k < 2 * (Nat.log 2 N + 1) := by
  by_contra hk'
  have hk : 2 * (Nat.log 2 N + 1) ≤ k := Nat.not_lt.1 hk'
  set j := Nat.log 2 N + 1 with hj
  obtain ⟨r, rfl⟩ : ∃ r, k = 2 * j + r := ⟨k - 2 * j, by omega⟩
  have h₁ : 2 ^ (2 * j + r) * 2 ^ j ≤ 3 ^ (2 * j + r) := by
    have e₁ : 2 ^ (2 * j + r) * 2 ^ j = 8 ^ j * 2 ^ r := by
      rw [pow_add, pow_mul, show (8 : ℕ) = 2 ^ 2 * 2 by norm_num, mul_pow]
      ring
    have e₂ : 3 ^ (2 * j + r) = 9 ^ j * 3 ^ r := by
      rw [pow_add, pow_mul]
      norm_num
    rw [e₁, e₂]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (by norm_num) j)
      (Nat.pow_le_pow_left (by norm_num) r)
  have h₂ : 2 ^ (2 * j + r) * 2 ^ j ≤ 2 ^ (2 * j + r) * N := h₁.trans h
  have h₃ : 2 ^ j ≤ N := Nat.le_of_mul_le_mul_left h₂ (Nat.two_pow_pos _)
  have h₄ : N < 2 ^ j := by
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · exact Nat.two_pow_pos _
    · exact Nat.lt_pow_succ_log_self (by norm_num) N
  omega

/-- The bookkeeping identity of one block: with `F = 2^55 (m c₁)⁸²`,
`F^{k+1} 2^{82 (S + D)} (b₀ + 1) = 2 · 2^54 (m 2^D c₁)⁸² (F^k 2^{82 S} (b₀ + 1))`. -/
theorem blockFactor_step_eq (m c₁ D S k b₀ : ℕ) :
    (2 ^ 55 * (m * c₁) ^ 82) ^ (k + 1) * 2 ^ (82 * (S + D)) * (b₀ + 1) =
      2 * (2 ^ 54 * (m * 2 ^ D * c₁) ^ 82 *
        ((2 ^ 55 * (m * c₁) ^ 82) ^ k * 2 ^ (82 * S) * (b₀ + 1))) := by
  have h₁ : (m * 2 ^ D * c₁) ^ 82 = (m * c₁) ^ 82 * 2 ^ (82 * D) := by
    rw [mul_pow, mul_pow, mul_pow, ← pow_mul]
    ring
  have h₂ : (2 : ℕ) ^ (82 * (S + D)) = 2 ^ (82 * S) * 2 ^ (82 * D) := by
    rw [mul_add, pow_add]
  rw [h₁, h₂, pow_succ]
  ring

variable {PF MO VO SO G G' B₀ B₀'}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Module ℚ E] [IsScalarTower ℚ ℝ E] [DecidableEq E] {Q Q' : Submodule ℚ E} {b : Fin n → E}
  {b' : Fin n' → E}

/-- **Lemma 20 across blocks** (Theorem 3's height recursion `H_{i+1} + 1 ≤ 2^{O(D_i)} (H_i + 1)`,
in our representation with a factor polynomial in `n + n'` per block): for every lattice call
`L(ℤC, ℤC')` of the executed recursion at block depth `k` from a root call on independent bases
`B₀`, `B₀'`, where `b₀` bounds the heights of the entries of `G`, `G'`, `B₀`, `B₀'`: the bases are
independent, `3^k |C| ≤ 2^k |B₀|` (Eq. (18)), and for some `S` with `S + 3 |C| ≤ 3 |B₀|` (the sum of
the ranks of the blocks above), every entry of `C` and of `C'` has height `h` with
`h + 1 ≤ blockFactor c n n'^k 2^{82 S} (b₀ + 1)`. -/
theorem ExecLattice.ht_le (N : HNFOracle) (hQ : IsRationalForm Q) (hQ' : IsRationalForm Q')
    (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ)) (hb' : ∀ i j, ⟪b' i, b' j⟫ = (G' i j : ℝ))
    (hbQ : ∀ i, b i ∈ Q) (hbQ' : ∀ i, b' i ∈ Q') (hbli : LinearIndependent ℝ b)
    (hbli' : LinearIndependent ℝ b') (hB₀ : LinearIndependent ℚ B₀.get)
    (hB₀' : LinearIndependent ℚ B₀'.get) {b₀ : ℕ} (hG : ∀ i j, ht (G i j) ≤ b₀)
    (hG' : ∀ i j, ht (G' i j) ≤ b₀) (hB₀H : ∀ x ∈ B₀, ∀ j, ht (x j) ≤ b₀)
    (hB₀H' : ∀ x ∈ B₀', ∀ j, ht (x j) ≤ b₀) {k : ℕ} {C : List (Vec n)} {C' : List (Vec n')}
    (h : ExecLattice PF MO N.toHermiteOracle VO SO G G' B₀ B₀' k C C') :
    LinearIndependent ℚ C.get ∧ LinearIndependent ℚ C'.get ∧
      3 ^ k * C.length ≤ 2 ^ k * B₀.length ∧
      ∃ S, S + 3 * C.length ≤ 3 * B₀.length ∧
        (∀ y ∈ C, ∀ a, ht (y a) + 1 ≤ blockFactor SO.c n n' ^ k * 2 ^ (82 * S) * (b₀ + 1)) ∧
        ∀ y ∈ C', ∀ a, ht (y a) + 1 ≤ blockFactor SO.c n n' ^ k * 2 ^ (82 * S) * (b₀ + 1) := by
  induction h with
  | root =>
    refine ⟨hB₀, hB₀', by simp, 0, by omega, fun y hy a => ?_, fun y hy a => ?_⟩
    · simpa using hB₀H y hy a
    · simpa using hB₀H' y hy a
  | @restart k B B' C C' hk hr ih =>
    obtain ⟨hB, hB', hrank, S, hS, hBH, hBH'⟩ := ih
    set F := blockFactor SO.c n n' with hF
    set T := F ^ k * 2 ^ (82 * S) * (b₀ + 1) with hT
    have h3 := hr.three_mul_length_le N hQ hQ' hb hb' hbQ hbQ' hbli hbli' hB hB'
    have hrank' : 3 ^ (k + 1) * C.length ≤ 2 ^ (k + 1) * B₀.length := by
      calc 3 ^ (k + 1) * C.length = 3 ^ k * (3 * C.length) := by ring
        _ ≤ 3 ^ k * (2 * B.length) := Nat.mul_le_mul_left _ h3
        _ = 2 * (3 ^ k * B.length) := by ring
        _ ≤ 2 * (2 ^ k * B₀.length) := Nat.mul_le_mul_left _ hrank
        _ = 2 ^ (k + 1) * B₀.length := by ring
    rcases Nat.eq_zero_or_pos (n + n') with hnn | hnn
    · -- no coordinates on either side: only the ranks and the independence matter
      have hn0 : n = 0 := by omega
      have hn0' : n' = 0 := by omega
      subst hn0 hn0'
      obtain ⟨-, -, hC, hC', -, -⟩ := hr.ht_le N hQ hQ' hb hb' hbQ hbQ' hbli hbli' hB hB'
        (H := 0) (H' := 0) (fun i => Fin.elim0 i) (fun x _ j => Fin.elim0 j)
        (fun i => Fin.elim0 i) (fun x _ j => Fin.elim0 j)
      exact ⟨hC, hC', hrank', S + B.length, by omega, fun y _ a => Fin.elim0 a,
        fun y _ a => Fin.elim0 a⟩
    · have hF1 : 1 ≤ F := by
        rw [hF, blockFactor]
        exact Nat.mul_pos (Nat.two_pow_pos _) (Nat.pow_pos (Nat.mul_pos hnn (Nat.succ_pos _)))
      have hT1 : b₀ + 1 ≤ T := by
        rw [hT]
        calc b₀ + 1 = 1 * 1 * (b₀ + 1) := by ring
          _ ≤ F ^ k * 2 ^ (82 * S) * (b₀ + 1) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.one_le_pow _ _ hF1) (Nat.one_le_two_pow))
      have hBT : ∀ x ∈ B, ∀ j, ht (x j) ≤ T - 1 := fun x hx j => by
        have := hBH x hx j
        omega
      have hBT' : ∀ x ∈ B', ∀ j, ht (x j) ≤ T - 1 := fun x hx j => by
        have := hBH' x hx j
        omega
      have hGT : ∀ i j, ht (G i j) ≤ T - 1 := fun i j => by
        have := hG i j
        omega
      have hGT' : ∀ i j, ht (G' i j) ≤ T - 1 := fun i j => by
        have := hG' i j
        omega
      obtain ⟨hCH, hCH', hC, hC', hlen, hD⟩ :=
        hr.ht_le N hQ hQ' hb hb' hbQ hbQ' hbli hbli' hB hB' hGT hBT hGT' hBT'
      -- the closed form at `t = (n + n') 2^D (c + 1)`
      set D := B.length with hDdef
      set t := (n + n') * 2 ^ D * (SO.c + 1) with ht
      have h2t : 2 ^ D ≤ t :=
        calc 2 ^ D = 1 * 2 ^ D * 1 := by ring
          _ ≤ (n + n') * 2 ^ D * (SO.c + 1) :=
            Nat.mul_le_mul (Nat.mul_le_mul_right _ hnn) (Nat.succ_pos _)
      have hDt : D ≤ t := (Nat.lt_two_pow_self).le.trans h2t
      have hct : SO.c + 1 ≤ t :=
        calc SO.c + 1 = 1 * 1 * (SO.c + 1) := by ring
          _ ≤ (n + n') * 2 ^ D * (SO.c + 1) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul hnn Nat.one_le_two_pow)
      have hnt : n ≤ t :=
        calc n ≤ n + n' := Nat.le_add_right _ _
          _ = (n + n') * 1 * 1 := by ring
          _ ≤ (n + n') * 2 ^ D * (SO.c + 1) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ Nat.one_le_two_pow) (Nat.succ_pos _)
      have hnt' : n' ≤ t :=
        calc n' ≤ n + n' := Nat.le_add_left _ _
          _ = (n + n') * 1 * 1 := by ring
          _ ≤ (n + n') * 2 ^ D * (SO.c + 1) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ Nat.one_le_two_pow) (Nat.succ_pos _)
      have hfin : 2 ^ 54 * t ^ 82 * (T - 1 + 1) + 1 ≤
          F ^ (k + 1) * 2 ^ (82 * (S + D)) * (b₀ + 1) := by
        have hT' : T - 1 + 1 = T := by omega
        rw [hT']
        have hid : F ^ (k + 1) * 2 ^ (82 * (S + D)) * (b₀ + 1) = 2 * (2 ^ 54 * t ^ 82 * T) := by
          rw [hT, ht, hF, blockFactor]
          exact blockFactor_step_eq (n + n') (SO.c + 1) D S k b₀
        have hpos : 1 ≤ 2 ^ 54 * t ^ 82 * T :=
          Nat.mul_pos (Nat.mul_pos (Nat.two_pow_pos _) (Nat.pow_pos (hD.trans hDt))) (by omega)
        omega
      refine ⟨hC, hC', hrank', S + D, by omega, fun y hy a => ?_, fun y hy a => ?_⟩
      · have hn : 1 ≤ n := Fin.pos a
        have := (hCH y hy a).trans (restartHt_le_pow hn hD hnt hDt h2t hct (T - 1))
        omega
      · have hn' : 1 ≤ n' := Fin.pos a
        rw [← hlen] at hCH'
        have := (hCH' y hy a).trans (restartHt_le_pow hn' hD hnt' hDt h2t hct (T - 1))
        omega

/-- A lattice restart comes from a block of positive rank. -/
theorem BlockRestart.one_le_length {HO : HermiteOracle} {B : List (Vec n)} {B' : List (Vec n')}
    {C : List (Vec n)} {C' : List (Vec n')} (h : BlockRestart PF MO HO VO SO G G' B B' C C') :
    1 ≤ B.length := by
  cases h with
  | cut3sec hfin _ => exact hfin.one_le_length
  | cut3proj hfin _ => exact hfin.one_le_length
  | cut4 hfin _ => exact hfin.one_le_length
  | star _ hfin _ _ => exact hfin.one_le_length

/-- **The block depth of the executed recursion is logarithmic**: a lattice call at block depth `k`
has `k ≤ 2 ⌊log₂ |B₀|⌋ + 2` (Eq. (18): `D_{i+1} ≤ 2 D_i / 3`, and a block with a restart has
positive rank). -/
theorem ExecLattice.depth_le (N : HNFOracle) (hQ : IsRationalForm Q) (hQ' : IsRationalForm Q')
    (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ)) (hb' : ∀ i j, ⟪b' i, b' j⟫ = (G' i j : ℝ))
    (hbQ : ∀ i, b i ∈ Q) (hbQ' : ∀ i, b' i ∈ Q') (hbli : LinearIndependent ℝ b)
    (hbli' : LinearIndependent ℝ b') (hB₀ : LinearIndependent ℚ B₀.get)
    (hB₀' : LinearIndependent ℚ B₀'.get) {b₀ : ℕ} (hG : ∀ i j, ht (G i j) ≤ b₀)
    (hG' : ∀ i j, ht (G' i j) ≤ b₀) (hB₀H : ∀ x ∈ B₀, ∀ j, ht (x j) ≤ b₀)
    (hB₀H' : ∀ x ∈ B₀', ∀ j, ht (x j) ≤ b₀) {k : ℕ} {C : List (Vec n)} {C' : List (Vec n')}
    (h : ExecLattice PF MO N.toHermiteOracle VO SO G G' B₀ B₀' k C C') :
    k ≤ 2 * Nat.log 2 B₀.length + 2 := by
  cases h with
  | root => omega
  | @restart k B B' C C' hk hr =>
    obtain ⟨-, -, hrank, -⟩ :=
      hk.ht_le N hQ hQ' hb hb' hbQ hbQ' hbli hbli' hB₀ hB₀' hG hG' hB₀H hB₀H'
    have h1 := hr.one_le_length
    have h3 : 3 ^ k ≤ 2 ^ k * B₀.length :=
      (Nat.le_mul_of_pos_right _ h1).trans hrank
    have := lt_two_mul_log_of_three_pow_le h3
    omega

/-- **Lemma 20 across blocks, uniform form** (Theorem 3: "every node has input length at most
`2^{c₂ n} (b + 1)`"; here with a polynomial factor per block and a logarithmic number of blocks):
for every lattice call `L(ℤC, ℤC')` of the executed recursion from a root call on independent bases
`B₀`, `B₀'` (heights of the entries of `G`, `G'`, `B₀`, `B₀'` at most `b₀`), every entry of `C` and
of `C'` has height `h` with
`h + 1 ≤ (2^55 ((n + n') (c + 1))⁸²)^{2 ⌊log₂ |B₀|⌋ + 2} · 2^{246 |B₀|} · (b₀ + 1)`, `c` the
constant of [FSG23]. -/
theorem ExecLattice.ht_le_uniform (N : HNFOracle) (hQ : IsRationalForm Q)
    (hQ' : IsRationalForm Q') (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ))
    (hb' : ∀ i j, ⟪b' i, b' j⟫ = (G' i j : ℝ)) (hbQ : ∀ i, b i ∈ Q) (hbQ' : ∀ i, b' i ∈ Q')
    (hbli : LinearIndependent ℝ b) (hbli' : LinearIndependent ℝ b')
    (hB₀ : LinearIndependent ℚ B₀.get) (hB₀' : LinearIndependent ℚ B₀'.get) {b₀ : ℕ}
    (hG : ∀ i j, ht (G i j) ≤ b₀) (hG' : ∀ i j, ht (G' i j) ≤ b₀)
    (hB₀H : ∀ x ∈ B₀, ∀ j, ht (x j) ≤ b₀) (hB₀H' : ∀ x ∈ B₀', ∀ j, ht (x j) ≤ b₀) {k : ℕ}
    {C : List (Vec n)} {C' : List (Vec n')}
    (h : ExecLattice PF MO N.toHermiteOracle VO SO G G' B₀ B₀' k C C') :
    (∀ y ∈ C, ∀ a, ht (y a) + 1 ≤
      blockFactor SO.c n n' ^ (2 * Nat.log 2 B₀.length + 2) * 2 ^ (246 * B₀.length) * (b₀ + 1)) ∧
    ∀ y ∈ C', ∀ a, ht (y a) + 1 ≤
      blockFactor SO.c n n' ^ (2 * Nat.log 2 B₀.length + 2) * 2 ^ (246 * B₀.length) * (b₀ + 1) := by
  have hk := h.depth_le N hQ hQ' hb hb' hbQ hbQ' hbli hbli' hB₀ hB₀' hG hG' hB₀H hB₀H'
  obtain ⟨-, -, -, S, hS, hC, hC'⟩ :=
    h.ht_le N hQ hQ' hb hb' hbQ hbQ' hbli hbli' hB₀ hB₀' hG hG' hB₀H hB₀H'
  have hmono : ∀ m : ℕ, 1 ≤ n + n' → blockFactor SO.c n n' ^ k * 2 ^ (82 * S) * (b₀ + 1) ≤
      blockFactor SO.c n n' ^ (2 * Nat.log 2 B₀.length + 2) * 2 ^ (246 * B₀.length) * (b₀ + 1) := by
    intro _ hnn
    have hF1 : 1 ≤ blockFactor SO.c n n' := by
      rw [blockFactor]
      exact Nat.mul_pos (Nat.two_pow_pos _) (Nat.pow_pos (Nat.mul_pos hnn (Nat.succ_pos _)))
    refine Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.pow_le_pow_right hF1 hk)
      (Nat.pow_le_pow_right (by norm_num) (by omega)))
  exact ⟨fun y hy a => (hC y hy a).trans (hmono 0 (by have := Fin.pos a; omega)),
    fun y hy a => (hC' y hy a).trans (hmono 0 (by have := Fin.pos a; omega))⟩

/-- **Lemma 20 across blocks, finite calls**: every finite call `(D, X, ρ, X', ρ')` executed in the
block of a lattice call of the executed recursion has point entries and squared radii of height
`h` with `h + 1 ≤ (2^55 ((n + n') (c + 1))⁸²)^{2 ⌊log₂ |B₀|⌋ + 3} · 2^{246 |B₀|} · (b₀ + 1)`. -/
theorem ExecLattice.finite_ht_le (N : HNFOracle) (hQ : IsRationalForm Q)
    (hQ' : IsRationalForm Q') (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ))
    (hb' : ∀ i j, ⟪b' i, b' j⟫ = (G' i j : ℝ)) (hbQ : ∀ i, b i ∈ Q) (hbQ' : ∀ i, b' i ∈ Q')
    (hbli : LinearIndependent ℝ b) (hbli' : LinearIndependent ℝ b')
    (hB₀ : LinearIndependent ℚ B₀.get) (hB₀' : LinearIndependent ℚ B₀'.get) {b₀ : ℕ}
    (hG : ∀ i j, ht (G i j) ≤ b₀) (hG' : ∀ i j, ht (G' i j) ≤ b₀)
    (hB₀H : ∀ x ∈ B₀, ∀ j, ht (x j) ≤ b₀) (hB₀H' : ∀ x ∈ B₀', ∀ j, ht (x j) ≤ b₀) {k : ℕ}
    {B : List (Vec n)} {B' : List (Vec n')}
    (h : ExecLattice PF MO N.toHermiteOracle VO SO G G' B₀ B₀' k B B') {D : ℕ}
    {X : List (Vec n)} {ρ : ℚ} {X' : List (Vec n')} {ρ' : ℚ}
    (hf : BlockFinite PF N.toHermiteOracle VO SO G G' B B' D X ρ X' ρ') :
    (∀ x ∈ X, ∀ a, ht (x a) + 1 ≤ blockFactor SO.c n n' ^ (2 * Nat.log 2 B₀.length + 3) *
      2 ^ (246 * B₀.length) * (b₀ + 1)) ∧
    (∀ x ∈ X', ∀ a, ht (x a) + 1 ≤ blockFactor SO.c n n' ^ (2 * Nat.log 2 B₀.length + 3) *
      2 ^ (246 * B₀.length) * (b₀ + 1)) ∧
    (1 ≤ n → ht ρ + 1 ≤ blockFactor SO.c n n' ^ (2 * Nat.log 2 B₀.length + 3) *
      2 ^ (246 * B₀.length) * (b₀ + 1)) ∧
    (1 ≤ n' → ht ρ' + 1 ≤ blockFactor SO.c n n' ^ (2 * Nat.log 2 B₀.length + 3) *
      2 ^ (246 * B₀.length) * (b₀ + 1)) := by
  have hk := h.depth_le N hQ hQ' hb hb' hbQ hbQ' hbli hbli' hB₀ hB₀' hG hG' hB₀H hB₀H'
  obtain ⟨hB, hB', -, S, hS, hBH, hBH'⟩ :=
    h.ht_le N hQ hQ' hb hb' hbQ hbQ' hbli hbli' hB₀ hB₀' hG hG' hB₀H hB₀H'
  set F := blockFactor SO.c n n' with hF
  set T := F ^ k * 2 ^ (82 * S) * (b₀ + 1) with hT
  set U := F ^ (2 * Nat.log 2 B₀.length + 3) * 2 ^ (246 * B₀.length) * (b₀ + 1) with hU
  have hD1 := hf.one_le_length
  have hlen := hf.length_eq
  -- the key step: anything at most `2^54 t⁸² T` is below `U` (if some coordinate exists)
  have key : ∀ x : ℕ, 1 ≤ n + n' →
      x ≤ 2 ^ 54 * ((n + n') * 2 ^ B.length * (SO.c + 1)) ^ 82 * T → x + 1 ≤ U := by
    intro x hnn hx
    have hF1 : 1 ≤ F := by
      rw [hF, blockFactor]
      exact Nat.mul_pos (Nat.two_pow_pos _) (Nat.pow_pos (Nat.mul_pos hnn (Nat.succ_pos _)))
    have hid : F ^ (k + 1) * 2 ^ (82 * (S + B.length)) * (b₀ + 1) =
        2 * (2 ^ 54 * ((n + n') * 2 ^ B.length * (SO.c + 1)) ^ 82 * T) := by
      rw [hT, hF, blockFactor]
      exact blockFactor_step_eq (n + n') (SO.c + 1) B.length S k b₀
    have hpos : 1 ≤ 2 ^ 54 * ((n + n') * 2 ^ B.length * (SO.c + 1)) ^ 82 * T :=
      Nat.mul_pos (Nat.mul_pos (Nat.two_pow_pos _) (Nat.pow_pos (Nat.mul_pos (Nat.mul_pos hnn
        (Nat.two_pow_pos _)) (Nat.succ_pos _)))) (Nat.mul_pos (Nat.mul_pos (Nat.pow_pos hF1)
          (Nat.two_pow_pos _)) (Nat.succ_pos _))
    have hle : F ^ (k + 1) * 2 ^ (82 * (S + B.length)) * (b₀ + 1) ≤ U :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.pow_le_pow_right hF1 (by omega))
        (Nat.pow_le_pow_right (by norm_num) (by omega)))
    omega
  -- the heights of the reached call
  have hTpos : 1 ≤ T ∨ (n = 0 ∧ n' = 0) := by
    rcases Nat.eq_zero_or_pos (n + n') with hnn | hnn
    · right; omega
    · left
      have hF1 : 1 ≤ F := by
        rw [hF, blockFactor]
        exact Nat.mul_pos (Nat.two_pow_pos _) (Nat.pow_pos (Nat.mul_pos hnn (Nat.succ_pos _)))
      exact Nat.mul_pos (Nat.mul_pos (Nat.pow_pos hF1) (Nat.two_pow_pos _)) (Nat.succ_pos _)
  have hBT : ∀ x ∈ B, ∀ j, ht (x j) ≤ T - 1 := fun x hx j => by
    have := hBH x hx j
    omega
  have hBT' : ∀ x ∈ B', ∀ j, ht (x j) ≤ T - 1 := fun x hx j => by
    have := hBH' x hx j
    omega
  have hb₀T : ∀ (j : Fin n), b₀ ≤ T - 1 := fun j => by
    rcases hTpos with hT1 | ⟨hn0, -⟩
    · have hF1 : 1 ≤ F := by
        rw [hF, blockFactor]
        exact Nat.mul_pos (Nat.two_pow_pos _)
          (Nat.pow_pos (Nat.mul_pos (by have := Fin.pos j; omega) (Nat.succ_pos _)))
      have : b₀ + 1 ≤ T := by
        rw [hT]
        calc b₀ + 1 = 1 * 1 * (b₀ + 1) := by ring
          _ ≤ F ^ k * 2 ^ (82 * S) * (b₀ + 1) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.one_le_pow _ _ hF1) Nat.one_le_two_pow)
      omega
    · exact absurd (Fin.pos j) (by omega)
  have hb₀T' : ∀ (j : Fin n'), b₀ ≤ T - 1 := fun j => by
    rcases hTpos with hT1 | ⟨-, hn0⟩
    · have hF1 : 1 ≤ F := by
        rw [hF, blockFactor]
        exact Nat.mul_pos (Nat.two_pow_pos _)
          (Nat.pow_pos (Nat.mul_pos (by have := Fin.pos j; omega) (Nat.succ_pos _)))
      have : b₀ + 1 ≤ T := by
        rw [hT]
        calc b₀ + 1 = 1 * 1 * (b₀ + 1) := by ring
          _ ≤ F ^ k * 2 ^ (82 * S) * (b₀ + 1) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.one_le_pow _ _ hF1) Nat.one_le_two_pow)
      omega
    · exact absurd (Fin.pos j) (by omega)
  obtain ⟨-, -, -, hXH, hXH', hρH, hρH'⟩ := hf.ht_le hQ hQ' hb hb' hbQ hbQ' hbli hbli' hB hB'
    (fun i j => (hG i j).trans (hb₀T i)) hBT (fun i j => (hG' i j).trans (hb₀T' i)) hBT'
  have hT' : T - 1 + 1 = T ∨ (n = 0 ∧ n' = 0) := by
    rcases hTpos with h1 | h0
    · left; omega
    · right; exact h0
  -- the closed forms at `t = (n + n') 2^{|B|} (c + 1)`
  have bounds : ∀ (m : ℕ), 1 ≤ m → m ≤ n + n' →
      m ≤ (n + n') * 2 ^ B.length * (SO.c + 1) ∧
        B.length ≤ (n + n') * 2 ^ B.length * (SO.c + 1) := by
    intro m hm hmn
    have h2 : 2 ^ B.length ≤ (n + n') * 2 ^ B.length * (SO.c + 1) :=
      calc 2 ^ B.length = 1 * 2 ^ B.length * 1 := by ring
        _ ≤ (n + n') * 2 ^ B.length * (SO.c + 1) :=
          Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) (Nat.succ_pos _)
    refine ⟨?_, (Nat.lt_two_pow_self).le.trans h2⟩
    calc m ≤ n + n' := hmn
      _ = (n + n') * 1 * 1 := by ring
      _ ≤ (n + n') * 2 ^ B.length * (SO.c + 1) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ Nat.one_le_two_pow) (Nat.succ_pos _)
  refine ⟨fun x hx a => ?_, fun x hx a => ?_, fun hn => ?_, fun hn' => ?_⟩
  · have hn : 1 ≤ n := Fin.pos a
    obtain ⟨hnt, hDt⟩ := bounds n hn (Nat.le_add_right _ _)
    have h₁ := (finiteHt_le_pow hn hD1 hnt hDt (T - 1)).1
    rcases hT' with hT' | ⟨hn0, -⟩
    · rw [hT'] at h₁
      exact key _ (by omega) ((hXH x hx a).trans h₁)
    · omega
  · have hn' : 1 ≤ n' := Fin.pos a
    obtain ⟨hnt, hDt⟩ := bounds n' hn' (Nat.le_add_left _ _)
    rw [← hlen] at hXH'
    have h₁ := (finiteHt_le_pow hn' hD1 hnt (by rw [hlen] at hDt ⊢; exact hDt) (T - 1)).1
    rcases hT' with hT' | ⟨-, hn0⟩
    · rw [hT'] at h₁
      exact key _ (by omega) ((hXH' x hx a).trans h₁)
    · omega
  · obtain ⟨hnt, hDt⟩ := bounds n hn (Nat.le_add_right _ _)
    have h₁ := (finiteHt_le_pow hn hD1 hnt hDt (T - 1)).2
    rcases hT' with hT' | ⟨hn0, -⟩
    · rw [hT'] at h₁
      exact key _ (by omega) (hρH.trans h₁)
    · omega
  · obtain ⟨hnt, hDt⟩ := bounds n' hn' (Nat.le_add_left _ _)
    rw [← hlen] at hρH'
    have h₁ := (finiteHt_le_pow hn' hD1 hnt hDt (T - 1)).2
    rcases hT' with hT' | ⟨-, hn0⟩
    · rw [hT'] at h₁
      exact key _ (by omega) (hρH'.trans h₁)
    · omega

/-- The entries of the input basis vectors (`0` or `1`) have height at most `2`. -/
theorem ht_mem_inputBasisF_le {m : ℕ} {x : Vec m} (hx : x ∈ inputBasisF m) (j : Fin m) :
    ht (x j) ≤ 2 := by
  rw [inputBasisF, List.mem_ofFn] at hx
  obtain ⟨i, rfl⟩ := hx
  by_cases hji : j = i
  · subst hji
    rw [unitVecF, Pi.single_eq_same]
    exact ht_le_iff.2 (by norm_num)
  · rw [unitVecF, Pi.single_eq_of_ne hji, ht_zero]

end Global

/-! ### Lemma 20 for `lipF` -/

section LipF

variable {n n' : ℕ} {PF : PointFilter} {MO : MembershipOracle} {VO : VoronoiOracle}
  {SO : ShrunkSubspaceOracle} {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ}

/-- **Lemma 20 and Theorem 3's input lengths for `lipF`**: for positive definite rational Grams
`G`, `G'` with entries of height at most `b₀ ≥ 2`, every lattice call `L(ℤC, ℤC')` of the executed
recursion of `lipF` (the recursion from the input bases `inputBasisF n`, `inputBasisF n'`, with a
Hermite normal form oracle `N`) has bases whose entries have height `h` with
`h + 1 ≤ (2^55 ((n + n') (c + 1))⁸²)^{2 ⌊log₂ n⌋ + 2} · 2^{246 n} · (b₀ + 1)`, `c` the constant
of [FSG23, Thm. 3.14]. This is a bound of the form
`(c₁ n^{c₂})^{c₃ log₂ (n + 2)} 2^{c₄ n} (b₀ + 1)`, hence `2^{O(n)} (b₀ + 1)`. -/
theorem lipF_execLattice_ht_le (N : HNFOracle) (hG : G.PosDef) (hG' : G'.PosDef) {b₀ : ℕ}
    (h2 : 2 ≤ b₀) (hGH : ∀ i j, ht (G i j) ≤ b₀) (hGH' : ∀ i j, ht (G' i j) ≤ b₀) {k : ℕ}
    {C : List (Vec n)} {C' : List (Vec n')}
    (h : ExecLattice PF MO N.toHermiteOracle VO SO G G' (inputBasisF n) (inputBasisF n') k C C') :
    (∀ y ∈ C, ∀ a, ht (y a) + 1 ≤
      blockFactor SO.c n n' ^ (2 * Nat.log 2 n + 2) * 2 ^ (246 * n) * (b₀ + 1)) ∧
    ∀ y ∈ C', ∀ a, ht (y a) + 1 ≤
      blockFactor SO.c n n' ^ (2 * Nat.log 2 n + 2) * 2 ^ (246 * n) * (b₀ + 1) := by
  classical
  have key := h.ht_le_uniform N (isRationalForm_pairForm hG hG') (isRationalForm_pairForm hG hG')
    (inner_srcVec hG) (inner_tgtVec hG') (fun i => srcVec_mem_pairForm i)
    (fun j => tgtVec_mem_pairForm j) (linearIndependent_srcVec hG) (linearIndependent_tgtVec hG')
    (linearIndependent_inputBasisF n) (linearIndependent_inputBasisF n') hGH hGH'
    (fun x hx j => (ht_mem_inputBasisF_le hx j).trans h2)
    (fun x hx j => (ht_mem_inputBasisF_le hx j).trans h2)
  rwa [length_inputBasisF] at key

end LipF


/-! ### Returned cosets: generator heights (Lemma 8, Eq. (20)) -/

section Cosets

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n n' : ℕ} {b : Fin n → E}
  {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ}

/-- **Generator heights of a compact coset** (proof of Lemma 20: "A lattice isometry `u` between
Grams `Q, Q′` satisfies `|u_ij|² ≤ (Q′⁻¹)_ii Q_jj`"; Lemma 8's bound (20) with Cramer's rule): for a
valid compact coset whose reference basis `src` and metric `G` have entries of height at most `h`,
every element of the generated group, in particular every generator, has entries of height at most
`d² + d q + d³ q + q + 2`, where `q = n² (3 h + 1) + 2` bounds the Gram entries and `d = C.d`. The
bound depends only on the reference basis, not on how the generators were computed. -/
theorem ht_entry_le_of_mem_group (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ))
    (hbli : LinearIndependent ℝ b) {C : CosetF n n'} (hC : C.Valid G G') {h : ℕ}
    (hG : ∀ i j, ht (G i j) ≤ h) (hsrc : ∀ i k, ht (C.src i k) ≤ h) {g : GL (Fin C.d) ℤ}
    (hg : g ∈ C.group) (i j : Fin C.d) :
    ht (g.1 i j : ℚ) ≤ C.d * C.d + C.d * (n * n * (3 * h + 1) + 2) +
      C.d * (C.d * C.d * (n * n * (3 * h + 1) + 2)) + (n * n * (3 * h + 1) + 2) + 2 := by
  set q := n * n * (3 * h + 1) + 2 with hq
  set E₁ := C.d * C.d + C.d * q + C.d * (C.d * C.d * q) with hE₁
  have hQ : (C.gram G).PosDef := CosetF.posDef_gram hb hbli hC.linearIndependent
  have hQH : ∀ k l, ht (C.gram G k l) ≤ q := fun k l => by
    rw [CosetF.gram_apply]
    exact ht_form_le hG (hsrc k) (hsrc l)
  have habs := abs_entry_le_ceil_of_mem_closure hQ hC.isQIsometry hg i j
  have h₁ : |(C.gram G)⁻¹ i i| ≤ 2 ^ E₁ := abs_inv_apply_le_two_pow hQ.det_pos.ne' hQH i i
  have h₂ : |C.gram G j j| ≤ 2 ^ q :=
    (abs_le_two_pow_ht _).trans (pow_le_pow_right₀ (by norm_num) (hQH j j))
  have h₃ : (C.gram G)⁻¹ i i * C.gram G j j ≤ ((2 ^ (E₁ + q) : ℤ) : ℚ) := by
    calc (C.gram G)⁻¹ i i * C.gram G j j ≤ |(C.gram G)⁻¹ i i * C.gram G j j| := le_abs_self _
      _ = |(C.gram G)⁻¹ i i| * |C.gram G j j| := abs_mul _ _
      _ ≤ 2 ^ E₁ * 2 ^ q := mul_le_mul h₁ h₂ (abs_nonneg _) (by positivity)
      _ = ((2 ^ (E₁ + q) : ℤ) : ℚ) := by rw [← pow_add]; push_cast; rfl
  have h₄ : |g.1 i j| ≤ 2 ^ (E₁ + q) := habs.trans (Int.ceil_le.2 h₃)
  have h₅ : (g.1 i j).natAbs ≤ 2 ^ (E₁ + q) := by
    have : ((g.1 i j).natAbs : ℤ) ≤ 2 ^ (E₁ + q) := by rw [Int.natCast_natAbs]; exact h₄
    exact_mod_cast this
  exact ht_intCast_le_of_natAbs_le h₅

end Cosets

end SingleExponentialLIP
