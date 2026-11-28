import SingleExponentialLIP.Cost.AsmBounds2

/-!
# Lemma 18 at Level F: the heights of the label data, one level down

The label data of the assembly of indexed point sets (Lemma 18 of *Lattice Isomorphism in
Single-Exponential Time via the Geometry of Shortest Vectors*, §5.2) change from a node to its
children: Lemma 16 runs on the Gram matrix of the label basis, the child bases are the section bases
`M ∩ E₁`, `M ∩ E₂` (`sectionBasis`, `projBasis`; Lemma 1), the target labels are relabeled by `t⁻¹`
for the transversal elements `t`, the labels are projected onto `E₁`, `E₂`, and the generators are
restricted. The paper's bit-cost paragraph bounds this one-level growth by
`B_{j+1} + 1 ≤ (2 w_j)^{O(1)} (B_j + 1)` ("by Lemmas 1 and 16, projection, relabeling by `t⁻¹`, and
lattice intersection"). This module proves the corresponding explicit one-level bound
`asmStepHt c n h` (with `h` bounding the entries of `G`, of the label basis and of the labels), for
every datum of the frame and of the children, and iterates it over the depth (`asmLvlHt`).

The heights of the subspace `S` returned by Lemma 16 are not bounded by the interface
`BalancedSplit` (which only specifies the subgroup, the transversal and the dimension of `S`), nor is
the number of generators of the subgroup `H`; the hypothesis **`BSBounded BS c`** supplies the bounds
the paper states for Lemma 16 ("a basis of `S` in the original lattice coordinates has height
`w^{O(1)} (B* + 1)`", and generators compressed in the faithful action modulo three).

## Main definitions

* `asmCoordHt d b` (coordinates by Bareiss, `ht_coordsIn_le`), `asmActHt` (label maps,
  `ht_applyF_le`), `asmGrpHt d n h` (Lemma 8's (20) with Cramer, `ht_entry_le_of_mem_group`).
* The one-level bounds `asmQHt` (label Gram matrix), `asmSHt` (Lemma 16's `S`), `asmW1Ht`
  (`splitW₁`), `asmBHt` (the child bases), `asmRelHt` (relabeled labels), `asmLabHt` (projected
  labels), **`asmStepHt c n h`** (all of them and the restricted generators), and the iteration
  **`asmLvlHt c n h₀ j`** (depth `j`).
* **`BSBounded BS c`**: Lemma 16's outputs have at most `c (w + 1)^c` generators of `H` and basis
  entries of `S` of height at most `c (w + 1)^c (h + 1)` for Gram entries of height at most `h`.

## Main results

`ht_labelGram_le`, `ht_splitOut_le`, `ht_splitW₁_le`, `ht_splitB₁_le`, `ht_splitB₂_le`,
`ht_transversal_le`, `ht_act_le`, `ht_proj_le`, `ht_restrictGens_le` (namespace `AsmBounds`, at an
`AsmTab` with valid label data), and the comparisons with `asmStepHt`.
-/

namespace SingleExponentialLIP.AsmBounds

open scoped RealInnerProductSpace
open Algorithm Submodule

variable {n n' : ℕ}

/-! ### Coordinates, label maps and group elements -/

/-- The height bound of the coordinates of a vector in a family of `d` vectors, when all entries
have numerators and denominators at most `2^b` (Bareiss, `ratSolve_entry_bounds`). -/
def asmCoordHt (d b : ℕ) : ℕ :=
  (d + 2) * ((d + 2) + (d + 2) * b + 2) + 3

/-- **The coordinates of a vector in a family** (`coordsIn`, exact solving by Bareiss): entries of
height at most `asmCoordHt d b`. -/
theorem ht_coordsIn_le {m d : ℕ} {B : Fin d → Vec m} {y : Vec m} {b : ℕ}
    (hB : ∀ k l, ht (B k l) ≤ b) (hy : ∀ l, ht (y l) ≤ b) {c : Fin d → ℚ}
    (hc : coordsIn B y = some c) (k : Fin d) : ht (c k) ≤ asmCoordHt d b := by
  have hbd := Cslib.LinearAlgebra.ratSolve_entry_bounds ⟨cosetColTable B, List.ofFn y⟩ (b := b)
    (fun i j => by
      change ((cosetColTable B).toMatrix i j).num.natAbs ≤ 2 ^ b ∧
        ((cosetColTable B).toMatrix i j).den ≤ 2 ^ b
      rw [colTable_toMatrix_apply]
      exact ⟨(natAbs_num_le_two_pow_ht _).trans (Nat.pow_le_pow_right (by norm_num) (hB j i)),
        (den_le_two_pow_ht _).trans (Nat.pow_le_pow_right (by norm_num) (hB j i))⟩)
    (fun i => by
      change ((List.ofFn y).getD i 0).num.natAbs ≤ 2 ^ b ∧ ((List.ofFn y).getD i 0).den ≤ 2 ^ b
      rw [ofFn_getD y i]
      exact ⟨(natAbs_num_le_two_pow_ht _).trans (Nat.pow_le_pow_right (by norm_num) (hy i)),
        (den_le_two_pow_ht _).trans (Nat.pow_le_pow_right (by norm_num) (hy i))⟩)
  unfold coordsIn at hc
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 hc
  have hs := Cslib.LinearAlgebra.size_stageEntryBound_le m (d + 1) (2 ^ ((d + 2) * b))
  have hmin : min m (d + 1) + 1 ≤ d + 2 := by omega
  have hs₁ : (min m (d + 1) + 1).size ≤ d + 2 := (Nat.size_le_self _).trans hmin
  have hs₂ : (2 ^ ((d + 2) * b) + 1).size ≤ (d + 2) * b + 2 := by
    refine Nat.size_le.2 ?_
    have := Nat.one_le_two_pow (n := (d + 2) * b)
    rw [pow_add]
    omega
  have hs₃ : (min m (d + 1) + 1) * ((min m (d + 1) + 1).size + (2 ^ ((d + 2) * b) + 1).size) ≤
      (d + 2) * ((d + 2) + (d + 2) * b + 2) :=
    Nat.mul_le_mul hmin (by omega)
  show ht (x.getD k 0) ≤ _
  rw [List.getD_eq_getElem?_getD]
  rcases hq : x[(k : ℕ)]? with _ | q
  · rw [Option.getD_none, ht_zero]
    unfold asmCoordHt
    omega
  · rw [Option.getD_some]
    obtain ⟨h₁, h₂⟩ := hbd x hx q (List.mem_of_getElem? hq)
    have h₁' : q.num.natAbs ≤
        Cslib.LinearAlgebra.stageEntryBound m (d + 1) (2 ^ ((d + 2) * b)) := h₁
    have h₂' : q.den ≤ Cslib.LinearAlgebra.stageEntryBound m (d + 1) (2 ^ ((d + 2) * b)) := h₂
    have := ht_le_size_add_one h₁' h₂'
    unfold asmCoordHt
    omega

/-- The height bound of a label map applied to a vector, in a coset of rank `d` (coordinates, then
the images of the basis). -/
def asmActHt (d h hg : ℕ) : ℕ :=
  d * (asmCoordHt d h + (d * (hg + h + 1) + 2) + 1) + 2

/-- **A label map applied to a vector** (`CosetF.applyF`): entries of height at most
`asmActHt d h hg` for a reference basis, representative images and vector of height at most `h`, and
a matrix of height at most `hg`, in rank `C.d ≤ d`. -/
theorem ht_applyF_le {C : CosetF n n'} {g : GL (Fin C.d) ℤ} {x : Vec n} {d h hg : ℕ}
    (hd : C.d ≤ d) (hsrc : ∀ i k, ht (C.src i k) ≤ h) (hrep : ∀ i k, ht (C.rep i k) ≤ h)
    (hx : ∀ k, ht (x k) ≤ h) (hgg : ∀ i j, ht (g.1 i j : ℚ) ≤ hg) (k : Fin n') :
    ht (C.applyF g x k) ≤ asmActHt d h hg := by
  unfold CosetF.applyF linApplyF
  have hI : ∀ i l, ht (C.image g i l) ≤ C.d * (hg + h + 1) + 2 := by
    intro i l
    have e : C.image g i l = ∑ k, (g.1 k i : ℚ) * C.rep k l := by
      rw [CosetF.image, Finset.sum_apply]
      exact Finset.sum_congr rfl fun k _ => by rw [Pi.smul_apply, smul_eq_mul]
    rw [e]
    have h₁ := ht_sum_le_of_le (s := (Finset.univ : Finset (Fin C.d)))
      (f := fun k => (g.1 k i : ℚ) * C.rep k l) (h := hg + h) fun k _ => by
        have := ht_mul_le (g.1 k i : ℚ) (C.rep k l)
        have := hgg k i
        have := hrep k l
        omega
    rwa [Finset.card_univ, Fintype.card_fin] at h₁
  rcases hc : coordsIn C.src x with _ | c
  · simp only [Option.map_none, Option.getD_none, Pi.zero_apply, ht_zero]
    unfold asmActHt
    omega
  · simp only [Option.map_some, Option.getD_some]
    have e : (∑ i, c i • C.image g i) k = ∑ i, c i * C.image g i k := by
      rw [Finset.sum_apply]
      exact Finset.sum_congr rfl fun i _ => by rw [Pi.smul_apply, smul_eq_mul]
    rw [e]
    have hcoord := ht_coordsIn_le hsrc hx hc
    have h₁ := ht_sum_le_of_le (s := (Finset.univ : Finset (Fin C.d)))
      (f := fun i => c i * C.image g i k)
      (h := asmCoordHt C.d h + (C.d * (hg + h + 1) + 2)) fun i _ => by
        have := ht_mul_le (c i) (C.image g i k)
        have := hcoord i
        have := hI i k
        omega
    rw [Finset.card_univ, Fintype.card_fin] at h₁
    have h₂ : asmCoordHt C.d h ≤ asmCoordHt d h := by
      unfold asmCoordHt
      gcongr
    have h₃ : C.d * (asmCoordHt C.d h + (C.d * (hg + h + 1) + 2) + 1) ≤
        d * (asmCoordHt d h + (d * (hg + h + 1) + 2) + 1) :=
      Nat.mul_le_mul hd (by have := Nat.mul_le_mul_right (hg + h + 1) hd; omega)
    unfold asmActHt
    omega

/-- The height bound (20) for the elements of the group of a valid coset of rank `d` in dimension
`n` with source data of height at most `h` (`ht_entry_le_of_mem_group`). -/
def asmGrpHt (d n h : ℕ) : ℕ :=
  d * d + d * (n * n * (3 * h + 1) + 2) + d * (d * d * (n * n * (3 * h + 1) + 2)) +
    (n * n * (3 * h + 1) + 2) + 2

/-- `asmGrpHt` grows with the rank and the height. -/
theorem asmGrpHt_mono {d d' n h h' : ℕ} (hd : d ≤ d') (hh : h ≤ h') :
    asmGrpHt d n h ≤ asmGrpHt d' n h' := by
  unfold asmGrpHt
  gcongr

/-- **The entries of the elements of the group of a valid coset** of rank at most `d` (Lemma 8's
(20) with Cramer): height at most `asmGrpHt d n h`. -/
theorem ht_mem_group_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {b : Fin n → E}
    {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ}
    (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ)) (hbli : LinearIndependent ℝ b) {C : CosetF n n'}
    (hC : C.Valid G G') {d h : ℕ} (hd : C.d ≤ d) (hG : ∀ i j, ht (G i j) ≤ h)
    (hsrc : ∀ i k, ht (C.src i k) ≤ h) {g : GL (Fin C.d) ℤ} (hg : g ∈ C.group) (i j : Fin C.d) :
    ht (g.1 i j : ℚ) ≤ asmGrpHt d n h :=
  (ht_entry_le_of_mem_group hb hbli hC hG hsrc hg i j).trans (asmGrpHt_mono hd le_rfl)

/-! ### The one-level bounds -/

/-- The entries of the Gram matrix of the label basis. -/
def asmQHt (n h : ℕ) : ℕ :=
  3 * (n * n) * (h + 1)

/-- The entries of Lemma 16's basis of `S` (`BSBounded`). -/
def asmSHt (c n h : ℕ) : ℕ :=
  c * (n + 1) ^ c * (asmQHt n h + 1)

/-- The entries of `splitW₁ S` (the basis of `S` in source coordinates). -/
def asmW1Ht (c n h : ℕ) : ℕ :=
  n * (asmSHt c n h + h + 1) + 2

/-- The common bound of the data of a section basis call. -/
def asmH1 (c n h : ℕ) : ℕ :=
  max h (asmW1Ht c n h)

/-- **The entries of the child bases** `M ∩ E₁`, `M ∩ E₂` (`sectionBasis`, through `projBasis` for
`E₂`; Lemma 1). -/
def asmBHt (c n h : ℕ) : ℕ :=
  633 * (n * n) ^ 10 * (max (asmH1 c n h) (102 * (n * n) ^ 6 * (asmH1 c n h + 1)) + 1)

/-- **The entries of the relabeled target labels** `t⁻¹ z`. -/
def asmRelHt (n h : ℕ) : ℕ :=
  asmActHt n h (asmGrpHt n n h)

/-- **The entries of the projected labels** `π₁ y`, `π₂ y`, `π₁ (t⁻¹ z)`, `π₂ (t⁻¹ z)`. -/
def asmLabHt (c n h : ℕ) : ℕ :=
  32 * (n * n) ^ 4 * (max (asmRelHt n h) (asmBHt c n h) + 1)

/-- **The one-level height bound**: the child bases, the relabeled and projected labels, the
transversal elements and the restricted generators of a node whose label data have height at most
`h`. -/
def asmStepHt (c n h : ℕ) : ℕ :=
  max (asmLabHt c n h) (asmGrpHt n n (asmBHt c n h))

/-- **The height bound at depth `j`** of the recursion, from `h₀` at the root. -/
def asmLvlHt (c n h₀ : ℕ) : ℕ → ℕ
  | 0 => h₀
  | j + 1 => asmStepHt c n (asmLvlHt c n h₀ j)

section Comparisons

variable {c n h : ℕ}

/-- The height bound itself is below `asmH1`. -/
theorem le_asmH1 : h ≤ asmH1 c n h := le_max_left _ _

/-- The bound of `splitW₁` is below `asmH1`. -/
theorem asmW1Ht_le_asmH1 : asmW1Ht c n h ≤ asmH1 c n h := le_max_right _ _

/-- `1 ≤ (n²)^k` for `n ≥ 1`. -/
theorem one_le_sq_pow (hn : 1 ≤ n) (k : ℕ) : 1 ≤ (n * n) ^ k :=
  Nat.one_le_pow _ _ (Nat.mul_pos hn hn)

/-- The bound of `projBasis` on the way to `M ∩ E₂`. -/
theorem asmPB_le_asmBHt (hn : 1 ≤ n) :
    max (asmH1 c n h) (102 * (n * n) ^ 6 * (asmH1 c n h + 1)) ≤ asmBHt c n h := by
  set X := max (asmH1 c n h) (102 * (n * n) ^ 6 * (asmH1 c n h + 1)) with hX
  have h₂ : X + 1 ≤ (n * n) ^ 10 * (X + 1) := Nat.le_mul_of_pos_left _ (one_le_sq_pow hn 10)
  have h₃ : 633 * (n * n) ^ 10 * (X + 1) = 633 * ((n * n) ^ 10 * (X + 1)) := by ring
  unfold asmBHt
  rw [← hX, h₃]
  omega

/-- The data of the section basis calls are below `asmBHt`. -/
theorem asmH1_le_asmBHt (hn : 1 ≤ n) : asmH1 c n h ≤ asmBHt c n h :=
  (le_max_left _ _).trans (asmPB_le_asmBHt hn)

/-- The height bound itself is below `asmBHt`. -/
theorem le_asmBHt (hn : 1 ≤ n) : h ≤ asmBHt c n h := le_asmH1.trans (asmH1_le_asmBHt hn)

/-- The height bound itself is below `asmActHt`. -/
theorem le_asmActHt (hn : 1 ≤ n) {hg : ℕ} : h ≤ asmActHt n h hg := by
  unfold asmActHt
  have h₁ : hg + h + 1 ≤ n * (hg + h + 1) := Nat.le_mul_of_pos_left _ hn
  have h₂ : asmCoordHt n h + (n * (hg + h + 1) + 2) + 1 ≤
      n * (asmCoordHt n h + (n * (hg + h + 1) + 2) + 1) := Nat.le_mul_of_pos_left _ hn
  omega

/-- The height bound itself is below `asmRelHt`. -/
theorem le_asmRelHt (hn : 1 ≤ n) : h ≤ asmRelHt n h := le_asmActHt hn

/-- The relabeled labels are below `asmLabHt`. -/
theorem asmRelHt_le_asmLabHt (hn : 1 ≤ n) : asmRelHt n h ≤ asmLabHt c n h := by
  have h₁ := one_le_sq_pow hn 4
  have h₂ : asmRelHt n h ≤ max (asmRelHt n h) (asmBHt c n h) := le_max_left _ _
  unfold asmLabHt
  nlinarith

/-- The child bases are below `asmLabHt`. -/
theorem asmBHt_le_asmLabHt (hn : 1 ≤ n) : asmBHt c n h ≤ asmLabHt c n h := by
  have h₁ := one_le_sq_pow hn 4
  have h₂ : asmBHt c n h ≤ max (asmRelHt n h) (asmBHt c n h) := le_max_right _ _
  unfold asmLabHt
  nlinarith

/-- The projected labels are below the one-level bound. -/
theorem asmLabHt_le_asmStepHt : asmLabHt c n h ≤ asmStepHt c n h := le_max_left _ _

/-- The transversal elements are below the one-level bound. -/
theorem asmGrpHt_le_asmStepHt (hn : 1 ≤ n) : asmGrpHt n n h ≤ asmStepHt c n h :=
  (asmGrpHt_mono le_rfl (le_asmBHt hn)).trans (le_max_right _ _)

/-- The restricted generators are below the one-level bound. -/
theorem asmGrpB_le_asmStepHt : asmGrpHt n n (asmBHt c n h) ≤ asmStepHt c n h := le_max_right _ _

/-- The child bases are below the one-level bound. -/
theorem asmBHt_le_asmStepHt (hn : 1 ≤ n) : asmBHt c n h ≤ asmStepHt c n h :=
  (asmBHt_le_asmLabHt hn).trans asmLabHt_le_asmStepHt

/-- The relabeled labels are below the one-level bound. -/
theorem asmRelHt_le_asmStepHt (hn : 1 ≤ n) : asmRelHt n h ≤ asmStepHt c n h :=
  (asmRelHt_le_asmLabHt hn).trans asmLabHt_le_asmStepHt

/-- The one-level bound is at least the height bound. -/
theorem le_asmStepHt (hn : 1 ≤ n) : h ≤ asmStepHt c n h :=
  (le_asmBHt hn).trans (asmBHt_le_asmStepHt hn)

/-- The depth bounds increase with the depth. -/
theorem asmLvlHt_mono (hn : 1 ≤ n) (h₀ : ℕ) {j j' : ℕ} (hj : j ≤ j') :
    asmLvlHt c n h₀ j ≤ asmLvlHt c n h₀ j' := by
  induction hj with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (le_asmStepHt hn)

/-- The root bound is below every depth bound. -/
theorem le_asmLvlHt (hn : 1 ≤ n) (h₀ j : ℕ) : h₀ ≤ asmLvlHt c n h₀ j :=
  asmLvlHt_mono hn h₀ (Nat.zero_le j)

end Comparisons

/-! ### Lemma 16's outputs -/

/-- **Bounds on the outputs of Lemma 16** (a hypothesis: the interface `BalancedSplit` specifies the
subgroup, the transversal and the dimension of `S` only): on a positive definite Gram matrix `Q` of
size `w ≥ 2` with entries of height at most `h` and generators that are integral isometries, the
subgroup `H` has at most `c (w + 1)^c` generators and the basis of `S` has entries of height at most
`c (w + 1)^c (h + 1)` (Lemma 16 of the paper: a basis of `S` in the original lattice coordinates has
height `w^{O(1)} (B* + 1)`; the generators are compressed in the faithful action modulo three). -/
structure BSBounded (BS : BalancedSplit) (c : ℕ) : Prop where
  /-- The number of generators of the subgroup. -/
  gens_le : ∀ {w : ℕ} (Q : Matrix (Fin w) (Fin w) ℚ) (S : List (GL (Fin w) ℤ)), Q.PosDef →
    (∀ g ∈ S, IsQIsometry Q g) → 2 ≤ w → (BS.run Q S).1.length ≤ c * (w + 1) ^ c
  /-- The heights of the basis of the invariant subspace. -/
  ht_le : ∀ {w : ℕ} (Q : Matrix (Fin w) (Fin w) ℚ) (S : List (GL (Fin w) ℤ)) {h : ℕ}, Q.PosDef →
    (∀ g ∈ S, IsQIsometry Q g) → 2 ≤ w → (∀ i j, ht (Q i j) ≤ h) →
    ∀ s ∈ (BS.run Q S).2.2, ∀ i, ht (s i) ≤ c * (w + 1) ^ c * (h + 1)

/-! ### The data of a split node -/

section Node

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Module ℚ E] [IsScalarTower ℚ ℝ E] {Qr : Submodule ℚ E} {b : Fin n → E}
  {G : Matrix (Fin n) (Fin n) ℚ} {T : AsmTab n n'} {h : ℕ}

omit [FiniteDimensional ℝ E] [Module ℚ E] [IsScalarTower ℚ ℝ E] in
/-- **The label Gram matrix** (the input of Lemma 16): entries of height at most `asmQHt n h`. -/
theorem ht_labelGram_le (hn : 1 ≤ n) (hG : ∀ i j, ht (G i j) ≤ h)
    (hB : ∀ i k, ht (T.basis i k) ≤ h) (i j : Fin T.w) :
    ht (T.labelGram G i j) ≤ asmQHt n h := by
  show ht (form G (T.basis i) (T.basis j)) ≤ _
  exact ht_form_le_poly le_rfl (Nat.mul_pos hn hn) hG (hB i) (hB j)

omit [FiniteDimensional ℝ E] [Module ℚ E] [IsScalarTower ℚ ℝ E] in
/-- **Lemma 16's outputs at a node** with valid labels and `w ≥ 2` (`BSBounded`): at most
`c (n + 1)^c` generators of `H`, and the basis of `S` of height at most `asmSHt c n h`, with at most
`w` vectors. -/
theorem splitOut_bounds {BS : BalancedSplit} {c : ℕ} (hBS : BSBounded BS c)
    (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ)) (hbli : LinearIndependent ℝ b)
    (hL : T.toInst.LabelsOK G) (hw : 2 ≤ T.w) (hwn : T.w ≤ n) (hn : 1 ≤ n)
    (hG : ∀ i j, ht (G i j) ≤ h) (hB : ∀ i k, ht (T.basis i k) ≤ h) :
    (T.splitOut BS G).1.length ≤ c * (n + 1) ^ c ∧
      (∀ s ∈ (T.splitOut BS G).2.2, ∀ i, ht (s i) ≤ asmSHt c n h) ∧
      (T.splitOut BS G).2.2.length ≤ T.w := by
  have hPD : (T.labelGram G).PosDef := CosetF.posDef_gram hb hbli hL.li
  have hpow : c * (T.w + 1) ^ c ≤ c * (n + 1) ^ c :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  refine ⟨(hBS.gens_le _ _ hPD hL.iso hw).trans hpow, fun s hs i => ?_, ?_⟩
  · refine (hBS.ht_le _ _ hPD hL.iso hw (ht_labelGram_le hn hG hB) s hs i).trans ?_
    unfold asmSHt
    exact Nat.mul_le_mul_right _ hpow
  · obtain ⟨-, -, -, -, -, -, -, h3⟩ := T.toInst.splitOut_spec BS hb hbli hL hw
    have : 3 * (T.splitOut BS G).2.2.length ≤ 2 * T.w := h3
    omega

omit [FiniteDimensional ℝ E] [Module ℚ E] [IsScalarTower ℚ ℝ E] in
/-- **The basis of `S` in source coordinates** (`splitW₁`): entries of height at most
`n (hs + h + 1) + 2`. -/
theorem ht_splitW₁_le (hwn : T.w ≤ n) {S : List (Vec T.w)} {hs : ℕ}
    (hS : ∀ s ∈ S, ∀ i, ht (s i) ≤ hs) (hB : ∀ i k, ht (T.basis i k) ≤ h) :
    ∀ v ∈ T.splitW₁ S, ∀ k, ht (v k) ≤ n * (hs + h + 1) + 2 := by
  intro v hv k
  obtain ⟨s, hsS, rfl⟩ := List.mem_map.1 hv
  have e : (∑ i, s i • T.basis i) k = ∑ i, s i * T.basis i k := by
    rw [Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ => by rw [Pi.smul_apply, smul_eq_mul]
  rw [e]
  have h₁ := ht_sum_le_of_le (s := (Finset.univ : Finset (Fin T.w)))
    (f := fun i => s i * T.basis i k) (h := hs + h) fun i _ => by
      have := ht_mul_le (s i) (T.basis i k)
      have := hS s hsS i
      have := hB i k
      omega
  rw [Finset.card_univ, Fintype.card_fin] at h₁
  have := Nat.mul_le_mul_right (hs + h + 1) hwn
  omega

variable (O : SquareHNFOracle)

omit [FiniteDimensional ℝ E] [Module ℚ E] [IsScalarTower ℚ ℝ E] in
/-- **The child bases** `M ∩ E₁`, `M ∩ E₂` at a node with valid labels and `w ≥ 2`: entries of
height at most `asmBHt c n h` (Lemma 1, `ht_sectionBasis_le_poly`, `ht_projBasis_le_poly`). -/
theorem ht_splitB_le {BS : BalancedSplit} {c : ℕ} (hBS : BSBounded BS c)
    (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ)) (hbli : LinearIndependent ℝ b)
    (hL : T.toInst.LabelsOK G) (hw : 2 ≤ T.w) (hwn : T.w ≤ n) (hn : 1 ≤ n)
    (hG : ∀ i j, ht (G i j) ≤ h) (hB : ∀ i k, ht (T.basis i k) ≤ h) :
    (∀ v ∈ T.splitB₁ BS (SquareHNFOracle.toHNFOracle O).toHermiteOracle G, ∀ k,
      ht (v k) ≤ asmBHt c n h) ∧
    ∀ v ∈ T.splitB₂ BS (SquareHNFOracle.toHNFOracle O).toHermiteOracle G, ∀ k,
      ht (v k) ≤ asmBHt c n h := by
  obtain ⟨-, hS, hSlen⟩ := splitOut_bounds hBS hb hbli hL hw hwn hn hG hB
  have hW := ht_splitW₁_le hwn hS hB
  have hm : n * n ≤ n * n := le_rfl
  have hBl : (List.ofFn T.basis).length * n ≤ n * n := by
    rw [List.length_ofFn]
    exact Nat.mul_le_mul_right _ hwn
  have hWl : (T.splitW₁ (T.splitOut BS G).2.2).length * n ≤ n * n := by
    unfold AsmTab.splitW₁
    rw [List.length_map]
    exact Nat.mul_le_mul_right _ (hSlen.trans hwn)
  have hG₁ : ∀ i j, ht (G i j) ≤ asmH1 c n h := fun i j => (hG i j).trans le_asmH1
  have hB₁ : ∀ x ∈ List.ofFn T.basis, ∀ k, ht (x k) ≤ asmH1 c n h := by
    intro x hx k
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
    exact (hB i k).trans le_asmH1
  have hW₁ : ∀ x ∈ T.splitW₁ (T.splitOut BS G).2.2, ∀ k, ht (x k) ≤ asmH1 c n h :=
    fun x hx k => (hW x hx k).trans asmW1Ht_le_asmH1
  refine ⟨fun v hv k => ?_, fun v hv k => ?_⟩
  · have h₁ := ht_sectionBasis_le_poly (SquareHNFOracle.toHNFOracle O) hm hBl hWl hG₁ hB₁ hW₁ hv k
    refine h₁.trans ?_
    have h₂ := one_le_sq_pow hn 10
    unfold asmBHt
    have : asmH1 c n h + 1 ≤
        max (asmH1 c n h) (102 * (n * n) ^ 6 * (asmH1 c n h + 1)) + 1 := by
      have := le_max_left (asmH1 c n h) (102 * (n * n) ^ 6 * (asmH1 c n h + 1))
      omega
    exact Nat.mul_le_mul_left _ this
  · set P := projBasis (SquareHNFOracle.toHNFOracle O).toHermiteOracle G (List.ofFn T.basis)
      (T.splitW₁ (T.splitOut BS G).2.2) with hP
    have hPl : P.length * n ≤ n * n := by
      refine le_trans (Nat.mul_le_mul_right _ ?_) hBl
      rw [hP, projBasis]
      refine (length_spanBasis_le _ _).trans ?_
      rw [List.length_map]
    set H₂ := max (asmH1 c n h) (102 * (n * n) ^ 6 * (asmH1 c n h + 1)) with hH₂
    have hPH : ∀ x ∈ P, ∀ k, ht (x k) ≤ H₂ := fun x hx k =>
      (ht_projBasis_le_poly (SquareHNFOracle.toHNFOracle O) hm hBl hWl hG₁ hB₁ hW₁ hx k).trans
        (le_max_right _ _)
    have h₁ := ht_sectionBasis_le_poly (SquareHNFOracle.toHNFOracle O) hm hBl hPl
      (fun i j => (hG₁ i j).trans (le_max_left _ _))
      (fun x hx k => (hB₁ x hx k).trans (le_max_left _ _)) hPH hv k
    exact h₁

omit [FiniteDimensional ℝ E] [Module ℚ E] [IsScalarTower ℚ ℝ E] in
/-- **The transversal elements and their inverses** at a node with valid labels and `w ≥ 2`
(elements of the label group, Lemma 8's (20)): entries of height at most `asmGrpHt n n h`. -/
theorem ht_transversal_le {BS : BalancedSplit} (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ))
    (hbli : LinearIndependent ℝ b) (hL : T.toInst.LabelsOK G) (hw : 2 ≤ T.w) (hwn : T.w ≤ n)
    (hG : ∀ i j, ht (G i j) ≤ h) (hB : ∀ i k, ht (T.basis i k) ≤ h) {t : GL (Fin T.w) ℤ}
    (htR : t ∈ (T.splitOut BS G).2.1) :
    (∀ i j, ht (t.1 i j : ℚ) ≤ asmGrpHt n n h) ∧ ∀ i j, ht ((t⁻¹).1 i j : ℚ) ≤ asmGrpHt n n h := by
  obtain ⟨-, hR, -⟩ := T.toInst.splitOut_spec BS hb hbli hL hw
  have htg : t ∈ T.labelCoset.group := hR t htR
  exact ⟨fun i j => ht_mem_group_le hb hbli hL.valid hwn hG hB htg i j,
    fun i j => ht_mem_group_le hb hbli hL.valid hwn hG hB (inv_mem htg) i j⟩

omit [FiniteDimensional ℝ E] [Module ℚ E] [IsScalarTower ℚ ℝ E] in
/-- **The relabeled target labels** `t⁻¹ z` for a transversal element `t`: entries of height at most
`asmRelHt n h`. -/
theorem ht_act_inv_le {BS : BalancedSplit} (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ))
    (hbli : LinearIndependent ℝ b) (hL : T.toInst.LabelsOK G) (hw : 2 ≤ T.w) (hwn : T.w ≤ n)
    (hG : ∀ i j, ht (G i j) ≤ h) (hB : ∀ i k, ht (T.basis i k) ≤ h) {t : GL (Fin T.w) ℤ}
    (htR : t ∈ (T.splitOut BS G).2.1) {z : Vec n} (hz : ∀ k, ht (z k) ≤ h) (k : Fin n) :
    ht (T.act t⁻¹ z k) ≤ asmRelHt n h :=
  ht_applyF_le (C := T.labelCoset) hwn hB hB hz
    (ht_transversal_le hb hbli hL hw hwn hG hB htR).2 k

omit [FiniteDimensional ℝ E] [Module ℚ E] [IsScalarTower ℚ ℝ E] in
/-- **The projected labels** onto a child basis of at most `n` vectors of height at most
`asmBHt c n h`: for a label of height at most `asmRelHt n h` (in particular every label of height
at most `h`), entries of height at most `asmLabHt c n h`. -/
theorem ht_proj_le {c : ℕ} (hn : 1 ≤ n) {V : List (Vec n)} (hVn : V.length ≤ n)
    (hG : ∀ i j, ht (G i j) ≤ h) (hV : ∀ v ∈ V, ∀ k, ht (v k) ≤ asmBHt c n h) {y : Vec n}
    (hy : ∀ k, ht (y k) ≤ asmRelHt n h) (k : Fin n) :
    ht (projF G V y k) ≤ asmLabHt c n h := by
  have hm : n * n ≤ n * n := le_rfl
  have hVl : V.length * n ≤ n * n := Nat.mul_le_mul_right _ hVn
  set M := max (asmRelHt n h) (asmBHt c n h) with hM
  have hG' : ∀ i j, ht (G i j) ≤ M := fun i j =>
    ((hG i j).trans (le_asmRelHt hn)).trans (le_max_left _ _)
  exact ht_projF_le_poly hm hVl hG' (fun v hv k => (hV v hv k).trans (le_max_right _ _))
    (fun k => (hy k).trans (le_max_left _ _)) k

omit [FiniteDimensional ℝ E] [Module ℚ E] [IsScalarTower ℚ ℝ E] in
/-- **The restricted generators** (the generators of a child label group, a valid coset over a child
basis of at most `n` vectors of height at most `asmBHt c n h`): entries of height at most
`asmGrpHt n n (asmBHt c n h)`. -/
theorem ht_child_gens_le {c : ℕ} (hn : 1 ≤ n) (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ))
    (hbli : LinearIndependent ℝ b) {C : CosetF n n} (hC : C.Valid G G) (hd : C.d ≤ n)
    (hG : ∀ i j, ht (G i j) ≤ h) (hsrc : ∀ i k, ht (C.src i k) ≤ asmBHt c n h) {g : GL (Fin C.d) ℤ}
    (hg : g ∈ C.gens) (i j : Fin C.d) : ht (g.1 i j : ℚ) ≤ asmGrpHt n n (asmBHt c n h) :=
  ht_mem_group_le hb hbli hC hd (fun i j => (hG i j).trans (le_asmBHt hn)) hsrc
    (Subgroup.subset_closure hg) i j

end Node

end SingleExponentialLIP.AsmBounds
