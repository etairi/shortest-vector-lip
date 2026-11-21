import SingleExponentialLIP.Algorithm.Oracles
import SingleExponentialLIP.Shell.Cut

/-!
# Level F: bases of integer spans, sections and projections (Lemma 1)

Lemma 1 of the paper (*Coordinate bounds*) computes "bases for an integer column span and for its
intersection with a rational subspace, and rational orthogonal projectors", with
polynomial-time integer normal forms [KB79]. Here [KB79] is the oracle `HermiteOracle` of
`Algorithm/Oracles.lean`: a unimodular multiplier `U` and a rank `r` such that the first `r` rows
of `U A` are linearly independent and the others vanish. This module builds the corresponding
Level-F procedures on it and proves them correct for every oracle meeting that specification.
Vectors are rows here (the paper uses columns).

* `commonDen B`, `intRows B`: a positive common denominator of a list `B` of coordinate vectors
  (the least common multiple of the entry denominators) and the integer matrix
  `commonDen B • B` (`intRows_cast`).
* `spanBasis H B`: the first `r` rows of `U * intRows B`, divided by `commonDen B`. They are
  `ℚ`-linearly independent (`linearIndependent_spanBasis`) and span `ℤB` over `ℤ`
  (`span_spanBasis`), so their realizations form a basis of the lattice `latticeOf b B`
  (`latticeOf_spanBasis`), whose rank is their number (`length_spanBasis`).
* `intKernel H A`: the rows `i ≥ r` of `U`, a basis of the integral left kernel
  `{c | c ᵥ* A = 0}` (`linearIndependent_intKernel`, `mem_span_intKernel_iff`).
* `sectionBasis H G B W`: a basis of the section `ℤB ∩ ⟨W⟩` (`latticeOf_sectionBasis`), the
  lattice `K₁ = J ∩ W` of Step 3 of `Shell_D` (`cutLattice`). An integer combination
  `Σᵢ uᵢ • B[i]` lies in `⟨W⟩` exactly when `u` is an integer relation among the projections
  `π_{W⊥} B[i]`, so an integral kernel of these projections generates the section.
* `projBasis H G B W`: a basis of the projection `π_{W⊥} ℤB` (`latticeOf_projBasis`), the lattice
  `K₂` of Step 3 and the lattice `π_{V⊥} K` of Lemma 3 and Proposition 1 (`projAway`).

The correctness statements for sections and projections are for a real family `b` with Gram
matrix `G` lying in a rational form `Q` (the Level-F conventions); the section also needs `b` to
be linearly independent. The height bounds of Lemma 1 (output entries of height
`m^{O(1)} (H + 1)`) are not treated in this module.

## Main results

* `SingleExponentialLIP.Algorithm.span_spanBasis`, `linearIndependent_spanBasis`,
  `latticeOf_spanBasis`, `length_spanBasis`: integral bases of integer spans.
* `SingleExponentialLIP.Algorithm.linearIndependent_intKernel`, `mem_span_intKernel_iff`,
  `span_intKernel`: integral kernels.
* `SingleExponentialLIP.Algorithm.realize_mem_span_iff`, `projAwayF_add`: a realized vector lies
  in `⟨W⟩` iff `projAwayF G W` kills it, and `projAwayF G W` is additive.
* `SingleExponentialLIP.Algorithm.latticeOf_sectionBasis`, `linearIndependent_sectionBasis`,
  `length_sectionBasis`, `length_sectionBasis_of_mem`: sections `ℤB ∩ ⟨W⟩`.
* `SingleExponentialLIP.Algorithm.latticeOf_projBasis`, `linearIndependent_projBasis`,
  `length_projBasis`, `length_projBasis_add`: projections `π_{W⊥} ℤB`.
-/

namespace SingleExponentialLIP.Algorithm

open scoped RealInnerProductSpace Matrix
open Submodule

variable {n : ℕ}

/-! ### Lists given by `List.ofFn` -/

section OfFn

/-- The members of `List.ofFn f` are the values of `f`. -/
theorem setOf_mem_ofFn {α : Type*} {m : ℕ} (f : Fin m → α) :
    {x | x ∈ List.ofFn f} = Set.range f :=
  Set.ext fun _ => List.mem_ofFn

/-- Linear independence of `List.ofFn f`, as a family, is that of `f`. -/
theorem linearIndependent_ofFn_get {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    {m : ℕ} (f : Fin m → M) :
    LinearIndependent R (List.ofFn f).get ↔ LinearIndependent R f := by
  have h : (List.ofFn f).get = f ∘ finCongr List.length_ofFn := by
    funext i
    rw [List.get_ofFn]
    rfl
  rw [h, linearIndependent_equiv]

end OfFn

/-! ### Clearing denominators -/

section Denominators

/-- A positive common denominator of the entries of a finite family of coordinate vectors: the
least common multiple of the entry denominators. -/
def famDen {k : ℕ} (P : Fin k → Vec n) : ℕ :=
  (Finset.univ : Finset (Fin k × Fin n)).lcm fun p => (P p.1 p.2).den

/-- The common denominator of a family is positive. -/
theorem famDen_pos {k : ℕ} (P : Fin k → Vec n) : 0 < famDen P := by
  refine Nat.pos_of_ne_zero fun h => ?_
  obtain ⟨p, -, hp⟩ := Finset.lcm_eq_zero_iff.1 h
  exact (P p.1 p.2).den_nz hp

/-- Every entry denominator divides the common denominator. -/
theorem den_dvd_famDen {k : ℕ} (P : Fin k → Vec n) (i : Fin k) (j : Fin n) :
    (P i j).den ∣ famDen P :=
  Finset.dvd_lcm (f := fun p : Fin k × Fin n => (P p.1 p.2).den) (Finset.mem_univ (i, j))

/-- The integer matrix of a family with cleared denominators: row `i` is `famDen P • P i`. -/
def famRows {k : ℕ} (P : Fin k → Vec n) : Matrix (Fin k) (Fin n) ℤ :=
  fun i j => ((famDen P / (P i j).den : ℕ) : ℤ) * (P i j).num

/-- The entries of `famRows P` are those of `P` times `famDen P`. -/
theorem famRows_cast {k : ℕ} (P : Fin k → Vec n) (i : Fin k) (j : Fin n) :
    (famRows P i j : ℚ) = famDen P * P i j := by
  have hd : ((P i j).den : ℚ) ≠ 0 := by exact_mod_cast (P i j).den_nz
  calc (famRows P i j : ℚ) = ((famDen P / (P i j).den : ℕ) : ℚ) * (P i j).num := by
        rw [show famRows P i j = ((famDen P / (P i j).den : ℕ) : ℤ) * (P i j).num from rfl,
          Int.cast_mul, Int.cast_natCast]
    _ = famDen P / (P i j).den * (P i j).num := by
        rw [Nat.cast_div (den_dvd_famDen P i j) hd]
    _ = famDen P * ((P i j).num / (P i j).den) := by ring
    _ = famDen P * P i j := by rw [Rat.num_div_den]

/-- An integer row combination of `famRows P` vanishes exactly when the same combination of the
family vanishes. -/
theorem famRows_vecMul_eq_zero_iff {k : ℕ} (P : Fin k → Vec n) (u : Fin k → ℤ) :
    u ᵥ* famRows P = 0 ↔ ∑ i, u i • P i = 0 := by
  have hd : (famDen P : ℚ) ≠ 0 := by exact_mod_cast (famDen_pos P).ne'
  have key : ∀ j, (((u ᵥ* famRows P) j : ℤ) : ℚ) = famDen P * (∑ i, u i • P i) j := by
    intro j
    have h2 : (∑ i, u i • P i) j = ∑ i, (u i : ℚ) * P i j := by
      rw [Finset.sum_apply]
      exact Finset.sum_congr rfl fun i _ => by rw [Pi.smul_apply, zsmul_eq_mul]
    rw [h2, Finset.mul_sum]
    simp only [Matrix.vecMul, dotProduct, Int.cast_sum, Int.cast_mul, famRows_cast]
    exact Finset.sum_congr rfl fun i _ => by ring
  constructor
  · intro h
    funext j
    have hj := key j
    rw [h, Pi.zero_apply, Int.cast_zero, eq_comm, mul_eq_zero] at hj
    exact hj.resolve_left hd
  · intro h
    funext j
    have hj := key j
    rw [h, Pi.zero_apply, mul_zero] at hj
    exact_mod_cast hj

/-- **Clearing denominators.** A positive common denominator of a list of coordinate vectors. -/
def commonDen (B : List (Vec n)) : ℕ := famDen B.get

/-- **Clearing denominators.** The integer matrix `commonDen B • B`. -/
def intRows (B : List (Vec n)) : Matrix (Fin B.length) (Fin n) ℤ := famRows B.get

/-- The common denominator is positive. -/
theorem commonDen_pos (B : List (Vec n)) : 0 < commonDen B := famDen_pos _

/-- The entries of `intRows B` are those of `B` times `commonDen B`. -/
theorem intRows_cast (B : List (Vec n)) (i : Fin B.length) (j : Fin n) :
    (intRows B i j : ℚ) = commonDen B * B[i] j :=
  famRows_cast B.get i j

end Denominators

/-! ### Row lattices and the Hermite oracle -/

section Hermite

variable (H : HermiteOracle)

/-- The rows of `U * A` are integer combinations of the rows of `A`. -/
theorem span_range_mul_le {k k' m : ℕ} (U : Matrix (Fin k') (Fin k) ℤ)
    (A : Matrix (Fin k) (Fin m) ℤ) :
    span ℤ (Set.range (U * A).row) ≤ span ℤ (Set.range A.row) := by
  rw [span_le]
  rintro _ ⟨i, rfl⟩
  have h : (U * A).row i = ∑ l, U i l • A.row l := Matrix.vecMul_eq_sum (U i) A
  rw [SetLike.mem_coe, h]
  exact sum_mem fun l _ => smul_mem _ _ (subset_span ⟨l, rfl⟩)

/-- A unimodular multiplier does not change the row lattice. -/
theorem span_range_mul_of_isUnit {k m : ℕ} {U : Matrix (Fin k) (Fin k) ℤ} (hU : IsUnit U)
    (A : Matrix (Fin k) (Fin m) ℤ) :
    span ℤ (Set.range (U * A).row) = span ℤ (Set.range A.row) := by
  refine le_antisymm (span_range_mul_le U A) ?_
  obtain ⟨V, hV⟩ : ∃ V : Matrix (Fin k) (Fin k) ℤ, V * U = 1 := by
    obtain ⟨u, rfl⟩ := hU
    exact ⟨_, u.inv_mul⟩
  have hA : V * (U * A) = A := by rw [← Matrix.mul_assoc, hV, Matrix.one_mul]
  calc span ℤ (Set.range A.row) = span ℤ (Set.range (V * (U * A)).row) := by rw [hA]
    _ ≤ span ℤ (Set.range (U * A).row) := span_range_mul_le _ _

/-- The rows of the oracle's echelon form `U * A` before its rank `r`. -/
def hermiteRows {k m : ℕ} (A : Matrix (Fin k) (Fin m) ℤ) : Fin (H.run A).2 → Fin m → ℤ :=
  fun i => ((H.run A).1 * A) (Fin.castLE (H.rank_le A) i)

/-- The Hermite rows are linearly independent (the oracle's specification). -/
theorem linearIndependent_hermiteRows {k m : ℕ} (A : Matrix (Fin k) (Fin m) ℤ) :
    LinearIndependent ℤ (hermiteRows H A) :=
  H.linearIndependent A

/-- The Hermite rows span the row lattice of `A`. -/
theorem span_hermiteRows {k m : ℕ} (A : Matrix (Fin k) (Fin m) ℤ) :
    span ℤ (Set.range (hermiteRows H A)) = span ℤ (Set.range A.row) := by
  rw [← span_range_mul_of_isUnit (H.isUnit A) A]
  apply le_antisymm
  · apply span_mono
    rintro _ ⟨i, rfl⟩
    exact ⟨_, rfl⟩
  · rw [span_le]
    rintro _ ⟨i, rfl⟩
    by_cases hi : (i : ℕ) < (H.run A).2
    · exact subset_span ⟨⟨i, hi⟩, rfl⟩
    · rw [SetLike.mem_coe, Matrix.row, H.zero_row A i (not_lt.1 hi)]
      exact zero_mem _

/-- Division of integer vectors by a natural number `d`, as a `ℤ`-linear map. -/
def divCast (d : ℕ) : (Fin n → ℤ) →ₗ[ℤ] Vec n where
  toFun v j := (v j : ℚ) / d
  map_add' v w := by
    funext j
    simp [add_div]
  map_smul' z v := by
    funext j
    simp [mul_div_assoc]

/-- The entries of `divCast d v`. -/
theorem divCast_apply (d : ℕ) (v : Fin n → ℤ) (j : Fin n) : divCast d v j = (v j : ℚ) / d :=
  rfl

/-- Division by a positive integer is injective. -/
theorem divCast_injective {d : ℕ} (hd : 0 < d) : Function.Injective (divCast (n := n) d) := by
  intro v w h
  funext j
  have h' := congrFun h j
  rw [divCast_apply, divCast_apply] at h'
  have hd' : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  exact_mod_cast (div_left_inj₀ hd').1 h'

/-- Dividing the rows of `intRows B` by `commonDen B` recovers `B`. -/
theorem divCast_intRows (B : List (Vec n)) (i : Fin B.length) :
    divCast (commonDen B) (intRows B i) = B.get i := by
  funext j
  have hd : (commonDen B : ℚ) ≠ 0 := by exact_mod_cast (commonDen_pos B).ne'
  rw [divCast_apply, intRows_cast, mul_div_cancel_left₀ _ hd]
  rfl

/-- **Integral basis of an integer span** ([KB79], Lemma 1). The first `r` rows of
`U * intRows B` for the oracle's output `(U, r)`, divided by `commonDen B`. -/
def spanBasis (B : List (Vec n)) : List (Vec n) :=
  List.ofFn fun i j => (hermiteRows H (intRows B) i j : ℚ) / commonDen B

/-- `spanBasis H B` is the image of the Hermite rows under division by `commonDen B`. -/
theorem spanBasis_eq (B : List (Vec n)) :
    spanBasis H B = List.ofFn (divCast (commonDen B) ∘ hermiteRows H (intRows B)) :=
  rfl

/-- **Integral basis, span.** `spanBasis H B` spans the integer span of `B`. -/
theorem span_spanBasis (B : List (Vec n)) :
    span ℤ {x | x ∈ spanBasis H B} = span ℤ {x | x ∈ B} := by
  have hB : {x | x ∈ B} = divCast (commonDen B) '' Set.range (intRows B).row := by
    rw [← Set.range_list_get, ← Set.range_comp]
    congr 1
    funext i
    exact (divCast_intRows B i).symm
  rw [spanBasis_eq, setOf_mem_ofFn, Set.range_comp, hB, ← map_span, ← map_span,
    span_hermiteRows]

/-- **Integral basis, independence.** `spanBasis H B` is linearly independent over `ℚ`. -/
theorem linearIndependent_spanBasis (B : List (Vec n)) :
    LinearIndependent ℚ (spanBasis H B).get := by
  rw [spanBasis_eq, linearIndependent_ofFn_get]
  have hker : LinearMap.ker (divCast (n := n) (commonDen B)) = ⊥ :=
    LinearMap.ker_eq_bot.2 (divCast_injective (commonDen_pos B))
  exact (LinearIndependent.iff_fractionRing ℤ ℚ).1
    ((linearIndependent_hermiteRows H (intRows B)).map' _ hker)

/-- **Integral kernel** ([KB79], Lemma 1). The rows `i ≥ r` of the oracle's multiplier `U` for
`A`. -/
def intKernel {k m : ℕ} (A : Matrix (Fin k) (Fin m) ℤ) : List (Fin k → ℤ) :=
  List.ofFn fun i : Fin (k - (H.run A).2) =>
    (H.run A).1 ⟨(H.run A).2 + i, by have := i.2; omega⟩

/-- **Integral kernel, independence.** The kernel rows are linearly independent. -/
theorem linearIndependent_intKernel {k m : ℕ} (A : Matrix (Fin k) (Fin m) ℤ) :
    LinearIndependent ℤ (intKernel H A).get := by
  rw [intKernel, linearIndependent_ofFn_get]
  exact (Matrix.linearIndependent_rows_of_isUnit (H.isUnit A)).comp
    (fun i : Fin (k - (H.run A).2) => (⟨(H.run A).2 + i, by have := i.2; omega⟩ : Fin k))
    fun i j h => Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))

/-- **Integral kernel, span.** The integer combinations of the kernel rows are exactly the
integer vectors `c` with `c ᵥ* A = 0`. -/
theorem mem_span_intKernel_iff {k m : ℕ} (A : Matrix (Fin k) (Fin m) ℤ) (c : Fin k → ℤ) :
    c ∈ span ℤ {u | u ∈ intKernel H A} ↔ c ᵥ* A = 0 := by
  have hr : (H.run A).2 ≤ k := H.rank_le A
  constructor
  · intro hc
    have hle : span ℤ {u | u ∈ intKernel H A} ≤ LinearMap.ker A.vecMulLinear := by
      rw [span_le]
      intro u hu
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hu
      rw [SetLike.mem_coe, LinearMap.mem_ker, Matrix.vecMulLinear_apply]
      exact H.zero_row A _ (Nat.le_add_right _ _)
    have := LinearMap.mem_ker.1 (hle hc)
    rwa [Matrix.vecMulLinear_apply] at this
  · intro hc
    obtain ⟨x, rfl⟩ : ∃ x, x ᵥ* (H.run A).1 = c := by
      obtain ⟨u, hu⟩ := H.isUnit A
      refine ⟨c ᵥ* ↑u⁻¹, ?_⟩
      rw [Matrix.vecMul_vecMul, ← hu, u.inv_mul, Matrix.vecMul_one]
    -- the coefficients below the rank vanish
    have hsum : ∑ j : Fin (H.run A).2, x (Fin.castLE hr j) • hermiteRows H A j = 0 := by
      have h1 : x ᵥ* ((H.run A).1 * A) = 0 := by rw [← Matrix.vecMul_vecMul, hc]
      rw [Matrix.vecMul_eq_sum] at h1
      refine (Fintype.sum_of_injective (Fin.castLE hr) (Fin.castLE_injective hr) _ _ ?_
        fun j => rfl).trans h1
      intro i hi
      have hri : (H.run A).2 ≤ (i : ℕ) := by
        by_contra h
        exact hi ⟨⟨i, by omega⟩, rfl⟩
      rw [H.zero_row A i hri, smul_zero]
    have hx0 : ∀ j : Fin (H.run A).2, x (Fin.castLE hr j) = 0 :=
      Fintype.linearIndependent_iff.1 (linearIndependent_hermiteRows H A) _ hsum
    rw [Matrix.vecMul_eq_sum]
    refine sum_mem fun i _ => ?_
    by_cases hi : (i : ℕ) < (H.run A).2
    · rw [show x i = 0 from hx0 ⟨i, hi⟩, zero_smul]
      exact zero_mem _
    · refine smul_mem _ _ (subset_span (List.mem_ofFn.2 ⟨⟨i - (H.run A).2, by omega⟩, ?_⟩))
      show (H.run A).1 _ = (H.run A).1 i
      refine congrArg (H.run A).1 (Fin.ext ?_)
      show (H.run A).2 + ((i : ℕ) - (H.run A).2) = i
      omega

/-- **Integral kernel, span**, as an equality of submodules. -/
theorem span_intKernel {k m : ℕ} (A : Matrix (Fin k) (Fin m) ℤ) :
    span ℤ {u | u ∈ intKernel H A} = LinearMap.ker A.vecMulLinear := by
  ext c
  rw [mem_span_intKernel_iff, LinearMap.mem_ker, Matrix.vecMulLinear_apply]

end Hermite

/-! ### Integer combinations, sections and projections -/

section Combinations

variable (H : HermiteOracle)

/-- The integer combination `Σᵢ uᵢ • B[i]` of a list of coordinate vectors. -/
def intCombo (B : List (Vec n)) (u : Fin B.length → ℤ) : Vec n := ∑ i, u i • B.get i

/-- `intCombo B` is additive: zero. -/
theorem intCombo_zero (B : List (Vec n)) : intCombo B 0 = 0 := by
  simp [intCombo]

/-- `intCombo B` is additive. -/
theorem intCombo_add (B : List (Vec n)) (u v : Fin B.length → ℤ) :
    intCombo B (u + v) = intCombo B u + intCombo B v := by
  simp [intCombo, add_smul, Finset.sum_add_distrib]

/-- `intCombo B` is `ℤ`-linear. -/
theorem intCombo_smul (B : List (Vec n)) (a : ℤ) (u : Fin B.length → ℤ) :
    intCombo B (a • u) = a • intCombo B u := by
  rw [intCombo, intCombo, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [Pi.smul_apply, smul_eq_mul, mul_smul]

/-- The integer matrix of the rows `π_{W⊥} B[i]`, with one common denominator cleared. -/
def sectionRows (G : Matrix (Fin n) (Fin n) ℚ) (B W : List (Vec n)) :
    Matrix (Fin B.length) (Fin n) ℤ :=
  famRows fun i => projAwayF G W (B.get i)

/-- **Section basis** (Lemma 1). A basis of `ℤB ∩ ⟨W⟩`: the integer relations `u` among the
projections `π_{W⊥} B[i]` (an integral kernel), mapped to `Σᵢ uᵢ • B[i]`, then reduced to a basis
by `spanBasis`. -/
def sectionBasis (G : Matrix (Fin n) (Fin n) ℚ) (B W : List (Vec n)) : List (Vec n) :=
  spanBasis H ((intKernel H (sectionRows G B W)).map (intCombo B))

/-- **Projection basis** (Lemma 1). A basis of `π_{W⊥} ℤB`. -/
def projBasis (G : Matrix (Fin n) (Fin n) ℚ) (B W : List (Vec n)) : List (Vec n) :=
  spanBasis H (B.map (projAwayF G W))

/-- **Section basis, independence.** -/
theorem linearIndependent_sectionBasis (G : Matrix (Fin n) (Fin n) ℚ) (B W : List (Vec n)) :
    LinearIndependent ℚ (sectionBasis H G B W).get :=
  linearIndependent_spanBasis H _

/-- **Projection basis, independence.** -/
theorem linearIndependent_projBasis (G : Matrix (Fin n) (Fin n) ℚ) (B W : List (Vec n)) :
    LinearIndependent ℚ (projBasis H G B W).get :=
  linearIndependent_spanBasis H _

end Combinations

/-! ### Realized lattices -/

section Realization

variable (H : HermiteOracle) {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The realization `realize b` as an additive map. -/
noncomputable def realizeHom (b : Fin n → E) : Vec n →+ E :=
  AddMonoidHom.mk' (realize b) (realize_add b)

/-- The underlying function of `realizeHom b`. -/
theorem coe_realizeHom (b : Fin n → E) : ⇑(realizeHom b) = realize b := rfl

/-- The realization commutes with integer multiples. -/
theorem realize_zsmul (b : Fin n → E) (z : ℤ) (x : Vec n) :
    realize b (z • x) = z • realize b x :=
  map_zsmul (realizeHom b) z x

/-- The realized members of `B` lie in `latticeOf b B`. -/
theorem realize_mem_latticeOf (b : Fin n → E) {B : List (Vec n)} {x : Vec n} (hx : x ∈ B) :
    realize b x ∈ latticeOf b B :=
  AddSubgroup.subset_closure ⟨x, hx, rfl⟩

/-- The realization of an integer combination is the same combination of the realizations. -/
theorem realize_intCombo (b : Fin n → E) (B : List (Vec n)) (u : Fin B.length → ℤ) :
    realize b (intCombo B u) = ∑ i, u i • realize b (B.get i) := by
  rw [intCombo, ← coe_realizeHom, map_sum]
  exact Finset.sum_congr rfl fun i _ => map_zsmul _ _ _

/-- The realized lattice is the image of the integer span. -/
theorem latticeOf_eq_map (b : Fin n → E) (B : List (Vec n)) :
    latticeOf b B = (span ℤ {x | x ∈ B}).toAddSubgroup.map (realizeHom b) := by
  rw [span_int_eq_addSubgroupClosure, AddMonoidHom.map_closure]
  rfl

/-- **Integral basis, lattice.** `spanBasis H B` generates the same lattice as `B`, in every
realization. -/
theorem latticeOf_spanBasis (b : Fin n → E) (B : List (Vec n)) :
    latticeOf b (spanBasis H B) = latticeOf b B := by
  rw [latticeOf_eq_map, latticeOf_eq_map, span_spanBasis]

/-- Integer combinations of a family of integer vectors in `span ℤ L` give, combined with `B`,
lattice vectors generated by the combinations of the members of `L`. -/
theorem realize_intCombo_mem_of_mem_span (b : Fin n → E) (B : List (Vec n))
    (L : List (Fin B.length → ℤ)) {c : Fin B.length → ℤ} (hc : c ∈ span ℤ {u | u ∈ L}) :
    realize b (intCombo B c) ∈ latticeOf b (L.map (intCombo B)) := by
  induction hc using Submodule.span_induction with
  | mem u hu => exact AddSubgroup.subset_closure ⟨intCombo B u, List.mem_map_of_mem hu, rfl⟩
  | zero =>
    rw [intCombo_zero, realize_zero]
    exact zero_mem _
  | add u v _ _ hu hv =>
    rw [intCombo_add, realize_add]
    exact add_mem hu hv
  | smul a u _ hu =>
    rw [intCombo_smul, realize_zsmul]
    exact zsmul_mem hu a

/-- `ℚ`-independent coordinate vectors realize to `ℝ`-independent vectors when `b` is linearly
independent (apply an arbitrary `ℚ`-linear functional `ℝ → ℚ` to a real relation). -/
theorem linearIndependent_realize {b : Fin n → E} (hli : LinearIndependent ℝ b) {ι : Type*}
    {x : ι → Vec n} (hx : LinearIndependent ℚ x) : LinearIndependent ℝ (realize b ∘ x) := by
  classical
  rw [linearIndependent_iff']
  intro s g hg i hi
  -- the real relation, coordinatewise
  have hcoord : ∀ j, ∑ i ∈ s, g i * (x i j : ℝ) = 0 := by
    have h0 : ∑ j, (∑ i ∈ s, g i * (x i j : ℝ)) • b j = 0 := by
      rw [← hg]
      simp only [Function.comp_apply, realize, Finset.smul_sum, smul_smul, Finset.sum_smul]
      exact Finset.sum_comm
    exact Fintype.linearIndependent_iff.1 hli _ h0
  have hfq : ∀ (f : Module.Dual ℚ ℝ) (y : ℝ) (q : ℚ), f (y * (q : ℝ)) = f y * q := by
    intro f y q
    rw [mul_comm, ← Rat.smul_def, map_smul, smul_eq_mul, mul_comm]
  -- a `ℚ`-linear functional turns it into a rational relation
  have hf : ∀ f : Module.Dual ℚ ℝ, f (g i) = 0 := by
    intro f
    have hrel : ∑ i ∈ s, f (g i) • x i = 0 := by
      funext j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      have := congrArg f (hcoord j)
      rw [map_sum, map_zero] at this
      rw [← this]
      exact Finset.sum_congr rfl fun i _ => (hfq f (g i) (x i j)).symm
    exact linearIndependent_iff'.1 hx s _ hrel i hi
  exact (Module.forall_dual_apply_eq_zero_iff ℚ (g i)).1 hf

/-- **Rank.** A `ℚ`-independent list realizes to a basis of the real span of its lattice. -/
theorem length_eq_finrank {b : Fin n → E} (hli : LinearIndependent ℝ b) {L : List (Vec n)}
    (hL : LinearIndependent ℚ L.get) :
    L.length = Module.finrank ℝ (latticeSpan (latticeOf b L)) := by
  rw [latticeOf, latticeSpan_closure, ← Set.range_list_get, ← Set.range_comp,
    finrank_span_eq_card (linearIndependent_realize hli hL), Fintype.card_fin]

/-- **Integral basis, rank.** The number of basis vectors is the rank of the lattice. -/
theorem length_spanBasis {b : Fin n → E} (hli : LinearIndependent ℝ b) (B : List (Vec n)) :
    (spanBasis H B).length = Module.finrank ℝ (latticeSpan (latticeOf b B)) := by
  rw [length_eq_finrank hli (linearIndependent_spanBasis H B), latticeOf_spanBasis]

end Realization

section Correctness

variable (H : HermiteOracle) {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Module ℚ E] [IsScalarTower ℚ ℝ E] {Q : Submodule ℚ E}
  {b : Fin n → E} {G : Matrix (Fin n) (Fin n) ℚ}

omit [FiniteDimensional ℝ E] [Module ℚ E] [IsScalarTower ℚ ℝ E] in
/-- Two ways of writing the real span of the realizations of a list. -/
theorem span_range_realize_get (b : Fin n → E) (V : List (Vec n)) :
    span ℝ (Set.range fun i : Fin V.length => realize b (V.get i)) =
      span ℝ (realize b '' {y | y ∈ V}) := by
  rw [← Set.range_list_get, ← Set.range_comp]
  rfl

/-- The executable projection away from `⟨V⟩` realizes the orthogonal projection onto
`⟨V⟩⊥`. -/
theorem realize_projAwayF (hQ : IsRationalForm Q) (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ))
    (hbQ : ∀ i, b i ∈ Q) (V : List (Vec n)) (x : Vec n) :
    realize b (projAwayF G V x) =
      (span ℝ (realize b '' {y | y ∈ V}))ᗮ.starProjection (realize b x) := by
  rw [projAwayF, realize_sub, realize_projF hQ hb hbQ V x, span_range_realize_get,
    starProjection_orthogonal_val]

/-- A realized vector lies in `⟨V⟩` exactly when its projection away from `⟨V⟩` vanishes. -/
theorem realize_mem_span_iff (hQ : IsRationalForm Q) (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ))
    (hbQ : ∀ i, b i ∈ Q) (hli : LinearIndependent ℝ b) (V : List (Vec n)) (x : Vec n) :
    realize b x ∈ span ℝ (realize b '' {y | y ∈ V}) ↔ projAwayF G V x = 0 := by
  rw [← starProjection_eq_self_iff, ← span_range_realize_get, ← realize_projF hQ hb hbQ V x,
    projAwayF, sub_eq_zero]
  exact ⟨fun h => (realize_injective hli h).symm, fun h => by rw [← h]⟩

/-- The executable projection is additive (it is realized by a linear map). -/
theorem projAwayF_add (hQ : IsRationalForm Q) (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ))
    (hbQ : ∀ i, b i ∈ Q) (hli : LinearIndependent ℝ b) (V : List (Vec n)) (x y : Vec n) :
    projAwayF G V (x + y) = projAwayF G V x + projAwayF G V y := by
  apply realize_injective hli
  rw [realize_add, realize_projAwayF hQ hb hbQ, realize_projAwayF hQ hb hbQ,
    realize_projAwayF hQ hb hbQ, realize_add, map_add]

/-- The executable projection commutes with integer combinations. -/
theorem projAwayF_intCombo (hQ : IsRationalForm Q) (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ))
    (hbQ : ∀ i, b i ∈ Q) (hli : LinearIndependent ℝ b) (V B : List (Vec n))
    (u : Fin B.length → ℤ) :
    projAwayF G V (intCombo B u) = ∑ i, u i • projAwayF G V (B.get i) := by
  let f : Vec n →+ Vec n := AddMonoidHom.mk' (projAwayF G V) (projAwayF_add hQ hb hbQ hli V)
  change f (intCombo B u) = ∑ i, u i • f (B.get i)
  rw [intCombo, map_sum]
  exact Finset.sum_congr rfl fun i _ => map_zsmul f _ _

/-- **Section basis, lattice** (Lemma 1). `sectionBasis H G B W` realizes a basis of the section
`ℤB ∩ ⟨W⟩`, the lattice `cutLattice (ℤB) ⟨W⟩`. -/
theorem latticeOf_sectionBasis (hQ : IsRationalForm Q) (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ))
    (hbQ : ∀ i, b i ∈ Q) (hli : LinearIndependent ℝ b) (B W : List (Vec n)) :
    latticeOf b (sectionBasis H G B W) =
      cutLattice (latticeOf b B) (span ℝ (realize b '' {x | x ∈ W})) := by
  rw [sectionBasis, latticeOf_spanBasis]
  apply le_antisymm
  · rw [latticeOf, AddSubgroup.closure_le]
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hx
    have hu0 : u ᵥ* sectionRows G B W = 0 :=
      (mem_span_intKernel_iff H _ u).1 (subset_span hu)
    rw [SetLike.mem_coe, cutLattice, AddSubgroup.mem_inf]
    refine ⟨?_, ?_⟩
    · rw [realize_intCombo]
      exact sum_mem fun i _ => zsmul_mem (realize_mem_latticeOf b (List.get_mem B i)) _
    · rw [Submodule.mem_toAddSubgroup, realize_mem_span_iff hQ hb hbQ hli,
        projAwayF_intCombo hQ hb hbQ hli]
      exact (famRows_vecMul_eq_zero_iff _ u).1 hu0
  · intro y hy
    rw [cutLattice, AddSubgroup.mem_inf] at hy
    obtain ⟨hyB, hyW⟩ := hy
    rw [latticeOf, ← Set.range_list_get, ← Set.range_comp, mem_closure_range_iff_sum] at hyB
    obtain ⟨c, rfl⟩ := hyB
    have hc : ∑ i, (c i : ℝ) • (realize b ∘ B.get) i = realize b (intCombo B c) := by
      rw [realize_intCombo]
      exact Finset.sum_congr rfl fun i _ => Int.cast_smul_eq_zsmul ℝ _ _
    rw [hc] at hyW ⊢
    rw [Submodule.mem_toAddSubgroup, realize_mem_span_iff hQ hb hbQ hli,
      projAwayF_intCombo hQ hb hbQ hli] at hyW
    have hc0 : c ᵥ* sectionRows G B W = 0 := (famRows_vecMul_eq_zero_iff _ c).2 hyW
    exact realize_intCombo_mem_of_mem_span b B _ ((mem_span_intKernel_iff H _ c).2 hc0)

/-- **Projection basis, lattice** (Lemma 1). `projBasis H G B W` realizes a basis of the
projection `π_{W⊥} ℤB`. -/
theorem latticeOf_projBasis (hQ : IsRationalForm Q) (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ))
    (hbQ : ∀ i, b i ∈ Q) (B W : List (Vec n)) :
    latticeOf b (projBasis H G B W) =
      projAway (span ℝ (realize b '' {x | x ∈ W})) (latticeOf b B) := by
  rw [projBasis, latticeOf_spanBasis, latticeOf, latticeOf, projAway, AddMonoidHom.map_closure]
  congr 1
  ext y
  constructor
  · rintro ⟨_, hx, rfl⟩
    obtain ⟨x, hxB, rfl⟩ := List.mem_map.1 hx
    exact ⟨realize b x, ⟨x, hxB, rfl⟩, (realize_projAwayF hQ hb hbQ W x).symm⟩
  · rintro ⟨_, ⟨x, hxB, rfl⟩, rfl⟩
    exact ⟨projAwayF G W x, List.mem_map_of_mem hxB, realize_projAwayF hQ hb hbQ W x⟩

/-- **Section basis, rank.** -/
theorem length_sectionBasis (hQ : IsRationalForm Q) (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ))
    (hbQ : ∀ i, b i ∈ Q) (hli : LinearIndependent ℝ b) (B W : List (Vec n)) :
    (sectionBasis H G B W).length =
      Module.finrank ℝ
        (latticeSpan (cutLattice (latticeOf b B) (span ℝ (realize b '' {x | x ∈ W})))) := by
  rw [length_eq_finrank hli (linearIndependent_sectionBasis H G B W),
    latticeOf_sectionBasis H hQ hb hbQ hli]

/-- **Projection basis, rank.** -/
theorem length_projBasis (hQ : IsRationalForm Q) (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ))
    (hbQ : ∀ i, b i ∈ Q) (hli : LinearIndependent ℝ b) (B W : List (Vec n)) :
    (projBasis H G B W).length =
      Module.finrank ℝ
        (latticeSpan (projAway (span ℝ (realize b '' {x | x ∈ W})) (latticeOf b B))) := by
  rw [length_eq_finrank hli (linearIndependent_projBasis H G B W),
    latticeOf_projBasis H hQ hb hbQ]

/-- **Section basis, rank**, for `W` inside the lattice: then `ℤB ∩ ⟨W⟩` spans `⟨W⟩`, so the
section basis has `dim ⟨W⟩` vectors. -/
theorem length_sectionBasis_of_mem (hQ : IsRationalForm Q) (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ))
    (hbQ : ∀ i, b i ∈ Q) (hli : LinearIndependent ℝ b) (B W : List (Vec n))
    (hW : ∀ w ∈ W, realize b w ∈ latticeOf b B) :
    (sectionBasis H G B W).length = Module.finrank ℝ (span ℝ (realize b '' {x | x ∈ W})) := by
  rw [length_sectionBasis H hQ hb hbQ hli, latticeSpan_cutLattice ?_ rfl]
  rintro _ ⟨w, hw, rfl⟩
  exact hW w hw

/-- **Projection basis, rank identity** (Proposition 1): for `⟨W⟩` inside the span of `ℤB`,
`rk π_{W⊥} ℤB + dim ⟨W⟩ = rk ℤB`. -/
theorem length_projBasis_add (hQ : IsRationalForm Q) (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ))
    (hbQ : ∀ i, b i ∈ Q) (hli : LinearIndependent ℝ b) (B W : List (Vec n))
    (hW : span ℝ (realize b '' {x | x ∈ W}) ≤ latticeSpan (latticeOf b B)) :
    (projBasis H G B W).length + Module.finrank ℝ (span ℝ (realize b '' {x | x ∈ W})) =
      (spanBasis H B).length := by
  rw [length_projBasis H hQ hb hbQ hli, length_spanBasis H hli, finrank_latticeSpan_projAway hW]

end Correctness

end SingleExponentialLIP.Algorithm
