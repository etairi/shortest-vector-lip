import SingleExponentialLIP.Algorithm.CitedOracles
import SingleExponentialLIP.Algorithm.Hermite
import CslibFrontier.Algorithms.LinearAlgebra.BareissElimination
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.RingTheory.Localization.Module

/-!
# Level F: the Hermite normal form from [KB79]'s square normal form (Lemma 1)

`HNFOracle` (`Algorithm/Oracles.lean`, used in Lemma 1 of the paper, *Coordinate bounds*) asks for
the row-style Hermite normal form `V B` of an integer matrix `B : Matrix (Fin k) (Fin N) ℤ` with
linearly independent rows. The cited result, [KB79, Thms. 1–2] (`SquareHNFOracle`,
`Algorithm/CitedOracles.lean`), treats nonsingular square matrices only, with column operations,
a lower triangular form, and off-diagonal entries reduced into `(−pivot, 0]`. This module derives
the former from the latter, as the docstring of `SquareHNFOracle` describes and as the proof of
Lemma 1 uses [KB79] ("choose a coordinate projection `p` onto `r = rk Λ` rows inducing an injection
on `QΛ`. If `B₀` is a nonsingular minor on these rows, then `[ℤʳ : pΛ] ≤ |det B₀|` [...] a Hermite
basis of `pΛ` [...] Lift through `p|QΛ`"). So `HNFOracle` is not a hypothesis: it is
`SquareHNFOracle.toHNFOracle O` for the hypothesis `O : SquareHNFOracle`.

For `B` with independent rows, `SquareHNFOracle.hnfRun O B` is computed as follows.

1. **Pivot columns.** `R = hnfRref B` is the reduced row echelon form of `B` over `ℚ`, by
   cslib-frontier's verified Bareiss–Jordan elimination (`rationalElim`; by `rationalElim_spec`
   it is in reduced row echelon form with the row space of `B`). The pivot `P i` of row `i` is its
   first nonzero entry (`hnfLead`). The `k` rows of `R` span the `k`-dimensional row space of `B`,
   so none vanishes, `P` is strictly increasing, and `R t (P l) = δₜₗ`. Every vector `v` of the
   row space is `Σⱼ v (P j) Rⱼ`, so `B = B_P R` over `ℚ`, with `B_P = B.submatrix id P`; in
   particular `det B_P ≠ 0`.
2. **The square normal form.** `O.run B_Pᵀ = B_Pᵀ K` with `K` unimodular is lower triangular with
   positive diagonal, so its transpose `T = Kᵀ B_P` is upper triangular with positive diagonal.
3. **Renormalization** (`hnfReduce`). For `j = 0, …, k − 1` in turn, each row `i < j` loses
   `⌊T i j / T j j⌋` times row `j` (Euclidean division), which replaces `T i j` by its remainder
   in `[0, T j j)`. Row `j` vanishes at the earlier pivot columns, so these stay reduced. Each step
   is left multiplication by a unipotent upper triangular matrix (`hnfStepMult`, determinant
   `1`). The result `H_P = W T` is in Hermite normal form with pivots on the diagonal
   (`hnfReduce_spec`, stated for any echelon matrix with positive pivots). Only the triangular
   shape and the positive diagonal of [KB79]'s output are used. Its reduction into `(−pivot, 0]`
   does not make one addition of the pivot row per entry enough: after earlier steps the entries
   leave `(−pivot, 0]` (for `T = [[1, -1, -2], [0, 2, -2], [0, 0, 3]]`, adding row `j` once to the
   rows above with a negative entry in column `j`, left to right, ends with the entry `-1` above
   the pivot `3`). On an entry in `[−pivot, 0)`, the entries for which one addition suffices, the
   Euclidean step adds the pivot row once.
4. **Lifting.** The output is `H = H_P R`, computed in exact rational arithmetic. With the
   unimodular `V = W Kᵀ`, `H_P = V B_P`, so `H = V B_P R = V B` is integral. It is in Hermite
   normal form with pivot columns `P`: `H i (P l) = H_P i l`, and `H i j = Σₜ H_P i t R t j`
   vanishes for `j < P i`, since `H_P i t = 0` for `t < i` and `R t j = 0` for `j < P i ≤ P t`.

On inputs with dependent rows the output is unconstrained (`B` is returned when a row of `R`
vanishes). The case `k = 0` needs no special treatment, and `N < k` cannot occur for independent
rows.

**Evaluation.** A matrix is a function, and the compiler eta-expands definitions along their type
(`Lean.Compiler.LCNF.toDecl`), so a value computed inside a matrix-valued definition is recomputed
at every entry; iterating matrix-valued steps would multiply the work at each step. The iteration
of step 3 therefore stores the rows of each stage (`hnfVec`, `hnfMat`, `hnfReduceRows`), and
`hnfRun` stores the echelon form and the pivots, so that evaluating one entry of the output runs
the procedure once. No running-time bound is proved here.

## Main results

* `SquareHNFOracle.toHNFOracle`: `HNFOracle` from `SquareHNFOracle` ([KB79]), computable, with
  `SquareHNFOracle.toHNFOracle_run`.
* `SquareHNFOracle.hnfRun_spec`: the specification of `HNFOracle` for `hnfRun`.
* `hnfReduce_spec`: reduction above the pivots of an integer echelon matrix with positive pivots,
  by unimodular row operations, to Hermite normal form.
* `hnfRref_isReducedRowEchelon`, `span_hnfRref`: the rational echelon form of an integer matrix.
-/

namespace SingleExponentialLIP.Algorithm

open Matrix Cslib.LinearAlgebra

/-! ### Stored rows -/

/-- The rows of an integer matrix, stored. -/
def hnfVec {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℤ) : Vector (Vector ℤ n) m :=
  Vector.ofFn fun i => Vector.ofFn (M i)

/-- The integer matrix with stored rows `a`. -/
def hnfMat {m n : ℕ} (a : Vector (Vector ℤ n) m) : Matrix (Fin m) (Fin n) ℤ :=
  Matrix.of fun i j => a[i][j]

/-- Storing the rows of a matrix and reading them back gives the matrix. -/
@[simp]
theorem hnfMat_hnfVec {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℤ) : hnfMat (hnfVec M) = M := by
  ext i j
  simp [hnfMat, hnfVec]

variable {k n N : ℕ}

/-! ### Reduction above the pivots -/

/-- **One reduction step** at row `j`: each row `i < j` loses `⌊M i (piv j) / M j (piv j)⌋` times
row `j` (Euclidean division), so its entry in the pivot column `piv j` becomes the remainder
modulo `M j (piv j)`. -/
def hnfReduceStep (piv : Fin k → Fin n) (M : Matrix (Fin k) (Fin n) ℤ) (j : Fin k) :
    Matrix (Fin k) (Fin n) ℤ :=
  Matrix.of fun i c => if i < j then M i c - M i (piv j) / M j (piv j) * M j c else M i c

/-- The reduction steps at the rows `0, …, s − 1`, in this order, with the rows of each stage
stored. -/
def hnfReduceRows (piv : Fin k → Fin n) (M : Matrix (Fin k) (Fin n) ℤ) :
    ℕ → Vector (Vector ℤ n) k
  | 0 => hnfVec M
  | s + 1 =>
    let a := hnfReduceRows piv M s
    if h : s < k then hnfVec (hnfReduceStep piv (hnfMat a) ⟨s, h⟩) else a

/-- The matrix after the reduction steps at the rows `0, …, s − 1`. -/
def hnfReduceUpTo (piv : Fin k → Fin n) (M : Matrix (Fin k) (Fin n) ℤ) (s : ℕ) :
    Matrix (Fin k) (Fin n) ℤ :=
  hnfMat (hnfReduceRows piv M s)

/-- **Reduction above the pivots**: the reduction steps at all rows, in increasing order. -/
def hnfReduce (piv : Fin k → Fin n) (M : Matrix (Fin k) (Fin n) ℤ) : Matrix (Fin k) (Fin n) ℤ :=
  hnfReduceUpTo piv M k

/-- The multiplier of `hnfReduceStep`: the identity minus the quotients, in column `j` above the
diagonal. -/
def hnfStepMult (piv : Fin k → Fin n) (M : Matrix (Fin k) (Fin n) ℤ) (j : Fin k) :
    Matrix (Fin k) (Fin k) ℤ :=
  1 - Matrix.of fun i t => if i < j ∧ t = j then M i (piv j) / M j (piv j) else 0

/-- The entries of `hnfReduceStep`. -/
theorem hnfReduceStep_apply (piv : Fin k → Fin n) (M : Matrix (Fin k) (Fin n) ℤ) (j : Fin k)
    (i : Fin k) (c : Fin n) :
    hnfReduceStep piv M j i c =
      if i < j then M i c - M i (piv j) / M j (piv j) * M j c else M i c :=
  rfl

/-- No reduction step has been made yet. -/
theorem hnfReduceUpTo_zero (piv : Fin k → Fin n) (M : Matrix (Fin k) (Fin n) ℤ) :
    hnfReduceUpTo piv M 0 = M := by
  rw [hnfReduceUpTo, hnfReduceRows, hnfMat_hnfVec]

/-- The next reduction step. -/
theorem hnfReduceUpTo_succ (piv : Fin k → Fin n) (M : Matrix (Fin k) (Fin n) ℤ) (s : ℕ) :
    hnfReduceUpTo piv M (s + 1) =
      if h : s < k then hnfReduceStep piv (hnfReduceUpTo piv M s) ⟨s, h⟩
      else hnfReduceUpTo piv M s := by
  simp only [hnfReduceUpTo, hnfReduceRows]
  split_ifs <;> first | exact hnfMat_hnfVec _ | rfl

/-- The entries of `hnfStepMult`. -/
theorem hnfStepMult_apply (piv : Fin k → Fin n) (M : Matrix (Fin k) (Fin n) ℤ) (j i t : Fin k) :
    hnfStepMult piv M j i t =
      (if i = t then 1 else 0) - if i < j ∧ t = j then M i (piv j) / M j (piv j) else 0 := by
  rw [hnfStepMult, Matrix.sub_apply, Matrix.one_apply, Matrix.of_apply]

/-- A reduction step is left multiplication by `hnfStepMult`. -/
theorem hnfReduceStep_eq_mul (piv : Fin k → Fin n) (M : Matrix (Fin k) (Fin n) ℤ) (j : Fin k) :
    hnfReduceStep piv M j = hnfStepMult piv M j * M := by
  ext i c
  rw [hnfReduceStep_apply, hnfStepMult, Matrix.sub_mul, Matrix.one_mul, Matrix.sub_apply,
    Matrix.mul_apply]
  split_ifs with hij
  · simp [hij]
  · simp [hij]

/-- `hnfStepMult` is unipotent upper triangular. -/
theorem det_hnfStepMult (piv : Fin k → Fin n) (M : Matrix (Fin k) (Fin n) ℤ) (j : Fin k) :
    (hnfStepMult piv M j).det = 1 := by
  have htri : (hnfStepMult piv M j).IsUpperTriangular := by
    intro i t hti
    have hti' : t < i := hti
    rw [hnfStepMult_apply, ite_eq_right (ne_of_gt hti'), ite_eq_right, sub_zero]
    rintro ⟨hij, rfl⟩
    exact lt_asymm hij hti'
  rw [Matrix.det_of_isUpperTriangular htri]
  refine Finset.prod_eq_one fun i _ => ?_
  rw [hnfStepMult_apply, ite_eq_left rfl, ite_eq_right, sub_zero]
  rintro ⟨hij, rfl⟩
  exact lt_irrefl _ hij

/-- `hnfStepMult` is unimodular. -/
theorem isUnit_hnfStepMult (piv : Fin k → Fin n) (M : Matrix (Fin k) (Fin n) ℤ) (j : Fin k) :
    IsUnit (hnfStepMult piv M j) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_hnfStepMult]
  exact isUnit_one

/-- **The reduction invariant.** For `M` in echelon form with pivot columns `piv` and positive
pivots, after the steps at the rows `0, …, s − 1` the matrix is `W M` with `W` unimodular, still
vanishes before each pivot, has the same pivots, and its entries above the pivots of the rows
`i < s` lie in `[0, pivot)`. -/
theorem hnfReduceUpTo_spec {piv : Fin k → Fin n} (hpiv : StrictMono piv)
    {M : Matrix (Fin k) (Fin n) ℤ} (hz : ∀ i c, c < piv i → M i c = 0)
    (hpos : ∀ i, 0 < M i (piv i)) (s : ℕ) :
    (∃ W : Matrix (Fin k) (Fin k) ℤ, IsUnit W ∧ hnfReduceUpTo piv M s = W * M) ∧
      (∀ i c, c < piv i → hnfReduceUpTo piv M s i c = 0) ∧
      (∀ i, hnfReduceUpTo piv M s i (piv i) = M i (piv i)) ∧
      ∀ i l : Fin k, (i : ℕ) < s → l < i →
        0 ≤ hnfReduceUpTo piv M s l (piv i) ∧ hnfReduceUpTo piv M s l (piv i) < M i (piv i) := by
  induction s with
  | zero =>
    refine ⟨⟨1, isUnit_one, by rw [hnfReduceUpTo_zero, Matrix.one_mul]⟩, ?_, ?_, ?_⟩
    · intro i c hc
      rw [hnfReduceUpTo_zero]
      exact hz i c hc
    · intro i
      rw [hnfReduceUpTo_zero]
    · intro i l hi
      exact absurd hi (Nat.not_lt_zero _)
  | succ s ih =>
    obtain ⟨⟨W, hW, hMW⟩, hz', hdiag, hred⟩ := ih
    rw [hnfReduceUpTo_succ]
    split_ifs with hs
    · refine ⟨⟨hnfStepMult piv (hnfReduceUpTo piv M s) ⟨s, hs⟩ * W,
        (isUnit_hnfStepMult _ _ _).mul hW, by rw [hnfReduceStep_eq_mul, hMW, Matrix.mul_assoc]⟩,
        ?_, ?_, ?_⟩
      · intro i c hc
        rw [hnfReduceStep_apply]
        split_ifs with hij
        · rw [hz' i c hc, hz' ⟨s, hs⟩ c (hc.trans (hpiv hij)), mul_zero, sub_zero]
        · exact hz' i c hc
      · intro i
        rw [hnfReduceStep_apply]
        split_ifs with hij
        · rw [hz' ⟨s, hs⟩ (piv i) (hpiv hij), mul_zero, sub_zero, hdiag i]
        · exact hdiag i
      · intro i l hi hli
        have hlj : l < (⟨s, hs⟩ : Fin k) := by
          have h1 : (l : ℕ) < i := hli
          show (l : ℕ) < s
          omega
        rw [hnfReduceStep_apply, ite_eq_left hlj]
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi' | hi'
        · have hij : i < (⟨s, hs⟩ : Fin k) := hi'
          rw [hz' ⟨s, hs⟩ (piv i) (hpiv hij), mul_zero, sub_zero]
          exact hred i l hi' hli
        · obtain rfl : i = ⟨s, hs⟩ := Fin.ext hi'
          rw [hdiag]
          have hb := hpos ⟨s, hs⟩
          have hmod : hnfReduceUpTo piv M s l (piv ⟨s, hs⟩) -
              hnfReduceUpTo piv M s l (piv ⟨s, hs⟩) / M ⟨s, hs⟩ (piv ⟨s, hs⟩) *
                M ⟨s, hs⟩ (piv ⟨s, hs⟩) =
              hnfReduceUpTo piv M s l (piv ⟨s, hs⟩) % M ⟨s, hs⟩ (piv ⟨s, hs⟩) := by
            rw [Int.emod_def, mul_comm]
          rw [hmod]
          exact ⟨Int.emod_nonneg _ hb.ne', Int.emod_lt_of_pos _ hb⟩
    · refine ⟨⟨W, hW, hMW⟩, hz', hdiag, fun i l hi hli => hred i l ?_ hli⟩
      have := i.isLt
      omega

/-- **Reduction above the pivots.** If the integer matrix `M` is in echelon form with strictly
increasing pivot columns `piv` (zeros before each pivot) and positive pivots, then
`hnfReduce piv M` is in Hermite normal form with pivot columns `piv` and equals `W M` for a
unimodular `W`. -/
theorem hnfReduce_spec {piv : Fin k → Fin n} (hpiv : StrictMono piv)
    {M : Matrix (Fin k) (Fin n) ℤ} (hz : ∀ i c, c < piv i → M i c = 0)
    (hpos : ∀ i, 0 < M i (piv i)) :
    IsHermiteAt (hnfReduce piv M) piv ∧
      ∃ W : Matrix (Fin k) (Fin k) ℤ, IsUnit W ∧ hnfReduce piv M = W * M := by
  obtain ⟨hW, hz', hdiag, hred⟩ := hnfReduceUpTo_spec hpiv hz hpos k
  refine ⟨⟨hpiv, hz', fun i => ?_, fun i l hli => ?_⟩, hW⟩
  · rw [hnfReduce, hdiag]
    exact hpos i
  · rw [hnfReduce, hdiag]
    exact hred i l i.isLt hli

/-! ### The rational reduced row echelon form -/

/-- `B` as a rational table, the input format of `rationalElim`. -/
abbrev hnfRatTable (B : Matrix (Fin k) (Fin N) ℤ) : RatTable :=
  ⟨k, N, List.ofFn fun i => List.ofFn fun j => (B i j : ℚ)⟩

/-- The entries of `hnfRatTable B` are those of `B`. -/
theorem hnfRatTable_toMatrix (B : Matrix (Fin k) (Fin N) ℤ) :
    (hnfRatTable B).toMatrix = B.map (Int.castRingHom ℚ) := by
  ext i j
  simp [RatTable.entry]

/-- The reduced row echelon form of `B` over `ℚ`, by cslib-frontier's verified Bareiss–Jordan
elimination `rationalElim`. -/
def hnfRref (B : Matrix (Fin k) (Fin N) ℤ) : Matrix (Fin k) (Fin N) ℚ :=
  Matrix.of fun i j => (rationalElim (hnfRatTable B)).rref.entry i j

/-- `hnfRref B` is the echelon form returned by `rationalElim`. -/
theorem hnfRref_eq_toMatrix (B : Matrix (Fin k) (Fin N) ℤ) :
    hnfRref B = (rationalElim (hnfRatTable B)).rref.toMatrix :=
  rfl

/-- `hnfRref B` is in reduced row echelon form (`rationalElim_spec`). -/
theorem hnfRref_isReducedRowEchelon (B : Matrix (Fin k) (Fin N) ℤ) :
    (hnfRref B).IsReducedRowEchelon :=
  (rationalElim_spec (hnfRatTable B)).2.1

/-- `hnfRref B` has the rational row space of `B` (`rationalElim_spec`). -/
theorem span_hnfRref (B : Matrix (Fin k) (Fin N) ℤ) :
    Submodule.span ℚ (Set.range (hnfRref B)) =
      Submodule.span ℚ (Set.range (B.map (Int.castRingHom ℚ))) := by
  have h := (rationalElim_spec (hnfRatTable B)).2.2.2.1
  rw [hnfRatTable_toMatrix] at h
  exact h

/-- Integer rows independent over `ℤ` are independent over `ℚ`. -/
theorem linearIndependent_map_intCastRingHom {B : Matrix (Fin k) (Fin N) ℤ}
    (hB : LinearIndependent ℤ B) : LinearIndependent ℚ (B.map (Int.castRingHom ℚ)) := by
  have hinj : Function.Injective
      ((Int.castAddHom ℚ).toIntLinearMap.compLeft (Fin N)) := by
    intro x y hxy
    funext j
    exact Int.cast_injective (congrFun hxy j)
  have h := hB.map' _ (LinearMap.ker_eq_bot.2 hinj)
  exact (LinearIndependent.iff_fractionRing ℤ ℚ).1 h

/-! ### Leading entries -/

/-- The first nonzero entry of a rational row, if any. -/
def hnfLead (v : Fin N → ℚ) : Option (Fin N) :=
  Fin.find? fun j => decide (v j ≠ 0)

/-- A row has a first nonzero entry iff it is nonzero. -/
theorem isSome_hnfLead_iff (v : Fin N → ℚ) : (hnfLead v).isSome ↔ v ≠ 0 := by
  rw [hnfLead, Fin.isSome_find?_iff, Function.ne_iff]
  simp only [decide_eq_true_eq, Pi.zero_apply]

/-- The first nonzero entry is nonzero. -/
theorem hnfLead_get_ne_zero {v : Fin N → ℚ} (h : (hnfLead v).isSome) :
    v ((hnfLead v).get h) ≠ 0 :=
  of_decide_eq_true (Fin.get_find?_eq_true h)

/-- The entries before the first nonzero entry vanish. -/
theorem hnfLead_get_minimal {v : Fin N → ℚ} (h : (hnfLead v).isSome) (j : Fin N)
    (hj : j < (hnfLead v).get h) : v j = 0 :=
  not_not.1 (of_decide_eq_false (Fin.get_find?_minimal h j hj))

/-! ### The construction -/

/-- **The Hermite normal form from pivot data**: for pivot columns `P` and a rational matrix `R`
(the echelon form of `B`), the reduction `H_P` of the transpose of `O.run B_Pᵀ`, lifted to
`H_P R`. -/
def SquareHNFOracle.hnfOfPivots (O : SquareHNFOracle) (B : Matrix (Fin k) (Fin N) ℤ)
    (R : Matrix (Fin k) (Fin N) ℚ) (P : Fin k → Fin N) : Matrix (Fin k) (Fin N) ℤ :=
  let a := hnfReduceRows id (O.run (B.submatrix id P)ᵀ)ᵀ k
  Matrix.of fun i j => (((hnfMat a).map (Int.castRingHom ℚ) * R) i j).num

/-- `hnfOfPivots` with the pivot columns read off the rational matrix `R` (the first nonzero entry
of each row); `B` itself if a row of `R` vanishes. -/
def SquareHNFOracle.hnfRunWith (O : SquareHNFOracle) (B : Matrix (Fin k) (Fin N) ℤ)
    (R : Matrix (Fin k) (Fin N) ℚ) : Matrix (Fin k) (Fin N) ℤ :=
  if h : ∀ i, (hnfLead (R i)).isSome then
    let p : Vector (Fin N) k := Vector.ofFn fun i => (hnfLead (R i)).get (h i)
    O.hnfOfPivots B R fun i => p[i]
  else B

/-- **The row-style Hermite normal form** of `B` from [KB79]'s square normal form: `hnfRunWith`
at the rational echelon form of `B` (stored). -/
def SquareHNFOracle.hnfRun (O : SquareHNFOracle) (B : Matrix (Fin k) (Fin N) ℤ) :
    Matrix (Fin k) (Fin N) ℤ :=
  let res := rationalElim (hnfRatTable B)
  let r : Vector (Vector ℚ N) k := Vector.ofFn fun i => Vector.ofFn fun j => res.rref.entry i j
  O.hnfRunWith B fun i j => r[i][j]

/-- `hnfRun` is `hnfRunWith` at `hnfRref B`. -/
theorem SquareHNFOracle.hnfRun_eq (O : SquareHNFOracle) (B : Matrix (Fin k) (Fin N) ℤ) :
    O.hnfRun B = O.hnfRunWith B (hnfRref B) := by
  have h : (fun i j =>
      (Vector.ofFn fun i : Fin k => Vector.ofFn fun j : Fin N =>
        (rationalElim (hnfRatTable B)).rref.entry i j)[i][j]) = hnfRref B := by
    funext i j
    simp [hnfRref]
  rw [SquareHNFOracle.hnfRun]
  exact congrArg (O.hnfRunWith B) h

/-- **Specification** (Lemma 1, [KB79]): for `B` with linearly independent rows, `O.hnfRun B` is
in Hermite normal form and equals `V B` for a unimodular `V`. -/
theorem SquareHNFOracle.hnfRun_spec (O : SquareHNFOracle) (B : Matrix (Fin k) (Fin N) ℤ)
    (hB : LinearIndependent ℤ B) :
    IsHermite (O.hnfRun B) ∧ ∃ V : Matrix (Fin k) (Fin k) ℤ, IsUnit V ∧ O.hnfRun B = V * B := by
  have hRe : (hnfRref B).IsReducedRowEchelon := hnfRref_isReducedRowEchelon B
  have hspan := span_hnfRref B
  have hBq := linearIndependent_map_intCastRingHom hB
  -- the `k` rows of the echelon form span a `k`-dimensional space, so they are independent
  have hRli : LinearIndependent ℚ (hnfRref B) := by
    have h1 := linearIndependent_iff_card_eq_finrank_span.1 hBq
    refine linearIndependent_iff_card_eq_finrank_span.2 ?_
    rw [h1, Set.finrank, Set.finrank, hspan]
  have hsome : ∀ i, (hnfLead (hnfRref B i)).isSome := fun i =>
    (isSome_hnfLead_iff _).2 (hRli.ne_zero i)
  set Bq := B.map (Int.castRingHom ℚ) with hBqdef
  set R := hnfRref B with hRdef
  set P : Fin k → Fin N := fun i => (hnfLead (R i)).get (hsome i) with hPdef
  have hrun : O.hnfRun B = O.hnfOfPivots B R P := by
    rw [SquareHNFOracle.hnfRun_eq, SquareHNFOracle.hnfRunWith, dite_eq_left hsome]
    have hp : (fun i => (Vector.ofFn fun i => (hnfLead (R i)).get (hsome i))[i]) = P := by
      funext i
      simp [hPdef]
    exact congrArg (O.hnfOfPivots B R) hp
  -- the pivots
  have hlead : ∀ i, R.IsLeadingEntry i (P i) := fun i =>
    ⟨fun j hj => hnfLead_get_minimal (hsome i) j hj, hnfLead_get_ne_zero (hsome i)⟩
  have hP : StrictMono P := by
    intro i₁ i₂ hlt
    by_contra hle
    rw [not_lt] at hle
    exact (hlead i₂).2 (hRe.isRowEchelon hlt fun j₁ hj₁ =>
      (hlead i₁).1 j₁ (lt_of_lt_of_le hj₁ hle))
  have hRP : ∀ t l, R t (P l) = if t = l then 1 else 0 := by
    intro t l
    split_ifs with htl
    · rw [htl]
      exact hRe.eq_one (hlead l)
    · exact hRe.eq_zero_of_ne_of_isLeadingEntry htl (hlead l)
  -- `B = B_P R` over `ℚ`: a row-space vector is determined by its pivot coordinates
  have hBR : Bq = (B.submatrix id P).map (Int.castRingHom ℚ) * R := by
    ext t j
    have hmem : Bq t ∈ Submodule.span ℚ (Set.range R) := by
      rw [hspan]
      exact Submodule.subset_span ⟨t, rfl⟩
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 hmem
    have hcP : ∀ s, c s = Bq t (P s) := by
      intro s
      have h := congrFun hc (P s)
      rw [Finset.sum_apply] at h
      simp only [Pi.smul_apply, smul_eq_mul, hRP, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
      exact h
    rw [← hc, Finset.sum_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Pi.smul_apply, smul_eq_mul, hcP]
    rfl
  -- the pivot minor is nonzero
  have hdet : (B.submatrix id P).det ≠ 0 := by
    intro h0
    have h0' : ((B.submatrix id P).map (Int.castRingHom ℚ)).det = 0 := by
      rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, h0, map_zero]
    obtain ⟨v, hv, hvB⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0'
    apply hv
    apply Matrix.vecMul_injective_iff.2 hBq
    show v ᵥ* Bq = 0 ᵥ* Bq
    rw [Matrix.zero_vecMul, hBR, ← Matrix.vecMul_vecMul, hvB, Matrix.zero_vecMul]
  -- the square normal form and its renormalization
  obtain ⟨⟨hL0, hLpos, -⟩, K, hK, hLK⟩ :=
    O.spec (B.submatrix id P)ᵀ (by rwa [Matrix.det_transpose])
  have hT : (O.run (B.submatrix id P)ᵀ)ᵀ = Kᵀ * B.submatrix id P := by
    rw [hLK, Matrix.transpose_mul, Matrix.transpose_transpose]
  obtain ⟨hHP, W, hW, hHPW⟩ := hnfReduce_spec (piv := id) strictMono_id
    (M := (O.run (B.submatrix id P)ᵀ)ᵀ) (fun i c hc => hL0 c i hc) fun i => hLpos i
  set HP := hnfReduce id (O.run (B.submatrix id P)ᵀ)ᵀ with hHPdef
  have hH : ∀ i j, O.hnfOfPivots B R P i j = ((HP.map (Int.castRingHom ℚ) * R) i j).num :=
    fun i j => rfl
  have hKu : IsUnit Kᵀ := (Matrix.isUnit_transpose K).2 hK
  have hHPV : HP = (W * Kᵀ) * B.submatrix id P := by
    rw [hHPW, hT, Matrix.mul_assoc]
  -- the lift `H_P R` is `(W Kᵀ) B`
  have hVB : ((W * Kᵀ) * B).map (Int.castRingHom ℚ) = HP.map (Int.castRingHom ℚ) * R := by
    rw [Matrix.map_mul, ← hBqdef, hBR, ← Matrix.mul_assoc, ← Matrix.map_mul, ← hHPV]
  have hHpiv : ∀ i l, O.hnfOfPivots B R P i (P l) = HP i l := by
    intro i l
    rw [hH]
    simp only [Matrix.mul_apply, Matrix.map_apply, hRP, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, eq_intCast, Rat.num_intCast]
  refine ⟨⟨P, hP, fun i j hj => ?_, fun i => ?_, fun i l hli => ?_⟩, W * Kᵀ, hW.mul hKu, ?_⟩
  · rw [hrun, hH, Matrix.mul_apply, Finset.sum_eq_zero, Rat.num_zero]
    intro t _
    rcases lt_or_ge t i with hti | hit
    · rw [Matrix.map_apply, hHP.eq_zero i t hti, map_zero, zero_mul]
    · rw [(hlead t).1 j (lt_of_lt_of_le hj (hP.monotone hit)), mul_zero]
  · rw [hrun, hHpiv]
    exact hHP.pos i
  · rw [hrun, hHpiv, hHpiv]
    exact hHP.reduced i l hli
  · ext i j
    rw [hrun, hH, ← hVB, Matrix.map_apply, eq_intCast, Rat.num_intCast]

/-- **`HNFOracle` from [KB79]** (Lemma 1): the row-style Hermite normal form of an integer matrix
with linearly independent rows, computed from `O : SquareHNFOracle` by rational Gaussian
elimination, `O` on the nonsingular pivot minor, and renormalization by row operations. -/
def SquareHNFOracle.toHNFOracle (O : SquareHNFOracle) : HNFOracle where
  run B := O.hnfRun B
  spec B hB := O.hnfRun_spec B hB

/-- The output of `toHNFOracle`. -/
@[simp]
theorem SquareHNFOracle.toHNFOracle_run (O : SquareHNFOracle) (B : Matrix (Fin k) (Fin N) ℤ) :
    O.toHNFOracle.run B = O.hnfRun B :=
  rfl

end SingleExponentialLIP.Algorithm
