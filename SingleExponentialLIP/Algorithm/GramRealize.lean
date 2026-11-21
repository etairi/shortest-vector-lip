import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Algebra.BigOperators.Fin

/-!
# Realizing a rational Gram matrix by an integer basis (proof of Theorem 2)

The Voronoi algorithm of [MV13] (`VoronoiOracle`, `Algorithm/Oracles.lean`) takes a lattice by an
integer basis of `ℤ^N` with the standard dot product, while the algorithm holds lattices by
rational Gram matrices. The proof of the paper's Theorem 2 converts one into the other:

> For its rational Euclidean input, factor the basis Gram `Q_K = Uᵀ D U` over `ℚ` with `D`
> positive diagonal. For each `D_ii = p/q > 0` in lowest terms, write `pq = Σ_j c_j 4^j`,
> `p/q = Σ_j c_j (2^j/q)²`, `0 ≤ c_j ≤ 3`. Use a separate block of coordinates for each `i`, with
> `c_j` copies of `2^j/q`. The resulting rectangular rational matrix `P` satisfies `PᵀP = D`.
> Thus `P U` realizes the rank-`d` basis in polynomial encoding length. Clear a common
> denominator before the call.

This module makes the conversion executable (Level F) and proves it correct.

* `ldl Q = (U, D)` is symmetric Gaussian elimination: eliminate the first row and column and
  recurse on the Schur complement (`schurStep`). For positive definite `Q`, `Q = Uᵀ D U` with `U`
  unit upper triangular and `D` positive (`ldl_spec`); the Schur complement stays positive
  definite (`posDef_schurStep`).
* `sqrtList d` lists `c_j` copies of `2^j / q` for `d = p / q` in lowest terms, where the `c_j`
  are the base-4 digits of `|p| q`. Its squares sum to `|d|` (`sum_sq_sqrtList`, so to `d` for
  `d > 0`) and its length is at most `3 (log₄ (|p| q) + 1)` (`length_sqrtList_le`).
* `blockFactor D` is the paper's matrix `P`, with `PᵀP = D` for `D ≥ 0`
  (`blockFactor_transpose_mul_of_nonneg`; `PᵀP = |D|` in general).
* `gramRealize Q` takes the rows of `(P U)ᵀ` and clears the common denominator `s`, the product
  of the denominators of the entries of `U` and `D`. For positive definite `Q`, `0 < s`, the
  integer matrix `M` satisfies `M Mᵀ = s² Q` (`gramRealize_mul_transpose`) and has linearly
  independent rows (`gramRealize_linearIndependent`), so it is a valid input of
  `VoronoiOracle`; bundled as `gramRealize_spec`. Consequently `(cᵀM)·(c'ᵀM) = s² cᵀ Q c'` for
  integer coefficient vectors (`gramRealize_vecMul_dotProduct`).
* Size bounds: `N ≤ Σᵢ 3 (log₄ (|pᵢ| qᵢ) + 1)` for the pivots `D i = pᵢ / qᵢ`
  (`gramRealize_N_le`), `s = Πᵢ den (D i) · Πᵢⱼ den (U i j)` (`gramRealize_s_eq`),
  `M i j² ≤ s² Σₖ |D k| U k i²` (`gramRealize_M_sq_le`), and for positive definite `Q`,
  `M i j² ≤ s² Q i i` and `|M i j| ≤ s (Q i i + 1)` (`gramRealize_M_sq_le_diag`,
  `gramRealize_abs_M_le`).
-/

namespace SingleExponentialLIP.Algorithm

open Matrix

/-! ### Symmetric Gaussian elimination -/

section LDL

variable {r : ℕ}

/-- The Schur complement `Q' - b bᵀ / Q₀₀` of the entry `Q₀₀`, where `Q'` is the lower right
block of `Q` and `b` is the rest of its first row. -/
def schurStep (Q : Matrix (Fin (r + 1)) (Fin (r + 1)) ℚ) : Matrix (Fin r) (Fin r) ℚ :=
  Matrix.of fun i j => Q i.succ j.succ - Q 0 i.succ * Q 0 j.succ / Q 0 0

/-- **Symmetric Gaussian elimination** (an `LDLᵀ` factorization). `ldl Q = (U, D)`: the first
row of `U` is `(1, b / Q₀₀)` for the rest `b` of the first row of `Q`, the first pivot is
`D₀ = Q₀₀`, and the remaining rows and pivots come from the Schur complement `schurStep Q`. -/
def ldl : {r : ℕ} → Matrix (Fin r) (Fin r) ℚ → Matrix (Fin r) (Fin r) ℚ × (Fin r → ℚ)
  | 0, _ => (1, 0)
  | _ + 1, Q =>
    let UD := ldl (schurStep Q)
    (Matrix.of (vecCons (vecCons 1 fun j => Q 0 j.succ / Q 0 0) fun i => vecCons 0 (UD.1 i)),
      vecCons (Q 0 0) UD.2)

/-- One step of the elimination, as an equation. -/
theorem ldl_succ (Q : Matrix (Fin (r + 1)) (Fin (r + 1)) ℚ) :
    ldl Q = (Matrix.of (vecCons (vecCons 1 fun j => Q 0 j.succ / Q 0 0)
        fun i => vecCons 0 ((ldl (schurStep Q)).1 i)), vecCons (Q 0 0) (ldl (schurStep Q)).2) :=
  rfl

/-- `U₀₀ = 1`. -/
@[simp]
theorem ldl_fst_zero_zero (Q : Matrix (Fin (r + 1)) (Fin (r + 1)) ℚ) : (ldl Q).1 0 0 = 1 := by
  simp [ldl_succ]

/-- The first row of `U`: `U₀ⱼ = Q₀ⱼ / Q₀₀` for `j > 0`. -/
@[simp]
theorem ldl_fst_zero_succ (Q : Matrix (Fin (r + 1)) (Fin (r + 1)) ℚ) (j : Fin r) :
    (ldl Q).1 0 j.succ = Q 0 j.succ / Q 0 0 := by
  simp [ldl_succ]

/-- The first column of `U` below the diagonal vanishes. -/
@[simp]
theorem ldl_fst_succ_zero (Q : Matrix (Fin (r + 1)) (Fin (r + 1)) ℚ) (i : Fin r) :
    (ldl Q).1 i.succ 0 = 0 := by
  simp [ldl_succ]

/-- The lower right block of `U` is the factor of the Schur complement. -/
@[simp]
theorem ldl_fst_succ_succ (Q : Matrix (Fin (r + 1)) (Fin (r + 1)) ℚ) (i j : Fin r) :
    (ldl Q).1 i.succ j.succ = (ldl (schurStep Q)).1 i j := by
  simp [ldl_succ]

/-- The first pivot is `Q₀₀`. -/
@[simp]
theorem ldl_snd_zero (Q : Matrix (Fin (r + 1)) (Fin (r + 1)) ℚ) : (ldl Q).2 0 = Q 0 0 := by
  simp [ldl_succ]

/-- The remaining pivots are those of the Schur complement. -/
@[simp]
theorem ldl_snd_succ (Q : Matrix (Fin (r + 1)) (Fin (r + 1)) ℚ) (i : Fin r) :
    (ldl Q).2 i.succ = (ldl (schurStep Q)).2 i := by
  simp [ldl_succ]

/-- The factor `U` has ones on the diagonal (for every `Q`). -/
theorem ldl_fst_diag (Q : Matrix (Fin r) (Fin r) ℚ) (i : Fin r) : (ldl Q).1 i i = 1 := by
  induction r with
  | zero => exact i.elim0
  | succ r ih =>
    cases i using Fin.cases with
    | zero => exact ldl_fst_zero_zero Q
    | succ i => rw [ldl_fst_succ_succ]; exact ih _ i

/-- The factor `U` is upper triangular (for every `Q`). -/
theorem ldl_fst_eq_zero_of_lt (Q : Matrix (Fin r) (Fin r) ℚ) {i j : Fin r} (hij : j < i) :
    (ldl Q).1 i j = 0 := by
  induction r with
  | zero => exact i.elim0
  | succ r ih =>
    cases i using Fin.cases with
    | zero => exact absurd hij (Fin.not_lt_zero j)
    | succ i =>
      cases j using Fin.cases with
      | zero => exact ldl_fst_succ_zero Q i
      | succ j => rw [ldl_fst_succ_succ]; exact ih _ (Fin.succ_lt_succ_iff.mp hij)

/-- Entries of `Uᵀ * diagonal d * U`. -/
theorem transpose_mul_diagonal_mul_apply {n : ℕ} (U : Matrix (Fin n) (Fin n) ℚ) (d : Fin n → ℚ)
    (i j : Fin n) : (Uᵀ * diagonal d * U) i j = ∑ k, U k i * d k * U k j := by
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, transpose_apply]

/-- A positive definite rational matrix is symmetric. -/
theorem posDef_symm {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℚ} (hQ : Q.PosDef) (i j : Fin n) :
    Q j i = Q i j := by
  simpa using hQ.isHermitian.apply i j

/-- **The Schur complement of a positive definite matrix is positive definite.** For `x ≠ 0`,
the vector `y = (-(bᵀx)/Q₀₀, x) ≠ 0` has `yᵀ Q y = xᵀ (Q' - b bᵀ / Q₀₀) x`. -/
theorem posDef_schurStep {Q : Matrix (Fin (r + 1)) (Fin (r + 1)) ℚ} (hQ : Q.PosDef) :
    (schurStep Q).PosDef := by
  have hsymm := posDef_symm hQ
  have ha : Q 0 0 ≠ 0 := hQ.diag_pos.ne'
  refine PosDef.of_dotProduct_mulVec_pos (IsHermitian.ext fun i j => ?_) fun x hx => ?_
  · simp only [star_trivial, schurStep, of_apply]
    rw [hsymm i.succ j.succ]
    ring
  · set β := ∑ j : Fin r, Q 0 j.succ * x j with hβ
    set A := ∑ i : Fin r, x i * ∑ j : Fin r, Q i.succ j.succ * x j with hA
    set y : Fin (r + 1) → ℚ := vecCons (-β / Q 0 0) x
    have hy0 : y ≠ 0 := by
      intro h
      apply hx
      funext j
      simpa [y] using congrFun h j.succ
    have hinner : ∀ i : Fin r,
        ∑ j : Fin r, (Q i.succ j.succ - Q 0 i.succ * Q 0 j.succ / Q 0 0) * x j =
          ∑ j : Fin r, Q i.succ j.succ * x j - Q 0 i.succ / Q 0 0 * β := by
      intro i
      rw [hβ, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    have hcross : ∑ i : Fin r, x i * (Q 0 i.succ / Q 0 0 * β) = β * β / Q 0 0 := by
      rw [show β * β / Q 0 0 = (∑ i : Fin r, Q 0 i.succ * x i) * (β / Q 0 0) by rw [← hβ]; ring,
        Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by ring
    have hcross' : ∑ i : Fin r, x i * (Q i.succ 0 * (-β / Q 0 0)) = -(β * β / Q 0 0) := by
      rw [show -(β * β / Q 0 0) = (∑ i : Fin r, Q 0 i.succ * x i) * (-β / Q 0 0) by
          rw [← hβ]; ring,
        Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by rw [hsymm 0 i.succ]; ring
    have hL : star x ⬝ᵥ (schurStep Q *ᵥ x) = A - β * β / Q 0 0 := by
      simp only [Pi.star_apply, star_trivial, dotProduct, mulVec, schurStep, of_apply]
      simp_rw [hinner, mul_sub, Finset.sum_sub_distrib, hcross, ← hA]
    have hR : star y ⬝ᵥ (Q *ᵥ y) = A - β * β / Q 0 0 := by
      simp only [Pi.star_apply, star_trivial, dotProduct, mulVec, Fin.sum_univ_succ, y,
        cons_val_zero, cons_val_succ]
      rw [← hβ]
      simp_rw [mul_add, Finset.sum_add_distrib, hcross', ← hA]
      field_simp
      ring
    rw [hL, ← hR]
    exact hQ.dotProduct_mulVec_pos hy0

/-- The pivots of a positive definite matrix are positive. -/
theorem ldl_pos {Q : Matrix (Fin r) (Fin r) ℚ} (hQ : Q.PosDef) (i : Fin r) : 0 < (ldl Q).2 i := by
  induction r with
  | zero => exact i.elim0
  | succ r ih =>
    cases i using Fin.cases with
    | zero => rw [ldl_snd_zero]; exact hQ.diag_pos
    | succ i => rw [ldl_snd_succ]; exact ih (posDef_schurStep hQ) i

/-- **`LDLᵀ` factorization.** A positive definite rational matrix is `Uᵀ D U` for the output
`(U, D)` of symmetric Gaussian elimination. -/
theorem ldl_factor {Q : Matrix (Fin r) (Fin r) ℚ} (hQ : Q.PosDef) :
    Q = (ldl Q).1ᵀ * diagonal (ldl Q).2 * (ldl Q).1 := by
  induction r with
  | zero => ext i; exact i.elim0
  | succ r ih =>
    have hsymm := posDef_symm hQ
    have ha : Q 0 0 ≠ 0 := hQ.diag_pos.ne'
    have hS : ∀ i j, schurStep Q i j =
        ∑ k, (ldl (schurStep Q)).1 k i * (ldl (schurStep Q)).2 k * (ldl (schurStep Q)).1 k j :=
      fun i j => by
        rw [← transpose_mul_diagonal_mul_apply]
        exact congrFun (congrFun (ih (posDef_schurStep hQ)) i) j
    ext i j
    rw [transpose_mul_diagonal_mul_apply, Fin.sum_univ_succ]
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => simp
      | succ j => simp; field_simp
    | succ i =>
      cases j using Fin.cases with
      | zero => simp [ha, hsymm 0 i.succ]
      | succ j =>
        simp only [ldl_fst_zero_succ, ldl_snd_zero, ldl_fst_succ_succ, ldl_snd_succ]
        rw [← hS i j]
        simp only [schurStep, of_apply]
        field_simp
        ring

/-- **Item 1 (symmetric Gaussian elimination).** For positive definite `Q`, `ldl Q = (U, D)`
satisfies `Q = Uᵀ * diagonal D * U`, `U` is unit upper triangular, and `D` is positive. -/
theorem ldl_spec {Q : Matrix (Fin r) (Fin r) ℚ} (hQ : Q.PosDef) :
    Q = (ldl Q).1ᵀ * diagonal (ldl Q).2 * (ldl Q).1 ∧ (∀ i, (ldl Q).1 i i = 1) ∧
      (∀ i j, j < i → (ldl Q).1 i j = 0) ∧ ∀ i, 0 < (ldl Q).2 i :=
  ⟨ldl_factor hQ, ldl_fst_diag Q, fun _ _ h => ldl_fst_eq_zero_of_lt Q h, ldl_pos hQ⟩

end LDL

/-! ### Sums of squares of powers of two over `q` -/

section SqrtList

/-- `c` copies of `2^j / q` for the digit `c` at position `j`, for the consecutive positions
`j₀, j₀ + 1, …` of a digit list. -/
def sqrtListAux (q : ℕ) : ℕ → List ℕ → List ℚ
  | _, [] => []
  | j, c :: cs => List.replicate c ((2 : ℚ) ^ j / q) ++ sqrtListAux q (j + 1) cs

/-- For `d = p / q` in lowest terms (`p = d.num`, `q = d.den`): `c_j` copies of `2^j / q`,
where the `c_j` are the base-4 digits of `|p| q`. Then `Σ_j c_j (2^j / q)² = |p| q / q² = |d|`. -/
def sqrtList (d : ℚ) : List ℚ :=
  sqrtListAux d.den 0 (Nat.digits 4 (d.num.natAbs * d.den))

/-- The squares of `sqrtListAux q j cs` sum to `(2^j)² · ofDigits 4 cs / q²`. -/
theorem sum_sq_sqrtListAux (q j : ℕ) (cs : List ℕ) :
    ((sqrtListAux q j cs).map (· ^ 2)).sum =
      ((2 : ℚ) ^ j) ^ 2 * ((Nat.ofDigits 4 cs : ℕ) : ℚ) / (q : ℚ) ^ 2 := by
  induction cs generalizing j with
  | nil => simp [sqrtListAux]
  | cons c cs ih =>
    rw [sqrtListAux, List.map_append, List.sum_append, ih, List.map_replicate,
      List.sum_replicate, Nat.ofDigits_cons, nsmul_eq_mul]
    push_cast
    ring

/-- `sqrtListAux q j cs` has `Σ cs` entries. -/
theorem length_sqrtListAux (q j : ℕ) (cs : List ℕ) : (sqrtListAux q j cs).length = cs.sum := by
  induction cs generalizing j with
  | nil => rfl
  | cons c cs ih => simp [sqrtListAux, ih]

/-- The entries of `sqrtListAux q j cs` are powers of two over `q`. -/
theorem mem_sqrtListAux {q j : ℕ} {cs : List ℕ} {x : ℚ} (hx : x ∈ sqrtListAux q j cs) :
    ∃ k : ℕ, x = 2 ^ k / q := by
  induction cs generalizing j with
  | nil => simp [sqrtListAux] at hx
  | cons c cs ih =>
    rw [sqrtListAux, List.mem_append] at hx
    rcases hx with hx | hx
    · exact ⟨j, (List.eq_of_mem_replicate hx)⟩
    · exact ih hx

/-- The squares of `sqrtList d` sum to `|d|`. -/
theorem sum_sq_sqrtList (d : ℚ) : ((sqrtList d).map (· ^ 2)).sum = |d| := by
  rw [sqrtList, sum_sq_sqrtListAux, Nat.ofDigits_digits]
  have hden : (d.den : ℚ) ≠ 0 := by exact_mod_cast d.den_pos.ne'
  have hd : |d| = |(d.num : ℚ)| / d.den := by
    conv_lhs => rw [← Rat.num_div_den d]
    rw [abs_div, Nat.abs_cast]
  rw [hd]
  push_cast
  rw [Nat.cast_natAbs, Int.cast_abs]
  field_simp

/-- **Item 2 (sum of squares).** For `d > 0`, the squares of `sqrtList d` sum to `d`. -/
theorem sum_sq_sqrtList_of_pos {d : ℚ} (hd : 0 < d) : ((sqrtList d).map (· ^ 2)).sum = d := by
  rw [sum_sq_sqrtList, abs_of_pos hd]

/-- **Item 2 (length).** `sqrtList d` has at most `3 (log₄ (|p| q) + 1)` entries,
`d = p / q` in lowest terms. -/
theorem length_sqrtList_le (d : ℚ) :
    (sqrtList d).length ≤ 3 * (Nat.log 4 (d.num.natAbs * d.den) + 1) := by
  rw [sqrtList, length_sqrtListAux]
  set n := d.num.natAbs * d.den
  have h3 : ∀ c ∈ Nat.digits 4 n, c ≤ 3 := fun c hc =>
    Nat.lt_succ_iff.mp (Nat.digits_lt_base (by norm_num) hc)
  calc (Nat.digits 4 n).sum ≤ (Nat.digits 4 n).length • 3 := List.sum_le_length_nsmul _ _ h3
    _ = 3 * (Nat.digits 4 n).length := by rw [smul_eq_mul, mul_comm]
    _ ≤ 3 * (Nat.log 4 n + 1) := by
      gcongr
      rcases Nat.eq_zero_or_pos n with h | h
      · simp [h]
      · rw [Nat.length_digits 4 n (by norm_num) h.ne']

/-- Every entry of `sqrtList d` is `2^k / q` for some `k`, `q = d.den`. -/
theorem mem_sqrtList {d x : ℚ} (hx : x ∈ sqrtList d) : ∃ k : ℕ, x = 2 ^ k / d.den :=
  mem_sqrtListAux hx

/-- Every entry `x` of `sqrtList d` has `x² ≤ |d|`. -/
theorem sq_le_of_mem_sqrtList {d x : ℚ} (hx : x ∈ sqrtList d) : x ^ 2 ≤ |d| := by
  rw [← sum_sq_sqrtList]
  exact List.single_le_sum (fun y hy => by
    obtain ⟨z, -, rfl⟩ := List.mem_map.mp hy
    positivity) _ (List.mem_map_of_mem hx)

end SqrtList

/-! ### The integer realization -/

section Realize

/-- An integer realization of a Gram matrix: `N` coordinates, the cleared common denominator
`s`, and the integer matrix `M` whose rows are the realized basis vectors. -/
structure IntRealization (r : ℕ) where
  /-- The number of coordinates. -/
  N : ℕ
  /-- The cleared common denominator. -/
  s : ℕ
  /-- The realized basis vectors, as rows. -/
  M : Matrix (Fin r) (Fin N) ℤ

variable {r : ℕ}

/-- The number of coordinates of the block factor: one block of `(sqrtList (D i)).length`
coordinates for each `i`. -/
abbrev blockDim (D : Fin r → ℚ) : ℕ := ∑ i, (sqrtList (D i)).length

/-- The entry `(sqrtList (D i))[k]` at the coordinate `(i, k)` of the block of `i`. -/
def blockEntry (D : Fin r → ℚ) (σ : (i : Fin r) × Fin (sqrtList (D i)).length) : ℚ :=
  (sqrtList (D σ.1))[σ.2]

/-- The entry at `(i, k)` belongs to `sqrtList (D i)`. -/
theorem blockEntry_mem (D : Fin r → ℚ) (σ : (i : Fin r) × Fin (sqrtList (D i)).length) :
    blockEntry D σ ∈ sqrtList (D σ.1) :=
  List.getElem_mem _

/-- The paper's matrix `P` with `PᵀP = D`: one block of coordinates for each `i`, holding the
entries of `sqrtList (D i)` in column `i` and zeros elsewhere. The coordinates
`(i : Fin r) × Fin (sqrtList (D i)).length` are numbered by `finSigmaFinEquiv`. -/
def blockFactor (D : Fin r → ℚ) : Matrix (Fin (blockDim D)) (Fin r) ℚ :=
  Matrix.of fun n i =>
    if (finSigmaFinEquiv.symm n).1 = i then blockEntry D (finSigmaFinEquiv.symm n) else 0

/-- **`PᵀP = D`** (for `D ≥ 0`; in general `PᵀP = |D|`). -/
theorem blockFactor_transpose_mul (D : Fin r → ℚ) :
    (blockFactor D)ᵀ * blockFactor D = diagonal fun i => |D i| := by
  ext i j
  rw [Matrix.mul_apply, ← Equiv.sum_comp finSigmaFinEquiv, Fintype.sum_sigma]
  simp only [transpose_apply, blockFactor, of_apply, Equiv.symm_apply_apply]
  rw [Finset.sum_eq_single i (fun a _ hai => by simp [hai]) (by simp)]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, diagonal_apply_eq]
    rw [← sum_sq_sqrtList (D i), ← Fin.sum_univ_fun_getElem]
    exact Finset.sum_congr rfl fun k _ => (sq _).symm
  · simp [hij]

/-- **`PᵀP = D`** for nonnegative `D`, as in the paper. -/
theorem blockFactor_transpose_mul_of_nonneg {D : Fin r → ℚ} (hD : ∀ i, 0 ≤ D i) :
    (blockFactor D)ᵀ * blockFactor D = diagonal D := by
  rw [blockFactor_transpose_mul]
  exact congrArg diagonal (funext fun i => abs_of_nonneg (hD i))

/-- Entries of `P U`: the coordinate `(i, k)` of the column `j` is
`(sqrtList (D i))[k] * U i j`. -/
theorem blockFactor_mul_apply (D : Fin r → ℚ) (U : Matrix (Fin r) (Fin r) ℚ)
    (n : Fin (blockDim D)) (j : Fin r) :
    (blockFactor D * U) n j =
      blockEntry D (finSigmaFinEquiv.symm n) * U (finSigmaFinEquiv.symm n).1 j := by
  rw [Matrix.mul_apply]
  simp only [blockFactor, of_apply, ite_mul, zero_mul]
  rw [Finset.sum_ite_eq]
  simp

/-- The realized rational basis vectors, as rows: `(P U)ᵀ`. -/
def ratBasis (U : Matrix (Fin r) (Fin r) ℚ) (D : Fin r → ℚ) :
    Matrix (Fin r) (Fin (blockDim D)) ℚ :=
  (blockFactor D * U)ᵀ

/-- Entries of `(P U)ᵀ`: the coordinate `(i, k)` of row `j` is
`(sqrtList (D i))[k] * U i j`. -/
theorem ratBasis_apply (U : Matrix (Fin r) (Fin r) ℚ) (D : Fin r → ℚ) (j : Fin r)
    (n : Fin (blockDim D)) :
    ratBasis U D j n =
      blockEntry D (finSigmaFinEquiv.symm n) * U (finSigmaFinEquiv.symm n).1 j := by
  rw [ratBasis, transpose_apply, blockFactor_mul_apply]

/-- The Gram matrix of the rows of `(P U)ᵀ` is `Uᵀ |D| U`. -/
theorem ratBasis_mul_transpose (U : Matrix (Fin r) (Fin r) ℚ) (D : Fin r → ℚ) :
    ratBasis U D * (ratBasis U D)ᵀ = Uᵀ * diagonal (fun i => |D i|) * U := by
  rw [ratBasis, transpose_transpose, transpose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc (blockFactor D)ᵀ, blockFactor_transpose_mul, ← Matrix.mul_assoc]

/-- The common denominator: the product of the denominators of the entries of `D` and `U`. -/
def ldlDen (U : Matrix (Fin r) (Fin r) ℚ) (D : Fin r → ℚ) : ℕ :=
  (∏ i, (D i).den) * ∏ i, ∏ j, (U i j).den

/-- The common denominator is positive. -/
theorem ldlDen_pos (U : Matrix (Fin r) (Fin r) ℚ) (D : Fin r → ℚ) : 0 < ldlDen U D :=
  Nat.mul_pos (Finset.prod_pos fun i _ => (D i).den_pos)
    (Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => (U i j).den_pos)

/-- Clearing the common denominator gives integers: the entry at `(i, k)` of row `j` is
`2^t / q_i * U i j` with `q_i = (D i).den`, and `q_i (U i j).den` divides `s`. -/
theorem commonDen_mul_ratBasis (U : Matrix (Fin r) (Fin r) ℚ) (D : Fin r → ℚ) (j : Fin r)
    (n : Fin (blockDim D)) : ∃ z : ℤ, (ldlDen U D : ℚ) * ratBasis U D j n = z := by
  rw [ratBasis_apply]
  set σ := finSigmaFinEquiv.symm n
  obtain ⟨k, hk⟩ := mem_sqrtList (blockEntry_mem D σ)
  have hdvd : (D σ.1).den * (U σ.1 j).den ∣ ldlDen U D :=
    mul_dvd_mul (Finset.dvd_prod_of_mem _ (Finset.mem_univ σ.1))
      ((Finset.dvd_prod_of_mem (fun j => (U σ.1 j).den) (Finset.mem_univ j)).trans
        (Finset.dvd_prod_of_mem (fun i => ∏ j, (U i j).den) (Finset.mem_univ σ.1)))
  obtain ⟨c, hc⟩ := hdvd
  refine ⟨c * 2 ^ k * (U σ.1 j).num, ?_⟩
  rw [hk, hc]
  have h1 : ((D σ.1).den : ℚ) ≠ 0 := by exact_mod_cast (D σ.1).den_pos.ne'
  have h2 : ((U σ.1 j).den : ℚ) ≠ 0 := by exact_mod_cast (U σ.1 j).den_pos.ne'
  have h3 : U σ.1 j * (U σ.1 j).den = (U σ.1 j).num := Rat.mul_den_eq_num _
  push_cast
  calc ((D σ.1).den : ℚ) * (U σ.1 j).den * c * (2 ^ k / (D σ.1).den * U σ.1 j)
      = c * 2 ^ k * (U σ.1 j * (U σ.1 j).den) := by field_simp
    _ = c * 2 ^ k * (U σ.1 j).num := by rw [h3]

/-- The integer basis `s (P U)ᵀ`, its entries computed as numerators (they are integers by
`commonDen_mul_ratBasis`). -/
def intBasis (U : Matrix (Fin r) (Fin r) ℚ) (D : Fin r → ℚ) :
    Matrix (Fin r) (Fin (blockDim D)) ℤ :=
  Matrix.of fun j n => ((ldlDen U D : ℚ) * ratBasis U D j n).num

/-- The integer basis is `s (P U)ᵀ`, entrywise. -/
theorem intBasis_cast (U : Matrix (Fin r) (Fin r) ℚ) (D : Fin r → ℚ) (j : Fin r)
    (n : Fin (blockDim D)) :
    (intBasis U D j n : ℚ) = (ldlDen U D : ℚ) * ratBasis U D j n := by
  obtain ⟨z, hz⟩ := commonDen_mul_ratBasis U D j n
  rw [intBasis, of_apply, hz, Rat.num_intCast]

/-- The integer basis is `s (P U)ᵀ`. -/
theorem intBasis_map_cast (U : Matrix (Fin r) (Fin r) ℚ) (D : Fin r → ℚ) :
    (intBasis U D).map (Int.cast : ℤ → ℚ) = (ldlDen U D : ℚ) • ratBasis U D := by
  ext j n
  rw [map_apply, intBasis_cast, Matrix.smul_apply, smul_eq_mul]

/-- The Gram matrix of the integer basis is `s² Uᵀ |D| U`. -/
theorem intBasis_mul_transpose (U : Matrix (Fin r) (Fin r) ℚ) (D : Fin r → ℚ) :
    (intBasis U D).map (Int.cast : ℤ → ℚ) * ((intBasis U D).map (Int.cast : ℤ → ℚ))ᵀ =
      ((ldlDen U D : ℚ) ^ 2) • (Uᵀ * diagonal (fun i => |D i|) * U) := by
  rw [intBasis_map_cast, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    ratBasis_mul_transpose, sq]

/-- Entry bound for the integer basis: `M j n ² ≤ s² Σ_k |D k| U k j ²`. -/
theorem intBasis_sq_le (U : Matrix (Fin r) (Fin r) ℚ) (D : Fin r → ℚ) (j : Fin r)
    (n : Fin (blockDim D)) :
    (intBasis U D j n : ℚ) ^ 2 ≤ (ldlDen U D : ℚ) ^ 2 * ∑ k, |D k| * U k j ^ 2 := by
  rw [intBasis_cast, ratBasis_apply]
  set σ := finSigmaFinEquiv.symm n
  have hx := sq_le_of_mem_sqrtList (blockEntry_mem D σ)
  have hterm : |D σ.1| * U σ.1 j ^ 2 ≤ ∑ k, |D k| * U k j ^ 2 :=
    Finset.single_le_sum (f := fun k => |D k| * U k j ^ 2) (fun k _ => by positivity)
      (Finset.mem_univ σ.1)
  rw [mul_pow, mul_pow]
  gcongr
  calc blockEntry D σ ^ 2 * U σ.1 j ^ 2 ≤ |D σ.1| * U σ.1 j ^ 2 := by gcongr
    _ ≤ _ := hterm

/-- Integer vectors whose Gram matrix is `s² Q` for a positive definite `Q` and `s ≠ 0` are
linearly independent: a vanishing combination `g` has `s² gᵀ Q g = |gᵀ M|² = 0`. -/
theorem linearIndependent_of_mul_transpose {N : ℕ} (M : Matrix (Fin r) (Fin N) ℤ) {s : ℚ}
    (hs : s ≠ 0) {Q : Matrix (Fin r) (Fin r) ℚ} (hQ : Q.PosDef)
    (h : M.map (Int.cast : ℤ → ℚ) * (M.map (Int.cast : ℤ → ℚ))ᵀ = (s ^ 2) • Q) :
    LinearIndependent ℤ M := by
  refine Fintype.linearIndependent_iff.2 fun g hg i => ?_
  set A := M.map (Int.cast : ℤ → ℚ)
  set g' : Fin r → ℚ := fun i => (g i : ℚ)
  have h0 : g' ᵥ* A = 0 := by
    funext n
    have := congrFun hg n
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
    simp only [vecMul, dotProduct, A, map_apply, g', Pi.zero_apply]
    exact_mod_cast this
  have hq : g' ⬝ᵥ (Q *ᵥ g') = 0 := by
    have h1 : g' ⬝ᵥ ((A * Aᵀ) *ᵥ g') = 0 := by
      rw [← mulVec_mulVec, dotProduct_mulVec, h0, zero_dotProduct]
    rw [h, smul_mulVec, dotProduct_smul, smul_eq_mul] at h1
    exact (mul_eq_zero.mp h1).resolve_left (pow_ne_zero 2 hs)
  by_contra hi
  have hne : g' ≠ 0 := fun h' => hi (by
    have := congrFun h' i
    simp only [g', Pi.zero_apply, Int.cast_eq_zero] at this
    exact this)
  have hpos := hQ.dotProduct_mulVec_pos hne
  have hstar : star g' = g' := funext fun _ => star_trivial _
  rw [hstar, hq] at hpos
  exact lt_irrefl 0 hpos

/-- **Scaled isometry.** If `M Mᵀ = s² Q`, then the integer combinations `cᵀ M`, `c'ᵀ M` of the
rows have dot product `s² cᵀ Q c'`. -/
theorem vecMul_dotProduct_of_mul_transpose {N : ℕ} (M : Matrix (Fin r) (Fin N) ℤ) {s : ℚ}
    {Q : Matrix (Fin r) (Fin r) ℚ}
    (h : M.map (Int.cast : ℤ → ℚ) * (M.map (Int.cast : ℤ → ℚ))ᵀ = (s ^ 2) • Q)
    (c c' : Fin r → ℤ) :
    (((c ᵥ* M) ⬝ᵥ (c' ᵥ* M) : ℤ) : ℚ) =
      s ^ 2 * ((fun i => (c i : ℚ)) ⬝ᵥ (Q *ᵥ fun i => (c' i : ℚ))) := by
  set A := M.map (Int.cast : ℤ → ℚ)
  set u : Fin r → ℚ := fun i => (c i : ℚ)
  set v : Fin r → ℚ := fun i => (c' i : ℚ)
  calc (((c ᵥ* M) ⬝ᵥ (c' ᵥ* M) : ℤ) : ℚ) = (u ᵥ* A) ⬝ᵥ (Aᵀ *ᵥ v) := by
        rw [mulVec_transpose]
        simp only [dotProduct, vecMul, A, u, v, map_apply]
        push_cast
        rfl
    _ = u ⬝ᵥ (A *ᵥ (Aᵀ *ᵥ v)) := (dotProduct_mulVec _ _ _).symm
    _ = u ⬝ᵥ ((A * Aᵀ) *ᵥ v) := by rw [mulVec_mulVec]
    _ = s ^ 2 * (u ⬝ᵥ (Q *ᵥ v)) := by rw [h, smul_mulVec, dotProduct_smul, smul_eq_mul]

/-- **Item 3 (Gram realization).** The integer realization of a rational Gram matrix `Q`: for
`ldl Q = (U, D)` and the block factor `P` of `D` (`PᵀP = D`), the rows of `(P U)ᵀ` with the
common denominator `s` cleared. -/
def gramRealize (Q : Matrix (Fin r) (Fin r) ℚ) : IntRealization r :=
  ⟨blockDim (ldl Q).2, ldlDen (ldl Q).1 (ldl Q).2, intBasis (ldl Q).1 (ldl Q).2⟩

/-- The scale is positive. -/
theorem gramRealize_s_pos (Q : Matrix (Fin r) (Fin r) ℚ) : 0 < (gramRealize Q).s :=
  ldlDen_pos _ _

/-- **Size of the scale.** `s` is the product of the denominators of the entries of `D` and
`U`, for `ldl Q = (U, D)`. -/
theorem gramRealize_s_eq (Q : Matrix (Fin r) (Fin r) ℚ) :
    (gramRealize Q).s = (∏ i, ((ldl Q).2 i).den) * ∏ i, ∏ j, ((ldl Q).1 i j).den :=
  rfl

/-- The number of coordinates is the total length of the blocks. -/
theorem gramRealize_N_eq (Q : Matrix (Fin r) (Fin r) ℚ) :
    (gramRealize Q).N = ∑ i, (sqrtList ((ldl Q).2 i)).length :=
  rfl

/-- **Gram identity.** For positive definite `Q`, `M Mᵀ = s² Q`. -/
theorem gramRealize_mul_transpose {Q : Matrix (Fin r) (Fin r) ℚ} (hQ : Q.PosDef) :
    (gramRealize Q).M.map (Int.cast : ℤ → ℚ) * ((gramRealize Q).M.map (Int.cast : ℤ → ℚ))ᵀ =
      (((gramRealize Q).s : ℚ) ^ 2) • Q := by
  have h := intBasis_mul_transpose (ldl Q).1 (ldl Q).2
  have habs : (fun i => |(ldl Q).2 i|) = (ldl Q).2 := funext fun i => abs_of_pos (ldl_pos hQ i)
  rw [habs, ← ldl_factor hQ] at h
  exact h

/-- **Linear independence.** For positive definite `Q`, the rows of `M` are linearly
independent over `ℤ` (the hypothesis of `VoronoiOracle`). -/
theorem gramRealize_linearIndependent {Q : Matrix (Fin r) (Fin r) ℚ} (hQ : Q.PosDef) :
    LinearIndependent ℤ (gramRealize Q).M :=
  linearIndependent_of_mul_transpose _ (Nat.cast_ne_zero.mpr (gramRealize_s_pos Q).ne') hQ
    (gramRealize_mul_transpose hQ)

/-- **Item 3, bundled.** For positive definite `Q`: `0 < s`, `M Mᵀ = s² Q`, and the rows of `M`
are linearly independent. -/
theorem gramRealize_spec {Q : Matrix (Fin r) (Fin r) ℚ} (hQ : Q.PosDef) :
    0 < (gramRealize Q).s ∧
      (gramRealize Q).M.map (Int.cast : ℤ → ℚ) * ((gramRealize Q).M.map (Int.cast : ℤ → ℚ))ᵀ =
        (((gramRealize Q).s : ℚ) ^ 2) • Q ∧
      LinearIndependent ℤ (gramRealize Q).M :=
  ⟨gramRealize_s_pos Q, gramRealize_mul_transpose hQ, gramRealize_linearIndependent hQ⟩

/-- **Size of the realization.** `N ≤ Σ_i 3 (log₄ (|p_i| q_i) + 1)` for the pivots
`D i = p_i / q_i` in lowest terms. -/
theorem gramRealize_N_le (Q : Matrix (Fin r) (Fin r) ℚ) :
    (gramRealize Q).N ≤
      ∑ i, 3 * (Nat.log 4 (((ldl Q).2 i).num.natAbs * ((ldl Q).2 i).den) + 1) := by
  rw [gramRealize_N_eq]
  exact Finset.sum_le_sum fun i _ => length_sqrtList_le _

/-- **Entry bound** in terms of `U` and `D`: `M i j ² ≤ s² Σ_k |D k| U k i ²`, for
`ldl Q = (U, D)`. -/
theorem gramRealize_M_sq_le (Q : Matrix (Fin r) (Fin r) ℚ) (i : Fin r)
    (j : Fin (gramRealize Q).N) :
    ((gramRealize Q).M i j : ℚ) ^ 2 ≤
      ((gramRealize Q).s : ℚ) ^ 2 * ∑ k, |(ldl Q).2 k| * (ldl Q).1 k i ^ 2 :=
  intBasis_sq_le _ _ i j

/-- **Entry bound** in terms of `Q`: for positive definite `Q`, `M i j ² ≤ s² Q i i`. -/
theorem gramRealize_M_sq_le_diag {Q : Matrix (Fin r) (Fin r) ℚ} (hQ : Q.PosDef) (i : Fin r)
    (j : Fin (gramRealize Q).N) :
    ((gramRealize Q).M i j : ℚ) ^ 2 ≤ ((gramRealize Q).s : ℚ) ^ 2 * Q i i := by
  have h := gramRealize_M_sq_le Q i j
  have hQii : ∑ k, |(ldl Q).2 k| * (ldl Q).1 k i ^ 2 = Q i i := by
    conv_rhs => rw [ldl_factor hQ]
    rw [transpose_mul_diagonal_mul_apply]
    exact Finset.sum_congr rfl fun k _ => by rw [abs_of_pos (ldl_pos hQ k)]; ring
  rwa [hQii] at h

/-- **Entry bound**, linear form: for positive definite `Q`, `|M i j| ≤ s (Q i i + 1)`. -/
theorem gramRealize_abs_M_le {Q : Matrix (Fin r) (Fin r) ℚ} (hQ : Q.PosDef) (i : Fin r)
    (j : Fin (gramRealize Q).N) :
    |((gramRealize Q).M i j : ℚ)| ≤ (gramRealize Q).s * (Q i i + 1) := by
  have h := gramRealize_M_sq_le_diag hQ i j
  have hQii : 0 < Q i i := hQ.diag_pos
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  calc ((gramRealize Q).M i j : ℚ) ^ 2 ≤ ((gramRealize Q).s : ℚ) ^ 2 * Q i i := h
    _ ≤ ((gramRealize Q).s * (Q i i + 1)) ^ 2 := by
      rw [mul_pow]
      gcongr
      nlinarith

/-- **Scaled isometry.** For positive definite `Q` and integer coefficient vectors `c`, `c'`, the
lattice vectors `cᵀ M` and `c'ᵀ M` have dot product `s² cᵀ Q c'`. -/
theorem gramRealize_vecMul_dotProduct {Q : Matrix (Fin r) (Fin r) ℚ} (hQ : Q.PosDef)
    (c c' : Fin r → ℤ) :
    (((c ᵥ* (gramRealize Q).M) ⬝ᵥ (c' ᵥ* (gramRealize Q).M) : ℤ) : ℚ) =
      ((gramRealize Q).s : ℚ) ^ 2 * ((fun i => (c i : ℚ)) ⬝ᵥ (Q *ᵥ fun i => (c' i : ℚ))) :=
  vecMul_dotProduct_of_mul_transpose _ (gramRealize_mul_transpose hQ) c c'

end Realize

end SingleExponentialLIP.Algorithm
