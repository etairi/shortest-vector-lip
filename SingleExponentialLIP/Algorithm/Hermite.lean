import SingleExponentialLIP.Algorithm.Oracles
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Level F: the Hermite multiplier from the Hermite normal form, with heights (Lemma 1)

The cited result [KB79] is the canonical Hermite normal form of an integer matrix with linearly
independent rows (`HNFOracle`, `Algorithm/Oracles.lean`). This module derives from it, canonically,
the multiplier interface `HermiteOracle` on which `Algorithm/Lattices.lean` is built, and proves
the height bounds of Lemma 1 of the paper (*Coordinate bounds*) for both.

* **The augmented matrix.** `augmentId A = [A | I_k]`, the columns of `A` first, has linearly
  independent rows (`linearIndependent_augmentId`). Its normal form is `V [A | I] = [V A | V]`
  for the unimodular `V` of the specification, so `V` is its identity-column block
  (`HNFOracle.hermiteMult_eq`, `HNFOracle.run_augmentId`).
* **The multiplier interface.** `HNFOracle.toHermiteOracle O : HermiteOracle` maps `A` to
  `(U, r)`, with `U = O.hermiteMult A` the identity-column block of `O.run [A | I]` and
  `r = O.hermiteRank A` the number of its rows with a nonzero entry among the `A`-columns (both
  computable). As the pivots strictly increase, the rows with pivot among the `A`-columns are
  exactly the first `r` (`HNFOracle.lt_hermiteRank_iff`). They are in echelon form, hence
  linearly independent (`linearIndependent_of_echelon`), and the other rows have zero `A`-part.
* **Heights of Hermite normal forms.** Let `H = V B` be in Hermite normal form with pivot columns
  `piv` (`IsHermiteAt H piv`), `V` unimodular, and let `B_J = B.submatrix id piv` be the `k × k`
  submatrix of `B` on the pivot columns. The pivot block `H_J = V B_J` is upper triangular, so
  the pivots multiply to `|det B_J|` (`IsHermiteAt.prod_pivot_eq_abs_det`), and every entry of `H`
  in a pivot column is at most `|det B_J|` in absolute value: it is zero, a pivot, or reduced
  above a pivot (`IsHermiteAt.abs_le_abs_det`). Multiplying `V B_J = H_J` by the adjugate gives
  `det(B_J) V = H_J adj(B_J)` and `det(B_J) H = H_J adj(B_J) B`, whence
  `|V i l| ≤ Σₜ |adj(B_J) t l|` and `|H i j| ≤ Σₜ |(adj(B_J) B) t j|`. By Cramer's rule the
  entries of `adj(B_J)` and of `adj(B_J) B` are `k × k` determinants whose entries are bounded by
  those of `B` (or by `1`). This is the paper's argument ("Echelon bases and coordinates
  therefore obey the claimed bound by Cramer's rule"), with the crude minor estimate
  `|det| ≤ k! b^k` (`Matrix.det_le`) in place of Hadamard's `k^{k/2} b^k`. If `|B i j| ≤ b`, then
  `|H i j|` and `|V i l|` are at most `k · k! · b^k ≤ (k b)^k` (`IsHermiteAt.abs_le`,
  `IsHermiteAt.abs_mult_le` and their `_pow` forms), and each pivot is at most
  `|det B_J| ≤ k! b^k` (`IsHermiteAt.pivot_le`). So all bit lengths are at most `k log₂ (k b)`,
  which is Lemma 1's `m^{O(1)} (H + 1)`.
* **Heights of the oracle outputs.** For the normal form itself: `HNFOracle.abs_run_le`,
  `HNFOracle.abs_mult_le` (the transformation is unique, `eq_of_mul_eq_mul_of_linearIndependent`)
  and `HNFOracle.exists_prod_pivot_eq`. For the multiplier interface, if `|A i j| ≤ a` then
  `|U i l|` and `|(U A) i j|` are at most `k · k! · max(a, 1)^k`
  (`HNFOracle.abs_hermiteMult_le`, `HNFOracle.abs_hermiteMult_mul_le`,
  `HNFOracle.abs_toHermiteOracle_le`).

The reduction condition of `IsHermite` (the entries above a pivot lie in `[0, pivot)`) is what
bounds the pivot columns: unreduced echelon bases of the same lattice can have arbitrarily large
entries (the rows `(1, t), (0, 1)` form an echelon basis of `ℤ²` for every `t`).

## Main results

* `SingleExponentialLIP.Algorithm.HNFOracle.toHermiteOracle`: the multiplier interface
  `HermiteOracle` derived from `HNFOracle` ([KB79]), with `toHermiteOracle_run`.
* `SingleExponentialLIP.Algorithm.linearIndependent_augmentId`, `HNFOracle.run_augmentId`,
  `HNFOracle.hermiteMult_eq`, `HNFOracle.lt_hermiteRank_iff`: the structure of `HNF([A | I])`.
* `SingleExponentialLIP.Algorithm.IsHermiteAt.prod_pivot_eq_abs_det`, `pivot_le_abs_det`,
  `pivot_le`, `abs_le`, `abs_mult_le`, `abs_le_pow`, `abs_mult_le_pow`: heights of Hermite normal
  forms and of their transformations (Lemma 1).
* `SingleExponentialLIP.Algorithm.HNFOracle.abs_run_le`, `abs_mult_le`, `exists_prod_pivot_eq`,
  `abs_hermiteMult_le`, `abs_hermiteMult_mul_le`, `abs_toHermiteOracle_le`: the same bounds for
  the oracle's outputs and for the multiplier interface.
-/

namespace SingleExponentialLIP.Algorithm

open Matrix
open scoped Nat

variable {k m N : ℕ}

/-! ### Echelon rows and initial segments -/

section Echelon

/-- **Echelon rows are independent.** Integer rows with strictly increasing pivot columns, zeros
before each pivot and nonzero pivot entries are linearly independent. -/
theorem linearIndependent_of_echelon {r : ℕ} (R : Fin r → Fin m → ℤ) (p : Fin r → Fin m)
    (hp : StrictMono p) (hz : ∀ i j, j < p i → R i j = 0) (hnz : ∀ i, R i (p i) ≠ 0) :
    LinearIndependent ℤ R := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have h := congrFun hg (p i)
    rw [Finset.sum_apply, Pi.zero_apply, Finset.sum_eq_single i] at h
    · rw [Pi.smul_apply, smul_eq_mul] at h
      exact (mul_eq_zero.1 h).resolve_right (hnz i)
    · intro l _ hli
      rw [Pi.smul_apply, smul_eq_mul]
      rcases lt_or_gt_of_ne hli with hl | hl
      · rw [ih l hl, zero_mul]
      · rw [hz l (p i) (hp hl), mul_zero]
    · intro h
      exact absurd (Finset.mem_univ i) h

/-- A down-closed set of indices is an initial segment: `i ∈ S ↔ i < #S`. -/
theorem mem_iff_lt_card_of_downClosed {S : Finset (Fin k)}
    (hS : ∀ i ∈ S, ∀ i' ≤ i, i' ∈ S) (i : Fin k) : i ∈ S ↔ (i : ℕ) < S.card := by
  constructor
  · intro hi
    have hsub : Finset.Iic i ⊆ S := by
      intro i' hi'
      exact hS i hi i' (Finset.mem_Iic.1 hi')
    have h := Finset.card_le_card hsub
    rw [Fin.card_Iic] at h
    omega
  · intro hlt
    by_contra hi
    have hsub : S ⊆ Finset.Iio i := by
      intro i' hi'
      exact Finset.mem_Iio.2 (not_le.1 fun hle => hi (hS i' hi' i hle))
    have h := Finset.card_le_card hsub
    rw [Fin.card_Iio] at h
    omega

end Echelon

/-! ### Factorials -/

section Factorial

/-- `(n + 1)! ≤ (n + 1)^n`. -/
theorem factorial_succ_le_pow (n : ℕ) : (n + 1)! ≤ (n + 1) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.factorial_succ, pow_succ, mul_comm ((n + 1 + 1) ^ n)]
    exact Nat.mul_le_mul_left _ (ih.trans (Nat.pow_le_pow_left (Nat.le_succ _) _))

/-- `k · k! ≤ k^k`. -/
theorem mul_factorial_le_pow (k : ℕ) : k * k ! ≤ k ^ k := by
  rcases k with _ | n
  · simp
  · rw [pow_succ']
    exact Nat.mul_le_mul_left _ (factorial_succ_le_pow n)

end Factorial

/-! ### Hermite normal forms with given pivot columns -/

section HermiteAt

/-- `H` is in Hermite normal form with pivot columns `piv`: the conditions of `IsHermite` for a
fixed pivot map. -/
structure IsHermiteAt (H : Matrix (Fin k) (Fin N) ℤ) (piv : Fin k → Fin N) : Prop where
  /-- The pivot columns strictly increase. -/
  strictMono : StrictMono piv
  /-- The entries before a pivot vanish. -/
  eq_zero : ∀ i j, j < piv i → H i j = 0
  /-- The pivots are positive. -/
  pos : ∀ i, 0 < H i (piv i)
  /-- The entries above a pivot are reduced into `[0, pivot)`. -/
  reduced : ∀ i l, l < i → 0 ≤ H l (piv i) ∧ H l (piv i) < H i (piv i)

/-- `IsHermite H` says that `H` is in Hermite normal form for some pivot map. -/
theorem isHermite_iff_exists_isHermiteAt {H : Matrix (Fin k) (Fin N) ℤ} :
    IsHermite H ↔ ∃ piv, IsHermiteAt H piv :=
  ⟨fun ⟨piv, h₁, h₂, h₃, h₄⟩ => ⟨piv, ⟨h₁, h₂, h₃, h₄⟩⟩,
    fun ⟨piv, ⟨h₁, h₂, h₃, h₄⟩⟩ => ⟨piv, h₁, h₂, h₃, h₄⟩⟩

end HermiteAt

/-! ### Heights of Hermite normal forms -/

section Heights

variable {B H : Matrix (Fin k) (Fin N) ℤ} {V : Matrix (Fin k) (Fin k) ℤ} {piv : Fin k → Fin N}

/-- The columns of a product: `(V B)_J = V B_J`. -/
theorem submatrix_mul_cols (V : Matrix (Fin k) (Fin k) ℤ) (B : Matrix (Fin k) (Fin N) ℤ)
    (piv : Fin k → Fin N) : (V * B).submatrix id piv = V * B.submatrix id piv := by
  ext i l
  simp only [Matrix.submatrix_apply, Matrix.mul_apply, id]

/-- A unimodular integer matrix has determinant `±1`. -/
theorem abs_det_eq_one_of_isUnit (hV : IsUnit V) : |V.det| = 1 :=
  Int.isUnit_iff_abs_eq.1 ((Matrix.isUnit_iff_isUnit_det V).1 hV)

/-- **Minor estimate** (crude Hadamard bound, `Matrix.det_le`): a `k × k` integer matrix with
entries at most `b` in absolute value has `|det| ≤ k! b^k`. -/
theorem abs_det_le_of_abs_le {M : Matrix (Fin k) (Fin k) ℤ} {b : ℤ}
    (hM : ∀ i j, |M i j| ≤ b) : |M.det| ≤ k ! * b ^ k := by
  have h := Matrix.det_le (A := M) (abv := AbsoluteValue.abs) (x := b) hM
  simpa only [AbsoluteValue.abs_apply, Fintype.card_fin, nsmul_eq_mul] using h

/-- **Cramer's rule**: the entries of `adj(M) B` are the determinants of `M` with one column
replaced by a column of `B`. -/
theorem adjugate_mul_apply_eq_det (M : Matrix (Fin k) (Fin k) ℤ) (B : Matrix (Fin k) (Fin N) ℤ)
    (t : Fin k) (j : Fin N) : (M.adjugate * B) t j = (M.updateCol t fun s => B s j).det := by
  rw [← Matrix.cramer_apply, Matrix.cramer_eq_adjugate_mulVec]
  rfl

/-- The pivot block `H_J` of a Hermite normal form is upper triangular. -/
theorem IsHermiteAt.isUpperTriangular (hH : IsHermiteAt H piv) :
    (H.submatrix id piv).IsUpperTriangular := by
  intro i l hli
  exact hH.eq_zero i (piv l) (hH.strictMono hli)

/-- The determinant of the pivot block is the product of the pivots. -/
theorem IsHermiteAt.det_submatrix (hH : IsHermiteAt H piv) :
    (H.submatrix id piv).det = ∏ i, H i (piv i) := by
  rw [Matrix.det_of_isUpperTriangular hH.isUpperTriangular]
  rfl

/-- The product of the pivots is positive. -/
theorem IsHermiteAt.prod_pivot_pos (hH : IsHermiteAt H piv) : 0 < ∏ i, H i (piv i) :=
  Finset.prod_pos fun i _ => hH.pos i

/-- **Pivot product** (Lemma 1): for a Hermite normal form `H = V B` with `V` unimodular, the
product of the pivots is `|det B_J|`, the absolute value of the `k × k` minor of `B` on the pivot
columns. -/
theorem IsHermiteAt.prod_pivot_eq_abs_det (hH : IsHermiteAt H piv) (hV : IsUnit V)
    (hHV : H = V * B) : ∏ i, H i (piv i) = |(B.submatrix id piv).det| := by
  have h₁ : (H.submatrix id piv).det = V.det * (B.submatrix id piv).det := by
    rw [hHV, submatrix_mul_cols, Matrix.det_mul]
  rw [hH.det_submatrix] at h₁
  rw [← abs_of_pos hH.prod_pivot_pos, h₁, abs_mul, abs_det_eq_one_of_isUnit hV, one_mul]

/-- The pivot minor `det B_J` is nonzero. -/
theorem IsHermiteAt.det_submatrix_ne_zero (hH : IsHermiteAt H piv) (hV : IsUnit V)
    (hHV : H = V * B) : (B.submatrix id piv).det ≠ 0 := by
  intro h
  have h₁ := hH.prod_pivot_eq_abs_det hV hHV
  rw [h, abs_zero] at h₁
  exact hH.prod_pivot_pos.ne' h₁

/-- **Pivot bound** (Lemma 1): each pivot is at most `|det B_J|`. -/
theorem IsHermiteAt.pivot_le_abs_det (hH : IsHermiteAt H piv) (hV : IsUnit V)
    (hHV : H = V * B) (i : Fin k) : H i (piv i) ≤ |(B.submatrix id piv).det| := by
  rw [← hH.prod_pivot_eq_abs_det hV hHV]
  exact Int.le_of_dvd hH.prod_pivot_pos (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))

/-- The entries of `H` in the pivot columns are at most `|det B_J|` in absolute value: zero below
the pivot, the pivot itself, and reduced entries above it. -/
theorem IsHermiteAt.abs_le_abs_det (hH : IsHermiteAt H piv) (hV : IsUnit V)
    (hHV : H = V * B) (i l : Fin k) : |H i (piv l)| ≤ |(B.submatrix id piv).det| := by
  rcases lt_trichotomy l i with hli | rfl | hil
  · rw [hH.eq_zero i (piv l) (hH.strictMono hli), abs_zero]
    exact abs_nonneg _
  · rw [abs_of_pos (hH.pos l)]
    exact hH.pivot_le_abs_det hV hHV l
  · obtain ⟨h₀, hlt⟩ := hH.reduced l i hil
    rw [abs_of_nonneg h₀]
    exact hlt.le.trans (hH.pivot_le_abs_det hV hHV l)

/-- `det(B_J) V = H_J adj(B_J)`, from `V B_J = H_J`. -/
theorem det_smul_eq_mul_adjugate (hHV : H = V * B) :
    (B.submatrix id piv).det • V = H.submatrix id piv * (B.submatrix id piv).adjugate := by
  rw [hHV, submatrix_mul_cols, Matrix.mul_assoc, Matrix.mul_adjugate, Matrix.mul_smul,
    Matrix.mul_one]

/-- `det(B_J) H = H_J (adj(B_J) B)`. -/
theorem det_smul_eq_mul_adjugate_mul (hHV : H = V * B) :
    (B.submatrix id piv).det • H =
      H.submatrix id piv * ((B.submatrix id piv).adjugate * B) := by
  rw [← Matrix.mul_assoc, ← det_smul_eq_mul_adjugate hHV, Matrix.smul_mul, hHV]

/-- Cancellation: if `d x = Σₜ aₜ cₜ` with `d ≠ 0` and every `|aₜ| ≤ |d|`, then
`|x| ≤ Σₜ |cₜ|`. -/
theorem abs_le_sum_abs_of_mul_eq {d x : ℤ} {a c : Fin k → ℤ} (hd : d ≠ 0)
    (h : d * x = ∑ t, a t * c t) (ha : ∀ t, |a t| ≤ |d|) : |x| ≤ ∑ t, |c t| := by
  have h₁ : |d| * |x| ≤ |d| * ∑ t, |c t| := by
    rw [← abs_mul, h, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (ha t) (abs_nonneg _)
  exact le_of_mul_le_mul_left h₁ (abs_pos.2 hd)

/-- **Multiplier entries** (Cramer's rule): `|V i l| ≤ Σₜ |adj(B_J) t l|`. -/
theorem IsHermiteAt.abs_mult_le_sum (hH : IsHermiteAt H piv) (hV : IsUnit V)
    (hHV : H = V * B) (i l : Fin k) :
    |V i l| ≤ ∑ t, |(B.submatrix id piv).adjugate t l| := by
  have h := congrFun (congrFun (det_smul_eq_mul_adjugate (piv := piv) hHV) i) l
  rw [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply] at h
  exact abs_le_sum_abs_of_mul_eq (hH.det_submatrix_ne_zero hV hHV) h
    fun t => hH.abs_le_abs_det hV hHV i t

/-- **Hermite entries** (Cramer's rule): `|H i j| ≤ Σₜ |(adj(B_J) B) t j|`. -/
theorem IsHermiteAt.abs_le_sum (hH : IsHermiteAt H piv) (hV : IsUnit V)
    (hHV : H = V * B) (i : Fin k) (j : Fin N) :
    |H i j| ≤ ∑ t, |((B.submatrix id piv).adjugate * B) t j| := by
  have h := congrFun (congrFun (det_smul_eq_mul_adjugate_mul (piv := piv) hHV) i) j
  rw [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply] at h
  exact abs_le_sum_abs_of_mul_eq (hH.det_submatrix_ne_zero hV hHV) h
    fun t => hH.abs_le_abs_det hV hHV i t

/-- A sum of `k` terms, each at most `k! b^k`. -/
theorem sum_le_mul_factorial_mul_pow {f : Fin k → ℤ} {b : ℤ}
    (hf : ∀ t, f t ≤ k ! * b ^ k) : ∑ t, f t ≤ k * k ! * b ^ k := by
  calc ∑ t, f t ≤ ∑ _t : Fin k, (k ! * b ^ k : ℤ) := Finset.sum_le_sum fun t _ => hf t
    _ = k * k ! * b ^ k := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]

/-- **Hermite heights** (Lemma 1): if the entries of `B` are at most `b` in absolute value, those
of its Hermite normal form `H = V B` are at most `k · k! · b^k`. -/
theorem IsHermiteAt.abs_le (hH : IsHermiteAt H piv) (hV : IsUnit V) (hHV : H = V * B)
    {b : ℤ} (hB : ∀ i j, |B i j| ≤ b) (i : Fin k) (j : Fin N) :
    |H i j| ≤ k * k ! * b ^ k := by
  refine (hH.abs_le_sum hV hHV i j).trans (sum_le_mul_factorial_mul_pow fun t => ?_)
  rw [adjugate_mul_apply_eq_det]
  refine abs_det_le_of_abs_le fun s s' => ?_
  rw [Matrix.updateCol_apply]
  split_ifs
  · exact hB s j
  · exact hB s (piv s')

/-- If `H = V B` is a Hermite normal form with `k ≥ 1` rows, any bound `b` on the entries of `B`
is at least `1` (the pivot minor is nonzero). -/
theorem IsHermiteAt.one_le_of_abs_le (hH : IsHermiteAt H piv) (hV : IsUnit V) (hHV : H = V * B)
    {b : ℤ} (hB : ∀ i j, |B i j| ≤ b) (i : Fin k) : 1 ≤ b := by
  have hb₀ : 0 ≤ b := (abs_nonneg _).trans (hB i (piv i))
  by_contra hb₁
  have hb : b = 0 := by omega
  have h := abs_det_le_of_abs_le (M := B.submatrix id piv) (b := b) fun s s' => hB s (piv s')
  rw [hb, zero_pow (Fin.pos i).ne', mul_zero] at h
  exact hH.det_submatrix_ne_zero hV hHV (abs_nonpos_iff.1 h)

/-- **Multiplier heights** (Lemma 1): if the entries of `B` are at most `b` in absolute value, the
unimodular `V` with `H = V B` has `|V i l| ≤ k · k! · b^k`. -/
theorem IsHermiteAt.abs_mult_le (hH : IsHermiteAt H piv) (hV : IsUnit V) (hHV : H = V * B)
    {b : ℤ} (hB : ∀ i j, |B i j| ≤ b) (i l : Fin k) : |V i l| ≤ k * k ! * b ^ k := by
  have hb := hH.one_le_of_abs_le hV hHV hB i
  refine (hH.abs_mult_le_sum hV hHV i l).trans (sum_le_mul_factorial_mul_pow fun t => ?_)
  rw [Matrix.adjugate_apply]
  refine abs_det_le_of_abs_le fun s s' => ?_
  rw [Matrix.updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]
    split_ifs
    · rw [abs_one]
      exact hb
    · rw [abs_zero]
      omega
  · exact hB s (piv s')

/-- **Pivot heights** (Lemma 1): each pivot is at most `|det B_J| ≤ k! b^k`. -/
theorem IsHermiteAt.pivot_le (hH : IsHermiteAt H piv) (hV : IsUnit V) (hHV : H = V * B)
    {b : ℤ} (hB : ∀ i j, |B i j| ≤ b) (i : Fin k) : H i (piv i) ≤ k ! * b ^ k :=
  (hH.pivot_le_abs_det hV hHV i).trans (abs_det_le_of_abs_le fun s s' => hB s (piv s'))

/-- `|H i j| ≤ (k b)^k`: the cleaner form of `IsHermiteAt.abs_le`, by `k · k! ≤ k^k`. -/
theorem IsHermiteAt.abs_le_pow (hH : IsHermiteAt H piv) (hV : IsUnit V) (hHV : H = V * B)
    {b : ℤ} (hB : ∀ i j, |B i j| ≤ b) (i : Fin k) (j : Fin N) : |H i j| ≤ (k * b) ^ k := by
  have hb₀ : 0 ≤ b := (abs_nonneg _).trans (hB i (piv i))
  refine (hH.abs_le hV hHV hB i j).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast mul_factorial_le_pow k) (pow_nonneg hb₀ k)

/-- `|V i l| ≤ (k b)^k`: the cleaner form of `IsHermiteAt.abs_mult_le`. -/
theorem IsHermiteAt.abs_mult_le_pow (hH : IsHermiteAt H piv) (hV : IsUnit V) (hHV : H = V * B)
    {b : ℤ} (hB : ∀ i j, |B i j| ≤ b) (i l : Fin k) : |V i l| ≤ (k * b) ^ k := by
  have hb₀ : 0 ≤ b := (abs_nonneg _).trans (hB i (piv i))
  refine (hH.abs_mult_le hV hHV hB i l).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast mul_factorial_le_pow k) (pow_nonneg hb₀ k)

end Heights

/-! ### The augmented matrix `[A | I]` -/

section Augment

/-- The augmented matrix `[A | I_k]`: the columns of `A`, then those of the identity. -/
def augmentId (A : Matrix (Fin k) (Fin m) ℤ) : Matrix (Fin k) (Fin (m + k)) ℤ :=
  Matrix.of fun i => Fin.append (A i) ((1 : Matrix (Fin k) (Fin k) ℤ) i)

/-- The `A`-columns of `[A | I]`. -/
@[simp]
theorem augmentId_castAdd (A : Matrix (Fin k) (Fin m) ℤ) (i : Fin k) (j : Fin m) :
    augmentId A i (Fin.castAdd k j) = A i j := by
  rw [augmentId, Matrix.of_apply, Fin.append_left]

/-- The identity columns of `[A | I]`. -/
@[simp]
theorem augmentId_natAdd (A : Matrix (Fin k) (Fin m) ℤ) (i l : Fin k) :
    augmentId A i (Fin.natAdd m l) = (1 : Matrix (Fin k) (Fin k) ℤ) i l := by
  rw [augmentId, Matrix.of_apply, Fin.append_right]

/-- **The rows of `[A | I]` are linearly independent**, since their identity parts are. -/
theorem linearIndependent_augmentId (A : Matrix (Fin k) (Fin m) ℤ) :
    LinearIndependent ℤ (augmentId A) := by
  refine LinearIndependent.of_comp (LinearMap.funLeft ℤ ℤ (Fin.natAdd m)) ?_
  have h : (LinearMap.funLeft ℤ ℤ (Fin.natAdd m) ∘ augmentId A : Fin k → Fin k → ℤ) =
      (1 : Matrix (Fin k) (Fin k) ℤ).row := by
    funext i l
    exact augmentId_natAdd A i l
  rw [h]
  exact Matrix.linearIndependent_rows_of_isUnit isUnit_one

/-- Products with `[A | I]`, `A`-columns: `(V [A | I]) i j = (V A) i j`. -/
theorem mul_augmentId_castAdd (V : Matrix (Fin k) (Fin k) ℤ) (A : Matrix (Fin k) (Fin m) ℤ)
    (i : Fin k) (j : Fin m) : (V * augmentId A) i (Fin.castAdd k j) = (V * A) i j := by
  simp only [Matrix.mul_apply, augmentId_castAdd]

/-- Products with `[A | I]`, identity columns: `(V [A | I]) i (m + l) = V i l`. -/
theorem mul_augmentId_natAdd (V : Matrix (Fin k) (Fin k) ℤ) (A : Matrix (Fin k) (Fin m) ℤ)
    (i l : Fin k) : (V * augmentId A) i (Fin.natAdd m l) = V i l := by
  calc (V * augmentId A) i (Fin.natAdd m l) = (V * (1 : Matrix (Fin k) (Fin k) ℤ)) i l := by
        simp only [Matrix.mul_apply, augmentId_natAdd]
    _ = V i l := by rw [Matrix.mul_one]

/-- The entries of `[A | I]` are at most `max a 1` in absolute value when those of `A` are at
most `a`. -/
theorem abs_augmentId_le {A : Matrix (Fin k) (Fin m) ℤ} {a : ℤ} (ha : ∀ i j, |A i j| ≤ a)
    (i : Fin k) (j : Fin (m + k)) : |augmentId A i j| ≤ max a 1 := by
  induction j using Fin.addCases with
  | left j =>
    rw [augmentId_castAdd]
    exact (ha i j).trans (le_max_left _ _)
  | right l =>
    rw [augmentId_natAdd, Matrix.one_apply]
    split_ifs
    · rw [abs_one]
      exact le_max_right _ _
    · rw [abs_zero]
      exact zero_le_one.trans (le_max_right _ _)

/-- In a Hermite normal form with `m + k` columns, a row has a nonzero entry among the first `m`
columns exactly when its pivot is one of them. -/
theorem exists_castAdd_ne_zero_iff {H : Matrix (Fin k) (Fin (m + k)) ℤ}
    {piv : Fin k → Fin (m + k)} (hH : IsHermiteAt H piv) (i : Fin k) :
    (∃ j : Fin m, H i (Fin.castAdd k j) ≠ 0) ↔ (piv i : ℕ) < m := by
  constructor
  · rintro ⟨j, hj⟩
    by_contra hlt
    refine hj (hH.eq_zero i _ ?_)
    rw [Fin.lt_def, Fin.val_castAdd]
    have := j.isLt
    omega
  · intro hlt
    refine ⟨⟨piv i, hlt⟩, ?_⟩
    rw [show Fin.castAdd k (⟨piv i, hlt⟩ : Fin m) = piv i from Fin.ext rfl]
    exact (hH.pos i).ne'

end Augment

/-! ### The multiplier interface -/

namespace HNFOracle

variable (O : HNFOracle)

/-- **The multiplier** for `A`: the identity-column block of the Hermite normal form
`O.run [A | I]`. -/
def hermiteMult (A : Matrix (Fin k) (Fin m) ℤ) : Matrix (Fin k) (Fin k) ℤ :=
  Matrix.of fun i l => O.run (augmentId A) i (Fin.natAdd m l)

/-- **The rank** of `A`: the number of rows of `O.run [A | I]` with a nonzero entry among the
`A`-columns. -/
def hermiteRank (A : Matrix (Fin k) (Fin m) ℤ) : ℕ :=
  (Finset.univ.filter fun i : Fin k =>
    ∃ j : Fin m, O.run (augmentId A) i (Fin.castAdd k j) ≠ 0).card

/-- The specification of `O` at `[A | I]`, with the pivot map made explicit. -/
theorem spec_augmentId (A : Matrix (Fin k) (Fin m) ℤ) :
    (∃ piv, IsHermiteAt (O.run (augmentId A)) piv) ∧
      ∃ V : Matrix (Fin k) (Fin k) ℤ, IsUnit V ∧ O.run (augmentId A) = V * augmentId A := by
  obtain ⟨h₁, h₂⟩ := O.spec _ (linearIndependent_augmentId A)
  exact ⟨isHermite_iff_exists_isHermiteAt.1 h₁, h₂⟩

/-- The multiplier is the unimodular `V` of the specification: `O.run [A | I] = [V A | V]`. -/
theorem hermiteMult_eq {A : Matrix (Fin k) (Fin m) ℤ} {V : Matrix (Fin k) (Fin k) ℤ}
    (hV : O.run (augmentId A) = V * augmentId A) : O.hermiteMult A = V := by
  ext i l
  rw [hermiteMult, Matrix.of_apply, hV, mul_augmentId_natAdd]

/-- **The normal form of `[A | I]` is `[U A | U]`**: `O.run [A | I] = U [A | I]` for the
multiplier `U`. -/
theorem run_augmentId (A : Matrix (Fin k) (Fin m) ℤ) :
    O.run (augmentId A) = O.hermiteMult A * augmentId A := by
  obtain ⟨-, V, -, hV⟩ := O.spec_augmentId A
  rw [O.hermiteMult_eq hV]
  exact hV

/-- The multiplier is unimodular. -/
theorem isUnit_hermiteMult (A : Matrix (Fin k) (Fin m) ℤ) : IsUnit (O.hermiteMult A) := by
  obtain ⟨-, V, hVu, hV⟩ := O.spec_augmentId A
  rw [O.hermiteMult_eq hV]
  exact hVu

/-- `U A` is the `A`-column block of `O.run [A | I]`. -/
theorem hermiteMult_mul_apply (A : Matrix (Fin k) (Fin m) ℤ) (i : Fin k) (j : Fin m) :
    (O.hermiteMult A * A) i j = O.run (augmentId A) i (Fin.castAdd k j) := by
  obtain ⟨-, V, -, hV⟩ := O.spec_augmentId A
  rw [O.hermiteMult_eq hV, hV, mul_augmentId_castAdd]

/-- The rank is at most the number of rows. -/
theorem hermiteRank_le (A : Matrix (Fin k) (Fin m) ℤ) : O.hermiteRank A ≤ k := by
  calc O.hermiteRank A ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_filter_le _ _
    _ = k := by rw [Finset.card_univ, Fintype.card_fin]

/-- The rows of `O.run [A | I]` with pivot among the `A`-columns are exactly the first
`hermiteRank A` (the pivots strictly increase). -/
theorem lt_hermiteRank_iff {A : Matrix (Fin k) (Fin m) ℤ} {piv : Fin k → Fin (m + k)}
    (hH : IsHermiteAt (O.run (augmentId A)) piv) (i : Fin k) :
    (i : ℕ) < O.hermiteRank A ↔ (piv i : ℕ) < m := by
  have key : ∀ i' : Fin k, i' ∈ Finset.univ.filter (fun i : Fin k => ∃ j : Fin m,
      O.run (augmentId A) i (Fin.castAdd k j) ≠ 0) ↔ (piv i' : ℕ) < m := fun i' => by
    rw [Finset.mem_filter, exists_castAdd_ne_zero_iff hH]
    exact and_iff_right (Finset.mem_univ _)
  rw [hermiteRank, ← mem_iff_lt_card_of_downClosed, key]
  intro i₁ hi₁ i₂ hle
  rw [key] at hi₁ ⊢
  exact lt_of_le_of_lt (Fin.le_def.1 (hH.strictMono.monotone hle)) hi₁

/-- The rows of `U A` from the rank on vanish. -/
theorem hermiteMult_mul_eq_zero (A : Matrix (Fin k) (Fin m) ℤ) (i : Fin k)
    (hi : O.hermiteRank A ≤ i) : (O.hermiteMult A * A) i = 0 := by
  obtain ⟨⟨piv, hH⟩, -⟩ := O.spec_augmentId A
  have hpiv : ¬ (piv i : ℕ) < m := fun h =>
    absurd ((O.lt_hermiteRank_iff hH i).2 h) (not_lt.2 hi)
  funext j
  rw [hermiteMult_mul_apply, Pi.zero_apply]
  by_contra hne
  exact hpiv ((exists_castAdd_ne_zero_iff hH i).1 ⟨j, hne⟩)

/-- The first `hermiteRank A` rows of `U A` are linearly independent: they are in echelon form,
with pivots among the `A`-columns. -/
theorem linearIndependent_hermiteMult_mul (A : Matrix (Fin k) (Fin m) ℤ) :
    LinearIndependent ℤ fun i : Fin (O.hermiteRank A) =>
      (O.hermiteMult A * A) (Fin.castLE (O.hermiteRank_le A) i) := by
  obtain ⟨⟨piv, hH⟩, -⟩ := O.spec_augmentId A
  have hlt : ∀ i : Fin (O.hermiteRank A), (piv (Fin.castLE (O.hermiteRank_le A) i) : ℕ) < m :=
    fun i => (O.lt_hermiteRank_iff hH _).1 i.isLt
  refine linearIndependent_of_echelon _
    (fun i => ⟨piv (Fin.castLE (O.hermiteRank_le A) i), hlt i⟩) ?_ ?_ ?_
  · intro i i' hii'
    have h : piv (Fin.castLE (O.hermiteRank_le A) i) <
        piv (Fin.castLE (O.hermiteRank_le A) i') :=
      hH.strictMono (Fin.lt_def.2 (Fin.lt_def.1 hii'))
    exact Fin.lt_def.2 (Fin.lt_def.1 h)
  · intro i j hj
    rw [hermiteMult_mul_apply]
    exact hH.eq_zero _ _ (Fin.lt_def.2 (Fin.lt_def.1 hj))
  · intro i
    rw [hermiteMult_mul_apply,
      show Fin.castAdd k (⟨_, hlt i⟩ : Fin m) = piv (Fin.castLE (O.hermiteRank_le A) i) from
        Fin.ext rfl]
    exact (hH.pos _).ne'

/-- **The multiplier interface from [KB79]** (Lemma 1): `A ↦ (U, r)` with `U` the identity block
of the Hermite normal form `O.run [A | I] = [U A | U]` and `r` the number of its rows with nonzero
`A`-part. -/
def toHermiteOracle : HermiteOracle where
  run A := (O.hermiteMult A, O.hermiteRank A)
  isUnit A := O.isUnit_hermiteMult A
  rank_le A := O.hermiteRank_le A
  zero_row A i hi := O.hermiteMult_mul_eq_zero A i hi
  linearIndependent A := O.linearIndependent_hermiteMult_mul A

/-- The output of `toHermiteOracle`. -/
@[simp]
theorem toHermiteOracle_run (A : Matrix (Fin k) (Fin m) ℤ) :
    O.toHermiteOracle.run A = (O.hermiteMult A, O.hermiteRank A) :=
  rfl

end HNFOracle

/-! ### Heights of the oracle outputs -/

/-- A left factor of a matrix with linearly independent rows is unique. -/
theorem eq_of_mul_eq_mul_of_linearIndependent {k' : ℕ} {B : Matrix (Fin k) (Fin N) ℤ}
    (hB : LinearIndependent ℤ B) {V V' : Matrix (Fin k') (Fin k) ℤ} (h : V * B = V' * B) :
    V = V' := by
  have hinj : Function.Injective B.vecMul := Matrix.vecMul_injective_iff.2 hB
  ext i l
  have hi : V i = V' i := hinj (funext fun j => congrFun (congrFun h i) j)
  exact congrFun hi l

namespace HNFOracle

variable (O : HNFOracle)

/-- The specification of `O` with the pivot map made explicit. -/
theorem exists_isHermiteAt {B : Matrix (Fin k) (Fin N) ℤ} (hB : LinearIndependent ℤ B) :
    ∃ piv V, IsHermiteAt (O.run B) piv ∧ IsUnit V ∧ O.run B = V * B := by
  obtain ⟨h₁, V, hV, hHV⟩ := O.spec B hB
  obtain ⟨piv, hH⟩ := isHermite_iff_exists_isHermiteAt.1 h₁
  exact ⟨piv, V, hH, hV, hHV⟩

/-- **Pivot product of the normal form** (Lemma 1): the pivots of `O.run B` multiply to the
absolute value of the minor of `B` on the pivot columns, which is at most `k! b^k` when the
entries of `B` are at most `b` in absolute value. -/
theorem exists_prod_pivot_eq {B : Matrix (Fin k) (Fin N) ℤ} (hB : LinearIndependent ℤ B)
    {b : ℤ} (hb : ∀ i j, |B i j| ≤ b) :
    ∃ piv, IsHermiteAt (O.run B) piv ∧ ∏ i, O.run B i (piv i) = |(B.submatrix id piv).det| ∧
      |(B.submatrix id piv).det| ≤ k ! * b ^ k := by
  obtain ⟨piv, V, hH, hV, hHV⟩ := O.exists_isHermiteAt hB
  exact ⟨piv, hH, hH.prod_pivot_eq_abs_det hV hHV,
    abs_det_le_of_abs_le fun s s' => hb s (piv s')⟩

/-- **Heights of the normal form** (Lemma 1): if the entries of `B` are at most `b` in absolute
value, those of `O.run B` are at most `k · k! · b^k`. -/
theorem abs_run_le {B : Matrix (Fin k) (Fin N) ℤ} (hB : LinearIndependent ℤ B) {b : ℤ}
    (hb : ∀ i j, |B i j| ≤ b) (i : Fin k) (j : Fin N) : |O.run B i j| ≤ k * k ! * b ^ k := by
  obtain ⟨piv, V, hH, hV, hHV⟩ := O.exists_isHermiteAt hB
  exact hH.abs_le hV hHV hb i j

/-- **Heights of the normal form**, power form: `|O.run B i j| ≤ (k b)^k`. -/
theorem abs_run_le_pow {B : Matrix (Fin k) (Fin N) ℤ} (hB : LinearIndependent ℤ B) {b : ℤ}
    (hb : ∀ i j, |B i j| ≤ b) (i : Fin k) (j : Fin N) : |O.run B i j| ≤ (k * b) ^ k := by
  obtain ⟨piv, V, hH, hV, hHV⟩ := O.exists_isHermiteAt hB
  exact hH.abs_le_pow hV hHV hb i j

/-- **Heights of the transformation** (Lemma 1): if the entries of `B` are at most `b` in absolute
value, the (unique) `V` with `O.run B = V B` has entries at most `k · k! · b^k`. -/
theorem abs_mult_le {B : Matrix (Fin k) (Fin N) ℤ} (hB : LinearIndependent ℤ B) {b : ℤ}
    (hb : ∀ i j, |B i j| ≤ b) {V' : Matrix (Fin k) (Fin k) ℤ} (hV' : O.run B = V' * B)
    (i l : Fin k) : |V' i l| ≤ k * k ! * b ^ k := by
  obtain ⟨piv, V, hH, hV, hHV⟩ := O.exists_isHermiteAt hB
  obtain rfl : V' = V := eq_of_mul_eq_mul_of_linearIndependent hB (hV'.symm.trans hHV)
  exact hH.abs_mult_le hV hHV hb i l

/-- **Heights of the multiplier interface** (Lemma 1): if the entries of `A` are at most `a` in
absolute value, those of the multiplier `U` are at most `k · k! · max(a, 1)^k`. -/
theorem abs_hermiteMult_le (A : Matrix (Fin k) (Fin m) ℤ) {a : ℤ} (ha : ∀ i j, |A i j| ≤ a)
    (i l : Fin k) : |O.hermiteMult A i l| ≤ k * k ! * max a 1 ^ k :=
  O.abs_run_le (linearIndependent_augmentId A) (abs_augmentId_le ha) i _

/-- **Heights of the multiplier interface** (Lemma 1): if the entries of `A` are at most `a` in
absolute value, those of the echelon form `U A` are at most `k · k! · max(a, 1)^k`. -/
theorem abs_hermiteMult_mul_le (A : Matrix (Fin k) (Fin m) ℤ) {a : ℤ}
    (ha : ∀ i j, |A i j| ≤ a) (i : Fin k) (j : Fin m) :
    |(O.hermiteMult A * A) i j| ≤ k * k ! * max a 1 ^ k := by
  rw [O.hermiteMult_mul_apply]
  exact O.abs_run_le (linearIndependent_augmentId A) (abs_augmentId_le ha) i _

/-- **Heights of the multiplier interface**, power form: `|U i l| ≤ (k max(a, 1))^k`. -/
theorem abs_hermiteMult_le_pow (A : Matrix (Fin k) (Fin m) ℤ) {a : ℤ}
    (ha : ∀ i j, |A i j| ≤ a) (i l : Fin k) : |O.hermiteMult A i l| ≤ (k * max a 1) ^ k :=
  O.abs_run_le_pow (linearIndependent_augmentId A) (abs_augmentId_le ha) i _

/-- **Heights of the multiplier interface**, power form: `|(U A) i j| ≤ (k max(a, 1))^k`. -/
theorem abs_hermiteMult_mul_le_pow (A : Matrix (Fin k) (Fin m) ℤ) {a : ℤ}
    (ha : ∀ i j, |A i j| ≤ a) (i : Fin k) (j : Fin m) :
    |(O.hermiteMult A * A) i j| ≤ (k * max a 1) ^ k := by
  rw [O.hermiteMult_mul_apply]
  exact O.abs_run_le_pow (linearIndependent_augmentId A) (abs_augmentId_le ha) i _

/-- **Heights of `toHermiteOracle`** (Lemma 1), stated on the interface: the multiplier `U` and
the echelon form `U A` of `O.toHermiteOracle.run A = (U, r)` have entries at most
`k · k! · max(a, 1)^k` in absolute value when those of `A` are at most `a`. -/
theorem abs_toHermiteOracle_le (A : Matrix (Fin k) (Fin m) ℤ) {a : ℤ}
    (ha : ∀ i j, |A i j| ≤ a) :
    (∀ i l, |(O.toHermiteOracle.run A).1 i l| ≤ k * k ! * max a 1 ^ k) ∧
      ∀ i j, |((O.toHermiteOracle.run A).1 * A) i j| ≤ k * k ! * max a 1 ^ k :=
  ⟨O.abs_hermiteMult_le A ha, O.abs_hermiteMult_mul_le A ha⟩

end HNFOracle

end SingleExponentialLIP.Algorithm
