import SingleExponentialLIP.Cost.Heights

/-!
# Heights of symmetric Gaussian elimination, intermediate values included

The proof of Theorem 2 of the paper realizes a rational Gram matrix `Q_K = Uᵀ D U` by an integer
basis (`Algorithm/GramRealize.lean`: `ldl`, `gramRealize`), and Theorem 3 charges every arithmetic
operation by the heights (§2.1) of its operands. `Cost/Heights.lean` bounds the *outputs* `U`, `D`
of `ldl` (ratios of minors of `Q`, `ldl_fst_eq_div`, `ldl_snd_eq_div`) and the outputs `s`, `N`,
`M` of `gramRealize`. This module bounds *every intermediate value* of the elimination as the
Level-F function `ldl` computes it, which the word-RAM cost proof needs
(`WordRAM/LinAlg/GramRealize.lean`).

## The elimination on `ℕ`-indexed matrices

`ldl Q` recurses on the Schur complement `schurStep Q` (entries
`Q (i+1) (j+1) - Q 0 (i+1) * Q 0 (j+1) / Q 0 0`), so the `k`-th recursive call receives the
`k`-fold Schur complement. To speak about all of them at once, matrices are extended by zero to
`ℕ × ℕ` (`Algorithm.natMat`), one elimination step is `Algorithm.schurNat`, and `k` steps are
`Algorithm.schurIter k = schurNat^[k]`:

* `natMat_schurStep`: `natMat (schurStep Q) = schurNat (natMat Q)`, so the argument of the `k`-th
  recursive call of `ldl Q` is `schurIter k (natMat Q)` restricted to `[0, r - k)²`;
* `ldl_snd_eq_schurIter`: `D i = schurIter i (natMat Q) 0 0`, and `ldl_fst_eq_schurIter`:
  `U i j = schurIter i (natMat Q) 0 (j - i) / schurIter i (natMat Q) 0 0` for `i < j`;
* `schurIter_eq_zero`: `schurIter k (natMat Q)` vanishes outside `[0, r - k)²`.

## Sylvester's identity: the intermediate values are ratios of minors

* `mul_det_schurNat` (one step, the Schur determinant formula): for `A 0 0 ≠ 0` and `A` symmetric
  in its first row and column, `A 0 0 · det (schurNat A)[f, g] = det A[(0, f + 1), (0, g + 1)]`.
* `prod_mul_det_schurIter` (`k` steps): for symmetric `A` with nonzero pivots,
  `(Π_{l<k} schurIter l A 0 0) · det (schurIter k A)[f, g] = det A[schurIdx k f, schurIdx k g]`,
  where `schurIdx k f` lists `0, …, k - 1` followed by `k + f`.
* For positive definite `Q` (`schurIter_natMat_eq_div`, `schurIter_natMat_eq_intDiv`):
  `schurIter k (natMat Q) i j = det Q[(0..k-1, k+i), (0..k-1, k+j)] / det Q[0..k-1, 0..k-1]`,
  also on the cleared integer matrix `famRows Q`.

## Heights

If the entries of the positive definite `Q : Matrix (Fin r) (Fin r) ℚ` have height at most `H`,
with `h = r² + r (r² + 1) H + 2 ≤ 3 r³ (H + 1)` (the bound of `ht_ldl_fst_le`):

* `ht_schurIter_le`: every entry of every Schur complement, `ht (schurIter k (natMat Q) i j) ≤ h`;
* `ht_schurIter_pivotRow_le`: the first-row quotients `S 0 (j+1) / S 0 0` (the entries of `U`),
  `≤ h`;
* `ht_schurIter_mul_le`, `ht_schurIter_mul_div_le`: the products `S 0 (i+1) · S 0 (j+1)` and the
  quotients `S 0 (i+1) · S 0 (j+1) / S 0 0` that `schurStep` forms, `≤ 2 h` and `≤ 3 h`;
* `ht_schurIter_pivotRow_mul_le`: the products `(S 0 (i+1) / S 0 0) · S 0 (j+1)` (the order of
  the word-RAM program), `≤ 2 h`;
* the `_poly` forms with `3 r³ (H + 1)`, `6 r³ (H + 1)` and `9 r³ (H + 1)`.

Lean's `ℚ` is normalized after every operation, so there are no unreduced fractions: every value
the Level-F elimination computes is one of the above (an entry of a Schur complement, a first-row
quotient, a product of two first-row entries, or such a product over the pivot), and all are
controlled by minors of `Q`. The outputs of `gramRealize` are bounded in `Cost/Heights.lean`
(`ht_gramRealize_s_le_poly`: `8 r⁵ (H + 1)`, `gramRealize_N_le_poly`: `12 r⁴ (H + 1)`,
`ht_gramRealize_M_le_poly`: `9 r⁵ (H + 1)`); `ht_gramRealize_outputs_le_poly` restates them
together, and `ht_sqrtList_le` bounds the entries `2^k / q` of `sqrtList d`.
-/

namespace SingleExponentialLIP

open Matrix

namespace Algorithm

/-! ### Symmetric elimination on `ℕ`-indexed matrices -/

section NatElim

/-- The extension by zero of a square matrix to `ℕ × ℕ`. -/
def natMat {r : ℕ} (Q : Matrix (Fin r) (Fin r) ℚ) (i j : ℕ) : ℚ :=
  if h : i < r ∧ j < r then Q ⟨i, h.1⟩ ⟨j, h.2⟩ else 0

/-- One step of symmetric elimination on an `ℕ`-indexed matrix:
`A (i + 1) (j + 1) - A 0 (i + 1) * A 0 (j + 1) / A 0 0`. -/
def schurNat (A : ℕ → ℕ → ℚ) (i j : ℕ) : ℚ :=
  A (i + 1) (j + 1) - A 0 (i + 1) * A 0 (j + 1) / A 0 0

/-- `k` steps of symmetric elimination. -/
def schurIter (k : ℕ) (A : ℕ → ℕ → ℚ) : ℕ → ℕ → ℚ :=
  schurNat^[k] A

/-- No steps. -/
@[simp]
theorem schurIter_zero (A : ℕ → ℕ → ℚ) : schurIter 0 A = A :=
  rfl

/-- The first step: `schurIter (k + 1) A = schurIter k (schurNat A)`. -/
theorem schurIter_succ (k : ℕ) (A : ℕ → ℕ → ℚ) :
    schurIter (k + 1) A = schurIter k (schurNat A) :=
  rfl

/-- The last step: `schurIter (k + 1) A = schurNat (schurIter k A)`. -/
theorem schurIter_succ' (k : ℕ) (A : ℕ → ℕ → ℚ) :
    schurIter (k + 1) A = schurNat (schurIter k A) :=
  Function.iterate_succ_apply' schurNat k A

variable {r : ℕ}

/-- `natMat Q` on indices of `Fin r`. -/
@[simp]
theorem natMat_fin (Q : Matrix (Fin r) (Fin r) ℚ) (i j : Fin r) : natMat Q i j = Q i j := by
  simp [natMat]

/-- `natMat Q` inside `[0, r)²`. -/
theorem natMat_of_lt (Q : Matrix (Fin r) (Fin r) ℚ) {i j : ℕ} (hi : i < r) (hj : j < r) :
    natMat Q i j = Q ⟨i, hi⟩ ⟨j, hj⟩ := by
  simp [natMat, hi, hj]

/-- `natMat Q` vanishes outside `[0, r)²`. -/
theorem natMat_eq_zero (Q : Matrix (Fin r) (Fin r) ℚ) {i j : ℕ} (h : r ≤ i ∨ r ≤ j) :
    natMat Q i j = 0 := by
  rw [natMat, dite_eq_right_iff.2 fun h' => absurd h' (by omega)]

/-- **The Schur complement, extended by zero**: `natMat (schurStep Q) = schurNat (natMat Q)`. -/
theorem natMat_schurStep (Q : Matrix (Fin (r + 1)) (Fin (r + 1)) ℚ) :
    natMat (schurStep Q) = schurNat (natMat Q) := by
  funext i j
  by_cases h : i < r ∧ j < r
  · rw [natMat_of_lt _ h.1 h.2, schurNat, natMat_of_lt Q (by omega) (by omega),
      natMat_of_lt Q (by omega) (by omega), natMat_of_lt Q (by omega) (by omega),
      natMat_of_lt Q (by omega) (by omega)]
    rfl
  · rw [natMat_eq_zero _ (by omega), schurNat]
    rcases Nat.lt_or_ge i r with hi | hi
    · have hj : r ≤ j := by omega
      rw [natMat_eq_zero Q (i := i + 1) (j := j + 1) (Or.inr (by omega)),
        natMat_eq_zero Q (i := 0) (j := j + 1) (Or.inr (by omega))]
      ring
    · rw [natMat_eq_zero Q (i := i + 1) (j := j + 1) (Or.inl (by omega)),
        natMat_eq_zero Q (i := 0) (j := i + 1) (Or.inr (by omega))]
      ring

/-- The `k`-th recursive call of `ldl` works on `schurIter k (natMat Q)`. -/
theorem schurIter_natMat_schurStep (k : ℕ) (Q : Matrix (Fin (r + 1)) (Fin (r + 1)) ℚ) :
    schurIter k (natMat (schurStep Q)) = schurIter (k + 1) (natMat Q) := by
  rw [natMat_schurStep]
  rfl

/-- **The pivots**: `(ldl Q).2 i = schurIter i (natMat Q) 0 0`. -/
theorem ldl_snd_eq_schurIter (Q : Matrix (Fin r) (Fin r) ℚ) (i : Fin r) :
    (ldl Q).2 i = schurIter i (natMat Q) 0 0 := by
  induction r with
  | zero => exact i.elim0
  | succ r ih =>
    cases i using Fin.cases with
    | zero => rw [ldl_snd_zero, Fin.val_zero, schurIter_zero, natMat_of_lt Q (by omega) (by omega)]
              rfl
    | succ i =>
      rw [ldl_snd_succ, ih, schurIter_natMat_schurStep, Fin.val_succ]

/-- **The factor above the diagonal**: for `i < j`,
`(ldl Q).1 i j = schurIter i (natMat Q) 0 (j - i) / schurIter i (natMat Q) 0 0`. -/
theorem ldl_fst_eq_schurIter (Q : Matrix (Fin r) (Fin r) ℚ) {i j : Fin r} (hij : i < j) :
    (ldl Q).1 i j = schurIter i (natMat Q) 0 (j - i) / schurIter i (natMat Q) 0 0 := by
  induction r with
  | zero => exact i.elim0
  | succ r ih =>
    cases j using Fin.cases with
    | zero => exact absurd hij (Fin.not_lt_zero i)
    | succ j =>
      cases i using Fin.cases with
      | zero =>
        rw [ldl_fst_zero_succ, Fin.val_zero, schurIter_zero, Fin.val_succ, Nat.sub_zero,
          natMat_of_lt Q (by omega) (by omega), natMat_of_lt Q (by omega) (by omega)]
        rfl
      | succ i =>
        rw [ldl_fst_succ_succ, ih _ (Fin.succ_lt_succ_iff.mp hij), schurIter_natMat_schurStep,
          Fin.val_succ, Fin.val_succ, Nat.add_sub_add_right]

/-- The entries of `U` in terms of the elimination: `0` below the diagonal, `1` on it, and the
first-row quotients of the Schur complement above it. -/
theorem ldl_fst_eq_ite (Q : Matrix (Fin r) (Fin r) ℚ) (i j : Fin r) :
    (ldl Q).1 i j = if j < i then 0 else if j = i then 1 else
      schurIter i (natMat Q) 0 (j - i) / schurIter i (natMat Q) 0 0 := by
  split_ifs with h₁ h₂
  · exact ldl_fst_eq_zero_of_lt Q h₁
  · rw [h₂]; exact ldl_fst_diag Q i
  · exact ldl_fst_eq_schurIter Q (lt_of_le_of_ne (not_lt.1 h₁) (Ne.symm h₂))

/-- One step keeps a matrix supported on `[0, s)²` supported on `[0, s - 1)²`. -/
theorem schurNat_eq_zero {A : ℕ → ℕ → ℚ} {s : ℕ} (hA : ∀ i j, s ≤ i ∨ s ≤ j → A i j = 0)
    {i j : ℕ} (h : s - 1 ≤ i ∨ s - 1 ≤ j) : schurNat A i j = 0 := by
  rw [schurNat]
  rcases h with h | h
  · rw [hA (i + 1) (j + 1) (Or.inl (by omega)), hA 0 (i + 1) (Or.inr (by omega))]
    ring
  · rw [hA (i + 1) (j + 1) (Or.inr (by omega)), hA 0 (j + 1) (Or.inr (by omega))]
    ring

/-- `k` steps keep a matrix supported on `[0, s)²` supported on `[0, s - k)²`. -/
theorem schurIter_eq_zero_of_support {A : ℕ → ℕ → ℚ} {s : ℕ}
    (hA : ∀ i j, s ≤ i ∨ s ≤ j → A i j = 0) (k : ℕ) {i j : ℕ} (h : s - k ≤ i ∨ s - k ≤ j) :
    schurIter k A i j = 0 := by
  induction k generalizing i j with
  | zero => exact hA i j h
  | succ k ih =>
    rw [schurIter_succ']
    exact schurNat_eq_zero (s := s - k) (fun a b hab => ih hab) (by omega)

/-- **Support**: `schurIter k (natMat Q)` vanishes outside `[0, r - k)²`. -/
theorem schurIter_eq_zero (Q : Matrix (Fin r) (Fin r) ℚ) (k : ℕ) {i j : ℕ}
    (h : r - k ≤ i ∨ r - k ≤ j) : schurIter k (natMat Q) i j = 0 :=
  schurIter_eq_zero_of_support (fun _ _ hab => natMat_eq_zero Q hab) k h

/-- One step keeps a symmetric matrix symmetric. -/
theorem schurNat_symm {A : ℕ → ℕ → ℚ} (hA : ∀ i j, A i j = A j i) (i j : ℕ) :
    schurNat A i j = schurNat A j i := by
  rw [schurNat, schurNat, hA (i + 1) (j + 1)]
  ring

/-- `k` steps keep a symmetric matrix symmetric. -/
theorem schurIter_symm {A : ℕ → ℕ → ℚ} (hA : ∀ i j, A i j = A j i) (k : ℕ) (i j : ℕ) :
    schurIter k A i j = schurIter k A j i := by
  induction k generalizing A with
  | zero => exact hA i j
  | succ k ih => rw [schurIter_succ]; exact ih (schurNat_symm hA)

/-- `natMat Q` is symmetric for positive definite `Q`. -/
theorem natMat_symm {Q : Matrix (Fin r) (Fin r) ℚ} (hQ : Q.PosDef) (i j : ℕ) :
    natMat Q i j = natMat Q j i := by
  by_cases h : i < r ∧ j < r
  · rw [natMat_of_lt Q h.1 h.2, natMat_of_lt Q h.2 h.1]
    exact posDef_symm hQ _ _
  · rw [natMat_eq_zero Q (by omega), natMat_eq_zero Q (by omega)]

/-- **The pivots are positive**: `0 < schurIter k (natMat Q) 0 0` for `k < r`. -/
theorem schurIter_natMat_pos {Q : Matrix (Fin r) (Fin r) ℚ} (hQ : Q.PosDef) {k : ℕ}
    (hk : k < r) : 0 < schurIter k (natMat Q) 0 0 := by
  have h := ldl_pos hQ ⟨k, hk⟩
  rwa [ldl_snd_eq_schurIter] at h

end NatElim

/-! ### Sylvester's identity -/

section Sylvester

/-- **One step of Sylvester's identity** (the Schur determinant formula): if `A 0 0 ≠ 0` and the
first column of `A` equals its first row, then for index maps `f, g : Fin t → ℕ`,
`A 0 0 · det (schurNat A)[f, g] = det A[(0, f + 1), (0, g + 1)]`. -/
theorem mul_det_schurNat {A : ℕ → ℕ → ℚ} (h0 : A 0 0 ≠ 0) (hs : ∀ a, A a 0 = A 0 a) {t : ℕ}
    (f g : Fin t → ℕ) :
    A 0 0 * (Matrix.of fun a b => schurNat A (f a) (g b)).det =
      (Matrix.of fun a b => A (vecCons 0 (fun c => f c + 1) a)
        (vecCons 0 (fun c => g c + 1) b)).det := by
  set M : Matrix (Fin (t + 1)) (Fin (t + 1)) ℚ := Matrix.of fun a b =>
    A (vecCons 0 (fun c => f c + 1) a) (vecCons 0 (fun c => g c + 1) b) with hM
  set c : Fin (t + 1) → ℚ := vecCons 0 (fun a => A (f a + 1) 0 / A 0 0) with hc
  set B : Matrix (Fin (t + 1)) (Fin (t + 1)) ℚ := Matrix.of fun i j => M i j - c i * M 0 j
    with hB
  have hMB : M.det = B.det := by
    refine det_eq_of_forall_row_eq_smul_add_const c 0 (by simp [hc]) fun i j => ?_
    simp only [hB, of_apply, hc, cons_val_zero, zero_mul, sub_zero]
    ring
  have hB0 : ∀ a : Fin t, B a.succ 0 = 0 := by
    intro a
    simp only [hB, hM, hc, of_apply, cons_val_zero, cons_val_succ]
    field_simp
    ring
  rw [hMB, det_succ_column_zero, Fin.sum_univ_succ]
  simp only [hB0, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, Fin.val_zero, pow_zero,
    one_mul, Fin.succAbove_zero]
  have hB00 : B 0 0 = A 0 0 := by
    simp [hB, hM, hc]
  rw [hB00]
  congr 2
  ext a b
  simp only [submatrix_apply, hB, hM, hc, of_apply, cons_val_zero, cons_val_succ, schurNat]
  rw [hs (f a + 1)]
  field_simp

/-- The index map of the minors of Sylvester's identity: `0, …, k - 1`, followed by `k + f`. -/
def schurIdx (k : ℕ) {t : ℕ} (f : Fin t → ℕ) (c : Fin (t + k)) : ℕ :=
  if h : (c : ℕ) < k then c else k + f ⟨c - k, by omega⟩

/-- With no leading indices, `schurIdx 0 f = f`. -/
theorem schurIdx_zero {t : ℕ} (f : Fin t → ℕ) : schurIdx 0 f = f := by
  funext c
  simp [schurIdx]

/-- One more leading index: `schurIdx (k + 1) f = (0, schurIdx k f + 1)`. -/
theorem schurIdx_succ (k : ℕ) {t : ℕ} (f : Fin t → ℕ) :
    schurIdx (k + 1) f = vecCons 0 (fun c => schurIdx k f c + 1) := by
  funext c
  cases c using Fin.cases with
  | zero => simp [schurIdx]
  | succ c =>
    have hc : (c : ℕ) < t + k := c.isLt
    simp only [schurIdx, cons_val_succ, Fin.val_succ]
    by_cases h : (c : ℕ) < k
    · rw [dite_eq_left (show (c : ℕ) + 1 < k + 1 by omega), dite_eq_left h]
    · rw [dite_eq_right (show ¬((c : ℕ) + 1 < k + 1) by omega), dite_eq_right h]
      have e : f ⟨c + 1 - (k + 1), by omega⟩ = f ⟨c - k, by omega⟩ := by
        congr 1
        ext
        simp only
        omega
      rw [e]
      omega

/-- **Sylvester's identity** for `k` steps: for a symmetric `A` whose first `k` pivots are nonzero,
`(Π_{l<k} schurIter l A 0 0) · det (schurIter k A)[f, g] = det A[schurIdx k f, schurIdx k g]`. -/
theorem prod_mul_det_schurIter {A : ℕ → ℕ → ℚ} (hs : ∀ i j, A i j = A j i) {k : ℕ}
    (h0 : ∀ l < k, schurIter l A 0 0 ≠ 0) {t : ℕ} (f g : Fin t → ℕ) :
    (∏ l ∈ Finset.range k, schurIter l A 0 0) *
        (Matrix.of fun a b => schurIter k A (f a) (g b)).det =
      (Matrix.of fun a b => A (schurIdx k f a) (schurIdx k g b)).det := by
  induction k generalizing A with
  | zero => simp [schurIdx_zero]
  | succ k ih =>
    have hs' : ∀ i j, schurNat A i j = schurNat A j i := schurNat_symm hs
    have h0' : ∀ l < k, schurIter l (schurNat A) 0 0 ≠ 0 := fun l hl => h0 (l + 1) (by omega)
    have hstep := mul_det_schurNat (A := A) (h0 0 (by omega)) (fun a => hs a 0) (schurIdx k f)
      (schurIdx k g)
    have key : (∏ l ∈ Finset.range (k + 1), schurIter l A 0 0) *
        (Matrix.of fun a b => schurIter (k + 1) A (f a) (g b)).det =
        A 0 0 * (Matrix.of fun a b => schurNat A (schurIdx k f a) (schurIdx k g b)).det := by
      rw [← ih hs' h0', Finset.prod_range_succ']
      simp only [schurIter_succ, schurIter_zero]
      ring
    rw [key, hstep]
    exact congrArg Matrix.det (Matrix.ext fun a b => by simp only [of_apply, schurIdx_succ])

variable {r : ℕ}

/-- The index map of Sylvester's identity with values in `Fin r`. -/
def schurIdxFin {k : ℕ} (hk : k ≤ r) {t : ℕ} (f : Fin t → Fin (r - k)) (c : Fin (t + k)) :
    Fin r :=
  if h : (c : ℕ) < k then ⟨c, by omega⟩ else
    ⟨k + f ⟨c - k, by omega⟩, by have := (f ⟨c - k, by omega⟩).isLt; omega⟩

/-- The values of `schurIdxFin` are those of `schurIdx`. -/
theorem schurIdxFin_val {k : ℕ} (hk : k ≤ r) {t : ℕ} (f : Fin t → Fin (r - k))
    (c : Fin (t + k)) : (schurIdxFin hk f c : ℕ) = schurIdx k (fun a => (f a : ℕ)) c := by
  unfold schurIdxFin schurIdx
  split_ifs <;> rfl

/-- **Sylvester's identity for a positive definite matrix**: for `k ≤ r` and index maps into
`[0, r - k)`, `det Q[0..k-1, 0..k-1] · det (schurIter k (natMat Q))[f, g] =
det Q[(0..k-1, k + f), (0..k-1, k + g)]`. -/
theorem det_mul_det_schurIter {Q : Matrix (Fin r) (Fin r) ℚ} (hQ : Q.PosDef) {k : ℕ}
    (hk : k ≤ r) {t : ℕ} (f g : Fin t → Fin (r - k)) :
    (Q.submatrix (Fin.castLE hk) (Fin.castLE hk)).det *
        (Matrix.of fun a b => schurIter k (natMat Q) (f a) (g b)).det =
      (Q.submatrix (schurIdxFin hk f) (schurIdxFin hk g)).det := by
  have h0 : ∀ l < k, schurIter l (natMat Q) 0 0 ≠ 0 := fun l hl =>
    (schurIter_natMat_pos hQ (by omega)).ne'
  have h := prod_mul_det_schurIter (natMat_symm hQ) h0 (fun a => (f a : ℕ)) (fun a => (g a : ℕ))
  have hprod : ∏ l ∈ Finset.range k, schurIter l (natMat Q) 0 0 =
      (Q.submatrix (Fin.castLE hk) (Fin.castLE hk)).det := by
    rw [det_submatrix_castLE_eq_prod hQ hk, Finset.prod_range]
    refine Finset.prod_congr rfl fun l _ => ?_
    rw [ldl_snd_eq_schurIter]
    rfl
  rw [hprod] at h
  rw [h]
  congr 1
  ext a b
  simp only [of_apply, submatrix_apply]
  rw [← schurIdxFin_val hk f a, ← schurIdxFin_val hk g b, natMat_fin]

/-- The leading principal minors of a positive definite matrix are positive. -/
theorem det_submatrix_castLE_pos {Q : Matrix (Fin r) (Fin r) ℚ} (hQ : Q.PosDef) {k : ℕ}
    (hk : k ≤ r) : 0 < (Q.submatrix (Fin.castLE hk) (Fin.castLE hk)).det := by
  rw [det_submatrix_castLE_eq_prod hQ hk]
  exact Finset.prod_pos fun l _ => ldl_pos hQ _

/-- **The entries of the Schur complements are ratios of minors**: for positive definite `Q`,
`k ≤ r` and `i, j < r - k`,
`schurIter k (natMat Q) i j = det Q[(0..k-1, k+i), (0..k-1, k+j)] / det Q[0..k-1, 0..k-1]`. -/
theorem schurIter_natMat_eq_div {Q : Matrix (Fin r) (Fin r) ℚ} (hQ : Q.PosDef) {k : ℕ}
    (hk : k ≤ r) (i j : Fin (r - k)) :
    schurIter k (natMat Q) i j =
      (Q.submatrix (schurIdxFin hk ![i]) (schurIdxFin hk ![j])).det /
        (Q.submatrix (Fin.castLE hk) (Fin.castLE hk)).det := by
  have h := det_mul_det_schurIter hQ hk ![i] ![j]
  rw [det_fin_one] at h
  have hne := (det_submatrix_castLE_pos hQ hk).ne'
  rw [eq_div_iff hne, ← h]
  simp only [of_apply, cons_val_zero]
  ring

/-- **Ratios of integer minors**: with the cleared integer matrix `famRows Q`,
`schurIter k (natMat Q) i j = det (famRows Q)[(0..k-1, k+i), (0..k-1, k+j)] /
(famDen Q · det (famRows Q)[0..k-1, 0..k-1])`. -/
theorem schurIter_natMat_eq_intDiv {Q : Matrix (Fin r) (Fin r) ℚ} (hQ : Q.PosDef) {k : ℕ}
    (hk : k ≤ r) (i j : Fin (r - k)) :
    schurIter k (natMat Q) i j =
      ((((famRows Q).submatrix (schurIdxFin hk ![i]) (schurIdxFin hk ![j])).det : ℤ) : ℚ) /
        (((famDen Q : ℤ) * ((famRows Q).submatrix (Fin.castLE hk) (Fin.castLE hk)).det : ℤ) :
          ℚ) := by
  rw [schurIter_natMat_eq_div hQ hk i j]
  have hd : (famDen Q : ℚ) ≠ 0 := by exact_mod_cast (famDen_pos Q).ne'
  have hne := (det_submatrix_castLE_pos hQ hk).ne'
  rw [Int.cast_mul, Int.cast_natCast, ← famDen_pow_mul_det_submatrix,
    ← famDen_pow_mul_det_submatrix]
  field_simp
  ring

end Sylvester

end Algorithm

/-! ### Heights of the intermediate values -/

section Heights

open Algorithm

variable {r : ℕ}

/-- The height bound `h = r² + r (r² + 1) H + 2` of `ldl` (`ht_ldl_fst_le`). -/
abbrev ldlHtBound (r H : ℕ) : ℕ := r * r + r * ((r * r + 1) * H) + 2

/-- The bound is at least the height `2` of `0`. -/
theorem two_le_ldlHtBound (r H : ℕ) : 2 ≤ ldlHtBound r H := by
  unfold ldlHtBound
  omega

/-- **Heights of the Schur complements**: for positive definite `Q` with entries of height at most
`H`, every entry of every Schur complement of the elimination has height at most
`h = r² + r (r² + 1) H + 2`. -/
theorem ht_schurIter_le {Q : Matrix (Fin r) (Fin r) ℚ} (hQ : Q.PosDef) {H : ℕ}
    (hH : ∀ i j, ht (Q i j) ≤ H) (k i j : ℕ) :
    ht (schurIter k (natMat Q) i j) ≤ ldlHtBound r H := by
  by_cases hij : i < r - k ∧ j < r - k
  · have hk : k ≤ r := by omega
    have e := schurIter_natMat_eq_intDiv hQ hk ⟨i, hij.1⟩ ⟨j, hij.2⟩
    simp only at e
    rw [e]
    have hle : (1 + k) * (1 + k) + (1 + k) * ((r * r + 1) * H) ≤
        r * r + r * ((r * r + 1) * H) := by
      have h₁ : (1 + k) * (1 + k) ≤ r * r := Nat.mul_le_mul (by omega) (by omega)
      have h₂ : (1 + k) * ((r * r + 1) * H) ≤ r * ((r * r + 1) * H) :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    have hd : (famDen Q : ℤ) ≠ 0 := by exact_mod_cast (famDen_pos Q).ne'
    refine (ht_intCast_div_intCast_le
      (mul_ne_zero hd (det_submatrix_famRows_castLE_ne_zero hQ hk)) ?_ ?_).trans
      (Nat.add_le_add_right hle 2)
    · exact natAbs_det_submatrix_famRows_le hH _ _
    · rw [Int.natAbs_mul, Int.natAbs_natCast]
      have hD := famDen_le_two_pow (P := Q) hH
      have hM := natAbs_det_submatrix_famRows_le hH (Fin.castLE hk) (Fin.castLE hk)
      refine (Nat.mul_le_mul hD hM).trans ?_
      rw [← pow_add]
      refine Nat.pow_le_pow_right (by norm_num) ?_
      have h₁ : r * r * H ≤ (r * r + 1) * H := Nat.mul_le_mul_right _ (Nat.le_succ _)
      have h₂ : k * k ≤ (1 + k) * (1 + k) := Nat.mul_le_mul (by omega) (by omega)
      have h₃ : (1 + k) * ((r * r + 1) * H) = k * ((r * r + 1) * H) + (r * r + 1) * H := by
        ring
      omega
  · rw [schurIter_eq_zero Q k (by omega), ht_zero]
    exact two_le_ldlHtBound r H

/-- **Heights of the first-row quotients** `S 0 (j + 1) / S 0 0` of every Schur complement `S`
(the entries of `U` above the diagonal): at most `h`. -/
theorem ht_schurIter_pivotRow_le {Q : Matrix (Fin r) (Fin r) ℚ} (hQ : Q.PosDef) {H : ℕ}
    (hH : ∀ i j, ht (Q i j) ≤ H) (k j : ℕ) :
    ht (schurIter k (natMat Q) 0 (j + 1) / schurIter k (natMat Q) 0 0) ≤ ldlHtBound r H := by
  by_cases hj : k + 1 + j < r
  · have hlt : (⟨k, by omega⟩ : Fin r) < ⟨k + 1 + j, hj⟩ := by
      rw [Fin.mk_lt_mk]; omega
    have e := ldl_fst_eq_schurIter Q hlt
    simp only at e
    rw [show k + 1 + j - k = j + 1 by omega] at e
    rw [← e]
    exact ht_ldl_fst_le hQ hH _ _
  · rw [schurIter_eq_zero Q k (Or.inr (by omega)), zero_div, ht_zero]
    exact two_le_ldlHtBound r H

/-- **Heights of the products** `S 0 (i + 1) · S 0 (j + 1)` formed by `schurStep`: at most
`2 h`. -/
theorem ht_schurIter_mul_le {Q : Matrix (Fin r) (Fin r) ℚ} (hQ : Q.PosDef) {H : ℕ}
    (hH : ∀ i j, ht (Q i j) ≤ H) (k i j : ℕ) :
    ht (schurIter k (natMat Q) 0 (i + 1) * schurIter k (natMat Q) 0 (j + 1)) ≤
      2 * ldlHtBound r H := by
  have h₁ := ht_schurIter_le hQ hH k 0 (i + 1)
  have h₂ := ht_schurIter_le hQ hH k 0 (j + 1)
  have := ht_mul_le (schurIter k (natMat Q) 0 (i + 1)) (schurIter k (natMat Q) 0 (j + 1))
  omega

/-- **Heights of the quotients** `S 0 (i + 1) · S 0 (j + 1) / S 0 0` formed by `schurStep`: at
most `3 h`. -/
theorem ht_schurIter_mul_div_le {Q : Matrix (Fin r) (Fin r) ℚ} (hQ : Q.PosDef) {H : ℕ}
    (hH : ∀ i j, ht (Q i j) ≤ H) (k i j : ℕ) :
    ht (schurIter k (natMat Q) 0 (i + 1) * schurIter k (natMat Q) 0 (j + 1) /
      schurIter k (natMat Q) 0 0) ≤ 3 * ldlHtBound r H := by
  have h₁ := ht_schurIter_mul_le hQ hH k i j
  have h₂ := ht_schurIter_le hQ hH k 0 0
  have := ht_div_le (schurIter k (natMat Q) 0 (i + 1) * schurIter k (natMat Q) 0 (j + 1))
    (schurIter k (natMat Q) 0 0)
  omega

/-- **Heights of the products** `(S 0 (i + 1) / S 0 0) · S 0 (j + 1)` (the order of the word-RAM
program): at most `2 h`. -/
theorem ht_schurIter_pivotRow_mul_le {Q : Matrix (Fin r) (Fin r) ℚ} (hQ : Q.PosDef) {H : ℕ}
    (hH : ∀ i j, ht (Q i j) ≤ H) (k i j : ℕ) :
    ht (schurIter k (natMat Q) 0 (i + 1) / schurIter k (natMat Q) 0 0 *
      schurIter k (natMat Q) 0 (j + 1)) ≤ 2 * ldlHtBound r H := by
  have h₁ := ht_schurIter_pivotRow_le hQ hH k i
  have h₂ := ht_schurIter_le hQ hH k 0 (j + 1)
  have := ht_mul_le (schurIter k (natMat Q) 0 (i + 1) / schurIter k (natMat Q) 0 0)
    (schurIter k (natMat Q) 0 (j + 1))
  omega

/-- The height bound of `ldl`, polynomial form: `h ≤ 3 r³ (H + 1)` for `r ≥ 1`. -/
theorem ldlHtBound_le_poly {r : ℕ} (hr : 0 < r) (H : ℕ) : ldlHtBound r H ≤ 3 * r ^ 3 * (H + 1) := by
  unfold ldlHtBound
  have h₁ : r * r ≤ r ^ 3 := by nlinarith
  have h₂ : r * H ≤ r ^ 3 * H := Nat.mul_le_mul_right _ (by nlinarith)
  have h₃ : 1 ≤ r ^ 3 := Nat.one_le_pow _ _ hr
  have h₄ : r * ((r * r + 1) * H) = r ^ 3 * H + r * H := by ring
  nlinarith

/-- **Heights of the Schur complements, polynomial form**: `3 r³ (H + 1)`. -/
theorem ht_schurIter_le_poly {Q : Matrix (Fin r) (Fin r) ℚ} (hQ : Q.PosDef) (hr : 0 < r) {H : ℕ}
    (hH : ∀ i j, ht (Q i j) ≤ H) (k i j : ℕ) :
    ht (schurIter k (natMat Q) i j) ≤ 3 * r ^ 3 * (H + 1) :=
  (ht_schurIter_le hQ hH k i j).trans (ldlHtBound_le_poly hr H)

/-- **Heights of the first-row quotients, polynomial form**: `3 r³ (H + 1)`. -/
theorem ht_schurIter_pivotRow_le_poly {Q : Matrix (Fin r) (Fin r) ℚ} (hQ : Q.PosDef) (hr : 0 < r)
    {H : ℕ} (hH : ∀ i j, ht (Q i j) ≤ H) (k j : ℕ) :
    ht (schurIter k (natMat Q) 0 (j + 1) / schurIter k (natMat Q) 0 0) ≤ 3 * r ^ 3 * (H + 1) :=
  (ht_schurIter_pivotRow_le hQ hH k j).trans (ldlHtBound_le_poly hr H)

/-- **Heights of the products, polynomial form**: `6 r³ (H + 1)`. -/
theorem ht_schurIter_mul_le_poly {Q : Matrix (Fin r) (Fin r) ℚ} (hQ : Q.PosDef) (hr : 0 < r)
    {H : ℕ} (hH : ∀ i j, ht (Q i j) ≤ H) (k i j : ℕ) :
    ht (schurIter k (natMat Q) 0 (i + 1) * schurIter k (natMat Q) 0 (j + 1)) ≤
      6 * r ^ 3 * (H + 1) := by
  have := ht_schurIter_mul_le hQ hH k i j
  have := ldlHtBound_le_poly hr H
  nlinarith

/-- **Heights of the quotients, polynomial form**: `9 r³ (H + 1)`. -/
theorem ht_schurIter_mul_div_le_poly {Q : Matrix (Fin r) (Fin r) ℚ} (hQ : Q.PosDef) (hr : 0 < r)
    {H : ℕ} (hH : ∀ i j, ht (Q i j) ≤ H) (k i j : ℕ) :
    ht (schurIter k (natMat Q) 0 (i + 1) * schurIter k (natMat Q) 0 (j + 1) /
      schurIter k (natMat Q) 0 0) ≤ 9 * r ^ 3 * (H + 1) := by
  have := ht_schurIter_mul_div_le hQ hH k i j
  have := ldlHtBound_le_poly hr H
  nlinarith

/-- **Heights of the word-RAM products, polynomial form**: `6 r³ (H + 1)`. -/
theorem ht_schurIter_pivotRow_mul_le_poly {Q : Matrix (Fin r) (Fin r) ℚ} (hQ : Q.PosDef)
    (hr : 0 < r) {H : ℕ} (hH : ∀ i j, ht (Q i j) ≤ H) (k i j : ℕ) :
    ht (schurIter k (natMat Q) 0 (i + 1) / schurIter k (natMat Q) 0 0 *
      schurIter k (natMat Q) 0 (j + 1)) ≤ 6 * r ^ 3 * (H + 1) := by
  have := ht_schurIter_pivotRow_mul_le hQ hH k i j
  have := ldlHtBound_le_poly hr H
  nlinarith

/-- **Every argument of a recursive call of `ldl`**: for positive definite `Q` of size `r + 1`,
the entries of `schurStep Q` (the argument of the first recursive call) are entries of
`schurIter 1 (natMat Q)`, so have height at most `h`; deeper calls are covered by
`ht_schurIter_le` through `schurIter_natMat_schurStep`. -/
theorem ht_schurStep_le {Q : Matrix (Fin (r + 1)) (Fin (r + 1)) ℚ} (hQ : Q.PosDef) {H : ℕ}
    (hH : ∀ i j, ht (Q i j) ≤ H) (i j : Fin r) :
    ht (schurStep Q i j) ≤ ldlHtBound (r + 1) H := by
  have h := ht_schurIter_le hQ hH 1 i j
  rwa [← schurIter_natMat_schurStep, schurIter_zero, natMat_fin] at h

/-! ### The Gram realization -/

/-- **The entries of `sqrtList d`**: every entry `2^k / q` (`q = d.den`) has height at most `ht d`,
since `(2^k / q)² ≤ |d|` gives `4^k ≤ |p| q ≤ max(|p|, q)²` for `d = p / q`. -/
theorem ht_sqrtList_le {d x : ℚ} (hx : x ∈ sqrtList d) : ht x ≤ ht d := by
  have hsq := sq_le_of_mem_sqrtList hx
  obtain ⟨k, rfl⟩ := mem_sqrtList hx
  set p := d.num.natAbs with hp
  set q := d.den with hq
  have hq0 : (0 : ℚ) < q := by exact_mod_cast d.den_pos
  have hd : |d| = (p : ℚ) / q := by
    conv_lhs => rw [← Rat.num_div_den d]
    rw [abs_div, Nat.abs_cast, hp, Nat.cast_natAbs, Int.cast_abs]
  have h1 : ((2 : ℚ) ^ k) ^ 2 ≤ (p : ℚ) * q := by
    have e1 : ((2 : ℚ) ^ k) ^ 2 = ((2 : ℚ) ^ k / q) ^ 2 * (q : ℚ) ^ 2 := by field_simp
    have e2 : |d| * (q : ℚ) ^ 2 = p * q := by rw [hd]; field_simp
    rw [e1, ← e2]
    exact mul_le_mul_of_nonneg_right hsq (by positivity)
  have h1' : 2 ^ k * 2 ^ k ≤ p * q := by
    have : ((2 ^ k * 2 ^ k : ℕ) : ℚ) ≤ ((p * q : ℕ) : ℚ) := by push_cast; nlinarith
    exact_mod_cast this
  have h2 : 2 ^ k ≤ max p q := by
    by_contra hc
    rw [not_le] at hc
    have h₁ : max p q * max p q < 2 ^ k * 2 ^ k := Nat.mul_self_lt_mul_self hc
    have h₂ : p * q ≤ max p q * max p q := Nat.mul_le_mul (le_max_left _ _) (le_max_right _ _)
    omega
  have e : (2 : ℚ) ^ k / q = (((2 ^ k : ℕ) : ℤ) : ℚ) / ((q : ℕ) : ℚ) := by push_cast; rfl
  rw [e]
  refine ht_le_of_le (N := max p q) ?_ ?_ (max_add_two_le_two_pow_ht d)
  · refine (Rat.natAbs_num_div_le _ _).trans ?_
    rw [Rat.num_intCast, Rat.den_natCast, mul_one, Int.natAbs_natCast]
    exact h2
  · refine (Rat.den_div_le _ _).trans ?_
    rw [Rat.den_intCast, Rat.num_natCast, Int.natAbs_natCast, one_mul,
      max_eq_left (Nat.one_le_iff_ne_zero.2 d.den_nz)]
    exact le_max_right _ _

/-- **The entries of `sqrtList` of a pivot**: for positive definite `Q` with entries of height at
most `H`, every entry of `sqrtList ((ldl Q).2 i)` has height at most `h`. -/
theorem ht_sqrtList_ldl_le {Q : Matrix (Fin r) (Fin r) ℚ} (hQ : Q.PosDef) {H : ℕ}
    (hH : ∀ i j, ht (Q i j) ≤ H) (i : Fin r) {x : ℚ} (hx : x ∈ sqrtList ((ldl Q).2 i)) :
    ht x ≤ ldlHtBound r H :=
  (ht_sqrtList_le hx).trans (ht_ldl_snd_le hQ hH i)

/-- **The outputs of the Gram realization**, polynomial forms together (from `Cost/Heights.lean`):
for positive definite `Q` of size `r ≥ 1` with entries of height at most `H`,
`ht s ≤ 8 r⁵ (H + 1)`, `N ≤ 12 r⁴ (H + 1)` and `ht (M i j) ≤ 9 r⁵ (H + 1)`. -/
theorem ht_gramRealize_outputs_le_poly {Q : Matrix (Fin r) (Fin r) ℚ} (hQ : Q.PosDef)
    (hr : 0 < r) {H : ℕ} (hH : ∀ i j, ht (Q i j) ≤ H) :
    ht ((gramRealize Q).s : ℚ) ≤ 8 * r ^ 5 * (H + 1) ∧ (gramRealize Q).N ≤ 12 * r ^ 4 * (H + 1) ∧
      ∀ i j, ht ((gramRealize Q).M i j : ℚ) ≤ 9 * r ^ 5 * (H + 1) :=
  ⟨ht_gramRealize_s_le_poly hQ hr hH, gramRealize_N_le_poly hQ hH,
    fun i j => ht_gramRealize_M_le_poly hQ hH i j⟩

end Heights

end SingleExponentialLIP
