import SingleExponentialLIP.WordRAM.Bignum.Rat
import SingleExponentialLIP.Algorithm.Ambient

/-!
# Rational vectors and matrices on the word RAM

Word-RAM routines on the rational vectors and matrices of `WordRAM/Numbers.lean` (`VecAt`,
`MatAt`), built from the rational arithmetic of `Bignum/Rat.lean` (`RatMul`, `RatAdd`), which they
run in a bank of low registers through `Code.rename` and use through their `exec` specifications
(`wram_call … renamed`), without re-proving any arithmetic. They provide the linear algebra of
Level F (`Algorithm/Ambient.lean`), in particular the Gram form `form G x y = x ⬝ᵥ (G *ᵥ y)`, on
the word RAM. No numbered statement of the paper is proved here.

Every routine follows the allocation discipline of `Bignum/Basic.lean`: its result starts at the
initial frontier `f` (the register `res` holds `f`), all its writes are at or above `f`, the
frontier is advanced past the result, and memory below `f` is unchanged. A rational result is in
the output convention of `Bignum/Rat.lean` (the two pointer cells at `f`, pointing at or above
`f + 2`); a vector result has its length cell at `f`, its pointer cells at `f + 1 + i`, and its
entries at or above `f + k + 1`, each with its two pointers above it.

## Representations

* `RatVec.PtrsAt w m p v f`: a pointer array, the cell `p + 1 + i` pointing to the rational
  `v i`. A vector (`VecAt`) is its length cell followed by a pointer array (`ptrsAt_of_vecAt`),
  and the row `i` of a matrix (`MatAt`) is the pointer array at `p + 1 + i l` (`ptrsAt_row`), so
  rows need no copying.
* `VecListAt w m p V f`: a list of `n` vectors of length `k`: the cells `p` and `p + 1` hold `n`
  and `k`, and the cell `p + 2 + j` a pointer to the vector `V j` (`VecAt`).

## Algorithms

* `RatDot`: `u ⬝ᵥ v = Σᵢ uᵢ vᵢ`. `RatDot.core` writes the rational `0` (`RatVec.ratAt_zero`)
  and runs a counted loop (`ExecWithin.loop_count`) whose round `j` computes `u_j v_j`
  (`RatMul`) and the partial sum `Σ_{i ≤ j} uᵢ vᵢ` (`RatAdd`), on two pointer arrays and a length
  register; `RatDot.program` reads the length of the first vector and runs `core`.
* `MatVec`: `M *ᵥ v`, whose entry `i` is `RatDot.core` on the row view `i` of `M` and on `v`.
* `Form`: `form G x y = x ⬝ᵥ (G *ᵥ y)`: `MatVec`, then `RatDot`.
* `LinComb`: `Σⱼ cⱼ • Vⱼ`, whose entry `i` is `RatDot` on `c` and on the column vector
  `(V j i)_j`, gathered at the frontier (`LinComb.column`, `LinComb.gather`).

## Sizes and costs

Costs are explicit in the dimensions and in uniform bounds `β` on the bits (`ratBits`) and `ℓ` on
the digits (`ratDigits`) of every input entry. The size growth is additive (`sizes_dot`): with
`Σ_{i < j} xᵢ yᵢ = N / D` for `D = Πᵢ den xᵢ den yᵢ` and `|N| ≤ (Σᵢ |num xᵢ| |num yᵢ|) D`
(`RatVec.num_den_dot_le`), a partial dot product of `j ≤ k` terms has at most `4 β j + 3` bits and
`(4 ℓ + 1) j + 2` digits (`RatVec.sizes_dotPrefix`), and a product at most `2 β` bits and `2 ℓ`
digits (`sizes_rat_mul`). Every round of the loop of `RatDot` is therefore charged the costs of
`RatMul` at `(2 (β + 1), 2 (ℓ + 1))` and of `RatAdd` at `(4 (β + 1) (k + 1), 4 (ℓ + 1) (k + 1))`
(`RatDot.bodyTime`, `RatDot.bodyAlloc`). The entries of `G y` have at most `Form.bits n β` bits and
`Form.digits n ℓ` digits (`Form.sizes_mulVec`). The resulting bounds have the closed forms

* `RatDot.time k β ℓ ≤ 40000 (k + 1)³ (β + 1) (ℓ + 1)²`, `RatDot.alloc k β ℓ ≤
  900 (k + 1)³ (β + 1) (ℓ + 1)`;
* `MatVec.time k l β ℓ ≤ 40000 (k + 1) (l + 1)³ (β + 1) (ℓ + 1)²`, `MatVec.alloc k l β ℓ ≤
  1000 (k + 1) (l + 1)³ (β + 1) (ℓ + 1)`;
* `Form.time n β ℓ ≤ 3 · 10⁶ (n + 1)⁶ (β + 1) (ℓ + 1)²`, `Form.alloc n β ℓ ≤
  16000 (n + 1)⁵ (β + 1) (ℓ + 1)`;
* `LinComb.time k n β ℓ ≤ 41000 (k + 1) (n + 1)³ (β + 1) (ℓ + 1)²`, `LinComb.alloc k n β ℓ ≤
  1000 (k + 1) (n + 1)³ (β + 1) (ℓ + 1)`.

The only width hypotheses are `2 ≤ w` and `Fits w (f + alloc …)` on the largest address.

## Main results

* `RatDot.core_exec`, `RatDot.exec`, `MatVec.exec`, `Form.exec`, `LinComb.exec`, and the
  `exec_rename` forms of the last four on injectively renamed registers.
* `sizes_rat_mul`, `sizes_dot`, `RatVec.sizes_dotPrefix`: the size growth of products and of
  (partial) dot products.
* `RatDot.time_le`, `RatDot.alloc_le`, `MatVec.time_le`, `MatVec.alloc_le`, `Form.time_le`,
  `Form.alloc_le`, `LinComb.time_le`, `LinComb.alloc_le`: the closed forms.
-/

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword
open scoped Matrix

/-! ### Sizes of products and dot products -/

namespace RatVec

/-- `|num q| = |q| · den q`. -/
theorem natAbs_num_eq (q : ℚ) : ((q.num.natAbs : ℕ) : ℚ) = |q| * q.den := by
  rw [Nat.cast_natAbs, Int.cast_abs, ← Rat.mul_den_eq_num, abs_mul,
    abs_of_pos (by exact_mod_cast q.den_pos : (0 : ℚ) < q.den)]

/-- `|q| ≤ |num q|`. -/
theorem abs_le_natAbs_num (q : ℚ) : |q| ≤ ((q.num.natAbs : ℕ) : ℚ) := by
  rw [natAbs_num_eq]
  have h1 : (1 : ℚ) ≤ q.den := by exact_mod_cast q.den_pos
  nlinarith [abs_nonneg q]

/-- The denominator of a finite sum divides the product of the denominators. -/
theorem den_sum_dvd {ι : Type*} (s : Finset ι) (q : ι → ℚ) :
    (∑ i ∈ s, q i).den ∣ ∏ i ∈ s, (q i).den := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    exact (Rat.add_den_dvd _ _).trans (Nat.mul_dvd_mul_left _ ih)

/-- **Numerator and denominator of a dot product.** For `S = Σᵢ xᵢ yᵢ`, the denominator of `S` is
at most `D = Πᵢ den xᵢ den yᵢ`, and `|num S| ≤ N D` for `N = Σᵢ |num xᵢ| |num yᵢ|`. -/
theorem num_den_dot_le {ι : Type*} (s : Finset ι) (x y : ι → ℚ) :
    (∑ i ∈ s, x i * y i).den ≤ ∏ i ∈ s, ((x i).den * (y i).den) ∧
    (∑ i ∈ s, x i * y i).num.natAbs ≤
      (∑ i ∈ s, (x i).num.natAbs * (y i).num.natAbs) * ∏ i ∈ s, ((x i).den * (y i).den) := by
  have hD : 0 < ∏ i ∈ s, ((x i).den * (y i).den) :=
    Finset.prod_pos fun i _ => Nat.mul_pos (x i).den_pos (y i).den_pos
  have hdvd : (∑ i ∈ s, x i * y i).den ∣ ∏ i ∈ s, ((x i).den * (y i).den) :=
    (den_sum_dvd s _).trans (Finset.prod_dvd_prod_of_dvd _ _ fun i _ => Rat.mul_den_dvd _ _)
  have hden := Nat.le_of_dvd hD hdvd
  refine ⟨hden, ?_⟩
  have habs : |∑ i ∈ s, x i * y i| ≤
      ∑ i ∈ s, (((x i).num.natAbs : ℕ) : ℚ) * (((y i).num.natAbs : ℕ) : ℚ) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul]
    exact mul_le_mul (abs_le_natAbs_num _) (abs_le_natAbs_num _) (abs_nonneg _) (by positivity)
  have hden' : ((∑ i ∈ s, x i * y i).den : ℚ) ≤
      ∏ i ∈ s, (((x i).den : ℚ) * ((y i).den : ℚ)) := by
    exact_mod_cast hden
  have key : (((∑ i ∈ s, x i * y i).num.natAbs : ℕ) : ℚ) ≤
      ((((∑ i ∈ s, (x i).num.natAbs * (y i).num.natAbs) * ∏ i ∈ s, ((x i).den * (y i).den) : ℕ))
        : ℚ) := by
    rw [natAbs_num_eq]
    push_cast
    exact mul_le_mul habs hden' (by positivity) (by positivity)
  exact_mod_cast key

/-- **Numerator and denominator of a product.** `den (x y) ≤ den x den y` and
`|num (x y)| ≤ |num x| |num y|`. -/
theorem num_den_mul_le (x y : ℚ) :
    (x * y).den ≤ x.den * y.den ∧ (x * y).num.natAbs ≤ x.num.natAbs * y.num.natAbs := by
  have hd : (x * y).den ≤ x.den * y.den :=
    Nat.le_of_dvd (Nat.mul_pos x.den_pos y.den_pos) (Rat.mul_den_dvd x y)
  refine ⟨hd, ?_⟩
  have key : (((x * y).num.natAbs : ℕ) : ℚ) ≤ ((x.num.natAbs * y.num.natAbs : ℕ) : ℚ) := by
    rw [natAbs_num_eq, Nat.cast_mul, natAbs_num_eq, natAbs_num_eq, abs_mul]
    have hd' : ((x * y).den : ℚ) ≤ (x.den : ℚ) * y.den := by exact_mod_cast hd
    have hx : (0 : ℚ) ≤ |x| := abs_nonneg x
    have hy : (0 : ℚ) ≤ |y| := abs_nonneg y
    calc |x| * |y| * ((x * y).den : ℚ) ≤ |x| * |y| * ((x.den : ℚ) * y.den) :=
          mul_le_mul_of_nonneg_left hd' (mul_nonneg hx hy)
      _ = |x| * x.den * (|y| * y.den) := by ring
  exact_mod_cast key

/-! #### Bit lengths and digit counts of iterated sums and products -/

/-- The bit length of a finite sum is at most the sum of the bit lengths, plus one. -/
theorem log_sum_le {ι : Type*} (s : Finset ι) (N : ι → ℕ) :
    Nat.log 2 (∑ i ∈ s, N i) + 1 ≤ ∑ i ∈ s, (Nat.log 2 (N i) + 1) + 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have := log_add_le (N a) (∑ i ∈ s, N i)
    omega

/-- The bit length of a finite product is at most the sum of the bit lengths, plus one. -/
theorem log_prod_le {ι : Type*} (s : Finset ι) (N : ι → ℕ) :
    Nat.log 2 (∏ i ∈ s, N i) + 1 ≤ ∑ i ∈ s, (Nat.log 2 (N i) + 1) + 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have := log_mul_le (N a) (∏ i ∈ s, N i)
    omega

/-- The digit count of a finite sum is at most the sum of the digit counts plus the number of
terms. -/
theorem digitLen_sum_le {w : ℕ} (hw : 2 ≤ w) {ι : Type*} (s : Finset ι) (N : ι → ℕ) :
    digitLen w (∑ i ∈ s, N i) ≤ ∑ i ∈ s, digitLen w (N i) + s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    have := digitLen_add_le hw (N a) (∑ i ∈ s, N i)
    omega

/-- The digit count of a finite product is at most the sum of the digit counts, plus one. -/
theorem digitLen_prod_le {w : ℕ} (hw : 2 ≤ w) {ι : Type*} (s : Finset ι) (N : ι → ℕ) :
    digitLen w (∏ i ∈ s, N i) ≤ ∑ i ∈ s, digitLen w (N i) + 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [NatAddBit.digitLen_one hw]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have := NatMul.digitLen_mul_le hw (N a) (∏ i ∈ s, N i)
    omega

end RatVec

open RatVec in
/-- **Sizes of a product.** `ratBits (x y) ≤ ratBits x + ratBits y`, and likewise for the digit
counts. -/
theorem sizes_rat_mul {w : ℕ} (hw : 2 ≤ w) (x y : ℚ) :
    ratBits (x * y) ≤ ratBits x + ratBits y ∧
      ratDigits w (x * y) ≤ ratDigits w x + ratDigits w y := by
  obtain ⟨hd, hn⟩ := num_den_mul_le x y
  have h₁ := Nat.log_mono_right (b := 2) hd
  have h₂ := Nat.log_mono_right (b := 2) hn
  have h₃ := log_mul_le x.den y.den
  have h₄ := log_mul_le x.num.natAbs y.num.natAbs
  have k₁ : digitLen w (x * y).den ≤ digitLen w (x.den * y.den) := digitLen_mono hd
  have k₂ : digitLen w (x * y).num.natAbs ≤ digitLen w (x.num.natAbs * y.num.natAbs) :=
    digitLen_mono hn
  have k₃ := NatMul.digitLen_mul_le hw x.den y.den
  have k₄ := NatMul.digitLen_mul_le hw x.num.natAbs y.num.natAbs
  unfold ratBits ratDigits
  omega

open RatVec in
/-- **Sizes of a dot product.** The bit lengths of the numerator and the denominator of
`Σ_{i ∈ s} xᵢ yᵢ` are together at most twice the total bit lengths of the factors, plus `3`; its
digit counts are at most twice the total digit counts of the factors plus the number of terms,
plus `2`. -/
theorem sizes_dot {w : ℕ} (hw : 2 ≤ w) {ι : Type*} (s : Finset ι) (x y : ι → ℚ) :
    ratBits (∑ i ∈ s, x i * y i) ≤ 2 * ∑ i ∈ s, (ratBits (x i) + ratBits (y i)) + 3 ∧
    ratDigits w (∑ i ∈ s, x i * y i) ≤
      2 * ∑ i ∈ s, (ratDigits w (x i) + ratDigits w (y i)) + s.card + 2 := by
  obtain ⟨hd, hn⟩ := num_den_dot_le s x y
  set N := ∑ i ∈ s, (x i).num.natAbs * (y i).num.natAbs with hN
  set D := ∏ i ∈ s, ((x i).den * (y i).den) with hD
  -- bit lengths
  have b₁ := Nat.log_mono_right (b := 2) hd
  have b₂ := Nat.log_mono_right (b := 2) hn
  have b₃ := log_mul_le N D
  have b₄ : Nat.log 2 N + 1 ≤
      ∑ i ∈ s, (Nat.log 2 (x i).num.natAbs + 1 + (Nat.log 2 (y i).num.natAbs + 1)) + 1 :=
    (log_sum_le s _).trans (Nat.add_le_add_right
      (Finset.sum_le_sum fun i _ => log_mul_le _ _) _)
  have b₅ : Nat.log 2 D + 1 ≤
      ∑ i ∈ s, (Nat.log 2 (x i).den + 1 + (Nat.log 2 (y i).den + 1)) + 1 :=
    (log_prod_le s _).trans (Nat.add_le_add_right
      (Finset.sum_le_sum fun i _ => log_mul_le _ _) _)
  have b₆ : ∑ i ∈ s, (Nat.log 2 (x i).num.natAbs + 1 + (Nat.log 2 (y i).num.natAbs + 1)) +
      2 * ∑ i ∈ s, (Nat.log 2 (x i).den + 1 + (Nat.log 2 (y i).den + 1)) ≤
      2 * ∑ i ∈ s, (ratBits (x i) + ratBits (y i)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    unfold ratBits
    omega
  -- digit counts
  have k₁ : digitLen w (∑ i ∈ s, x i * y i).den ≤ digitLen w D := digitLen_mono hd
  have k₂ : digitLen w (∑ i ∈ s, x i * y i).num.natAbs ≤ digitLen w (N * D) := digitLen_mono hn
  have k₃ := NatMul.digitLen_mul_le hw N D
  have k₄ : digitLen w N ≤
      ∑ i ∈ s, (digitLen w (x i).num.natAbs + digitLen w (y i).num.natAbs) + s.card :=
    (digitLen_sum_le hw s _).trans (Nat.add_le_add_right
      (Finset.sum_le_sum fun i _ => NatMul.digitLen_mul_le hw _ _) _)
  have k₅ : digitLen w D ≤ ∑ i ∈ s, (digitLen w (x i).den + digitLen w (y i).den) + 1 :=
    (digitLen_prod_le hw s _).trans (Nat.add_le_add_right
      (Finset.sum_le_sum fun i _ => NatMul.digitLen_mul_le hw _ _) _)
  have k₆ : ∑ i ∈ s, (digitLen w (x i).num.natAbs + digitLen w (y i).num.natAbs) +
      2 * ∑ i ∈ s, (digitLen w (x i).den + digitLen w (y i).den) ≤
      2 * ∑ i ∈ s, (ratDigits w (x i) + ratDigits w (y i)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    unfold ratDigits
    omega
  unfold ratBits at b₆ ⊢
  unfold ratDigits at k₆ ⊢
  constructor <;> omega

/-! ### Partial dot products -/

namespace RatVec

/-- The entry `i` of `v`, and `0` past its end. -/
def vget {k : ℕ} (v : Fin k → ℚ) (i : ℕ) : ℚ := if h : i < k then v ⟨i, h⟩ else 0

/-- The partial dot product `Σ_{i < j} uᵢ vᵢ`. -/
def dotPrefix {k : ℕ} (u v : Fin k → ℚ) (j : ℕ) : ℚ :=
  ∑ i ∈ Finset.range j, vget u i * vget v i

/-- The empty partial dot product is `0`. -/
theorem dotPrefix_zero {k : ℕ} (u v : Fin k → ℚ) : dotPrefix u v 0 = 0 := by
  simp [dotPrefix]

/-- One more term: `Σ_{i < j + 1} uᵢ vᵢ = Σ_{i < j} uᵢ vᵢ + u_j v_j` for `j < k`. -/
theorem dotPrefix_succ {k : ℕ} (u v : Fin k → ℚ) {j : ℕ} (hj : j < k) :
    dotPrefix u v (j + 1) = dotPrefix u v j + u ⟨j, hj⟩ * v ⟨j, hj⟩ := by
  rw [dotPrefix, Finset.sum_range_succ, vget, vget, dite_eq_left hj, dite_eq_left hj]
  rfl

/-- The full partial dot product is the dot product. -/
theorem dotPrefix_full {k : ℕ} (u v : Fin k → ℚ) : dotPrefix u v k = u ⬝ᵥ v := by
  rw [dotPrefix, dotProduct, ← Fin.sum_univ_eq_sum_range (fun i => vget u i * vget v i) k]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [vget, dite_eq_left i.2]

/-- **Sizes of the partial dot products.** If every entry of `u` and `v` has at most `β` bits and
`ℓ` digits (numerator and denominator together), then for `j ≤ k` the partial dot product
`Σ_{i < j} uᵢ vᵢ` has at most `4 β j + 3` bits and `(4 ℓ + 1) j + 2` digits. -/
theorem sizes_dotPrefix {w : ℕ} (hw : 2 ≤ w) {k : ℕ} {u v : Fin k → ℚ} {β ℓ j : ℕ} (hj : j ≤ k)
    (hub : ∀ i, ratBits (u i) ≤ β) (hud : ∀ i, ratDigits w (u i) ≤ ℓ)
    (hvb : ∀ i, ratBits (v i) ≤ β) (hvd : ∀ i, ratDigits w (v i) ≤ ℓ) :
    ratBits (dotPrefix u v j) ≤ 4 * β * j + 3 ∧
      ratDigits w (dotPrefix u v j) ≤ (4 * ℓ + 1) * j + 2 := by
  obtain ⟨h₁, h₂⟩ := sizes_dot hw (Finset.range j) (vget u) (vget v)
  have e₁ : ∑ i ∈ Finset.range j, (ratBits (vget u i) + ratBits (vget v i)) ≤ j * (2 * β) := by
    have := Finset.sum_le_card_nsmul (Finset.range j)
      (fun i => ratBits (vget u i) + ratBits (vget v i)) (2 * β) fun i hi => by
        have hi' : i < k := lt_of_lt_of_le (Finset.mem_range.1 hi) hj
        simp only [vget, dite_eq_left hi']
        have := hub ⟨i, hi'⟩
        have := hvb ⟨i, hi'⟩
        omega
    simpa using this
  have e₂ : ∑ i ∈ Finset.range j, (ratDigits w (vget u i) + ratDigits w (vget v i)) ≤
      j * (2 * ℓ) := by
    have := Finset.sum_le_card_nsmul (Finset.range j)
      (fun i => ratDigits w (vget u i) + ratDigits w (vget v i)) (2 * ℓ) fun i hi => by
        have hi' : i < k := lt_of_lt_of_le (Finset.mem_range.1 hi) hj
        simp only [vget, dite_eq_left hi']
        have := hud ⟨i, hi'⟩
        have := hvd ⟨i, hi'⟩
        omega
    simpa using this
  rw [Finset.card_range] at h₂
  have e₃ : 2 * (j * (2 * β)) = 4 * β * j := by ring
  have e₄ : 2 * (j * (2 * ℓ)) + j = (4 * ℓ + 1) * j := by ring
  constructor
  · unfold dotPrefix; omega
  · unfold dotPrefix; omega

/-- For `j ≤ k`, `4 β j + 3 + 2 β ≤ 4 (β + 1) (k + 1)`: the bits of a partial sum and a
product. -/
theorem add_bits_le {β j k : ℕ} (hj : j ≤ k) : 4 * β * j + 3 + 2 * β ≤ 4 * (β + 1) * (k + 1) := by
  nlinarith

/-- For `j ≤ k`, `(4 ℓ + 1) j + 2 + 2 ℓ ≤ 4 (ℓ + 1) (k + 1)`: the digits of a partial sum and a
product. -/
theorem add_digits_le {ℓ j k : ℕ} (hj : j ≤ k) :
    (4 * ℓ + 1) * j + 2 + 2 * ℓ ≤ 4 * (ℓ + 1) * (k + 1) := by
  nlinarith

/-! ### Pointer arrays and frames -/

/-- A pointer array of rationals at `p`: the cell `p + 1 + i` holds a pointer to the rational
`v i`, and all cells lie below `f`. A vector (`VecAt`) is its length cell followed by a pointer
array, and the row `i` of a matrix (`MatAt`) is the pointer array at `p + 1 + i l`. -/
def PtrsAt (w : ℕ) (m : ℕ → ℕ) (p : ℕ) {k : ℕ} (v : Fin k → ℚ) (f : ℕ) : Prop :=
  p + k < f ∧ ∀ i : Fin k, RatAt w m (m (p + 1 + i)) (v i) f

/-- A pointer array stays valid when memory below the bound is unchanged. -/
theorem PtrsAt.mono_mem {w : ℕ} {m m' : ℕ → ℕ} {p k f : ℕ} {v : Fin k → ℚ}
    (h : PtrsAt w m p v f) (hm : ∀ a < f, m' a = m a) : PtrsAt w m' p v f := by
  refine ⟨h.1, fun i => ?_⟩
  rw [hm (p + 1 + i) (by have := i.2; have := h.1; omega)]
  exact (h.2 i).mono_mem hm

/-- Raising the bound keeps a pointer array valid. -/
theorem PtrsAt.mono {w : ℕ} {m : ℕ → ℕ} {p k f f' : ℕ} {v : Fin k → ℚ}
    (h : PtrsAt w m p v f) (hf : f ≤ f') : PtrsAt w m p v f' :=
  ⟨by have := h.1; omega, fun i => (h.2 i).mono hf⟩

/-- Raising the bound keeps a vector valid. -/
theorem vecAt_mono {w : ℕ} {m : ℕ → ℕ} {p k f f' : ℕ} {v : Fin k → ℚ} (h : VecAt w m p v f)
    (hf : f ≤ f') : VecAt w m p v f' :=
  ⟨by have := h.1; omega, h.2.1, fun i => (h.2.2 i).mono hf⟩

/-- Raising the bound keeps a matrix valid. -/
theorem matAt_mono {w : ℕ} {m : ℕ → ℕ} {p k l f f' : ℕ} {A : Matrix (Fin k) (Fin l) ℚ}
    (h : MatAt w m p A f) (hf : f ≤ f') : MatAt w m p A f' :=
  ⟨by have := h.1; omega, h.2.1, h.2.2.1, fun i j => (h.2.2.2 i j).mono hf⟩

/-- A vector is its length cell followed by a pointer array. -/
theorem ptrsAt_of_vecAt {w : ℕ} {m : ℕ → ℕ} {p k f : ℕ} {v : Fin k → ℚ}
    (h : VecAt w m p v f) : PtrsAt w m p v f :=
  ⟨h.1, h.2.2⟩

/-- The row `i` of a matrix at `p` is the pointer array at `p + 1 + i l`. -/
theorem ptrsAt_row {w : ℕ} {m : ℕ → ℕ} {p k l f : ℕ} {A : Matrix (Fin k) (Fin l) ℚ}
    (h : MatAt w m p A f) (i : Fin k) : PtrsAt w m (p + 1 + i * l) (A i) f := by
  obtain ⟨hp, -, -, hA⟩ := h
  have hi : (i : ℕ) * l + l ≤ k * l := by
    have := Nat.mul_le_mul_right l (Nat.succ_le_of_lt i.2)
    rwa [Nat.succ_mul] at this
  refine ⟨by omega, fun j => ?_⟩
  have e : p + 1 + i * l + 1 + j = p + 2 + (i * l + j) := by omega
  rw [e]
  exact hA i j

/-- A write below a rational whose two pointers point at or above it keeps it valid. -/
theorem ratAt_update_of_lt {w : ℕ} {m : ℕ → ℕ} {p f a v : ℕ} {q : ℚ} (h : RatAt w m p q f)
    (h₀ : p ≤ m p) (h₁ : p ≤ m (p + 1)) (ha : a < p) :
    RatAt w (Function.update m a v) p q f := by
  obtain ⟨hp, hn, hd⟩ := h
  refine ⟨hp, ?_, ?_⟩
  · rw [Function.update_of_ne (by omega)]
    exact hn.update_of_lt (by omega)
  · rw [Function.update_of_ne (by omega)]
    exact NatAt.update_of_lt hd (by omega)

/-- **The rational `0`.** The six cells `[p + 2, p + 4, 0, 0, 1, 1]` at `p` store `0`: pointers
to the integer `0` (sign `0`, empty block) at `p + 2` and to the block `[1, 1]` at `p + 4`. -/
theorem ratAt_zero {w : ℕ} (hw : 2 ≤ w) {m : ℕ → ℕ} {p f : ℕ} (h₀ : m p = p + 2)
    (h₁ : m (p + 1) = p + 4) (h₂ : m (p + 2) = 0) (h₃ : m (p + 3) = 0) (h₄ : m (p + 4) = 1)
    (h₅ : m (p + 5) = 1) (hf : p + 6 ≤ f) : RatAt w m p 0 f := by
  refine ⟨by omega, ?_, ?_⟩
  · rw [h₀, Rat.num_zero]
    refine ⟨by rw [h₂]; rfl, ?_⟩
    rw [Int.natAbs_zero]
    exact ⟨holds_zero h₃, by unfold blockEnd; rw [digitLen_zero]; omega⟩
  · rw [h₁, Rat.den_zero]
    refine ⟨NatAddBit.holds_one hw h₄ (by rw [show p + 4 + 1 = p + 5 by omega]; exact h₅), ?_⟩
    unfold blockEnd
    rw [NatAddBit.digitLen_one hw]
    omega

/-- Two registers with values on either side of `c` differ. -/
theorem fin_ne_of_lt {n c : ℕ} {j i : Fin n} (hj : c ≤ j.val) (hi : i.val < c) : j ≠ i :=
  fun h => by rw [h] at hj; omega

/-! #### Monotonicity of the costs of the rational routines -/

/-- `RatMul.time` is monotone. -/
theorem ratMul_time_mono {n n' l l' : ℕ} (hn : n ≤ n') (hl : l ≤ l') :
    RatMul.time n l ≤ RatMul.time n' l' := by
  unfold RatMul.time
  gcongr

/-- `RatMul.alloc` is monotone. -/
theorem ratMul_alloc_mono {n n' l l' : ℕ} (hn : n ≤ n') (hl : l ≤ l') :
    RatMul.alloc n l ≤ RatMul.alloc n' l' := by
  unfold RatMul.alloc
  gcongr

/-- `RatAdd.time` is monotone. -/
theorem ratAdd_time_mono {n n' l l' : ℕ} (hn : n ≤ n') (hl : l ≤ l') :
    RatAdd.time n l ≤ RatAdd.time n' l' := by
  unfold RatAdd.time
  gcongr

/-- `RatAdd.alloc` is monotone. -/
theorem ratAdd_alloc_mono {n n' l l' : ℕ} (hn : n ≤ n') (hl : l ≤ l') :
    RatAdd.alloc n l ≤ RatAdd.alloc n' l' := by
  unfold RatAdd.alloc
  gcongr

end RatVec

/-! ### Dot products -/

namespace RatDot

open RatVec

/-- The first operand of the rational routines (bank register `RatArith.pa`). -/
abbrev rPa : Fin 90 := 57
/-- The second operand of the rational routines (bank register `RatArith.pb`). -/
abbrev rPb : Fin 90 := 58
/-- The radix of the rational routines (bank register `RatArith.beta`). -/
abbrev rBeta : Fin 90 := 59
/-- The half width of the rational routines (bank register `RatArith.half`). -/
abbrev rHalf : Fin 90 := 60
/-- The frontier of the rational routines (bank register `RatArith.frontier`). -/
abbrev rFrontier : Fin 90 := 61
/-- The result of the rational routines (bank register `RatArith.res`). -/
abbrev rRes : Fin 90 := 62
/-- Address of the first vector (`program`) or pointer array (`core`) (preserved). -/
abbrev pa : Fin 90 := 77
/-- Address of the second vector or pointer array (preserved). -/
abbrev pb : Fin 90 := 78
/-- The length `k`: an input of `core` (preserved), read from the first vector by `program`. -/
abbrev len : Fin 90 := 79
/-- The radix (preserved). -/
abbrev beta : Fin 90 := 80
/-- The half width `w / 2` (preserved). -/
abbrev half : Fin 90 := 81
/-- The frontier. -/
abbrev frontier : Fin 90 := 82
/-- The result: the address of the two pointer cells of the dot product, the initial frontier. -/
abbrev res : Fin 90 := 83
/-- Constant one. -/
abbrev one : Fin 90 := 84
/-- The loop index. -/
abbrev idx : Fin 90 := 85
/-- The address of the partial sum. -/
abbrev acc : Fin 90 := 86
/-- The address of the current product. -/
abbrev prod : Fin 90 := 87
/-- Scratch. -/
abbrev sa : Fin 90 := 88
/-- Scratch. -/
abbrev sb : Fin 90 := 89

/-- One round: the pointers to `u_j` and `v_j`, the product `u_j v_j` (`RatMul`) and the sum of
the partial sum and the product (`RatAdd`), which becomes the partial sum. -/
def body : Code .standard 90 := ram[
  sa ← pa + one; sa ← sa + idx; sa ← *sa; rPa ← sa;
  sb ← pb + one; sb ← sb + idx; sb ← *sb; rPb ← sb;
  rBeta ← beta; rHalf ← half; rFrontier ← frontier;
  ⟪RatMul.program.rename (natBank (by norm_num))⟫;
  prod ← rRes; frontier ← rFrontier;
  rPa ← acc; rPb ← prod; rBeta ← beta; rHalf ← half; rFrontier ← frontier;
  ⟪RatAdd.program.rename (natBank (by norm_num))⟫;
  acc ← rRes; frontier ← rFrontier; idx ← idx + one ]

/-- Reserve the two pointer cells at the frontier `f`, write the rational `0` (`ratAt_zero`) in
the six cells after them as the first partial sum, run `body` for `j = 0, …, k - 1`, and copy the
two pointer cells of the last partial sum into the reserved cells. -/
def core : Code .standard 90 := ram[
  one ← #1; res ← frontier; sa ← one + one; frontier ← frontier + sa;
  acc ← frontier; sa ← acc + sa; *acc ← sa; sb ← #0; *sa ← sb; sa ← sa + one; *sa ← sb;
  sa ← sa + one; sb ← acc + one; *sb ← sa; *sa ← one; sa ← sa + one; *sa ← one;
  sa ← sa + one; frontier ← sa; idx ← #0;
  while idx < len do [ ⟪body⟫ ];
  sb ← *acc; *res ← sb; sa ← acc + one; sb ← *sa; sa ← res + one; *sa ← sb ]

/-- Read the length of the first vector, then run `core` on the two pointer arrays. -/
def program : Code .standard 90 := ram[ len ← *pa; ⟪core⟫ ]

/-- The instruction bound of one round, for entries of at most `β` bits and `ℓ` digits. -/
def bodyTime (k β ℓ : ℕ) : ℕ :=
  RatMul.time (2 * (β + 1)) (2 * (ℓ + 1)) +
    RatAdd.time (4 * (β + 1) * (k + 1)) (4 * (ℓ + 1) * (k + 1)) + 21

/-- The cells allocated by one round, for entries of at most `β` bits and `ℓ` digits. -/
def bodyAlloc (k β ℓ : ℕ) : ℕ :=
  RatMul.alloc (2 * (β + 1)) (2 * (ℓ + 1)) +
    RatAdd.alloc (4 * (β + 1) * (k + 1)) (4 * (ℓ + 1) * (k + 1))

/-- The instruction bound of `core`, for length `k` and entries of at most `β` bits and `ℓ`
digits. -/
def coreTime (k β ℓ : ℕ) : ℕ := k * (bodyTime k β ℓ + 2) + 28

/-- The instruction bound of `program`. -/
def time (k β ℓ : ℕ) : ℕ := coreTime k β ℓ + 1

/-- The cells allocated at the frontier by `core` and `program`: the two pointer cells, the
rational `0`, and `k` rounds. -/
def alloc (k β ℓ : ℕ) : ℕ := k * bodyAlloc k β ℓ + 8

/-- The invariant of the loop of `core` after `j` rounds, for the initial data `x`, the initial
frontier `f` and the cells `A` allocated by a round: the registers, the partial sum
`Σ_{i < j} uᵢ vᵢ` at the address in `acc` (with its two pointers above it), the frontier, and the
memory below `f`. -/
def Inv (w : ℕ) (x : Data 90) {k : ℕ} (u v : Fin k → ℚ) (f A j : ℕ) (y : Data 90) : Prop :=
  y.regs pa = x.regs pa ∧ y.regs pb = x.regs pb ∧ y.regs len = k ∧ y.regs beta = radix w ∧
    y.regs half = w / 2 ∧ y.regs res = f ∧ y.regs one = 1 ∧ f + 2 ≤ y.regs acc ∧
    y.regs acc + 2 ≤ y.mem (y.regs acc) ∧ y.regs acc + 2 ≤ y.mem (y.regs acc + 1) ∧
    RatAt w y.mem (y.regs acc) (dotPrefix u v j) (y.regs frontier) ∧
    y.regs frontier ≤ f + 8 + j * A ∧ (∀ a < f, y.mem a = x.mem a)

/-- **One round.** From the invariant after `j < k` rounds, `body` reaches the invariant after
`j + 1` rounds within `bodyTime k β ℓ` instructions. -/
theorem body_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 90) {k : ℕ} {u v : Fin k → ℚ} {f β ℓ : ℕ}
    (hpa : PtrsAt w x.mem (x.regs pa) u f) (hpb : PtrsAt w x.mem (x.regs pb) v f)
    (hub : ∀ i, ratBits (u i) ≤ β) (hud : ∀ i, ratDigits w (u i) ≤ ℓ)
    (hvb : ∀ i, ratBits (v i) ≤ β) (hvd : ∀ i, ratDigits w (v i) ≤ ℓ)
    (hfit : Fits w (f + alloc k β ℓ)) (y : Data 90)
    (hy : Inv w x u v f (bodyAlloc k β ℓ) (y.regs idx) y) (hlt : y.regs idx < k) :
    ∃ z, ExecWithin w body y z (bodyTime k β ℓ) ∧
      Inv w x u v f (bodyAlloc k β ℓ) (y.regs idx + 1) z ∧ z.regs idx = y.regs idx + 1 := by
  obtain ⟨j, hj⟩ : ∃ j, y.regs idx = j := ⟨_, rfl⟩
  rw [hj] at hy hlt ⊢
  obtain ⟨g_pa, g_pb, g_len, g_beta, g_half, g_res, g_one, hfA, hA0, hA1, hR, hF, hmem⟩ := hy
  obtain ⟨A, hA⟩ : ∃ A, y.regs acc = A := ⟨_, rfl⟩
  obtain ⟨F, hFr⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
  rw [hA] at hfA hA0 hA1 hR
  rw [hFr] at hR hF
  obtain ⟨pA, hpA⟩ : ∃ p, x.regs pa = p := ⟨_, rfl⟩
  obtain ⟨pB, hpB⟩ : ∃ p, x.regs pb = p := ⟨_, rfl⟩
  rw [hpA] at hpa g_pa
  rw [hpB] at hpb g_pb
  have hAF : A + 1 < F := hR.1
  -- the operands
  have hpa' := (hpa.mono_mem hmem).mono (show f ≤ F by omega)
  have hpb' := (hpb.mono_mem hmem).mono (show f ≤ F by omega)
  have hRu : RatAt w y.mem (y.mem (pA + 1 + j)) (u ⟨j, hlt⟩) F := hpa'.2 ⟨j, hlt⟩
  have hRv : RatAt w y.mem (y.mem (pB + 1 + j)) (v ⟨j, hlt⟩) F := hpb'.2 ⟨j, hlt⟩
  -- the sizes
  obtain ⟨hSb, hSd⟩ := sizes_dotPrefix (j := j) hw (Nat.le_of_lt hlt) hub hud hvb hvd
  obtain ⟨hPb, hPd⟩ := sizes_rat_mul hw (u ⟨j, hlt⟩) (v ⟨j, hlt⟩)
  have hub' := hub ⟨j, hlt⟩
  have hud' := hud ⟨j, hlt⟩
  have hvb' := hvb ⟨j, hlt⟩
  have hvd' := hvd ⟨j, hlt⟩
  have c₁ := add_bits_le (β := β) (Nat.le_of_lt hlt)
  have c₂ := add_digits_le (ℓ := ℓ) (Nat.le_of_lt hlt)
  have htm := ratMul_time_mono
    (show ratBits (u ⟨j, hlt⟩) + ratBits (v ⟨j, hlt⟩) ≤ 2 * (β + 1) by omega)
    (show ratDigits w (u ⟨j, hlt⟩) + ratDigits w (v ⟨j, hlt⟩) ≤ 2 * (ℓ + 1) by omega)
  have ham := ratMul_alloc_mono
    (show ratBits (u ⟨j, hlt⟩) + ratBits (v ⟨j, hlt⟩) ≤ 2 * (β + 1) by omega)
    (show ratDigits w (u ⟨j, hlt⟩) + ratDigits w (v ⟨j, hlt⟩) ≤ 2 * (ℓ + 1) by omega)
  have hta := ratAdd_time_mono
    (show ratBits (dotPrefix u v j) + ratBits (u ⟨j, hlt⟩ * v ⟨j, hlt⟩) ≤
      4 * (β + 1) * (k + 1) by omega)
    (show ratDigits w (dotPrefix u v j) + ratDigits w (u ⟨j, hlt⟩ * v ⟨j, hlt⟩) ≤
      4 * (ℓ + 1) * (k + 1) by omega)
  have haa := ratAdd_alloc_mono
    (show ratBits (dotPrefix u v j) + ratBits (u ⟨j, hlt⟩ * v ⟨j, hlt⟩) ≤
      4 * (β + 1) * (k + 1) by omega)
    (show ratDigits w (dotPrefix u v j) + ratDigits w (u ⟨j, hlt⟩ * v ⟨j, hlt⟩) ≤
      4 * (ℓ + 1) * (k + 1) by omega)
  have hba : bodyAlloc k β ℓ = RatMul.alloc (2 * (β + 1)) (2 * (ℓ + 1)) +
      RatAdd.alloc (4 * (β + 1) * (k + 1)) (4 * (ℓ + 1) * (k + 1)) := rfl
  have hbt : bodyTime k β ℓ = RatMul.time (2 * (β + 1)) (2 * (ℓ + 1)) +
      RatAdd.time (4 * (β + 1) * (k + 1)) (4 * (ℓ + 1) * (k + 1)) + 21 := rfl
  have hca : alloc k β ℓ = k * bodyAlloc k β ℓ + 8 := rfl
  have hjA : (j + 1) * bodyAlloc k β ℓ ≤ k * bodyAlloc k β ℓ := Nat.mul_le_mul_right _ hlt
  have hsA : (j + 1) * bodyAlloc k β ℓ = j * bodyAlloc k β ℓ + bodyAlloc k β ℓ :=
    Nat.succ_mul _ _
  have hpk : pA + k < f := hpa.1
  have hpk' : pB + k < f := hpb.1
  have h1 : Fits w 1 := fits_one (by omega)
  unfold body
  wram_exec [g_pa, g_pb, g_one, hj, g_beta, g_half, hFr]
  refine WP.name fun x₁ hx₁ => ?_
  -- 1. the product `u_j v_j` at `F`
  have em₁ : x₁.mem = y.mem := by subst hx₁; rfl
  have e₁ : x₁.regs rPa = y.mem (pA + 1 + j) := by subst hx₁; wram_simp
  have e₂ : x₁.regs rPb = y.mem (pB + 1 + j) := by subst hx₁; wram_simp
  have e₃ : x₁.regs rBeta = radix w := by subst hx₁; wram_simp
  have e₄ : x₁.regs rHalf = w / 2 := by subst hx₁; wram_simp
  have e₅ : x₁.regs rFrontier = F := by subst hx₁; wram_simp
  have g₁ : ∀ r : Fin 90, 77 ≤ r.val → r ≠ sa → r ≠ sb → x₁.regs r = y.regs r := by
    intro r hr h₁ h₂
    have n₁ : r ≠ rPa := fin_ne_of_lt hr (by decide)
    have n₂ : r ≠ rPb := fin_ne_of_lt hr (by decide)
    have n₃ : r ≠ rBeta := fin_ne_of_lt hr (by decide)
    have n₄ : r ≠ rHalf := fin_ne_of_lt hr (by decide)
    have n₅ : r ≠ rFrontier := fin_ne_of_lt hr (by decide)
    subst hx₁; wram_simp
  wram_call (RatMul.exec hw (x₁.comap (natBank (k := 77) (n := 90) (by norm_num)))
    (q₁ := u ⟨j, hlt⟩) (q₂ := v ⟨j, hlt⟩) (f := F) e₃ e₄ e₅
    (by show RatAt w x₁.mem (x₁.regs rPa) _ F; rw [e₁, em₁]; exact hRu)
    (by show RatAt w x₁.mem (x₁.regs rPb) _ F; rw [e₂, em₁]; exact hRv)
    (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₁ ⟨⟨hres₁, hR₁, -, -, hhi₁, hmem₁, -, -, -, -⟩, hout₁⟩
  have hres₁' : y₁.regs rRes = F := hres₁
  obtain ⟨F₁, hF₁⟩ : ∃ F', y₁.regs rFrontier = F' := ⟨_, rfl⟩
  have hR₁' : RatAt w y₁.mem F (u ⟨j, hlt⟩ * v ⟨j, hlt⟩) F₁ := hF₁ ▸ hR₁
  have hhi₁' : F₁ ≤ F + RatMul.alloc (ratBits (u ⟨j, hlt⟩) + ratBits (v ⟨j, hlt⟩))
      (ratDigits w (u ⟨j, hlt⟩) + ratDigits w (v ⟨j, hlt⟩)) := hF₁ ▸ hhi₁
  have hFF₁ : F + 1 < F₁ := hR₁'.1
  have k₁ : ∀ r : Fin 90, 77 ≤ r.val → y₁.regs r = x₁.regs r :=
    fun r hr => hout₁ r (natBank_ne _ hr)
  have y₁acc : y₁.regs acc = A := by
    rw [k₁ acc (by decide), g₁ acc (by decide) (by decide) (by decide), hA]
  have y₁beta : y₁.regs beta = radix w := by
    rw [k₁ beta (by decide), g₁ beta (by decide) (by decide) (by decide), g_beta]
  have y₁half : y₁.regs half = w / 2 := by
    rw [k₁ half (by decide), g₁ half (by decide) (by decide) (by decide), g_half]
  wram_exec [hres₁', hF₁, y₁acc, y₁beta, y₁half]
  refine WP.name fun x₂ hx₂ => ?_
  -- 2. the new partial sum at `F₁`
  have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
  have e₆ : x₂.regs rPa = A := by subst hx₂; wram_simp
  have e₇ : x₂.regs rPb = F := by subst hx₂; wram_simp
  have e₈ : x₂.regs rBeta = radix w := by subst hx₂; wram_simp
  have e₉ : x₂.regs rHalf = w / 2 := by subst hx₂; wram_simp
  have e₁₀ : x₂.regs rFrontier = F₁ := by subst hx₂; wram_simp
  have g₂ : ∀ r : Fin 90, 77 ≤ r.val → r ≠ prod → r ≠ frontier → x₂.regs r = y₁.regs r := by
    intro r hr h₁ h₂
    have n₁ : r ≠ rPa := fin_ne_of_lt hr (by decide)
    have n₂ : r ≠ rPb := fin_ne_of_lt hr (by decide)
    have n₃ : r ≠ rBeta := fin_ne_of_lt hr (by decide)
    have n₄ : r ≠ rHalf := fin_ne_of_lt hr (by decide)
    have n₅ : r ≠ rFrontier := fin_ne_of_lt hr (by decide)
    subst hx₂; wram_simp
  have hRS : RatAt w y₁.mem A (dotPrefix u v j) F₁ :=
    (hR.mono_mem fun a ha => by rw [hmem₁ a ha, em₁]).mono (by omega)
  wram_call (RatAdd.exec hw (x₂.comap (natBank (k := 77) (n := 90) (by norm_num)))
    (q₁ := dotPrefix u v j) (q₂ := u ⟨j, hlt⟩ * v ⟨j, hlt⟩) (f := F₁) e₈ e₉ e₁₀
    (by show RatAt w x₂.mem (x₂.regs rPa) _ F₁; rw [e₆, em₂]; exact hRS)
    (by show RatAt w x₂.mem (x₂.regs rPb) _ F₁; rw [e₇, em₂]; exact hR₁')
    (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₂ ⟨⟨hres₂, hR₂, hp₂, hq₂, hhi₂, hmem₂, -, -, -, -⟩, hout₂⟩
  have hres₂' : y₂.regs rRes = F₁ := hres₂
  obtain ⟨F₂, hF₂⟩ : ∃ F', y₂.regs rFrontier = F' := ⟨_, rfl⟩
  have hR₂' : RatAt w y₂.mem F₁ (dotPrefix u v j + u ⟨j, hlt⟩ * v ⟨j, hlt⟩) F₂ := hF₂ ▸ hR₂
  have hhi₂' : F₂ ≤ F₁ + RatAdd.alloc
      (ratBits (dotPrefix u v j) + ratBits (u ⟨j, hlt⟩ * v ⟨j, hlt⟩))
      (ratDigits w (dotPrefix u v j) + ratDigits w (u ⟨j, hlt⟩ * v ⟨j, hlt⟩)) := hF₂ ▸ hhi₂
  have k₂ : ∀ r : Fin 90, 77 ≤ r.val → y₂.regs r = x₂.regs r :=
    fun r hr => hout₂ r (natBank_ne _ hr)
  have kz : ∀ r : Fin 90, 77 ≤ r.val → r ≠ sa → r ≠ sb → r ≠ prod → r ≠ frontier →
      y₂.regs r = y.regs r := by
    intro r hr h₁ h₂ h₃ h₄
    rw [k₂ r hr, g₂ r hr h₃ h₄, k₁ r hr, g₁ r hr h₁ h₂]
  have y₂one : y₂.regs one = 1 := by
    rw [kz one (by decide) (by decide) (by decide) (by decide) (by decide), g_one]
  have y₂idx : y₂.regs idx = j := by
    rw [kz idx (by decide) (by decide) (by decide) (by decide) (by decide), hj]
  have hj1 : Fits w (j + 1) := hfit.of_le (by omega)
  wram_exec [hres₂', hF₂, y₂one, y₂idx]
  unfold Inv
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun a ha => ?_⟩, by wram_simp⟩
  · wram_simp
    rw [kz pa (by decide) (by decide) (by decide) (by decide) (by decide), g_pa, hpA]
  · wram_simp
    rw [kz pb (by decide) (by decide) (by decide) (by decide) (by decide), g_pb, hpB]
  · wram_simp
    rw [kz len (by decide) (by decide) (by decide) (by decide) (by decide), g_len]
  · wram_simp
    rw [kz beta (by decide) (by decide) (by decide) (by decide) (by decide), g_beta]
  · wram_simp
    rw [kz half (by decide) (by decide) (by decide) (by decide) (by decide), g_half]
  · wram_simp
    rw [kz res (by decide) (by decide) (by decide) (by decide) (by decide), g_res]
  · wram_simp
    exact y₂one
  · wram_simp
    omega
  · wram_simp
    exact hp₂
  · wram_simp
    exact hq₂
  · wram_simp
    rw [dotPrefix_succ u v hlt]
    exact hR₂'
  · wram_simp
    omega
  · wram_simp
    rw [hmem₂ a (by omega), em₂, hmem₁ a (by omega), em₁, hmem a ha]

/-- **Dot product of pointer arrays.** For `w ≥ 2`, pointer arrays of `u, v : Fin k → ℚ` at `pa`
and `pb` below the frontier `f` (`PtrsAt`), the length `k` in `len`, the radix in `beta`, the half
width `w / 2` in `half`, entries of at most `β` bits and `ℓ` digits (`ratBits`, `ratDigits`), and
the largest address `f + alloc k β ℓ` fitting a word, `core` writes the rational `u ⬝ᵥ v` at `f`
(its two pointer cells at `f`, pointing at or above `f + 2`), leaves `f` in `res` and advances the
frontier past it, at most to `f + alloc k β ℓ`, within `coreTime k β ℓ` instructions. Memory below
`f`, the radix, `half`, `pa`, `pb` and `len` are unchanged. -/
theorem core_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 90) {k : ℕ} {u v : Fin k → ℚ} {f β ℓ : ℕ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hlen : x.regs len = k)
    (hpa : PtrsAt w x.mem (x.regs pa) u f) (hpb : PtrsAt w x.mem (x.regs pb) v f)
    (hub : ∀ i, ratBits (u i) ≤ β) (hud : ∀ i, ratDigits w (u i) ≤ ℓ)
    (hvb : ∀ i, ratBits (v i) ≤ β) (hvd : ∀ i, ratDigits w (v i) ≤ ℓ)
    (hfit : Fits w (f + alloc k β ℓ)) :
    ∃ y, ExecWithin w core x y (coreTime k β ℓ) ∧
      y.regs res = f ∧ RatAt w y.mem f (u ⬝ᵥ v) (y.regs frontier) ∧
      f + 2 ≤ y.mem f ∧ f + 2 ≤ y.mem (f + 1) ∧
      y.regs frontier ≤ f + alloc k β ℓ ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs beta = radix w ∧ y.regs half = w / 2 ∧ y.regs pa = x.regs pa ∧
      y.regs pb = x.regs pb ∧ y.regs len = k := by
  have hca : alloc k β ℓ = k * bodyAlloc k β ℓ + 8 := rfl
  have hct : coreTime k β ℓ = k * (bodyTime k β ℓ + 2) + 28 := rfl
  have h1 : Fits w 1 := fits_one (by omega)
  have h2 : Fits w 2 := (fits_self w).of_le hw
  have hf8 : Fits w (f + 8) := hfit.of_le (by omega)
  unfold core
  wram_exec [hf]
  refine WP.name fun x₀ hx₀ => ?_
  have hx₀i : x₀.regs idx = 0 := by subst hx₀; wram_simp
  have hx₀acc : x₀.regs acc = f + 2 := by subst hx₀; wram_simp
  have hx₀fr : x₀.regs frontier = f + 8 := by subst hx₀; wram_simp
  have c₀ : x₀.mem (f + 2) = f + 2 + 2 := by subst hx₀; wram_simp
  have c₁ : x₀.mem (f + 2 + 1) = f + 2 + 4 := by subst hx₀; wram_simp
  have c₂ : x₀.mem (f + 2 + 2) = 0 := by subst hx₀; wram_simp
  have c₃ : x₀.mem (f + 2 + 3) = 0 := by subst hx₀; wram_simp
  have c₄ : x₀.mem (f + 2 + 4) = 1 := by subst hx₀; wram_simp
  have c₅ : x₀.mem (f + 2 + 5) = 1 := by subst hx₀; wram_simp
  have hx₀P : Inv w x u v f (bodyAlloc k β ℓ) (x₀.regs idx) x₀ := by
    rw [hx₀i]
    unfold Inv
    refine ⟨by subst hx₀; wram_simp, by subst hx₀; wram_simp, by subst hx₀; wram_simp [hlen],
      by subst hx₀; wram_simp [hbeta], by subst hx₀; wram_simp [hhalf],
      by subst hx₀; wram_simp, by subst hx₀; wram_simp, by omega, by rw [hx₀acc, c₀],
      by rw [hx₀acc, c₁]; omega, ?_, by omega, fun a ha => by subst hx₀; wram_simp⟩
    rw [dotPrefix_zero, hx₀acc, hx₀fr]
    exact ratAt_zero hw c₀ c₁ c₂ c₃ c₄ c₅ (by omega)
  obtain ⟨y, hrun, hPy, -⟩ := ExecWithin.loop_count (index := idx) (limit := len) (N := k)
    (body := body) (Inv w x u v f (bodyAlloc k β ℓ)) (fun y hy => hy.2.2.1)
    (body_exec hw x hpa hpb hub hud hvb hvd hfit) (by omega) hx₀P
  rw [hx₀i, Nat.sub_zero] at hrun
  obtain ⟨g_pa, g_pb, g_len, g_beta, g_half, g_res, g_one, hfA, hA0, hA1, hR, hF, hmem⟩ := hPy
  obtain ⟨A, hA⟩ : ∃ A, y.regs acc = A := ⟨_, rfl⟩
  obtain ⟨F, hFr⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
  rw [hA] at hfA hA0 hA1 hR
  rw [hFr] at hR hF
  rw [dotPrefix_full] at hR
  have hAF : A + 1 < F := hR.1
  have hf1 : Fits w (f + 1) := hfit.of_le (by omega)
  have hA1' : Fits w (A + 1) := hfit.of_le (by omega)
  refine WP.of_execWithin hrun ?_
  wram_exec [hA, g_res, g_one]
  refine ⟨?_, ?_, ?_, ?_, ?_, fun a ha => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · wram_simp [g_res]
  · wram_simp [hFr]
    refine ⟨by omega, ?_, ?_⟩
    · rw [Function.update_of_ne (by omega), Function.update_self]
      exact (hR.2.1.update_of_lt (by omega)).update_of_lt (by omega)
    · rw [Function.update_self]
      exact NatAt.update_of_lt (NatAt.update_of_lt hR.2.2 (by omega)) (by omega)
  · wram_simp
    omega
  · wram_simp
    omega
  · wram_simp [hFr]
    omega
  · wram_simp
    exact hmem a ha
  · wram_simp [g_beta]
  · wram_simp [g_half]
  · wram_simp [g_pa]
  · wram_simp [g_pb]
  · wram_simp [g_len]

/-- **Dot product of pointer arrays on renamed registers.** `RatDot.core_exec` for `core` run on
the registers chosen by an injective `g`; the registers outside the image of `g` are unchanged. -/
theorem core_exec_rename {r w : ℕ} (g : Fin 90 → Fin r) (hg : g.Injective) (hw : 2 ≤ w)
    (x : Data r) {k : ℕ} {u v : Fin k → ℚ} {f β ℓ : ℕ}
    (hbeta : x.regs (g beta) = radix w) (hhalf : x.regs (g half) = w / 2)
    (hf : x.regs (g frontier) = f) (hlen : x.regs (g len) = k)
    (hpa : PtrsAt w x.mem (x.regs (g pa)) u f) (hpb : PtrsAt w x.mem (x.regs (g pb)) v f)
    (hub : ∀ i, ratBits (u i) ≤ β) (hud : ∀ i, ratDigits w (u i) ≤ ℓ)
    (hvb : ∀ i, ratBits (v i) ≤ β) (hvd : ∀ i, ratDigits w (v i) ≤ ℓ)
    (hfit : Fits w (f + alloc k β ℓ)) :
    ∃ y, ExecWithin w (core.rename g) x y (coreTime k β ℓ) ∧
      y.regs (g res) = f ∧ RatAt w y.mem f (u ⬝ᵥ v) (y.regs (g frontier)) ∧
      f + 2 ≤ y.mem f ∧ f + 2 ≤ y.mem (f + 1) ∧
      y.regs (g frontier) ≤ f + alloc k β ℓ ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs (g beta) = radix w ∧ y.regs (g half) = w / 2 ∧ y.regs (g pa) = x.regs (g pa) ∧
      y.regs (g pb) = x.regs (g pb) ∧ y.regs (g len) = k ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁⟩, hframe⟩ :=
    ExecWithin.rename_post hg
      (core_exec hw (x.comap g) hbeta hhalf hf hlen hpa hpb hub hud hvb hvd hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, hframe⟩

/-- **Dot product.** For `w ≥ 2`, vectors `u, v : Fin k → ℚ` at `pa` and `pb` below the frontier
`f` (`VecAt`), the radix in `beta`, the half width `w / 2` in `half`, entries of at most `β` bits
and `ℓ` digits, and the largest address `f + alloc k β ℓ` fitting a word, the program writes the
rational `u ⬝ᵥ v = Σᵢ uᵢ vᵢ` (in lowest terms) at `f`, with its two pointers at or above `f + 2`,
leaves `f` in `res` and advances the frontier past it, at most to `f + alloc k β ℓ`, within
`time k β ℓ` instructions. Memory below `f`, the radix, `half`, `pa` and `pb` are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 90) {k : ℕ} {u v : Fin k → ℚ} {f β ℓ : ℕ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hpa : VecAt w x.mem (x.regs pa) u f) (hpb : VecAt w x.mem (x.regs pb) v f)
    (hub : ∀ i, ratBits (u i) ≤ β) (hud : ∀ i, ratDigits w (u i) ≤ ℓ)
    (hvb : ∀ i, ratBits (v i) ≤ β) (hvd : ∀ i, ratDigits w (v i) ≤ ℓ)
    (hfit : Fits w (f + alloc k β ℓ)) :
    ∃ y, ExecWithin w program x y (time k β ℓ) ∧
      y.regs res = f ∧ RatAt w y.mem f (u ⬝ᵥ v) (y.regs frontier) ∧
      f + 2 ≤ y.mem f ∧ f + 2 ≤ y.mem (f + 1) ∧
      y.regs frontier ≤ f + alloc k β ℓ ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs beta = radix w ∧ y.regs half = w / 2 ∧ y.regs pa = x.regs pa ∧
      y.regs pb = x.regs pb := by
  unfold program
  wram_exec [hpa.2.1]
  refine WP.name fun x₁ hx₁ => ?_
  have em : x₁.mem = x.mem := by subst hx₁; rfl
  obtain ⟨y, hy, hres, hR, hp0, hp1, hhi, hmem, hb, hh, hya, hyb, -⟩ :=
    core_exec hw x₁ (u := u) (v := v) (f := f) (β := β) (ℓ := ℓ)
      (by subst hx₁; wram_simp [hbeta]) (by subst hx₁; wram_simp [hhalf])
      (by subst hx₁; wram_simp [hf]) (by subst hx₁; wram_simp [hpa.2.1])
      (by rw [em, show x₁.regs pa = x.regs pa by subst hx₁; wram_simp]
          exact ptrsAt_of_vecAt hpa)
      (by rw [em, show x₁.regs pb = x.regs pb by subst hx₁; wram_simp]
          exact ptrsAt_of_vecAt hpb) hub hud hvb hvd hfit
  refine WP.of_execWithin hy ⟨by unfold time; omega, hres, hR, hp0, hp1, hhi,
    fun a ha => by rw [hmem a ha, em], hb, hh, ?_, ?_⟩
  · rw [hya]; subst hx₁; wram_simp
  · rw [hyb]; subst hx₁; wram_simp

/-- **Dot product on renamed registers.** `RatDot.exec` for the program run on the registers
chosen by an injective `g`; the registers outside the image of `g` are unchanged. -/
theorem exec_rename {r w : ℕ} (g : Fin 90 → Fin r) (hg : g.Injective) (hw : 2 ≤ w) (x : Data r)
    {k : ℕ} {u v : Fin k → ℚ} {f β ℓ : ℕ}
    (hbeta : x.regs (g beta) = radix w) (hhalf : x.regs (g half) = w / 2)
    (hf : x.regs (g frontier) = f)
    (hpa : VecAt w x.mem (x.regs (g pa)) u f) (hpb : VecAt w x.mem (x.regs (g pb)) v f)
    (hub : ∀ i, ratBits (u i) ≤ β) (hud : ∀ i, ratDigits w (u i) ≤ ℓ)
    (hvb : ∀ i, ratBits (v i) ≤ β) (hvd : ∀ i, ratDigits w (v i) ≤ ℓ)
    (hfit : Fits w (f + alloc k β ℓ)) :
    ∃ y, ExecWithin w (program.rename g) x y (time k β ℓ) ∧
      y.regs (g res) = f ∧ RatAt w y.mem f (u ⬝ᵥ v) (y.regs (g frontier)) ∧
      f + 2 ≤ y.mem f ∧ f + 2 ≤ y.mem (f + 1) ∧
      y.regs (g frontier) ≤ f + alloc k β ℓ ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs (g beta) = radix w ∧ y.regs (g half) = w / 2 ∧ y.regs (g pa) = x.regs (g pa) ∧
      y.regs (g pb) = x.regs (g pb) ∧ ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀⟩, hframe⟩ :=
    ExecWithin.rename_post hg
      (exec hw (x.comap g) hbeta hhalf hf hpa hpb hub hud hvb hvd hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, hframe⟩

end RatDot

/-! ### Matrix-vector products -/

namespace MatVec

open RatVec

/-- The first pointer array of `RatDot.core` (bank register `RatDot.pa`). -/
abbrev cPa : Fin 103 := 77
/-- The second pointer array of `RatDot.core` (bank register `RatDot.pb`). -/
abbrev cPb : Fin 103 := 78
/-- The length of `RatDot.core` (bank register `RatDot.len`). -/
abbrev cLen : Fin 103 := 79
/-- The radix of `RatDot.core` (bank register `RatDot.beta`). -/
abbrev cBeta : Fin 103 := 80
/-- The half width of `RatDot.core` (bank register `RatDot.half`). -/
abbrev cHalf : Fin 103 := 81
/-- The frontier of `RatDot.core` (bank register `RatDot.frontier`). -/
abbrev cFrontier : Fin 103 := 82
/-- The result of `RatDot.core` (bank register `RatDot.res`). -/
abbrev cRes : Fin 103 := 83
/-- Address of the matrix (preserved). -/
abbrev pm : Fin 103 := 90
/-- Address of the vector (preserved). -/
abbrev px : Fin 103 := 91
/-- The radix (preserved). -/
abbrev beta : Fin 103 := 92
/-- The half width `w / 2` (preserved). -/
abbrev half : Fin 103 := 93
/-- The frontier. -/
abbrev frontier : Fin 103 := 94
/-- The result: the address of the new vector, the initial frontier. -/
abbrev res : Fin 103 := 95
/-- Constant one. -/
abbrev one : Fin 103 := 96
/-- The number `k` of rows. -/
abbrev rows : Fin 103 := 97
/-- The number `l` of columns. -/
abbrev cols : Fin 103 := 98
/-- The row index. -/
abbrev idx : Fin 103 := 99
/-- The address `p + 1 + i l` of the pointer array of the row `i`. -/
abbrev row : Fin 103 := 100
/-- The address `f + 1 + i` of the pointer cell of the entry `i` of the result. -/
abbrev out : Fin 103 := 101
/-- Scratch. -/
abbrev t : Fin 103 := 102

/-- One round: the dot product of the row `i` with the vector (`RatDot.core` on the pointer array
of the row), whose address goes into the pointer cell `f + 1 + i` of the result. -/
def body : Code .standard 103 := ram[
  cPa ← row; cPb ← px; cLen ← cols; cBeta ← beta; cHalf ← half; cFrontier ← frontier;
  ⟪RatDot.core.rename (natBank (by norm_num))⟫;
  t ← cRes; *out ← t; frontier ← cFrontier;
  row ← row + cols; out ← out + one; idx ← idx + one ]

/-- Read the numbers of rows and columns, reserve the length cell and the `k` pointer cells of the
result at the frontier `f`, and run `body` for the rows `i = 0, …, k - 1`. -/
def program : Code .standard 103 := ram[
  one ← #1; rows ← *pm; t ← pm + one; cols ← *t;
  res ← frontier; *res ← rows; t ← rows + one; frontier ← frontier + t;
  row ← pm + one; out ← res + one; idx ← #0;
  while idx < rows do [ ⟪body⟫ ] ]

/-- The instruction bound, for a `k × l` matrix and entries of at most `β` bits and `ℓ` digits. -/
def time (k l β ℓ : ℕ) : ℕ := k * (RatDot.coreTime l β ℓ + 14) + 13

/-- The cells allocated at the frontier, for a `k × l` matrix and entries of at most `β` bits and
`ℓ` digits: the length cell, the `k` pointer cells and `k` dot products. -/
def alloc (k l β ℓ : ℕ) : ℕ := k + 1 + k * RatDot.alloc l β ℓ

/-- The invariant of the loop after `j` rounds, for the initial data `x`, the initial frontier
`f` and the cells `A` allocated by a round: the registers, the length cell of the result, the
entries `i < j` (each at or above `f + k + 1`, with its two pointers above it), the frontier and
the memory below `f`. -/
def Inv (w : ℕ) (x : Data 103) {k l : ℕ} (M : Matrix (Fin k) (Fin l) ℚ) (v : Fin l → ℚ)
    (f A j : ℕ) (y : Data 103) : Prop :=
  y.regs pm = x.regs pm ∧ y.regs px = x.regs px ∧ y.regs beta = radix w ∧
    y.regs half = w / 2 ∧ y.regs res = f ∧ y.regs one = 1 ∧ y.regs rows = k ∧
    y.regs cols = l ∧ y.regs row = x.regs pm + 1 + j * l ∧ y.regs out = f + 1 + j ∧
    f + k + 1 ≤ y.regs frontier ∧ y.regs frontier ≤ f + k + 1 + j * A ∧ y.mem f = k ∧
    (∀ i : Fin k, (i : ℕ) < j → f + k + 1 ≤ y.mem (f + 1 + i) ∧
      y.mem (f + 1 + i) + 2 ≤ y.mem (y.mem (f + 1 + i)) ∧
      y.mem (f + 1 + i) + 2 ≤ y.mem (y.mem (f + 1 + i) + 1) ∧
      RatAt w y.mem (y.mem (f + 1 + i)) ((M *ᵥ v) i) (y.regs frontier)) ∧
    (∀ a < f, y.mem a = x.mem a)

/-- **One round.** From the invariant after `j < k` rounds, `body` reaches the invariant after
`j + 1` rounds within `RatDot.coreTime l β ℓ + 12` instructions. -/
theorem body_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 103) {k l : ℕ}
    {M : Matrix (Fin k) (Fin l) ℚ} {v : Fin l → ℚ} {f β ℓ : ℕ}
    (hpm : MatAt w x.mem (x.regs pm) M f) (hpx : VecAt w x.mem (x.regs px) v f)
    (hMb : ∀ i j, ratBits (M i j) ≤ β) (hMd : ∀ i j, ratDigits w (M i j) ≤ ℓ)
    (hvb : ∀ j, ratBits (v j) ≤ β) (hvd : ∀ j, ratDigits w (v j) ≤ ℓ)
    (hfit : Fits w (f + alloc k l β ℓ)) (y : Data 103)
    (hy : Inv w x M v f (RatDot.alloc l β ℓ) (y.regs idx) y) (hlt : y.regs idx < k) :
    ∃ z, ExecWithin w body y z (RatDot.coreTime l β ℓ + 12) ∧
      Inv w x M v f (RatDot.alloc l β ℓ) (y.regs idx + 1) z ∧ z.regs idx = y.regs idx + 1 := by
  obtain ⟨j, hj⟩ : ∃ j, y.regs idx = j := ⟨_, rfl⟩
  rw [hj] at hy hlt ⊢
  obtain ⟨g_pm, g_px, g_beta, g_half, g_res, g_one, g_rows, g_cols, g_row, g_out, hF0, hF, hk,
    hent, hmem⟩ := hy
  obtain ⟨F, hFr⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
  rw [hFr] at hF0 hF hent
  obtain ⟨pM, hpM⟩ : ∃ p, x.regs pm = p := ⟨_, rfl⟩
  obtain ⟨pX, hpX⟩ : ∃ p, x.regs px = p := ⟨_, rfl⟩
  rw [hpM] at hpm g_pm g_row
  rw [hpX] at hpx g_px
  have hrow := ((ptrsAt_row hpm ⟨j, hlt⟩).mono_mem hmem).mono (show f ≤ F by omega)
  have hvec := ((ptrsAt_of_vecAt hpx).mono_mem hmem).mono (show f ≤ F by omega)
  have hal : alloc k l β ℓ = k + 1 + k * RatDot.alloc l β ℓ := rfl
  have hjA : (j + 1) * RatDot.alloc l β ℓ ≤ k * RatDot.alloc l β ℓ :=
    Nat.mul_le_mul_right _ hlt
  have hsA : (j + 1) * RatDot.alloc l β ℓ = j * RatDot.alloc l β ℓ + RatDot.alloc l β ℓ :=
    Nat.succ_mul _ _
  have hjl : (j + 1) * l ≤ k * l := Nat.mul_le_mul_right _ hlt
  have hsl : (j + 1) * l = j * l + l := Nat.succ_mul _ _
  have hpk : pM + 1 + k * l < f := hpm.1
  unfold body
  wram_exec [g_row, g_px, g_cols, g_beta, g_half, hFr]
  refine WP.name fun x₁ hx₁ => ?_
  -- the dot product of the row `j` with the vector, at `F`
  have em₁ : x₁.mem = y.mem := by subst hx₁; rfl
  have e₁ : x₁.regs cPa = pM + 1 + j * l := by subst hx₁; wram_simp
  have e₂ : x₁.regs cPb = pX := by subst hx₁; wram_simp
  have e₃ : x₁.regs cLen = l := by subst hx₁; wram_simp
  have e₄ : x₁.regs cBeta = radix w := by subst hx₁; wram_simp
  have e₅ : x₁.regs cHalf = w / 2 := by subst hx₁; wram_simp
  have e₆ : x₁.regs cFrontier = F := by subst hx₁; wram_simp
  have g₁ : ∀ r : Fin 103, 90 ≤ r.val → x₁.regs r = y.regs r := by
    intro r hr
    have n₁ : r ≠ cPa := fin_ne_of_lt hr (by decide)
    have n₂ : r ≠ cPb := fin_ne_of_lt hr (by decide)
    have n₃ : r ≠ cLen := fin_ne_of_lt hr (by decide)
    have n₄ : r ≠ cBeta := fin_ne_of_lt hr (by decide)
    have n₅ : r ≠ cHalf := fin_ne_of_lt hr (by decide)
    have n₆ : r ≠ cFrontier := fin_ne_of_lt hr (by decide)
    subst hx₁; wram_simp
  wram_call (RatDot.core_exec hw (x₁.comap (natBank (k := 90) (n := 103) (by norm_num)))
    (u := M ⟨j, hlt⟩) (v := v) (f := F) (β := β) (ℓ := ℓ) e₄ e₅ e₆ e₃
    (by show PtrsAt w x₁.mem (x₁.regs cPa) _ F; rw [e₁, em₁]; exact hrow)
    (by show PtrsAt w x₁.mem (x₁.regs cPb) _ F; rw [e₂, em₁]; exact hvec)
    (fun i => hMb _ i) (fun i => hMd _ i) hvb hvd (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₁
      ⟨⟨hres₁, hR₁, hp₁, hq₁, hhi₁, hmem₁, -, -, -, -, -⟩, hout₁⟩
  have hres₁' : y₁.regs cRes = F := hres₁
  obtain ⟨F₁, hF₁⟩ : ∃ F', y₁.regs cFrontier = F' := ⟨_, rfl⟩
  have hR₁' : RatAt w y₁.mem F ((M *ᵥ v) ⟨j, hlt⟩) F₁ := hF₁ ▸ hR₁
  have hhi₁' : F₁ ≤ F + RatDot.alloc l β ℓ := hF₁ ▸ hhi₁
  have hFF₁ : F + 1 < F₁ := hR₁'.1
  have k₁ : ∀ r : Fin 103, 90 ≤ r.val → y₁.regs r = y.regs r :=
    fun r hr => by rw [hout₁ r (natBank_ne _ hr), g₁ r hr]
  have y₁out : y₁.regs out = f + 1 + j := by rw [k₁ out (by decide), g_out]
  have y₁row : y₁.regs row = pM + 1 + j * l := by rw [k₁ row (by decide), g_row]
  have y₁cols : y₁.regs cols = l := by rw [k₁ cols (by decide), g_cols]
  have y₁one : y₁.regs one = 1 := by rw [k₁ one (by decide), g_one]
  have y₁idx : y₁.regs idx = j := by rw [k₁ idx (by decide), hj]
  have hm₁ : ∀ a < F, y₁.mem a = y.mem a := fun a ha => by rw [hmem₁ a ha, em₁]
  have hfo : Fits w (f + 1 + j + 1) := hfit.of_le (by omega)
  have hfr : Fits w (pM + 1 + j * l + l) := hfit.of_le (by omega)
  wram_exec [hres₁', y₁out, hF₁, y₁row, y₁cols, y₁one, y₁idx]
  unfold Inv
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun i hi => ?_, fun a ha => ?_⟩,
    by wram_simp⟩
  · wram_simp; rw [k₁ pm (by decide), g_pm, hpM]
  · wram_simp; rw [k₁ px (by decide), g_px, hpX]
  · wram_simp; rw [k₁ beta (by decide), g_beta]
  · wram_simp; rw [k₁ half (by decide), g_half]
  · wram_simp; rw [k₁ res (by decide), g_res]
  · wram_simp; exact y₁one
  · wram_simp; rw [k₁ rows (by decide), g_rows]
  · wram_simp; exact y₁cols
  · wram_simp; rw [hpM]; omega
  · wram_simp; omega
  · wram_simp; omega
  · wram_simp; omega
  · wram_simp; rw [hm₁ f (by omega), hk]
  · by_cases hij : (i : ℕ) = j
    · have hi' : i = ⟨j, hlt⟩ := Fin.ext hij
      subst hi'
      wram_simp
      refine ⟨by omega, hp₁, hq₁, ?_⟩
      exact ratAt_update_of_lt hR₁' (by omega) (by omega) (by omega)
    · have hi' : (i : ℕ) < j := by omega
      obtain ⟨h₁, h₂, h₃, h₄⟩ := hent i hi'
      have hP := h₄.1
      have r₀ : y₁.mem (f + 1 + i) = y.mem (f + 1 + i) := hm₁ _ (by omega)
      have r₁ : y₁.mem (y.mem (f + 1 + i)) = y.mem (y.mem (f + 1 + i)) := hm₁ _ (by omega)
      have r₂ : y₁.mem (y.mem (f + 1 + i) + 1) = y.mem (y.mem (f + 1 + i) + 1) :=
        hm₁ _ (by omega)
      wram_simp [r₀, r₁, r₂]
      refine ⟨h₁, h₂, h₃, ?_⟩
      refine ratAt_update_of_lt ((h₄.mono_mem fun a ha => hm₁ a ha).mono (by omega))
        (by omega) (by omega) (by omega)
  · wram_simp
    rw [hm₁ a (by omega), hmem a ha]

/-- **Matrix-vector product.** For `w ≥ 2`, a matrix `M : Matrix (Fin k) (Fin l) ℚ` at `pm`
(`MatAt`) and a vector `v : Fin l → ℚ` at `px` (`VecAt`) below the frontier `f`, the radix in
`beta`, the half width `w / 2` in `half`, entries of at most `β` bits and `ℓ` digits, and the
largest address `f + alloc k l β ℓ` fitting a word, the program writes the vector `M *ᵥ v` at `f`
(`VecAt`: the length cell `f`, the pointer cells `f + 1 + i`, and the entries at or above
`f + k + 1`, each with its two pointers above it), leaves `f` in `res` and advances the frontier
past it, at most to `f + alloc k l β ℓ`, within `time k l β ℓ` instructions. Memory below `f`,
the radix, `half`, `pm` and `px` are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 103) {k l : ℕ} {M : Matrix (Fin k) (Fin l) ℚ}
    {v : Fin l → ℚ} {f β ℓ : ℕ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hpm : MatAt w x.mem (x.regs pm) M f) (hpx : VecAt w x.mem (x.regs px) v f)
    (hMb : ∀ i j, ratBits (M i j) ≤ β) (hMd : ∀ i j, ratDigits w (M i j) ≤ ℓ)
    (hvb : ∀ j, ratBits (v j) ≤ β) (hvd : ∀ j, ratDigits w (v j) ≤ ℓ)
    (hfit : Fits w (f + alloc k l β ℓ)) :
    ∃ y, ExecWithin w program x y (time k l β ℓ) ∧
      y.regs res = f ∧ VecAt w y.mem f (M *ᵥ v) (y.regs frontier) ∧
      (∀ i : Fin k, f + k + 1 ≤ y.mem (f + 1 + i) ∧
        y.mem (f + 1 + i) + 2 ≤ y.mem (y.mem (f + 1 + i)) ∧
        y.mem (f + 1 + i) + 2 ≤ y.mem (y.mem (f + 1 + i) + 1)) ∧
      y.regs frontier ≤ f + alloc k l β ℓ ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs beta = radix w ∧ y.regs half = w / 2 ∧ y.regs pm = x.regs pm ∧
      y.regs px = x.regs px := by
  obtain ⟨pM, hpM⟩ : ∃ p, x.regs pm = p := ⟨_, rfl⟩
  have hpm' := hpm
  rw [hpM] at hpm'
  obtain ⟨hpk, hk, hl, -⟩ := hpm'
  have hal : alloc k l β ℓ = k + 1 + k * RatDot.alloc l β ℓ := rfl
  have h1 : Fits w 1 := fits_one (by omega)
  have hfk : Fits w (f + (k + 1)) := hfit.of_le (by omega)
  have hk1 : Fits w (k + 1) := hfit.of_le (by omega)
  have hp1 : Fits w (pM + 1) := hfit.of_le (by omega)
  have hf1 : Fits w (f + 1) := hfit.of_le (by omega)
  unfold program
  wram_exec [hpM, hk, hl, hf]
  refine WP.name fun x₀ hx₀ => ?_
  have hx₀i : x₀.regs idx = 0 := by subst hx₀; wram_simp
  have hx₀P : Inv w x M v f (RatDot.alloc l β ℓ) (x₀.regs idx) x₀ := by
    rw [hx₀i]
    unfold Inv
    refine ⟨by subst hx₀; wram_simp, by subst hx₀; wram_simp, by subst hx₀; wram_simp [hbeta],
      by subst hx₀; wram_simp [hhalf], by subst hx₀; wram_simp, by subst hx₀; wram_simp,
      by subst hx₀; wram_simp, by subst hx₀; wram_simp, by subst hx₀; wram_simp [hpM]; omega,
      by subst hx₀; wram_simp, by subst hx₀; wram_simp; omega, by subst hx₀; wram_simp; omega,
      by subst hx₀; wram_simp, fun i hi => absurd hi (Nat.not_lt_zero _),
      fun a ha => by subst hx₀; wram_simp⟩
  obtain ⟨y, hrun, hPy, -⟩ := ExecWithin.loop_count (index := idx) (limit := rows) (N := k)
    (body := body) (Inv w x M v f (RatDot.alloc l β ℓ)) (fun y hy => hy.2.2.2.2.2.2.1)
    (body_exec hw x hpm hpx hMb hMd hvb hvd hfit) (by omega) hx₀P
  rw [hx₀i, Nat.sub_zero] at hrun
  obtain ⟨g_pm, g_px, g_beta, g_half, g_res, -, -, -, -, -, hF0, hF, hyk, hent, hmem⟩ := hPy
  have hT : k * (RatDot.coreTime l β ℓ + 12 + 2) + 2 + 11 = time k l β ℓ := by unfold time; ring
  refine WP.of_execWithin hrun ⟨by omega, g_res, ⟨by omega, hyk, fun i => ?_⟩,
    fun i => ?_, by omega, hmem, g_beta, g_half, g_pm, g_px⟩
  · exact (hent i i.2).2.2.2
  · exact ⟨(hent i i.2).1, (hent i i.2).2.1, (hent i i.2).2.2.1⟩

/-- **Matrix-vector product on renamed registers.** `MatVec.exec` for the program run on the
registers chosen by an injective `g`; the registers outside the image of `g` are unchanged. -/
theorem exec_rename {r w : ℕ} (g : Fin 103 → Fin r) (hg : g.Injective) (hw : 2 ≤ w)
    (x : Data r) {k l : ℕ} {M : Matrix (Fin k) (Fin l) ℚ} {v : Fin l → ℚ} {f β ℓ : ℕ}
    (hbeta : x.regs (g beta) = radix w) (hhalf : x.regs (g half) = w / 2)
    (hf : x.regs (g frontier) = f)
    (hpm : MatAt w x.mem (x.regs (g pm)) M f) (hpx : VecAt w x.mem (x.regs (g px)) v f)
    (hMb : ∀ i j, ratBits (M i j) ≤ β) (hMd : ∀ i j, ratDigits w (M i j) ≤ ℓ)
    (hvb : ∀ j, ratBits (v j) ≤ β) (hvd : ∀ j, ratDigits w (v j) ≤ ℓ)
    (hfit : Fits w (f + alloc k l β ℓ)) :
    ∃ y, ExecWithin w (program.rename g) x y (time k l β ℓ) ∧
      y.regs (g res) = f ∧ VecAt w y.mem f (M *ᵥ v) (y.regs (g frontier)) ∧
      (∀ i : Fin k, f + k + 1 ≤ y.mem (f + 1 + i) ∧
        y.mem (f + 1 + i) + 2 ≤ y.mem (y.mem (f + 1 + i)) ∧
        y.mem (f + 1 + i) + 2 ≤ y.mem (y.mem (f + 1 + i) + 1)) ∧
      y.regs (g frontier) ≤ f + alloc k l β ℓ ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs (g beta) = radix w ∧ y.regs (g half) = w / 2 ∧ y.regs (g pm) = x.regs (g pm) ∧
      y.regs (g px) = x.regs (g px) ∧ ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩, hframe⟩ :=
    ExecWithin.rename_post hg
      (exec hw (x.comap g) hbeta hhalf hf hpm hpx hMb hMd hvb hvd hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, hframe⟩

end MatVec

/-! ### The bilinear form of a Gram matrix -/

namespace Form

open RatVec

/-- The pointer array of the first operand of `RatDot.program` (bank register `RatDot.pa`). -/
abbrev dPa : Fin 113 := 77
/-- The second operand of `RatDot.program` (bank register `RatDot.pb`). -/
abbrev dPb : Fin 113 := 78
/-- The radix of `RatDot.program` (bank register `RatDot.beta`). -/
abbrev dBeta : Fin 113 := 80
/-- The half width of `RatDot.program` (bank register `RatDot.half`). -/
abbrev dHalf : Fin 113 := 81
/-- The frontier of `RatDot.program` (bank register `RatDot.frontier`). -/
abbrev dFrontier : Fin 113 := 82
/-- The result of `RatDot.program` (bank register `RatDot.res`). -/
abbrev dRes : Fin 113 := 83
/-- The matrix of `MatVec.program` (bank register `MatVec.pm`). -/
abbrev mPm : Fin 113 := 90
/-- The vector of `MatVec.program` (bank register `MatVec.px`). -/
abbrev mPx : Fin 113 := 91
/-- The radix of `MatVec.program` (bank register `MatVec.beta`). -/
abbrev mBeta : Fin 113 := 92
/-- The half width of `MatVec.program` (bank register `MatVec.half`). -/
abbrev mHalf : Fin 113 := 93
/-- The frontier of `MatVec.program` (bank register `MatVec.frontier`). -/
abbrev mFrontier : Fin 113 := 94
/-- The result of `MatVec.program` (bank register `MatVec.res`). -/
abbrev mRes : Fin 113 := 95
/-- Address of the Gram matrix `G` (preserved). -/
abbrev pg : Fin 113 := 103
/-- Address of the left vector `x` (preserved). -/
abbrev px : Fin 113 := 104
/-- Address of the right vector `y` (preserved). -/
abbrev py : Fin 113 := 105
/-- The radix (preserved). -/
abbrev beta : Fin 113 := 106
/-- The half width `w / 2` (preserved). -/
abbrev half : Fin 113 := 107
/-- The frontier. -/
abbrev frontier : Fin 113 := 108
/-- The result: the address of the two pointer cells of `xᵀ G y`, the initial frontier. -/
abbrev res : Fin 113 := 109
/-- Constant one. -/
abbrev one : Fin 113 := 110
/-- Scratch. -/
abbrev t : Fin 113 := 111
/-- Scratch. -/
abbrev s : Fin 113 := 112

/-- Reserve the two pointer cells at the frontier `f`, compute `G y` (`MatVec`) and `x ⬝ᵥ G y`
(`RatDot`), and copy the two pointer cells of the result into the reserved cells. -/
def program : Code .standard 113 := ram[
  one ← #1; res ← frontier; t ← one + one; frontier ← frontier + t;
  mPm ← pg; mPx ← py; mBeta ← beta; mHalf ← half; mFrontier ← frontier;
  ⟪MatVec.program.rename (natBank (by norm_num))⟫;
  t ← mRes; frontier ← mFrontier;
  dPa ← px; dPb ← t; dBeta ← beta; dHalf ← half; dFrontier ← frontier;
  ⟪RatDot.program.rename (natBank (by norm_num))⟫;
  t ← dRes; frontier ← dFrontier;
  s ← *t; *res ← s; t ← t + one; s ← *t; t ← res + one; *t ← s ]

/-- The bound `4 β (n + 1) + 3` on the bits of the entries of `G y` and of `x`
(`sizes_dotPrefix`). -/
def bits (n β : ℕ) : ℕ := 4 * β * (n + 1) + 3

/-- The bound `(4 ℓ + 1) (n + 1) + 2` on the digits of the entries of `G y` and of `x`
(`sizes_dotPrefix`). -/
def digits (n ℓ : ℕ) : ℕ := (4 * ℓ + 1) * (n + 1) + 2

/-- The instruction bound, for dimension `n` and entries of at most `β` bits and `ℓ` digits. -/
def time (n β ℓ : ℕ) : ℕ :=
  MatVec.time n n β ℓ + RatDot.time n (bits n β) (digits n ℓ) + 24

/-- The cells allocated at the frontier, for dimension `n` and entries of at most `β` bits and
`ℓ` digits. -/
def alloc (n β ℓ : ℕ) : ℕ :=
  MatVec.alloc n n β ℓ + RatDot.alloc n (bits n β) (digits n ℓ) + 2

/-- **Sizes of `G y`.** Its entries have at most `bits n β` bits and `digits n ℓ` digits, as do
the entries of `x`. -/
theorem sizes_mulVec {w : ℕ} (hw : 2 ≤ w) {n : ℕ} {G : Matrix (Fin n) (Fin n) ℚ}
    {v : Fin n → ℚ} {β ℓ : ℕ}
    (hGb : ∀ i j, ratBits (G i j) ≤ β) (hGd : ∀ i j, ratDigits w (G i j) ≤ ℓ)
    (hvb : ∀ j, ratBits (v j) ≤ β) (hvd : ∀ j, ratDigits w (v j) ≤ ℓ) (i : Fin n) :
    ratBits ((G *ᵥ v) i) ≤ bits n β ∧ ratDigits w ((G *ᵥ v) i) ≤ digits n ℓ := by
  have e : (G *ᵥ v) i = dotPrefix (G i) v n := by rw [dotPrefix_full]; rfl
  obtain ⟨h₁, h₂⟩ := sizes_dotPrefix hw (le_refl n) (hGb i) (hGd i) hvb hvd
  rw [e]
  have k₁ : 4 * β * n ≤ 4 * β * (n + 1) := Nat.mul_le_mul_left _ (Nat.le_succ n)
  have k₂ : (4 * ℓ + 1) * n ≤ (4 * ℓ + 1) * (n + 1) := Nat.mul_le_mul_left _ (Nat.le_succ n)
  unfold bits digits
  omega

/-- The bound `bits n β` covers the entries of `x`. -/
theorem le_bits (n β : ℕ) : β ≤ bits n β := by unfold bits; nlinarith

/-- The bound `digits n ℓ` covers the entries of `x`. -/
theorem le_digits (n ℓ : ℕ) : ℓ ≤ digits n ℓ := by unfold digits; nlinarith

/-- **The bilinear form.** For `w ≥ 2`, a Gram matrix `G : Matrix (Fin n) (Fin n) ℚ` at `pg`
(`MatAt`) and vectors `u, v : Fin n → ℚ` at `px` and `py` (`VecAt`) below the frontier `f`, the
radix in `beta`, the half width `w / 2` in `half`, entries of at most `β` bits and `ℓ` digits, and
the largest address `f + alloc n β ℓ` fitting a word, the program writes the rational
`form G u v = u ⬝ᵥ (G *ᵥ v)` (Level F's `xᵀ G y`) at `f`, with its two pointers at or above
`f + 2`, leaves `f` in `res` and advances the frontier past it, at most to `f + alloc n β ℓ`,
within `time n β ℓ` instructions. Memory below `f`, the radix, `half`, `pg`, `px` and `py` are
unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 113) {n : ℕ} {G : Matrix (Fin n) (Fin n) ℚ}
    {u v : Fin n → ℚ} {f β ℓ : ℕ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hpg : MatAt w x.mem (x.regs pg) G f) (hpx : VecAt w x.mem (x.regs px) u f)
    (hpy : VecAt w x.mem (x.regs py) v f)
    (hGb : ∀ i j, ratBits (G i j) ≤ β) (hGd : ∀ i j, ratDigits w (G i j) ≤ ℓ)
    (hub : ∀ i, ratBits (u i) ≤ β) (hud : ∀ i, ratDigits w (u i) ≤ ℓ)
    (hvb : ∀ i, ratBits (v i) ≤ β) (hvd : ∀ i, ratDigits w (v i) ≤ ℓ)
    (hfit : Fits w (f + alloc n β ℓ)) :
    ∃ y, ExecWithin w program x y (time n β ℓ) ∧
      y.regs res = f ∧ RatAt w y.mem f (Algorithm.form G u v) (y.regs frontier) ∧
      f + 2 ≤ y.mem f ∧ f + 2 ≤ y.mem (f + 1) ∧
      y.regs frontier ≤ f + alloc n β ℓ ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs beta = radix w ∧ y.regs half = w / 2 ∧ y.regs pg = x.regs pg ∧
      y.regs px = x.regs px ∧ y.regs py = x.regs py := by
  have hal : alloc n β ℓ = MatVec.alloc n n β ℓ + RatDot.alloc n (bits n β) (digits n ℓ) + 2 :=
    rfl
  have h1 : Fits w 1 := fits_one (by omega)
  have h2 : Fits w 2 := (fits_self w).of_le hw
  have hf2 : Fits w (f + 2) := hfit.of_le (by omega)
  unfold program
  wram_exec [hf, hbeta, hhalf]
  refine WP.name fun x₁ hx₁ => ?_
  -- 1. `G v` at `f + 2`
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have e₁ : x₁.regs mPm = x.regs pg := by subst hx₁; wram_simp
  have e₂ : x₁.regs mPx = x.regs py := by subst hx₁; wram_simp
  have e₃ : x₁.regs mBeta = radix w := by subst hx₁; wram_simp
  have e₄ : x₁.regs mHalf = w / 2 := by subst hx₁; wram_simp
  have e₅ : x₁.regs mFrontier = f + 2 := by subst hx₁; wram_simp
  have g₁ : ∀ r : Fin 113, 103 ≤ r.val → r ≠ one → r ≠ res → r ≠ t → r ≠ frontier →
      x₁.regs r = x.regs r := by
    intro r hr h₁ h₂ h₃ h₄
    have n₁ : r ≠ mPm := fin_ne_of_lt hr (by decide)
    have n₂ : r ≠ mPx := fin_ne_of_lt hr (by decide)
    have n₃ : r ≠ mBeta := fin_ne_of_lt hr (by decide)
    have n₄ : r ≠ mHalf := fin_ne_of_lt hr (by decide)
    have n₅ : r ≠ mFrontier := fin_ne_of_lt hr (by decide)
    subst hx₁; wram_simp
  have x₁one : x₁.regs one = 1 := by subst hx₁; wram_simp
  have x₁res : x₁.regs res = f := by subst hx₁; wram_simp
  wram_call (MatVec.exec hw (x₁.comap (natBank (k := 103) (n := 113) (by norm_num)))
    (M := G) (v := v) (f := f + 2) (β := β) (ℓ := ℓ) e₃ e₄ e₅
    (by show MatAt w x₁.mem (x₁.regs mPm) G (f + 2); rw [e₁, em₁]; exact matAt_mono hpg (by omega))
    (by show VecAt w x₁.mem (x₁.regs mPx) v (f + 2); rw [e₂, em₁]; exact vecAt_mono hpy (by omega))
    hGb hGd hvb hvd (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₁ ⟨⟨hres₁, hV₁, -, hhi₁, hmem₁, -, -, -, -⟩, hout₁⟩
  have hres₁' : y₁.regs mRes = f + 2 := hres₁
  obtain ⟨F₁, hF₁⟩ : ∃ F', y₁.regs mFrontier = F' := ⟨_, rfl⟩
  have hV₁' : VecAt w y₁.mem (f + 2) (G *ᵥ v) F₁ := hF₁ ▸ hV₁
  have hhi₁' : F₁ ≤ f + 2 + MatVec.alloc n n β ℓ := hF₁ ▸ hhi₁
  have hfF₁ : f + 2 + n < F₁ := hV₁'.1
  have k₁ : ∀ r : Fin 113, 103 ≤ r.val → y₁.regs r = x₁.regs r :=
    fun r hr => hout₁ r (natBank_ne _ hr)
  have y₁px : y₁.regs px = x.regs px := by
    rw [k₁ px (by decide), g₁ px (by decide) (by decide) (by decide) (by decide) (by decide)]
  have y₁beta : y₁.regs beta = radix w := by
    rw [k₁ beta (by decide),
      g₁ beta (by decide) (by decide) (by decide) (by decide) (by decide), hbeta]
  have y₁half : y₁.regs half = w / 2 := by
    rw [k₁ half (by decide),
      g₁ half (by decide) (by decide) (by decide) (by decide) (by decide), hhalf]
  wram_exec [hres₁', hF₁, y₁px, y₁beta, y₁half]
  refine WP.name fun x₂ hx₂ => ?_
  -- 2. `u ⬝ᵥ G v` at `F₁`
  have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
  have e₆ : x₂.regs dPa = x.regs px := by subst hx₂; wram_simp
  have e₇ : x₂.regs dPb = f + 2 := by subst hx₂; wram_simp
  have e₈ : x₂.regs dBeta = radix w := by subst hx₂; wram_simp
  have e₉ : x₂.regs dHalf = w / 2 := by subst hx₂; wram_simp
  have e₁₀ : x₂.regs dFrontier = F₁ := by subst hx₂; wram_simp
  have g₂ : ∀ r : Fin 113, 90 ≤ r.val → r ≠ t → r ≠ frontier → x₂.regs r = y₁.regs r := by
    intro r hr h₁ h₂
    have n₁ : r ≠ dPa := fin_ne_of_lt hr (by decide)
    have n₂ : r ≠ dPb := fin_ne_of_lt hr (by decide)
    have n₃ : r ≠ dBeta := fin_ne_of_lt hr (by decide)
    have n₄ : r ≠ dHalf := fin_ne_of_lt hr (by decide)
    have n₅ : r ≠ dFrontier := fin_ne_of_lt hr (by decide)
    subst hx₂; wram_simp
  have hu₂ : VecAt w x₂.mem (x₂.regs dPa) u F₁ := by
    rw [e₆, em₂]
    exact vecAt_mono (hpx.mono_mem fun a ha => by rw [hmem₁ a (by omega), em₁]) (by omega)
  wram_call (RatDot.exec hw (x₂.comap (natBank (k := 90) (n := 113) (by norm_num)))
    (u := u) (v := G *ᵥ v) (f := F₁) (β := bits n β) (ℓ := digits n ℓ) e₈ e₉ e₁₀ hu₂
    (by show VecAt w x₂.mem (x₂.regs dPb) (G *ᵥ v) F₁; rw [e₇, em₂]; exact hV₁')
    (fun i => (hub i).trans (le_bits n β)) (fun i => (hud i).trans (le_digits n ℓ))
    (fun i => (sizes_mulVec hw hGb hGd hvb hvd i).1)
    (fun i => (sizes_mulVec hw hGb hGd hvb hvd i).2) (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₂ ⟨⟨hres₂, hR₂, hp₂, hq₂, hhi₂, hmem₂, -, -, -, -⟩, hout₂⟩
  have hres₂' : y₂.regs dRes = F₁ := hres₂
  obtain ⟨F₂, hF₂⟩ : ∃ F', y₂.regs dFrontier = F' := ⟨_, rfl⟩
  have hR₂' : RatAt w y₂.mem F₁ (u ⬝ᵥ (G *ᵥ v)) F₂ := hF₂ ▸ hR₂
  have hhi₂' : F₂ ≤ F₁ + RatDot.alloc n (bits n β) (digits n ℓ) := hF₂ ▸ hhi₂
  have hF₁F₂ : F₁ + 1 < F₂ := hR₂'.1
  have k₂ : ∀ r : Fin 113, 90 ≤ r.val → y₂.regs r = x₂.regs r :=
    fun r hr => hout₂ r (natBank_ne _ hr)
  have kz : ∀ r : Fin 113, 103 ≤ r.val → r ≠ one → r ≠ res → r ≠ t → r ≠ frontier →
      y₂.regs r = x.regs r := by
    intro r hr h₁ h₂ h₃ h₄
    rw [k₂ r (by omega), g₂ r (by omega) h₃ h₄, k₁ r hr, g₁ r hr h₁ h₂ h₃ h₄]
  have y₂one : y₂.regs one = 1 := by
    rw [k₂ one (by decide), g₂ one (by decide) (by decide) (by decide), k₁ one (by decide),
      x₁one]
  have y₂res : y₂.regs res = f := by
    rw [k₂ res (by decide), g₂ res (by decide) (by decide) (by decide), k₁ res (by decide),
      x₁res]
  have hF₁1 : Fits w (F₁ + 1) := hfit.of_le (by omega)
  have hf1 : Fits w (f + 1) := hfit.of_le (by omega)
  have hT : time n β ℓ = MatVec.time n n β ℓ + RatDot.time n (bits n β) (digits n ℓ) + 24 := rfl
  wram_exec [hres₂', hF₂, y₂one, y₂res]
  have hD0 := hR₂'.2.1
  have hD1 := hR₂'.2.2
  refine ⟨?_, ?_, ?_, ?_, ?_, fun a ha => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · wram_simp [y₂res]
  · wram_simp
    refine ⟨by omega, ?_, ?_⟩
    · rw [Function.update_of_ne (by omega), Function.update_self]
      exact (hD0.update_of_lt (by omega)).update_of_lt (by omega)
    · rw [Function.update_self]
      exact NatAt.update_of_lt (NatAt.update_of_lt hD1 (by omega)) (by omega)
  · wram_simp
    omega
  · wram_simp
    omega
  · wram_simp
    omega
  · wram_simp
    rw [hmem₂ a (by omega), em₂, hmem₁ a (by omega), em₁]
  · wram_simp
    rw [kz beta (by decide) (by decide) (by decide) (by decide) (by decide), hbeta]
  · wram_simp
    rw [kz half (by decide) (by decide) (by decide) (by decide) (by decide), hhalf]
  · wram_simp
    rw [kz pg (by decide) (by decide) (by decide) (by decide) (by decide)]
  · wram_simp
    rw [kz px (by decide) (by decide) (by decide) (by decide) (by decide)]
  · wram_simp
    rw [kz py (by decide) (by decide) (by decide) (by decide) (by decide)]

/-- **The bilinear form on renamed registers.** `Form.exec` for the program run on the registers
chosen by an injective `g`; the registers outside the image of `g` are unchanged. -/
theorem exec_rename {r w : ℕ} (g : Fin 113 → Fin r) (hg : g.Injective) (hw : 2 ≤ w)
    (x : Data r) {n : ℕ} {G : Matrix (Fin n) (Fin n) ℚ} {u v : Fin n → ℚ} {f β ℓ : ℕ}
    (hbeta : x.regs (g beta) = radix w) (hhalf : x.regs (g half) = w / 2)
    (hf : x.regs (g frontier) = f)
    (hpg : MatAt w x.mem (x.regs (g pg)) G f) (hpx : VecAt w x.mem (x.regs (g px)) u f)
    (hpy : VecAt w x.mem (x.regs (g py)) v f)
    (hGb : ∀ i j, ratBits (G i j) ≤ β) (hGd : ∀ i j, ratDigits w (G i j) ≤ ℓ)
    (hub : ∀ i, ratBits (u i) ≤ β) (hud : ∀ i, ratDigits w (u i) ≤ ℓ)
    (hvb : ∀ i, ratBits (v i) ≤ β) (hvd : ∀ i, ratDigits w (v i) ≤ ℓ)
    (hfit : Fits w (f + alloc n β ℓ)) :
    ∃ y, ExecWithin w (program.rename g) x y (time n β ℓ) ∧
      y.regs (g res) = f ∧ RatAt w y.mem f (Algorithm.form G u v) (y.regs (g frontier)) ∧
      f + 2 ≤ y.mem f ∧ f + 2 ≤ y.mem (f + 1) ∧
      y.regs (g frontier) ≤ f + alloc n β ℓ ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs (g beta) = radix w ∧ y.regs (g half) = w / 2 ∧ y.regs (g pg) = x.regs (g pg) ∧
      y.regs (g px) = x.regs (g px) ∧ y.regs (g py) = x.regs (g py) ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁⟩, hframe⟩ :=
    ExecWithin.rename_post hg
      (exec hw (x.comap g) hbeta hhalf hf hpg hpx hpy hGb hGd hub hud hvb hvd hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, hframe⟩

end Form

/-! ### Linear combinations of vectors -/

/-- A list of `n` vectors of length `k` at `p`: the cells `p` and `p + 1` hold `n` and `k`, and the
cell `p + 2 + j` a pointer to the vector `V j` (`VecAt`), all below `f`. -/
def VecListAt (w : ℕ) (m : ℕ → ℕ) (p : ℕ) {n k : ℕ} (V : Fin n → Fin k → ℚ) (f : ℕ) : Prop :=
  p + 1 + n < f ∧ m p = n ∧ m (p + 1) = k ∧ ∀ j : Fin n, VecAt w m (m (p + 2 + j)) (V j) f

/-- A list of vectors stays valid when memory below the bound is unchanged. -/
theorem VecListAt.mono_mem {w : ℕ} {m m' : ℕ → ℕ} {p n k f : ℕ} {V : Fin n → Fin k → ℚ}
    (h : VecListAt w m p V f) (hm : ∀ a < f, m' a = m a) : VecListAt w m' p V f := by
  obtain ⟨hp, hn, hk, hV⟩ := h
  refine ⟨hp, by rw [hm p (by omega), hn], by rw [hm (p + 1) (by omega), hk], fun j => ?_⟩
  rw [hm (p + 2 + j) (by have := j.2; omega)]
  exact (hV j).mono_mem hm

namespace LinComb

open RatVec

/-- The first vector of `RatDot.program` (bank register `RatDot.pa`). -/
abbrev dPa : Fin 106 := 77
/-- The second vector of `RatDot.program` (bank register `RatDot.pb`). -/
abbrev dPb : Fin 106 := 78
/-- The radix of `RatDot.program` (bank register `RatDot.beta`). -/
abbrev dBeta : Fin 106 := 80
/-- The half width of `RatDot.program` (bank register `RatDot.half`). -/
abbrev dHalf : Fin 106 := 81
/-- The frontier of `RatDot.program` (bank register `RatDot.frontier`). -/
abbrev dFrontier : Fin 106 := 82
/-- The result of `RatDot.program` (bank register `RatDot.res`). -/
abbrev dRes : Fin 106 := 83
/-- Address of the list of vectors (preserved). -/
abbrev pv : Fin 106 := 90
/-- Address of the vector of coefficients (preserved). -/
abbrev pc : Fin 106 := 91
/-- The radix (preserved). -/
abbrev beta : Fin 106 := 92
/-- The half width `w / 2` (preserved). -/
abbrev half : Fin 106 := 93
/-- The frontier. -/
abbrev frontier : Fin 106 := 94
/-- The result: the address of the new vector, the initial frontier. -/
abbrev res : Fin 106 := 95
/-- Constant one. -/
abbrev one : Fin 106 := 96
/-- Constant two. -/
abbrev two : Fin 106 := 97
/-- The number `n` of vectors. -/
abbrev cnt : Fin 106 := 98
/-- Their length `k`. -/
abbrev dim : Fin 106 := 99
/-- The coordinate `i` of the outer loop. -/
abbrev idx : Fin 106 := 100
/-- The vector `j` of the inner loop. -/
abbrev jdx : Fin 106 := 101
/-- The address `f + 1 + i` of the pointer cell of the entry `i` of the result. -/
abbrev out : Fin 106 := 102
/-- The address of the column vector `(V j i)_j`. -/
abbrev col : Fin 106 := 103
/-- Scratch. -/
abbrev t : Fin 106 := 104
/-- Scratch. -/
abbrev s : Fin 106 := 105

/-- Gather one pointer: the pointer to the entry `i` of the vector `j` goes into the cell
`col + 1 + j` of the column vector. -/
def gather : Code .standard 106 := ram[
  t ← pv + two; t ← t + jdx; t ← *t; t ← t + one; t ← t + idx; t ← *t;
  s ← col + one; s ← s + jdx; *s ← t; jdx ← jdx + one ]

/-- The column vector `(V j i)_j` at the frontier: its length cell, then `gather` for
`j = 0, …, n - 1`. -/
def column : Code .standard 106 := ram[
  col ← frontier; *col ← cnt; t ← cnt + one; frontier ← frontier + t; jdx ← #0;
  while jdx < cnt do [ ⟪gather⟫ ] ]

/-- One round of the outer loop: write the column vector `(V j i)_j` at the frontier (`column`),
compute `c ⬝ᵥ (V j i)_j` (`RatDot`), and put its address into the pointer cell `f + 1 + i` of the
result. -/
def body : Code .standard 106 := ram[
  ⟪column⟫;
  dPa ← pc; dPb ← col; dBeta ← beta; dHalf ← half; dFrontier ← frontier;
  ⟪RatDot.program.rename (natBank (by norm_num))⟫;
  t ← dRes; *out ← t; frontier ← dFrontier; out ← out + one; idx ← idx + one ]

/-- Read the number `n` and the length `k` of the vectors, reserve the length cell and the `k`
pointer cells of the result at the frontier `f`, and run `body` for the coordinates
`i = 0, …, k - 1`. -/
def program : Code .standard 106 := ram[
  one ← #1; two ← #2; cnt ← *pv; t ← pv + one; dim ← *t;
  res ← frontier; *res ← dim; t ← dim + one; frontier ← frontier + t;
  out ← res + one; idx ← #0;
  while idx < dim do [ ⟪body⟫ ] ]

/-- The instruction bound of one round, for `n` vectors and entries of at most `β` bits and `ℓ`
digits. -/
def bodyTime (n β ℓ : ℕ) : ℕ := RatDot.time n β ℓ + 12 * n + 17

/-- The cells allocated by one round: the column vector and a dot product. -/
def bodyAlloc (n β ℓ : ℕ) : ℕ := n + 1 + RatDot.alloc n β ℓ

/-- The instruction bound, for `n` vectors of length `k` and entries of at most `β` bits and `ℓ`
digits. -/
def time (k n β ℓ : ℕ) : ℕ := k * (bodyTime n β ℓ + 2) + 13

/-- The cells allocated at the frontier, for `n` vectors of length `k` and entries of at most `β`
bits and `ℓ` digits: the length cell and the `k` pointer cells of the result and `k` rounds. -/
def alloc (k n β ℓ : ℕ) : ℕ := k + 1 + k * bodyAlloc n β ℓ

/-- The entry `i` of `Σⱼ cⱼ • Vⱼ` is the dot product of `c` with the column `(V j i)_j`. -/
theorem sum_smul_apply {k n : ℕ} (V : Fin n → Fin k → ℚ) (c : Fin n → ℚ) (i : Fin k) :
    (∑ j, c j • V j) i = c ⬝ᵥ fun j => V j i := by
  rw [Finset.sum_apply]
  rfl

/-- The invariant of the inner loop after `j` rounds, for the data `y₀` at its start and the
pointers `ptr` to gather into the cells after `C`: the registers other than `t`, `s` and `jdx`,
the gathered cells, and the memory outside them. -/
def GInv (y₀ : Data 106) (C : ℕ) (ptr : ℕ → ℕ) (j : ℕ) (y : Data 106) : Prop :=
  (∀ r : Fin 106, 90 ≤ r.val → r ≠ t → r ≠ s → r ≠ jdx → y.regs r = y₀.regs r) ∧
    (∀ j' < j, y.mem (C + 1 + j') = ptr j') ∧
    (∀ a, ¬(C + 1 ≤ a ∧ a < C + 1 + j) → y.mem a = y₀.mem a)

/-- **Gathering one pointer.** From the invariant after `j < n` rounds, `gather` reaches the
invariant after `j + 1` rounds within `10` instructions. -/
theorem gather_exec {w : ℕ} (y₀ : Data 106) {m₀ : ℕ → ℕ} {pV C i n f : ℕ}
    (hpv : y₀.regs pv = pV) (htwo : y₀.regs two = 2) (hone : y₀.regs one = 1)
    (hidx : y₀.regs idx = i) (hcol : y₀.regs col = C)
    (hm₀ : ∀ a < f, y₀.mem a = m₀ a) (hfC : f ≤ C)
    (hadr : ∀ j < n, pV + 2 + j < f ∧ m₀ (pV + 2 + j) + 1 + i < f)
    (hfit : Fits w (C + 1 + n)) (y : Data 106)
    (hy : GInv y₀ C (fun j => m₀ (m₀ (pV + 2 + j) + 1 + i)) (y.regs jdx) y)
    (hlt : y.regs jdx < n) :
    ∃ z, ExecWithin w gather y z 10 ∧
      GInv y₀ C (fun j => m₀ (m₀ (pV + 2 + j) + 1 + i)) (y.regs jdx + 1) z ∧
      z.regs jdx = y.regs jdx + 1 := by
  obtain ⟨j, hj⟩ : ∃ j, y.regs jdx = j := ⟨_, rfl⟩
  rw [hj] at hy hlt ⊢
  obtain ⟨hregs, hpre, hrest⟩ := hy
  obtain ⟨ha₁, ha₂⟩ := hadr j hlt
  have r_pv : y.regs pv = pV := by
    rw [hregs pv (by decide) (by decide) (by decide) (by decide), hpv]
  have r_two : y.regs two = 2 := by
    rw [hregs two (by decide) (by decide) (by decide) (by decide), htwo]
  have r_one : y.regs one = 1 := by
    rw [hregs one (by decide) (by decide) (by decide) (by decide), hone]
  have r_idx : y.regs idx = i := by
    rw [hregs idx (by decide) (by decide) (by decide) (by decide), hidx]
  have r_col : y.regs col = C := by
    rw [hregs col (by decide) (by decide) (by decide) (by decide), hcol]
  have c₁ : y.mem (pV + 2 + j) = m₀ (pV + 2 + j) := by
    rw [hrest _ (by omega), hm₀ _ ha₁]
  have c₂ : y.mem (m₀ (pV + 2 + j) + 1 + i) = m₀ (m₀ (pV + 2 + j) + 1 + i) := by
    rw [hrest _ (by omega), hm₀ _ ha₂]
  have hf₁ : Fits w f := hfit.of_le (by omega)
  obtain ⟨hc', hr'⟩ := prefix_write_step (e := fun j => m₀ (m₀ (pV + 2 + j) + 1 + i)) hpre
    hrest rfl
  unfold gather
  wram_exec [r_pv, r_two, hj, c₁, r_one, r_idx, c₂, r_col]
  refine ⟨⟨fun r hr h₁ h₂ h₃ => ?_, hc', hr'⟩, by wram_simp⟩
  wram_simp
  exact hregs r hr h₁ h₂ h₃

/-- **The column vector.** For the list of vectors `V` at `pV` below `f ≤ F`, the frontier `F`,
`n` in `cnt` and the coordinate `i < k` in `idx`, `column` writes the column vector `(V j i)_j` at
`F` (`VecAt`, whose entries are those of the vectors `V j`) and advances the frontier to
`F + n + 1`, within `12 n + 7` instructions. Memory below `F` and the registers `≥ 90` other than
`col`, `t`, `s`, the frontier and `jdx` are unchanged. -/
theorem column_exec {w : ℕ} (y : Data 106) {k n : ℕ} {V : Fin n → Fin k → ℚ} {pV F f i : ℕ}
    (hlt : i < k) (hpv : VecListAt w y.mem pV V f) (hfF : f ≤ F)
    (r_pv : y.regs pv = pV) (r_two : y.regs two = 2) (r_one : y.regs one = 1)
    (r_idx : y.regs idx = i) (r_cnt : y.regs cnt = n) (r_fr : y.regs frontier = F)
    (hfit : Fits w (F + (n + 1))) :
    ∃ z, ExecWithin w column y z (12 * n + 7) ∧ z.regs col = F ∧
      z.regs frontier = F + (n + 1) ∧ VecAt w z.mem F (fun j => V j ⟨i, hlt⟩) (F + (n + 1)) ∧
      (∀ a < F, z.mem a = y.mem a) ∧
      ∀ r : Fin 106, 90 ≤ r.val → r ≠ col → r ≠ t → r ≠ s → r ≠ frontier → r ≠ jdx →
        z.regs r = y.regs r := by
  have hpvn : pV + 1 + n < f := hpv.1
  have hn1 : Fits w (n + 1) := hfit.of_le (by omega)
  unfold column
  wram_exec [r_fr, r_cnt, r_one]
  refine WP.name fun y₀ hy₀ => ?_
  have y₀jdx : y₀.regs jdx = 0 := by subst hy₀; wram_simp
  have y₀col : y₀.regs col = F := by subst hy₀; wram_simp
  have y₀fr : y₀.regs frontier = F + (n + 1) := by subst hy₀; wram_simp
  have y₀F : y₀.mem F = n := by subst hy₀; wram_simp
  have y₀m : ∀ a, a ≠ F → y₀.mem a = y.mem a := by intro a ha; subst hy₀; wram_simp
  have y₀r : ∀ r : Fin 106, 90 ≤ r.val → r ≠ col → r ≠ t → r ≠ frontier → r ≠ jdx →
      y₀.regs r = y.regs r := by
    intro r hr h₁ h₂ h₃ h₄; subst hy₀; wram_simp
  have y₀pv : y₀.regs pv = pV := by
    rw [y₀r pv (by decide) (by decide) (by decide) (by decide) (by decide), r_pv]
  have y₀two : y₀.regs two = 2 := by
    rw [y₀r two (by decide) (by decide) (by decide) (by decide) (by decide), r_two]
  have y₀one : y₀.regs one = 1 := by
    rw [y₀r one (by decide) (by decide) (by decide) (by decide) (by decide), r_one]
  have y₀idx : y₀.regs idx = i := by
    rw [y₀r idx (by decide) (by decide) (by decide) (by decide) (by decide), r_idx]
  have y₀cnt : y₀.regs cnt = n := by
    rw [y₀r cnt (by decide) (by decide) (by decide) (by decide) (by decide), r_cnt]
  have hm₀ : ∀ a < f, y₀.mem a = y.mem a := fun a ha => y₀m a (by omega)
  have hadr : ∀ j < n, pV + 2 + j < f ∧ y.mem (pV + 2 + j) + 1 + i < f := by
    intro j hj
    have hVj := (hpv.2.2.2 ⟨j, hj⟩).1
    exact ⟨by omega, by simp only at hVj; omega⟩
  have hQ₀ : GInv y₀ F (fun j => y.mem (y.mem (pV + 2 + j) + 1 + i)) (y₀.regs jdx) y₀ :=
    ⟨fun r _ _ _ _ => rfl, fun j hj => by rw [y₀jdx] at hj; omega, fun a _ => rfl⟩
  obtain ⟨y₁, hrun₁, ⟨q_regs, q_pre, q_out⟩, -⟩ := ExecWithin.loop_count (index := jdx)
    (limit := cnt) (N := n) (body := gather)
    (GInv y₀ F (fun j => y.mem (y.mem (pV + 2 + j) + 1 + i)))
    (fun z hz => by rw [hz.1 cnt (by decide) (by decide) (by decide) (by decide), y₀cnt])
    (gather_exec y₀ y₀pv y₀two y₀one y₀idx y₀col hm₀ hfF hadr (hfit.of_le (by omega)))
    (by omega) hQ₀
  rw [y₀jdx, Nat.sub_zero] at hrun₁
  have hm₁ : ∀ a < F, y₁.mem a = y.mem a := fun a ha => by
    rw [q_out a (by omega), y₀m a (by omega)]
  have hT : n * (10 + 2) + 2 + 5 = 12 * n + 7 := by ring
  refine WP.of_execWithin hrun₁ ⟨by omega, ?_, ?_, ?_, hm₁, fun r hr h₁ h₂ h₃ h₄ h₅ => ?_⟩
  · rw [q_regs col (by decide) (by decide) (by decide) (by decide), y₀col]
  · rw [q_regs frontier (by decide) (by decide) (by decide) (by decide), y₀fr]
  · refine ⟨by omega, by rw [q_out F (by omega), y₀F], fun j => ?_⟩
    rw [q_pre j j.2]
    exact ((hpv.2.2.2 j).2.2 ⟨i, hlt⟩).mono_mem (fun a ha => hm₁ a (by omega)) |>.mono
      (by omega)
  · rw [q_regs r hr h₂ h₃ h₅, y₀r r hr h₁ h₂ h₄ h₅]

/-- The invariant of the outer loop after `i` rounds, for the initial data `x`, the initial
frontier `f` and the cells `A` allocated by a round: the registers, the length cell of the
result, the entries `i' < i` (each at or above `f + k + 1`, with its two pointers above it), the
frontier and the memory below `f`. -/
def Inv (w : ℕ) (x : Data 106) {k n : ℕ} (V : Fin n → Fin k → ℚ) (c : Fin n → ℚ)
    (f A i : ℕ) (y : Data 106) : Prop :=
  y.regs pv = x.regs pv ∧ y.regs pc = x.regs pc ∧ y.regs beta = radix w ∧
    y.regs half = w / 2 ∧ y.regs res = f ∧ y.regs one = 1 ∧ y.regs two = 2 ∧
    y.regs cnt = n ∧ y.regs dim = k ∧ y.regs out = f + 1 + i ∧
    f + k + 1 ≤ y.regs frontier ∧ y.regs frontier ≤ f + k + 1 + i * A ∧ y.mem f = k ∧
    (∀ i' : Fin k, (i' : ℕ) < i → f + k + 1 ≤ y.mem (f + 1 + i') ∧
      y.mem (f + 1 + i') + 2 ≤ y.mem (y.mem (f + 1 + i')) ∧
      y.mem (f + 1 + i') + 2 ≤ y.mem (y.mem (f + 1 + i') + 1) ∧
      RatAt w y.mem (y.mem (f + 1 + i')) ((∑ j, c j • V j) i') (y.regs frontier)) ∧
    (∀ a < f, y.mem a = x.mem a)

/-- **One round.** From the invariant after `i < k` rounds, `body` reaches the invariant after
`i + 1` rounds within `bodyTime n β ℓ` instructions. -/
theorem body_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 106) {k n : ℕ} {V : Fin n → Fin k → ℚ}
    {c : Fin n → ℚ} {f β ℓ : ℕ}
    (hpv : VecListAt w x.mem (x.regs pv) V f) (hpc : VecAt w x.mem (x.regs pc) c f)
    (hVb : ∀ j i, ratBits (V j i) ≤ β) (hVd : ∀ j i, ratDigits w (V j i) ≤ ℓ)
    (hcb : ∀ j, ratBits (c j) ≤ β) (hcd : ∀ j, ratDigits w (c j) ≤ ℓ)
    (hfit : Fits w (f + alloc k n β ℓ)) (y : Data 106)
    (hy : Inv w x V c f (bodyAlloc n β ℓ) (y.regs idx) y) (hlt : y.regs idx < k) :
    ∃ z, ExecWithin w body y z (bodyTime n β ℓ) ∧
      Inv w x V c f (bodyAlloc n β ℓ) (y.regs idx + 1) z ∧ z.regs idx = y.regs idx + 1 := by
  obtain ⟨i, hi⟩ : ∃ i, y.regs idx = i := ⟨_, rfl⟩
  rw [hi] at hy hlt ⊢
  obtain ⟨g_pv, g_pc, g_beta, g_half, g_res, g_one, g_two, g_cnt, g_dim, g_out, hF0, hF, hk,
    hent, hmem⟩ := hy
  obtain ⟨F, hFr⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
  rw [hFr] at hF0 hF hent
  obtain ⟨pV, hpV⟩ : ∃ p, x.regs pv = p := ⟨_, rfl⟩
  obtain ⟨pC, hpC⟩ : ∃ p, x.regs pc = p := ⟨_, rfl⟩
  rw [hpV] at hpv g_pv
  rw [hpC] at hpc g_pc
  have hal : alloc k n β ℓ = k + 1 + k * bodyAlloc n β ℓ := rfl
  have hba : bodyAlloc n β ℓ = n + 1 + RatDot.alloc n β ℓ := rfl
  have hbt : bodyTime n β ℓ = RatDot.time n β ℓ + 12 * n + 17 := rfl
  have hiA : (i + 1) * bodyAlloc n β ℓ ≤ k * bodyAlloc n β ℓ := Nat.mul_le_mul_right _ hlt
  have hsA : (i + 1) * bodyAlloc n β ℓ = i * bodyAlloc n β ℓ + bodyAlloc n β ℓ :=
    Nat.succ_mul _ _
  have hpvn : pV + 1 + n < f := hpv.1
  obtain ⟨y₁, hrun₁, y₁col, y₁fr, hcolV, hm₁, y₁r⟩ := column_exec y hlt
    (hpv.mono_mem hmem) (by omega : f ≤ F) g_pv g_two g_one hi g_cnt hFr (hfit.of_le (by omega))
  have hcV : VecAt w y₁.mem pC c (F + (n + 1)) :=
    vecAt_mono (hpc.mono_mem fun a ha => by rw [hm₁ a (by omega), hmem a ha]) (by omega)
  have y₁pc : y₁.regs pc = pC := by
    rw [y₁r pc (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), g_pc]
  have y₁beta : y₁.regs beta = radix w := by
    rw [y₁r beta (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      g_beta]
  have y₁half : y₁.regs half = w / 2 := by
    rw [y₁r half (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      g_half]
  unfold body
  refine WP.exists_execWithin (WP.seq (WP.of_execWithin hrun₁ ?_))
  wram_exec [y₁pc, y₁col, y₁beta, y₁half, y₁fr]
  refine WP.name fun x₂ hx₂ => ?_
  -- 2. the dot product `c ⬝ᵥ (V j i)_j` at `F + (n + 1)`
  have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
  have e₁ : x₂.regs dPa = pC := by subst hx₂; wram_simp
  have e₂ : x₂.regs dPb = F := by subst hx₂; wram_simp
  have e₃ : x₂.regs dBeta = radix w := by subst hx₂; wram_simp
  have e₄ : x₂.regs dHalf = w / 2 := by subst hx₂; wram_simp
  have e₅ : x₂.regs dFrontier = F + (n + 1) := by subst hx₂; wram_simp
  have g₂ : ∀ r : Fin 106, 90 ≤ r.val → x₂.regs r = y₁.regs r := by
    intro r hr
    have n₁ : r ≠ dPa := fin_ne_of_lt hr (by decide)
    have n₂ : r ≠ dPb := fin_ne_of_lt hr (by decide)
    have n₃ : r ≠ dBeta := fin_ne_of_lt hr (by decide)
    have n₄ : r ≠ dHalf := fin_ne_of_lt hr (by decide)
    have n₅ : r ≠ dFrontier := fin_ne_of_lt hr (by decide)
    subst hx₂; wram_simp
  wram_call (RatDot.exec hw (x₂.comap (natBank (k := 90) (n := 106) (by norm_num)))
    (u := c) (v := fun j => V j ⟨i, hlt⟩) (f := F + (n + 1)) (β := β) (ℓ := ℓ) e₃ e₄ e₅
    (by show VecAt w x₂.mem (x₂.regs dPa) c _; rw [e₁, em₂]; exact hcV)
    (by show VecAt w x₂.mem (x₂.regs dPb) _ _; rw [e₂, em₂]; exact hcolV)
    hcb hcd (fun j => hVb j _) (fun j => hVd j _) (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₂ ⟨⟨hres₂, hR₂, hp₂, hq₂, hhi₂, hmem₂, -, -, -, -⟩, hout₂⟩
  have hres₂' : y₂.regs dRes = F + (n + 1) := hres₂
  obtain ⟨F₂, hF₂⟩ : ∃ F', y₂.regs dFrontier = F' := ⟨_, rfl⟩
  have hR₂' : RatAt w y₂.mem (F + (n + 1)) ((∑ j, c j • V j) ⟨i, hlt⟩) F₂ := by
    rw [sum_smul_apply]; exact hF₂ ▸ hR₂
  have hhi₂' : F₂ ≤ F + (n + 1) + RatDot.alloc n β ℓ := hF₂ ▸ hhi₂
  have hFF₂ : F + (n + 1) + 1 < F₂ := hR₂'.1
  have k₂ : ∀ r : Fin 106, 90 ≤ r.val → y₂.regs r = y₁.regs r :=
    fun r hr => by rw [hout₂ r (natBank_ne _ hr), g₂ r hr]
  have kz : ∀ r : Fin 106, 90 ≤ r.val → r ≠ col → r ≠ t → r ≠ s → r ≠ frontier → r ≠ jdx →
      y₂.regs r = y.regs r := fun r hr h₁ h₂ h₃ h₄ h₅ => by rw [k₂ r hr, y₁r r hr h₁ h₂ h₃ h₄ h₅]
  have y₂out : y₂.regs out = f + 1 + i := by
    rw [kz out (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), g_out]
  have y₂one : y₂.regs one = 1 := by
    rw [kz one (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), g_one]
  have y₂idx : y₂.regs idx = i := by
    rw [kz idx (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hi]
  have hm₂ : ∀ a < F, y₂.mem a = y.mem a := fun a ha => by
    rw [hmem₂ a (by omega), em₂, hm₁ a ha]
  have hfo : Fits w (f + 1 + i + 1) := hfit.of_le (by omega)
  wram_exec [hres₂', y₂out, hF₂, y₂one, y₂idx]
  unfold Inv
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun i' hi' => ?_, fun a ha => ?_⟩,
    by wram_simp⟩
  · wram_simp
    rw [kz pv (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), g_pv, hpV]
  · wram_simp
    rw [kz pc (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), g_pc, hpC]
  · wram_simp
    rw [kz beta (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), g_beta]
  · wram_simp
    rw [kz half (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), g_half]
  · wram_simp
    rw [kz res (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), g_res]
  · wram_simp
    exact y₂one
  · wram_simp
    rw [kz two (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), g_two]
  · wram_simp
    rw [kz cnt (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), g_cnt]
  · wram_simp
    rw [kz dim (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), g_dim]
  · wram_simp; omega
  · wram_simp; omega
  · wram_simp; omega
  · wram_simp; rw [hm₂ f (by omega), hk]
  · by_cases hij : (i' : ℕ) = i
    · have hi'' : i' = ⟨i, hlt⟩ := Fin.ext hij
      subst hi''
      wram_simp
      refine ⟨by omega, hp₂, hq₂, ?_⟩
      exact ratAt_update_of_lt hR₂' (by omega) (by omega) (by omega)
    · have hi'' : (i' : ℕ) < i := by omega
      obtain ⟨h₁, h₂, h₃, h₄⟩ := hent i' hi''
      have hP := h₄.1
      have r₀ : y₂.mem (f + 1 + i') = y.mem (f + 1 + i') := hm₂ _ (by omega)
      have r₁ : y₂.mem (y.mem (f + 1 + i')) = y.mem (y.mem (f + 1 + i')) := hm₂ _ (by omega)
      have r₂ : y₂.mem (y.mem (f + 1 + i') + 1) = y.mem (y.mem (f + 1 + i') + 1) :=
        hm₂ _ (by omega)
      wram_simp [r₀, r₁, r₂]
      refine ⟨h₁, h₂, h₃, ?_⟩
      refine ratAt_update_of_lt ((h₄.mono_mem fun a ha => hm₂ a ha).mono (by omega))
        (by omega) (by omega) (by omega)
  · wram_simp
    rw [hm₂ a (by omega), hmem a ha]

/-- **Linear combination.** For `w ≥ 2`, a list of vectors `V : Fin n → Fin k → ℚ` at `pv`
(`VecListAt`: the numbers `n` and `k`, then pointers to the vectors) and coefficients
`c : Fin n → ℚ` at `pc` (`VecAt`) below the frontier `f`, the radix in `beta`, the half width
`w / 2` in `half`, entries of at most `β` bits and `ℓ` digits, and the largest address
`f + alloc k n β ℓ` fitting a word, the program writes the vector `Σⱼ cⱼ • Vⱼ` at `f` (`VecAt`:
the length cell `f`, the pointer cells `f + 1 + i`, and the entries at or above `f + k + 1`, each
with its two pointers above it), leaves `f` in `res` and advances the frontier past it, at most to
`f + alloc k n β ℓ`, within `time k n β ℓ` instructions. Memory below `f`, the radix, `half`, `pv`
and `pc` are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 106) {k n : ℕ} {V : Fin n → Fin k → ℚ}
    {c : Fin n → ℚ} {f β ℓ : ℕ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hpv : VecListAt w x.mem (x.regs pv) V f) (hpc : VecAt w x.mem (x.regs pc) c f)
    (hVb : ∀ j i, ratBits (V j i) ≤ β) (hVd : ∀ j i, ratDigits w (V j i) ≤ ℓ)
    (hcb : ∀ j, ratBits (c j) ≤ β) (hcd : ∀ j, ratDigits w (c j) ≤ ℓ)
    (hfit : Fits w (f + alloc k n β ℓ)) :
    ∃ y, ExecWithin w program x y (time k n β ℓ) ∧
      y.regs res = f ∧ VecAt w y.mem f (∑ j, c j • V j) (y.regs frontier) ∧
      (∀ i : Fin k, f + k + 1 ≤ y.mem (f + 1 + i) ∧
        y.mem (f + 1 + i) + 2 ≤ y.mem (y.mem (f + 1 + i)) ∧
        y.mem (f + 1 + i) + 2 ≤ y.mem (y.mem (f + 1 + i) + 1)) ∧
      y.regs frontier ≤ f + alloc k n β ℓ ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs beta = radix w ∧ y.regs half = w / 2 ∧ y.regs pv = x.regs pv ∧
      y.regs pc = x.regs pc := by
  obtain ⟨pV, hpV⟩ : ∃ p, x.regs pv = p := ⟨_, rfl⟩
  have hpv' := hpv
  rw [hpV] at hpv'
  obtain ⟨hpn, hn, hk, -⟩ := hpv'
  have hal : alloc k n β ℓ = k + 1 + k * bodyAlloc n β ℓ := rfl
  have h1 : Fits w 1 := fits_one (by omega)
  have h2 : Fits w 2 := (fits_self w).of_le hw
  have hfk : Fits w (f + (k + 1)) := hfit.of_le (by omega)
  have hk1 : Fits w (k + 1) := hfit.of_le (by omega)
  have hp1 : Fits w (pV + 1) := hfit.of_le (by omega)
  have hf1 : Fits w (f + 1) := hfit.of_le (by omega)
  unfold program
  wram_exec [hpV, hn, hk, hf]
  refine WP.name fun x₀ hx₀ => ?_
  have hx₀i : x₀.regs idx = 0 := by subst hx₀; wram_simp
  have hx₀P : Inv w x V c f (bodyAlloc n β ℓ) (x₀.regs idx) x₀ := by
    rw [hx₀i]
    unfold Inv
    refine ⟨by subst hx₀; wram_simp, by subst hx₀; wram_simp, by subst hx₀; wram_simp [hbeta],
      by subst hx₀; wram_simp [hhalf], by subst hx₀; wram_simp, by subst hx₀; wram_simp,
      by subst hx₀; wram_simp, by subst hx₀; wram_simp, by subst hx₀; wram_simp,
      by subst hx₀; wram_simp, by subst hx₀; wram_simp; omega, by subst hx₀; wram_simp; omega,
      by subst hx₀; wram_simp, fun i hi => absurd hi (Nat.not_lt_zero _),
      fun a ha => by subst hx₀; wram_simp⟩
  obtain ⟨y, hrun, hPy, -⟩ := ExecWithin.loop_count (index := idx) (limit := dim) (N := k)
    (body := body) (Inv w x V c f (bodyAlloc n β ℓ)) (fun y hy => hy.2.2.2.2.2.2.2.2.1)
    (body_exec hw x hpv hpc hVb hVd hcb hcd hfit) (by omega) hx₀P
  rw [hx₀i, Nat.sub_zero] at hrun
  obtain ⟨g_pv, g_pc, g_beta, g_half, g_res, -, -, -, -, -, hF0, hF, hyk, hent, hmem⟩ := hPy
  have hT : k * (bodyTime n β ℓ + 2) + 2 + 11 = time k n β ℓ := by unfold time; ring
  refine WP.of_execWithin hrun ⟨by omega, g_res, ⟨by omega, hyk, fun i => ?_⟩,
    fun i => ?_, by omega, hmem, g_beta, g_half, g_pv, g_pc⟩
  · exact (hent i i.2).2.2.2
  · exact ⟨(hent i i.2).1, (hent i i.2).2.1, (hent i i.2).2.2.1⟩

/-- **Linear combination on renamed registers.** `LinComb.exec` for the program run on the
registers chosen by an injective `g`; the registers outside the image of `g` are unchanged. -/
theorem exec_rename {r w : ℕ} (g : Fin 106 → Fin r) (hg : g.Injective) (hw : 2 ≤ w)
    (x : Data r) {k n : ℕ} {V : Fin n → Fin k → ℚ} {c : Fin n → ℚ} {f β ℓ : ℕ}
    (hbeta : x.regs (g beta) = radix w) (hhalf : x.regs (g half) = w / 2)
    (hf : x.regs (g frontier) = f)
    (hpv : VecListAt w x.mem (x.regs (g pv)) V f) (hpc : VecAt w x.mem (x.regs (g pc)) c f)
    (hVb : ∀ j i, ratBits (V j i) ≤ β) (hVd : ∀ j i, ratDigits w (V j i) ≤ ℓ)
    (hcb : ∀ j, ratBits (c j) ≤ β) (hcd : ∀ j, ratDigits w (c j) ≤ ℓ)
    (hfit : Fits w (f + alloc k n β ℓ)) :
    ∃ y, ExecWithin w (program.rename g) x y (time k n β ℓ) ∧
      y.regs (g res) = f ∧ VecAt w y.mem f (∑ j, c j • V j) (y.regs (g frontier)) ∧
      (∀ i : Fin k, f + k + 1 ≤ y.mem (f + 1 + i) ∧
        y.mem (f + 1 + i) + 2 ≤ y.mem (y.mem (f + 1 + i)) ∧
        y.mem (f + 1 + i) + 2 ≤ y.mem (y.mem (f + 1 + i) + 1)) ∧
      y.regs (g frontier) ≤ f + alloc k n β ℓ ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs (g beta) = radix w ∧ y.regs (g half) = w / 2 ∧ y.regs (g pv) = x.regs (g pv) ∧
      y.regs (g pc) = x.regs (g pc) ∧ ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩, hframe⟩ :=
    ExecWithin.rename_post hg
      (exec hw (x.comap g) hbeta hhalf hf hpv hpc hVb hVd hcb hcd hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, hframe⟩

end LinComb

/-! ### Closed-form bounds on the costs

With `b = β + 1`, `d = ℓ + 1` and the dimensions plus one, every cost above is bounded by a single
monomial: each monomial of the exact polynomial is at most the leading one, since all variables
are at least one (`RatVec.pow_mul_le`). -/

namespace RatVec

/-- Monomials in variables `≥ 1` grow with their exponents. -/
theorem pow_mul_le {b d K i j l I J L : ℕ} (hb : 1 ≤ b) (hd : 1 ≤ d) (hK : 1 ≤ K)
    (hi : i ≤ I) (hj : j ≤ J) (hl : l ≤ L) : b ^ i * d ^ j * K ^ l ≤ b ^ I * d ^ J * K ^ L :=
  Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right hb hi) (Nat.pow_le_pow_right hd hj))
    (Nat.pow_le_pow_right hK hl)

end RatVec

namespace RatDot

open RatVec

/-- One round: `bodyTime k β ℓ + 2 ≤ 38573 (β + 1) (ℓ + 1)² (k + 1)²`. -/
theorem bodyTime_le (k β ℓ : ℕ) :
    bodyTime k β ℓ + 2 ≤ 38573 * ((β + 1) * (ℓ + 1) ^ 2 * (k + 1) ^ 2) := by
  unfold bodyTime RatMul.time RatAdd.time
  have hb : 1 ≤ β + 1 := by omega
  have hd : 1 ≤ ℓ + 1 := by omega
  have hK : 1 ≤ k + 1 := by omega
  generalize β + 1 = b at *
  generalize ℓ + 1 = d at *
  generalize k + 1 = K at *
  have m₁ := pow_mul_le (i := 1) (j := 1) (l := 0) (I := 1) (J := 2) (L := 2) hb hd hK
    (by norm_num) (by norm_num) (by norm_num)
  have m₂ := pow_mul_le (i := 1) (j := 0) (l := 0) (I := 1) (J := 2) (L := 2) hb hd hK
    (by norm_num) (by norm_num) (by norm_num)
  have m₃ := pow_mul_le (i := 0) (j := 2) (l := 0) (I := 1) (J := 2) (L := 2) hb hd hK
    (by norm_num) (by norm_num) (by norm_num)
  have m₄ := pow_mul_le (i := 0) (j := 1) (l := 0) (I := 1) (J := 2) (L := 2) hb hd hK
    (by norm_num) (by norm_num) (by norm_num)
  have m₅ := pow_mul_le (i := 0) (j := 0) (l := 0) (I := 1) (J := 2) (L := 2) hb hd hK
    (by norm_num) (by norm_num) (by norm_num)
  have m₆ := pow_mul_le (i := 1) (j := 1) (l := 2) (I := 1) (J := 2) (L := 2) hb hd hK
    (by norm_num) (by norm_num) (by norm_num)
  have m₇ := pow_mul_le (i := 1) (j := 0) (l := 1) (I := 1) (J := 2) (L := 2) hb hd hK
    (by norm_num) (by norm_num) (by norm_num)
  have m₈ := pow_mul_le (i := 0) (j := 2) (l := 2) (I := 1) (J := 2) (L := 2) hb hd hK
    (by norm_num) (by norm_num) (by norm_num)
  have m₉ := pow_mul_le (i := 0) (j := 1) (l := 1) (I := 1) (J := 2) (L := 2) hb hd hK
    (by norm_num) (by norm_num) (by norm_num)
  simp only [pow_zero, pow_one, mul_one, one_mul] at m₁ m₂ m₃ m₄ m₅ m₆ m₇ m₈ m₉
  nlinarith [m₁, m₂, m₃, m₄, m₅, m₆, m₇, m₈, m₉]

/-- One round: `bodyAlloc k β ℓ ≤ 891 (β + 1) (ℓ + 1) (k + 1)²`. -/
theorem bodyAlloc_le (k β ℓ : ℕ) :
    bodyAlloc k β ℓ ≤ 891 * ((β + 1) * (ℓ + 1) * (k + 1) ^ 2) := by
  unfold bodyAlloc RatMul.alloc RatAdd.alloc
  have hb : 1 ≤ β + 1 := by omega
  have hd : 1 ≤ ℓ + 1 := by omega
  have hK : 1 ≤ k + 1 := by omega
  generalize β + 1 = b at *
  generalize ℓ + 1 = d at *
  generalize k + 1 = K at *
  have m₁ := pow_mul_le (i := 1) (j := 1) (l := 0) (I := 1) (J := 1) (L := 2) hb hd hK
    (by norm_num) (by norm_num) (by norm_num)
  have m₂ := pow_mul_le (i := 1) (j := 0) (l := 0) (I := 1) (J := 1) (L := 2) hb hd hK
    (by norm_num) (by norm_num) (by norm_num)
  have m₃ := pow_mul_le (i := 0) (j := 1) (l := 0) (I := 1) (J := 1) (L := 2) hb hd hK
    (by norm_num) (by norm_num) (by norm_num)
  have m₄ := pow_mul_le (i := 0) (j := 0) (l := 0) (I := 1) (J := 1) (L := 2) hb hd hK
    (by norm_num) (by norm_num) (by norm_num)
  have m₅ := pow_mul_le (i := 1) (j := 0) (l := 1) (I := 1) (J := 1) (L := 2) hb hd hK
    (by norm_num) (by norm_num) (by norm_num)
  have m₆ := pow_mul_le (i := 0) (j := 1) (l := 1) (I := 1) (J := 1) (L := 2) hb hd hK
    (by norm_num) (by norm_num) (by norm_num)
  simp only [pow_zero, pow_one, mul_one, one_mul] at m₁ m₂ m₃ m₄ m₅ m₆
  nlinarith [m₁, m₂, m₃, m₄, m₅, m₆]

/-- **Closed form of `coreTime`.** `coreTime k β ℓ ≤ 38601 (k + 1)³ (β + 1) (ℓ + 1)²`. -/
theorem coreTime_le (k β ℓ : ℕ) :
    coreTime k β ℓ ≤ 38601 * (k + 1) ^ 3 * (β + 1) * (ℓ + 1) ^ 2 := by
  unfold coreTime
  have h₁ : k * (bodyTime k β ℓ + 2) ≤
      (k + 1) * (38573 * ((β + 1) * (ℓ + 1) ^ 2 * (k + 1) ^ 2)) :=
    Nat.mul_le_mul (by omega) (bodyTime_le k β ℓ)
  have h₂ : 1 ≤ (k + 1) ^ 3 * (β + 1) * (ℓ + 1) ^ 2 := Nat.one_le_iff_ne_zero.2 (by positivity)
  nlinarith [h₁, h₂]

/-- **Closed form of `time`.** `RatDot.time k β ℓ ≤ 40000 (k + 1)³ (β + 1) (ℓ + 1)²`: cubic in the
length, linear in the bit bound and quadratic in the digit bound. -/
theorem time_le (k β ℓ : ℕ) : time k β ℓ ≤ 40000 * (k + 1) ^ 3 * (β + 1) * (ℓ + 1) ^ 2 := by
  have h₁ := coreTime_le k β ℓ
  have h₂ : 1 ≤ (k + 1) ^ 3 * (β + 1) * (ℓ + 1) ^ 2 := Nat.one_le_iff_ne_zero.2 (by positivity)
  unfold time
  nlinarith [h₁, h₂]

/-- **Closed form of `alloc`.** `RatDot.alloc k β ℓ ≤ 900 (k + 1)³ (β + 1) (ℓ + 1)`. -/
theorem alloc_le (k β ℓ : ℕ) : alloc k β ℓ ≤ 900 * (k + 1) ^ 3 * (β + 1) * (ℓ + 1) := by
  unfold alloc
  have h₁ : k * bodyAlloc k β ℓ ≤ (k + 1) * (891 * ((β + 1) * (ℓ + 1) * (k + 1) ^ 2)) :=
    Nat.mul_le_mul (by omega) (bodyAlloc_le k β ℓ)
  have h₂ : 1 ≤ (k + 1) ^ 3 * (β + 1) * (ℓ + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
  nlinarith [h₁, h₂]

end RatDot

namespace MatVec

/-- **Closed form of `time`.** `MatVec.time k l β ℓ ≤ 40000 (k + 1) (l + 1)³ (β + 1) (ℓ + 1)²`. -/
theorem time_le (k l β ℓ : ℕ) :
    time k l β ℓ ≤ 40000 * (k + 1) * (l + 1) ^ 3 * (β + 1) * (ℓ + 1) ^ 2 := by
  unfold time
  have hX : 1 ≤ (l + 1) ^ 3 * (β + 1) * (ℓ + 1) ^ 2 := Nat.one_le_iff_ne_zero.2 (by positivity)
  have h₁ : k * (RatDot.coreTime l β ℓ + 14) ≤
      (k + 1) * (38601 * ((l + 1) ^ 3 * (β + 1) * (ℓ + 1) ^ 2) + 14) := by
    have := RatDot.coreTime_le l β ℓ
    exact Nat.mul_le_mul (by omega) (by nlinarith)
  have h₂ : k + 1 ≤ (k + 1) * ((l + 1) ^ 3 * (β + 1) * (ℓ + 1) ^ 2) :=
    Nat.le_mul_of_pos_right _ (by omega)
  nlinarith [h₁, h₂]

/-- **Closed form of `alloc`.** `MatVec.alloc k l β ℓ ≤ 1000 (k + 1) (l + 1)³ (β + 1) (ℓ + 1)`. -/
theorem alloc_le (k l β ℓ : ℕ) :
    alloc k l β ℓ ≤ 1000 * (k + 1) * (l + 1) ^ 3 * (β + 1) * (ℓ + 1) := by
  unfold alloc
  have hX : 1 ≤ (l + 1) ^ 3 * (β + 1) * (ℓ + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
  have h₁ : k * RatDot.alloc l β ℓ ≤ (k + 1) * (900 * ((l + 1) ^ 3 * (β + 1) * (ℓ + 1))) := by
    have := RatDot.alloc_le l β ℓ
    exact Nat.mul_le_mul (by omega) (by nlinarith)
  have h₂ : k + 1 ≤ (k + 1) * ((l + 1) ^ 3 * (β + 1) * (ℓ + 1)) :=
    Nat.le_mul_of_pos_right _ (by omega)
  nlinarith [h₁, h₂]

end MatVec

namespace Form

/-- `bits n β + 1 ≤ 4 (β + 1) (n + 1)`. -/
theorem bits_succ_le (n β : ℕ) : bits n β + 1 ≤ 4 * (β + 1) * (n + 1) := by
  unfold bits; nlinarith

/-- `digits n ℓ + 1 ≤ 4 (ℓ + 1) (n + 1)`. -/
theorem digits_succ_le (n ℓ : ℕ) : digits n ℓ + 1 ≤ 4 * (ℓ + 1) * (n + 1) := by
  unfold digits; nlinarith

/-- **Closed form of `time`.** `Form.time n β ℓ ≤ 3 · 10⁶ (n + 1)⁶ (β + 1) (ℓ + 1)²`. -/
theorem time_le (n β ℓ : ℕ) : time n β ℓ ≤ 3000000 * (n + 1) ^ 6 * (β + 1) * (ℓ + 1) ^ 2 := by
  have e₁ : (bits n β + 1) * (digits n ℓ + 1) ^ 2 ≤
      (4 * (β + 1) * (n + 1)) * (4 * (ℓ + 1) * (n + 1)) ^ 2 :=
    Nat.mul_le_mul (bits_succ_le n β) (Nat.pow_le_pow_left (digits_succ_le n ℓ) 2)
  have h₁ : RatDot.time n (bits n β) (digits n ℓ) ≤
      2560000 * ((n + 1) ^ 6 * (β + 1) * (ℓ + 1) ^ 2) := by
    calc RatDot.time n (bits n β) (digits n ℓ)
        ≤ 40000 * (n + 1) ^ 3 * (bits n β + 1) * (digits n ℓ + 1) ^ 2 := RatDot.time_le _ _ _
      _ = 40000 * (n + 1) ^ 3 * ((bits n β + 1) * (digits n ℓ + 1) ^ 2) := by ring
      _ ≤ 40000 * (n + 1) ^ 3 * ((4 * (β + 1) * (n + 1)) * (4 * (ℓ + 1) * (n + 1)) ^ 2) :=
          Nat.mul_le_mul_left _ e₁
      _ = 2560000 * ((n + 1) ^ 6 * (β + 1) * (ℓ + 1) ^ 2) := by ring
  have h₂ : MatVec.time n n β ℓ ≤ 40000 * ((n + 1) ^ 6 * (β + 1) * (ℓ + 1) ^ 2) := by
    have hN : (n + 1) ^ 4 ≤ (n + 1) ^ 6 := Nat.pow_le_pow_right (by omega) (by omega)
    calc MatVec.time n n β ℓ ≤ 40000 * (n + 1) * (n + 1) ^ 3 * (β + 1) * (ℓ + 1) ^ 2 :=
          MatVec.time_le _ _ _ _
      _ = 40000 * ((n + 1) ^ 4 * ((β + 1) * (ℓ + 1) ^ 2)) := by ring
      _ ≤ 40000 * ((n + 1) ^ 6 * ((β + 1) * (ℓ + 1) ^ 2)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hN)
      _ = 40000 * ((n + 1) ^ 6 * (β + 1) * (ℓ + 1) ^ 2) := by ring
  have h₃ : 1 ≤ (n + 1) ^ 6 * (β + 1) * (ℓ + 1) ^ 2 := Nat.one_le_iff_ne_zero.2 (by positivity)
  unfold time
  nlinarith [h₁, h₂, h₃]

/-- **Closed form of `alloc`.** `Form.alloc n β ℓ ≤ 16000 (n + 1)⁵ (β + 1) (ℓ + 1)`. -/
theorem alloc_le (n β ℓ : ℕ) : alloc n β ℓ ≤ 16000 * (n + 1) ^ 5 * (β + 1) * (ℓ + 1) := by
  have e₁ : (bits n β + 1) * (digits n ℓ + 1) ≤
      (4 * (β + 1) * (n + 1)) * (4 * (ℓ + 1) * (n + 1)) :=
    Nat.mul_le_mul (bits_succ_le n β) (digits_succ_le n ℓ)
  have h₁ : RatDot.alloc n (bits n β) (digits n ℓ) ≤
      14400 * ((n + 1) ^ 5 * (β + 1) * (ℓ + 1)) := by
    calc RatDot.alloc n (bits n β) (digits n ℓ)
        ≤ 900 * (n + 1) ^ 3 * (bits n β + 1) * (digits n ℓ + 1) := RatDot.alloc_le _ _ _
      _ = 900 * (n + 1) ^ 3 * ((bits n β + 1) * (digits n ℓ + 1)) := by ring
      _ ≤ 900 * (n + 1) ^ 3 * ((4 * (β + 1) * (n + 1)) * (4 * (ℓ + 1) * (n + 1))) :=
          Nat.mul_le_mul_left _ e₁
      _ = 14400 * ((n + 1) ^ 5 * (β + 1) * (ℓ + 1)) := by ring
  have h₂ : MatVec.alloc n n β ℓ ≤ 1000 * ((n + 1) ^ 5 * (β + 1) * (ℓ + 1)) := by
    have hN : (n + 1) ^ 4 ≤ (n + 1) ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
    calc MatVec.alloc n n β ℓ ≤ 1000 * (n + 1) * (n + 1) ^ 3 * (β + 1) * (ℓ + 1) :=
          MatVec.alloc_le _ _ _ _
      _ = 1000 * ((n + 1) ^ 4 * ((β + 1) * (ℓ + 1))) := by ring
      _ ≤ 1000 * ((n + 1) ^ 5 * ((β + 1) * (ℓ + 1))) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hN)
      _ = 1000 * ((n + 1) ^ 5 * (β + 1) * (ℓ + 1)) := by ring
  have h₃ : 1 ≤ (n + 1) ^ 5 * (β + 1) * (ℓ + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
  unfold alloc
  nlinarith [h₁, h₂, h₃]

end Form

namespace LinComb

/-- **Closed form of `time`.** `LinComb.time k n β ℓ ≤ 41000 (k + 1) (n + 1)³ (β + 1) (ℓ + 1)²`. -/
theorem time_le (k n β ℓ : ℕ) :
    time k n β ℓ ≤ 41000 * (k + 1) * (n + 1) ^ 3 * (β + 1) * (ℓ + 1) ^ 2 := by
  have hZ : 1 ≤ (n + 1) ^ 3 * (β + 1) * (ℓ + 1) ^ 2 := Nat.one_le_iff_ne_zero.2 (by positivity)
  have hn : n + 1 ≤ (n + 1) ^ 3 * (β + 1) * (ℓ + 1) ^ 2 := by
    calc n + 1 = (n + 1) ^ 1 * 1 * 1 := by ring
      _ ≤ (n + 1) ^ 3 * (β + 1) * (ℓ + 1) ^ 2 :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) (by omega))
          (by omega)) (Nat.one_le_iff_ne_zero.2 (by positivity))
  have h₁ : bodyTime n β ℓ + 2 ≤ 40031 * ((n + 1) ^ 3 * (β + 1) * (ℓ + 1) ^ 2) := by
    have := RatDot.time_le n β ℓ
    unfold bodyTime
    nlinarith
  have h₂ : k * (bodyTime n β ℓ + 2) ≤
      (k + 1) * (40031 * ((n + 1) ^ 3 * (β + 1) * (ℓ + 1) ^ 2)) :=
    Nat.mul_le_mul (by omega) h₁
  have h₃ : 1 ≤ (k + 1) * ((n + 1) ^ 3 * (β + 1) * (ℓ + 1) ^ 2) :=
    Nat.one_le_iff_ne_zero.2 (by positivity)
  unfold time
  nlinarith [h₂, h₃]

/-- **Closed form of `alloc`.** `LinComb.alloc k n β ℓ ≤ 1000 (k + 1) (n + 1)³ (β + 1) (ℓ + 1)`. -/
theorem alloc_le (k n β ℓ : ℕ) :
    alloc k n β ℓ ≤ 1000 * (k + 1) * (n + 1) ^ 3 * (β + 1) * (ℓ + 1) := by
  have hZ : 1 ≤ (n + 1) ^ 3 * (β + 1) * (ℓ + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
  have hn : n + 1 ≤ (n + 1) ^ 3 * (β + 1) * (ℓ + 1) := by
    calc n + 1 = (n + 1) ^ 1 * 1 * 1 := by ring
      _ ≤ (n + 1) ^ 3 * (β + 1) * (ℓ + 1) :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) (by omega))
          (by omega)) (by omega)
  have h₁ : bodyAlloc n β ℓ ≤ 902 * ((n + 1) ^ 3 * (β + 1) * (ℓ + 1)) := by
    have := RatDot.alloc_le n β ℓ
    unfold bodyAlloc
    nlinarith
  have h₂ : k * bodyAlloc n β ℓ ≤ (k + 1) * (902 * ((n + 1) ^ 3 * (β + 1) * (ℓ + 1))) :=
    Nat.mul_le_mul (by omega) h₁
  have h₃ : k + 1 ≤ (k + 1) * ((n + 1) ^ 3 * (β + 1) * (ℓ + 1)) :=
    Nat.le_mul_of_pos_right _ (by omega)
  unfold alloc
  nlinarith [h₂, h₃]

end LinComb

end SingleExponentialLIP.WordRAM
