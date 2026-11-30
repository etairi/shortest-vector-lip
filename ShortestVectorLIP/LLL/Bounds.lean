import ShortestVectorLIP.LLL.Integral

/-!
# The polynomial bounds of the reduction algorithm ([LLL82, §1, Proposition (1.26)])

A. K. Lenstra, H. W. Lenstra, Jr. and L. Lovász, *Factoring polynomials with rational
coefficients*, Math. Ann. 261 (1982) 515–534, §1.

**Proposition (1.26).** "Let `L ⊂ ℤⁿ` be a lattice with basis `b_1, b_2, …, b_n`, and let `B ∈ ℝ`,
`B ≥ 2`, be such that `|b_i|² ≤ B` for `1 ≤ i ≤ n`. Then the number of arithmetic operations needed by
the basis reduction algorithm described in (1.15) is `O(n⁴ log B)`, and the integers on which these
operations are performed each have binary length `O(n log B)`."

## Number of passes

`ShortestVectorLIP.LLL.Algorithm` proves, via the potential `D = ∏ d_i` ((1.23)): if the run has not
stopped after `F` passes, then `(4/3)^F ≤ D_0² (4/3)^{n−1}` with `D_0 ≤ B^{n(n−1)/2}`
(`pow_le_weight_of_running`, `potential_le`), and the run stops within
`lllFuel n B = n + 3n(n−1)(⌊log₂ B⌋ + 1)` passes (`run_terminates`); by `sim_iRun` the same holds for the
integral run (`lllInt_terminated`). Each pass performs `O(n)` row operations of length `O(n + m)`.

## Sizes ((1.27)–(1.36))

[LLL82] prove: "every time we arrive at the situation described by (1.16) and (1.17) the following
inequalities are satisfied: `|b_i|² ≤ nB` for `i ≠ k` (1.30), `|b_k|² ≤ n²(4B)^n` if `k ≠ n + 1` (1.31),
`|μ_ij| ≤ 1/2` for `1 ≤ j < i < k` (1.32), `|μ_ij| ≤ (nB^j)^{1/2}` for `1 ≤ j < i, i > k` (1.33),
`|μ_kj| ≤ 2^{n−k}(nB^{n−1})^{1/2}` for `1 ≤ j < k`, if `k ≠ n + 1` (1.34)", using
"`μ_ij² ≤ |b_i|²/|b_j*|² = d_{j−1}|b_i|²/d_j ≤ B^{j−1}|b_i|²` (1.35)" and, for one reduction step,
"`|μ_kj − r μ_{k−1,j}| ≤ |μ_kj| + |μ_{k,k−1}|` (1.36)"; "throughout the course of the algorithm we
have `|μ_ij| ≤ 2^{n−1}(nB^{n−1})^{1/2}` … and therefore `|b_i|² ≤ n²(4B)^n`", and `d_i ≤ B^i`.

Here (0-indexed, squared to stay in ordered fields, and with `B ≥ 1`):
* `BoundInv B s`: at the start of every pass, `B_i ≤ B` for all `i`, (1.30), and (1.34) in the form
  `μ_kj² ≤ 4^{n−k} n B^{n−1}`; `boundInv_run` proves it for every pass of the run.
* `mu_sq_le_dot_mul_gsDet` is (1.35); `rowBound_redStep` is (1.36), in the form "one step `(*)` at most
  quadruples `max_j μ_kj²`".
* `UBound B b`: `B_i ≤ B`, `μ_ij² ≤ 4^{n−1} n B^{n−1}` and `|b_i|² ≤ n² 4^{n−1} Bⁿ` for all `i, j`.
  `uBound_of_boundInv` with `boundInv_run` (every pass start) and `uBound_mid` (every intermediate state inside a pass, i.e. after
  `(*)` for `l = k − 1` and after each further `(*)` of the loop) prove it "throughout the course of
  the algorithm".

## Every stored integer (the integral algorithm)

`StoredBound B s`: `1 ≤ d_l ≤ B^l`, `λ_ij² ≤ n 4^{n−1} B^{3(n−1)}`, and every coordinate of every `b_i`
has square `≤ n² 4^{n−1} Bⁿ`. With `B = maxNormSq z` (`max(1, max_i |z_i|²)`):
* `iRun_storedBound`: every pass start of the integral run (including the initial state);
* `iRun_storedBound_mid`: every intermediate state of every pass (`iRed`, then each `iRedLoop` step);
  the exchange `iSwap` produces the next pass start;
* `roundDiv_sq_le`: every rounding integer `r` used by `(*)` has `r² ≤ 4ⁿ n B^{n−1}`;
* `initU_sq_le`: every intermediate value `u_l` of the initialization recurrence has `u_l² ≤ B^{2(l+1)}`;
* **`natAbs_lt_of_storedBound`: every stored integer has absolute value `< 2^{4n(⌊log₂ B⌋ + 1)}`**, i.e.
  binary length at most `4n(⌊log₂ B⌋ + 1)`, which is `O(n log B)`. The rationals of LLL82's own
  formulation are `μ_ij = λ_ij / d_{j+1}` and `B_i = d_{i+1}/d_i` (0-indexed), so their numerators and
  denominators obey the same bounds. Every arithmetic operation of `iRed`, `iSwap`, `iLovaszFails` and
  `initU` combines at most two of these integers with `+`, `−`, `×`, so its operands have length at most
  twice this bound.
-/

namespace ShortestVectorLIP.LLL

open Matrix Finset

section General

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {n m : ℕ}

/-- `μ_ij² B_j ≤ |b_i|²` (from `|b_i|² = ∑_t μ_it² B_t`). -/
theorem mu_sq_mul_le (b : Fin n → Fin m → K) (i j : Fin n) :
    mu b i j ^ 2 * gsNormSq b j ≤ b i ⬝ᵥ b i := by
  rw [dot_b_self]
  exact Finset.single_le_sum (f := fun t => mu b i t ^ 2 * gsNormSq b t)
    (fun t _ => mul_nonneg (sq_nonneg _) (gsNormSq_nonneg b t)) (Finset.mem_univ j)

/-- **[LLL82, (1.35)]** For an integral family with all `B_i > 0`:
`μ_ij² ≤ |b_i|²/B_j = d_j |b_i|²/d_{j+1} ≤ d_j |b_i|²` (0-indexed). -/
theorem mu_sq_le_dot_mul_gsDet {b : Fin n → Fin m → K} (hint : IsIntFam b)
    (hpos : ∀ i, 0 < gsNormSq b i) (i j : Fin n) :
    mu b i j ^ 2 ≤ (b i ⬝ᵥ b i) * gsDet b j.val := by
  have h1 := mu_sq_mul_le b i j
  have hd : gsDet b (j.val + 1) = gsDet b j.val * gsNormSq b j := gsDet_succ b j.2
  have hd1 : 1 ≤ gsDet b (j.val + 1) := one_le_gsDet hint hpos _
  have hdj : 0 ≤ gsDet b j.val := gsDet_nonneg b _
  have hmu : 0 ≤ mu b i j ^ 2 := sq_nonneg _
  calc mu b i j ^ 2 ≤ mu b i j ^ 2 * gsDet b (j.val + 1) := le_mul_of_one_le_right hmu hd1
    _ = mu b i j ^ 2 * gsNormSq b j * gsDet b j.val := by rw [hd]; ring
    _ ≤ (b i ⬝ᵥ b i) * gsDet b j.val := mul_le_mul_of_nonneg_right h1 hdj

/-- If all `B_i ≤ B` (`B ≥ 1`) then `d_l ≤ B^l`. -/
theorem gsDet_le_pow {b : Fin n → Fin m → K} {B : K} (hB1 : 1 ≤ B) (hgs : ∀ i, gsNormSq b i ≤ B)
    (l : ℕ) : gsDet b l ≤ B ^ l := by
  unfold gsDet
  calc ∏ i ∈ Finset.range l, gsNormSqNat b i ≤ ∏ _i ∈ Finset.range l, B := by
        refine Finset.prod_le_prod₀ (fun i _ => ?_) fun i _ => ?_
        · unfold gsNormSqNat
          split_ifs
          · exact gsNormSq_nonneg _ _
          · exact zero_le_one
        · unfold gsNormSqNat
          split_ifs
          · exact hgs _
          · exact hB1
    _ = B ^ l := by rw [Finset.prod_const, Finset.card_range]

/-- `|b_i|² ≤ B + i M B` if all `B_t ≤ B` and `μ_ij² ≤ M` for `j < i`. -/
theorem dot_le_of_mu_sq_le {b : Fin n → Fin m → K} {B M : K} (hgs : ∀ i, gsNormSq b i ≤ B)
    (i : Fin n) (hM : ∀ j < i, mu b i j ^ 2 ≤ M) (hM0 : 0 ≤ M) :
    b i ⬝ᵥ b i ≤ B + i.val * M * B := by
  rw [dot_b_self_eq]
  have hsum : ∑ j ∈ Finset.Iio i, mu b i j ^ 2 * gsNormSq b j ≤ ∑ _j ∈ Finset.Iio i, M * B := by
    refine Finset.sum_le_sum fun j hj => ?_
    exact mul_le_mul (hM j (Finset.mem_Iio.1 hj)) (hgs j) (gsNormSq_nonneg b j) hM0
  rw [Finset.sum_const, Fin.card_Iio, nsmul_eq_mul] at hsum
  have := hgs i
  linarith

/-- The squared coordinates are bounded by the squared length. -/
theorem sq_le_dot_self (v : Fin m → K) (c : Fin m) : v c ^ 2 ≤ v ⬝ᵥ v := by
  have : v ⬝ᵥ v = ∑ c', v c' ^ 2 := by simp [dotProduct, sq]
  rw [this]
  exact Finset.single_le_sum (f := fun c' => v c' ^ 2) (fun c' _ => sq_nonneg _) (Finset.mem_univ c)

/-- The common bound `4^{n−1} n B^{n−1}` on all `μ_ij²` ("throughout the course of the algorithm
`|μ_ij| ≤ 2^{n−1}(nB^{n−1})^{1/2}`"). -/
def muBound (n : ℕ) (B : K) : K := 4 ^ (n - 1) * n * B ^ (n - 1)

theorem one_le_muBound {B : K} (hB1 : 1 ≤ B) (hn : 1 ≤ n) : (1 : K) ≤ muBound n B := by
  unfold muBound
  have h1 : (1 : K) ≤ 4 ^ (n - 1) := one_le_pow₀ (by norm_num)
  have h2 : (1 : K) ≤ n := by exact_mod_cast hn
  have h3 : (1 : K) ≤ B ^ (n - 1) := one_le_pow₀ hB1
  have : (1 : K) ≤ 4 ^ (n - 1) * n := by nlinarith
  nlinarith

/-- **The uniform bounds** "throughout the course of the algorithm": `B_i ≤ B`,
`μ_ij² ≤ 4^{n−1} n B^{n−1}` for `j < i`, `|b_i|² ≤ n² 4^{n−1} Bⁿ`. -/
structure UBound (B : K) (b : Fin n → Fin m → K) : Prop where
  gs_le : ∀ i, gsNormSq b i ≤ B
  mu_le : ∀ i j : Fin n, j < i → mu b i j ^ 2 ≤ muBound n B
  dot_le : ∀ i, b i ⬝ᵥ b i ≤ n ^ 2 * 4 ^ (n - 1) * B ^ n

/-- From the bounds on `B_i` and on `μ_ij²`, the bound on `|b_i|²`. -/
theorem UBound.of_mu {b : Fin n → Fin m → K} {B : K} (hB1 : 1 ≤ B)
    (hgs : ∀ i, gsNormSq b i ≤ B) (hmu : ∀ i j : Fin n, j < i → mu b i j ^ 2 ≤ muBound n B) :
    UBound B b := by
  refine ⟨hgs, hmu, fun i => ?_⟩
  have hn : 1 ≤ n := by have := i.2; omega
  have hM := one_le_muBound hB1 hn
  have h1 := dot_le_of_mu_sq_le hgs i (fun j hj => hmu i j hj) (by linarith)
  have hi : (i.val : K) ≤ n - 1 := by
    have : i.val + 1 ≤ n := i.2
    have : ((i.val + 1 : ℕ) : K) ≤ n := by exact_mod_cast this
    push_cast at this
    linarith
  have hB0 : (0 : K) ≤ B := by linarith
  -- `B + i M B ≤ n M B ≤ n² 4^{n−1} B^n`
  have h2 : B + i.val * muBound n B * B ≤ n * muBound n B * B := by
    have : B ≤ muBound n B * B := le_mul_of_one_le_left hB0 hM
    have hMB : 0 ≤ muBound n B * B := by positivity
    nlinarith
  have h3 : (n : K) * muBound n B * B = n ^ 2 * 4 ^ (n - 1) * B ^ n := by
    unfold muBound
    have : B ^ n = B ^ (n - 1) * B := by
      rw [← pow_succ]
      congr 1
      omega
    rw [this]
    ring
  linarith

end General

section Pass

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [FloorRing K] {n m : ℕ}

/-- The squares of the coefficients `μ_κj` (`j < κ`) of row `κ` are at most `X`. -/
def RowBound (b : Fin n → Fin m → K) (κ : Fin n) (X : K) : Prop :=
  ∀ j : Fin n, j < κ → mu b κ j ^ 2 ≤ X

omit [IsStrictOrderedRing K] [FloorRing K] in
theorem RowBound.mono {b : Fin n → Fin m → K} {κ : Fin n} {X Y : K} (h : RowBound b κ X)
    (hXY : X ≤ Y) : RowBound b κ Y :=
  fun j hj => le_trans (h j hj) hXY

/-- **[LLL82, (1.36)]** One step `(*)` at `l < κ` at most quadruples `max_j μ_κj²`, when the row `l` is
reduced (`|μ_lj| ≤ 1/2` for `j < l`): `|μ_κj − r μ_lj| ≤ |μ_κj| + |μ_κl|`. -/
theorem rowBound_redStep {b : Fin n → Fin m → K} {κ l : Fin n} (hlκ : l < κ)
    (hl : 0 < gsNormSq b l) (hred : ∀ j : Fin n, j < l → |mu b l j| ≤ 1 / 2) {X : K}
    (hX : 1 / 16 ≤ X) (h : RowBound b κ X) : RowBound (redStep b κ l) κ (4 * X) := by
  intro j hj
  rw [mu_redStep_self b hlκ]
  unfold redCoeff
  by_cases hc : 1 / 2 < |mu b κ l|
  · rw [ite_eq_left hc]
    set c := mu b κ l with hcdef
    set r := round c with hr
    have hcr : |c - r| ≤ 1 / 2 := abs_sub_round c
    have hrc : |(r : K)| ≤ 2 * |c| := by
      have : |(r : K)| ≤ |c| + |c - r| := by
        have := abs_sub (c) (c - r)
        simp only [sub_sub_cancel] at this
        linarith [abs_sub_comm c (c - (r : K))]
      linarith
    rcases lt_trichotomy j l with hjl | rfl | hjl
    · have he := hred j hjl
      have ha := h j hj
      have hcX := h l hlκ
      have h1 : |mu b κ j - (r : K) * mu b l j| ≤ |mu b κ j| + |c| := by
        calc |mu b κ j - (r : K) * mu b l j| ≤ |mu b κ j| + |(r : K) * mu b l j| := abs_sub _ _
          _ = |mu b κ j| + |(r : K)| * |mu b l j| := by rw [abs_mul]
          _ ≤ |mu b κ j| + 2 * |c| * (1 / 2) := by
              gcongr
          _ = |mu b κ j| + |c| := by ring
      have h2 : (mu b κ j - (r : K) * mu b l j) ^ 2 ≤ (|mu b κ j| + |c|) ^ 2 := by
        rw [← sq_abs (mu b κ j - _)]
        exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      have h3 : (|mu b κ j| + |c|) ^ 2 ≤ 2 * mu b κ j ^ 2 + 2 * c ^ 2 := by
        rw [← sq_abs (mu b κ j), ← sq_abs c]
        nlinarith [sq_nonneg (|mu b κ j| - |c|)]
      linarith
    · rw [mu_self b (ne_of_gt hl), mul_one]
      have : (mu b κ j - (r : K)) ^ 2 ≤ (1 / 2) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hcr 2
      linarith
    · rw [mu_eq_zero_of_lt b hjl, mul_zero, sub_zero]
      have := h j hj
      have hX0 : 0 ≤ X := le_trans (sq_nonneg _) this
      linarith
  · rw [ite_eq_right hc, Int.cast_zero, zero_mul, sub_zero]
    have := h j hj
    have hX0 : 0 ≤ X := le_trans (sq_nonneg _) this
    linarith

omit [IsStrictOrderedRing K] in
theorem redStep_apply_of_ne (b : Fin n → Fin m → K) {κ l i : Fin n} (hi : i ≠ κ) :
    redStep b κ l i = b i := by
  rw [redStep_eq]
  exact sizeRed_apply_of_ne b _ hi

omit [IsStrictOrderedRing K] in
theorem redLoop_apply_of_ne (b : Fin n → Fin m → K) (κ : Fin n) (t : ℕ) {i : Fin n} (hi : i ≠ κ) :
    redLoop b κ t i = b i := by
  induction t with
  | zero => rfl
  | succ t ih =>
    by_cases h : t + 2 ≤ κ.val
    · rw [redLoop_succ_of_le b κ h, redStep_apply_of_ne _ hi, ih]
    · rw [redLoop_succ_of_gt b κ h, ih]

/-- The loop of `(*)` steps: after `t` steps, `max_j μ_κj² ≤ 4^t X`. -/
theorem rowBound_redLoop {b : Fin n → Fin m → K} {κ : Fin n} (hpos : ∀ i, 0 < gsNormSq b i)
    (hred : ∀ i j : Fin n, j < i → i < κ → |mu b i j| ≤ 1 / 2) {X : K} (hX : 1 / 16 ≤ X)
    (h : RowBound b κ X) : ∀ t, RowBound (redLoop b κ t) κ (4 ^ t * X) := by
  intro t
  induction t with
  | zero =>
    show RowBound b κ (4 ^ 0 * X)
    rw [pow_zero, one_mul]
    exact h
  | succ t ih =>
    have hX0 : 0 ≤ X := by linarith
    by_cases ht : t + 2 ≤ κ.val
    · rw [redLoop_succ_of_le b κ ht, pow_succ, mul_comm (4 ^ t : K) 4, mul_assoc]
      have hlκ : (⟨κ.val - 2 - t, by omega⟩ : Fin n) < κ := by rw [Fin.lt_def]; simp; omega
      refine rowBound_redStep hlκ ?_ ?_ ?_ ih
      · rw [gsNormSq_redLoop]
        exact hpos _
      · intro j hj
        rw [mu_redLoop_of_ne b κ t (ne_of_lt hlκ)]
        exact hred _ j hj hlκ
      · have : (1 : K) ≤ 4 ^ t := one_le_pow₀ (by norm_num)
        nlinarith
    · rw [redLoop_succ_of_gt b κ ht]
      refine ih.mono ?_
      have : (4 : K) ^ t ≤ 4 ^ (t + 1) := pow_le_pow_right₀ (by norm_num) (Nat.le_succ t)
      nlinarith

/-- **The bounds at the start of every pass** ([LLL82, (1.30), (1.34)], with all `B_i ≤ B`):
`|b_i|² ≤ nB` for `i ≠ k` and `μ_kj² ≤ 4^{n−k} n B^{n−1}` (0-indexed row `k − 1`). -/
structure BoundInv (B : K) (s : State n m K) : Prop where
  gs_le : ∀ i, gsNormSq s.b i ≤ B
  dot_le : ∀ i : Fin n, i.val + 1 ≠ s.k → s.b i ⬝ᵥ s.b i ≤ n * B
  row_le : ∀ i j : Fin n, i.val + 1 = s.k → j < i →
    mu s.b i j ^ 2 ≤ 4 ^ (n - s.k) * n * B ^ (n - 1)

omit [FloorRing K] in
/-- `|μ_ij|² ≤ n B^{j+1} ≤ n B^{n−1}` for an integral row with `|b_i|² ≤ nB` and `j ≤ n − 2` ((1.33)). -/
theorem mu_sq_le_of_dot {b : Fin n → Fin m → K} (hint : IsIntFam b) (hpos : ∀ i, 0 < gsNormSq b i)
    {B : K} (hB1 : 1 ≤ B) (hgs : ∀ i, gsNormSq b i ≤ B) {i j : Fin n} (hji : j < i)
    (hdot : b i ⬝ᵥ b i ≤ n * B) : mu b i j ^ 2 ≤ n * B ^ (n - 1) := by
  have h1 := mu_sq_le_dot_mul_gsDet hint hpos i j
  have h2 := gsDet_le_pow hB1 hgs j.val
  have hd0 : 0 ≤ gsDet b j.val := gsDet_nonneg b _
  have hB0 : (0 : K) ≤ B := by linarith
  have hj : j.val + 1 ≤ n - 1 := by have := i.2; rw [Fin.lt_def] at hji; omega
  have h3 : B * B ^ j.val ≤ B ^ (n - 1) := by
    rw [← pow_succ']
    exact pow_le_pow_right₀ hB1 (by omega)
  have hn0 : (0 : K) ≤ n := Nat.cast_nonneg n
  calc mu b i j ^ 2 ≤ (b i ⬝ᵥ b i) * gsDet b j.val := h1
    _ ≤ (n * B) * B ^ j.val := mul_le_mul hdot h2 hd0 (by positivity)
    _ = n * (B * B ^ j.val) := by ring
    _ ≤ n * B ^ (n - 1) := mul_le_mul_of_nonneg_left h3 hn0

/-- The bounds hold at the start. -/
theorem boundInv_init (z : Fin n → Fin m → ℤ) (hz : LinearIndependent K (toK z : Fin n → Fin m → K))
    {B : K} (hB1 : 1 ≤ B) (hB : ∀ i, (toK z : Fin n → Fin m → K) i ⬝ᵥ toK z i ≤ B) :
    BoundInv B (initState (toK z : Fin n → Fin m → K)) := by
  have hpos := gsNormSq_pos hz
  have hB0 : (0 : K) ≤ B := by linarith
  refine ⟨fun i => le_trans (gsNormSq_le_dot_self _ i) (hB i), fun i _ => ?_, fun i j hi hji => ?_⟩
  · have hn : (1 : K) ≤ n := by exact_mod_cast (show 1 ≤ n by have := i.2; omega)
    have := hB i
    show (toK z : Fin n → Fin m → K) i ⬝ᵥ toK z i ≤ n * B
    nlinarith
  · simp only [initState] at hi ⊢
    have hn : 2 ≤ n := by have := i.2; omega
    have h1 := mu_sq_le_dot_mul_gsDet (K := K) ⟨z, rfl⟩ hpos i j
    have hj0 : j.val = 0 := by rw [Fin.lt_def] at hji; omega
    rw [hj0, gsDet_zero, mul_one] at h1
    have h2 : B ≤ 4 ^ (n - 2) * n * B ^ (n - 1) := by
      have e1 : (1 : K) ≤ 4 ^ (n - 2) := one_le_pow₀ (by norm_num)
      have e2 : (1 : K) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
      have e3 : B ≤ B ^ (n - 1) := by
        calc B = B ^ 1 := (pow_one B).symm
          _ ≤ B ^ (n - 1) := pow_le_pow_right₀ hB1 (by omega)
      have e4 : (1 : K) ≤ 4 ^ (n - 2) * n := by nlinarith
      have e5 : 0 ≤ B ^ (n - 1) := by positivity
      nlinarith
    linarith [hB i]

/-- **The bounds are preserved by every pass** ([LLL82, proof of (1.26)]: "Hence the inequalities
(1.30) are preserved. … At the end of case 2 … (1.34) follows from the inequality (1.33) at the previous
stage. To prove (1.34) at the end of case 1 …" by (1.36)). -/
theorem boundInv_step {b0 : Fin n → Fin m → K} {s : State n m K} (hs : AlgInv b0 s)
    (hint : IsIntFam s.b) {B : K} (hB1 : 1 ≤ B) (hb : BoundInv B s) : BoundInv B (step s) := by
  by_cases hk : 2 ≤ s.k ∧ s.k ≤ n
  swap
  · rw [step_of_not hk]
    exact hb
  have hinv' := inv_step hs
  have hint' := isIntFam_step hint
  rw [step_of hk] at hinv' hint' ⊢
  set p : Fin n := ⟨s.k - 2, by omega⟩ with hp
  set κ : Fin n := ⟨s.k - 1, by omega⟩ with hκ
  have hpv : p.val = s.k - 2 := rfl
  have hκv : κ.val = s.k - 1 := rfl
  have hpk : p.val + 1 = κ.val := by omega
  have hpκ : p < κ := lt_of_succ_eq hpk
  have hB0 : (0 : K) ≤ B := by linarith
  have hn2 : 2 ≤ n := by omega
  have hn1 : (1 : K) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  set b1 := redStep s.b κ p with hb1
  have hB1' : gsNormSq b1 = gsNormSq s.b := gsNormSq_redStep s.b hpκ
  have hpos1 : ∀ i, 0 < gsNormSq b1 i := by rw [hB1']; exact hs.pos
  have hrow1 : ∀ i j : Fin n, i ≠ κ → mu b1 i j = mu s.b i j := fun i j hi =>
    mu_redStep_of_ne s.b hpκ hi j
  have happ1 : ∀ i : Fin n, i ≠ κ → b1 i = s.b i := fun i hi => redStep_apply_of_ne s.b hi
  have hX : (1 : K) / 16 ≤ 4 ^ (n - s.k) * n * B ^ (n - 1) := by
    have e1 : (1 : K) ≤ 4 ^ (n - s.k) := one_le_pow₀ (by norm_num)
    have e3 : (1 : K) ≤ B ^ (n - 1) := one_le_pow₀ hB1
    have e4 : (1 : K) ≤ 4 ^ (n - s.k) * n := by nlinarith
    nlinarith
  have hrowκ : RowBound s.b κ (4 ^ (n - s.k) * n * B ^ (n - 1)) := fun j hj =>
    hb.row_le κ j (by omega) hj
  have hdot_ne : ∀ i : Fin n, i ≠ κ → s.b i ⬝ᵥ s.b i ≤ n * B := fun i hi =>
    hb.dot_le i (fun e => hi (Fin.ext (by omega)))
  unfold stepAt at hinv' hint' ⊢
  by_cases hlov : gsNormSq b1 κ < (3 / 4 - mu b1 κ p ^ 2) * gsNormSq b1 p
  · -- case 1: the exchange
    rw [ite_eq_left hlov] at hinv' hint' ⊢
    set c := exch b1 p κ with hc
    set C := gsNormSq b1 κ + mu b1 κ p ^ 2 * gsNormSq b1 p with hCdef
    have hC : 0 < C := by
      have := hpos1 κ
      have := hpos1 p
      positivity
    have hBp1 : gsNormSq b1 p ≤ B := by rw [hB1']; exact hb.gs_le p
    have hCB : C ≤ B := by
      have h0 := hpos1 p
      linarith
    have hle : gsNormSq b1 κ ≤ C := by
      have : 0 ≤ mu b1 κ p ^ 2 * gsNormSq b1 p := by
        have := hpos1 p
        positivity
      linarith
    have hgsc : ∀ t, gsNormSq c t ≤ B := by
      intro t
      by_cases htp : t = p
      · rw [htp, hc, gsNormSq_exch_left b1 hpk]
        exact hCB
      · by_cases htκ : t = κ
        · rw [htκ, hc, gsNormSq_exch_right b1 hpk (ne_of_gt hC), div_le_iff₀ hC]
          exact mul_le_mul hBp1 hle (le_of_lt (hpos1 κ)) hB0
        · rw [hc, gsNormSq_exch_of_ne b1 hpk htp htκ, hB1']
          exact hb.gs_le t
    have hposc : ∀ i, 0 < gsNormSq c i := pos_exch hpk hpos1
    refine ⟨hgsc, fun i hi => ?_, fun i j hi hji => ?_⟩
    · -- (1.30)
      dsimp only at hi
      show c i ⬝ᵥ c i ≤ n * B
      by_cases hk2 : 2 < s.k
      · rw [ite_eq_left hk2] at hi
        have hip : i ≠ p := fun e => hi (by rw [e]; omega)
        by_cases hiκ : i = κ
        · rw [hiκ, hc, exch_apply_right, happ1 p (ne_of_lt hpκ)]
          exact hdot_ne p (ne_of_lt hpκ)
        · rw [hc, exch_apply_of_ne b1 hip hiκ, happ1 i hiκ]
          exact hdot_ne i hiκ
      · rw [ite_eq_right hk2] at hi
        have hk2' : s.k = 2 := by omega
        by_cases hip : i = p
        · -- the new first vector: `|c_0|² = B'_0`
          have hp0 : p.val = 0 := by omega
          have hdot0 : c i ⬝ᵥ c i = gsNormSq c i := by
            rw [dot_b_self_eq]
            have : Finset.Iio i = ∅ := by
              ext j
              simp only [Finset.mem_Iio, Finset.notMem_empty, iff_false, not_lt]
              rw [Fin.le_def, hip, hp0]
              omega
            rw [this, Finset.sum_empty, add_zero]
          rw [hdot0]
          have := hgsc i
          nlinarith
        · have hiκ : i ≠ κ := fun e => hi (by rw [e]; omega)
          rw [hc, exch_apply_of_ne b1 hip hiκ, happ1 i hiκ]
          exact hdot_ne i hiκ
    · -- (1.34) for the new subscript
      dsimp only at hi
      show mu c i j ^ 2 ≤ 4 ^ (n - (if 2 < s.k then s.k - 1 else s.k)) * n * B ^ (n - 1)
      by_cases hk2 : 2 < s.k
      · rw [ite_eq_left hk2] at hi ⊢
        have hip : i = p := Fin.ext (by omega)
        rw [hip] at hji ⊢
        rw [hc, mu_exch_left_of_lt b1 hpk hji]
        -- (1.36): one step `(*)` from the row bound
        have hredp : ∀ j : Fin n, j < p → |mu s.b p j| ≤ 1 / 2 := fun j hj =>
          hs.red.1 p j hj (by omega)
        have h1 := rowBound_redStep hpκ (hs.pos p) hredp hX hrowκ j (lt_trans hji hpκ)
        rw [← hb1] at h1
        calc mu b1 κ j ^ 2 ≤ 4 * (4 ^ (n - s.k) * n * B ^ (n - 1)) := h1
          _ = 4 ^ (n - (s.k - 1)) * n * B ^ (n - 1) := by
              rw [show n - (s.k - 1) = (n - s.k) + 1 by omega, pow_succ]
              ring
      · rw [ite_eq_right hk2] at hi ⊢
        have hk2' : s.k = 2 := by omega
        -- the new row `1` is the old `b_0`: (1.35)
        have hiκ : i = κ := Fin.ext (by omega)
        have hdi : c i ⬝ᵥ c i ≤ n * B := by
          rw [hiκ, hc, exch_apply_right, happ1 p (ne_of_lt hpκ)]
          exact hdot_ne p (ne_of_lt hpκ)
        have h1 := mu_sq_le_of_dot hint' hposc hB1 hgsc hji hdi
        have e1 : (1 : K) ≤ 4 ^ (n - s.k) := one_le_pow₀ (by norm_num)
        have e2 : (0 : K) ≤ n * B ^ (n - 1) := by positivity
        have : (n : K) * B ^ (n - 1) ≤ 4 ^ (n - s.k) * n * B ^ (n - 1) := by nlinarith
        linarith
  · -- case 2: reduce the rest of row `κ` and advance
    rw [ite_eq_right hlov] at hinv' hint' ⊢
    set b2 := redLoop b1 κ (s.k - 2) with hb2
    have hB2 : gsNormSq b2 = gsNormSq s.b := by rw [hb2, gsNormSq_redLoop, hB1']
    have happ2 : ∀ i : Fin n, i ≠ κ → b2 i = s.b i := fun i hi => by
      rw [hb2, redLoop_apply_of_ne b1 κ _ hi, happ1 i hi]
    have hrow2 : ∀ i j : Fin n, i ≠ κ → mu b2 i j = mu s.b i j := fun i j hi => by
      rw [hb2, mu_redLoop_of_ne b1 κ _ hi, hrow1 i j hi]
    have hgs2 : ∀ t, gsNormSq b2 t ≤ B := fun t => by rw [hB2]; exact hb.gs_le t
    refine ⟨hgs2, fun i hi => ?_, fun i j hi hji => ?_⟩
    · -- (1.30): the rows `≤ κ` are reduced, the rows `> κ + 1` are unchanged
      dsimp only at hi
      show b2 i ⬝ᵥ b2 i ≤ n * B
      by_cases hiκ : i.val ≤ κ.val
      · have hred := hinv'.red
        dsimp only at hred
        have hmu4 : ∀ j < i, mu b2 i j ^ 2 ≤ 1 / 4 := fun j hj => by
          have h := hred.1 i j hj (by omega)
          have h' : |mu b2 i j| ^ 2 ≤ (1 / 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h 2
          rw [sq_abs] at h'
          linarith
        have h1 := dot_le_of_mu_sq_le hgs2 i hmu4 (by norm_num)
        have hi' : (i.val : K) ≤ n - 1 := by
          have : i.val + 1 ≤ n := i.2
          have : ((i.val + 1 : ℕ) : K) ≤ n := by exact_mod_cast this
          push_cast at this
          linarith
        have hi0 : (0 : K) ≤ i.val := Nat.cast_nonneg _
        have e1 : (i.val : K) * (1 / 4) * B ≤ ((n : K) - 1) * B :=
          mul_le_mul_of_nonneg_right (by linarith) hB0
        linarith
      · have hiκ' : i ≠ κ := fun e => hiκ (by rw [e])
        rw [happ2 i hiκ']
        exact hdot_ne i hiκ'
    · -- (1.34) for the new subscript `k + 1`: the row `κ + 1` is unchanged, (1.33)
      dsimp only at hi
      show mu b2 i j ^ 2 ≤ 4 ^ (n - (s.k + 1)) * n * B ^ (n - 1)
      have hiκ : i ≠ κ := fun e => by rw [e] at hi; omega
      rw [hrow2 i j hiκ]
      have h1 := mu_sq_le_of_dot hint hs.pos hB1 hb.gs_le hji (hdot_ne i hiκ)
      have e1 : (1 : K) ≤ 4 ^ (n - (s.k + 1)) := one_le_pow₀ (by norm_num)
      have e2 : (0 : K) ≤ n * B ^ (n - 1) := by positivity
      have : (n : K) * B ^ (n - 1) ≤ 4 ^ (n - (s.k + 1)) * n * B ^ (n - 1) := by nlinarith
      linarith

/-- **The bounds hold at the start of every pass.** -/
theorem boundInv_run {b0 : Fin n → Fin m → K} {B : K} (hB1 : 1 ≤ B) :
    ∀ (F : ℕ) {s : State n m K}, AlgInv b0 s → IsIntFam s.b → BoundInv B s → BoundInv B (run F s)
  | 0, _, _, _, hb => hb
  | F + 1, s, hs, hint, hb => by
    by_cases h : s.k ≤ n
    · rw [run_succ_of_le F h]
      exact boundInv_run hB1 F (inv_step hs) (isIntFam_step hint) (boundInv_step hs hint hB1 hb)
    · rw [run_succ_of_gt F (Nat.lt_of_not_le h)]
      exact hb

/-- The uniform bounds at the start of a pass. -/
theorem uBound_of_boundInv {b0 : Fin n → Fin m → K} {s : State n m K} (hs : AlgInv b0 s)
    (hint : IsIntFam s.b) {B : K} (hB1 : 1 ≤ B) (hb : BoundInv B s) : UBound B s.b := by
  refine UBound.of_mu hB1 hb.gs_le fun i j hji => ?_
  have hn : 1 ≤ n := by have := i.2; omega
  have hM := one_le_muBound hB1 hn
  by_cases hik : i.val + 1 < s.k
  · have h := hs.red.1 i j hji hik
    have h' : |mu s.b i j| ^ 2 ≤ (1 / 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [sq_abs] at h'
    linarith
  · by_cases hik' : i.val + 1 = s.k
    · have h := hb.row_le i j hik' hji
      have e1 : (4 : K) ^ (n - s.k) ≤ 4 ^ (n - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      have e2 : (0 : K) ≤ n * B ^ (n - 1) := by
        have : (0 : K) ≤ B := by linarith
        positivity
      unfold muBound
      nlinarith
    · have h := mu_sq_le_of_dot hint hs.pos hB1 hb.gs_le hji (hb.dot_le i hik')
      have e1 : (1 : K) ≤ 4 ^ (n - 1) := one_le_pow₀ (by norm_num)
      have e2 : (0 : K) ≤ n * B ^ (n - 1) := by
        have : (0 : K) ≤ B := by linarith
        positivity
      unfold muBound
      nlinarith

/-- **"Throughout the course of the algorithm"**: the uniform bounds hold at every intermediate state of
a pass at `2 ≤ k ≤ n`: after `(*)` for `l = k − 1`, and after each of the following `t ≤ k − 2` steps
`(*)` of the loop. -/
theorem uBound_mid {b0 : Fin n → Fin m → K} {s : State n m K} (hs : AlgInv b0 s)
    (hint : IsIntFam s.b) {B : K} (hB1 : 1 ≤ B) (hb : BoundInv B s) (hk : 2 ≤ s.k ∧ s.k ≤ n)
    (t : ℕ) (ht : t ≤ s.k - 2) :
    UBound B (redLoop (redStep s.b ⟨s.k - 1, by omega⟩ ⟨s.k - 2, by omega⟩) ⟨s.k - 1, by omega⟩ t) := by
  set p : Fin n := ⟨s.k - 2, by omega⟩ with hp
  set κ : Fin n := ⟨s.k - 1, by omega⟩ with hκ
  have hpk : p.val + 1 = κ.val := by simp [p, κ]; omega
  have hpκ : p < κ := lt_of_succ_eq hpk
  have hn : 1 ≤ n := by omega
  have hB0 : (0 : K) ≤ B := by linarith
  set b1 := redStep s.b κ p with hb1
  set b2 := redLoop b1 κ t with hb2
  have hB2 : gsNormSq b2 = gsNormSq s.b := by rw [hb2, gsNormSq_redLoop, gsNormSq_redStep s.b hpκ]
  have hX : (1 : K) / 16 ≤ 4 ^ (n - s.k) * n * B ^ (n - 1) := by
    have e1 : (1 : K) ≤ 4 ^ (n - s.k) := one_le_pow₀ (by norm_num)
    have e2 : (1 : K) ≤ n := by exact_mod_cast hn
    have e3 : (1 : K) ≤ B ^ (n - 1) := one_le_pow₀ hB1
    have e4 : (1 : K) ≤ 4 ^ (n - s.k) * n := by nlinarith
    nlinarith
  have hrowκ : RowBound s.b κ (4 ^ (n - s.k) * n * B ^ (n - 1)) := fun j hj =>
    hb.row_le κ j (by simp [κ]; omega) hj
  -- row `κ` after the first step and `t` steps of the loop
  have hredp : ∀ j : Fin n, j < p → |mu s.b p j| ≤ 1 / 2 := fun j hj =>
    hs.red.1 p j hj (by simp [p]; omega)
  have hrow1 := rowBound_redStep hpκ (hs.pos p) hredp hX hrowκ
  have hpos1 : ∀ i, 0 < gsNormSq b1 i := by rw [hb1, gsNormSq_redStep s.b hpκ]; exact hs.pos
  have hred1 : ∀ i j : Fin n, j < i → i < κ → |mu b1 i j| ≤ 1 / 2 := fun i j hji hiκ => by
    rw [hb1, mu_redStep_of_ne s.b hpκ (ne_of_lt hiκ)]
    exact hs.red.1 i j hji (by rw [Fin.lt_def] at hiκ; simp [κ] at hiκ; omega)
  have hX4 : (1 : K) / 16 ≤ 4 * (4 ^ (n - s.k) * n * B ^ (n - 1)) := by linarith
  have hrow2 := rowBound_redLoop hpos1 hred1 hX4 hrow1 t
  refine UBound.of_mu hB1 (fun i => by rw [hB2]; exact hb.gs_le i) fun i j hji => ?_
  have hM := one_le_muBound hB1 hn
  by_cases hiκ : i = κ
  · rw [hiκ] at hji ⊢
    have h := hrow2 j hji
    have e1 : (4 : K) ^ t * (4 * 4 ^ (n - s.k)) ≤ 4 ^ (n - 1) := by
      rw [← pow_succ', ← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    have e2 : (0 : K) ≤ n * B ^ (n - 1) := by positivity
    unfold muBound
    calc mu b2 κ j ^ 2 ≤ 4 ^ t * (4 * (4 ^ (n - s.k) * n * B ^ (n - 1))) := h
      _ = 4 ^ t * (4 * 4 ^ (n - s.k)) * (n * B ^ (n - 1)) := by ring
      _ ≤ 4 ^ (n - 1) * (n * B ^ (n - 1)) := mul_le_mul_of_nonneg_right e1 e2
      _ = 4 ^ (n - 1) * n * B ^ (n - 1) := by ring
  · have hrow : mu b2 i j = mu s.b i j := by
      rw [hb2, mu_redLoop_of_ne b1 κ t hiκ, hb1, mu_redStep_of_ne s.b hpκ hiκ]
    rw [hrow]
    by_cases hlt : i < κ
    · have h := hs.red.1 i j hji (by rw [Fin.lt_def] at hlt; simp [κ] at hlt; omega)
      have h' : |mu s.b i j| ^ 2 ≤ (1 / 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h 2
      rw [sq_abs] at h'
      linarith
    · have hik : i.val + 1 ≠ s.k := fun e => hiκ (Fin.ext (by simp [κ]; omega))
      have h := mu_sq_le_of_dot hint hs.pos hB1 hb.gs_le hji (hb.dot_le i hik)
      have e1 : (1 : K) ≤ 4 ^ (n - 1) := one_le_pow₀ (by norm_num)
      have e2 : (0 : K) ≤ n * B ^ (n - 1) := by positivity
      unfold muBound
      nlinarith

end Pass

/-! ### Every stored integer of the integral algorithm -/

section Stored

variable {n m : ℕ}

/-- **The bounds on every integer stored by the integral algorithm**: `1 ≤ d_l ≤ B^l` (`l ≤ n`),
`λ_ij² ≤ n 4^{n−1} B^{3(n−1)}` (`j < i`), and `b_ic² ≤ n² 4^{n−1} Bⁿ`. -/
structure StoredBound (B : ℕ) (s : IState n m) : Prop where
  d_ge : ∀ l ≤ n, 1 ≤ s.d l
  d_le : ∀ l ≤ n, s.d l ≤ (B : ℤ) ^ l
  lam : ∀ i j : Fin n, j < i → s.lam i j ^ 2 ≤ n * 4 ^ (n - 1) * (B : ℤ) ^ (3 * (n - 1))
  b : ∀ i c, s.b i c ^ 2 ≤ n ^ 2 * 4 ^ (n - 1) * (B : ℤ) ^ n

/-- From the rational bounds of a represented basis to the bounds on the stored integers. -/
theorem storedBound_of_uBound {s : IState n m} {b' : Fin n → Fin m → ℚ} (h : SimB s b')
    (hpos : ∀ i, 0 < gsNormSq b' i) {B : ℕ} (hB1 : 1 ≤ B) (hu : UBound (B : ℚ) b') :
    StoredBound B s := by
  have hint : IsIntFam b' := ⟨s.b, h.b_eq⟩
  have hB1' : (1 : ℚ) ≤ B := by exact_mod_cast hB1
  have hB0 : (0 : ℚ) ≤ B := by linarith
  refine ⟨fun l hl => ?_, fun l hl => ?_, fun i j hji => ?_, fun i c => ?_⟩
  · have h1 := one_le_gsDet hint hpos l
    rw [← h.d_eq l hl] at h1
    exact_mod_cast h1
  · have h1 := gsDet_le_pow hB1' hu.gs_le l
    rw [← h.d_eq l hl] at h1
    exact_mod_cast h1
  · have h1 := h.lam_eq i j hji
    have hj : j.val + 1 ≤ n - 1 := by have := i.2; rw [Fin.lt_def] at hji; omega
    have hd := gsDet_le_pow hB1' hu.gs_le (j.val + 1)
    have hd0 : 0 ≤ gsDet b' (j.val + 1) := gsDet_nonneg b' _
    have hd2 : gsDet b' (j.val + 1) ^ 2 ≤ (B : ℚ) ^ (2 * (n - 1)) := by
      calc gsDet b' (j.val + 1) ^ 2 ≤ ((B : ℚ) ^ (j.val + 1)) ^ 2 := pow_le_pow_left₀ hd0 hd 2
        _ = (B : ℚ) ^ (2 * (j.val + 1)) := by rw [← pow_mul, mul_comm]
        _ ≤ (B : ℚ) ^ (2 * (n - 1)) := pow_le_pow_right₀ hB1' (by omega)
    have hmu := hu.mu_le i j hji
    have hQ : ((s.lam i j : ℤ) : ℚ) ^ 2 ≤ (n : ℚ) * 4 ^ (n - 1) * (B : ℚ) ^ (3 * (n - 1)) := by
      rw [h1, mul_pow]
      have e : (B : ℚ) ^ (3 * (n - 1)) = (B : ℚ) ^ (2 * (n - 1)) * B ^ (n - 1) := by
        rw [← pow_add]
        congr 1
        omega
      rw [e]
      unfold muBound at hmu
      have hm0 : 0 ≤ mu b' i j ^ 2 := sq_nonneg _
      calc gsDet b' (j.val + 1) ^ 2 * mu b' i j ^ 2
          ≤ (B : ℚ) ^ (2 * (n - 1)) * (4 ^ (n - 1) * n * B ^ (n - 1)) :=
            mul_le_mul hd2 hmu hm0 (by positivity)
        _ = (n : ℚ) * 4 ^ (n - 1) * ((B : ℚ) ^ (2 * (n - 1)) * B ^ (n - 1)) := by ring
    exact_mod_cast hQ
  · have h1 := sq_le_dot_self (b' i) c
    have h2 := hu.dot_le i
    rw [h.b_eq, toK_apply] at h1 h2
    have h3 : ((s.b i c : ℤ) : ℚ) ^ 2 ≤ (n : ℚ) ^ 2 * 4 ^ (n - 1) * (B : ℚ) ^ n := by
      have : (vecK (s.b i) : Fin m → ℚ) c = s.b i c := rfl
      rw [this] at h1
      linarith
    exact_mod_cast h3

/-- The bound `B` used by `lllInt`, read in `ℚ`. -/
theorem toK_dot_le_maxNormSq (z : Fin n → Fin m → ℤ) (i : Fin n) :
    (toK z : Fin n → Fin m → ℚ) i ⬝ᵥ toK z i ≤ (maxNormSq z : ℚ) := by
  rw [toK_apply, vecK_dot]
  exact_mod_cast dot_le_maxNormSq z i

/-- **[LLL82, (1.26)] At the start of every pass** of the integral run (including the initial state),
every stored integer obeys `StoredBound` with `B = maxNormSq z`. -/
theorem iRun_storedBound (z : Fin n → Fin m → ℤ) (hz : LinearIndependent ℤ z) (F : ℕ) :
    StoredBound (maxNormSq z) (iRun F (iInit z)) := by
  have hzQ := linearIndependent_toK_rat hz
  have hB1 : (1 : ℚ) ≤ (maxNormSq z : ℚ) := by exact_mod_cast one_le_maxNormSq z
  have hsim := sim_iRun (K := ℚ) F (sim_iInit z hzQ) (inv_init hzQ)
  have hinv := inv_run F (inv_init hzQ)
  have hint := isIntFam_run F (s := initState (toK z : Fin n → Fin m → ℚ)) ⟨z, rfl⟩
  have hb := boundInv_run hB1 F (inv_init hzQ) ⟨z, rfl⟩
    (boundInv_init z hzQ hB1 (toK_dot_le_maxNormSq z))
  exact storedBound_of_uBound hsim.2 hinv.pos (one_le_maxNormSq z)
    (uBound_of_boundInv hinv hint hB1 hb)

/-- **[LLL82, (1.26)] Inside every pass**: for a pass start `s = iRun F (iInit z)` with `2 ≤ k ≤ n`,
every intermediate state of the pass — after `(*)` for `l = k − 1` (`iRed`), and after each of the
following steps `(*)` (`iRedLoop … t`, `t ≤ k − 2`) — obeys `StoredBound`. (The exchange produces the
next pass start.) -/
theorem iRun_storedBound_mid (z : Fin n → Fin m → ℤ) (hz : LinearIndependent ℤ z) (F : ℕ)
    (hk : 2 ≤ (iRun F (iInit z)).k ∧ (iRun F (iInit z)).k ≤ n) (t : ℕ)
    (ht : t ≤ (iRun F (iInit z)).k - 2) :
    StoredBound (maxNormSq z) (iRedLoop (iRed (iRun F (iInit z)) ⟨(iRun F (iInit z)).k - 1, by omega⟩
      ⟨(iRun F (iInit z)).k - 2, by omega⟩) ⟨(iRun F (iInit z)).k - 1, by omega⟩ t) := by
  have hzQ := linearIndependent_toK_rat hz
  have hB1 : (1 : ℚ) ≤ (maxNormSq z : ℚ) := by exact_mod_cast one_le_maxNormSq z
  have hsim := sim_iRun (K := ℚ) F (sim_iInit z hzQ) (inv_init hzQ)
  set σ := run F (initState (toK z : Fin n → Fin m → ℚ)) with hσ
  have hinv : AlgInv (toK z) σ := inv_run F (inv_init hzQ)
  have hint : IsIntFam σ.b := isIntFam_run F ⟨z, rfl⟩
  have hb : BoundInv (maxNormSq z : ℚ) σ := boundInv_run hB1 F (inv_init hzQ) ⟨z, rfl⟩
    (boundInv_init z hzQ hB1 (toK_dot_le_maxNormSq z))
  have hkeq : (iRun F (iInit z)).k = σ.k := hsim.1
  have hkσ : 2 ≤ σ.k ∧ σ.k ≤ n := by rw [← hkeq]; exact hk
  set p : Fin n := ⟨σ.k - 2, by omega⟩ with hp
  set κ : Fin n := ⟨σ.k - 1, by omega⟩ with hκ
  have hp' : (⟨(iRun F (iInit z)).k - 2, by omega⟩ : Fin n) = p := Fin.ext (by simp [p, hkeq])
  have hκ' : (⟨(iRun F (iInit z)).k - 1, by omega⟩ : Fin n) = κ := Fin.ext (by simp [κ, hkeq])
  rw [hp', hκ']
  have hpκ : p < κ := lt_of_succ_eq (by simp [p, κ]; omega)
  have h1 := simB_iRed hsim.2 hinv.pos hpκ
  have hpos1 : ∀ i, 0 < gsNormSq (redStep σ.b κ p) i := by
    rw [gsNormSq_redStep σ.b hpκ]
    exact hinv.pos
  have h2 := simB_iRedLoop h1 hpos1 κ t
  have hposb : ∀ i, 0 < gsNormSq (redLoop (redStep σ.b κ p) κ t) i := by
    rw [gsNormSq_redLoop]
    exact hpos1
  exact storedBound_of_uBound h2 hposb (one_le_maxNormSq z)
    (uBound_mid hinv hint hB1 hb hkσ t (by rw [← hkeq]; exact ht))

/-- **The rounding integers.** In a state with `UBound`, the integer `r = ⌊(2λ_kl + d_l)/(2d_l)⌋` used by
`(*)` (only when `2|λ_kl| > d_l`) satisfies `r² ≤ 4ⁿ n B^{n−1}`: `|r| ≤ |μ_kl| + 1/2 ≤ 2|μ_kl|`. -/
theorem roundDiv_sq_le {s : IState n m} {b' : Fin n → Fin m → ℚ} (h : SimB s b')
    (hpos : ∀ i, 0 < gsNormSq b' i) {B : ℕ} (hu : UBound (B : ℚ) b') {κ l : Fin n} (hlκ : l < κ)
    (hc : s.d (l.val + 1) < 2 * |s.lam κ l|) :
    roundDiv (s.lam κ l) (s.d (l.val + 1)) ^ 2 ≤ 4 ^ n * n * (B : ℤ) ^ (n - 1) := by
  have hD0 : 0 < gsDet b' (l.val + 1) := gsDet_pos_of hpos _
  have hdl : (s.d (l.val + 1) : ℚ) = gsDet b' (l.val + 1) :=
    h.d_eq _ (by have := κ.2; rw [Fin.lt_def] at hlκ; omega)
  have hx : (s.lam κ l : ℚ) = gsDet b' (l.val + 1) * mu b' κ l := h.lam_eq κ l hlκ
  have hdlpos : 0 < s.d (l.val + 1) := by
    have : (0 : ℚ) < s.d (l.val + 1) := by rw [hdl]; exact hD0
    exact_mod_cast this
  have hround : roundDiv (s.lam κ l) (s.d (l.val + 1)) = round (mu b' κ l) := by
    rw [← round_intCast_div (K := ℚ) _ _ hdlpos, hx, hdl, mul_div_cancel_left₀ _ (ne_of_gt hD0)]
  have hmu : 1 / 2 < |mu b' κ l| := by
    have : ((s.d (l.val + 1) : ℤ) : ℚ) < 2 * |((s.lam κ l : ℤ) : ℚ)| := by exact_mod_cast hc
    rw [hdl, hx, abs_mul, abs_of_pos hD0] at this
    nlinarith
  set μ := mu b' κ l with hμ
  have hr : |((round μ : ℤ) : ℚ)| ≤ 2 * |μ| := by
    have h1 : |μ - round μ| ≤ 1 / 2 := abs_sub_round μ
    have : |((round μ : ℤ) : ℚ)| ≤ |μ| + |μ - round μ| := by
      have := abs_sub μ (μ - round μ)
      simp only [sub_sub_cancel] at this
      linarith [abs_sub_comm μ (μ - ((round μ : ℤ) : ℚ))]
    linarith
  have hmu2 := hu.mu_le κ l hlκ
  have hQ : ((round μ : ℤ) : ℚ) ^ 2 ≤ 4 ^ n * n * (B : ℚ) ^ (n - 1) := by
    have e1 : ((round μ : ℤ) : ℚ) ^ 2 ≤ (2 * |μ|) ^ 2 := by
      rw [← sq_abs ((round μ : ℤ) : ℚ)]
      exact pow_le_pow_left₀ (abs_nonneg _) hr 2
    have e2 : (2 * |μ|) ^ 2 = 4 * μ ^ 2 := by rw [mul_pow, sq_abs]; norm_num
    have hn : 1 ≤ n := by have := κ.2; omega
    have e3 : (4 : ℚ) ^ n = 4 * 4 ^ (n - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    unfold muBound at hmu2
    rw [e3]
    nlinarith
  rw [hround]
  exact_mod_cast hQ

/-- **The initialization.** Every intermediate value `u_l = d_l (proj_l b_i, b_j)` of the recurrence
`initU` (computed with correct tables) satisfies `u_l² ≤ B^{2(l+1)}`, where all `|b_i|² ≤ B`:
`|u_l| ≤ d_l |proj_l b_i| |b_j| ≤ B^l · B^{1/2} · B^{1/2}` (Cauchy–Schwarz). -/
theorem initU_sq_le (z : Fin n → Fin m → ℤ) (hz : LinearIndependent ℚ (toK z : Fin n → Fin m → ℚ))
    {B : ℕ} (hB1 : 1 ≤ B) (hB : ∀ i, z i ⬝ᵥ z i ≤ (B : ℤ)) (d : ℕ → ℤ) (lam : Fin n → Fin n → ℤ)
    (i j : Fin n) (hd : ∀ l ≤ j.val, (d l : ℚ) = gsDet (toK z : Fin n → Fin m → ℚ) l)
    (hli : ∀ t : Fin n, t < j → (lam i t : ℚ) = gsDet (toK z : Fin n → Fin m → ℚ) (t.val + 1) *
      mu (toK z) i t)
    (hlj : ∀ t : Fin n, t < j → (lam j t : ℚ) = gsDet (toK z : Fin n → Fin m → ℚ) (t.val + 1) *
      mu (toK z) j t) (l : ℕ) (hl : l ≤ j.val) :
    initU z d lam i j l ^ 2 ≤ (B : ℤ) ^ (2 * (l + 1)) := by
  set b : Fin n → Fin m → ℚ := toK z with hbdef
  have hpos := gsNormSq_pos hz
  have hB1' : (1 : ℚ) ≤ B := by exact_mod_cast hB1
  have hdotB : ∀ t, b t ⬝ᵥ b t ≤ (B : ℚ) := fun t => by
    rw [hbdef, toK_apply, vecK_dot]
    exact_mod_cast hB t
  have hgs : ∀ t, gsNormSq b t ≤ (B : ℚ) := fun t => le_trans (gsNormSq_le_dot_self b t) (hdotB t)
  have hu := initU_correct (K := ℚ) z hpos d lam i j hd hli hlj l hl
  -- `|proj_l v|² ≤ |v|²`
  have hproj : proj b l (b i) ⬝ᵥ proj b l (b i) ≤ b i ⬝ᵥ b i := by
    set w := b i - proj b l (b i) with hw
    have hwsum : w = ∑ t ∈ Finset.univ.filter (fun t : Fin n => t.val < l),
        ((b i ⬝ᵥ gso b t) / gsNormSq b t) • gso b t := by
      rw [hw, proj, sub_sub_cancel]
    have horth : proj b l (b i) ⬝ᵥ w = 0 := by
      rw [hwsum, dotProduct_sum]
      refine Finset.sum_eq_zero fun t ht => ?_
      rw [dotProduct_smul, proj_dot_gso b l (b i) (Finset.mem_filter.1 ht).2, smul_zero]
    have hsplit : b i = proj b l (b i) + w := by rw [hw]; abel
    have : b i ⬝ᵥ b i = proj b l (b i) ⬝ᵥ proj b l (b i) + w ⬝ᵥ w := by
      conv_lhs => rw [hsplit]
      rw [add_dotProduct, dotProduct_add, dotProduct_add, horth, dotProduct_comm w, horth]
      ring
    rw [this]
    linarith [dot_self_nonneg w]
  -- Cauchy–Schwarz
  have hcs : (proj b l (b i) ⬝ᵥ b j) ^ 2 ≤ (proj b l (b i) ⬝ᵥ proj b l (b i)) * (b j ⬝ᵥ b j) := by
    have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (proj b l (b i)) (b j)
    simpa [dotProduct, sq] using this
  have hdl := gsDet_le_pow hB1' hgs l
  have hd0 : 0 ≤ gsDet b l := gsDet_nonneg b l
  have hQ : ((initU z d lam i j l : ℤ) : ℚ) ^ 2 ≤ (B : ℚ) ^ (2 * (l + 1)) := by
    rw [hu, mul_pow]
    have e1 : gsDet b l ^ 2 ≤ (B : ℚ) ^ (2 * l) := by
      calc gsDet b l ^ 2 ≤ ((B : ℚ) ^ l) ^ 2 := pow_le_pow_left₀ hd0 hdl 2
        _ = (B : ℚ) ^ (2 * l) := by rw [← pow_mul, mul_comm]
    have e2 : (proj b l (b i) ⬝ᵥ b j) ^ 2 ≤ (B : ℚ) ^ 2 := by
      have h1 := hdotB i
      have h2 := hdotB j
      have h3 : 0 ≤ proj b l (b i) ⬝ᵥ proj b l (b i) := dot_self_nonneg _
      have h4 : 0 ≤ b j ⬝ᵥ b j := dot_self_nonneg _
      calc (proj b l (b i) ⬝ᵥ b j) ^ 2 ≤ (proj b l (b i) ⬝ᵥ proj b l (b i)) * (b j ⬝ᵥ b j) := hcs
        _ ≤ (B : ℚ) * B := mul_le_mul (le_trans hproj h1) h2 h4 (by positivity)
        _ = (B : ℚ) ^ 2 := by ring
    calc gsDet b l ^ 2 * (proj b l (b i) ⬝ᵥ b j) ^ 2 ≤ (B : ℚ) ^ (2 * l) * (B : ℚ) ^ 2 :=
          mul_le_mul e1 e2 (sq_nonneg _) (by positivity)
      _ = (B : ℚ) ^ (2 * (l + 1)) := by rw [← pow_add]; ring_nf
  exact_mod_cast hQ

/-- `n² < 4ⁿ`. -/
theorem sq_lt_four_pow (n : ℕ) : n ^ 2 < 4 ^ n := by
  have : n < 2 ^ n := Nat.lt_two_pow_self
  calc n ^ 2 < (2 ^ n) ^ 2 := Nat.pow_lt_pow_left this (by norm_num)
    _ = 4 ^ n := by rw [← pow_mul, mul_comm, pow_mul]; norm_num

/-- **Bit lengths.** An integer `x` with `x² ≤ n² 4ⁿ B^{3n}` (`n, B ≥ 1`) has `|x| < 2^{4n(⌊log₂ B⌋ + 1)}`. -/
theorem natAbs_lt_of_sq_le {x : ℤ} {n B : ℕ} (hn : 1 ≤ n) (hB : 1 ≤ B)
    (h : x ^ 2 ≤ (n : ℤ) ^ 2 * 4 ^ n * (B : ℤ) ^ (3 * n)) :
    x.natAbs < 2 ^ (4 * n * (Nat.log 2 B + 1)) := by
  set L := Nat.log 2 B + 1 with hL
  have hBL : B < 2 ^ L := Nat.lt_pow_succ_log_self (by norm_num) B
  have hL1 : 1 ≤ L := by omega
  have h1 : x.natAbs ^ 2 ≤ n ^ 2 * 4 ^ n * B ^ (3 * n) := by
    have : ((x.natAbs ^ 2 : ℕ) : ℤ) = x ^ 2 := by push_cast; exact sq_abs x
    have h' : ((x.natAbs ^ 2 : ℕ) : ℤ) ≤ ((n ^ 2 * 4 ^ n * B ^ (3 * n) : ℕ) : ℤ) := by
      rw [this]
      push_cast
      exact h
    exact_mod_cast h'
  have h2 : n ^ 2 * 4 ^ n * B ^ (3 * n) < 4 ^ n * 4 ^ n * (2 ^ L) ^ (3 * n) := by
    have e1 : n ^ 2 * 4 ^ n < 4 ^ n * 4 ^ n :=
      Nat.mul_lt_mul_of_pos_right (sq_lt_four_pow n) (by positivity)
    have e2 : B ^ (3 * n) ≤ (2 ^ L) ^ (3 * n) := Nat.pow_le_pow_left hBL.le _
    calc n ^ 2 * 4 ^ n * B ^ (3 * n) < 4 ^ n * 4 ^ n * B ^ (3 * n) :=
          Nat.mul_lt_mul_of_pos_right e1 (by positivity)
      _ ≤ 4 ^ n * 4 ^ n * (2 ^ L) ^ (3 * n) := Nat.mul_le_mul_left _ e2
  have h3 : 4 ^ n * 4 ^ n * (2 ^ L) ^ (3 * n) ≤ (2 ^ (4 * n * L)) ^ 2 := by
    have e : 4 ^ n * 4 ^ n * (2 ^ L) ^ (3 * n) = 2 ^ (4 * n + 3 * n * L) := by
      rw [← pow_mul, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_add, ← pow_add]
      congr 1
      ring
    rw [e, ← pow_mul]
    exact Nat.pow_le_pow_right (by norm_num) (by nlinarith)
  have h4 : x.natAbs ^ 2 < (2 ^ (4 * n * L)) ^ 2 := lt_of_le_of_lt h1 (lt_of_lt_of_le h2 h3)
  exact lt_of_pow_lt_pow_left₀ 2 (by positivity) h4

/-- **[LLL82, (1.26)] "The integers on which these operations are performed each have binary length
`O(n log B)`"**: every integer stored in a state with `StoredBound B` (`n, B ≥ 1`) — each `d_l`
(`l ≤ n`), each `λ_ij` (`j < i`) and each coordinate of each `b_i` — has absolute value
`< 2^{4n(⌊log₂ B⌋ + 1)}`. -/
theorem natAbs_lt_of_storedBound {s : IState n m} {B : ℕ} (hB : 1 ≤ B) (hn : 1 ≤ n)
    (h : StoredBound B s) :
    (∀ l ≤ n, (s.d l).natAbs < 2 ^ (4 * n * (Nat.log 2 B + 1))) ∧
      (∀ i j : Fin n, j < i → (s.lam i j).natAbs < 2 ^ (4 * n * (Nat.log 2 B + 1))) ∧
      (∀ i c, (s.b i c).natAbs < 2 ^ (4 * n * (Nat.log 2 B + 1))) := by
  have hB' : (1 : ℤ) ≤ B := by exact_mod_cast hB
  have hn' : (1 : ℤ) ≤ n := by exact_mod_cast hn
  have hB0 : (0 : ℤ) ≤ B := by linarith
  have hpowB : ∀ a b : ℕ, a ≤ b → (B : ℤ) ^ a ≤ (B : ℤ) ^ b := fun a b hab =>
    pow_le_pow_right₀ hB' hab
  have h4 : (1 : ℤ) ≤ 4 ^ n := one_le_pow₀ (by norm_num)
  have h4' : (4 : ℤ) ^ (n - 1) ≤ 4 ^ n := pow_le_pow_right₀ (by norm_num) (by omega)
  have hn2 : (1 : ℤ) ≤ (n : ℤ) ^ 2 := one_le_pow₀ hn'
  have hnn : (n : ℤ) ≤ (n : ℤ) ^ 2 := by nlinarith
  refine ⟨fun l hl => ?_, fun i j hji => ?_, fun i c => ?_⟩
  · refine natAbs_lt_of_sq_le hn hB ?_
    have hd1 := h.d_ge l hl
    have hd2 := h.d_le l hl
    have e1 : s.d l ^ 2 ≤ ((B : ℤ) ^ l) ^ 2 := pow_le_pow_left₀ (by linarith) hd2 2
    have e2 : ((B : ℤ) ^ l) ^ 2 ≤ (B : ℤ) ^ (3 * n) := by
      rw [← pow_mul]
      exact hpowB _ _ (by omega)
    have e3 : (0 : ℤ) ≤ (B : ℤ) ^ (3 * n) := by positivity
    have e4 : (1 : ℤ) ≤ (n : ℤ) ^ 2 * 4 ^ n := by nlinarith
    nlinarith
  · refine natAbs_lt_of_sq_le hn hB ?_
    have hl := h.lam i j hji
    have e1 : (B : ℤ) ^ (3 * (n - 1)) ≤ (B : ℤ) ^ (3 * n) := hpowB _ _ (by omega)
    have e2 : (n : ℤ) * 4 ^ (n - 1) ≤ (n : ℤ) ^ 2 * 4 ^ n := by
      have : (0 : ℤ) ≤ 4 ^ (n - 1) := by positivity
      nlinarith
    have e3 : (0 : ℤ) ≤ (B : ℤ) ^ (3 * (n - 1)) := by positivity
    have e4 : (0 : ℤ) ≤ (n : ℤ) * 4 ^ (n - 1) := by positivity
    calc s.lam i j ^ 2 ≤ n * 4 ^ (n - 1) * (B : ℤ) ^ (3 * (n - 1)) := hl
      _ ≤ (n : ℤ) ^ 2 * 4 ^ n * (B : ℤ) ^ (3 * n) := mul_le_mul e2 e1 e3 (by positivity)
  · refine natAbs_lt_of_sq_le hn hB ?_
    have hb := h.b i c
    have e1 : (B : ℤ) ^ n ≤ (B : ℤ) ^ (3 * n) := hpowB _ _ (by omega)
    have e2 : (n : ℤ) ^ 2 * 4 ^ (n - 1) ≤ (n : ℤ) ^ 2 * 4 ^ n := by
      have : (0 : ℤ) ≤ (n : ℤ) ^ 2 := by positivity
      nlinarith
    have e3 : (0 : ℤ) ≤ (B : ℤ) ^ n := by positivity
    calc s.b i c ^ 2 ≤ (n : ℤ) ^ 2 * 4 ^ (n - 1) * (B : ℤ) ^ n := hb
      _ ≤ (n : ℤ) ^ 2 * 4 ^ n * (B : ℤ) ^ (3 * n) := mul_le_mul e2 e1 e3 (by positivity)

end Stored

end ShortestVectorLIP.LLL
