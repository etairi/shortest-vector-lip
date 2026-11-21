import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Sym.Card
import Mathlib.Tactic.LinearCombination

/-!
# The spherical code estimate in the proof of Lemma 6

This file formalizes the spherical code estimate used in the proof of Lemma 6 (*Correlation
quantile*) of the paper *Lattice Isomorphism in Single-Exponential Time via the Geometry of
Shortest Vectors*, where it lower-bounds the correlation quantile `s`.

Let `v₁, …, v_m` be unit vectors in a real inner product space of dimension `D` whose pairwise
inner products `t_ij = ⟪v_i, v_j⟫` are at most `u ≥ 0`, and put `q = C(D + k - 1, k)`.

* The matrix `T = (t_ij ^ k)` is a Gram matrix with `q` features: in coordinates with respect to
  an orthonormal basis, `⟪x, y⟫ ^ k` is a sum over the multisets `Sym (Fin D) k` of products of
  monomials. Hence `m² = (tr T)² ≤ q ‖T‖_F²` (Cauchy–Schwarz on the `q` diagonal entries of the
  dual Gram matrix; no eigenvalues are needed).
* The odd power gives `∑_{i,j} t_ij ^ (2k-1) ≥ 0`, which controls the negative entries, so that
  `‖T‖_F² ≤ 2m + 2m² u^(2k-1)`.
* If `2 q u^(2k-1) ≤ 1/2`, this yields `m ≤ 4q` (`card_le_four_mul_choose_of_inner_le`).

Choosing `k = ⌈48 D u² + log₂(2/u)⌉`, and using `C(n, k) ≤ n^k / k!`, `k^k / k! ≤ e^k` and
`e < 3`, we obtain for `D^{-1/2} ≤ u ≤ 1/4` the explicit estimate
`log₂ m ≤ 96 (D u² log₂(2/u) + (log₂(2D))²)` (`logb_card_le`), hence the asymptotic form stated
in the paper (`exists_logb_card_le`). The paper takes `k = ⌈16eDu² + 4 log₂(1/u) + 2⌉` and leaves
the constant implicit; any `k` with `q u^(2k) ≤ 4^(-k)` and `4^k ≥ 4/u` works.

Tensor products are avoided: the feature vectors are written in coordinates through the expansion
`⟪x, y⟫ ^ p = ∑_{f : Fin p → ι} ∏_r x_{f r} y_{f r}`, grouped by the multiset of values of `f`.

## Main results

* `SingleExponentialLIP.card_le_four_mul_choose_of_inner_le`: the tensor-power bound `m ≤ 4q`.
* `SingleExponentialLIP.logb_card_le`: the spherical code estimate with the explicit constant
  `96`.
* `SingleExponentialLIP.exists_logb_card_le`: the spherical code estimate
  `log₂ m = O(D u² log₂(2/u) + (log₂(2D))²)` of Lemma 6.
-/

open scoped InnerProductSpace
open Finset

namespace SingleExponentialLIP

/-! ### Gram matrices with finitely many features -/

section Gram

variable {S ι : Type*} [Fintype S] [Fintype ι]

/-- If `T i j = ∑ α, a α i * a α j`, then `∑ i, ∑ j, T i j = ∑ α, (∑ i, a α i)² ≥ 0`. -/
theorem sum_sum_nonneg_of_eq_sum_mul (T : ι → ι → ℝ) (a : S → ι → ℝ)
    (hT : ∀ i j, T i j = ∑ α, a α i * a α j) : 0 ≤ ∑ i, ∑ j, T i j := by
  have h : ∑ i, ∑ j, T i j = ∑ α, (∑ i, a α i) ^ 2 := by
    calc ∑ i, ∑ j, T i j = ∑ i, ∑ j, ∑ α, a α i * a α j :=
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hT i j
      _ = ∑ i, ∑ α, ∑ j, a α i * a α j := Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ α, ∑ i, ∑ j, a α i * a α j := Finset.sum_comm
      _ = ∑ α, (∑ i, a α i) ^ 2 := by
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [sq, Finset.sum_mul_sum]
  rw [h]
  positivity

/-- The trace inequality for a Gram matrix with `card S` features: if
`T i j = ∑ α, a α i * a α j`, then `(tr T)² ≤ card S · ‖T‖_F²`. -/
theorem sq_sum_diag_le_card_mul_sum_sq (T : ι → ι → ℝ) (a : S → ι → ℝ)
    (hT : ∀ i j, T i j = ∑ α, a α i * a α j) :
    (∑ i, T i i) ^ 2 ≤ Fintype.card S * ∑ i, ∑ j, T i j ^ 2 := by
  have h1 : ∑ i, T i i = ∑ α, ∑ i, a α i * a α i := by
    calc ∑ i, T i i = ∑ i, ∑ α, a α i * a α i := Finset.sum_congr rfl fun i _ => hT i i
      _ = ∑ α, ∑ i, a α i * a α i := Finset.sum_comm
  have h2 : (∑ α, ∑ i, a α i * a α i) ^ 2 ≤
      Fintype.card S * ∑ α, (∑ i, a α i * a α i) ^ 2 := by
    simpa only [Finset.card_univ] using
      sq_sum_le_card_mul_sum_sq (s := (univ : Finset S)) (f := fun α => ∑ i, a α i * a α i)
  have h3 : ∑ α, (∑ i, a α i * a α i) ^ 2 ≤ ∑ α, ∑ β, (∑ i, a α i * a β i) ^ 2 :=
    Finset.sum_le_sum fun α _ => Finset.single_le_sum
      (f := fun β => (∑ i, a α i * a β i) ^ 2) (fun β _ => sq_nonneg _) (Finset.mem_univ α)
  have h4 : ∑ α, ∑ β, (∑ i, a α i * a β i) ^ 2 = ∑ i, ∑ j, T i j ^ 2 := by
    calc ∑ α, ∑ β, (∑ i, a α i * a β i) ^ 2
        = ∑ α, ∑ β, ∑ i, ∑ j, a α i * a α j * (a β i * a β j) := by
          refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
          rw [sq, Finset.sum_mul_sum]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          ring
      _ = ∑ α, ∑ i, ∑ β, ∑ j, a α i * a α j * (a β i * a β j) :=
          Finset.sum_congr rfl fun α _ => Finset.sum_comm
      _ = ∑ i, ∑ α, ∑ β, ∑ j, a α i * a α j * (a β i * a β j) := Finset.sum_comm
      _ = ∑ i, ∑ α, ∑ j, ∑ β, a α i * a α j * (a β i * a β j) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun α _ => Finset.sum_comm
      _ = ∑ i, ∑ j, ∑ α, ∑ β, a α i * a α j * (a β i * a β j) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ i, ∑ j, T i j ^ 2 := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [hT i j, sq, Finset.sum_mul_sum]
  rw [h1]
  calc (∑ α, ∑ i, a α i * a α i) ^ 2
      ≤ Fintype.card S * ∑ α, (∑ i, a α i * a α i) ^ 2 := h2
    _ ≤ Fintype.card S * ∑ i, ∑ j, T i j ^ 2 := by
      rw [← h4]
      exact mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _)

end Gram

/-! ### Powers of the inner product as Gram kernels -/

section FeatureMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The multiset of values of a tuple `f : Fin p → ι`, as a point of `Sym ι p`. -/
def tupleSym {ι : Type*} {p : ℕ} (f : Fin p → ι) : Sym ι p :=
  Sym.mk (Finset.univ.val.map f) (by simp)

/-- Grouping a sum over `α` according to the values of a map `g : α → β`. -/
theorem sum_comp_eq_sum_card_mul {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (g : α → β) (F : β → ℝ) : ∑ a, F (g a) = ∑ b, (#{a | g a = b} : ℝ) * F b := by
  rw [← Finset.sum_fiberwise' univ g F]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_const, nsmul_eq_mul]

private lemma mul_mul_eq_sqrt_mul_mul {c : ℝ} (hc : 0 ≤ c) (x y : ℝ) :
    c * (x * y) = Real.sqrt c * x * (Real.sqrt c * y) := by
  linear_combination (x * y) * (Real.mul_self_sqrt hc).symm

/-- Expansion of a power of the inner product in the coordinates of an orthonormal basis. -/
theorem inner_pow_eq_sum_tuple {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (x y : E) (p : ℕ) :
    ⟪x, y⟫_ℝ ^ p = ∑ f : Fin p → ι, (∏ r, ⟪b (f r), x⟫_ℝ) * ∏ r, ⟪b (f r), y⟫_ℝ := by
  have h : ⟪x, y⟫_ℝ = ∑ l, ⟪b l, x⟫_ℝ * ⟪b l, y⟫_ℝ := by
    rw [← b.sum_inner_mul_inner x y]
    exact Finset.sum_congr rfl fun l _ => by rw [real_inner_comm]
  rw [h, Fintype.sum_pow]
  exact Finset.sum_congr rfl fun f _ => Finset.prod_mul_distrib

/-- A product of coordinates along a tuple `f` only depends on the multiset of values of `f`. -/
theorem prod_inner_eq_tupleSym {ι : Type*} (b : ι → E) {p : ℕ} (f : Fin p → ι) (z : E) :
    ∏ r, ⟪b (f r), z⟫_ℝ =
      (((tupleSym f : Sym ι p) : Multiset ι).map fun l => ⟪b l, z⟫_ℝ).prod := by
  rw [Finset.prod_eq_multiset_prod]
  simp [tupleSym, Function.comp_def]

/-- Expansion of a power of the inner product with one feature per multiset in `Sym ι p`. -/
theorem inner_pow_eq_sum_sym {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℝ E) (x y : E) (p : ℕ) :
    ⟪x, y⟫_ℝ ^ p = ∑ α : Sym ι p, (#{f : Fin p → ι | tupleSym f = α} : ℝ) *
      ((((α : Multiset ι).map fun l => ⟪b l, x⟫_ℝ).prod) *
        ((α : Multiset ι).map fun l => ⟪b l, y⟫_ℝ).prod) := by
  rw [inner_pow_eq_sum_tuple b x y p]
  simp_rw [prod_inner_eq_tupleSym (⇑b)]
  exact sum_comp_eq_sum_card_mul tupleSym fun α : Sym ι p =>
    ((α : Multiset ι).map fun l => ⟪b l, x⟫_ℝ).prod *
      ((α : Multiset ι).map fun l => ⟪b l, y⟫_ℝ).prod

/-- The `p`-th power of the inner product of a real inner product space of dimension `D` is a
Gram kernel with `card (Sym (Fin D) p) = C(D + p - 1, p)` features. -/
theorem exists_inner_pow_eq_sum_mul [FiniteDimensional ℝ E] (p : ℕ) :
    ∃ a : Sym (Fin (Module.finrank ℝ E)) p → E → ℝ, ∀ x y : E,
      ⟪x, y⟫_ℝ ^ p = ∑ α, a α x * a α y := by
  let b := stdOrthonormalBasis ℝ E
  refine ⟨fun α z => Real.sqrt (#{f : Fin p → Fin (Module.finrank ℝ E) | tupleSym f = α} : ℝ) *
      ((α : Multiset (Fin (Module.finrank ℝ E))).map fun l => ⟪b l, z⟫_ℝ).prod, fun x y => ?_⟩
  rw [inner_pow_eq_sum_sym b x y p]
  exact Finset.sum_congr rfl fun α _ => mul_mul_eq_sqrt_mul_mul (Nat.cast_nonneg _) _ _

end FeatureMap

/-! ### The tensor-power bound -/

/-- Tensor-power bound in the proof of Lemma 6: if `m` unit vectors in a real inner product
space of dimension `D` have pairwise inner products at most `u ≥ 0`, and
`2 · C(D+k-1, k) · u^(2k-1) ≤ 1/2` for some `k ≥ 1`, then `m ≤ 4 · C(D+k-1, k)`. -/
theorem card_le_four_mul_choose_of_inner_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {m k : ℕ} (hk : 1 ≤ k) {u : ℝ}
    (hu : 0 ≤ u) (v : Fin m → E) (hv : ∀ i, ‖v i‖ = 1)
    (hle : ∀ i j, i ≠ j → ⟪v i, v j⟫_ℝ ≤ u)
    (hq : 2 * ((Module.finrank ℝ E + k - 1).choose k : ℝ) * u ^ (2 * k - 1) ≤ 1 / 2) :
    m ≤ 4 * (Module.finrank ℝ E + k - 1).choose k := by
  -- `q` is the number of features of the `k`-th power kernel, `N = 2k - 1` the odd exponent.
  obtain ⟨q, hqdef⟩ : ∃ q : ℕ, q = (Module.finrank ℝ E + k - 1).choose k := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = 2 * k - 1 := ⟨_, rfl⟩
  rw [← hqdef]
  rw [← hqdef, ← hN] at hq
  have h2k : 2 * k = N + 1 := by omega
  have hdiag : ∀ i, ⟪v i, v i⟫_ℝ = 1 := fun i => by
    rw [real_inner_self_eq_norm_sq, hv i, one_pow]
  have habs : ∀ i j, |⟪v i, v j⟫_ℝ| ≤ 1 := fun i j => by
    simpa [hv i, hv j] using abs_real_inner_le_norm (v i) (v j)
  -- The odd power sum `∑ t_ij ^ (2k-1)` is nonnegative.
  have hodd : 0 ≤ ∑ i, ∑ j, ⟪v i, v j⟫_ℝ ^ N := by
    obtain ⟨a, ha⟩ := exists_inner_pow_eq_sum_mul (E := E) N
    exact sum_sum_nonneg_of_eq_sum_mul (fun i j => ⟪v i, v j⟫_ℝ ^ N) (fun α i => a α (v i))
      fun i j => ha (v i) (v j)
  -- The trace inequality `m² = (tr T)² ≤ q ‖T‖_F²` for `T = (t_ij ^ k)`.
  have htrace : (m : ℝ) ^ 2 ≤ q * ∑ i, ∑ j, ⟪v i, v j⟫_ℝ ^ (2 * k) := by
    obtain ⟨a, ha⟩ := exists_inner_pow_eq_sum_mul (E := E) k
    have key := sq_sum_diag_le_card_mul_sum_sq (fun i j => ⟪v i, v j⟫_ℝ ^ k)
      (fun α i => a α (v i)) fun i j => ha (v i) (v j)
    have hcard : Fintype.card (Sym (Fin (Module.finrank ℝ E)) k) = q := by
      rw [Sym.card_sym_eq_multichoose, Fintype.card_fin, Nat.multichoose_eq, hqdef]
    simp only [hdiag, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, hcard, ← pow_mul'] at key
    exact key
  -- Pointwise: `t^(2k) ≤ 2u^(2k-1) - t^(2k-1)` off the diagonal.
  have hpt : ∀ i j, ⟪v i, v j⟫_ℝ ^ (2 * k) ≤
      2 * u ^ N - ⟪v i, v j⟫_ℝ ^ N + (if i = j then 2 else 0) := by
    intro i j
    rw [h2k, pow_succ]
    by_cases hij : i = j
    · subst hij
      rw [hdiag, ite_eq_left rfl, one_pow, one_mul]
      have : 0 ≤ u ^ N := pow_nonneg hu N
      linarith
    · rw [ite_eq_right hij, add_zero]
      obtain ⟨h1, h2⟩ := abs_le.mp (habs i j)
      have htu := hle i j hij
      rcases le_or_gt 0 ⟪v i, v j⟫_ℝ with h0 | h0
      · have hp : ⟪v i, v j⟫_ℝ ^ N ≤ u ^ N := pow_le_pow_left₀ h0 htu N
        have hp0 : 0 ≤ ⟪v i, v j⟫_ℝ ^ N := pow_nonneg h0 N
        nlinarith
      · have hoddN : Odd N := ⟨k - 1, by omega⟩
        have hp : ⟪v i, v j⟫_ℝ ^ N ≤ 0 := hoddN.pow_nonpos h0.le
        have : 0 ≤ u ^ N := pow_nonneg hu N
        nlinarith
  -- The Frobenius norm bound `‖T‖_F² ≤ 2m + 2m² u^(2k-1)`.
  have hF : ∑ i, ∑ j, ⟪v i, v j⟫_ℝ ^ (2 * k) ≤ 2 * (m : ℝ) ^ 2 * u ^ N + 2 * m := by
    calc ∑ i, ∑ j, ⟪v i, v j⟫_ℝ ^ (2 * k)
        ≤ ∑ i, ∑ j, (2 * u ^ N - ⟪v i, v j⟫_ℝ ^ N + (if i = j then 2 else 0)) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpt i j
      _ = 2 * (m : ℝ) ^ 2 * u ^ N - ∑ i, ∑ j, ⟪v i, v j⟫_ℝ ^ N + 2 * m := by
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.sum_ite_eq,
            Finset.mem_univ, ite_true]
          ring
      _ ≤ 2 * (m : ℝ) ^ 2 * u ^ N + 2 * m := by linarith
  -- Combine: `m² ≤ q (2m + 2m² u^(2k-1)) ≤ 2qm + m²/2`.
  have hm : (m : ℝ) ≤ 4 * q := by
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    have h5 : (m : ℝ) ^ 2 ≤ q * (2 * (m : ℝ) ^ 2 * u ^ N + 2 * m) :=
      htrace.trans (mul_le_mul_of_nonneg_left hF hq0)
    have h6 : (q : ℝ) * (2 * (m : ℝ) ^ 2 * u ^ N) ≤ (m : ℝ) ^ 2 / 2 := by
      have := mul_le_mul_of_nonneg_right hq (sq_nonneg (m : ℝ))
      linarith
    rcases hm0.eq_or_lt with h | h
    · rw [← h]; positivity
    · nlinarith
  exact_mod_cast hm

/-! ### The asymptotic spherical code estimate -/

/-- The spherical code estimate of Lemma 6 with the explicit constant `96`: if `D ≥ 1`,
`D^{-1/2} ≤ u ≤ 1/4`, and `m ≥ 1` unit vectors in a space of dimension at most `D` have
pairwise inner products at most `u`, then `log₂ m ≤ 96 (D u² log₂(2/u) + (log₂(2D))²)`. -/
theorem logb_card_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {D m : ℕ} {u : ℝ} (hED : Module.finrank ℝ E ≤ D) (hD : 1 ≤ D)
    (hm : 1 ≤ m) (hu1 : 1 / Real.sqrt D ≤ u) (hu2 : u ≤ 1 / 4) (v : Fin m → E)
    (hv : ∀ i, ‖v i‖ = 1) (hle : ∀ i j, i ≠ j → ⟪v i, v j⟫_ℝ ≤ u) :
    Real.logb 2 m ≤ 96 * (D * u ^ 2 * Real.logb 2 (2 / u) + Real.logb 2 (2 * D) ^ 2) := by
  -- Basic facts on `u`, `X = D u²`, `L = log₂(2/u)` and `Ld = log₂(2D)`.
  have hD0 : (0 : ℝ) < D := by exact_mod_cast hD
  have hsqrt : 0 < Real.sqrt D := Real.sqrt_pos.mpr hD0
  have hu0 : 0 < u := lt_of_lt_of_le (by positivity) hu1
  have hu1' : 1 ≤ u * Real.sqrt D := by rwa [div_le_iff₀ hsqrt] at hu1
  have hX1 : 1 ≤ (D : ℝ) * u ^ 2 := by
    have h2 : (u * Real.sqrt D) ^ 2 = D * u ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hD0.le]; ring
    nlinarith
  obtain ⟨X, hXdef⟩ : ∃ X : ℝ, X = D * u ^ 2 := ⟨_, rfl⟩
  obtain ⟨L, hLdef⟩ : ∃ L : ℝ, L = Real.logb 2 (2 / u) := ⟨_, rfl⟩
  obtain ⟨Ld, hLddef⟩ : ∃ Ld : ℝ, Ld = Real.logb 2 (2 * D) := ⟨_, rfl⟩
  rw [← hXdef, ← hLdef, ← hLddef]
  rw [← hXdef] at hX1
  have hL3 : 3 ≤ L := by
    have h8 : (8 : ℝ) ≤ 2 / u := by rw [le_div_iff₀ hu0]; linarith
    have h8' : Real.logb 2 8 = 3 := by
      rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.logb_pow,
        Real.logb_self_eq_one (by norm_num)]
      norm_num
    rw [hLdef, ← h8']
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) h8
  have hLLd : L ≤ Ld := by
    have hs1 : 1 ≤ Real.sqrt D := Real.one_le_sqrt.mpr (by exact_mod_cast hD)
    have hsD : Real.sqrt D ≤ D := by nlinarith [Real.sq_sqrt hD0.le]
    have h2 : 2 / u ≤ 2 * D := by
      rw [div_le_iff₀ hu0]
      nlinarith
    rw [hLdef, hLddef]
    exact Real.logb_le_logb_of_le (by norm_num) (by positivity) h2
  -- The choice `k = ⌈48 D u² + log₂(2/u)⌉`.
  obtain ⟨k, hkdef⟩ : ∃ k : ℕ, k = ⌈48 * X + L⌉₊ := ⟨_, rfl⟩
  have hpos : 0 < 48 * X + L := by linarith
  have hk1 : 1 ≤ k := by rw [hkdef]; exact Nat.ceil_pos.mpr hpos
  have hkge : 48 * X + L ≤ k := by rw [hkdef]; exact Nat.le_ceil _
  have hklt : (k : ℝ) < 48 * X + L + 1 := by rw [hkdef]; exact Nat.ceil_lt_add_one hpos.le
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk1
  -- The feature count `q = C(D + k - 1, k)` satisfies `q u^(2k) ≤ 4^(-k)`.
  obtain ⟨q, hqdef⟩ : ∃ q : ℕ, q = (D + k - 1).choose k := ⟨_, rfl⟩
  have hqbound : (q : ℝ) * u ^ (2 * k) ≤ (1 / 4) ^ k := by
    have h1 : (q : ℝ) ≤ ((D + k - 1 : ℕ) : ℝ) ^ k / (Nat.factorial k) := by
      rw [hqdef]; exact Nat.choose_le_pow_div k (D + k - 1)
    have hu16 : u ^ 2 ≤ 1 / 16 := by nlinarith
    have hu2pos : 0 ≤ u ^ 2 := sq_nonneg u
    have h2 : ((D + k - 1 : ℕ) : ℝ) * u ^ 2 ≤ k / 12 := by
      have h3 : ((D + k - 1 : ℕ) : ℝ) ≤ D + k := by
        have : D + k - 1 ≤ D + k := Nat.sub_le _ _
        exact_mod_cast this
      nlinarith [mul_le_mul_of_nonneg_right h3 hu2pos, mul_le_mul_of_nonneg_left hu16 hkpos.le]
    have h3 : (k : ℝ) ^ k / (Nat.factorial k) ≤ Real.exp 1 ^ k := by
      rw [Real.exp_one_pow]; exact Real.pow_div_factorial_le_exp _ hkpos.le k
    have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    calc (q : ℝ) * u ^ (2 * k)
        ≤ ((D + k - 1 : ℕ) : ℝ) ^ k / (Nat.factorial k) * u ^ (2 * k) := by gcongr
      _ = (((D + k - 1 : ℕ) : ℝ) * u ^ 2) ^ k / (Nat.factorial k) := by
          rw [mul_pow, pow_mul]; ring
      _ ≤ ((k : ℝ) / 12) ^ k / (Nat.factorial k) := by gcongr
      _ = ((k : ℝ) ^ k / (Nat.factorial k)) / 12 ^ k := by rw [div_pow]; ring
      _ ≤ Real.exp 1 ^ k / 12 ^ k := by gcongr
      _ = (Real.exp 1 / 12) ^ k := by rw [div_pow]
      _ ≤ (1 / 4) ^ k := pow_le_pow_left₀ (by positivity) (by linarith) k
  -- `2^k ≥ 2/u`, hence `4^(-k) ≤ u/4`.
  have h2k : (2 : ℝ) / u ≤ 2 ^ k := by
    have h := Real.rpow_logb (b := 2) (by norm_num) (by norm_num)
      (show (0 : ℝ) < 2 / u by positivity)
    rw [← h, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by rw [← hLdef]; linarith)
  have h4k : (1 / 4 : ℝ) ^ k ≤ u / 4 := by
    have h2 : (2 : ℝ) ≤ 2 ^ k := by
      calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hk1
    have h4 : (4 : ℝ) / u ≤ 4 ^ k := by
      calc (4 : ℝ) / u = 2 / u * 2 := by ring
        _ ≤ 2 ^ k * 2 ^ k := by gcongr
        _ = 4 ^ k := by rw [← mul_pow]; norm_num
    rw [div_pow, one_pow, div_le_div_iff₀ (by positivity) (by norm_num)]
    rw [div_le_iff₀ hu0] at h4
    nlinarith
  -- The hypothesis of the tensor-power bound holds for this `k`.
  have hmono : (Module.finrank ℝ E + k - 1).choose k ≤ q := by
    rw [hqdef]; exact Nat.choose_le_choose k (by omega)
  have hsplit : u ^ (2 * k - 1) * u = u ^ (2 * k) := by
    rw [← pow_succ]; congr 1; omega
  have hq1 : (q : ℝ) * u ^ (2 * k - 1) ≤ 1 / 4 := by
    have h : (q : ℝ) * u ^ (2 * k - 1) * u ≤ 1 / 4 * u := by
      calc (q : ℝ) * u ^ (2 * k - 1) * u = q * u ^ (2 * k) := by rw [mul_assoc, hsplit]
        _ ≤ (1 / 4) ^ k := hqbound
        _ ≤ u / 4 := h4k
        _ = 1 / 4 * u := by ring
    exact le_of_mul_le_mul_right h hu0
  have hq_apply :
      2 * ((Module.finrank ℝ E + k - 1).choose k : ℝ) * u ^ (2 * k - 1) ≤ 1 / 2 := by
    have hmono' : ((Module.finrank ℝ E + k - 1).choose k : ℝ) ≤ q := by exact_mod_cast hmono
    have hupos : 0 ≤ u ^ (2 * k - 1) := pow_nonneg hu0.le _
    nlinarith [mul_le_mul_of_nonneg_right hmono' hupos]
  -- Hence `m ≤ 4q ≤ 4 (2/u)^(2k)` and `log₂ m ≤ 2 + 2kL`.
  have hmq : (m : ℝ) ≤ 4 * q := by
    have := card_le_four_mul_choose_of_inner_le hk1 hu0.le v hv hle hq_apply
    exact_mod_cast this.trans (Nat.mul_le_mul_left 4 hmono)
  have hq_le : (q : ℝ) ≤ (2 / u) ^ (2 * k) := by
    have h1 : (1 / 4 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have h2 : (1 : ℝ) ≤ 2 ^ (2 * k) := one_le_pow₀ (by norm_num)
    have hu2k : 0 < u ^ (2 * k) := by positivity
    rw [div_pow, le_div_iff₀ hu2k]
    linarith
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hm_le : (m : ℝ) ≤ 4 * (2 / u) ^ (2 * k) := hmq.trans (by gcongr)
  have hlog : Real.logb 2 m ≤ 2 + 2 * k * L := by
    calc Real.logb 2 m ≤ Real.logb 2 (4 * (2 / u) ^ (2 * k)) :=
          Real.logb_le_logb_of_le (by norm_num) hm0 hm_le
      _ = 2 + 2 * k * L := by
          rw [Real.logb_mul (by norm_num) (by positivity), Real.logb_pow, ← hLdef]
          have h4 : Real.logb 2 4 = 2 := by
            rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.logb_pow,
              Real.logb_self_eq_one (by norm_num)]
            norm_num
          rw [h4]; push_cast; ring
  -- Final arithmetic: `2 + 2kL ≤ 96 (XL + Ld²)`.
  have hL0 : 0 ≤ L := by linarith
  have hkL : (k : ℝ) * L ≤ (48 * X + L + 1) * L := mul_le_mul_of_nonneg_right hklt.le hL0
  have hLL : L ^ 2 ≤ Ld ^ 2 := pow_le_pow_left₀ hL0 hLLd 2
  nlinarith [mul_nonneg hL0 (sub_nonneg.mpr hL3)]

/-- The spherical code estimate of Lemma 6: there is an absolute constant `C` such that, if
`D ≥ 1`, `D^{-1/2} ≤ u ≤ 1/4`, and `m ≥ 1` unit vectors in a space of dimension at most `D`
have pairwise inner products at most `u`, then
`log₂ m ≤ C (D u² log₂(2/u) + (log₂(2D))²)`. -/
theorem exists_logb_card_le : ∃ C : ℝ, 0 < C ∧
    ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      (D m : ℕ) (u : ℝ), Module.finrank ℝ E ≤ D → 1 ≤ D → 1 ≤ m →
      1 / Real.sqrt D ≤ u → u ≤ 1 / 4 →
      ∀ v : Fin m → E, (∀ i, ‖v i‖ = 1) → (∀ i j, i ≠ j → ⟪v i, v j⟫_ℝ ≤ u) →
        Real.logb 2 m ≤
          C * (D * u ^ 2 * Real.logb 2 (2 / u) + Real.logb 2 (2 * D) ^ 2) := by
  refine ⟨96, by norm_num, ?_⟩
  intro E _ _ _ D m u hED hD hm hu1 hu2 v hv hle
  exact logb_card_le hED hD hm hu1 hu2 v hv hle

end SingleExponentialLIP
