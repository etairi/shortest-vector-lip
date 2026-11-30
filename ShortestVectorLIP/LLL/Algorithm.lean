import ShortestVectorLIP.LLL.Steps

/-!
# The basis reduction algorithm ([LLL82, §1, (1.15)–(1.23)])

A. K. Lenstra, H. W. Lenstra, Jr. and L. Lovász, *Factoring polynomials with rational
coefficients*, Math. Ann. 261 (1982) 515–534, §1.

This file gives the algorithm of [LLL82] on the level of bases: a state is the current subscript
`k` together with the current basis `b_1, …, b_n`, and the numbers `μ_ij`, `b_i*`, `B_i` are *always*
those of the current basis, as [LLL82] require ("After every change of the `b_i` we shall update the
`b_i*` and `μ_ij` in such a way that (1.2) and (1.3) remain valid", (1.15)). This is the specification
of the algorithm. The way [LLL82] actually update the stored numbers, by the formulas (1.22), is
implemented on integers in `ShortestVectorLIP.LLL.Integral`, which is proved to produce exactly the
same sequence of states.

Indexing: vectors are 0-indexed (LLL82's `b_i` is `b (i - 1)`), while the subscript `k` is LLL82's
own (`k ∈ {2, …, n + 1}`): the current vector `b_k` is `b (k - 1)`.

## The algorithm ((1.15)–(1.21) and Fig. 1)

"We begin with `k = 2`. … If `k = n + 1` then the basis is reduced, and the algorithm terminates.
Suppose now that `k ≤ n`. Then we first achieve that `|μ_{k,k−1}| ≤ 1/2` if `k > 1` (1.18). If this
does not hold, let `r` be the integer nearest to `μ_{k,k−1}`, and replace `b_k` by `b_k − r b_{k−1}`. …
*Case 1.* Suppose that `k ≥ 2` and `|b_k* + μ_{k,k−1} b*_{k−1}|² < (3/4)|b*_{k−1}|²` (1.19). Then we
interchange `b_{k−1}` and `b_k` … we replace `k` by `k − 1`. *Case 2.* Suppose that `k = 1` or
`|b_k* + μ_{k,k−1} b*_{k−1}|² ≥ (3/4)|b*_{k−1}|²` (1.20). In this case we first achieve that
`|μ_kj| ≤ 1/2` for `1 ≤ j ≤ k − 1` (1.21). … If (1.21) does not hold, let `l` be the largest index
`< k` with `|μ_kl| > 1/2`, let `r` be the integer nearest to `μ_kl`, and replace `b_k` by `b_k − r b_l`.
… This is repeated until (1.21) holds. Next we replace `k` by `k + 1`."

We follow Fig. 1 of [LLL82], which is the same algorithm written as a program:

* `redStep b k l` is the step `(*)`: "If `|μ_kl| > 1/2`, then: `r :=` integer nearest to `μ_kl`;
  `b_k := b_k − r b_l`" (the nearest integer is Mathlib's `round`, `⌊x + 1/2⌋`; [LLL82] leave ties
  unspecified, and the analysis only uses `|μ_kl − r| ≤ 1/2`);
* `redLoop b k t`: "perform `(*)` for `l = k − 2, k − 3, …, 1`", after the first `t` of these steps.
  Going down from `l = k − 2` and reducing whenever `|μ_kl| > 1/2` is the same as LLL82's text
  ("the largest index `l < k` with `|μ_kl| > 1/2`", repeated), because a step at `l` changes only
  the `μ_kj` with `j ≤ l`;
* `step` is one pass through "(1)" of Fig. 1 for `2 ≤ k ≤ n`: `(*)` for `l = k − 1`; the test
  "`B_k < (3/4 − μ²_{k,k−1}) B_{k−1}`" (equivalent to (1.19) by `lovasz_expr`); on success the exchange
  (2) and "if `k > 2`, then `k := k − 1`"; otherwise `(*)` for `l = k − 2, …, 1` and `k := k + 1`
  (Fig. 1 terminates when `k = n` at this point; here `k` becomes `n + 1`). Fig. 1 keeps `k ≥ 2`,
  where the text goes down to `k = 1` and then back to `k = 2` without changing anything.
* `run F s` performs at most `F` passes, stopping as soon as `k > n`.

## Main results

* `AlgInv`: the situation (1.16)–(1.17) ("`|μ_ij| ≤ 1/2` for `1 ≤ j < i < k`,
  `|b_i* + μ_{i,i−1}b*_{i−1}|² ≥ (3/4)|b*_{i−1}|²` for `1 < i < k`"), together with: `k ≥ 2`, the
  lattice is the original one, and all `B_i > 0`. `inv_step`: it is preserved by every pass.
* `isReduced_of_prefixReduced`: when `k = n + 1` the basis is reduced. `run_correct`: if the run has stopped,
  the result is a reduced basis of the same lattice, linearly independent.
* **Termination ((1.23)).** "`D = ∏_{i=1}^{n−1} d_i` … only changes if some `b_i*` is changed, which
  only occurs in case 1. In case 1, the number `d_{k−1}` is reduced by a factor `< 3/4` …"
  (`potential`, `potential_exch`). For an *integral* basis the `d_i` are positive integers, so
  `D ≥ 1` (the lower bound on `d_i` that [LLL82] derive from `m(L)` is not needed). With the weight
  `D² (4/3)^{n+1−k}`, which every pass multiplies by at most `3/4` (`weight_step`):
  `pow_le_weight_of_running`: if the run has not stopped after `F` passes then
  `(4/3)^F ≤ D_0² (4/3)^{n−1}`, i.e. the number of passes is at most `n − 1 + 2 log_{4/3} D_0`.
  `potential_le`: `D_0 ≤ B^{n(n−1)/2}` if all `|b_i|² ≤ B` ([LLL82, proof of (1.26)]: "`d_i ≤ B^i`").
  `run_terminates`: the run with `lllFuel n B = n + 3n(n−1)(⌊log₂ B⌋ + 1)` passes stops.
-/

namespace ShortestVectorLIP.LLL

open Matrix Finset

section Common

variable {K : Type*} [Field K] {n m : ℕ}

/-- A state of the algorithm: LLL82's current subscript `k` (1-indexed: the current vector is
`b (k - 1)`) and the current basis. -/
structure State (n m : ℕ) (K : Type*) where
  /-- LLL82's subscript `k`. -/
  k : ℕ
  /-- The current basis `b_1, …, b_n` (0-indexed). -/
  b : Fin n → Fin m → K

/-- The initial state: `k = 2` and the input basis. -/
def initState (b : Fin n → Fin m → K) : State n m K := ⟨2, b⟩

/-- The family is integral. -/
def IsIntFam (b : Fin n → Fin m → K) : Prop := ∃ z : Fin n → Fin m → ℤ, b = toK z

/-- **[LLL82, (1.23)]** The potential `D = ∏_{i=1}^{n−1} d_i` (the factor `d_0 = 1` is included). -/
def potential (b : Fin n → Fin m → K) : K := ∏ l ∈ Finset.range n, gsDet b l

/-- The weight `D² (4/3)^{n+1−k}` of a state. -/
def weight (s : State n m K) : K := potential s.b ^ 2 * (4 / 3) ^ (n + 1 - s.k)

variable [LinearOrder K]

/-- **(1.16)–(1.17)** for the subscript `k`: `|μ_ij| ≤ 1/2` for `1 ≤ j < i < k` and
`B_i ≥ (3/4 − μ_{i,i−1}²) B_{i−1}` for `1 < i < k` (1-indexed; the Fig. 1 form of (1.17)). -/
def PrefixReduced (b : Fin n → Fin m → K) (k : ℕ) : Prop :=
  (∀ i j : Fin n, j < i → i.val + 1 < k → |mu b i j| ≤ 1 / 2) ∧
    ∀ i j : Fin n, j.val + 1 = i.val → i.val + 1 < k →
      (3 / 4 - mu b i j ^ 2) * gsNormSq b j ≤ gsNormSq b i

/-- The invariant of the algorithm, for the input basis `b0`: `k ≥ 2`, the lattice is unchanged, all
`B_i > 0`, and the situation (1.16)–(1.17) holds. -/
structure AlgInv (b0 : Fin n → Fin m → K) (s : State n m K) : Prop where
  two_le : 2 ≤ s.k
  span_eq : Submodule.span ℤ (Set.range s.b) = Submodule.span ℤ (Set.range b0)
  pos : ∀ i, 0 < gsNormSq s.b i
  red : PrefixReduced s.b s.k

variable [IsStrictOrderedRing K]

/-- "These conditions are trivially satisfied if `k = 2`." -/
theorem inv_init {b0 : Fin n → Fin m → K} (hb0 : LinearIndependent K b0) : AlgInv b0 (initState b0) where
  two_le := le_rfl
  span_eq := rfl
  pos := gsNormSq_pos hb0
  red := by
    refine ⟨fun i j hji hi => ?_, fun i j hji hi => ?_⟩
    · simp only [initState] at hi
      rw [Fin.lt_def] at hji
      omega
    · simp only [initState] at hi
      omega

/-- When `k > n`, (1.16)–(1.17) say that the basis is reduced. -/
theorem isReduced_of_prefixReduced {b : Fin n → Fin m → K} {k : ℕ} (h : PrefixReduced b k)
    (hk : n < k) : IsLLLReduced b := by
  refine ⟨fun i j hji => h.1 i j hji (by have := i.2; omega), fun i j hij => ?_⟩
  have hne : i ≠ j := fun e => by rw [e] at hij; omega
  rw [lovasz_expr b hne]
  have := h.2 i j hij (by have := i.2; omega)
  linarith

/-- The exchange keeps all `B_i` positive. -/
theorem pos_exch {b : Fin n → Fin m → K} {p k : Fin n} (hpk : p.val + 1 = k.val)
    (hpos : ∀ i, 0 < gsNormSq b i) : ∀ i, 0 < gsNormSq (exch b p k) i := by
  have hC : 0 < gsNormSq b k + mu b k p ^ 2 * gsNormSq b p := by
    have := hpos k
    have := hpos p
    positivity
  intro i
  by_cases hip : i = p
  · subst hip
    rw [gsNormSq_exch_left b hpk]
    exact hC
  · by_cases hik : i = k
    · subst hik
      rw [gsNormSq_exch_right b hpk (ne_of_gt hC)]
      exact div_pos (mul_pos (hpos p) (hpos i)) hC
    · rw [gsNormSq_exch_of_ne b hpk hip hik]
      exact hpos i

/-- All `d_l > 0` when all `B_i > 0`. -/
theorem gsDet_pos_of {b : Fin n → Fin m → K} (hpos : ∀ i, 0 < gsNormSq b i) (l : ℕ) :
    0 < gsDet b l := by
  refine Finset.prod_pos fun i _ => ?_
  unfold gsNormSqNat
  split_ifs
  · exact hpos _
  · exact zero_lt_one

theorem potential_pos {b : Fin n → Fin m → K} (hpos : ∀ i, 0 < gsNormSq b i) : 0 < potential b :=
  Finset.prod_pos fun l _ => gsDet_pos_of hpos l

/-- **[LLL82, (1.23)]** "In case 1, the number `d_{k−1}` is reduced by a factor … whereas the other
`d_i` are unchanged": `D' · B_{k−1} = D · |c*_{k−1}|²`. -/
theorem potential_exch (b : Fin n → Fin m → K) {p k : Fin n} (hpk : p.val + 1 = k.val)
    (hC : gsNormSq b k + mu b k p ^ 2 * gsNormSq b p ≠ 0) :
    potential (exch b p k) * gsNormSq b p =
      potential b * (gsNormSq b k + mu b k p ^ 2 * gsNormSq b p) := by
  unfold potential
  have hmem : p.val + 1 ∈ Finset.range n := Finset.mem_range.2 (by have := k.2; omega)
  rw [← Finset.mul_prod_erase _ _ hmem, ← Finset.mul_prod_erase _ (gsDet b) hmem]
  have hrest : ∏ x ∈ (Finset.range n).erase (p.val + 1), gsDet (exch b p k) x =
      ∏ x ∈ (Finset.range n).erase (p.val + 1), gsDet b x := by
    refine Finset.prod_congr rfl fun l hl => ?_
    have hl' := Finset.ne_of_mem_erase hl
    rcases Nat.lt_or_gt_of_ne hl' with h | h
    · exact gsDet_exch_of_le b hpk (by omega)
    · exact gsDet_exch_of_gt b hpk hC (by omega)
  rw [hrest, gsDet_exch_mid b hpk, gsDet_succ b p.2]
  ring

/-- For an integral basis with all `B_i > 0`, every `d_l` is a positive integer, so `D ≥ 1`. -/
theorem one_le_gsDet {b : Fin n → Fin m → K} (hint : IsIntFam b) (hpos : ∀ i, 0 < gsNormSq b i)
    (l : ℕ) : 1 ≤ gsDet b l := by
  obtain ⟨z, rfl⟩ := hint
  by_cases hl : l ≤ n
  · rw [gsDet_toK z hl]
    have h0 := gsDet_pos_of hpos l
    rw [gsDet_toK z hl] at h0
    have : (0 : ℤ) < (gramZ z l hl).det := by exact_mod_cast h0
    exact_mod_cast this
  · have : gsDet (toK z : Fin n → Fin m → K) l = gsDet (toK z) n := by
      unfold gsDet
      rw [← Finset.prod_range_mul_prod_Ico _ (le_of_lt (not_le.1 hl))]
      have : ∏ i ∈ Finset.Ico n l, gsNormSqNat (toK z : Fin n → Fin m → K) i = 1 :=
        Finset.prod_eq_one fun i hi => by
          simp [gsNormSqNat, show ¬ i < n by have := (Finset.mem_Ico.1 hi).1; omega]
      rw [this, mul_one]
    rw [this, gsDet_toK z le_rfl]
    have h0 := gsDet_pos_of hpos n
    rw [gsDet_toK z le_rfl] at h0
    have : (0 : ℤ) < (gramZ z n le_rfl).det := by exact_mod_cast h0
    exact_mod_cast this

theorem one_le_potential {b : Fin n → Fin m → K} (hint : IsIntFam b) (hpos : ∀ i, 0 < gsNormSq b i) :
    1 ≤ potential b := by
  unfold potential
  calc (1 : K) = ∏ _l ∈ Finset.range n, (1 : K) := by rw [Finset.prod_const_one]
    _ ≤ ∏ l ∈ Finset.range n, gsDet b l :=
        Finset.prod_le_prod₀ (fun _ _ => zero_le_one) fun l _ => one_le_gsDet hint hpos l

theorem one_le_weight {s : State n m K} (hint : IsIntFam s.b) (hpos : ∀ i, 0 < gsNormSq s.b i) :
    1 ≤ weight s := by
  unfold weight
  have h1 := one_le_potential hint hpos
  have h2 : (1 : K) ≤ (4 / 3) ^ (n + 1 - s.k) := one_le_pow₀ (by norm_num)
  nlinarith

/-- **[LLL82, proof of (1.26)]** "In the beginning of the algorithm we have `d_i ≤ B^i`, by (1.25),
so `D ≤ B^{n(n−1)/2}`": if all `|b_i|² ≤ B` (`B ≥ 1`), then `D ≤ B^{n(n−1)/2}`. -/
theorem potential_le (b : Fin n → Fin m → K) {B : K} (hB1 : 1 ≤ B) (hB : ∀ i, b i ⬝ᵥ b i ≤ B) :
    potential b ≤ B ^ (n * (n - 1) / 2) := by
  have hd : ∀ l, gsDet b l ≤ B ^ l := by
    intro l
    unfold gsDet
    calc ∏ i ∈ Finset.range l, gsNormSqNat b i ≤ ∏ _i ∈ Finset.range l, B := by
          refine Finset.prod_le_prod₀ (fun i _ => ?_) fun i _ => ?_
          · unfold gsNormSqNat
            split_ifs
            · exact gsNormSq_nonneg _ _
            · exact zero_le_one
          · unfold gsNormSqNat
            split_ifs with h
            · exact le_trans (gsNormSq_le_dot_self b _) (hB _)
            · exact hB1
      _ = B ^ l := by rw [Finset.prod_const, Finset.card_range]
  unfold potential
  calc ∏ l ∈ Finset.range n, gsDet b l ≤ ∏ l ∈ Finset.range n, B ^ l :=
        Finset.prod_le_prod₀ (fun l _ => gsDet_nonneg b l) fun l _ => hd l
    _ = B ^ (n * (n - 1) / 2) := by rw [Finset.prod_pow_eq_pow_sum, Finset.sum_range_id]

/-- The number of passes that suffices for an integral basis with all `|b_i|² ≤ B`:
`n + 3 n (n − 1) (⌊log₂ B⌋ + 1)`, which is `O(n² log B)` ([LLL82, (1.26)]: "the number of times that
we pass through cases 1 and 2 … is `O(n² log B)`"). -/
def lllFuel (n B : ℕ) : ℕ := n + 3 * (n * (n - 1)) * (Nat.log 2 B + 1)

/-- `(4/3)^3 ≥ 2`. -/
theorem two_pow_le_four_thirds_pow (x : ℕ) : (2 : K) ^ x ≤ (4 / 3) ^ (3 * x) := by
  rw [pow_mul]
  exact pow_le_pow_left₀ (by norm_num) (by norm_num) x

/-- The initial weight is below `(4/3)^{lllFuel n B}`. -/
theorem weight_init_lt (z : Fin n → Fin m → ℤ) {B : ℕ} (hB1 : 1 ≤ B)
    (hB : ∀ i, z i ⬝ᵥ z i ≤ (B : ℤ)) (hn : 0 < n) :
    weight (initState (toK z : Fin n → Fin m → K)) < (4 / 3 : K) ^ lllFuel n B := by
  set N := n * (n - 1) with hN
  set L := Nat.log 2 B + 1 with hL
  have hBK : (1 : K) ≤ (B : K) := by exact_mod_cast hB1
  have hdotK : ∀ i, (toK z : Fin n → Fin m → K) i ⬝ᵥ toK z i ≤ (B : K) := by
    intro i
    rw [toK_apply, vecK_dot]
    exact_mod_cast hB i
  have hP := potential_le (toK z : Fin n → Fin m → K) hBK hdotK
  have hP0 : 0 ≤ potential (toK z : Fin n → Fin m → K) :=
    Finset.prod_nonneg fun l _ => gsDet_nonneg _ l
  -- `D² ≤ B^N`
  have hP2 : potential (toK z : Fin n → Fin m → K) ^ 2 ≤ (B : K) ^ N := by
    have h1 : potential (toK z : Fin n → Fin m → K) ^ 2 ≤ ((B : K) ^ (n * (n - 1) / 2)) ^ 2 :=
      pow_le_pow_left₀ hP0 hP 2
    rw [← pow_mul] at h1
    obtain ⟨k, hk⟩ := Nat.even_mul_pred_self n
    rwa [show n * (n - 1) / 2 * 2 = n * (n - 1) by omega] at h1
  -- `B < 2^L`
  have hBL : (B : K) ^ N ≤ (2 : K) ^ (L * N) := by
    have hB2 : (B : K) ≤ (2 : K) ^ L := by
      have : B < 2 ^ L := Nat.lt_pow_succ_log_self (by norm_num) B
      exact_mod_cast this.le
    calc (B : K) ^ N ≤ ((2 : K) ^ L) ^ N := pow_le_pow_left₀ (Nat.cast_nonneg _) hB2 N
      _ = (2 : K) ^ (L * N) := by rw [← pow_mul]
  have h2L : (2 : K) ^ (L * N) ≤ (4 / 3) ^ (3 * (L * N)) := two_pow_le_four_thirds_pow _
  have hfuel : lllFuel n B = (n - 1) + 1 + 3 * (L * N) := by
    simp only [lllFuel, hN, hL]
    have : 3 * (n * (n - 1)) * (Nat.log 2 B + 1) = 3 * ((Nat.log 2 B + 1) * (n * (n - 1))) := by ring
    omega
  unfold weight
  simp only [initState]
  rw [hfuel, pow_add, pow_add, show n + 1 - 2 = n - 1 by omega]
  have h43 : (0 : K) < (4 / 3) ^ (n - 1) := by positivity
  have hchain : potential (toK z : Fin n → Fin m → K) ^ 2 ≤ (4 / 3) ^ (3 * (L * N)) :=
    le_trans hP2 (le_trans hBL h2L)
  have hpos3 : (0 : K) < (4 / 3) ^ (3 * (L * N)) := by positivity
  calc potential (toK z : Fin n → Fin m → K) ^ 2 * (4 / 3) ^ (n - 1)
      ≤ (4 / 3) ^ (3 * (L * N)) * (4 / 3) ^ (n - 1) := mul_le_mul_of_nonneg_right hchain h43.le
    _ < (4 / 3) ^ (n - 1) * (4 / 3) ^ 1 * (4 / 3) ^ (3 * (L * N)) := by
        rw [pow_one]
        nlinarith

end Common

section Algorithm

variable {K : Type*} [Field K] [LinearOrder K] [FloorRing K] {n m : ℕ}

/-- **The step `(*)` of [LLL82, Fig. 1]**: if `|μ_kl| > 1/2`, replace `b_k` by `b_k − r b_l` with `r`
the integer nearest to `μ_kl`. -/
def redStep (b : Fin n → Fin m → K) (k l : Fin n) : Fin n → Fin m → K :=
  if 1 / 2 < |mu b k l| then sizeRed b k l (round (mu b k l) : K) else b

/-- The integer `r` used by `(*)` (`0` if no reduction takes place). -/
def redCoeff (b : Fin n → Fin m → K) (k l : Fin n) : ℤ :=
  if 1 / 2 < |mu b k l| then round (mu b k l) else 0

/-- **"perform `(*)` for `l = k − 2, k − 3, …, 1`"** ([LLL82, Fig. 1]; 0-indexed: for
`l = k − 2, …, 0` where `k` is the 0-indexed current vector): the basis after the first `t` steps. -/
def redLoop (b : Fin n → Fin m → K) (k : Fin n) : ℕ → Fin n → Fin m → K
  | 0 => b
  | t + 1 =>
    if h : t + 2 ≤ k.val then redStep (redLoop b k t) k ⟨k.val - 2 - t, by omega⟩
    else redLoop b k t

/-- One pass through "(1)" of [LLL82, Fig. 1] at the subscript `k` (`p = k − 2` and `κ = k − 1` are the
0-indexed positions of LLL82's `b_{k−1}` and `b_k`). -/
def stepAt (b : Fin n → Fin m → K) (k : ℕ) (p κ : Fin n) : State n m K :=
  if gsNormSq (redStep b κ p) κ < (3 / 4 - mu (redStep b κ p) κ p ^ 2) * gsNormSq (redStep b κ p) p
  then ⟨if 2 < k then k - 1 else k, exch (redStep b κ p) p κ⟩
  else ⟨k + 1, redLoop (redStep b κ p) κ (k - 2)⟩

/-- **One pass of the algorithm** ([LLL82, (1.15)–(1.21), Fig. 1]); the identity unless
`2 ≤ k ≤ n`. -/
def step (s : State n m K) : State n m K :=
  if h : 2 ≤ s.k ∧ s.k ≤ n then stepAt s.b s.k ⟨s.k - 2, by omega⟩ ⟨s.k - 1, by omega⟩ else s

/-- **The algorithm with fuel**: at most `F` passes, stopping as soon as `k > n` ("If `k = n + 1` then
the basis is reduced, and the algorithm terminates"). -/
def run : ℕ → State n m K → State n m K
  | 0, s => s
  | F + 1, s => if s.k ≤ n then run F (step s) else s

theorem step_of {s : State n m K} (h : 2 ≤ s.k ∧ s.k ≤ n) :
    step s = stepAt s.b s.k ⟨s.k - 2, by omega⟩ ⟨s.k - 1, by omega⟩ := by
  unfold step
  rw [dite_eq_left_of_eq_true (eq_true h)]

theorem step_of_not {s : State n m K} (h : ¬(2 ≤ s.k ∧ s.k ≤ n)) : step s = s := by
  unfold step
  rw [dite_eq_right_of_eq_false (eq_false h)]

theorem run_succ_of_le (F : ℕ) {s : State n m K} (h : s.k ≤ n) : run (F + 1) s = run F (step s) := by
  simp [run, h]

theorem run_succ_of_gt (F : ℕ) {s : State n m K} (h : n < s.k) : run (F + 1) s = s := by
  simp [run, Nat.not_le.2 h]

/-- Once stopped, the run stays put. -/
theorem run_of_gt (F : ℕ) {s : State n m K} (h : n < s.k) : run F s = s := by
  cases F with
  | zero => rfl
  | succ F => exact run_succ_of_gt F h

/-- More fuel does not change a run that has stopped. -/
theorem run_add_of_done : ∀ (F G : ℕ) (s : State n m K), n < (run F s).k → run (F + G) s = run F s
  | 0, G, s, h => by
    have h' : n < s.k := h
    show run (0 + G) s = s
    rw [Nat.zero_add]
    exact run_of_gt G h'
  | F + 1, G, s, h => by
    by_cases hs : s.k ≤ n
    · rw [show F + 1 + G = (F + G) + 1 by omega, run_succ_of_le _ hs, run_succ_of_le _ hs]
      rw [run_succ_of_le _ hs] at h
      exact run_add_of_done F G (step s) h
    · rw [not_le] at hs
      rw [show F + 1 + G = (F + G) + 1 by omega, run_succ_of_gt _ hs, run_succ_of_gt _ hs]

/-! ### The step `(*)` -/

theorem redStep_eq (b : Fin n → Fin m → K) (k l : Fin n) :
    redStep b k l = sizeRed b k l (redCoeff b k l : K) := by
  unfold redStep redCoeff
  split_ifs
  · rfl
  · ext i c
    simp [sizeRed]

theorem redLoop_succ_of_le (b : Fin n → Fin m → K) (k : Fin n) {t : ℕ} (h : t + 2 ≤ k.val) :
    redLoop b k (t + 1) = redStep (redLoop b k t) k ⟨k.val - 2 - t, by omega⟩ := by
  simp [redLoop, h]

theorem redLoop_succ_of_gt (b : Fin n → Fin m → K) (k : Fin n) {t : ℕ} (h : ¬ t + 2 ≤ k.val) :
    redLoop b k (t + 1) = redLoop b k t := by
  simp [redLoop, h]

variable [IsStrictOrderedRing K]

theorem gso_redStep (b : Fin n → Fin m → K) {k l : Fin n} (hlk : l < k) :
    gso (redStep b k l) = gso b := by
  funext i
  rw [redStep_eq]
  exact gso_sizeRed b _ hlk i

theorem gsNormSq_redStep (b : Fin n → Fin m → K) {k l : Fin n} (hlk : l < k) :
    gsNormSq (redStep b k l) = gsNormSq b := by
  funext i
  unfold gsNormSq
  rw [gso_redStep b hlk]

theorem gsDet_redStep (b : Fin n → Fin m → K) {k l : Fin n} (hlk : l < k) :
    gsDet (redStep b k l) = gsDet b := by
  funext t
  exact gsDet_congr fun j _ => by rw [gsNormSq_redStep b hlk]

theorem mu_redStep_of_ne (b : Fin n → Fin m → K) {k l : Fin n} (hlk : l < k) {i : Fin n}
    (hi : i ≠ k) (j : Fin n) : mu (redStep b k l) i j = mu b i j := by
  rw [redStep_eq]
  exact mu_sizeRed_of_ne b _ hlk hi j

theorem mu_redStep_self (b : Fin n → Fin m → K) {k l : Fin n} (hlk : l < k) (j : Fin n) :
    mu (redStep b k l) k j = mu b k j - (redCoeff b k l : K) * mu b l j := by
  rw [redStep_eq]
  exact mu_sizeRed_self b _ hlk j

/-- `(*)` leaves `μ_kj` unchanged for `j > l`. -/
theorem mu_redStep_of_gt (b : Fin n → Fin m → K) {k l j : Fin n} (hlk : l < k) (hj : l < j) :
    mu (redStep b k l) k j = mu b k j := by
  rw [mu_redStep_self b hlk, mu_eq_zero_of_lt b hj, mul_zero, sub_zero]

/-- After `(*)`, `|μ_kl| ≤ 1/2`. -/
theorem abs_mu_redStep_self (b : Fin n → Fin m → K) {k l : Fin n} (hlk : l < k)
    (hl : 0 < gsNormSq b l) : |mu (redStep b k l) k l| ≤ 1 / 2 := by
  rw [mu_redStep_self b hlk, mu_self b (ne_of_gt hl), mul_one]
  unfold redCoeff
  split_ifs with h
  · exact abs_sub_round _
  · rw [Int.cast_zero, sub_zero]
    exact not_lt.1 h

omit [IsStrictOrderedRing K] in
theorem span_redStep (b : Fin n → Fin m → K) {k l : Fin n} (hlk : l < k) :
    Submodule.span ℤ (Set.range (redStep b k l)) = Submodule.span ℤ (Set.range b) := by
  rw [redStep_eq]
  exact span_sizeRed b (ne_of_lt hlk) _

/-! ### The loop of `(*)` steps -/

theorem gso_redLoop (b : Fin n → Fin m → K) (k : Fin n) (t : ℕ) : gso (redLoop b k t) = gso b := by
  induction t with
  | zero => rfl
  | succ t ih =>
    by_cases h : t + 2 ≤ k.val
    · rw [redLoop_succ_of_le b k h, gso_redStep _ (by rw [Fin.lt_def]; simp; omega), ih]
    · rw [redLoop_succ_of_gt b k h, ih]

theorem gsNormSq_redLoop (b : Fin n → Fin m → K) (k : Fin n) (t : ℕ) :
    gsNormSq (redLoop b k t) = gsNormSq b := by
  funext i
  unfold gsNormSq
  rw [gso_redLoop]

theorem gsDet_redLoop (b : Fin n → Fin m → K) (k : Fin n) (t : ℕ) :
    gsDet (redLoop b k t) = gsDet b := by
  funext l
  exact gsDet_congr fun j _ => by rw [gsNormSq_redLoop]

theorem mu_redLoop_of_ne (b : Fin n → Fin m → K) (k : Fin n) (t : ℕ) {i : Fin n} (hi : i ≠ k)
    (j : Fin n) : mu (redLoop b k t) i j = mu b i j := by
  induction t with
  | zero => rfl
  | succ t ih =>
    by_cases h : t + 2 ≤ k.val
    · rw [redLoop_succ_of_le b k h, mu_redStep_of_ne _ (by rw [Fin.lt_def]; simp; omega) hi, ih]
    · rw [redLoop_succ_of_gt b k h, ih]

omit [IsStrictOrderedRing K] in
theorem span_redLoop (b : Fin n → Fin m → K) (k : Fin n) (t : ℕ) :
    Submodule.span ℤ (Set.range (redLoop b k t)) = Submodule.span ℤ (Set.range b) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    by_cases h : t + 2 ≤ k.val
    · rw [redLoop_succ_of_le b k h, span_redStep _ (by rw [Fin.lt_def]; simp; omega), ih]
    · rw [redLoop_succ_of_gt b k h, ih]

/-- The loop does not change `μ_{k,k−1}` (all its steps are at `l ≤ k − 2`). -/
theorem mu_redLoop_last (b : Fin n → Fin m → K) (k p : Fin n) (hpk : p.val + 1 = k.val) (t : ℕ) :
    mu (redLoop b k t) k p = mu b k p := by
  induction t with
  | zero => rfl
  | succ t ih =>
    by_cases h : t + 2 ≤ k.val
    · rw [redLoop_succ_of_le b k h, mu_redStep_of_gt _ (by rw [Fin.lt_def]; simp; omega)
        (by rw [Fin.lt_def]; simp; omega), ih]
    · rw [redLoop_succ_of_gt b k h, ih]

/-- **(1.21)** After `t` steps of the loop, `|μ_kj| ≤ 1/2` for `k − 1 − t ≤ j < k` (given
`|μ_{k,k−1}| ≤ 1/2` at the start); after `k − 1` steps for all `j < k`. -/
theorem abs_mu_redLoop (b : Fin n → Fin m → K) (k : Fin n) (hpos : ∀ i, 0 < gsNormSq b i)
    (h0 : ∀ j : Fin n, j.val + 1 = k.val → |mu b k j| ≤ 1 / 2) :
    ∀ (t : ℕ) (j : Fin n), j < k → k.val ≤ j.val + 1 + t → |mu (redLoop b k t) k j| ≤ 1 / 2 := by
  intro t
  induction t with
  | zero =>
    intro j hj hjt
    rw [Fin.lt_def] at hj
    exact h0 j (by omega)
  | succ t ih =>
    intro j hj hjt
    by_cases h : t + 2 ≤ k.val
    · rw [redLoop_succ_of_le b k h]
      have hlk : (⟨k.val - 2 - t, by omega⟩ : Fin n) < k := by rw [Fin.lt_def]; simp; omega
      rw [Fin.lt_def] at hj
      by_cases hjl : j.val = k.val - 2 - t
      · have hjeq : j = ⟨k.val - 2 - t, by omega⟩ := Fin.ext hjl
        rw [hjeq]
        refine abs_mu_redStep_self _ hlk ?_
        rw [gsNormSq_redLoop]
        exact hpos _
      · rw [mu_redStep_of_gt _ hlk (by rw [Fin.lt_def]; simp; omega)]
        exact ih j (by rw [Fin.lt_def]; exact hj) (by omega)
    · rw [redLoop_succ_of_gt b k h]
      exact ih j hj (by rw [Fin.lt_def] at hj; omega)

/-! ### Integrality -/

omit [IsStrictOrderedRing K] in
theorem redStep_toK (z : Fin n → Fin m → ℤ) (k l : Fin n) :
    ∃ z' : Fin n → Fin m → ℤ, redStep (toK z : Fin n → Fin m → K) k l = toK z' := by
  rw [redStep_eq, sizeRed_toK]
  exact ⟨_, rfl⟩

omit [IsStrictOrderedRing K] in
theorem redLoop_toK (z : Fin n → Fin m → ℤ) (k : Fin n) (t : ℕ) :
    ∃ z' : Fin n → Fin m → ℤ, redLoop (toK z : Fin n → Fin m → K) k t = toK z' := by
  induction t with
  | zero => exact ⟨z, rfl⟩
  | succ t ih =>
    obtain ⟨z1, hz1⟩ := ih
    by_cases h : t + 2 ≤ k.val
    · rw [redLoop_succ_of_le _ k h, hz1]
      exact redStep_toK z1 k _
    · rw [redLoop_succ_of_gt _ k h, hz1]
      exact ⟨z1, rfl⟩

omit [IsStrictOrderedRing K] in
theorem isIntFam_step {s : State n m K} (h : IsIntFam s.b) : IsIntFam (step s).b := by
  obtain ⟨z, hz⟩ := h
  by_cases hk : 2 ≤ s.k ∧ s.k ≤ n
  · rw [step_of hk]
    set κ : Fin n := ⟨s.k - 1, by omega⟩ with hκ
    set p : Fin n := ⟨s.k - 2, by omega⟩ with hp
    obtain ⟨z1, hz1⟩ := redStep_toK (K := K) z κ p
    rw [← hz] at hz1
    unfold stepAt
    by_cases hlov : gsNormSq (redStep s.b κ p) κ <
        (3 / 4 - mu (redStep s.b κ p) κ p ^ 2) * gsNormSq (redStep s.b κ p) p
    · rw [ite_eq_left hlov]
      refine ⟨z1 ∘ Equiv.swap p κ, ?_⟩
      dsimp only
      rw [hz1]
      rfl
    · rw [ite_eq_right hlov]
      dsimp only
      rw [hz1]
      exact redLoop_toK (K := K) z1 _ _
  · rw [step_of_not hk]
    exact ⟨z, hz⟩

/-! ### The invariant is preserved -/

/-- **The invariant is preserved by every pass** ([LLL82]: "we are in the situation described by
(1.16) and (1.17), and we proceed with the algorithm from there"). -/
theorem inv_step {b0 : Fin n → Fin m → K} {s : State n m K} (hs : AlgInv b0 s) : AlgInv b0 (step s) := by
  by_cases hk : 2 ≤ s.k ∧ s.k ≤ n
  swap
  · rw [step_of_not hk]
    exact hs
  rw [step_of hk]
  set p : Fin n := ⟨s.k - 2, by omega⟩ with hp
  set κ : Fin n := ⟨s.k - 1, by omega⟩ with hκ
  have hpk : p.val + 1 = κ.val := by simp [p, κ]; omega
  have hpκ : p < κ := lt_of_succ_eq hpk
  set b1 := redStep s.b κ p with hb1
  have hB1 : gsNormSq b1 = gsNormSq s.b := gsNormSq_redStep s.b hpκ
  have hpos1 : ∀ i, 0 < gsNormSq b1 i := by rw [hB1]; exact hs.pos
  have hspan1 : Submodule.span ℤ (Set.range b1) = Submodule.span ℤ (Set.range b0) := by
    rw [hb1, span_redStep s.b hpκ, hs.span_eq]
  -- rows before `κ` are unchanged by `(*)` in row `κ`
  have hrow : ∀ i j : Fin n, i ≠ κ → mu b1 i j = mu s.b i j := fun i j hi =>
    mu_redStep_of_ne s.b hpκ hi j
  unfold stepAt
  by_cases hlov : gsNormSq b1 κ < (3 / 4 - mu b1 κ p ^ 2) * gsNormSq b1 p
  · -- case 1: the exchange
    rw [ite_eq_left hlov]
    refine ⟨?_, ?_, pos_exch hpk hpos1, ?_⟩
    · show 2 ≤ (if 2 < s.k then s.k - 1 else s.k)
      split_ifs <;> omega
    · show Submodule.span ℤ (Set.range (exch b1 p κ)) = _
      rw [span_exch, hspan1]
    · show PrefixReduced (exch b1 p κ) (if 2 < s.k then s.k - 1 else s.k)
      refine ⟨fun i j hji hi => ?_, fun i j hij hi => ?_⟩
      · have hip : i < p := by
          rw [Fin.lt_def]; simp [p]; split_ifs at hi <;> omega
        rw [mu_exch_of_lt_row b1 hpk hip hji.le, hrow i j (ne_of_lt (lt_trans hip hpκ))]
        exact hs.red.1 i j hji (by rw [Fin.lt_def] at hip; simp [p] at hip; omega)
      · have hip : i < p := by
          rw [Fin.lt_def]; simp [p]; split_ifs at hi <;> omega
        have hjp : j < p := lt_trans (by rw [Fin.lt_def]; omega) hip
        rw [mu_exch_of_lt_row b1 hpk hip (by rw [Fin.le_def]; omega),
          hrow i j (ne_of_lt (lt_trans hip hpκ)),
          gsNormSq_exch_of_ne b1 hpk (ne_of_lt hip) (ne_of_lt (lt_trans hip hpκ)),
          gsNormSq_exch_of_ne b1 hpk (ne_of_lt hjp) (ne_of_lt (lt_trans hjp hpκ)), hB1]
        exact hs.red.2 i j hij (by rw [Fin.lt_def] at hip; simp [p] at hip; omega)
  · -- case 2: reduce the rest of row `κ` and advance
    rw [ite_eq_right hlov]
    set b2 := redLoop b1 κ (s.k - 2) with hb2
    have hB2 : gsNormSq b2 = gsNormSq s.b := by rw [hb2, gsNormSq_redLoop, hB1]
    refine ⟨by show 2 ≤ s.k + 1; omega, ?_, ?_, ?_⟩
    · show Submodule.span ℤ (Set.range b2) = _
      rw [hb2, span_redLoop, hspan1]
    · show ∀ i, 0 < gsNormSq b2 i
      rw [hB2]
      exact hs.pos
    · show PrefixReduced b2 (s.k + 1)
      have hrow2 : ∀ i j : Fin n, i ≠ κ → mu b2 i j = mu s.b i j := fun i j hi => by
        rw [hb2, mu_redLoop_of_ne b1 κ _ hi, hrow i j hi]
      refine ⟨fun i j hji hi => ?_, fun i j hij hi => ?_⟩
      · by_cases hiκ : i = κ
        · subst hiκ
          refine abs_mu_redLoop b1 κ hpos1 (fun j' hj' => ?_) (s.k - 2) j hji
            (by rw [Fin.lt_def] at hji; simp [κ] at hji ⊢; omega)
          have : j' = p := Fin.ext (by simp [p, κ] at hj' ⊢; omega)
          subst this
          exact abs_mu_redStep_self s.b hpκ (hs.pos _)
        · rw [hrow2 i j hiκ]
          refine hs.red.1 i j hji ?_
          have : i.val ≠ κ.val := fun e => hiκ (Fin.ext e)
          simp [κ] at this
          omega
      · by_cases hiκ : i = κ
        · subst hiκ
          have hjp : j = p := Fin.ext (by simp [p, κ] at hij ⊢; omega)
          subst hjp
          rw [hb2, mu_redLoop_last b1 _ _ hpk, gsNormSq_redLoop]
          exact not_lt.1 hlov
        · rw [hrow2 i j hiκ, hB2]
          refine hs.red.2 i j hij ?_
          have : i.val ≠ κ.val := fun e => hiκ (Fin.ext e)
          simp [κ] at this
          omega

theorem inv_run {b0 : Fin n → Fin m → K} : ∀ (F : ℕ) {s : State n m K}, AlgInv b0 s → AlgInv b0 (run F s)
  | 0, _, hs => hs
  | F + 1, s, hs => by
    by_cases h : s.k ≤ n
    · rw [run_succ_of_le F h]
      exact inv_run F (inv_step hs)
    · rw [run_succ_of_gt F (Nat.lt_of_not_le h)]
      exact hs

omit [IsStrictOrderedRing K] in
theorem isIntFam_run : ∀ (F : ℕ) {s : State n m K}, IsIntFam s.b → IsIntFam (run F s).b
  | 0, _, hs => hs
  | F + 1, s, hs => by
    by_cases h : s.k ≤ n
    · rw [run_succ_of_le F h]
      exact isIntFam_run F (isIntFam_step hs)
    · rw [run_succ_of_gt F (Nat.lt_of_not_le h)]
      exact hs

/-- **Correctness.** If the run from a linearly independent `b0` has stopped (`k > n`), its basis is
reduced ((1.4)–(1.5)), spans the same lattice as `b0`, and is linearly independent. -/
theorem run_correct {b0 : Fin n → Fin m → K} (hb0 : LinearIndependent K b0) (F : ℕ)
    (hdone : n < (run F (initState b0)).k) :
    IsLLLReduced (run F (initState b0)).b ∧
      Submodule.span ℤ (Set.range (run F (initState b0)).b) = Submodule.span ℤ (Set.range b0) ∧
      LinearIndependent K (run F (initState b0)).b := by
  have hinv := inv_run F (inv_init hb0)
  refine ⟨isReduced_of_prefixReduced hinv.red hdone, hinv.span_eq, ?_⟩
  exact linearIndependent_of_gso_ne_zero fun i h =>
    absurd ((gso_eq_zero_iff _ i).1 h) (ne_of_gt (hinv.pos i))

/-! ### Termination ((1.23)) -/

theorem potential_redStep (b : Fin n → Fin m → K) {k l : Fin n} (hlk : l < k) :
    potential (redStep b k l) = potential b := by
  unfold potential
  rw [gsDet_redStep b hlk]

theorem potential_redLoop (b : Fin n → Fin m → K) (k : Fin n) (t : ℕ) :
    potential (redLoop b k t) = potential b := by
  unfold potential
  rw [gsDet_redLoop]

/-- **Every pass multiplies the weight by at most `3/4`** (case 1 reduces `D` by a factor `< 3/4` and
lowers `k` by at most one; case 2 raises `k` by one). -/
theorem weight_step {b0 : Fin n → Fin m → K} {s : State n m K} (hs : AlgInv b0 s)
    (hk : 2 ≤ s.k ∧ s.k ≤ n) : weight (step s) ≤ 3 / 4 * weight s := by
  rw [step_of hk]
  set p : Fin n := ⟨s.k - 2, by omega⟩ with hp
  set κ : Fin n := ⟨s.k - 1, by omega⟩ with hκ
  have hpk : p.val + 1 = κ.val := by simp [p, κ]; omega
  have hpκ : p < κ := lt_of_succ_eq hpk
  set b1 := redStep s.b κ p with hb1
  have hB1 : gsNormSq b1 = gsNormSq s.b := gsNormSq_redStep s.b hpκ
  have hpos1 : ∀ i, 0 < gsNormSq b1 i := by rw [hB1]; exact hs.pos
  have hP1 : potential b1 = potential s.b := potential_redStep s.b hpκ
  have hP0 : 0 < potential s.b := potential_pos hs.pos
  unfold stepAt
  by_cases hlov : gsNormSq b1 κ < (3 / 4 - mu b1 κ p ^ 2) * gsNormSq b1 p
  · -- case 1
    rw [ite_eq_left hlov]
    unfold weight
    dsimp only
    have hC : 0 < gsNormSq b1 κ + mu b1 κ p ^ 2 * gsNormSq b1 p := by
      have := hpos1 κ
      have := hpos1 p
      positivity
    have hex := potential_exch b1 hpk (ne_of_gt hC)
    rw [hP1] at hex
    have hlt : gsNormSq b1 κ + mu b1 κ p ^ 2 * gsNormSq b1 p < 3 / 4 * gsNormSq b1 p := by linarith
    have hBp := hpos1 p
    -- `D' < (3/4) D`
    have hD : potential (exch b1 p κ) < 3 / 4 * potential s.b := by
      have h1 : potential (exch b1 p κ) * gsNormSq b1 p < 3 / 4 * potential s.b * gsNormSq b1 p := by
        rw [hex]
        nlinarith
      exact lt_of_mul_lt_mul_right h1 hBp.le
    have hD0 : 0 ≤ potential (exch b1 p κ) := le_of_lt (potential_pos (pos_exch hpk hpos1))
    have hD2 : potential (exch b1 p κ) ^ 2 ≤ 9 / 16 * potential s.b ^ 2 := by nlinarith
    have he : (4 / 3 : K) ^ (n + 1 - (if 2 < s.k then s.k - 1 else s.k)) ≤
        4 / 3 * (4 / 3) ^ (n + 1 - s.k) := by
      split_ifs with h2
      · rw [show n + 1 - (s.k - 1) = (n + 1 - s.k) + 1 by omega, pow_succ]
        linarith [pow_pos (by norm_num : (0 : K) < 4 / 3) (n + 1 - s.k)]
      · have := pow_pos (by norm_num : (0 : K) < 4 / 3) (n + 1 - s.k)
        linarith
    have hpow0 : 0 ≤ (4 / 3 : K) ^ (n + 1 - (if 2 < s.k then s.k - 1 else s.k)) := by positivity
    calc potential (exch b1 p κ) ^ 2 * (4 / 3) ^ (n + 1 - (if 2 < s.k then s.k - 1 else s.k))
        ≤ 9 / 16 * potential s.b ^ 2 * (4 / 3 * (4 / 3) ^ (n + 1 - s.k)) :=
          mul_le_mul hD2 he hpow0 (by positivity)
      _ = 3 / 4 * (potential s.b ^ 2 * (4 / 3) ^ (n + 1 - s.k)) := by ring
  · -- case 2
    rw [ite_eq_right hlov]
    unfold weight
    dsimp only
    rw [potential_redLoop, hP1, show n + 1 - s.k = (n + 1 - (s.k + 1)) + 1 by omega, pow_succ]
    apply le_of_eq
    ring

/-- **Termination, sharp form.** For an integral run, if the run has not stopped after `F` passes, then
`(4/3)^F` is at most the initial weight: the number of passes is at most `log_{4/3}` of
`D_0² (4/3)^{n−1}`, i.e. `n − 1 + 2 log_{4/3} D_0`. -/
theorem pow_le_weight_of_running {b0 : Fin n → Fin m → K} :
    ∀ (F : ℕ) (s : State n m K), AlgInv b0 s → IsIntFam s.b → (run F s).k ≤ n →
      (4 / 3 : K) ^ F ≤ weight s
  | 0, s, hs, hint, _ => by
    rw [pow_zero]
    exact one_le_weight hint hs.pos
  | F + 1, s, hs, hint, hrun => by
    by_cases h : s.k ≤ n
    · rw [run_succ_of_le F h] at hrun
      have ih := pow_le_weight_of_running F (step s) (inv_step hs) (isIntFam_step hint) hrun
      have hw := weight_step hs ⟨hs.two_le, h⟩
      rw [pow_succ]
      nlinarith
    · rw [run_succ_of_gt F (Nat.lt_of_not_le h)] at hrun
      exact absurd hrun h

/-- **Termination ([LLL82, (1.23), (1.26)]).** For a linearly independent integral basis with all
`|b_i|² ≤ B`, the run with `lllFuel n B` passes stops (`k = n + 1`). -/
theorem run_terminates (z : Fin n → Fin m → ℤ) (hz : LinearIndependent K (toK z : Fin n → Fin m → K))
    {B : ℕ} (hB1 : 1 ≤ B) (hB : ∀ i, z i ⬝ᵥ z i ≤ (B : ℤ)) :
    n < (run (lllFuel n B) (initState (toK z : Fin n → Fin m → K))).k := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    exact lt_of_lt_of_le (by norm_num) (inv_run _ (inv_init hz)).two_le
  by_contra h
  rw [not_lt] at h
  have h1 := pow_le_weight_of_running (lllFuel n B) _ (inv_init hz) ⟨z, rfl⟩ h
  have h2 := weight_init_lt (K := K) z hB1 hB hn
  exact absurd h1 (not_le.2 h2)

end Algorithm

end ShortestVectorLIP.LLL
