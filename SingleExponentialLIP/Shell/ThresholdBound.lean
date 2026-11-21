import Mathlib
import SingleExponentialLIP.Shell.Threshold
import SingleExponentialLIP.Geometry.SphericalCodes

/-!
# The lower bound (7) of Lemma 6

This module proves the lower bound in Eq. (7) of Lemma 6 (*Correlation quantile*) of the paper
*Lattice Isomorphism in Single-Exponential Time via the Geometry of Shortest Vectors*, with the
explicit constants `c = 1/64` and `D₀ = 2^192`. For a configuration `X` satisfying (5) whose span
has dimension at most `D ≥ 2^192`, in a window `h ≥ g(D)`,
`(1/64) √(h / (D log₂(2 + D/h))) < s_h(X)`.
The upper bound `s ≤ 1/2` of (7) is `threshold_le_half` (`SingleExponentialLIP.Shell.Threshold`).

The proof is the one of the paper. Write `L = log₂(2 + D/h)` and `u = (1/64) √(h/(DL))`.

* `h ≤ D log₂ 3`, since `2^h ≤ |X| ≤ 3^D` by the packing bound (`window_le_mul_logb_three`).
* `h ≥ (log₂ 2D)³` and `log₂ 2D ≥ 193` give `D^{-1/2} ≤ u`; `h ≤ D log₂ 3` and `L ≥ 1` give
  `u ≤ 1/4`. So the spherical code estimate `logb_card_le` applies at `u`.
* If `s ≤ u`, greedy deletion gives `m ≥ 2^{3h/4}` unit directions with pairwise inner products
  at most `u`, so `⌊3h/4⌋ ≤ log₂ m ≤ 96 (D u² log₂(2/u) + (log₂ 2D)²)`
  (`three_mul_window_div_four_le_of_threshold_le`). Here `D u² = h/(4096 L)` and
  `log₂(2/u) = 7 + (log₂(D/h) + log₂ L)/2 ≤ 7 + L`, so the first term is at most `3h/16`; and
  `(log₂ 2D)³ ≤ h` with `log₂ 2D ≥ 193` bounds the second by `96h/193`. As
  `3/16 + 96/193 < 3/4`, this contradicts `⌊3h/4⌋ ≥ (3h − 3)/4` (`threshold_bound_arith`).

## Main results

* `SingleExponentialLIP.window_le_mul_logb_three`: `h ≤ D log₂ 3`.
* `SingleExponentialLIP.threshold_lower_bound`: Eq. (7) of Lemma 6 with `c = 1/64`, `D₀ = 2^192`.
* `SingleExponentialLIP.inv_threshold_le`: the reciprocal form `1/s ≤ 64 √(D log₂(2 + D/h) / h)`
  used in Lemma 19.
-/

namespace SingleExponentialLIP

open scoped RealInnerProductSpace
open Submodule

/-! ### Elementary facts on `log₂` -/

/-- `log₂ (2^n) = n`. -/
private theorem logb_two_pow_nat (n : ℕ) : Real.logb 2 ((2 : ℝ) ^ n) = n := by
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]

/-- `log₂ x ≤ x` for `x ≥ 1`, from Bernoulli's inequality `1 + x ≤ 2^x`. -/
private theorem logb_two_le_self {x : ℝ} (hx : 1 ≤ x) : Real.logb 2 x ≤ x := by
  rw [Real.logb_le_iff_le_rpow (by norm_num) (by linarith)]
  have h := one_add_mul_self_le_rpow_one_add (s := 1) (by norm_num) hx
  rw [mul_one, one_add_one_eq_two] at h
  linarith

/-! ### The window is at most `D log₂ 3` -/

/-- In the window `h` of a configuration spanning at most `D` dimensions, `h ≤ D log₂ 3`. -/
theorem window_le_mul_logb_three {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Finset E} {ρ : ℝ} {D : ℕ} (h : IsShellConfig X ρ) (hX : 2 ≤ X.card)
    (hdim : Module.finrank ℝ (Submodule.span ℝ (X : Set E)) ≤ D) :
    (window X.card : ℝ) ≤ D * Real.logb 2 3 := by
  have h1 : 2 ^ window X.card ≤ X.card := (window_spec hX).1
  have h2 : X.card ≤ 3 ^ Module.finrank ℝ (Submodule.span ℝ (X : Set E)) :=
    card_le_three_pow_finrank_span X h.radius_pos h.norm_eq h.dist_ge
  have h3 : 3 ^ Module.finrank ℝ (Submodule.span ℝ (X : Set E)) ≤ 3 ^ D :=
    Nat.pow_le_pow_right (by norm_num) hdim
  have h4 : (2 : ℝ) ^ window X.card ≤ (3 : ℝ) ^ D := by
    exact_mod_cast h1.trans (h2.trans h3)
  have h5 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) h4
  rwa [logb_two_pow_nat, Real.logb_pow] at h5

/-! ### The spherical code step -/

/-- If the threshold is at most some `u` with `D^{-1/2} ≤ u ≤ 1/4`, greedy deletion and the
spherical code estimate `logb_card_le` give `⌊3h/4⌋ ≤ 96 (D u² log₂(2/u) + (log₂(2D))²)`
(proof of Lemma 6). -/
theorem three_mul_window_div_four_le_of_threshold_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [DecidableEq E] {X : Finset E} {ρ : ℝ} {D : ℕ}
    (h : IsShellConfig X ρ) (hX : 2 ≤ X.card)
    (hdim : Module.finrank ℝ (Submodule.span ℝ (X : Set E)) ≤ D)
    (hD : largeShellCutoff D ≤ window X.card) (hD1 : 1 ≤ D) {u : ℝ}
    (hu1 : 1 / Real.sqrt D ≤ u) (hu2 : u ≤ 1 / 4) (hsu : threshold X ρ ≤ u) :
    ((3 * window X.card / 4 : ℕ) : ℝ) ≤
      96 * (D * u ^ 2 * Real.logb 2 (2 / u) + Real.logb 2 (2 * D) ^ 2) := by
  obtain ⟨-, hBX⟩ := shellQuota_bounds hX hD
  obtain ⟨Y, hYX, hYcard, hYle⟩ :=
    exists_subset_two_pow_le_card_pairwise_le_quantile (corr_symm ρ) hX hBX
  have hρ := h.radius_pos
  have hmem : ∀ y ∈ Y, y ∈ span ℝ (X : Set E) :=
    fun y hy => subset_span (Finset.mem_coe.2 (hYX hy))
  -- the unit directions `y / ρ`, as vectors of the span of `X`
  let e := Y.equivFin.symm
  let v : Fin Y.card → span ℝ (X : Set E) :=
    fun i => (1 / ρ) • (⟨(e i : E), hmem _ (e i).2⟩ : span ℝ (X : Set E))
  have hv : ∀ i, ‖v i‖ = 1 := by
    intro i
    have hnorm : ‖(e i : E)‖ = ρ := h.norm_eq _ (hYX (e i).2)
    calc ‖v i‖ = |1 / ρ| * ‖(e i : E)‖ := by
          simp only [v, norm_smul, Real.norm_eq_abs]; rfl
      _ = 1 := by rw [hnorm, abs_of_pos (by positivity)]; field_simp
  have hle : ∀ i j, i ≠ j → ⟪v i, v j⟫ ≤ u := by
    intro i j hij
    have hne : (e i : E) ≠ e j := fun heq => hij (e.injective (Subtype.ext heq))
    have hc : corr ρ (e i : E) (e j) ≤ u := (hYle _ (e i).2 _ (e j).2 hne).trans hsu
    have heq : ⟪v i, v j⟫ = corr ρ (e i : E) (e j) := by
      simp only [v, Submodule.coe_inner, Submodule.coe_smul, real_inner_smul_left,
        real_inner_smul_right]
      rw [corr]
      field_simp
    rw [heq]
    exact hc
  have hm : 1 ≤ Y.card := Nat.one_le_two_pow.trans hYcard
  have hcode := logb_card_le hdim hD1 hm hu1 hu2 v hv hle
  have hlow : ((3 * window X.card / 4 : ℕ) : ℝ) ≤ Real.logb 2 Y.card := by
    have h2 : (2 : ℝ) ^ (3 * window X.card / 4) ≤ Y.card := by exact_mod_cast hYcard
    have h3 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) h2
    rwa [logb_two_pow_nat] at h3
  exact hlow.trans hcode

/-! ### The arithmetic of Eq. (7) -/

/-- The arithmetic in the proof of Eq. (7). Let `h > 0` and `D ≥ 2^192` with `h ≤ D log₂ 3` and
`(log₂(2D))³ ≤ h`, and put `L = log₂(2 + D/h)`, `u = (1/64) √(h/(DL))`. Then
`D^{-1/2} ≤ u ≤ 1/4` and `96 (D u² log₂(2/u) + (log₂(2D))²) < (3h − 3)/4`. -/
theorem threshold_bound_arith {H Dr L u : ℝ} (hH : 0 < H) (hDr : 2 ^ 192 ≤ Dr)
    (hHD : H ≤ Dr * Real.logb 2 3) (hcube : Real.logb 2 (2 * Dr) ^ 3 ≤ H)
    (hL : L = Real.logb 2 (2 + Dr / H)) (hu : u = 1 / 64 * Real.sqrt (H / (Dr * L))) :
    1 / Real.sqrt Dr ≤ u ∧ u ≤ 1 / 4 ∧
      96 * (Dr * u ^ 2 * Real.logb 2 (2 / u) + Real.logb 2 (2 * Dr) ^ 2) < (3 * H - 3) / 4 := by
  set Ld := Real.logb 2 (2 * Dr) with hLd_def
  have hDr0 : 0 < Dr := lt_of_lt_of_le (by norm_num) hDr
  -- `log₂(2D) ≥ 193`, hence `h ≥ 193² log₂(2D) ≥ 12`
  have hLd : 193 ≤ Ld := by
    have h1 : (2 : ℝ) ^ 193 ≤ 2 * Dr := by
      have : (2 : ℝ) ^ 193 = 2 * 2 ^ 192 := by norm_num
      linarith
    have h2 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) h1
    rw [logb_two_pow_nat] at h2
    exact_mod_cast h2
  have hLd2 : 193 * 193 ≤ Ld * Ld := mul_le_mul hLd hLd (by norm_num) (by linarith)
  have hLd3 : 193 * 193 * Ld ≤ Ld ^ 3 := by
    nlinarith [mul_le_mul_of_nonneg_left hLd2 (by linarith : (0 : ℝ) ≤ Ld)]
  have hH12 : 12 ≤ H := by nlinarith
  -- `1 ≤ L ≤ log₂(2D)`
  have hy : 0 < Dr / H := div_pos hDr0 hH
  have hL1 : 1 ≤ L := by
    have h1 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num)
      (show (2 : ℝ) ≤ 2 + Dr / H by linarith)
    rwa [Real.logb_self_eq_one (by norm_num), ← hL] at h1
  have hLLd : L ≤ Ld := by
    rw [hL, hLd_def]
    refine Real.logb_le_logb_of_le (by norm_num) (by linarith) ?_
    have : Dr / H ≤ Dr / 8 := by
      rw [div_le_div_iff₀ hH (by norm_num)]
      nlinarith
    linarith
  -- `u > 0` and `u² = h/(4096 D L)`
  have hL0 : 0 < L := by linarith
  have hw : 0 < H / (Dr * L) := div_pos hH (mul_pos hDr0 hL0)
  have hu0 : 0 < u := by
    rw [hu]
    exact mul_pos (by norm_num) (Real.sqrt_pos.2 hw)
  have husq : u ^ 2 = H / (Dr * L) / 4096 := by
    rw [hu, mul_pow, Real.sq_sqrt hw.le]
    ring
  have hDrL : 0 < Dr * L * 4096 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · -- `D^{-1/2} ≤ u`, since `h ≥ 4096 L`
    have h4096 : 4096 * L ≤ H := by nlinarith
    have hsq : (1 / Real.sqrt Dr) ^ 2 = 1 / Dr := by
      rw [div_pow, one_pow, Real.sq_sqrt hDr0.le]
    have hle : (1 / Real.sqrt Dr) ^ 2 ≤ u ^ 2 := by
      rw [hsq, husq, div_div, div_le_div_iff₀ hDr0 hDrL]
      nlinarith
    have hpos : 0 ≤ 1 / Real.sqrt Dr := by positivity
    nlinarith
  · -- `u ≤ 1/4`, since `h ≤ D log₂ 3 < 2D ≤ 2DL`
    have hlog3 : Real.logb 2 3 < 2 := by
      have h1 := Real.logb_lt_logb (b := 2) (by norm_num) (by norm_num : (0 : ℝ) < 3)
        (by norm_num : (3 : ℝ) < 2 ^ 2)
      rw [logb_two_pow_nat] at h1
      exact_mod_cast h1
    have h1 : Dr * Real.logb 2 3 < Dr * 2 := mul_lt_mul_of_pos_left hlog3 hDr0
    have h2 : Dr * 1 ≤ Dr * L := mul_le_mul_of_nonneg_left hL1 hDr0.le
    have hle : u ^ 2 ≤ 1 / 16 := by
      rw [husq, div_div, div_le_div_iff₀ hDrL (by norm_num)]
      nlinarith
    nlinarith
  · -- the main inequality: the first term is at most `h/512`, the second at most `h/193`
    have h2u : Real.logb 2 (2 / u) ≤ 7 + L := by
      have hsq2 : (2 / u) ^ 2 = 2 ^ 14 * ((Dr / H) * L) := by
        rw [div_pow, husq]
        field_simp
        ring
      have e1 : Real.logb 2 ((2 / u) ^ 2) = 2 * Real.logb 2 (2 / u) := by
        rw [Real.logb_pow]
        norm_num
      have e2 : Real.logb 2 ((2 / u) ^ 2) = 14 + (Real.logb 2 (Dr / H) + Real.logb 2 L) := by
        rw [hsq2, Real.logb_mul (by positivity) (mul_pos hy hL0).ne', logb_two_pow_nat,
          Real.logb_mul hy.ne' hL0.ne']
        norm_num
      have hyL : Real.logb 2 (Dr / H) ≤ L := by
        rw [hL]
        exact Real.logb_le_logb_of_le (by norm_num) hy (by linarith)
      have hLL : Real.logb 2 L ≤ L := logb_two_le_self hL1
      linarith
    have hT1 : Dr * u ^ 2 * Real.logb 2 (2 / u) ≤ H / 512 := by
      have hA : Dr * u ^ 2 = H / (4096 * L) := by
        rw [husq]
        field_simp
      have hA0 : 0 ≤ H / (4096 * L) := by positivity
      rw [hA]
      calc H / (4096 * L) * Real.logb 2 (2 / u) ≤ H / (4096 * L) * (7 + L) :=
            mul_le_mul_of_nonneg_left h2u hA0
        _ ≤ H / 512 := by
            rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
            nlinarith
    have hT2 : 193 * Ld ^ 2 ≤ H := by
      nlinarith [mul_le_mul_of_nonneg_left hLd (sq_nonneg Ld)]
    linarith

/-! ### Eq. (7) and its reciprocal form -/

/-- **Lemma 6, Eq. (7)**, with `c = 1/64` and `D₀ = 2^192`. -/
theorem threshold_lower_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [DecidableEq E] {X : Finset E} {ρ : ℝ} {D : ℕ} (h : IsShellConfig X ρ) (hX : 2 ≤ X.card)
    (hdim : Module.finrank ℝ (Submodule.span ℝ (X : Set E)) ≤ D)
    (hD : largeShellCutoff D ≤ window X.card) (hD0 : 2 ^ 192 ≤ D) :
    (1 / 64) * Real.sqrt ((window X.card : ℝ) /
        (D * Real.logb 2 (2 + D / window X.card))) < threshold X ρ := by
  have h8 : 8 ≤ window X.card := (eight_le_largeShellCutoff D).trans hD
  have hH : (0 : ℝ) < window X.card := by exact_mod_cast (show 0 < window X.card by omega)
  have hD1 : 1 ≤ D := Nat.one_le_two_pow.trans hD0
  have hD1R : (1 : ℝ) ≤ D := by exact_mod_cast hD1
  have hDr : (2 : ℝ) ^ 192 ≤ D := by exact_mod_cast hD0
  -- `(log₂(2D))³ ≤ ⌈log₂(2D)⌉³ ≤ g(D) ≤ h`
  have hcube : Real.logb 2 (2 * D) ^ 3 ≤ window X.card := by
    have hk3 : Nat.clog 2 (2 * D) ^ 3 ≤ window X.card := (le_max_right _ _).trans hD
    have hk : 2 * D ≤ 2 ^ Nat.clog 2 (2 * D) := Nat.le_pow_clog (by norm_num) _
    have hkR : (2 : ℝ) * D ≤ 2 ^ Nat.clog 2 (2 * D) := by exact_mod_cast hk
    have hLd : Real.logb 2 (2 * D) ≤ Nat.clog 2 (2 * D) := by
      have := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by linarith) hkR
      rwa [logb_two_pow_nat] at this
    have hLd0 : 0 ≤ Real.logb 2 (2 * D) := Real.logb_nonneg (by norm_num) (by linarith)
    calc Real.logb 2 (2 * D) ^ 3 ≤ ((Nat.clog 2 (2 * D) : ℕ) : ℝ) ^ 3 :=
          pow_le_pow_left₀ hLd0 hLd 3
      _ ≤ window X.card := by exact_mod_cast hk3
  obtain ⟨hu1, hu2, hlt⟩ :=
    threshold_bound_arith hH hDr (window_le_mul_logb_three h hX hdim) hcube rfl rfl
  by_contra hcon
  have hcode := three_mul_window_div_four_le_of_threshold_le h hX hdim hD hD1 hu1 hu2
    (not_lt.1 hcon)
  obtain ⟨n, hn⟩ : ∃ n, 3 * window X.card / 4 = n := ⟨_, rfl⟩
  rw [hn] at hcode
  have hfloor : 3 * window X.card ≤ 4 * n + 3 := by omega
  have hfloorR : 3 * (window X.card : ℝ) ≤ 4 * (n : ℝ) + 3 := by exact_mod_cast hfloor
  linarith

/-- From `(1/64) √(h/(DL)) < s` with `h, D, L > 0`: `1/s ≤ 64 √(DL/h)`. -/
private theorem one_div_le_of_lt_mul_sqrt {s H Dr L : ℝ} (hH : 0 < H) (hDr : 0 < Dr)
    (hL : 0 < L) (hlt : 1 / 64 * Real.sqrt (H / (Dr * L)) < s) :
    1 / s ≤ 64 * Real.sqrt (Dr * L / H) := by
  have hH' : H ≠ 0 := hH.ne'
  have hDr' : Dr ≠ 0 := hDr.ne'
  have hL' : L ≠ 0 := hL.ne'
  have hw : 0 < H / (Dr * L) := div_pos hH (mul_pos hDr hL)
  have hu : 0 < 1 / 64 * Real.sqrt (H / (Dr * L)) := mul_pos (by norm_num) (Real.sqrt_pos.2 hw)
  have hprod : Real.sqrt (Dr * L / H) * Real.sqrt (H / (Dr * L)) = 1 := by
    rw [← Real.sqrt_mul (div_pos (mul_pos hDr hL) hH).le,
      show Dr * L / H * (H / (Dr * L)) = 1 by field_simp, Real.sqrt_one]
  calc 1 / s ≤ 1 / (1 / 64 * Real.sqrt (H / (Dr * L))) := one_div_le_one_div_of_le hu hlt.le
    _ = 64 * Real.sqrt (Dr * L / H) := by
        rw [div_eq_iff hu.ne']
        linear_combination -hprod

/-- Reciprocal form used in Lemma 19: `1/s ≤ M_h = 64 √(D log₂(2 + D/h) / h)`. -/
theorem inv_threshold_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [DecidableEq E] {X : Finset E} {ρ : ℝ} {D : ℕ} (h : IsShellConfig X ρ) (hX : 2 ≤ X.card)
    (hdim : Module.finrank ℝ (Submodule.span ℝ (X : Set E)) ≤ D)
    (hD : largeShellCutoff D ≤ window X.card) (hD0 : 2 ^ 192 ≤ D) :
    1 / threshold X ρ ≤
      64 * Real.sqrt (D * Real.logb 2 (2 + D / window X.card) / window X.card) := by
  have h8 : 8 ≤ window X.card := (eight_le_largeShellCutoff D).trans hD
  have hH : (0 : ℝ) < window X.card := by exact_mod_cast (show 0 < window X.card by omega)
  have hDr : (0 : ℝ) < D := by
    have : 0 < D := lt_of_lt_of_le (by positivity) hD0
    exact_mod_cast this
  have hL : 0 < Real.logb 2 (2 + D / window X.card) := by
    refine Real.logb_pos (by norm_num) ?_
    have : (0 : ℝ) < D / window X.card := div_pos hDr hH
    linarith
  exact one_div_le_of_lt_mul_sqrt hH hDr hL (threshold_lower_bound h hX hdim hD hD0)

end SingleExponentialLIP
