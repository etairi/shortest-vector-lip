import SingleExponentialLIP.Shell.Quantile
import SingleExponentialLIP.Geometry.Packing
import SingleExponentialLIP.Geometry.Centering

/-!
# The correlation threshold of a shell (Lemma 6)

This module instantiates the abstract quantile of `SingleExponentialLIP.Shell.Quantile` with the
normalized correlation `t(x, y) = ⟨x, y⟩ / ρ²` of a configuration satisfying (5) of §3, and proves
the parts of Lemma 6 (Correlation quantile) that do not use the spherical-code estimate:

* every eligible pivot has `B + 1 ≤ 3^{dim U_z}`, i.e. `dim U_z ≥ log₃ B`
  (`succ_neighborQuota_le_three_pow_finrank`);
* the quantile is positive in every large window, for every block parameter `D`
  (`quantile_pos`), and at most `1/2` (`quantile_le_half`);
* recentering a subset `F` changes correlations by `t ↦ (t − v)/(1 − v)`, `v = ‖o_F‖²/ρ²`
  (`corr_centered`), so the threshold of `F − o_F` is at most that of `X` in the same window
  (`quantile_centered_le`);
* on an exact level `F = {x ≠ z : t(z, x) = a}` with `a ≥ s`, Eq. (8) `s' ≤ s/(1+s)` holds
  (`quantile_centered_level_le`), and hence Eq. (9) `1/s' − 1/s ≥ 1`
  (`one_le_inv_quantile_centered_level_sub`).

The lower bound (7), which uses the spherical-code estimate, is proved separately.

## Main definitions

* `SingleExponentialLIP.corr`: the normalized correlation `t(x, y)`.
* `SingleExponentialLIP.IsShellConfig`: points on the sphere of radius `ρ` about the origin,
  pairwise at distance at least `ρ` (the metric part of (5)).
* `SingleExponentialLIP.shellQuota`, `SingleExponentialLIP.threshold`: `B` and `s_h(X)`.
* `SingleExponentialLIP.centeredRadius`: the radius `(ρ² − ‖o_F‖²)^{1/2}` of `F − o_F`.
-/

noncomputable section

namespace SingleExponentialLIP

open scoped RealInnerProductSpace
open Submodule

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The normalized correlation `t(x, y) = ⟨x, y⟩ / ρ²` of §1.2 and §3.1. -/
def corr (ρ : ℝ) (x y : E) : ℝ := ⟪x, y⟫ / ρ ^ 2

theorem corr_symm (ρ : ℝ) (x y : E) : corr ρ x y = corr ρ y x := by
  simp only [corr, real_inner_comm]

/-- The metric part of the hypotheses (5) of §3: points on the sphere of radius `ρ > 0` about the
origin, pairwise at distance at least `ρ`. A shortest shell satisfies it with `ρ = λ₁`, and so does
every centered subset with its own radius (`IsShellConfig.centered`). -/
structure IsShellConfig (X : Finset E) (ρ : ℝ) : Prop where
  radius_pos : 0 < ρ
  norm_eq : ∀ x ∈ X, ‖x‖ = ρ
  dist_ge : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → ρ ≤ ‖x - y‖

namespace IsShellConfig

variable {X : Finset E} {ρ : ℝ}

omit [InnerProductSpace ℝ E] in
theorem mono (h : IsShellConfig X ρ) {F : Finset E} (hF : F ⊆ X) : IsShellConfig F ρ :=
  ⟨h.radius_pos, fun x hx => h.norm_eq x (hF hx), fun x hx y hy => h.dist_ge x (hF hx) y (hF hy)⟩

/-- Distinct points have correlation at most `1/2` (§1.2). -/
theorem corr_le_half (h : IsShellConfig X ρ) {x y : E} (hx : x ∈ X) (hy : y ∈ X) (hxy : x ≠ y) :
    corr ρ x y ≤ 1 / 2 := by
  have hρ := h.radius_pos
  have hd := h.dist_ge x hx y hy hxy
  have hd2 : ρ ^ 2 ≤ ‖x - y‖ ^ 2 := pow_le_pow_left₀ hρ.le hd 2
  rw [norm_sub_sq_real, h.norm_eq x hx, h.norm_eq y hy] at hd2
  rw [corr, div_le_iff₀ (by positivity)]
  linarith

theorem corr_self (h : IsShellConfig X ρ) {x : E} (hx : x ∈ X) : corr ρ x x = 1 := by
  rw [corr, real_inner_self_eq_norm_sq, h.norm_eq x hx, div_self (pow_pos h.radius_pos 2).ne']

theorem corr_le_one (h : IsShellConfig X ρ) {x y : E} (hx : x ∈ X) (hy : y ∈ X) :
    corr ρ x y ≤ 1 := by
  by_cases hxy : x = y
  · rw [hxy, h.corr_self hy]
  · linarith [h.corr_le_half hx hy hxy]

end IsShellConfig

variable [DecidableEq E]

/-- The neighbor quota `B = 2^{h/4}` of a configuration, `h` its size window. -/
def shellQuota (X : Finset E) : ℕ := neighborQuota (window X.card)

/-- The threshold `s_h(X)` of Eq. (6) for the correlation `t` of radius `ρ`. -/
def threshold (X : Finset E) (ρ : ℝ) : ℝ := quantile X (corr ρ) (shellQuota X)

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [DecidableEq E] in
/-- In a large window the quota lies in `[2, |X| − 1]`. -/
theorem shellQuota_bounds {X : Finset E} {D : ℕ} (hX : 2 ≤ X.card)
    (hD : largeShellCutoff D ≤ window X.card) :
    1 ≤ shellQuota X ∧ shellQuota X < X.card := by
  have := neighborQuota_bounds hX hD
  exact ⟨by unfold shellQuota; omega, by unfold shellQuota; omega⟩

/-- The threshold is a correlation of two distinct points, so it is at most `1/2`. -/
theorem threshold_le_half {X : Finset E} {ρ : ℝ} {D : ℕ} (h : IsShellConfig X ρ)
    (hX : 2 ≤ X.card) (hD : largeShellCutoff D ≤ window X.card) : threshold X ρ ≤ 1 / 2 := by
  obtain ⟨hB, hBX⟩ := shellQuota_bounds hX hD
  obtain ⟨z, hz, x, hx, hzx, -⟩ := quantile_spec (c := corr ρ) hB hBX
  rw [threshold, ← hzx]
  exact h.corr_le_half hz (Finset.mem_of_mem_erase hx) (Finset.ne_of_mem_erase hx).symm

/-- The neighbors `N_z = {x ∈ X ∖ {z} : t(z, x) ≥ s}` of a pivot at threshold `s`. -/
def neighbors (X : Finset E) (ρ s : ℝ) (z : E) : Finset E :=
  (X.erase z).filter fun x => s ≤ corr ρ z x

theorem card_neighbors (X : Finset E) (ρ s : ℝ) (z : E) :
    (neighbors X ρ s z).card = neighborCount X (corr ρ) z s := rfl

/-- **Lemma 6, star dimension.** The star `{z} ∪ N_z` has `|N_z| + 1 ≤ 3^{dim U_z}` points, where
`U_z = ⟨{z} ∪ N_z⟩`. For an eligible pivot (`|N_z| ≥ B`) this is `dim U_z ≥ log₃ B`. -/
theorem card_neighbors_succ_le {X : Finset E} {ρ : ℝ} (h : IsShellConfig X ρ) (s : ℝ)
    {z : E} (hz : z ∈ X) :
    (neighbors X ρ s z).card + 1 ≤
      3 ^ Module.finrank ℝ (span ℝ ((insert z (neighbors X ρ s z) : Finset E) : Set E)) := by
  have hsub : insert z (neighbors X ρ s z) ⊆ X := by
    intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact hz
    · exact Finset.mem_of_mem_erase (Finset.mem_of_mem_filter _ hx)
  have hnot : z ∉ neighbors X ρ s z := fun hz' =>
    Finset.notMem_erase z X (Finset.mem_of_mem_filter _ hz')
  have hcard := card_le_three_pow_finrank_span (insert z (neighbors X ρ s z))
    h.radius_pos (fun x hx => h.norm_eq x (hsub hx))
    (fun x hx y hy hxy => h.dist_ge x (hsub hx) y (hsub hy) hxy)
  rw [Finset.card_insert_of_notMem hnot] at hcard
  exact hcard

theorem succ_neighborQuota_le_three_pow_finrank {X : Finset E} {ρ : ℝ} (h : IsShellConfig X ρ)
    {z : E} (hz : z ∈ X) (helig : shellQuota X ≤ neighborCount X (corr ρ) z (threshold X ρ)) :
    shellQuota X + 1 ≤
      3 ^ Module.finrank ℝ
        (span ℝ ((insert z (neighbors X ρ (threshold X ρ) z) : Finset E) : Set E)) :=
  le_trans (by rw [card_neighbors]; omega) (card_neighbors_succ_le h (threshold X ρ) hz)

/-- **Lemma 6, positivity.** In a window `h ≥ g(D)`, a configuration spanning at most `D`
dimensions has positive threshold, for every `D`. Otherwise greedy deletion would give at least
`|X|/B ≥ 2^{3h/4} > 2D` unit directions with pairwise nonpositive inner products. -/
theorem threshold_pos {X : Finset E} {ρ : ℝ} {D : ℕ} (h : IsShellConfig X ρ) (hX : 2 ≤ X.card)
    (hdim : Module.finrank ℝ (span ℝ (X : Set E)) ≤ D)
    (hD : largeShellCutoff D ≤ window X.card) : 0 < threshold X ρ := by
  obtain ⟨hB, hBX⟩ := shellQuota_bounds hX hD
  by_contra hs
  rw [not_lt] at hs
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
  have hneg : ∀ i j, i ≠ j → ⟪v i, v j⟫ ≤ 0 := by
    intro i j hij
    have hne : (e i : E) ≠ e j := fun heq => hij (e.injective (Subtype.ext heq))
    have hc : corr ρ (e i : E) (e j) ≤ 0 := (hYle _ (e i).2 _ (e j).2 hne).trans hs
    have h2 : ⟪(e i : E), (e j : E)⟫ ≤ 0 := by
      have heq : ⟪(e i : E), (e j : E)⟫ = corr ρ (e i : E) (e j) * ρ ^ 2 := by
        rw [corr]; field_simp
      rw [heq]
      exact mul_nonpos_of_nonpos_of_nonneg hc (sq_nonneg ρ)
    have hρ' : 0 ≤ 1 / ρ := by positivity
    simp only [v, Submodule.coe_inner, Submodule.coe_smul, real_inner_smul_left,
      real_inner_smul_right]
    exact mul_nonpos_of_nonneg_of_nonpos hρ' (mul_nonpos_of_nonneg_of_nonpos hρ' h2)
  have hobt : Y.card ≤ 2 * Module.finrank ℝ (span ℝ (X : Set E)) :=
    card_le_two_mul_finrank_of_inner_nonpos v hv hneg
  have h3 := two_mul_lt_of_largeShellCutoff_le hD
  have h4 : Y.card ≤ 2 * D := hobt.trans (by omega)
  omega

/-! ### Recentering a subset -/

/-- The radius `(ρ² − ‖o_F‖²)^{1/2}` of the centered set `F − o_F`. -/
def centeredRadius (F : Finset E) (ρ : ℝ) : ℝ := Real.sqrt (ρ ^ 2 - ‖center F‖ ^ 2)

omit [DecidableEq E] in
/-- In a configuration, a subset with two points has its center strictly inside the sphere. -/
theorem norm_center_lt {X : Finset E} {ρ : ℝ} (h : IsShellConfig X ρ) {F : Finset E}
    (hFX : F ⊆ X) (hF : 2 ≤ F.card) : ‖center F‖ < ρ := by
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.1 hF
  by_contra hle
  rw [not_lt] at hle
  have hn : ∀ p ∈ F, p = center F := by
    intro p hp
    have h1 := norm_sub_center_sq hp
    rw [h.norm_eq p (hFX hp)] at h1
    have hge : ρ ^ 2 ≤ ‖center F‖ ^ 2 := pow_le_pow_left₀ h.radius_pos.le hle 2
    have h0 : ‖p - center F‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖p - center F‖]
    exact sub_eq_zero.1 (norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h0))
  exact hxy ((hn x hx).trans (hn y hy).symm)

omit [DecidableEq E] in
theorem centeredRadius_pos {X : Finset E} {ρ : ℝ} (h : IsShellConfig X ρ) {F : Finset E}
    (hFX : F ⊆ X) (hF : 2 ≤ F.card) : 0 < centeredRadius F ρ := by
  have hlt := norm_center_lt h hFX hF
  apply Real.sqrt_pos.2
  nlinarith [norm_nonneg (center F)]

omit [DecidableEq E] in
theorem centeredRadius_sq {X : Finset E} {ρ : ℝ} (h : IsShellConfig X ρ) {F : Finset E}
    (hFX : F ⊆ X) (hF : 2 ≤ F.card) : centeredRadius F ρ ^ 2 = ρ ^ 2 - ‖center F‖ ^ 2 := by
  have hlt := norm_center_lt h hFX hF
  rw [centeredRadius, Real.sq_sqrt]
  nlinarith [norm_nonneg (center F)]

omit [DecidableEq E] in
theorem centeredRadius_le {X : Finset E} {ρ : ℝ} (h : IsShellConfig X ρ) {F : Finset E}
    (hFX : F ⊆ X) (hF : 2 ≤ F.card) : centeredRadius F ρ ≤ ρ := by
  have h1 := centeredRadius_sq h hFX hF
  have h2 := centeredRadius_pos h hFX hF
  nlinarith [norm_nonneg (center F), h.radius_pos]

omit [DecidableEq E] in
/-- A centered subset with at least two points is again a configuration, with the smaller
radius `(ρ² − ‖o_F‖²)^{1/2}`; separation is unchanged by the translation. -/
theorem IsShellConfig.centered {X : Finset E} {ρ : ℝ} (h : IsShellConfig X ρ) {F : Finset E}
    (hFX : F ⊆ X) (hF : 2 ≤ F.card) : IsShellConfig (centered F) (centeredRadius F ρ) := by
  refine ⟨centeredRadius_pos h hFX hF, fun y hy => ?_, fun y hy y' hy' hyy' => ?_⟩
  · have h1 := norm_sq_of_mem_centered (fun x hx => h.norm_eq x (hFX hx)) hy
    rw [← centeredRadius_sq h hFX hF] at h1
    exact (pow_left_inj₀ (norm_nonneg _) (centeredRadius_pos h hFX hF).le two_ne_zero).1 h1
  · have hx := mem_centered_iff.1 hy
    have hx' := mem_centered_iff.1 hy'
    have hne : y + center F ≠ y' + center F := fun heq => hyy' (add_right_cancel heq)
    rw [centered_sub F y y']
    exact (centeredRadius_le h hFX hF).trans (h.dist_ge _ (hFX hx) _ (hFX hx') hne)

omit [DecidableEq E] in
/-- **Recentering formula** (proof of Lemma 6): on `F − o_F` the correlation of radius
`(ρ² − ‖o_F‖²)^{1/2}` is `t ↦ (t − v)/(1 − v)` of the original one, `v = ‖o_F‖²/ρ²`. -/
theorem corr_centered {X : Finset E} {ρ : ℝ} (h : IsShellConfig X ρ) {F : Finset E}
    (hFX : F ⊆ X) (hF : 2 ≤ F.card) {x y : E} (hx : x ∈ F) (hy : y ∈ F) :
    corr (centeredRadius F ρ) (x - center F) (y - center F) =
      recenter (‖center F‖ ^ 2 / ρ ^ 2) (corr ρ x y) := by
  have hρ := h.radius_pos
  have hlt := norm_center_lt h hFX hF
  have hden : ρ ^ 2 - ‖center F‖ ^ 2 ≠ 0 := by nlinarith [norm_nonneg (center F)]
  rw [corr, centeredRadius_sq h hFX hF, inner_sub_center_sub_center hx hy, recenter, corr]
  field_simp

omit [DecidableEq E] in
theorem norm_center_sq_div_lt_one {X : Finset E} {ρ : ℝ} (h : IsShellConfig X ρ)
    {F : Finset E} (hFX : F ⊆ X) (hF : 2 ≤ F.card) : ‖center F‖ ^ 2 / ρ ^ 2 < 1 := by
  have hlt := norm_center_lt h hFX hF
  have hρ := h.radius_pos
  rw [div_lt_one (by positivity)]
  nlinarith [norm_nonneg (center F)]

/-- Relabeling the points along an injection does not change the quantile. -/
theorem quantile_map {α β : Type*} [DecidableEq α] [DecidableEq β] (f : α ↪ β) (X : Finset α)
    (c : β → β → ℝ) (B : ℕ) :
    quantile (X.map f) c B = quantile X (fun x y => c (f x) (f y)) B := by
  have hcount : ∀ z ∈ X, ∀ a, neighborCount (X.map f) c (f z) a =
      neighborCount X (fun x y => c (f x) (f y)) z a := by
    intro z _ a
    simp only [neighborCount]
    rw [← Finset.map_erase, Finset.filter_map, Finset.card_map]
    rfl
  unfold quantile
  congr 1
  ext a
  constructor
  · rintro ⟨z', hz', x', hx', rfl, hB⟩
    obtain ⟨z, hz, rfl⟩ := Finset.mem_map.1 hz'
    rw [← Finset.map_erase] at hx'
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.1 hx'
    exact ⟨z, hz, x, hx, rfl, (hcount z hz _) ▸ hB⟩
  · rintro ⟨z, hz, x, hx, rfl, hB⟩
    refine ⟨f z, Finset.mem_map_of_mem f hz, f x, ?_, rfl, (hcount z hz _).symm ▸ hB⟩
    rw [← Finset.map_erase]
    exact Finset.mem_map_of_mem f hx

/-- The threshold of the centered set, read on the original points. -/
theorem quantile_centered_eq {F : Finset E} (r : ℝ) (B : ℕ) :
    quantile (centered F) (corr r) B =
      quantile F (fun x y => corr r (x - center F) (y - center F)) B := by
  unfold centered
  rw [quantile_map]
  rfl

/-- **Lemma 6, subset monotonicity.** For a subset `F` in the same window as `X`, the threshold of
`F − o_F` is at most that of `X`. -/
theorem quantile_centered_le {X : Finset E} {ρ : ℝ} {D : ℕ} (h : IsShellConfig X ρ)
    (hX : 2 ≤ X.card) (hD : largeShellCutoff D ≤ window X.card) {F : Finset E} (hFX : F ⊆ X)
    (hF : 2 ≤ F.card) (hw : window F.card = window X.card) :
    quantile (centered F) (corr (centeredRadius F ρ)) (shellQuota X) ≤ threshold X ρ := by
  obtain ⟨hB, hBX⟩ := shellQuota_bounds hX hD
  have hBF : shellQuota X < F.card := by
    have := shellQuota_bounds hF (D := D) (hw ▸ hD)
    unfold shellQuota at this ⊢
    rw [hw] at this
    exact this.2
  have hv1 := norm_center_sq_div_lt_one h hFX hF
  rw [quantile_centered_eq]
  calc quantile F (fun x y => corr (centeredRadius F ρ) (x - center F) (y - center F))
        (shellQuota X)
      ≤ recenter (‖center F‖ ^ 2 / ρ ^ 2) (threshold X ρ) :=
        quantile_le_of_subset hB hBX hBF hFX (recenter_monotone hv1)
          (fun z hz x hx => corr_centered h hFX hF hz hx)
    _ ≤ threshold X ρ :=
        recenter_le_self (by positivity) hv1
          ((threshold_le_half h hX hD).trans (by norm_num))

/-- An exact level `{x ∈ X ∖ {z} : t(z, x) = a}`. -/
def level (X : Finset E) (ρ a : ℝ) (z : E) : Finset E :=
  (X.erase z).filter fun x => corr ρ z x = a

theorem level_subset (X : Finset E) (ρ a : ℝ) (z : E) : level X ρ a z ⊆ X :=
  fun _ hx => Finset.mem_of_mem_erase (Finset.mem_of_mem_filter _ hx)

/-- On an exact level `⟨z, o_F⟩ = a ρ²`, so Cauchy–Schwarz gives `‖o_F‖²/ρ² ≥ a²` for `a ≥ 0`. -/
theorem sq_le_norm_center_sq_div {X : Finset E} {ρ a : ℝ} (h : IsShellConfig X ρ) {z : E}
    (hz : z ∈ X) (ha : 0 ≤ a) (hne : (level X ρ a z).Nonempty) :
    a ^ 2 ≤ ‖center (level X ρ a z)‖ ^ 2 / ρ ^ 2 := by
  have hρ := h.radius_pos
  obtain ⟨w, hw1, hcw⟩ := exists_weights_center hne
  have hinner : ⟪z, center (level X ρ a z)⟫ = a * ρ ^ 2 := by
    rw [hcw, inner_sum]
    have : ∀ x : level X ρ a z, ⟪z, w x • (x : E)⟫ = w x * (a * ρ ^ 2) := by
      intro x
      have hx := (Finset.mem_filter.1 x.2).2
      rw [corr, div_eq_iff (by positivity)] at hx
      rw [real_inner_smul_right, hx]
    rw [Finset.sum_congr rfl fun x _ => this x, ← Finset.sum_mul, hw1, one_mul]
  have hcs := real_inner_le_norm z (center (level X ρ a z))
  rw [hinner, h.norm_eq z hz] at hcs
  have hca : a * ρ ≤ ‖center (level X ρ a z)‖ := by nlinarith
  rw [le_div_iff₀ (by positivity)]
  have := pow_le_pow_left₀ (by positivity) hca 2
  nlinarith

/-- **Lemma 6, Eq. (8).** On an exact level `F = {x ≠ z : t(z, x) = a}` with `a ≥ s` in the same
window, the threshold of `F − o_F` is at most `s/(1+s)`. -/
theorem quantile_centered_level_le {X : Finset E} {ρ a : ℝ} {D : ℕ} (h : IsShellConfig X ρ)
    (hX : 2 ≤ X.card) (hD : largeShellCutoff D ≤ window X.card) {z : E} (hz : z ∈ X)
    (hsa : threshold X ρ ≤ a) (hF : 2 ≤ (level X ρ a z).card)
    (hw : window (level X ρ a z).card = window X.card)
    (hdim : Module.finrank ℝ (span ℝ (X : Set E)) ≤ D) :
    quantile (centered (level X ρ a z)) (corr (centeredRadius (level X ρ a z) ρ))
        (shellQuota X) ≤ threshold X ρ / (1 + threshold X ρ) := by
  set F := level X ρ a z
  have hFX := level_subset X ρ a z
  obtain ⟨hB, hBX⟩ := shellQuota_bounds hX hD
  have hBF : shellQuota X < F.card := by
    have := shellQuota_bounds hF (D := D) (hw ▸ hD)
    unfold shellQuota at this ⊢
    rw [hw] at this
    exact this.2
  have hs0 := (threshold_pos h hX hdim hD).le
  have hv1 := norm_center_sq_div_lt_one h hFX hF
  have hFne : F.Nonempty := Finset.card_pos.1 (by omega)
  have hav := sq_le_norm_center_sq_div h hz (hs0.trans hsa) hFne
  rw [quantile_centered_eq]
  calc quantile F (fun x y => corr (centeredRadius F ρ) (x - center F) (y - center F))
        (shellQuota X)
      ≤ recenter (‖center F‖ ^ 2 / ρ ^ 2) (threshold X ρ) :=
        quantile_le_of_subset hB hBX hBF hFX (recenter_monotone hv1)
          (fun z hz x hx => corr_centered h hFX hF hz hx)
    _ ≤ threshold X ρ / (1 + threshold X ρ) := recenter_le_div_one_add hs0 hsa hav hv1

/-- **Lemma 6, Eq. (9).** If moreover the child's threshold is positive (Lemma 6 positivity, for
the child in the same window), the reciprocal threshold increases by at least one. -/
theorem one_le_inv_quantile_centered_level_sub {X : Finset E} {ρ a : ℝ} {D : ℕ}
    (h : IsShellConfig X ρ) (hX : 2 ≤ X.card) (hD : largeShellCutoff D ≤ window X.card)
    {z : E} (hz : z ∈ X) (hsa : threshold X ρ ≤ a) (hF : 2 ≤ (level X ρ a z).card)
    (hw : window (level X ρ a z).card = window X.card)
    (hdim : Module.finrank ℝ (span ℝ (X : Set E)) ≤ D)
    (hpos : 0 < quantile (centered (level X ρ a z)) (corr (centeredRadius (level X ρ a z) ρ))
      (shellQuota X)) :
    1 ≤ 1 / quantile (centered (level X ρ a z)) (corr (centeredRadius (level X ρ a z) ρ))
        (shellQuota X) - 1 / threshold X ρ :=
  one_le_inv_sub_inv (threshold_pos h hX hdim hD) hpos
    (quantile_centered_level_le h hX hD hz hsa hF hw hdim)

end SingleExponentialLIP
