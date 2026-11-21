import Mathlib

/-!
# A quantile that decreases on exact levels (§3.1)

This file formalizes the combinatorial and arithmetic part of §3.1 of *Lattice Isomorphism in
Single-Exponential Time via the Geometry of Shortest Vectors*: the definitions before Lemma 6,
the quantile of Eq. (6), the greedy deletion and the subset claim in the proof of Lemma 6, and
the recentering arithmetic of Eqs. (8)–(9).

The geometry (inner products, centering) is not used here. The quantile is defined for an
abstract correlation function `c : α → α → ℝ` on a finite set `X`. The paper's instance is
`c x y = ⟪x, y⟫ / ρ²`, and the centred subsets of Lemma 6 enter through a monotone change of
correlation `φ` (for the paper, `φ = ϕ_v = recenter v`).

## Main definitions

* `SingleExponentialLIP.neighborCount`: `n_z(a) = #{x ∈ X \ {z} : a ≤ c z x}`.
* `SingleExponentialLIP.quantile`: the quantile `s = max{a : max_z n_z(a) ≥ B}` of Eq. (6).
* `SingleExponentialLIP.window`: the size window, the power of two `h` with
  `2^h ≤ A < 2^(2h)`.
* `SingleExponentialLIP.largeShellCutoff`: the cutoff `g(D) = max{8, ⌈log₂(2D)⌉³}`.
* `SingleExponentialLIP.neighborQuota`: the quota `B = 2^(h/4)`.
* `SingleExponentialLIP.recenter`: the recentred correlation `ϕ_v(t) = (t − v)/(1 − v)`.

## Main results

* `window_spec`, `window_eq_of_spec`, `window_mono`: for `A ≥ 2` the windows `[2^h, 2^(2h))`,
  with `h` a power of two, partition `[2, ∞)`; the window is monotone in `A`.
* `neighborQuota_bounds`, `neighborQuota_mul_le`, `two_mul_lt_of_largeShellCutoff_le`: for
  `h ≥ g(D)` the quota satisfies `B ∈ [2, A − 1]`; always `A ≥ B · 2^(3h/4)`; and
  `2D < 2^(3h/4)`, i.e. `3h/4 > log₂(2D)` (§3.1 and the proof of Lemma 6).
* `quantile_spec`, `le_quantile_iff`, `card_filter_lt_quantile_lt`, `quantile_le_of_forall`:
  the quantile is an attained entry, `a ≤ s` iff `max_z n_z(a) ≥ B`, and every point has fewer
  than `B` neighbors of correlation strictly greater than `s` (§3.1, after Eq. (6)).
* `quantile_le_of_subset`: the subset claim of Lemma 6, for a monotone change of correlation.
* `exists_subset_pairwise_le_quantile`: the greedy deletion in the proof of Lemma 6, and
  `exists_subset_two_pow_le_card_pairwise_le_quantile`: with the window's quota it leaves
  `m ≥ 2^(3h/4)` points, i.e. `log₂ m ≥ 3h/4`.
* `recenter_monotone`, `recenter_antitone_left`, `recenter_le_self`, `recenter_sq_self`,
  `recenter_le_div_one_add`, `one_le_inv_sub_inv`: the arithmetic of Eqs. (8)–(9) in the proof
  of Lemma 6.

## Implementation notes

The file is a `noncomputable section`: `neighborCount` filters by a real inequality, whose
decidability instance `Real.decidableLE` is noncomputable, so the definition (kept verbatim)
cannot be compiled.
-/

noncomputable section

namespace SingleExponentialLIP

variable {α : Type*} [DecidableEq α]

/-- `n_z(a) = #{x ∈ X \ {z} : a ≤ c z x}` (§3.1). -/
def neighborCount (X : Finset α) (c : α → α → ℝ) (z : α) (a : ℝ) : ℕ :=
  ((X.erase z).filter fun x => a ≤ c z x).card

/-- The quantile `s = max{a : max_z n_z(a) ≥ B}` of Eq. (6). It is an entry `c z x`. -/
noncomputable def quantile (X : Finset α) (c : α → α → ℝ) (B : ℕ) : ℝ :=
  sSup {a | ∃ z ∈ X, ∃ x ∈ X.erase z, a = c z x ∧ B ≤ neighborCount X c z a}

/-- The size window: for `A ≥ 2`, the unique power of two `h` with `2^h ≤ A < 2^(2h)`. -/
def window (A : ℕ) : ℕ := 2 ^ Nat.log 2 (Nat.log 2 A)

/-- The large-shell cutoff `g(D) = max{8, ⌈log₂(2D)⌉³}` of §3.1. -/
def largeShellCutoff (D : ℕ) : ℕ := max 8 (Nat.clog 2 (2 * D) ^ 3)

/-- The neighbor quota `B = 2^(h/4)` of §3.1. -/
def neighborQuota (h : ℕ) : ℕ := 2 ^ (h / 4)

/-- The change of normalized correlation `ϕ_v(t) = (t − v)/(1 − v)` under recentering. -/
noncomputable def recenter (v t : ℝ) : ℝ := (t - v) / (1 - v)

/-! ### The size window -/

/-- For `A ≥ 2`, `window A` is a power of two `h` with `2^h ≤ A < 2^(2h)` (§3.1). -/
theorem window_spec {A : ℕ} (hA : 2 ≤ A) :
    2 ^ window A ≤ A ∧ A < 2 ^ (2 * window A) ∧ ∃ j, window A = 2 ^ j := by
  have hL : 1 ≤ Nat.log 2 A := Nat.le_log_of_pow_le (by norm_num) (by simpa using hA)
  have h1 : 2 ^ Nat.log 2 A ≤ A := Nat.pow_log_le_self 2 (by omega)
  have h2 : A < 2 ^ (Nat.log 2 A + 1) := Nat.lt_pow_succ_log_self (by norm_num) A
  have h3 : 2 ^ Nat.log 2 (Nat.log 2 A) ≤ Nat.log 2 A := Nat.pow_log_le_self 2 (by omega)
  have h4 : Nat.log 2 A < 2 ^ (Nat.log 2 (Nat.log 2 A) + 1) :=
    Nat.lt_pow_succ_log_self (by norm_num) _
  rw [pow_succ] at h4
  refine ⟨(Nat.pow_le_pow_right (by norm_num) h3).trans h1,
    h2.trans_le (Nat.pow_le_pow_right (by norm_num) ?_), _, rfl⟩
  unfold window
  omega

/-- The window is the only power of two `h` with `2^h ≤ A < 2^(2h)`; together with
`window_spec`, the windows `[2^h, 2^(2h))` partition `[2, ∞)` (§3.1). -/
theorem window_eq_of_spec {A h j : ℕ} (hh : h = 2 ^ j) (h1 : 2 ^ h ≤ A) (h2 : A < 2 ^ (2 * h)) :
    window A = h := by
  have hA : A ≠ 0 := by
    have : 0 < 2 ^ h := by positivity
    omega
  have hL1 : h ≤ Nat.log 2 A := Nat.le_log_of_pow_le (by norm_num) h1
  have hL2 : Nat.log 2 A < 2 * h := Nat.log_lt_of_lt_pow hA h2
  have hj : Nat.log 2 (Nat.log 2 A) = j := by
    apply Nat.log_eq_of_pow_le_of_lt_pow
    · rw [← hh]
      exact hL1
    · rw [pow_succ, ← hh]
      omega
  unfold window
  rw [hj, hh]

/-- The window is monotone in the size. -/
theorem window_mono {A A' : ℕ} (hAA' : A ≤ A') : window A ≤ window A' :=
  Nat.pow_le_pow_right (by norm_num) (Nat.log_mono_right (Nat.log_mono_right hAA'))

/-! ### The neighbor quota in a large window -/

/-- The cutoff `g(D)` is at least `8`. -/
theorem eight_le_largeShellCutoff (D : ℕ) : 8 ≤ largeShellCutoff D :=
  le_max_left _ _

/-- For a window `h ≥ g(D)`, the quota `B = 2^(h/4)` lies in `[2, A − 1]` (§3.1). -/
theorem neighborQuota_bounds {D A : ℕ} (hA : 2 ≤ A) (hh : largeShellCutoff D ≤ window A) :
    2 ≤ neighborQuota (window A) ∧ neighborQuota (window A) + 1 ≤ A := by
  have h8 : 8 ≤ window A := (eight_le_largeShellCutoff D).trans hh
  have h1 : 2 ^ window A ≤ A := (window_spec hA).1
  have h4 : 2 ≤ 2 ^ (window A / 4) :=
    le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (show 1 ≤ window A / 4 by omega))
  have h5 : 2 ^ (window A / 4) < 2 ^ window A := Nat.pow_lt_pow_right (by norm_num) (by omega)
  unfold neighborQuota
  constructor <;> omega

/-- `log₂(A/B) ≥ 3h/4` in the window `h` of `A`, in the form `B · 2^(3h/4) ≤ A` (proof of
Lemma 6). -/
theorem neighborQuota_mul_le {A : ℕ} (hA : 2 ≤ A) :
    neighborQuota (window A) * 2 ^ (3 * window A / 4) ≤ A := by
  unfold neighborQuota
  rw [← pow_add]
  exact (Nat.pow_le_pow_right (by norm_num) (by omega)).trans (window_spec hA).1

/-- For `h ≥ g(D)` (so `h ≥ 8`), `3h/4 > log₂(2D)`, stated as `2D < 2^(3h/4)` (proof of
Lemma 6). -/
theorem two_mul_lt_of_largeShellCutoff_le {D h : ℕ} (hh : largeShellCutoff D ≤ h) :
    2 * D < 2 ^ (3 * h / 4) := by
  have hk : 2 * D ≤ 2 ^ Nat.clog 2 (2 * D) := Nat.le_pow_clog (by norm_num) _
  have h8 : 8 ≤ h := (eight_le_largeShellCutoff D).trans hh
  have hk3 : Nat.clog 2 (2 * D) ^ 3 ≤ h := (le_max_right _ _).trans hh
  have hlt : Nat.clog 2 (2 * D) < 3 * h / 4 := by
    rcases Nat.lt_or_ge (Nat.clog 2 (2 * D)) 2 with hk2 | hk2
    · omega
    · have h4k : 4 * Nat.clog 2 (2 * D) ≤ Nat.clog 2 (2 * D) ^ 3 := by
        calc 4 * Nat.clog 2 (2 * D) = 2 * 2 * Nat.clog 2 (2 * D) := by norm_num
          _ ≤ Nat.clog 2 (2 * D) * Nat.clog 2 (2 * D) * Nat.clog 2 (2 * D) :=
            Nat.mul_le_mul (Nat.mul_le_mul hk2 hk2) le_rfl
          _ = Nat.clog 2 (2 * D) ^ 3 := by ring
      omega
  exact hk.trans_lt (Nat.pow_lt_pow_right (by norm_num) hlt)

/-! ### The quantile -/

/-- The set of candidate thresholds whose supremum is the quantile. -/
def quantileSet (X : Finset α) (c : α → α → ℝ) (B : ℕ) : Set ℝ :=
  {a | ∃ z ∈ X, ∃ x ∈ X.erase z, a = c z x ∧ B ≤ neighborCount X c z a}

/-- The quantile is the supremum of the candidate set. -/
theorem quantile_eq_sSup_quantileSet (X : Finset α) (c : α → α → ℝ) (B : ℕ) :
    quantile X c B = sSup (quantileSet X c B) :=
  rfl

/-- The candidate set is finite: it consists of entries `c z x`. -/
theorem quantileSet_finite (X : Finset α) (c : α → α → ℝ) (B : ℕ) :
    (quantileSet X c B).Finite := by
  refine ((X ×ˢ X).image fun p => c p.1 p.2).finite_toSet.subset ?_
  rintro a ⟨z, hz, x, hx, rfl, -⟩
  exact Finset.mem_coe.2
    (Finset.mem_image.2 ⟨(z, x), Finset.mem_product.2 ⟨hz, Finset.mem_of_mem_erase hx⟩, rfl⟩)

/-- Every candidate is at most the quantile. -/
theorem le_quantile_of_mem {X : Finset α} {c : α → α → ℝ} {B : ℕ} {a : ℝ}
    (ha : a ∈ quantileSet X c B) : a ≤ quantile X c B :=
  le_csSup (quantileSet_finite X c B).bddAbove ha

/-- `n_z(a)` is antitone in the threshold `a`. -/
theorem neighborCount_anti {X : Finset α} {c : α → α → ℝ} {z : α} {a b : ℝ} (hab : a ≤ b) :
    neighborCount X c z b ≤ neighborCount X c z a :=
  Finset.card_le_card fun _ hx =>
    Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hx).1, hab.trans (Finset.mem_filter.1 hx).2⟩

/-- If a set `T ⊆ X \ {z}` has at least `B ≥ 1` points, its minimal entry `c z x` is a
candidate: at least `B` points `y ≠ z` have `c z y ≥ c z x`. -/
theorem exists_min_entry {X T : Finset α} {c : α → α → ℝ} {B : ℕ} {z : α} (hB : 1 ≤ B)
    (hTX : T ⊆ X.erase z) (hT : B ≤ T.card) :
    ∃ x ∈ T, (∀ y ∈ T, c z x ≤ c z y) ∧ B ≤ neighborCount X c z (c z x) := by
  obtain ⟨x, hxT, hxmin⟩ := T.exists_min_image (c z) (Finset.card_pos.1 (by omega))
  exact ⟨x, hxT, hxmin, hT.trans (Finset.card_le_card fun y hy =>
    Finset.mem_filter.2 ⟨hTX hy, hxmin y hy⟩)⟩

/-- The candidate set is nonempty when `1 ≤ B < |X|`. -/
theorem quantileSet_nonempty {X : Finset α} {c : α → α → ℝ} {B : ℕ} (hB : 1 ≤ B)
    (hBX : B < X.card) : (quantileSet X c B).Nonempty := by
  obtain ⟨z, hz⟩ : X.Nonempty := Finset.card_pos.1 (by omega)
  have hcard : B ≤ (X.erase z).card := by
    rw [Finset.card_erase_of_mem hz]
    omega
  obtain ⟨x, hx, -, hBx⟩ := exists_min_entry (c := c) hB subset_rfl hcard
  exact ⟨c z x, z, hz, x, hx, rfl, hBx⟩

/-- The quantile is a candidate. -/
theorem quantile_mem_quantileSet {X : Finset α} {c : α → α → ℝ} {B : ℕ} (hB : 1 ≤ B)
    (hBX : B < X.card) : quantile X c B ∈ quantileSet X c B :=
  (quantileSet_nonempty hB hBX).csSup_mem (quantileSet_finite X c B)

/-- The quantile of Eq. (6) is attained: it is an entry `c z x` with `x ≠ z`, and the pivot `z`
has at least `B` neighbors of correlation at least the quantile, so `Z ≠ ∅` (§3.1). -/
theorem quantile_spec {X : Finset α} {c : α → α → ℝ} {B : ℕ} (hB : 1 ≤ B) (hBX : B < X.card) :
    ∃ z ∈ X, ∃ x ∈ X.erase z, c z x = quantile X c B ∧
      B ≤ neighborCount X c z (quantile X c B) := by
  obtain ⟨z, hz, x, hx, h1, h2⟩ := quantile_mem_quantileSet (c := c) hB hBX
  exact ⟨z, hz, x, hx, h1.symm, h2⟩

/-- `max_z n_z(a) ≥ B` iff `a ≤ s`. So `s` is the maximum over all real `a` in Eq. (6), although
the definition only ranges over entries `c z x`. -/
theorem le_quantile_iff {X : Finset α} {c : α → α → ℝ} {B : ℕ} (hB : 1 ≤ B) (hBX : B < X.card)
    (a : ℝ) : (∃ z ∈ X, B ≤ neighborCount X c z a) ↔ a ≤ quantile X c B := by
  constructor
  · rintro ⟨z, hz, h⟩
    obtain ⟨x, hxT, -, hBx⟩ := exists_min_entry hB (Finset.filter_subset _ _) h
    have hx := Finset.mem_filter.1 hxT
    exact hx.2.trans (le_quantile_of_mem ⟨z, hz, x, hx.1, rfl, hBx⟩)
  · intro ha
    obtain ⟨z, hz, -, -, -, h⟩ := quantile_spec (c := c) hB hBX
    exact ⟨z, hz, h.trans (neighborCount_anti ha)⟩

/-- Each point has fewer than `B` neighbors of correlation strictly greater than the
quantile (§3.1). -/
theorem card_filter_lt_quantile_lt {X : Finset α} {c : α → α → ℝ} {B : ℕ} (hB : 1 ≤ B)
    (hBX : B < X.card) {z : α} (hz : z ∈ X) :
    ((X.erase z).filter fun x => quantile X c B < c z x).card < B := by
  by_contra hcon
  obtain ⟨x, hxT, -, hBx⟩ := exists_min_entry hB (Finset.filter_subset _ _) (not_lt.1 hcon)
  -- The least such entry `c z x > s` would satisfy `n_z(c z x) ≥ B`, against maximality.
  exact absurd ((le_quantile_iff hB hBX _).1 ⟨z, hz, hBx⟩) (not_le.2 (Finset.mem_filter.1 hxT).2)

/-- If every point has fewer than `B` neighbors of correlation strictly greater than `a`, then
the quantile is at most `a`. -/
theorem quantile_le_of_forall {X : Finset α} {c : α → α → ℝ} {B : ℕ} (hB : 1 ≤ B)
    (hBX : B < X.card) {a : ℝ}
    (h : ∀ z ∈ X, ((X.erase z).filter fun x => a < c z x).card < B) : quantile X c B ≤ a := by
  by_contra hcon
  have hlt : a < quantile X c B := not_le.1 hcon
  obtain ⟨z, hz, -, -, -, hq⟩ := quantile_spec (c := c) hB hBX
  have hsub : neighborCount X c z (quantile X c B) ≤
      ((X.erase z).filter fun x => a < c z x).card :=
    Finset.card_le_card fun x hx =>
      Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hx).1, hlt.trans_le (Finset.mem_filter.1 hx).2⟩
  have := h z hz
  omega

/-- Lemma 6, subset monotonicity (abstract form): if correlations on a subset `F` are a
monotone transform `φ` of those on `X`, the quantile of `F` is at most `φ` of the quantile of
`X`, for the same quota. -/
theorem quantile_le_of_subset {X F : Finset α} {c c' : α → α → ℝ} {B : ℕ} (hB : 1 ≤ B)
    (hBX : B < X.card) (hBF : B < F.card) (hFX : F ⊆ X) {φ : ℝ → ℝ} (hφ : Monotone φ)
    (hc' : ∀ z ∈ F, ∀ x ∈ F, c' z x = φ (c z x)) : quantile F c' B ≤ φ (quantile X c B) := by
  refine quantile_le_of_forall hB hBF fun z hz => lt_of_le_of_lt (Finset.card_le_card ?_)
    (card_filter_lt_quantile_lt (c := c) hB hBX (hFX hz))
  intro x hx
  obtain ⟨hxF, hlt⟩ := Finset.mem_filter.1 hx
  rw [hc' z hz x (Finset.mem_of_mem_erase hxF)] at hlt
  exact Finset.mem_filter.2
    ⟨Finset.erase_subset_erase z hFX hxF, lt_of_not_ge fun hle => absurd (hφ hle) (not_le.2 hlt)⟩

/-- Greedy deletion for a symmetric relation `r` in which every point of `X` has fewer than `B`
`r`-neighbors: every `S ⊆ X` contains an `r`-independent subset `Y` with `|S| ≤ B |Y|`. -/
theorem exists_independent_of_card_filter_lt {X : Finset α} {r : α → α → Prop} [DecidableRel r]
    (hsymm : ∀ x y, r x y → r y x) {B : ℕ}
    (hdeg : ∀ z ∈ X, ((X.erase z).filter fun x => r z x).card < B) :
    ∀ S ⊆ X, ∃ Y ⊆ S, S.card ≤ B * Y.card ∧ ∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → ¬ r x y := by
  intro S
  induction S using Finset.strongInduction with
  | H S ih =>
    intro hSX
    rcases S.eq_empty_or_nonempty with rfl | ⟨z, hz⟩
    · exact ⟨∅, Finset.empty_subset _, by simp, by simp⟩
    · -- Keep `z`, delete `z` and its `r`-neighbors, and recurse on the rest.
      have hNB : ((X.erase z).filter fun x => r z x).card < B := hdeg z (hSX hz)
      have hS'S : S.erase z \ (X.erase z).filter (fun x => r z x) ⊂ S :=
        Finset.sdiff_subset.trans_ssubset (Finset.erase_ssubset hz)
      obtain ⟨Y', hY'S', hcard', hind'⟩ := ih _ hS'S (hS'S.subset.trans hSX)
      have hY'mem : ∀ y ∈ Y', y ≠ z ∧ y ∈ S ∧ ¬ r z y := by
        intro y hy
        obtain ⟨hyS, hyN⟩ := Finset.mem_sdiff.1 (hY'S' hy)
        obtain ⟨hyz, hyS⟩ := Finset.mem_erase.1 hyS
        exact ⟨hyz, hyS, fun hr =>
          hyN (Finset.mem_filter.2 ⟨Finset.mem_erase.2 ⟨hyz, hSX hyS⟩, hr⟩)⟩
      have hzY' : z ∉ Y' := fun h => (hY'mem z h).1 rfl
      refine ⟨insert z Y', Finset.insert_subset hz fun y hy => (hY'mem y hy).2.1, ?_, ?_⟩
      · have hS : S ⊆ insert z ((S.erase z \ (X.erase z).filter (fun x => r z x)) ∪
            (X.erase z).filter (fun x => r z x)) := by
          intro x hx
          rw [Finset.mem_insert, Finset.mem_union, Finset.mem_sdiff, Finset.mem_erase]
          by_cases hxz : x = z
          · exact Or.inl hxz
          · by_cases hxN : x ∈ (X.erase z).filter (fun x => r z x)
            · exact Or.inr (Or.inr hxN)
            · exact Or.inr (Or.inl ⟨⟨hxz, hx⟩, hxN⟩)
        have h1 := Finset.card_le_card hS
        have h2 := Finset.card_insert_le z ((S.erase z \ (X.erase z).filter (fun x => r z x)) ∪
          (X.erase z).filter (fun x => r z x))
        have h3 := Finset.card_union_le (S.erase z \ (X.erase z).filter (fun x => r z x))
          ((X.erase z).filter (fun x => r z x))
        rw [Finset.card_insert_of_notMem hzY', mul_add, mul_one]
        omega
      · intro x hx y hy hxy
        rw [Finset.mem_insert] at hx hy
        rcases hx with rfl | hx <;> rcases hy with rfl | hy
        · exact absurd rfl hxy
        · exact (hY'mem y hy).2.2
        · exact fun hr => (hY'mem x hx).2.2 (hsymm _ _ hr)
        · exact hind' x hx y hy hxy

/-- Greedy deletion (proof of Lemma 6): for a symmetric correlation, some subset of size at
least `|X| / B` has all pairwise correlations at most the quantile. -/
theorem exists_subset_pairwise_le_quantile {X : Finset α} {c : α → α → ℝ}
    (hsymm : ∀ x y, c x y = c y x) {B : ℕ} (hB : 1 ≤ B) (hBX : B < X.card) :
    ∃ Y ⊆ X, X.card ≤ B * Y.card ∧ ∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → c x y ≤ quantile X c B := by
  obtain ⟨Y, hYX, hcard, hind⟩ :=
    exists_independent_of_card_filter_lt (r := fun x y => quantile X c B < c x y)
      (fun x y h => h.trans_eq (hsymm x y))
      (fun z hz => card_filter_lt_quantile_lt hB hBX hz) X subset_rfl
  exact ⟨Y, hYX, hcard, fun x hx y hy hxy => not_lt.1 (hind x hx y hy hxy)⟩

/-- Greedy deletion with the quota of the window (proof of Lemma 6): for `h = window |X|` and
`B = 2^(h/4) < |X|`, some `m ≥ 2^(3h/4)` points of `X` have pairwise correlations at most the
quantile, i.e. `log₂ m ≥ 3h/4`. -/
theorem exists_subset_two_pow_le_card_pairwise_le_quantile {X : Finset α} {c : α → α → ℝ}
    (hsymm : ∀ x y, c x y = c y x) (hX : 2 ≤ X.card)
    (hBX : neighborQuota (window X.card) < X.card) :
    ∃ Y ⊆ X, 2 ^ (3 * window X.card / 4) ≤ Y.card ∧
      ∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → c x y ≤ quantile X c (neighborQuota (window X.card)) := by
  have hB : 1 ≤ neighborQuota (window X.card) := Nat.one_le_two_pow
  obtain ⟨Y, hYX, hcard, hY⟩ := exists_subset_pairwise_le_quantile hsymm hB hBX
  exact ⟨Y, hYX, Nat.le_of_mul_le_mul_left ((neighborQuota_mul_le hX).trans hcard) (by omega), hY⟩

/-! ### The recentering arithmetic, Eqs. (8)–(9) -/

/-- For `v < 1`, `ϕ_v(t) = (t − v)/(1 − v)` is monotone in `t` (proof of Lemma 6). -/
theorem recenter_monotone {v : ℝ} (hv : v < 1) : Monotone (recenter v) := by
  intro a b hab
  unfold recenter
  rw [div_le_div_iff_of_pos_right (by linarith)]
  linarith

/-- For `t ≤ 1`, `ϕ_v(t)` is nonincreasing in `v < 1` (proof of Lemma 6). -/
theorem recenter_antitone_left {t v v' : ℝ} (ht : t ≤ 1) (hv' : v' < 1) (hvv' : v ≤ v') :
    recenter v' t ≤ recenter v t := by
  unfold recenter
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith [mul_nonneg (sub_nonneg.2 ht) (sub_nonneg.2 hvv')]

/-- For `0 ≤ v < 1` and `t ≤ 1`, `ϕ_v(t) ≤ t` (proof of Lemma 6). -/
theorem recenter_le_self {v t : ℝ} (hv0 : 0 ≤ v) (hv1 : v < 1) (ht : t ≤ 1) :
    recenter v t ≤ t := by
  have h := recenter_antitone_left ht hv1 hv0
  simp only [recenter, sub_zero, div_one] at h
  exact h

/-- `ϕ_{s²}(s) = s/(1 + s)` for `0 ≤ s < 1`, the last step of Eq. (8). -/
theorem recenter_sq_self {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) :
    recenter (s ^ 2) s = s / (1 + s) := by
  unfold recenter
  have h1 : (0 : ℝ) < 1 - s ^ 2 := by nlinarith
  have h2 : (0 : ℝ) < 1 + s := by linarith
  rw [div_eq_div_iff h1.ne' h2.ne']
  ring

/-- The chain of Eq. (8): on an exact level `a ≥ s ≥ 0` with center parameter `v ≥ a²`,
`ϕ_v(s) ≤ ϕ_{a²}(s) ≤ ϕ_{s²}(s) = s/(1 + s)`. -/
theorem recenter_le_div_one_add {s a v : ℝ} (hs0 : 0 ≤ s) (hsa : s ≤ a) (hav : a ^ 2 ≤ v)
    (hv1 : v < 1) : recenter v s ≤ s / (1 + s) := by
  have ha1 : a ^ 2 < 1 := hav.trans_lt hv1
  have hs1 : s < 1 := by nlinarith
  have hsa2 : s ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ hs0 hsa 2
  calc recenter v s ≤ recenter (a ^ 2) s := recenter_antitone_left hs1.le hv1 hav
    _ ≤ recenter (s ^ 2) s := recenter_antitone_left hs1.le ha1 hsa2
    _ = s / (1 + s) := recenter_sq_self hs0 hs1

/-- Eq. (9): a positive child threshold at most `s/(1+s)` raises the reciprocal by at least one. -/
theorem one_le_inv_sub_inv {s s' : ℝ} (hs : 0 < s) (hs' : 0 < s') (h : s' ≤ s / (1 + s)) :
    1 ≤ 1 / s' - 1 / s := by
  rw [le_div_iff₀ (by linarith)] at h
  rw [div_sub_div _ _ hs'.ne' hs.ne', le_div_iff₀ (mul_pos hs' hs)]
  nlinarith

end SingleExponentialLIP

end
