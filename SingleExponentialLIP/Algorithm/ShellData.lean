import SingleExponentialLIP.Algorithm.Ambient
import SingleExponentialLIP.Shell.Branch

/-!
# Level F: the shell data of `Shell_D` (§3.1, Lemma 4)

The finite comparison `Shell_D(X, X')` of §3 of *Lattice Isomorphism in Single-Exponential Time
via the Geometry of Shortest Vectors* works with a configuration `X` on the sphere of radius `ρ`
about the origin. At Level F a configuration is a duplicate-free list `X : List (Vec n)` of
rational coordinate vectors, with the input Gram matrix `G` as metric, together with its squared
radius `rho2 : ℚ`. It is realized as the finite set `(X.map (realize b)).toFinset` for a real
family `b` with Gram matrix `G` (`Algorithm/Ambient.lean`), with any radius `ρ` such that
`ρ² = rho2`, for instance `ρ = √rho2`.

This module defines exact rational versions of the Layer-2 objects of §3.1 and of the centering
of Lemma 4, and proves that they realize those objects:

* `corrF`: the normalized correlation `t(x, y) = ⟨x, y⟩/ρ²` (`realize_corrF`);
* `neighborsF`, `neighborCountF`: the neighbors `N_z` at a threshold `s` and the counts `n_z(a)`
  (`toFinset_map_neighborsF`, `neighborCountF_eq`);
* `shellQuotaF`, `thresholdF`: the quota `B = 2^{h/4}` and the threshold `s_h(X)` of Eq. (6),
  computed as the largest entry `t(z, x)`, `x ≠ z`, with `n_z(t(z, x)) ≥ B`
  (`realize_thresholdF`: it equals the Layer-2 `threshold`);
* `eligibleF`, `starF`: the eligible pivots `Z` and the stars `{z} ∪ N_z` spanning `U_z`
  (§3.1, Steps 2 and 5; `toFinset_map_eligibleF`, `toFinset_map_starF`);
* `levelF`, `levelValuesF`: the exact levels `{x ≠ z : t(z, x) = a}` of Lemma 6 and Step 5, and
  the list of levels `a ≥ s` of a pivot (`toFinset_map_levelF`, `mem_levelValuesF_iff`);
* `centerF`, `centeredF`, `centeredRho2F` (Lemma 4 and §3): the center `o_F = x₀ − π_{D_F} x₀`,
  `D_F = ⟨x − x₀ : x ∈ F⟩`, computed with the exact projection `projF`; the translate `F − o_F`;
  and its squared radius `ρ² − ‖o_F‖²` (`realize_centerF`, `toFinset_map_centeredF`,
  `centeredRadius_eq_sqrt`, `form_of_mem_centeredF`, `centeredRadius_sq_eq`), so that the
  centered configuration `(centeredF G F, centeredRho2F G F rho2)` is again of the same kind
  (`realize_thresholdF_centeredF`).

The main realization statements are also given with `ρ = √rho2`, `0 ≤ rho2` (suffix `_sqrt`).

## Implementation notes

* The threshold needs no hypothesis on the window: if no entry qualifies, both `thresholdF`
  (by definition) and the Layer-2 quantile (`sSup ∅ = 0` in `ℝ`) are `0`. In a large window
  (`2 ≤ |X|`, `g(D) ≤ h`) the quota satisfies `1 ≤ B < |X|` (`shellQuota_bounds`), and the Layer-2
  facts `quantile_spec`, `le_quantile_iff` then describe the value.
* The neighbors and levels are computed by filtering `x ≠ z`, so their realizations need only the
  injectivity of `realize b` (`LinearIndependent ℝ b`); counts additionally need `X.Nodup`.
* Neighbors, counts and levels are realized at an arbitrary rational threshold or level. The
  eligible pivots and the stars, whose Layer-2 versions use `threshold`, take a rational `s` with
  the hypothesis `(s : ℝ) = threshold _ ρ`, which `realize_thresholdF` discharges for
  `s = thresholdF G X rho2` (as in the `_sqrt` versions).
* `centerF` is defined for every list (the empty list has center `0`, as in Layer 2), so
  `realize_centerF` holds without a nonemptiness hypothesis.
-/

namespace SingleExponentialLIP.Algorithm

open scoped RealInnerProductSpace
open Submodule

variable {n : ℕ}

/-! ### Definitions -/

section Defs

/-- The normalized correlation `t(x, y) = xᵀ G y / ρ²` of §3.1, with `rho2 = ρ²`. -/
def corrF (G : Matrix (Fin n) (Fin n) ℚ) (rho2 : ℚ) (x y : Vec n) : ℚ := form G x y / rho2

/-- The neighbors `N_z = {x ∈ X ∖ {z} : t(z, x) ≥ s}` of `z` at threshold `s` (§3.1). -/
def neighborsF (G : Matrix (Fin n) (Fin n) ℚ) (X : List (Vec n)) (rho2 s : ℚ) (z : Vec n) :
    List (Vec n) :=
  X.filter fun x => x ≠ z ∧ s ≤ corrF G rho2 z x

/-- The neighbor count `n_z(a) = |{x ∈ X ∖ {z} : t(z, x) ≥ a}|` (§3.1). -/
def neighborCountF (G : Matrix (Fin n) (Fin n) ℚ) (X : List (Vec n)) (rho2 : ℚ) (z : Vec n)
    (a : ℚ) : ℕ :=
  (neighborsF G X rho2 a z).length

/-- The neighbor quota `B = 2^{h/4}` of a configuration of `|X|` points, `h` its size window
(§3.1). -/
def shellQuotaF (X : List (Vec n)) : ℕ := neighborQuota (window X.length)

/-- The candidate values of the threshold: the entries `t(z, x)`, `x ≠ z`, of the normalized Gram
matrix with `n_z(t(z, x)) ≥ B`. -/
def thresholdCandidatesF (G : Matrix (Fin n) (Fin n) ℚ) (X : List (Vec n)) (rho2 : ℚ) :
    List ℚ :=
  X.flatMap fun z => ((X.filter fun x => x ≠ z).map (corrF G rho2 z)).filter
    fun a => shellQuotaF X ≤ neighborCountF G X rho2 z a

/-- The threshold `s_h(X) = max{a : max_z n_z(a) ≥ B}` of Eq. (6): the largest candidate entry,
and `0` if there is none. -/
def thresholdF (G : Matrix (Fin n) (Fin n) ℚ) (X : List (Vec n)) (rho2 : ℚ) : ℚ :=
  (thresholdCandidatesF G X rho2).max?.getD 0

/-- The eligible pivots `Z = {z ∈ X : |N_z| ≥ B}` at threshold `s` (§3.1, Step 2). -/
def eligibleF (G : Matrix (Fin n) (Fin n) ℚ) (X : List (Vec n)) (rho2 s : ℚ) : List (Vec n) :=
  X.filter fun z => shellQuotaF X ≤ neighborCountF G X rho2 z s

/-- The star `z :: N_z` of a pivot at threshold `s`, spanning `U_z` (§3.1, Steps 2 and 5). -/
def starF (G : Matrix (Fin n) (Fin n) ℚ) (X : List (Vec n)) (rho2 s : ℚ) (z : Vec n) :
    List (Vec n) :=
  z :: neighborsF G X rho2 s z

/-- The exact level `{x ∈ X ∖ {z} : t(z, x) = a}` (Lemma 6; for `a ≥ s` the set `F_{z,a}` of
Step 5). -/
def levelF (G : Matrix (Fin n) (Fin n) ℚ) (X : List (Vec n)) (rho2 a : ℚ) (z : Vec n) :
    List (Vec n) :=
  X.filter fun x => x ≠ z ∧ corrF G rho2 z x = a

/-- The levels `a ≥ s` of a pivot `z`: the distinct values `t(z, x)` for `x ∈ N_z` (Step 5). -/
def levelValuesF (G : Matrix (Fin n) (Fin n) ℚ) (X : List (Vec n)) (rho2 s : ℚ) (z : Vec n) :
    List ℚ :=
  ((neighborsF G X rho2 s z).map (corrF G rho2 z)).dedup

/-- The center `o_F = x₀ − π_{D_F} x₀` of a list `F = x₀ :: _`, where `D_F = ⟨x − x₀ : x ∈ F⟩`,
computed with the exact projection `projF` (Lemma 4); the empty list has center `0`. -/
def centerF (G : Matrix (Fin n) (Fin n) ℚ) : List (Vec n) → Vec n
  | [] => 0
  | x₀ :: F => x₀ - projF G ((x₀ :: F).map (· - x₀)) x₀

/-- The translate `F − o_F` (Lemma 4). -/
def centeredF (G : Matrix (Fin n) (Fin n) ℚ) (F : List (Vec n)) : List (Vec n) :=
  F.map (· - centerF G F)

/-- The squared radius `ρ² − ‖o_F‖²` of the translate `F − o_F` (§3). -/
def centeredRho2F (G : Matrix (Fin n) (Fin n) ℚ) (F : List (Vec n)) (rho2 : ℚ) : ℚ :=
  rho2 - form G (centerF G F) (centerF G F)

end Defs

/-! ### Combinatorial facts -/

section Combinatorics

variable {G : Matrix (Fin n) (Fin n) ℚ} {X : List (Vec n)} {rho2 : ℚ}

/-- Membership in `neighborsF`. -/
theorem mem_neighborsF {s : ℚ} {z x : Vec n} :
    x ∈ neighborsF G X rho2 s z ↔ x ∈ X ∧ x ≠ z ∧ s ≤ corrF G rho2 z x := by
  simp only [neighborsF, List.mem_filter, decide_eq_true_eq]

/-- Membership in `levelF`. -/
theorem mem_levelF {a : ℚ} {z x : Vec n} :
    x ∈ levelF G X rho2 a z ↔ x ∈ X ∧ x ≠ z ∧ corrF G rho2 z x = a := by
  simp only [levelF, List.mem_filter, decide_eq_true_eq]

/-- Membership in `eligibleF`. -/
theorem mem_eligibleF {s : ℚ} {z : Vec n} :
    z ∈ eligibleF G X rho2 s ↔ z ∈ X ∧ shellQuotaF X ≤ neighborCountF G X rho2 z s := by
  simp only [eligibleF, List.mem_filter, decide_eq_true_eq]

/-- The candidates are the entries `t(z, x)`, `x ≠ z`, with `n_z(t(z, x)) ≥ B`. -/
theorem mem_thresholdCandidatesF {a : ℚ} :
    a ∈ thresholdCandidatesF G X rho2 ↔
      ∃ z ∈ X, ∃ x ∈ X, x ≠ z ∧ corrF G rho2 z x = a ∧
        shellQuotaF X ≤ neighborCountF G X rho2 z a := by
  simp only [thresholdCandidatesF, List.mem_flatMap, List.mem_filter, List.mem_map,
    decide_eq_true_eq]
  constructor
  · rintro ⟨z, hz, ⟨x, ⟨hx, hxz⟩, rfl⟩, hq⟩
    exact ⟨z, hz, x, hx, hxz, rfl, hq⟩
  · rintro ⟨z, hz, x, hx, hxz, rfl, hq⟩
    exact ⟨z, hz, ⟨x, ⟨hx, hxz⟩, rfl⟩, hq⟩

/-- The levels of `z` at threshold `s` are the values `a ≥ s` with a nonempty level. -/
theorem mem_levelValuesF {s a : ℚ} {z : Vec n} :
    a ∈ levelValuesF G X rho2 s z ↔ s ≤ a ∧ levelF G X rho2 a z ≠ [] := by
  simp only [levelValuesF, List.mem_dedup, List.mem_map, mem_neighborsF]
  constructor
  · rintro ⟨x, ⟨hx, hxz, hs⟩, rfl⟩
    exact ⟨hs, List.ne_nil_of_mem (mem_levelF.2 ⟨hx, hxz, rfl⟩)⟩
  · rintro ⟨hs, hne⟩
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hne
    obtain ⟨hxX, hxz, hxa⟩ := mem_levelF.1 hx
    exact ⟨x, ⟨hxX, hxz, hxa ▸ hs⟩, hxa⟩

/-- The neighbors of a duplicate-free list are duplicate-free. -/
theorem nodup_neighborsF (hX : X.Nodup) (s : ℚ) (z : Vec n) :
    (neighborsF G X rho2 s z).Nodup :=
  hX.filter _

/-- The levels of a duplicate-free list are duplicate-free. -/
theorem nodup_levelF (hX : X.Nodup) (a : ℚ) (z : Vec n) : (levelF G X rho2 a z).Nodup :=
  hX.filter _

/-- The eligible pivots of a duplicate-free list are duplicate-free. -/
theorem nodup_eligibleF (hX : X.Nodup) (s : ℚ) : (eligibleF G X rho2 s).Nodup :=
  hX.filter _

/-- A star `z :: N_z` of a duplicate-free list is duplicate-free (`z ∉ N_z`). -/
theorem nodup_starF (hX : X.Nodup) (s : ℚ) (z : Vec n) : (starF G X rho2 s z).Nodup :=
  List.nodup_cons.2 ⟨fun h => (mem_neighborsF.1 h).2.1 rfl, nodup_neighborsF hX s z⟩

/-- The levels of a pivot are listed once each. -/
theorem nodup_levelValuesF (s : ℚ) (z : Vec n) : (levelValuesF G X rho2 s z).Nodup :=
  List.nodup_dedup _

/-- Translation preserves the absence of duplicates. -/
theorem nodup_centeredF {F : List (Vec n)} (hF : F.Nodup) : (centeredF G F).Nodup :=
  hF.map sub_left_injective

end Combinatorics

/-! ### Realization of the correlation data -/

section Realization

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [DecidableEq E]
  {b : Fin n → E} {G : Matrix (Fin n) (Fin n) ℚ} {rho2 : ℚ} {ρ : ℝ}

omit [DecidableEq E] in
/-- `‖realize b x‖² = xᵀ G x`. -/
theorem norm_sq_realize_eq_form (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ)) (x : Vec n) :
    ‖realize b x‖ ^ 2 = (form G x x : ℝ) := by
  rw [← real_inner_self_eq_norm_sq, inner_realize hb]

omit [DecidableEq E] in
/-- **Correlation.** The rational correlation realizes the normalized correlation `t` of §3.1 for
any radius `ρ` with `ρ² = rho2`. -/
theorem realize_corrF (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ)) (hρ : ρ ^ 2 = rho2) (x y : Vec n) :
    (corrF G rho2 x y : ℝ) = corr ρ (realize b x) (realize b y) := by
  rw [corrF, corr, inner_realize hb, hρ, Rat.cast_div]

omit [DecidableEq E] in
/-- `(√rho2)² = rho2` for `rho2 ≥ 0`. -/
theorem sqrt_rho2_sq {rho2 : ℚ} (h : 0 ≤ rho2) : Real.sqrt (rho2 : ℝ) ^ 2 = rho2 :=
  Real.sq_sqrt (by exact_mod_cast h)

omit [DecidableEq E] in
/-- **Correlation**, with `ρ = √rho2`. -/
theorem realize_corrF_sqrt (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ)) (h : 0 ≤ rho2) (x y : Vec n) :
    (corrF G rho2 x y : ℝ) = corr (Real.sqrt rho2) (realize b x) (realize b y) :=
  realize_corrF hb (sqrt_rho2_sq h) x y

/-- **Neighbors.** The realized neighbor list is the Layer-2 neighbor set `N_z` at the same
threshold. -/
theorem toFinset_map_neighborsF (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ))
    (hbli : LinearIndependent ℝ b) (hρ : ρ ^ 2 = rho2) (X : List (Vec n)) (s : ℚ) (z : Vec n) :
    ((neighborsF G X rho2 s z).map (realize b)).toFinset =
      neighbors (X.map (realize b)).toFinset ρ s (realize b z) := by
  ext y
  simp only [neighbors, List.mem_toFinset, List.mem_map, mem_neighborsF, Finset.mem_filter,
    Finset.mem_erase]
  constructor
  · rintro ⟨x, ⟨hxX, hxz, hs⟩, rfl⟩
    refine ⟨⟨fun h => hxz (realize_injective hbli h), x, hxX, rfl⟩, ?_⟩
    rw [← realize_corrF hb hρ]
    exact_mod_cast hs
  · rintro ⟨⟨hyz, x, hxX, rfl⟩, hs⟩
    refine ⟨x, ⟨hxX, fun h => hyz (congrArg (realize b) h), ?_⟩, rfl⟩
    rw [← realize_corrF hb hρ] at hs
    exact_mod_cast hs

/-- The number of realized points of a duplicate-free list is its length. -/
theorem card_toFinset_map (hbli : LinearIndependent ℝ b) {X : List (Vec n)} (hX : X.Nodup) :
    (X.map (realize b)).toFinset.card = X.length := by
  rw [List.toFinset_card_of_nodup (hX.map (realize_injective hbli)), List.length_map]

/-- **Neighbor counts.** `neighborCountF` realizes `n_z(a)`. -/
theorem neighborCountF_eq (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ))
    (hbli : LinearIndependent ℝ b) (hρ : ρ ^ 2 = rho2) {X : List (Vec n)} (hX : X.Nodup)
    (z : Vec n) (a : ℚ) :
    neighborCountF G X rho2 z a =
      neighborCount (X.map (realize b)).toFinset (corr ρ) (realize b z) a := by
  rw [← card_neighbors, ← toFinset_map_neighborsF hb hbli hρ X a z,
    card_toFinset_map hbli (nodup_neighborsF hX a z)]
  rfl

/-- The quota of the realized configuration is `shellQuotaF`. -/
theorem shellQuota_eq (hbli : LinearIndependent ℝ b) {X : List (Vec n)} (hX : X.Nodup) :
    shellQuota (X.map (realize b)).toFinset = shellQuotaF X := by
  rw [shellQuota, shellQuotaF, card_toFinset_map hbli hX]

/-- The candidate values of `thresholdF` realize the candidate set of the Layer-2 quantile. -/
theorem image_thresholdCandidatesF (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ))
    (hbli : LinearIndependent ℝ b) (hρ : ρ ^ 2 = rho2) {X : List (Vec n)} (hX : X.Nodup) :
    (fun a : ℚ => (a : ℝ)) '' {a | a ∈ thresholdCandidatesF G X rho2} =
      quantileSet (X.map (realize b)).toFinset (corr ρ)
        (shellQuota (X.map (realize b)).toFinset) := by
  rw [shellQuota_eq hbli hX]
  ext y
  constructor
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨z, hz, x, hx, hxz, rfl, hq⟩ := mem_thresholdCandidatesF.1 ha
    refine ⟨realize b z, List.mem_toFinset.2 (List.mem_map.2 ⟨z, hz, rfl⟩), realize b x,
      Finset.mem_erase.2 ⟨fun h => hxz (realize_injective hbli h),
        List.mem_toFinset.2 (List.mem_map.2 ⟨x, hx, rfl⟩)⟩, realize_corrF hb hρ z x, ?_⟩
    rw [← neighborCountF_eq hb hbli hρ hX]
    exact hq
  · rintro ⟨z', hz', x', hx', rfl, hq⟩
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hz')
    obtain ⟨hx'z, hx'X⟩ := Finset.mem_erase.1 hx'
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hx'X)
    refine ⟨corrF G rho2 z x, mem_thresholdCandidatesF.2
      ⟨z, hz, x, hx, fun h => hx'z (congrArg (realize b) h), rfl, ?_⟩, realize_corrF hb hρ z x⟩
    rw [neighborCountF_eq hb hbli hρ hX, realize_corrF hb hρ]
    exact hq

/-- **Threshold, Eq. (6).** The rational threshold realizes the Layer-2 threshold `s_h` of the
realized configuration. No hypothesis on the window is needed: when no entry qualifies, both
sides are `0`. -/
theorem realize_thresholdF (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ))
    (hbli : LinearIndependent ℝ b) (hρ : ρ ^ 2 = rho2) {X : List (Vec n)} (hX : X.Nodup) :
    (thresholdF G X rho2 : ℝ) = threshold (X.map (realize b)).toFinset ρ := by
  rw [threshold, quantile_eq_sSup_quantileSet, ← image_thresholdCandidatesF hb hbli hρ hX,
    thresholdF]
  rcases h : (thresholdCandidatesF G X rho2).max? with _ | m
  · rw [List.max?_eq_none_iff] at h
    simp only [h, List.not_mem_nil, Set.ofPred_false, Set.image_empty, Real.sSup_empty,
      Option.getD_none, Rat.cast_zero]
  · obtain ⟨hm, hle⟩ := List.max?_eq_some_iff.1 h
    rw [Option.getD_some]
    symm
    refine IsGreatest.csSup_eq ⟨⟨m, hm, rfl⟩, ?_⟩
    rintro _ ⟨a, ha, rfl⟩
    exact Rat.cast_le.2 (hle a ha)

/-- **Threshold**, with `ρ = √rho2`. -/
theorem realize_thresholdF_sqrt (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ))
    (hbli : LinearIndependent ℝ b) (h : 0 ≤ rho2) {X : List (Vec n)} (hX : X.Nodup) :
    (thresholdF G X rho2 : ℝ) = threshold (X.map (realize b)).toFinset (Real.sqrt rho2) :=
  realize_thresholdF hb hbli (sqrt_rho2_sq h) hX

/-- **Eligible pivots.** At the threshold, the realized eligible list is the Layer-2 set `Z`. -/
theorem toFinset_map_eligibleF (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ))
    (hbli : LinearIndependent ℝ b) (hρ : ρ ^ 2 = rho2) {X : List (Vec n)} (hX : X.Nodup)
    {s : ℚ} (hs : (s : ℝ) = threshold (X.map (realize b)).toFinset ρ) :
    ((eligibleF G X rho2 s).map (realize b)).toFinset =
      eligible (X.map (realize b)).toFinset ρ := by
  ext y
  simp only [eligible, List.mem_toFinset, List.mem_map, mem_eligibleF, Finset.mem_filter]
  rw [shellQuota_eq hbli hX, ← hs]
  constructor
  · rintro ⟨z, ⟨hz, hq⟩, rfl⟩
    refine ⟨⟨z, hz, rfl⟩, ?_⟩
    rw [← neighborCountF_eq hb hbli hρ hX]
    exact hq
  · rintro ⟨⟨z, hz, rfl⟩, hq⟩
    refine ⟨z, ⟨hz, ?_⟩, rfl⟩
    rw [neighborCountF_eq hb hbli hρ hX]
    exact hq

/-- **Stars.** At the threshold, the realized star list is the Layer-2 star `{z} ∪ N_z`. -/
theorem toFinset_map_starF (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ))
    (hbli : LinearIndependent ℝ b) (hρ : ρ ^ 2 = rho2) (X : List (Vec n)) {s : ℚ}
    (hs : (s : ℝ) = threshold (X.map (realize b)).toFinset ρ) (z : Vec n) :
    ((starF G X rho2 s z).map (realize b)).toFinset =
      star (X.map (realize b)).toFinset ρ (realize b z) := by
  rw [starF, List.map_cons, List.toFinset_cons, toFinset_map_neighborsF hb hbli hρ, star, hs]

/-- **Exact levels.** The realized level list is the Layer-2 level `{x ≠ z : t(z, x) = a}`. -/
theorem toFinset_map_levelF (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ))
    (hbli : LinearIndependent ℝ b) (hρ : ρ ^ 2 = rho2) (X : List (Vec n)) (a : ℚ) (z : Vec n) :
    ((levelF G X rho2 a z).map (realize b)).toFinset =
      level (X.map (realize b)).toFinset ρ a (realize b z) := by
  ext y
  simp only [level, List.mem_toFinset, List.mem_map, mem_levelF, Finset.mem_filter,
    Finset.mem_erase]
  constructor
  · rintro ⟨x, ⟨hxX, hxz, ha⟩, rfl⟩
    refine ⟨⟨fun h => hxz (realize_injective hbli h), x, hxX, rfl⟩, ?_⟩
    rw [← realize_corrF hb hρ, ha]
  · rintro ⟨⟨hyz, x, hxX, rfl⟩, ha⟩
    refine ⟨x, ⟨hxX, fun h => hyz (congrArg (realize b) h), ?_⟩, rfl⟩
    rw [← realize_corrF hb hρ] at ha
    exact_mod_cast ha

/-- **Levels of a pivot (Step 5).** The values listed by `levelValuesF` are exactly the `a ≥ s`
whose Layer-2 level is nonempty. -/
theorem mem_levelValuesF_iff (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ))
    (hbli : LinearIndependent ℝ b) (hρ : ρ ^ 2 = rho2) (X : List (Vec n)) (s a : ℚ)
    (z : Vec n) :
    a ∈ levelValuesF G X rho2 s z ↔
      s ≤ a ∧ (level (X.map (realize b)).toFinset ρ a (realize b z)).Nonempty := by
  simp only [mem_levelValuesF, ← toFinset_map_levelF hb hbli hρ, List.toFinset_nonempty_iff,
    ne_eq, List.map_eq_nil_iff]

/-- **Neighbors**, with `ρ = √rho2`. -/
theorem toFinset_map_neighborsF_sqrt (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ))
    (hbli : LinearIndependent ℝ b) (h : 0 ≤ rho2) (X : List (Vec n)) (s : ℚ) (z : Vec n) :
    ((neighborsF G X rho2 s z).map (realize b)).toFinset =
      neighbors (X.map (realize b)).toFinset (Real.sqrt rho2) s (realize b z) :=
  toFinset_map_neighborsF hb hbli (sqrt_rho2_sq h) X s z

/-- **Neighbor counts**, with `ρ = √rho2`. -/
theorem neighborCountF_eq_sqrt (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ))
    (hbli : LinearIndependent ℝ b) (h : 0 ≤ rho2) {X : List (Vec n)} (hX : X.Nodup)
    (z : Vec n) (a : ℚ) :
    neighborCountF G X rho2 z a =
      neighborCount (X.map (realize b)).toFinset (corr (Real.sqrt rho2)) (realize b z) a :=
  neighborCountF_eq hb hbli (sqrt_rho2_sq h) hX z a

/-- **Eligible pivots**, with `ρ = √rho2` and the threshold `s = thresholdF G X rho2`. -/
theorem toFinset_map_eligibleF_sqrt (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ))
    (hbli : LinearIndependent ℝ b) (h : 0 ≤ rho2) {X : List (Vec n)} (hX : X.Nodup) :
    ((eligibleF G X rho2 (thresholdF G X rho2)).map (realize b)).toFinset =
      eligible (X.map (realize b)).toFinset (Real.sqrt rho2) :=
  toFinset_map_eligibleF hb hbli (sqrt_rho2_sq h) hX (realize_thresholdF_sqrt hb hbli h hX)

/-- **Stars**, with `ρ = √rho2` and the threshold `s = thresholdF G X rho2`. -/
theorem toFinset_map_starF_sqrt (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ))
    (hbli : LinearIndependent ℝ b) (h : 0 ≤ rho2) {X : List (Vec n)} (hX : X.Nodup)
    (z : Vec n) :
    ((starF G X rho2 (thresholdF G X rho2) z).map (realize b)).toFinset =
      star (X.map (realize b)).toFinset (Real.sqrt rho2) (realize b z) :=
  toFinset_map_starF hb hbli (sqrt_rho2_sq h) X (realize_thresholdF_sqrt hb hbli h hX) z

/-- **Exact levels**, with `ρ = √rho2`. -/
theorem toFinset_map_levelF_sqrt (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ))
    (hbli : LinearIndependent ℝ b) (h : 0 ≤ rho2) (X : List (Vec n)) (a : ℚ) (z : Vec n) :
    ((levelF G X rho2 a z).map (realize b)).toFinset =
      level (X.map (realize b)).toFinset (Real.sqrt rho2) a (realize b z) :=
  toFinset_map_levelF hb hbli (sqrt_rho2_sq h) X a z

end Realization

/-! ### Centering (Lemma 4) -/

section Centering

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Module ℚ E] [IsScalarTower ℚ ℝ E] [DecidableEq E] {Q : Submodule ℚ E}
  {b : Fin n → E} {G : Matrix (Fin n) (Fin n) ℚ} {rho2 : ℚ} {ρ : ℝ}

omit [FiniteDimensional ℝ E] [Module ℚ E] [IsScalarTower ℚ ℝ E] [DecidableEq E] in
/-- The span of the realizations of a list, as `realize_projF` states it. -/
theorem range_realize_get (b : Fin n → E) (V : List (Vec n)) :
    Set.range (fun i : Fin V.length => realize b (V.get i)) = realize b '' {v | v ∈ V} := by
  rw [← Set.range_list_get, ← Set.range_comp]
  rfl

omit [FiniteDimensional ℝ E] [Module ℚ E] [IsScalarTower ℚ ℝ E] [DecidableEq E] in
/-- Equal subspaces have equal orthogonal projections (whatever the instances). -/
theorem starProjection_congr_of_eq {U V : Submodule ℝ E} [U.HasOrthogonalProjection]
    [V.HasOrthogonalProjection] (h : U = V) (x : E) : U.starProjection x = V.starProjection x := by
  subst h
  rfl

/-- **Centering (Lemma 4).** The rational center realizes the center `o_F = π_{aff F}(0)` of the
realized set. -/
theorem realize_centerF (hQ : IsRationalForm Q) (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ))
    (hbQ : ∀ i, b i ∈ Q) (F : List (Vec n)) :
    realize b (centerF G F) = center (F.map (realize b)).toFinset := by
  cases F with
  | nil => simp [centerF, realize_zero, center_empty]
  | cons x₀ F =>
    have hx₀ : realize b x₀ ∈ ((x₀ :: F).map (realize b)).toFinset :=
      List.mem_toFinset.2 (List.mem_map.2 ⟨x₀, List.mem_cons_self, rfl⟩)
    have hspan : span ℝ (Set.range fun i : Fin ((x₀ :: F).map (· - x₀)).length =>
        realize b (((x₀ :: F).map (· - x₀)).get i)) =
          direction ((x₀ :: F).map (realize b)).toFinset := by
      rw [range_realize_get, direction,
        vectorSpan_eq_span_vsub_set_right ℝ (Finset.mem_coe.2 hx₀)]
      congr 1
      ext y
      simp only [Set.mem_image, Set.mem_ofPred_eq, Finset.mem_coe, List.mem_toFinset,
        List.mem_map, vsub_eq_sub]
      constructor
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨realize b x, ⟨x, hx, rfl⟩, (realize_sub b x x₀).symm⟩
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨x - x₀, ⟨x, hx, rfl⟩, realize_sub b x x₀⟩
    rw [center_eq_of_mem hx₀, centerF, realize_sub, realize_projF hQ hb hbQ,
      starProjection_congr_of_eq hspan]

/-- **Centering (Lemma 4).** The realized translate is the Layer-2 centered set `F − o_F`. -/
theorem toFinset_map_centeredF (hQ : IsRationalForm Q) (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ))
    (hbQ : ∀ i, b i ∈ Q) (F : List (Vec n)) :
    ((centeredF G F).map (realize b)).toFinset = centered (F.map (realize b)).toFinset := by
  ext y
  rw [mem_centered_iff]
  simp only [centeredF, List.map_map, List.mem_toFinset, List.mem_map, Function.comp_apply,
    realize_sub, realize_centerF hQ hb hbQ]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, (sub_add_cancel _ _).symm⟩
  · rintro ⟨x, hx, hxy⟩
    exact ⟨x, hx, by rw [hxy, add_sub_cancel_right]⟩

/-- **Centered radius (§3).** The radius `(ρ² − ‖o_F‖²)^{1/2}` of `F − o_F` is the square root of
the rational `centeredRho2F G F rho2 = rho2 − o_Fᵀ G o_F`. -/
theorem centeredRadius_eq_sqrt (hQ : IsRationalForm Q) (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ))
    (hbQ : ∀ i, b i ∈ Q) (hρ : ρ ^ 2 = rho2) (F : List (Vec n)) :
    centeredRadius (F.map (realize b)).toFinset ρ = Real.sqrt (centeredRho2F G F rho2) := by
  rw [centeredRadius, ← realize_centerF hQ hb hbQ, norm_sq_realize_eq_form hb, hρ, centeredRho2F,
    Rat.cast_sub]

/-- **Centered radius**, with `ρ = √rho2`. -/
theorem centeredRadius_sqrt_eq (hQ : IsRationalForm Q)
    (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ)) (hbQ : ∀ i, b i ∈ Q) (h : 0 ≤ rho2)
    (F : List (Vec n)) :
    centeredRadius (F.map (realize b)).toFinset (Real.sqrt rho2) =
      Real.sqrt (centeredRho2F G F rho2) :=
  centeredRadius_eq_sqrt hQ hb hbQ (sqrt_rho2_sq h) F

omit [DecidableEq E] in
/-- **`F − o_F` is again spherical (§3, after Lemma 4).** If every point of `F` has
`xᵀ G x = rho2`, then every point `y` of `F − o_F` has `yᵀ G y = rho2 − o_Fᵀ G o_F`. -/
theorem form_of_mem_centeredF (hQ : IsRationalForm Q) (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ))
    (hbQ : ∀ i, b i ∈ Q) {F : List (Vec n)} (hF : ∀ x ∈ F, form G x x = rho2) {y : Vec n}
    (hy : y ∈ centeredF G F) : form G y y = centeredRho2F G F rho2 := by
  classical
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
  have hxr : realize b x ∈ (F.map (realize b)).toFinset :=
    List.mem_toFinset.2 (List.mem_map.2 ⟨x, hx, rfl⟩)
  have h := norm_sub_center_sq hxr
  rw [← realize_centerF hQ hb hbQ, ← realize_sub, norm_sq_realize_eq_form hb,
    norm_sq_realize_eq_form hb, norm_sq_realize_eq_form hb, hF x hx] at h
  rw [centeredRho2F]
  exact_mod_cast h

omit [DecidableEq E] in
/-- For a nonempty spherical list the centered squared radius is nonnegative. -/
theorem centeredRho2F_nonneg (hQ : IsRationalForm Q) (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ))
    (hbQ : ∀ i, b i ∈ Q) {F : List (Vec n)} (hF : ∀ x ∈ F, form G x x = rho2) (hne : F ≠ []) :
    0 ≤ centeredRho2F G F rho2 := by
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hne
  have hy : x - centerF G F ∈ centeredF G F := List.mem_map.2 ⟨x, hx, rfl⟩
  rw [← form_of_mem_centeredF hQ hb hbQ hF hy]
  have h := norm_sq_realize_eq_form hb (x - centerF G F)
  have h0 : (0 : ℝ) ≤ form G (x - centerF G F) (x - centerF G F) := h ▸ sq_nonneg _
  exact_mod_cast h0

/-- **Centered radius.** For a nonempty spherical list `F` (all `xᵀ G x = rho2`), the centered
radius squares to `centeredRho2F G F rho2`; so `(centeredF G F, centeredRho2F G F rho2)` is again
a configuration realized with radius `centeredRadius`. -/
theorem centeredRadius_sq_eq (hQ : IsRationalForm Q) (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ))
    (hbQ : ∀ i, b i ∈ Q) (hρ : ρ ^ 2 = rho2) {F : List (Vec n)}
    (hF : ∀ x ∈ F, form G x x = rho2) (hne : F ≠ []) :
    centeredRadius (F.map (realize b)).toFinset ρ ^ 2 = centeredRho2F G F rho2 := by
  rw [centeredRadius_eq_sqrt hQ hb hbQ hρ, Real.sq_sqrt]
  exact_mod_cast centeredRho2F_nonneg hQ hb hbQ hF hne

/-- **Threshold of a centered subset (Lemma 6).** For a nonempty duplicate-free spherical list
`F`, the rational threshold of the configuration `(centeredF G F, centeredRho2F G F rho2)` is the
Layer-2 threshold of `F − o_F` with the radius `centeredRadius`. -/
theorem realize_thresholdF_centeredF (hQ : IsRationalForm Q)
    (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ)) (hbQ : ∀ i, b i ∈ Q) (hbli : LinearIndependent ℝ b)
    (hρ : ρ ^ 2 = rho2) {F : List (Vec n)} (hFn : F.Nodup) (hF : ∀ x ∈ F, form G x x = rho2)
    (hne : F ≠ []) :
    (thresholdF G (centeredF G F) (centeredRho2F G F rho2) : ℝ) =
      threshold (centered (F.map (realize b)).toFinset)
        (centeredRadius (F.map (realize b)).toFinset ρ) := by
  rw [realize_thresholdF hb hbli (centeredRadius_sq_eq hQ hb hbQ hρ hF hne) (nodup_centeredF hFn),
    toFinset_map_centeredF hQ hb hbQ]

end Centering

end SingleExponentialLIP.Algorithm
