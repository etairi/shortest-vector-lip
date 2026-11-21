import SingleExponentialLIP.Geometry.Centering
import SingleExponentialLIP.Geometry.Packing

/-!
# Shortest shells (§1, §1.2 and Lemma 2)

For a lattice `K` of positive rank the paper puts `λ₁(K) = min_{v ∈ K∖{0}} ‖v‖`,
`X(K) = Min(K) = {v ∈ K : ‖v‖ = λ₁(K)}` (the *shortest shell*) and `V(K) = ⟨X(K)⟩`.

Here a lattice is an additive subgroup `K` of a real inner product space whose intersection with
every ball is finite (`SingleExponentialLIP.LocallyFinite`); every discrete subgroup of a
finite-dimensional space, in particular every lattice of the paper and every projection
`π_{V⊥} K` arising in Algorithm 1.1, has this property. This module proves:

* `λ₁(K)` is positive and attained (`exists_mem_norm_eq_minNorm`);
* `X(K)` is finite, symmetric under negation, and its points are pairwise at distance at least
  `λ₁(K)`, so it satisfies the hypotheses (5) of §3 with `ρ = λ₁(K)` and contains `0` in its affine
  span;
* the first step of the proof of Lemma 2: a shortest vector `v` is strictly shorter than every
  `w ≡ v (mod 2K)` with `w ≠ ±v` (`norm_lt_of_sub_mem_two`), so `±v` are the only shortest
  representatives of their class. By Voronoi's criterion this makes `v` a relevant vector.

## Main definitions

* `SingleExponentialLIP.LocallyFinite`: finitely many lattice points in every ball.
* `SingleExponentialLIP.minNorm`: `λ₁(K)`.
* `SingleExponentialLIP.shortestShell`: `X(K)` as a `Finset`.
-/

namespace SingleExponentialLIP

open scoped RealInnerProductSpace
open Submodule

section Normed

variable {E : Type*} [NormedAddCommGroup E]

/-- An additive subgroup with finitely many points in every closed ball about the origin. -/
def LocallyFinite (K : AddSubgroup E) : Prop :=
  ∀ R : ℝ, {v : E | v ∈ K ∧ ‖v‖ ≤ R}.Finite

/-- `λ₁(K)`: the least norm of a nonzero element. -/
noncomputable def minNorm (K : AddSubgroup E) : ℝ :=
  sInf {r : ℝ | ∃ v ∈ K, v ≠ 0 ∧ ‖v‖ = r}

theorem minNorm_le {K : AddSubgroup E} {v : E} (hv : v ∈ K) (hv0 : v ≠ 0) :
    minNorm K ≤ ‖v‖ :=
  csInf_le ⟨0, by rintro r ⟨u, -, -, rfl⟩; exact norm_nonneg u⟩ ⟨v, hv, hv0, rfl⟩

/-- In a locally finite subgroup with a nonzero element, `λ₁(K)` is attained. -/
theorem exists_mem_norm_eq_minNorm {K : AddSubgroup E} (hK : LocallyFinite K)
    (hne : ∃ v ∈ K, v ≠ 0) : ∃ v ∈ K, v ≠ 0 ∧ ‖v‖ = minNorm K := by
  obtain ⟨v₀, hv₀, hv₀0⟩ := hne
  let S : Set E := {v : E | v ∈ K ∧ ‖v‖ ≤ ‖v₀‖} ∩ {v | v ≠ 0}
  have hS : S.Finite := (hK ‖v₀‖).subset Set.inter_subset_left
  have hv₀S : v₀ ∈ S := ⟨⟨hv₀, le_rfl⟩, hv₀0⟩
  obtain ⟨v, ⟨⟨hvK, hvle⟩, hv0⟩, hmin⟩ := Set.exists_min_image S norm hS ⟨v₀, hv₀S⟩
  refine ⟨v, hvK, hv0, le_antisymm ?_ (minNorm_le hvK hv0)⟩
  unfold minNorm
  refine le_csInf ⟨‖v₀‖, v₀, hv₀, hv₀0, rfl⟩ ?_
  rintro _ ⟨u, huK, hu0, rfl⟩
  by_contra hlt
  rw [not_le] at hlt
  exact absurd (hmin u ⟨⟨huK, hlt.le.trans hvle⟩, hu0⟩) (not_le.2 hlt)

/-- `λ₁(K) > 0` for a locally finite subgroup with a nonzero element. -/
theorem minNorm_pos {K : AddSubgroup E} (hK : LocallyFinite K) (hne : ∃ v ∈ K, v ≠ 0) :
    0 < minNorm K := by
  obtain ⟨v, -, hv0, hv⟩ := exists_mem_norm_eq_minNorm hK hne
  rw [← hv]
  exact norm_pos_iff.2 hv0

theorem finite_shortestShellSet (K : AddSubgroup E) (hK : LocallyFinite K) :
    {v : E | v ∈ K ∧ v ≠ 0 ∧ ‖v‖ = minNorm K}.Finite :=
  (hK (minNorm K)).subset fun _ hv => ⟨hv.1, hv.2.2.le⟩

/-- The shortest shell `X(K)` as a finite set (empty when `K` has no nonzero element). -/
noncomputable def shortestShell (K : AddSubgroup E) (hK : LocallyFinite K) : Finset E :=
  (finite_shortestShellSet K hK).toFinset

theorem mem_shortestShell {K : AddSubgroup E} {hK : LocallyFinite K} {v : E} :
    v ∈ shortestShell K hK ↔ v ∈ K ∧ v ≠ 0 ∧ ‖v‖ = minNorm K := by
  simp [shortestShell]

theorem shortestShell_nonempty {K : AddSubgroup E} (hK : LocallyFinite K)
    (hne : ∃ v ∈ K, v ≠ 0) : (shortestShell K hK).Nonempty := by
  obtain ⟨v, hvK, hv0, hv⟩ := exists_mem_norm_eq_minNorm hK hne
  exact ⟨v, mem_shortestShell.2 ⟨hvK, hv0, hv⟩⟩

theorem neg_mem_shortestShell {K : AddSubgroup E} {hK : LocallyFinite K} {v : E}
    (hv : v ∈ shortestShell K hK) : -v ∈ shortestShell K hK := by
  rw [mem_shortestShell] at hv ⊢
  exact ⟨K.neg_mem hv.1, neg_ne_zero.2 hv.2.1, by rw [norm_neg]; exact hv.2.2⟩

/-- Distinct shortest vectors are at distance at least `λ₁(K)` (§1.2). -/
theorem minNorm_le_norm_sub {K : AddSubgroup E} {hK : LocallyFinite K} {x y : E}
    (hx : x ∈ shortestShell K hK) (hy : y ∈ shortestShell K hK) (hxy : x ≠ y) :
    minNorm K ≤ ‖x - y‖ :=
  minNorm_le (K.sub_mem (mem_shortestShell.1 hx).1 (mem_shortestShell.1 hy).1)
    (sub_ne_zero.2 hxy)

end Normed

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Lemma 2, cardinality.** `|X(K)| ≤ 3^{dim V(K)}`: the shortest vectors lie on the sphere of
radius `λ₁(K)` and are pairwise at distance at least `λ₁(K)`. -/
theorem card_shortestShell_le {K : AddSubgroup E} (hK : LocallyFinite K)
    (hne : ∃ v ∈ K, v ≠ 0) :
    (shortestShell K hK).card ≤
      3 ^ Module.finrank ℝ (span ℝ (shortestShell K hK : Set E)) :=
  card_le_three_pow_finrank_span _ (minNorm_pos hK hne)
    (fun _ hx => (mem_shortestShell.1 hx).2.2)
    (fun _ hx _ hy hxy => minNorm_le_norm_sub hx hy hxy)

/-- A nonempty symmetric set contains the origin in its affine span; in particular the
shortest shell satisfies `0 ∈ aff X` of (5). -/
theorem zero_mem_affineSpan_of_neg_mem {X : Finset E} (hne : X.Nonempty)
    (hneg : ∀ x ∈ X, -x ∈ X) : (0 : E) ∈ affineSpan ℝ (X : Set E) := by
  obtain ⟨x, hx⟩ := hne
  have h1 : x ∈ affineSpan ℝ (X : Set E) := subset_affineSpan ℝ _ (Finset.mem_coe.2 hx)
  have h2 : -x ∈ affineSpan ℝ (X : Set E) :=
    subset_affineSpan ℝ _ (Finset.mem_coe.2 (hneg x hx))
  have h := AffineMap.lineMap_mem (1 / 2 : ℝ) h1 h2
  have : AffineMap.lineMap x (-x) (1 / 2 : ℝ) = (0 : E) := by
    rw [AffineMap.lineMap_apply]
    simp only [vsub_eq_sub, vadd_eq_add]
    rw [show -x - x = (-2 : ℝ) • x by rw [neg_smul, two_smul]; abel, smul_smul]
    norm_num
  rwa [this] at h

theorem zero_mem_affineSpan_shortestShell {K : AddSubgroup E} (hK : LocallyFinite K)
    (hne : ∃ v ∈ K, v ≠ 0) : (0 : E) ∈ affineSpan ℝ (shortestShell K hK : Set E) :=
  zero_mem_affineSpan_of_neg_mem (shortestShell_nonempty hK hne)
    (fun _ hx => neg_mem_shortestShell hx)

/-- The center of a nonempty symmetric shell is `0`. -/
theorem center_shortestShell {K : AddSubgroup E} (hK : LocallyFinite K)
    (hne : ∃ v ∈ K, v ≠ 0) : center (shortestShell K hK) = 0 :=
  (eq_center_of_mem (zero_mem_affineSpan_shortestShell hK hne) (zero_mem _)).symm

/-- **Lemma 2, first step.** Let `v` be a shortest nonzero vector of `K` and `w ∈ K` with
`w ≡ v (mod 2K)` and `w ≠ ±v`. Then `‖v‖ < ‖w‖`: otherwise the nonzero lattice vectors
`(v ± w)/2` would satisfy `2 λ₁² ≤ ‖(v+w)/2‖² + ‖(v−w)/2‖² = (‖v‖² + ‖w‖²)/2 ≤ λ₁²`. -/
theorem norm_lt_of_sub_mem_two {K : AddSubgroup E} {v w u : E} (hvK : v ∈ K)
    (hv : ∀ x ∈ K, x ≠ 0 → ‖v‖ ≤ ‖x‖) (huK : u ∈ K) (hwvu : w - v = (2 : ℝ) • u)
    (hwv : w ≠ v) (hwnv : w ≠ -v) : ‖v‖ < ‖w‖ := by
  -- `(w - v)/2 = u` and `(w + v)/2 = v + u` are nonzero elements of `K`
  have hu0 : u ≠ 0 := by
    rintro rfl
    apply hwv
    rw [smul_zero, sub_eq_zero] at hwvu
    exact hwvu
  have hvu0 : v + u ≠ 0 := by
    intro h
    apply hwnv
    have hw : w = v + (2 : ℝ) • u := by rw [← hwvu]; abel
    rw [hw, two_smul, eq_neg_iff_add_eq_zero]
    calc v + (u + u) + v = (2 : ℝ) • (v + u) := by rw [two_smul]; abel
      _ = 0 := by rw [h, smul_zero]
  have h1 := hv u huK hu0
  have h2 := hv (v + u) (K.add_mem hvK huK) hvu0
  -- parallelogram law: ‖v + u‖² + ‖u‖² relates to ‖v‖² and ‖w‖²
  have hw : w = v + (2 : ℝ) • u := by rw [← hwvu]; abel
  have hpar : ‖v + u‖ ^ 2 + ‖u‖ ^ 2 = (‖v‖ ^ 2 + ‖w‖ ^ 2) / 2 := by
    rw [hw]
    have e1 : ‖v + u‖ ^ 2 = ‖v‖ ^ 2 + 2 * ⟪v, u⟫ + ‖u‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
        ← real_inner_self_eq_norm_sq]
      rw [inner_add_left, inner_add_right, inner_add_right, real_inner_comm u v]
      ring
    have e2 : ‖v + (2 : ℝ) • u‖ ^ 2 = ‖v‖ ^ 2 + 4 * ⟪v, u⟫ + 4 * ‖u‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
        ← real_inner_self_eq_norm_sq]
      rw [inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left,
        real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_comm u v]
      ring
    rw [e1, e2]
    ring
  by_contra hle
  rw [not_lt] at hle
  have hv0 : 0 ≤ ‖v‖ := norm_nonneg v
  have hw2 : ‖w‖ ^ 2 ≤ ‖v‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg w) hle 2
  have hvu2 : ‖v‖ ^ 2 ≤ ‖v + u‖ ^ 2 := pow_le_pow_left₀ hv0 h2 2
  have hu2 : ‖u‖ ^ 2 ≤ 0 := by linarith
  have hupos : 0 < ‖u‖ := norm_pos_iff.2 hu0
  nlinarith

end SingleExponentialLIP
