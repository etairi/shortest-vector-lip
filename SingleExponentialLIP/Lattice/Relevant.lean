import SingleExponentialLIP.Lattice.Restriction

/-!
# Voronoi-relevant vectors (Lemma 2 and Theorem 2)

The proof of Theorem 2 (Filtering by a lattice) reduces the lattice filter
`{u ∈ aG : uK = K'}` to a point filter through the set `V(K)` of Voronoi-relevant vectors: an
isometry `u` of the real spans satisfies `uK = K'` exactly when `uV(K) = V(K')`, because
`uV(K) = V(uK)` and `ℤ V(K) = K`. The proof of Lemma 2 identifies relevant vectors through
Voronoi's facet criterion: `v ∈ K` is relevant iff `±v` are the only shortest vectors of the
coset `v + 2K`. Here this criterion is the definition (`SingleExponentialLIP.IsRelevant`); the
facet description is not formalized.

For a locally finite subgroup `K` (`SingleExponentialLIP.LocallyFinite`) this module proves:

* every shortest vector is relevant (`isRelevant_of_mem_shortestShell`, first step of the
  proof of Lemma 2);
* the relevant vectors generate `K` (`closure_relevant`, `ℤ V(K) = K` in the proof of
  Theorem 2). A nonzero `x ∈ K` that is not relevant has some `w = x + 2u ≠ ±x` with
  `‖w‖ ≤ ‖x‖`. Then `x = (x + u) + (-u)` is a sum of two nonzero lattice vectors with
  `‖x + u‖² + ‖u‖² = (‖x‖² + ‖w‖²)/2 ≤ ‖x‖²`, so both are strictly shorter than `x`, and
  strong induction on the norm applies;
* isometries of lattices carry relevant vectors onto relevant vectors (`carries_relevant`),
  hence the **reduction of Theorem 2 to points** (`carries_iff_carries_relevant`):
  `uK = K' ⇔ uV(K) = V(K')`;
* the relevant vectors form a finite set (`finite_relevant`). A relevant vector is a shortest
  vector of its coset modulo `2K`. Rounding coordinates against a finite spanning set
  `s ⊆ K` of the real span produces a vector of the coset of norm at most `∑_{b ∈ s} ‖b‖`,
  so all relevant vectors lie in a fixed ball. Finite generation of `K` is not needed.

## Main definitions

* `SingleExponentialLIP.IsRelevant`: Voronoi's criterion for relevant vectors.
-/

namespace SingleExponentialLIP

open scoped RealInnerProductSpace
open Submodule

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Voronoi's criterion, taken as the definition of a relevant vector: `v ∈ K` is nonzero and
`±v` are the only vectors of norm at most `‖v‖` in the coset `v + 2K`. -/
def IsRelevant (K : AddSubgroup E) (v : E) : Prop :=
  v ∈ K ∧ v ≠ 0 ∧ ∀ w ∈ K, (∃ u ∈ K, w - v = (2 : ℝ) • u) → ‖w‖ ≤ ‖v‖ → w = v ∨ w = -v

omit [FiniteDimensional ℝ E] in
/-- Every shortest vector is relevant (first step of the proof of Lemma 2). -/
theorem isRelevant_of_mem_shortestShell {K : AddSubgroup E} {hK : LocallyFinite K} {v : E}
    (hv : v ∈ shortestShell K hK) : IsRelevant K v := by
  obtain ⟨hvK, hv0, hvn⟩ := mem_shortestShell.1 hv
  refine ⟨hvK, hv0, fun w _ hcos hwv => ?_⟩
  obtain ⟨u, huK, hwvu⟩ := hcos
  have hmin : ∀ x ∈ K, x ≠ 0 → ‖v‖ ≤ ‖x‖ := fun x hx hx0 => by
    rw [hvn]
    exact minNorm_le hx hx0
  by_contra h
  obtain ⟨h1, h2⟩ := not_or.1 h
  exact absurd hwv (not_le.2 (norm_lt_of_sub_mem_two hvK hmin huK hwvu h1 h2))

/-! ### The relevant vectors generate the lattice -/

omit [FiniteDimensional ℝ E] in
/-- The parallelogram law for `x = (x + u) + (-u)` and `w = x + 2u`:
`‖x + u‖² + ‖u‖² = (‖x‖² + ‖x + 2u‖²)/2`. -/
theorem norm_add_sq_add_norm_sq_eq_half (x u : E) :
    ‖x + u‖ ^ 2 + ‖u‖ ^ 2 = (‖x‖ ^ 2 + ‖x + (2 : ℝ) • u‖ ^ 2) / 2 := by
  have e1 : ‖x + u‖ ^ 2 = ‖x‖ ^ 2 + 2 * ⟪x, u⟫ + ‖u‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq]
    rw [inner_add_left, inner_add_right, inner_add_right, real_inner_comm u x]
    ring
  have e2 : ‖x + (2 : ℝ) • u‖ ^ 2 = ‖x‖ ^ 2 + 4 * ⟪x, u⟫ + 4 * ‖u‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq]
    rw [inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm u x]
    ring
  rw [e1, e2]
  ring

omit [FiniteDimensional ℝ E] in
/-- A nonzero lattice vector that is not relevant is the sum of two lattice vectors that are
both strictly shorter than it. -/
theorem exists_add_eq_of_not_isRelevant {K : AddSubgroup E} {x : E} (hx : x ∈ K) (hx0 : x ≠ 0)
    (hnr : ¬IsRelevant K x) :
    ∃ a ∈ K, ∃ b ∈ K, ‖a‖ < ‖x‖ ∧ ‖b‖ < ‖x‖ ∧ a + b = x := by
  -- a vector `w ≠ ±x` of the coset `x + 2K` with `‖w‖ ≤ ‖x‖`
  have hw : ∃ w ∈ K, (∃ u ∈ K, w - x = (2 : ℝ) • u) ∧ ‖w‖ ≤ ‖x‖ ∧ w ≠ x ∧ w ≠ -x := by
    by_contra hcon
    apply hnr
    refine ⟨hx, hx0, fun w hwK hcos hle => ?_⟩
    by_contra hpm
    exact hcon ⟨w, hwK, hcos, hle, fun h => hpm (Or.inl h), fun h => hpm (Or.inr h)⟩
  obtain ⟨w, -, ⟨u, huK, hwxu⟩, hle, hwx, hwnx⟩ := hw
  have hw : w = x + (2 : ℝ) • u := by rw [← hwxu]; abel
  have hu0 : u ≠ 0 := by
    rintro rfl
    apply hwx
    rw [smul_zero, sub_eq_zero] at hwxu
    exact hwxu
  have hxu0 : x + u ≠ 0 := by
    intro h
    apply hwnx
    rw [hw, two_smul, eq_neg_iff_add_eq_zero]
    calc x + (u + u) + x = (2 : ℝ) • (x + u) := by rw [two_smul]; abel
      _ = 0 := by rw [h, smul_zero]
  have hpar : ‖x + u‖ ^ 2 + ‖u‖ ^ 2 = (‖x‖ ^ 2 + ‖w‖ ^ 2) / 2 := by
    rw [hw]
    exact norm_add_sq_add_norm_sq_eq_half x u
  have hw2 : ‖w‖ ^ 2 ≤ ‖x‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg w) hle 2
  have hu2 : 0 < ‖u‖ ^ 2 := pow_pos (norm_pos_iff.2 hu0) 2
  have hxu2 : 0 < ‖x + u‖ ^ 2 := pow_pos (norm_pos_iff.2 hxu0) 2
  refine ⟨x + u, K.add_mem hx huK, -u, K.neg_mem huK, ?_, ?_, add_neg_cancel_right x u⟩
  · by_contra hlt
    rw [not_lt] at hlt
    have := pow_le_pow_left₀ (norm_nonneg x) hlt 2
    linarith
  · rw [norm_neg]
    by_contra hlt
    rw [not_lt] at hlt
    have := pow_le_pow_left₀ (norm_nonneg x) hlt 2
    linarith

omit [FiniteDimensional ℝ E] in
/-- **The relevant vectors generate the lattice** (`ℤ V(K) = K`, proof of Theorem 2). -/
theorem closure_relevant {K : AddSubgroup E} (hK : LocallyFinite K) :
    AddSubgroup.closure {v | IsRelevant K v} = K := by
  apply le_antisymm
  · rw [AddSubgroup.closure_le]
    intro v hv
    exact hv.1
  · -- strong induction on the number of lattice vectors strictly shorter than `x`
    let μ : E → ℕ := fun x => {y : E | y ∈ K ∧ ‖y‖ < ‖x‖}.ncard
    have hμ : ∀ x y : E, y ∈ K → ‖y‖ < ‖x‖ → μ y < μ x := by
      intro x y hy hyx
      refine Set.ncard_lt_ncard ⟨fun z hz => ⟨hz.1, hz.2.trans hyx⟩, fun hsub => ?_⟩
        ((hK ‖x‖).subset fun z hz => ⟨hz.1, hz.2.le⟩)
      exact lt_irrefl _ (hsub ⟨hy, hyx⟩).2
    intro x
    refine (InvImage.wf μ wellFounded_lt).induction x
      (C := fun x => x ∈ K → x ∈ AddSubgroup.closure {v | IsRelevant K v}) ?_
    intro x ih hx
    have ih' : ∀ y ∈ K, ‖y‖ < ‖x‖ → y ∈ AddSubgroup.closure {v | IsRelevant K v} :=
      fun y hy hyx => ih y (hμ x y hy hyx) hy
    by_cases hx0 : x = 0
    · rw [hx0]
      exact zero_mem _
    by_cases hrel : IsRelevant K x
    · exact AddSubgroup.subset_closure hrel
    obtain ⟨a, ha, b, hb, hax, hbx, hab⟩ := exists_add_eq_of_not_isRelevant hx hx0 hrel
    rw [← hab]
    exact add_mem (ih' a ha hax) (ih' b hb hbx)

/-! ### Isometries carry relevant vectors onto relevant vectors -/

omit [FiniteDimensional ℝ E] in
/-- For an isometry `u` of lattices `K → K'` and `x ∈ K`, `u x` is relevant in `K'` exactly
when `x` is relevant in `K`. -/
theorem isRelevant_apply_iff {K K' : AddSubgroup E}
    {u : SubIso (latticeSpan K) (latticeSpan K')} (hu : u ∈ latticeTransporter K K') {x : E}
    (hx : x ∈ K) : IsRelevant K' (u x) ↔ IsRelevant K x := by
  have hspan : ∀ {y : E}, y ∈ K → y ∈ latticeSpan K := fun hy => subset_span hy
  constructor
  · rintro ⟨-, hux0, hrel⟩
    refine ⟨hx, fun h => hux0 (by rw [h, u.map_zero]), fun w hwK hcos hwx => ?_⟩
    obtain ⟨t, htK, hwxt⟩ := hcos
    have hcos' : u w - u x = (2 : ℝ) • u t := by
      rw [← u.map_sub, hwxt, u.map_smul]
    have hle : ‖u w‖ ≤ ‖u x‖ := by
      rw [u.norm_map (hspan hwK), u.norm_map (hspan hx)]
      exact hwx
    rcases hrel (u w) (hu.mem hwK) ⟨u t, hu.mem htK, hcos'⟩ hle with h | h
    · exact Or.inl (u.injOn (hspan hwK) (hspan hx) h)
    · refine Or.inr (u.injOn (hspan hwK) (neg_mem (hspan hx)) ?_)
      rw [h, u.map_neg]
  · rintro ⟨-, hx0, hrel⟩
    refine ⟨hu.mem hx, fun h => hx0 ?_, fun w' hw'K hcos hwx' => ?_⟩
    · exact u.injOn (hspan hx) (zero_mem (latticeSpan K)) (by rw [h, u.map_zero])
    obtain ⟨t', ht'K, hwxt'⟩ := hcos
    obtain ⟨w, hwK, rfl⟩ := exists_preimage_of_mem_latticeTransporter hu hw'K
    obtain ⟨t, htK, rfl⟩ := exists_preimage_of_mem_latticeTransporter hu ht'K
    have hcos' : w - x = (2 : ℝ) • t := by
      apply u.injOn (sub_mem (hspan hwK) (hspan hx)) (smul_mem _ _ (hspan htK))
      rw [u.map_sub, u.map_smul]
      exact hwxt'
    have hle : ‖w‖ ≤ ‖x‖ := by
      rw [← u.norm_map (hspan hwK), ← u.norm_map (hspan hx)]
      exact hwx'
    rcases hrel w hwK ⟨t, htK, hcos'⟩ hle with h | h
    · left
      rw [h]
    · right
      rw [h, u.map_neg]

omit [FiniteDimensional ℝ E] in
/-- Isometries of lattices carry relevant vectors onto relevant vectors. -/
theorem carries_relevant {K K' : AddSubgroup E}
    {u : SubIso (latticeSpan K) (latticeSpan K')} (hu : u ∈ latticeTransporter K K') :
    u.Carries {v | IsRelevant K v} {v | IsRelevant K' v} := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (isRelevant_apply_iff hu hx.1).2 hx
  · intro hy
    obtain ⟨x, hxK, rfl⟩ := exists_preimage_of_mem_latticeTransporter hu hy.1
    exact ⟨x, (isRelevant_apply_iff hu hxK).1 hy, rfl⟩

omit [FiniteDimensional ℝ E] in
/-- An isometry of subspaces carrying `X` onto `X'` carries `ℤX` onto `ℤX'`. -/
theorem SubIso.Carries.addSubgroupClosure {V V' : Submodule ℝ E} {u : SubIso V V'}
    {X X' : Set E} (h : u.Carries X X') :
    u.Carries (AddSubgroup.closure X : Set E) (AddSubgroup.closure X' : Set E) := by
  have := AddMonoidHom.map_closure u.toLinearMap.toAddMonoidHom X
  unfold SubIso.Carries at h ⊢
  have h' : (u.toLinearMap.toAddMonoidHom : E → E) '' X = X' := h
  rw [h'] at this
  rw [← this]
  rfl

omit [FiniteDimensional ℝ E] in
/-- **Theorem 2, reduction to points.** An isometry of the real spans carries `K` onto `K'`
exactly when it carries the relevant vectors of `K` onto those of `K'`. -/
theorem carries_iff_carries_relevant {K K' : AddSubgroup E} (hK : LocallyFinite K)
    (hK' : LocallyFinite K') (u : SubIso (latticeSpan K) (latticeSpan K')) :
    u.Carries K K' ↔ u.Carries {v | IsRelevant K v} {v | IsRelevant K' v} := by
  constructor
  · intro h
    exact carries_relevant h
  · intro h
    have hcl := h.addSubgroupClosure
    rwa [closure_relevant hK, closure_relevant hK'] at hcl

/-! ### Finiteness -/

omit [FiniteDimensional ℝ E] in
/-- A relevant vector is a shortest vector of its coset modulo `2K`. -/
theorem IsRelevant.norm_le_norm_sub {K : AddSubgroup E} {v : E} (hv : IsRelevant K v) {y : E}
    (hy : y ∈ K) : ‖v‖ ≤ ‖v - (2 : ℝ) • y‖ := by
  by_contra hlt
  rw [not_le] at hlt
  have hmem : v - (2 : ℝ) • y ∈ K := by
    rw [two_smul]
    exact K.sub_mem hv.1 (K.add_mem hy hy)
  have hcos : ∃ u ∈ K, v - (2 : ℝ) • y - v = (2 : ℝ) • u :=
    ⟨-y, K.neg_mem hy, by rw [smul_neg]; abel⟩
  rcases hv.2.2 _ hmem hcos hlt.le with h | h
  · rw [h] at hlt
    exact lt_irrefl _ hlt
  · rw [h, norm_neg] at hlt
    exact lt_irrefl _ hlt

/-- The real span of `K` is spanned by a finite set of vectors of `K`. -/
theorem exists_finset_subset_span_eq (K : AddSubgroup E) :
    ∃ s : Finset E, (s : Set E) ⊆ K ∧ span ℝ (s : Set E) = latticeSpan K := by
  obtain ⟨b, hbK, hspan, hli⟩ := exists_linearIndependent ℝ (K : Set E)
  have hfin : b.Finite := hli.setFinite
  refine ⟨hfin.toFinset, ?_, ?_⟩
  · rw [Set.Finite.coe_toFinset]
    exact hbK
  · rw [Set.Finite.coe_toFinset]
    exact hspan

omit [FiniteDimensional ℝ E] in
/-- Every vector of the span of a finite set `s ⊆ K` is congruent modulo `2K` to a vector of norm
at most `∑_{b ∈ s} ‖b‖` (round the coefficients to even integers). -/
theorem exists_norm_sub_two_smul_le {K : AddSubgroup E} {s : Finset E} (hsK : (s : Set E) ⊆ K)
    {v : E} (hv : v ∈ span ℝ (s : Set E)) :
    ∃ y ∈ K, ‖v - (2 : ℝ) • y‖ ≤ ∑ b ∈ s, ‖b‖ := by
  obtain ⟨f, -, rfl⟩ := Submodule.mem_span_finset.1 hv
  refine ⟨∑ b ∈ s, round (f b / 2) • b, sum_mem fun b hb => zsmul_mem (hsK hb) _, ?_⟩
  rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  have e : f b • b - (2 : ℝ) • round (f b / 2) • b = (f b - 2 * (round (f b / 2) : ℝ)) • b := by
    rw [← Int.cast_smul_eq_zsmul ℝ, smul_smul, ← sub_smul]
  have h1 : |f b - 2 * (round (f b / 2) : ℝ)| ≤ 1 := by
    have h := abs_sub_round (f b / 2)
    have e' : f b - 2 * (round (f b / 2) : ℝ) = 2 * (f b / 2 - round (f b / 2)) := by ring
    rw [e', abs_mul, abs_two]
    linarith
  rw [e, norm_smul, Real.norm_eq_abs]
  calc |f b - 2 * (round (f b / 2) : ℝ)| * ‖b‖ ≤ 1 * ‖b‖ :=
        mul_le_mul_of_nonneg_right h1 (norm_nonneg b)
    _ = ‖b‖ := one_mul _

/-- The relevant vectors form a finite set. -/
theorem finite_relevant {K : AddSubgroup E} (hK : LocallyFinite K) :
    {v | IsRelevant K v}.Finite := by
  obtain ⟨s, hsK, hspan⟩ := exists_finset_subset_span_eq K
  refine (hK (∑ b ∈ s, ‖b‖)).subset fun v hv => ⟨hv.1, ?_⟩
  have hvs : v ∈ span ℝ (s : Set E) := by
    rw [hspan]
    exact subset_span hv.1
  obtain ⟨y, hy, hle⟩ := exists_norm_sub_two_smul_le hsK hvs
  exact (IsRelevant.norm_le_norm_sub hv hy).trans hle

end SingleExponentialLIP
