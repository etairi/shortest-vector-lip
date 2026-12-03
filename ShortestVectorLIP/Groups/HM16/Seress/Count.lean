import ShortestVectorLIP.Groups.HM16.Interfaces

/-!
# Fixed-point counting for [Ser96, §2]

The counting arguments shared by [Ser96, Lemmas 2.4, 2.5, 2.9] and the cases `e ≤ 2` of
[Ser96, Theorem 2.1] (WS3a, plan `docs/notes/M5-plan.md`, §3.3), for a linear group over a
finite field acting on a finite space `V`:

* `seress_exists_ne_zero_moved`: if `∑_{g ∈ S} (|C_V(g)| - 1) < |V| - 1`, some `v ≠ 0` is moved
  by every `g ∈ S` (the fixed spaces do not cover `V ∖ 0`).
* `seress_exists_avg`: some `v ≠ 0` is fixed by at most the average number
  `∑_{g ∈ S} (|C_V(g)| - 1) / (|V| - 1)` of elements of `S` (double counting).
* `seressConclusion_of_regular`: if `∑_{g ∈ H_{v₁v₂} ∖ 1} |C_V(g)| + 4 |H_{v₁v₂}| < |V|`, then
  `H_{v₁v₂}` has five regular orbits and `H` satisfies `SeressConclusion` (the bases
  `(v₁, v₂, wᵢ)` with `wᵢ` in distinct regular orbits are pairwise non-equivalent).
* `seressConclusion_of_base_two`: a base of size `2` from `∑_{g ∈ H_{v₁} ∖ 1} |C_V(g)| < |V|`.
-/

namespace ShortestVectorLIP.HM16

section Count

open scoped Classical

variable {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]

omit [Finite F] [FiniteDimensional F V] in
theorem seress_card_fixedSpace_eq [Fintype V] (g : V ≃ₗ[F] V) :
    Nat.card (fixedSpace g) = (Finset.univ.filter fun v : V => g v = v).card := by
  rw [Nat.card_congr (Equiv.subtypeEquivRight fun v => mem_fixedSpace), Nat.card_eq_fintype_card,
    Fintype.card_subtype]

omit [Finite F] [FiniteDimensional F V] in
theorem seress_card_ne_zero [Fintype V] :
    (Finset.univ.filter fun v : V => v ≠ 0).card = Nat.card V - 1 := by
  rw [Finset.filter_ne' Finset.univ (0 : V), Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Nat.card_eq_fintype_card]

omit [Finite F] [FiniteDimensional F V] in
theorem seress_card_fixed_ne_zero [Fintype V] (g : V ≃ₗ[F] V) :
    (Finset.univ.filter fun v : V => g v = v ∧ v ≠ 0).card = Nat.card (fixedSpace g) - 1 := by
  have h0 : (0 : V) ∈ Finset.univ.filter fun v : V => g v = v :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, g.map_zero⟩
  rw [seress_card_fixedSpace_eq, ← Finset.card_erase_of_mem h0]
  congr 1
  ext v
  simp [and_comm]

/-- **The fixed spaces do not cover `V ∖ 0`**: if `∑_{g ∈ S} (|C_V(g)| - 1) < |V| - 1`, some
`v ≠ 0` is moved by every element of `S`. -/
theorem seress_exists_ne_zero_moved (S : Finset (V ≃ₗ[F] V))
    (h : ∑ g ∈ S, (Nat.card (fixedSpace g) - 1) < Nat.card V - 1) :
    ∃ v : V, v ≠ 0 ∧ ∀ g ∈ S, g v ≠ v := by
  have : Finite V := Module.finite_of_finite F
  have := Fintype.ofFinite V
  by_contra hne
  push Not at hne
  have hcover : (Finset.univ.filter fun v : V => v ≠ 0) ⊆
      S.biUnion fun g => Finset.univ.filter fun v : V => g v = v ∧ v ≠ 0 := by
    intro v hv
    rw [Finset.mem_filter] at hv
    obtain ⟨g, hg, hgv⟩ := hne v hv.2
    exact Finset.mem_biUnion.mpr ⟨g, hg, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgv, hv.2⟩⟩
  have h1 := (Finset.card_le_card hcover).trans Finset.card_biUnion_le
  rw [seress_card_ne_zero, Finset.sum_congr rfl fun g _ => seress_card_fixed_ne_zero g] at h1
  omega

/-- **Averaging**: some `v ≠ 0` lies in at most the average number of the fixed spaces. -/
theorem seress_exists_avg [Nontrivial V] (S : Finset (V ≃ₗ[F] V)) :
    ∃ v : V, v ≠ 0 ∧ (S.filter fun g => g v = v).card * (Nat.card V - 1) ≤
      ∑ g ∈ S, (Nat.card (fixedSpace g) - 1) := by
  have : Finite V := Module.finite_of_finite F
  have := Fintype.ofFinite V
  have hUne : (Finset.univ.filter fun v : V => v ≠ 0).Nonempty := by
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩
  -- double counting
  have hdc : ∑ v ∈ Finset.univ.filter (fun v : V => v ≠ 0), (S.filter fun g => g v = v).card =
      ∑ g ∈ S, (Nat.card (fixedSpace g) - 1) := by
    have := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (s := Finset.univ.filter (fun v : V => v ≠ 0)) (t := S) (r := fun v g => g v = v)
    simp only [Finset.bipartiteAbove, Finset.bipartiteBelow] at this
    rw [this]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [← seress_card_fixed_ne_zero, Finset.filter_filter]
    congr 1
    ext v
    simp [and_comm]
  obtain ⟨v, hvU, hvmin⟩ := Finset.exists_min_image (Finset.univ.filter fun v : V => v ≠ 0)
    (fun v => (S.filter fun g => g v = v).card) hUne
  refine ⟨v, (Finset.mem_filter.mp hvU).2, ?_⟩
  rw [← seress_card_ne_zero, ← hdc, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_le_sum fun w hw => hvmin w hw

omit [Finite F] [FiniteDimensional F V] in
/-- The two-point stabilizer `H_{v₁ v₂}`. -/
def seressStab2 (H : Subgroup (V ≃ₗ[F] V)) (v₁ v₂ : V) : Subgroup (V ≃ₗ[F] V) where
  carrier := {g | g ∈ H ∧ g v₁ = v₁ ∧ g v₂ = v₂}
  one_mem' := ⟨H.one_mem, rfl, rfl⟩
  mul_mem' := by
    rintro g h ⟨hg, hg1, hg2⟩ ⟨hh, hh1, hh2⟩
    exact ⟨H.mul_mem hg hh, by rw [mul_apply_eq_comp, hh1, hg1],
      by rw [mul_apply_eq_comp, hh2, hg2]⟩
  inv_mem' := by
    rintro g ⟨hg, hg1, hg2⟩
    refine ⟨H.inv_mem hg, ?_, ?_⟩
    · conv_lhs => rw [← hg1]
      exact g.symm_apply_apply v₁
    · conv_lhs => rw [← hg2]
      exact g.symm_apply_apply v₂

omit [Finite F] [FiniteDimensional F V] in
theorem mem_seressStab2 {H : Subgroup (V ≃ₗ[F] V)} {v₁ v₂ : V} {g : V ≃ₗ[F] V} :
    g ∈ seressStab2 H v₁ v₂ ↔ g ∈ H ∧ g v₁ = v₁ ∧ g v₂ = v₂ :=
  Iff.rfl

/-- A point of `R` outside the `K`-orbits of the points of `T`, if `|T| |K| < |R|`. -/
theorem seress_exists_new_orbit (K : Subgroup (V ≃ₗ[F] V)) (R : Finset V) (T : Finset V)
    (h : T.card * Nat.card K < R.card) : ∃ w ∈ R, ∀ t ∈ T, ∀ g ∈ K, g t ≠ w := by
  have := Fintype.ofFinite (V ≃ₗ[F] V)
  by_contra hne
  push Not at hne
  have hsub : R ⊆ T.biUnion fun t => (Finset.univ.filter fun g => g ∈ K).image fun g => g t := by
    intro w hw
    obtain ⟨t, ht, g, hg, hgt⟩ := hne w hw
    exact Finset.mem_biUnion.mpr ⟨t, ht, Finset.mem_image.mpr
      ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg⟩, hgt⟩⟩
  have h1 := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have h2 : ∀ t ∈ T, ((Finset.univ.filter fun g => g ∈ K).image fun g => g t).card ≤
      Nat.card K := by
    intro t _
    refine Finset.card_image_le.trans (le_of_eq ?_)
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have h3 := Finset.sum_le_sum h2
  rw [Finset.sum_const, smul_eq_mul] at h3
  omega

/-- **Five regular orbits give `SeressConclusion`.** If, with `S = H_{v₁v₂} ∖ 1`,
`∑_{g ∈ S} |C_V(g)| + 4 |H_{v₁v₂}| < |V|`, then `H` has five pairwise non-equivalent bases
`(v₁, v₂, wᵢ)` ([Ser96, proof of Lemma 2.5]). -/
theorem seressConclusion_of_regular (H : Subgroup (V ≃ₗ[F] V)) (v₁ v₂ : V)
    (S : Finset (V ≃ₗ[F] V)) (hS : ∀ g, g ∈ S ↔ g ∈ seressStab2 H v₁ v₂ ∧ g ≠ 1)
    (h : ∑ g ∈ S, Nat.card (fixedSpace g) + 4 * Nat.card (seressStab2 H v₁ v₂) < Nat.card V) :
    SeressConclusion H := by
  have : Finite V := Module.finite_of_finite F
  have := Fintype.ofFinite V
  set K := seressStab2 H v₁ v₂
  -- the regular points
  set R : Finset V := Finset.univ.filter fun w : V => ∀ g ∈ S, g w ≠ w with hRdef
  have hR : 4 * Nat.card K < R.card := by
    have hcover : (Finset.univ : Finset V) ⊆
        R ∪ S.biUnion fun g => Finset.univ.filter fun v : V => g v = v := by
      intro w _
      by_cases hw : ∀ g ∈ S, g w ≠ w
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩)
      · push Not at hw
        obtain ⟨g, hg, hgw⟩ := hw
        exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨g, hg,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgw⟩⟩)
    have h1 := (Finset.card_le_card hcover).trans (Finset.card_union_le _ _)
    have h2 := Finset.card_biUnion_le (s := S)
      (t := fun g => Finset.univ.filter fun v : V => g v = v)
    rw [Finset.sum_congr rfl fun g _ => (seress_card_fixedSpace_eq g).symm] at h2
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card] at h1
    omega
  have hreg : ∀ w ∈ R, ∀ g ∈ K, g w = w → g = 1 := by
    intro w hw g hg hgw
    by_contra h1
    exact (Finset.mem_filter.mp hw).2 g ((hS g).mpr ⟨hg, h1⟩) hgw
  have hstep : ∀ T : Finset V, T.card ≤ 4 → ∃ w ∈ R, ∀ t ∈ T, ∀ g ∈ K, g t ≠ w := fun T hT =>
    seress_exists_new_orbit K R T (lt_of_le_of_lt (Nat.mul_le_mul_right _ hT) hR)
  obtain ⟨w₀, hw₀, -⟩ := hstep ∅ (by simp)
  obtain ⟨w₁, hw₁, h₁⟩ := hstep {w₀} (by simp)
  obtain ⟨w₂, hw₂, h₂⟩ := hstep {w₀, w₁} (by
    have := Finset.card_le_two (a := w₀) (b := w₁); omega)
  obtain ⟨w₃, hw₃, h₃⟩ := hstep {w₀, w₁, w₂} (by
    have := Finset.card_le_three (a := w₀) (b := w₁) (c := w₂); omega)
  obtain ⟨w₄, hw₄, h₄⟩ := hstep {w₀, w₁, w₂, w₃} Finset.card_le_four
  let w : Fin 5 → V := ![w₀, w₁, w₂, w₃, w₄]
  have hwR : ∀ i, w i ∈ R := by
    intro i
    fin_cases i
    · exact hw₀
    · exact hw₁
    · exact hw₂
    · exact hw₃
    · exact hw₄
  -- `w j` is not in the orbit of `w i` for `i < j`
  have hlt : ∀ i j : Fin 5, i < j → ∀ g ∈ K, g (w i) ≠ w j := by
    intro i j hij g hg
    fin_cases i <;> fin_cases j <;> simp only [Fin.lt_def] at hij <;> norm_num at hij
    all_goals first
      | exact h₁ _ (by simp [w]) g hg
      | exact h₂ _ (by simp [w]) g hg
      | exact h₃ _ (by simp [w]) g hg
      | exact h₄ _ (by simp [w]) g hg
  refine Or.inr ⟨fun i => ![v₁, v₂, w i], fun i g hg hfix => ?_, fun i j hij hequiv => ?_⟩
  · have h0 := hfix 0
    have h1 := hfix 1
    have h2 := hfix 2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] at h0 h1 h2
    exact hreg (w i) (hwR i) g ⟨hg, h0, h1⟩ h2
  · obtain ⟨g, hg, hgi⟩ := hequiv
    have h0 := hgi 0
    have h1 := hgi 1
    have h2 := hgi 2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] at h0 h1 h2
    have hgK : g ∈ K := ⟨hg, h0, h1⟩
    have h2' : g (w i) = w j := h2
    rcases lt_or_gt_of_ne hij with hlt' | hgt
    · exact hlt i j hlt' g hgK h2'
    · refine hlt j i hgt g⁻¹ (K.inv_mem hgK) ?_
      rw [← h2']
      exact g.symm_apply_apply (w i)

/-- **A base of size 2**: if, with `S = H_{v₁} ∖ 1`, the fixed spaces of the elements of `S`
do not cover `V`, then `H` has a base of size `2`. -/
theorem seressConclusion_of_base_two (H : Subgroup (V ≃ₗ[F] V)) (v₁ : V)
    (S : Finset (V ≃ₗ[F] V)) (hS : ∀ g, g ∈ S ↔ g ∈ seressStab2 H v₁ v₁ ∧ g ≠ 1)
    (h : ∑ g ∈ S, Nat.card (fixedSpace g) < Nat.card V) : SeressConclusion H := by
  have : Finite V := Module.finite_of_finite F
  have := Fintype.ofFinite V
  obtain ⟨v₂, hv₂⟩ : ∃ v₂ : V, ∀ g ∈ S, g v₂ ≠ v₂ := by
    by_contra hne
    push Not at hne
    have hcover : (Finset.univ : Finset V) ⊆
        S.biUnion fun g => Finset.univ.filter fun v : V => g v = v := by
      intro v _
      obtain ⟨g, hg, hgv⟩ := hne v
      exact Finset.mem_biUnion.mpr ⟨g, hg, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgv⟩⟩
    have h1 := (Finset.card_le_card hcover).trans Finset.card_biUnion_le
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card,
      Finset.sum_congr rfl fun g _ => (seress_card_fixedSpace_eq g).symm] at h1
    omega
  refine Or.inl ⟨![v₁, v₂], fun g hg hfix => ?_⟩
  by_contra h1
  have h0 := hfix 0
  have h2 := hfix 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h2
  exact hv₂ g ((hS g).mpr ⟨⟨hg, h0, h0⟩, h1⟩) h2

end Count

end ShortestVectorLIP.HM16
