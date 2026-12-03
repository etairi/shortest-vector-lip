import ShortestVectorLIP.Groups.HM16.Seress.Count

/-!
# [Ser96, Lemma 2.5]

"Let `H ≤ GL(d, p)` be a maximal solvable primitive group, `d = ae`, … If (5) holds, then `H`
satisfies the conclusion of Theorem 2.1." Here for any group `G` with `SeressData`, the
fixed-point bounds `FixedPoints`, a bound `|C| ≤ X |B|` and a vector `v₁` with
`G_{v₁} ∩ B = 1` (Lemma 2.4), with (5) in the form the proof gives (CEILING `⌈e/4⌉`, see
`docs/notes/M5-WS3-handoff.md`):

`⌈X / P^{⌈e/4⌉}⌉ (P^{⌊3e/4⌋} + (a - 1) p^{⌊ae/2⌋} + 4a) < P^e`, `P = p^a`.

Proof ([Ser96]): `|G_{v₁} ∩ C| ≤ |C/B| ≤ X`; the elements of `(G_{v₁} ∩ C) ∖ 1` lie in `C ∖ B`
and fix at most `P^{⌊3e/4⌋}` vectors, so some `v₂ ≠ 0` is fixed by fewer than
`X / P^{⌈e/4⌉}` of them (averaging); `|G_{v₁v₂}| ≤ a |G_{v₁v₂} ∩ C|`; elements outside `C` fix at
most `p^{⌊ae/2⌋}` vectors; (5) then leaves five regular orbits of `G_{v₁v₂}`.

Main result: `SeressData.seressConclusion_of_lemma25`.
-/

namespace ShortestVectorLIP.HM16

section L25

open scoped Classical

variable {p : ℕ} [Fact p.Prime] {V : Type*} [AddCommGroup V] [Module (ZMod p) V]
  [FiniteDimensional (ZMod p) V]

theorem seress_card_V : Nat.card V = p ^ Module.finrank (ZMod p) V := by
  have : Finite V := Module.finite_of_finite (ZMod p)
  have := Fintype.ofFinite V
  rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod p), ZMod.card]

theorem seress_card_submodule (W : Submodule (ZMod p) V) :
    Nat.card W = p ^ Module.finrank (ZMod p) W :=
  seress_card_V (p := p) (V := W)

/-- A fixed space with `|C_V(g)|^b ≤ |V|^c` has at most `p^{⌊dim V · c / b⌋}` elements. -/
theorem seress_fix_le_pow (g : V ≃ₗ[ZMod p] V) {b c : ℕ} (hb : 0 < b)
    (h : Nat.card (fixedSpace g) ^ b ≤ Nat.card V ^ c) :
    Nat.card (fixedSpace g) ≤ p ^ (Module.finrank (ZMod p) V * c / b) := by
  have hp := (Fact.out : p.Prime).one_lt
  rw [seress_card_submodule] at h ⊢
  rw [seress_card_V (p := p), ← pow_mul, ← pow_mul] at h
  have := (Nat.pow_le_pow_iff_right hp).mp h
  exact Nat.pow_le_pow_right (by omega) ((Nat.le_div_iff_mul_le hb).mpr (by linarith))

variable {G : Subgroup (V ≃ₗ[ZMod p] V)}

namespace SeressData

variable (D : SeressData p G)

/-- `|C_V(g)| ≤ P^{⌊3e/4⌋}` for `g ∈ C ∖ B`. -/
theorem fix_le_CB (hFP : D.FixedPoints) {g : V ≃ₗ[ZMod p] V} (hgC : g ∈ D.C) (hgB : g ∉ D.B) :
    Nat.card (fixedSpace g) ≤ p ^ (D.a * (3 * D.e / 4)) := by
  have hp := (Fact.out : p.Prime).one_lt
  obtain ⟨k, hk⟩ := hFP.2.2.2 g hgC
  have h := hFP.2.1 g hgC hgB
  rw [hk, seress_card_V (p := p), D.finrank_eq, ← pow_mul, ← pow_mul] at h
  rw [hk]
  have h1 := (Nat.pow_le_pow_iff_right hp).mp h
  refine Nat.pow_le_pow_right (by omega) ?_
  rcases Nat.eq_zero_or_pos D.a with ha | ha
  · rw [ha]; simp
  · refine Nat.mul_le_mul_left _ ((Nat.le_div_iff_mul_le (by norm_num)).mpr ?_)
    nlinarith

/-- `|C_V(g)| ≤ p^{⌊ae/2⌋}` for `g ∈ G ∖ C`. -/
theorem fix_le_GC (hFP : D.FixedPoints) {g : V ≃ₗ[ZMod p] V} (hg : g ∈ G) (hgC : g ∉ D.C) :
    Nat.card (fixedSpace g) ≤ p ^ (D.a * D.e / 2) := by
  have := seress_fix_le_pow g (b := 2) (c := 1) (by norm_num) (by
    rw [pow_one]; exact hFP.2.2.1 g hg hgC)
  rwa [mul_one, D.finrank_eq] at this

/-- `|C_V(g)| ≤ P^{⌊3e/4⌋}` for every `g ∈ G ∖ B`, if `e ≥ 2` (the two cases above). -/
theorem fix_le_not_B (hFP : D.FixedPoints) (he : 2 ≤ D.e) {g : V ≃ₗ[ZMod p] V} (hg : g ∈ G)
    (hgB : g ∉ D.B) : Nat.card (fixedSpace g) ≤ p ^ (D.a * (3 * D.e / 4)) := by
  have hp := (Fact.out : p.Prime).one_lt
  by_cases hgC : g ∈ D.C
  · exact D.fix_le_CB hFP hgC hgB
  · refine (D.fix_le_GC hFP hg hgC).trans (Nat.pow_le_pow_right (by omega) ?_)
    refine Nat.div_le_of_le_mul ?_
    have h1 : D.e ≤ 2 * (3 * D.e / 4) := by omega
    calc D.a * D.e ≤ D.a * (2 * (3 * D.e / 4)) := Nat.mul_le_mul_left _ h1
      _ = 2 * (D.a * (3 * D.e / 4)) := by ring

/-- `|G_{v} ∩ C| · |B| ≤ |C|` when `G_v ∩ B = 1`. -/
theorem card_stab_C_mul_le {v : V} (hv : ∀ g ∈ D.B, g v = v → g = 1) :
    Nat.card (seressStab2 G v v ⊓ D.C : Subgroup _) * Nat.card D.B ≤ Nat.card D.C := by
  have := Nat.card_le_card_of_injective
    (fun x : (seressStab2 G v v ⊓ D.C : Subgroup _) × D.B =>
      (⟨x.1.1 * x.2.1, D.C.mul_mem x.1.2.2 (D.B_le_C x.2.2)⟩ : D.C)) (by
    rintro ⟨⟨t, ht⟩, ⟨b, hb⟩⟩ ⟨⟨t', ht'⟩, ⟨b', hb'⟩⟩ h
    simp only [Subtype.mk.injEq] at h
    have hst : t'⁻¹ * t = b' * b⁻¹ := by
      calc t'⁻¹ * t = t'⁻¹ * (t * b) * b⁻¹ := by group
        _ = t'⁻¹ * (t' * b') * b⁻¹ := by rw [h]
        _ = b' * b⁻¹ := by group
    have hmemB : t'⁻¹ * t ∈ D.B := by rw [hst]; exact D.B.mul_mem hb' (D.B.inv_mem hb)
    have hfix : (t'⁻¹ * t) v = v := by
      have h1 : t v = v := ht.1.2.1
      have h2 : t' v = v := ht'.1.2.1
      rw [mul_apply_eq_comp, h1]
      conv_lhs => rw [← h2]
      exact t'.symm_apply_apply v
    have h1 := hv _ hmemB hfix
    have htt : t = t' := by
      calc t = t' * (t'⁻¹ * t) := by group
        _ = t' := by rw [h1, mul_one]
    subst htt
    have hbb : b = b' := by
      calc b = t⁻¹ * (t * b) := by group
        _ = t⁻¹ * (t * b') := by rw [h]
        _ = b' := by group
    subst hbb
    rfl)
  rwa [Nat.card_prod] at this

end SeressData

theorem seress_finset_card_le (W : Subgroup (V ≃ₗ[ZMod p] V)) (S : Finset (V ≃ₗ[ZMod p] V))
    (h : ∀ g ∈ S, g ∈ W) : S.card ≤ Nat.card W := by
  have := Fintype.ofFinite (V ≃ₗ[ZMod p] V)
  rw [← Fintype.card_coe S, ← Nat.card_eq_fintype_card]
  exact Nat.card_le_card_of_injective (fun g : S => (⟨g.1, h g.1 g.2⟩ : W))
    fun x y hxy => by
      simp only [Subtype.mk.injEq] at hxy
      exact Subtype.ext hxy

theorem seress_ceil_mul_ge (X q : ℕ) (hq : 0 < q) : X ≤ (X + q - 1) / q * q := by
  have h1 := Nat.div_add_mod (X + q - 1) q
  have h2 := Nat.mod_lt (X + q - 1) hq
  rw [mul_comm]
  omega

/-- The arithmetic step of the averaging: if `k (AB - 1) ≤ X (A - 1)` with `A ≥ 1`, `B ≥ 2`,
`X ≥ 1`, then `k + 1 ≤ ⌈X / B⌉`. -/
theorem seress_avg_arith {k X A B : ℕ} (hA : 1 ≤ A) (hB : 2 ≤ B) (hX : 1 ≤ X)
    (h : k * (A * B - 1) ≤ X * (A - 1)) : k + 1 ≤ (X + B - 1) / B := by
  by_contra hk
  push Not at hk
  have hkB : X ≤ k * B := by
    have := seress_ceil_mul_ge X B (by omega)
    calc X ≤ (X + B - 1) / B * B := this
      _ ≤ k * B := Nat.mul_le_mul_right _ (by omega)
  have hAB : 1 ≤ A * B := by nlinarith
  have h1 : k * (A * B) + X ≤ X * A + k := by
    have e1 : k * (A * B - 1) = k * (A * B) - k := Nat.mul_sub_one _ _
    have e2 : X * (A - 1) = X * A - X := Nat.mul_sub_one _ _
    have : k ≤ k * (A * B) := Nat.le_mul_of_pos_right _ hAB
    have : X ≤ X * A := Nat.le_mul_of_pos_right _ hA
    omega
  have h2 : X * A ≤ k * (A * B) := by
    calc X * A ≤ k * B * A := Nat.mul_le_mul_right _ hkB
      _ = k * (A * B) := by ring
  have h3 : 2 * (k * A) ≤ k * (A * B) := by
    calc 2 * (k * A) = k * (A * 2) := by ring
      _ ≤ k * (A * B) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hB)
  have h4 : k ≤ k * A := Nat.le_mul_of_pos_right _ hA
  have hXk : X ≤ k := by omega
  have h5 := Nat.mul_le_mul_right A hXk
  omega

namespace SeressData

variable (D : SeressData p G)

/-- `|U| ≤ a |U ∩ C|` for every subgroup `U ≤ G` (`|G : C| ≤ a`, [Ser96, Lemma 2.2(c)]). -/
theorem card_le_a_mul_card_inf_C (ha : 0 < D.a) (U : Subgroup (V ≃ₗ[ZMod p] V)) (hU : U ≤ G) :
    Nat.card U ≤ D.a * Nat.card (D.C ⊓ U : Subgroup _) := by
  have hGpos : 0 < Nat.card G := Nat.card_pos
  have hCpos : 0 < Nat.card D.C := Nat.card_pos
  have hCG : D.C ⊓ G = D.C := inf_eq_left.mpr D.C_le_G
  have h1 := Subgroup.relIndex_mul_card (H := D.C) (K := G)
  rw [hCG] at h1
  have hle : Nat.card G ≤ D.a * Nat.card D.C := Nat.le_of_dvd (by positivity) D.index_dvd
  have hidx : D.C.relIndex G ≤ D.a := by
    rw [← h1] at hle
    exact Nat.le_of_mul_le_mul_right hle hCpos
  have hne : D.C.relIndex G ≠ 0 := by
    intro h
    rw [h, zero_mul] at h1
    omega
  have h2 := Subgroup.relIndex_le_of_le_right hU hne
  have h3 := Subgroup.relIndex_mul_card (H := D.C) (K := U)
  calc Nat.card U = D.C.relIndex U * Nat.card (D.C ⊓ U : Subgroup _) := h3.symm
    _ ≤ D.a * Nat.card (D.C ⊓ U : Subgroup _) := Nat.mul_le_mul_right _ (h2.trans hidx)

/-- **[Ser96, Lemma 2.5]** (with the ceiling `⌈e/4⌉`): from `|C| ≤ X |B|`, a vector `v₁` with
`G_{v₁} ∩ B = 1`, and (5), `G` satisfies `SeressConclusion`. -/
theorem seressConclusion_of_lemma25 (hFP : D.FixedPoints) (ha : 0 < D.a) (X : ℕ)
    (hX : Nat.card D.C ≤ X * Nat.card D.B) (v₁ : V) (hv₁ : ∀ g ∈ D.B, g v₁ = v₁ → g = 1)
    (h5 : (X + p ^ (D.a * ((D.e + 3) / 4)) - 1) / p ^ (D.a * ((D.e + 3) / 4)) *
      (p ^ (D.a * (3 * D.e / 4)) + (D.a - 1) * p ^ (D.a * D.e / 2) + 4 * D.a) <
        p ^ (D.a * D.e)) :
    SeressConclusion G := by
  have hp := (Fact.out : p.Prime).one_lt
  have := Fintype.ofFinite (V ≃ₗ[ZMod p] V)
  set c := (D.e + 3) / 4
  set f := 3 * D.e / 4
  set M := (X + p ^ (D.a * c) - 1) / p ^ (D.a * c)
  have hfc : D.a * D.e = D.a * f + D.a * c := by
    rw [← mul_add]; congr 1; omega
  have hBpos : 0 < Nat.card D.B := Nat.card_pos
  have hX1 : 1 ≤ X := by
    have : 0 < Nat.card D.C := Nat.card_pos
    by_contra h0
    push Not at h0
    interval_cases X
    omega
  have hPc : 2 ≤ p ^ (D.a * c) := by
    have : 1 ≤ D.a * c := Nat.one_le_iff_ne_zero.mpr (by
      apply Nat.mul_ne_zero (by omega)
      intro h0
      -- `c = 0` means `e = 0`; then (5) reads `M (1 + (a-1) + 4a) < 1`
      have he0 : D.e = 0 := by omega
      simp only [he0, mul_zero, pow_zero, Nat.zero_div] at h5
      have hM : 1 ≤ M := by
        have := seress_ceil_mul_ge X (p ^ (D.a * c)) (by positivity)
        rw [h0, mul_zero, pow_zero] at this
        simp only [M, h0, mul_zero, pow_zero, Nat.div_one] at this ⊢
        omega
      have h6 : 1 ≤ M * (p ^ (D.a * f) + (D.a - 1) * 1 + 4 * D.a) :=
        Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by positivity))
      omega)
    calc 2 ≤ p := by omega
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ (D.a * c) := Nat.pow_le_pow_right (by omega) this
  have hVcard : Nat.card V = p ^ (D.a * D.e) := by rw [seress_card_V (p := p), D.finrank_eq]
  have hV1 : 1 < Nat.card V := by
    rw [hVcard, hfc, pow_add]
    exact lt_of_lt_of_le (by omega : 1 < 2) (le_trans hPc (Nat.le_mul_of_pos_left _
      (by positivity)))
  have : Nontrivial V := by
    have : Finite V := Module.finite_of_finite (ZMod p)
    exact Finite.one_lt_card_iff_nontrivial.mp hV1
  -- step 1: `|G_{v₁} ∩ C| ≤ X`
  set T := seressStab2 G v₁ v₁ ⊓ D.C
  have hT : Nat.card T ≤ X := by
    have := D.card_stab_C_mul_le hv₁
    exact Nat.le_of_mul_le_mul_right (this.trans hX) hBpos
  set S₁ := Finset.univ.filter fun g : V ≃ₗ[ZMod p] V => g ∈ T ∧ g ≠ 1
  have hS₁fix : ∀ g ∈ S₁, Nat.card (fixedSpace g) ≤ p ^ (D.a * f) := by
    intro g hg
    obtain ⟨hgT, hg1⟩ := (Finset.mem_filter.mp hg).2
    refine D.fix_le_CB hFP hgT.2 fun hgB => hg1 (hv₁ g hgB hgT.1.2.1)
  have hS₁card : S₁.card ≤ X :=
    (seress_finset_card_le T S₁ fun g hg => (Finset.mem_filter.mp hg).2.1).trans hT
  -- step 2: averaging gives `v₂`
  obtain ⟨v₂, -, hv₂⟩ := seress_exists_avg (F := ZMod p) S₁
  have hsum : ∑ g ∈ S₁, (Nat.card (fixedSpace g) - 1) ≤ X * (p ^ (D.a * f) - 1) :=
    (Finset.sum_le_sum fun g hg => Nat.sub_le_sub_right (hS₁fix g hg) 1).trans (by
      rw [Finset.sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right _ hS₁card)
  set k := (S₁.filter fun g => g v₂ = v₂).card
  have hk : k + 1 ≤ M := by
    refine seress_avg_arith (Nat.one_le_pow (D.a * f) p (by omega)) hPc hX1 ?_
    rw [← pow_add, ← hfc, ← hVcard]
    exact hv₂.trans hsum
  -- step 3: `|G_{v₁v₂} ∩ C| ≤ M` and `|G_{v₁v₂}| ≤ a M`
  set U := seressStab2 G v₁ v₂
  have hUG : U ≤ G := fun g hg => hg.1
  have hUC : Nat.card (D.C ⊓ U : Subgroup _) ≤ M := by
    have hsub : ∀ g ∈ (S₁.filter fun g => g v₂ = v₂) ∪ {1}, g ∈ (D.C ⊓ U : Subgroup _) := by
      intro g hg
      rcases Finset.mem_union.mp hg with hg | hg
      · obtain ⟨hgS, hgv⟩ := Finset.mem_filter.mp hg
        obtain ⟨hgT, -⟩ := (Finset.mem_filter.mp hgS).2
        exact ⟨hgT.2, hgT.1.1, hgT.1.2.1, hgv⟩
      · rw [Finset.mem_singleton.mp hg]; exact Subgroup.one_mem _
    have hcov : Nat.card (D.C ⊓ U : Subgroup _) ≤
        ((S₁.filter fun g => g v₂ = v₂) ∪ {1}).card := by
      rw [Nat.card_eq_fintype_card, ← Fintype.card_coe]
      refine Fintype.card_le_of_injective (fun g => ⟨g.1, ?_⟩) fun x y hxy => by
        simp only [Subtype.mk.injEq] at hxy
        exact Subtype.ext hxy
      by_cases h1 : g.1 = 1
      · exact Finset.mem_union_right _ (Finset.mem_singleton.mpr h1)
      · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, ⟨⟨g.2.2.1, g.2.2.2.1, g.2.2.2.1⟩, g.2.1⟩, h1⟩, g.2.2.2.2⟩)
    exact hcov.trans ((Finset.card_union_le _ _).trans (by simp; omega))
  have hUa := D.card_le_a_mul_card_inf_C ha U hUG
  -- step 4: the fixed points of `G_{v₁v₂} ∖ 1`
  set S₂ := Finset.univ.filter fun g : V ≃ₗ[ZMod p] V => g ∈ U ∧ g ≠ 1
  have hS₂C : (S₂.filter fun g => g ∈ D.C).card ≤ M :=
    (seress_finset_card_le (D.C ⊓ U) _ fun g hg =>
      ⟨(Finset.mem_filter.mp hg).2, ((Finset.mem_filter.mp (Finset.mem_filter.mp hg).1).2.1)⟩).trans
      hUC
  have hS₂nC : (S₂.filter fun g => g ∉ D.C).card ≤ (D.a - 1) * M := by
    have h1 : (S₂.filter fun g => g ∉ D.C).card + Nat.card (D.C ⊓ U : Subgroup _) ≤
        Nat.card U := by
      have hdisj : Disjoint (S₂.filter fun g => g ∉ D.C)
          (Finset.univ.filter fun g => g ∈ (D.C ⊓ U : Subgroup _)) := by
        refine Finset.disjoint_left.mpr fun g hg1 hg2 => ?_
        exact (Finset.mem_filter.mp hg1).2 (Finset.mem_filter.mp hg2).2.1
      have hsub : (S₂.filter fun g => g ∉ D.C) ∪
          (Finset.univ.filter fun g => g ∈ (D.C ⊓ U : Subgroup _)) ⊆
            Finset.univ.filter fun g => g ∈ U := by
        intro g hg
        rcases Finset.mem_union.mp hg with hg | hg
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            ((Finset.mem_filter.mp (Finset.mem_filter.mp hg).1).2.1)⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hg).2.2⟩
      have := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hdisj] at this
      rwa [Nat.card_eq_fintype_card (α := U), Nat.card_eq_fintype_card (α := (D.C ⊓ U :
        Subgroup _)), Fintype.card_subtype, Fintype.card_subtype]
    have h2 : Nat.card U - Nat.card (D.C ⊓ U : Subgroup _) ≤
        (D.a - 1) * Nat.card (D.C ⊓ U : Subgroup _) := by
      rw [Nat.sub_one_mul]; omega
    calc _ ≤ Nat.card U - Nat.card (D.C ⊓ U : Subgroup _) := by omega
      _ ≤ (D.a - 1) * Nat.card (D.C ⊓ U : Subgroup _) := h2
      _ ≤ (D.a - 1) * M := Nat.mul_le_mul_left _ hUC
  have hsum₂ : ∑ g ∈ S₂, Nat.card (fixedSpace g) ≤
      M * p ^ (D.a * f) + (D.a - 1) * M * p ^ (D.a * D.e / 2) := by
    rw [← Finset.sum_filter_add_sum_filter_not S₂ (fun g => g ∈ D.C)]
    refine add_le_add ?_ ?_
    · refine (Finset.sum_le_card_nsmul _ _ (p ^ (D.a * f)) fun g hg => ?_).trans ?_
      · obtain ⟨hgS, hgC⟩ := Finset.mem_filter.mp hg
        obtain ⟨hgU, hg1⟩ := (Finset.mem_filter.mp hgS).2
        refine D.fix_le_CB hFP hgC fun hgB => hg1 (hv₁ g hgB hgU.2.1)
      · rw [smul_eq_mul]; exact Nat.mul_le_mul_right _ hS₂C
    · refine (Finset.sum_le_card_nsmul _ _ (p ^ (D.a * D.e / 2)) fun g hg => ?_).trans ?_
      · obtain ⟨hgS, hgC⟩ := Finset.mem_filter.mp hg
        exact D.fix_le_GC hFP (Finset.mem_filter.mp hgS).2.1.1 hgC
      · rw [smul_eq_mul]; exact Nat.mul_le_mul_right _ hS₂nC
  refine seressConclusion_of_regular G v₁ v₂ S₂
    (fun g => by simp only [S₂, U, Finset.mem_filter, Finset.mem_univ, true_and]) ?_
  rw [hVcard]
  calc ∑ g ∈ S₂, Nat.card (fixedSpace g) + 4 * Nat.card U
      ≤ M * p ^ (D.a * f) + (D.a - 1) * M * p ^ (D.a * D.e / 2) + 4 * (D.a * M) := by
        refine add_le_add hsum₂ (Nat.mul_le_mul_left _ (hUa.trans (Nat.mul_le_mul_left _ hUC)))
    _ = M * (p ^ (D.a * f) + (D.a - 1) * p ^ (D.a * D.e / 2) + 4 * D.a) := by ring
    _ < p ^ (D.a * D.e) := h5

end SeressData

end L25

end ShortestVectorLIP.HM16
