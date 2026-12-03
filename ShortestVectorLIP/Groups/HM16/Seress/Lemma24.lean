import ShortestVectorLIP.Groups.HM16.Seress.Lemma25
import ShortestVectorLIP.Groups.HM16.Structure.SeressGeneric

/-!
# [Ser96, Lemma 2.4]

"Let `H ≤ GL(d, p)` be a maximal solvable primitive group, `d = ae`, and suppose that `e ≥ 3`.
Then `B` has a regular orbit unless the pair `(p^a, e)` is one of `(4, 3)`, `(3, 4)` and
`(5, 4)`."

Here for any group `G` with `SeressData` and the fixed-point bounds `FixedPoints`, by the
per-coset count that [Ser96] uses only for `e ∈ {3, 4}` (plan `docs/notes/M5-plan.md`, §3.3),
for every `e`: with `r = ∏_{q ∣ e} q`, an element `g ∈ B ∖ A` with `g^r ≠ 1` fixes only `0`
(`g^r ∈ A ∖ 1`, [Ser96, Lemma 2.3(a)]); in a coset `xA ≠ A` at most `r` elements satisfy
`g^r = 1` (`A` is central in `B` and cyclic); an element of `B ∖ A` fixes at most
`P^{⌊e/2⌋}` vectors (`P = p^a`; [Ser96, Lemma 2.3(b)] and `K`-invariance of fixed spaces).
So if `r (e² - 1) (P^{⌊e/2⌋} - 1) < P^e - 1`, the fixed spaces do not cover `V ∖ 0`. Since
`r ≤ e`, the condition `e (e² - 1) (P^{⌊e/2⌋} - 1) < P^e - 1` suffices.

**Source note.** [Ser96]'s proof for `e ≥ 5` uses `|B ∖ A| = (p^a - 1)(e² - 1)` and inequality
(3); it treats `p^a ≥ 9`, `7`, `5` and skips `p^a ∈ {3, 4, 8}`. At `(p^a, e) = (3, 8)` (3) is
false (`10080 > 6560`); that case is one of the computer cases. The count here replaces (3).

Main result: `SeressData.exists_regular_B`.
-/

namespace ShortestVectorLIP.HM16

section L24

open scoped Classical

variable {p : ℕ} [Fact p.Prime] {V : Type} [AddCommGroup V] [Module (ZMod p) V]
  [FiniteDimensional (ZMod p) V] {G : Subgroup (V ≃ₗ[ZMod p] V)}

omit [FiniteDimensional (ZMod p) V] in
/-- A vector fixed by `g` is fixed by every power of `g`. -/
theorem seress_pow_apply_of_fixed {g : V ≃ₗ[ZMod p] V} {v : V} (h : g v = v) (n : ℕ) :
    (g ^ n) v = v := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ, mul_apply_eq_comp, h, ih]

namespace SeressData

variable (D : SeressData p G)

/-- `|C_V(g)| ≤ P^{⌊e/2⌋}` for `g ∈ B ∖ A`. -/
theorem fix_le_BA (hFP : D.FixedPoints) {g : V ≃ₗ[ZMod p] V} (hgB : g ∈ D.B) (hgA : g ∉ D.A) :
    Nat.card (fixedSpace g) ≤ p ^ (D.a * (D.e / 2)) := by
  have hp := (Fact.out : p.Prime).one_lt
  obtain ⟨k, hk⟩ := hFP.2.2.2 g (D.B_le_C hgB)
  have h := hFP.1 g hgB hgA
  rw [hk, seress_card_V (p := p), D.finrank_eq, ← pow_mul] at h
  rw [hk]
  have h1 := (Nat.pow_le_pow_iff_right hp).mp h
  refine Nat.pow_le_pow_right (by omega) ?_
  rcases Nat.eq_zero_or_pos D.a with ha | ha
  · rw [ha]; simp
  · refine Nat.mul_le_mul_left _ ((Nat.le_div_iff_mul_le (by norm_num)).mpr ?_)
    nlinarith

/-- `r = ∏_{q ∣ e} q`, the exponent of `B / A` ([Ser96, Lemma 2.2(g)]). -/
noncomputable abbrev rad : ℕ := ∏ q ∈ D.e.primeFactors, q

omit [FiniteDimensional (ZMod p) V] in
theorem rad_pos : 0 < D.rad :=
  Finset.prod_pos fun _ hq => (Nat.prime_of_mem_primeFactors hq).pos

omit [FiniteDimensional (ZMod p) V] in
theorem rad_le (he : 0 < D.e) : D.rad ≤ D.e :=
  Nat.le_of_dvd he (Nat.prod_primeFactors_dvd D.e)

/-- The elements of `B ∖ A` whose `r`-th power is `1`: the only nonidentity elements of `B`
that can fix a nonzero vector. -/
noncomputable def badSet : Finset (V ≃ₗ[ZMod p] V) :=
  @Finset.filter _ (fun g => g ∈ D.B ∧ g ∉ D.A ∧ g ^ D.rad = 1) (Classical.decPred _)
    (@Finset.univ _ (Fintype.ofFinite _))

theorem mem_badSet {g : V ≃ₗ[ZMod p] V} : g ∈ D.badSet ↔ g ∈ D.B ∧ g ∉ D.A ∧ g ^ D.rad = 1 := by
  simp [badSet]

/-- `|B / A| = e²`. -/
theorem card_quot_BA : Nat.card (D.B ⧸ D.A.subgroupOf D.B) = D.e ^ 2 := by
  have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup (D.A.subgroupOf D.B)
  have h2 : Nat.card (D.A.subgroupOf D.B) = Nat.card D.A :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe D.A_le_B).toEquiv
  rw [h2, D.card_B] at h1
  exact (Nat.eq_of_mul_eq_mul_right D.natCard_A_pos h1).symm

/-- **The per-coset count**: `|{g ∈ B ∖ A : g^r = 1}| ≤ r (e² - 1)`. -/
theorem card_badSet_le : D.badSet.card ≤ D.rad * (D.e ^ 2 - 1) := by
  have := D.isCyclic_A
  have := Fintype.ofFinite D.A
  have := Fintype.ofFinite (D.B ⧸ D.A.subgroupOf D.B)
  let f : (V ≃ₗ[ZMod p] V) → D.B ⧸ D.A.subgroupOf D.B := fun g =>
    if h : g ∈ D.B then QuotientGroup.mk (⟨g, h⟩ : D.B) else QuotientGroup.mk (1 : D.B)
  have hf : ∀ g (h : g ∈ D.B), f g = QuotientGroup.mk (⟨g, h⟩ : D.B) := fun g h => by
    simp [f, h]
  refine (Finset.card_le_mul_card_image (f := f) D.badSet D.rad ?_).trans
    (Nat.mul_le_mul_left _ ?_)
  · -- fibres
    intro y _
    by_cases hne : ({g ∈ D.badSet | f g = y} : Finset _).Nonempty
    swap
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; exact Nat.zero_le _
    obtain ⟨g₀, hg₀⟩ := hne
    obtain ⟨hg₀S, hg₀y⟩ := Finset.mem_filter.mp hg₀
    obtain ⟨hg₀B, -, hg₀r⟩ := D.mem_badSet.mp hg₀S
    -- map the fibre into `{a ∈ A | a^r = 1}`
    have hmem : ∀ g ∈ ({g ∈ D.badSet | f g = y} : Finset _), g₀⁻¹ * g ∈ D.A := by
      intro g hg
      obtain ⟨hgS, hgy⟩ := Finset.mem_filter.mp hg
      obtain ⟨hgB, -, -⟩ := D.mem_badSet.mp hgS
      have h1 : f g₀ = f g := by rw [hg₀y, hgy]
      rw [hf g₀ hg₀B, hf g hgB, QuotientGroup.eq, Subgroup.mem_subgroupOf] at h1
      simpa using h1
    have hpow : ∀ g ∈ ({g ∈ D.badSet | f g = y} : Finset _), (g₀⁻¹ * g) ^ D.rad = 1 := by
      intro g hg
      obtain ⟨hgS, -⟩ := Finset.mem_filter.mp hg
      obtain ⟨-, -, hgr⟩ := D.mem_badSet.mp hgS
      have hcomm : Commute g₀⁻¹ g := by
        have hA := hmem g hg
        have h1 : g₀ * (g₀⁻¹ * g) = (g₀⁻¹ * g) * g₀ :=
          ((D.C_eq g₀).mp (D.B_le_C hg₀B)).2 _ hA
        have h3 : g * g₀⁻¹ = g₀⁻¹ * g := by
          calc g * g₀⁻¹ = g₀ * (g₀⁻¹ * g) * g₀⁻¹ := by group
            _ = (g₀⁻¹ * g) * g₀ * g₀⁻¹ := by rw [h1]
            _ = g₀⁻¹ * g := by group
        exact h3.symm
      rw [hcomm.mul_pow, inv_pow, hg₀r, hgr, inv_one, one_mul]
    let φ : ({g ∈ D.badSet | f g = y} : Finset _) → D.A := fun g =>
      ⟨g₀⁻¹ * g.1, hmem g.1 g.2⟩
    have hφ : Function.Injective φ := by
      intro x y hxy
      have : g₀⁻¹ * x.1 = g₀⁻¹ * y.1 := congrArg Subtype.val hxy
      exact Subtype.ext (mul_left_cancel this)
    have hcard := IsCyclic.card_pow_eq_one_le (α := D.A) D.rad_pos
    calc ({g ∈ D.badSet | f g = y} : Finset _).card
        = Fintype.card ({g ∈ D.badSet | f g = y} : Finset _) := (Fintype.card_coe _).symm
      _ ≤ Fintype.card {a : D.A // a ^ D.rad = 1} :=
          Fintype.card_le_of_injective (fun g => ⟨φ g, Subtype.ext (by
            simp only [φ, Subgroup.coe_pow, OneMemClass.coe_one]
            exact hpow g.1 g.2)⟩) fun x y hxy => hφ (congrArg Subtype.val hxy)
      _ = ({a : D.A | a ^ D.rad = 1} : Finset _).card := by rw [Fintype.card_subtype]
      _ ≤ D.rad := hcard
  · -- the image avoids the identity coset
    have himg : D.badSet.image f ⊆ Finset.univ.erase (QuotientGroup.mk (1 : D.B)) := by
      intro y hy
      obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨hgB, hgA, -⟩ := D.mem_badSet.mp hg
      refine Finset.mem_erase.mpr ⟨fun h1 => hgA ?_, Finset.mem_univ _⟩
      rw [hf g hgB, QuotientGroup.eq, Subgroup.mem_subgroupOf] at h1
      simpa using h1
    refine (Finset.card_le_card himg).trans (le_of_eq ?_)
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      ← Nat.card_eq_fintype_card, D.card_quot_BA]

/-- **[Ser96, Lemma 2.4]** (per-coset form): if `e (e² - 1) (P^{⌊e/2⌋} - 1) < P^e - 1`, then
`B` has a regular orbit on `V ∖ 0`: some `v ≠ 0` is fixed by no nonidentity element of `B`. -/
theorem exists_regular_B (hFP : D.FixedPoints) (he : 0 < D.e)
    (h3 : D.e * (D.e ^ 2 - 1) * (p ^ (D.a * (D.e / 2)) - 1) < p ^ (D.a * D.e) - 1) :
    ∃ v : V, v ≠ 0 ∧ ∀ g ∈ D.B, g v = v → g = 1 := by
  have hsum : ∑ g ∈ D.badSet, (Nat.card (fixedSpace g) - 1) < Nat.card V - 1 := by
    have h1 : ∑ g ∈ D.badSet, (Nat.card (fixedSpace g) - 1) ≤
        D.badSet.card * (p ^ (D.a * (D.e / 2)) - 1) := by
      refine (Finset.sum_le_card_nsmul _ _ _ fun g hg => ?_).trans (by rw [smul_eq_mul])
      obtain ⟨hgB, hgA, -⟩ := D.mem_badSet.mp hg
      exact Nat.sub_le_sub_right (D.fix_le_BA hFP hgB hgA) 1
    have h2 : D.badSet.card * (p ^ (D.a * (D.e / 2)) - 1) ≤
        D.e * (D.e ^ 2 - 1) * (p ^ (D.a * (D.e / 2)) - 1) :=
      Nat.mul_le_mul_right _ (D.card_badSet_le.trans (Nat.mul_le_mul_right _ (D.rad_le he)))
    rw [seress_card_V (p := p), D.finrank_eq]
    omega
  obtain ⟨v, hv0, hv⟩ := seress_exists_ne_zero_moved (F := ZMod p) D.badSet hsum
  refine ⟨v, hv0, fun g hgB hgv => ?_⟩
  have hfree : ∀ x ∈ D.A, x v = v → x = 1 := by
    intro x hx hxv
    by_contra h1
    have h0 := D.fixedSpace_eq_bot_of_mem_A hx h1
    have : v ∈ fixedSpace x := mem_fixedSpace.mpr hxv
    rw [h0, Submodule.mem_bot] at this
    exact hv0 this
  by_cases hgA : g ∈ D.A
  · exact hfree g hgA hgv
  · have hr : g ^ D.rad = 1 :=
      hfree _ (D.rad_pow_mem_A g hgB) (seress_pow_apply_of_fixed hgv _)
    exact absurd hgv (hv g (D.mem_badSet.mpr ⟨hgB, hgA, hr⟩))

end SeressData

end L24

end ShortestVectorLIP.HM16
