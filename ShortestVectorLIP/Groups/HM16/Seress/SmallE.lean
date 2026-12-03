import ShortestVectorLIP.Groups.HM16.Seress.Lemma24

/-!
# [Ser96, Theorem 2.1] for `e ≤ 2`

[Ser96, end of §2]: "If `e = 2`, then `C ≤ GL(2, p^a)` so, for a basis `(v₁, v₂)` of
`GF(p^a)²`, `H_{v₁v₂} ∩ C = 1`. Hence `|H_{v₁v₂}| ≤ a` and, since `(a - 1)p^a < p^{2a} - 4a` for
`a ≥ 2`, `H_{v₁v₂}` has at least five regular orbits. … Similarly, if `e = 1` then
`C ≤ GL(1, p^a)` and `|H_{v₁}| ≤ a` for any `v₁ ∈ V ∖ {0}`. Since `(a - 1)p^{a/2} < p^a` for
`a ≥ 2`, `H` has a base of size at most 2."

Here for any group `G` with `SeressData` and `FixedPoints`:

* `SeressData.seressConclusion_e_one` (`e = 1`, with `CardCBound`): `B = A` (`|B| = |A|`) and
  `C = B` (`CardCBound` with no prime divisors), so `G_{v₁} ∩ C = 1` for `v₁ ≠ 0`; the
  elements of `G_{v₁} ∖ 1` lie outside `C` and fix at most `p^{⌊a/2⌋}` vectors, and
  `(a - 1) p^{⌊a/2⌋} < p^a`.
* `SeressData.seressConclusion_e_two` (`e = 2`, `2a + 1 ≤ p^a`): `C` commutes with
  `K = 𝔽_{p^a}` (`SeressData.commute_K`); for `v₁ ≠ 0` and `v₂ ∉ K v₁` the map
  `K × K → V`, `(k₁, k₂) ↦ k₁ v₁ + k₂ v₂` is bijective (`eq_one_of_fix_pair`), so
  `G_{v₁v₂} ∩ C = 1`; then `(a - 1) p^a + 4a < p^{2a}` gives five regular orbits of
  `G_{v₁v₂}`. (For `p^a = 3`, i.e. `a = 1`, the source's "`a ≥ 2`" is not needed: `4 < 9`.)
-/

namespace ShortestVectorLIP.HM16

section SmallE

open scoped Classical

variable {p : ℕ} [Fact p.Prime] {V : Type} [AddCommGroup V] [Module (ZMod p) V]
  [FiniteDimensional (ZMod p) V] {G : Subgroup (V ≃ₗ[ZMod p] V)}

theorem seress_two_mul_le_two_pow (m : ℕ) : 2 * m ≤ 2 ^ m := by
  induction m with
  | zero => norm_num
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · norm_num
    · rw [pow_succ]
      have : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      omega

theorem seress_e_one_arith {p a : ℕ} (hp : 2 ≤ p) (ha : 1 ≤ a) :
    (a - 1) * p ^ (a * 1 / 2) < p ^ (a * 1) := by
  rw [mul_one]
  have hsplit : p ^ a = p ^ (a / 2) * p ^ (a - a / 2) := by
    rw [← pow_add]; congr 1; omega
  have h1 : a - 1 < p ^ (a - a / 2) :=
    calc a - 1 < 2 * (a - a / 2) := by omega
      _ ≤ 2 ^ (a - a / 2) := seress_two_mul_le_two_pow _
      _ ≤ p ^ (a - a / 2) := Nat.pow_le_pow_left hp _
  rw [hsplit, mul_comm (p ^ (a / 2))]
  exact Nat.mul_lt_mul_of_pos_right h1 (Nat.pow_pos (by omega))

/-- `|S| + 1 ≤ |U|` for a finset `S` of nonidentity elements of `U`. -/
theorem seress_card_add_one_le (U : Subgroup (V ≃ₗ[ZMod p] V)) (S : Finset (V ≃ₗ[ZMod p] V))
    (hS : ∀ g ∈ S, g ∈ U ∧ g ≠ 1) : S.card + 1 ≤ Nat.card U := by
  have h1 : 1 ∉ S := fun h => (hS 1 h).2 rfl
  have h2 := seress_finset_card_le U (insert 1 S) fun g hg => by
    rcases Finset.mem_insert.mp hg with rfl | hg
    · exact U.one_mem
    · exact (hS g hg).1
  rwa [Finset.card_insert_of_notMem h1] at h2

namespace SeressData

variable (D : SeressData p G)

/-- `|U| ≤ a` for `U ≤ G` with `C ∩ U = 1`. -/
theorem card_le_a_of_inf_C (ha : 0 < D.a) (U : Subgroup (V ≃ₗ[ZMod p] V)) (hU : U ≤ G)
    (hCU : ∀ g ∈ U, g ∈ D.C → g = 1) : Nat.card U ≤ D.a := by
  have hbot : D.C ⊓ U = ⊥ := eq_bot_iff.mpr fun g hg =>
    (Subgroup.mem_bot).mpr (hCU g hg.2 hg.1)
  have := D.card_le_a_mul_card_inf_C ha U hU
  rwa [hbot, Subgroup.card_bot, mul_one] at this

/-- **[Ser96, Theorem 2.1] for `e = 1`**: a base of size `2`. -/
theorem seressConclusion_e_one [Nontrivial V] (hCard : D.CardCBound) (hFP : D.FixedPoints)
    (ha : 0 < D.a) (he : D.e = 1) : SeressConclusion G := by
  have hp := (Fact.out : p.Prime).one_lt
  have := Fintype.ofFinite (V ≃ₗ[ZMod p] V)
  have hAB : D.A = D.B := Subgroup.eq_of_le_of_card_ge D.A_le_B (by rw [D.card_B, he]; simp)
  have hBC : D.B = D.C := by
    refine Subgroup.eq_of_le_of_card_ge D.B_le_C ?_
    have := hCard (fun _ => 1) fun q hq => by
      rw [he, Nat.primeFactors_one] at hq
      exact absurd hq (Finset.notMem_empty q)
    rwa [he, Nat.primeFactors_one, Finset.prod_empty, one_mul] at this
  obtain ⟨v₁, hv₁⟩ := exists_ne (0 : V)
  set U := seressStab2 G v₁ v₁
  have hCU : ∀ g ∈ U, g ∈ D.C → g = 1 := by
    intro g hg hgC
    rw [← hBC, ← hAB] at hgC
    by_contra h1
    have h0 := D.fixedSpace_eq_bot_of_mem_A hgC h1
    have : v₁ ∈ fixedSpace g := mem_fixedSpace.mpr hg.2.1
    rw [h0, Submodule.mem_bot] at this
    exact hv₁ this
  have hUa := D.card_le_a_of_inf_C ha U (fun g hg => hg.1) hCU
  set S := Finset.univ.filter fun g : V ≃ₗ[ZMod p] V => g ∈ U ∧ g ≠ 1
  have hSU : ∀ g ∈ S, g ∈ U ∧ g ≠ 1 := fun g hg => (Finset.mem_filter.mp hg).2
  have hScard : S.card ≤ D.a - 1 := by
    have := seress_card_add_one_le U S hSU
    omega
  refine seressConclusion_of_base_two G v₁ S
    (fun g => by simp only [S, U, Finset.mem_filter, Finset.mem_univ, true_and]) ?_
  have hfix : ∀ g ∈ S, Nat.card (fixedSpace g) ≤ p ^ (D.a * 1 / 2) := by
    intro g hg
    obtain ⟨hgU, hg1⟩ := hSU g hg
    have := D.fix_le_GC hFP hgU.1 fun hgC => hg1 (hCU g hgU hgC)
    rwa [he] at this
  calc ∑ g ∈ S, Nat.card (fixedSpace g) ≤ S.card * p ^ (D.a * 1 / 2) := by
        rw [← smul_eq_mul]; exact Finset.sum_le_card_nsmul _ _ _ hfix
    _ ≤ (D.a - 1) * p ^ (D.a * 1 / 2) := Nat.mul_le_mul_right _ hScard
    _ < p ^ (D.a * 1) := seress_e_one_arith (by omega) ha
    _ = Nat.card V := by rw [seress_card_V (p := p), D.finrank_eq, he]

omit [FiniteDimensional (ZMod p) V] in
/-- An element of `C` commutes with every element of `K`. -/
theorem apply_K_comm {g : V ≃ₗ[ZMod p] V} (hgC : g ∈ D.C) (k : D.K) (v : V) :
    g ((k : Module.End (ZMod p) V) v) = (k : Module.End (ZMod p) V) (g v) := by
  have := LinearMap.congr_fun (D.commute_K ((D.C_eq g).mp hgC).2 k.2) v
  exact this

omit [FiniteDimensional (ZMod p) V] in
/-- A nonzero element of `K` is invertible on `V`: `k v = 0` forces `v = 0`. -/
theorem eq_zero_of_K_apply {k : D.K} (hk : k ≠ 0) {v : V}
    (hv : (k : Module.End (ZMod p) V) v = 0) : v = 0 := by
  obtain ⟨k', hk'⟩ := D.isField.mul_inv_cancel hk
  have h1 : ((k' * k : D.K) : Module.End (ZMod p) V) = 1 := by
    rw [D.isField.mul_comm, hk', Subalgebra.coe_one]
  have h2 := LinearMap.congr_fun h1 v
  rw [Subalgebra.coe_mul, mul_apply_eq_comp, hv, map_zero] at h2
  exact h2.symm

/-- **The pair `(v₁, v₂)` for `e = 2`**: if `v₁ ≠ 0` and `v₂ ∉ K v₁`, an element of `C` fixing
`v₁` and `v₂` is the identity. -/
theorem eq_one_of_fix_pair (he : D.e = 2) {v₁ v₂ : V} (hv₁ : v₁ ≠ 0)
    (hv₂ : ∀ k : D.K, (k : Module.End (ZMod p) V) v₁ ≠ v₂) {g : V ≃ₗ[ZMod p] V} (hgC : g ∈ D.C)
    (h1 : g v₁ = v₁) (h2 : g v₂ = v₂) : g = 1 := by
  have : Finite (Module.End (ZMod p) V) := Module.finite_of_finite (ZMod p)
  have : Finite V := Module.finite_of_finite (ZMod p)
  let Φ : D.K × D.K → V := fun k =>
    (k.1 : Module.End (ZMod p) V) v₁ + (k.2 : Module.End (ZMod p) V) v₂
  have hinj : Function.Injective Φ := by
    rintro ⟨k₁, k₂⟩ ⟨l₁, l₂⟩ h
    simp only [Φ] at h
    have h' : ((k₁ - l₁ : D.K) : Module.End (ZMod p) V) v₁ =
        ((l₂ - k₂ : D.K) : Module.End (ZMod p) V) v₂ := by
      rw [Subalgebra.coe_sub, Subalgebra.coe_sub, LinearMap.sub_apply, LinearMap.sub_apply]
      rw [sub_eq_sub_iff_add_eq_add, h, add_comm]
    by_cases hd : l₂ - k₂ = 0
    · have hk2 : k₂ = l₂ := (sub_eq_zero.mp hd).symm
      rw [hd, Subalgebra.coe_zero, LinearMap.zero_apply] at h'
      by_cases hd1 : k₁ - l₁ = 0
      · rw [sub_eq_zero.mp hd1, hk2]
      · exact absurd (D.eq_zero_of_K_apply hd1 h') hv₁
    · obtain ⟨d', hd'⟩ := D.isField.mul_inv_cancel hd
      exfalso
      apply hv₂ (d' * (k₁ - l₁))
      have hone : ((d' * (l₂ - k₂) : D.K) : Module.End (ZMod p) V) = 1 := by
        rw [D.isField.mul_comm, hd', Subalgebra.coe_one]
      have h3 := LinearMap.congr_fun hone v₂
      rw [Subalgebra.coe_mul, mul_apply_eq_comp, ← h'] at h3
      rw [Subalgebra.coe_mul, mul_apply_eq_comp]
      exact h3
  have hsurj : Function.Surjective Φ := (hinj.bijective_of_nat_card_le (by
    rw [Nat.card_prod, D.card_K, seress_card_V (p := p), D.finrank_eq, he, ← pow_add]
    exact le_of_eq (by ring_nf))).2
  refine LinearEquiv.ext fun x => ?_
  show g x = x
  obtain ⟨⟨k₁, k₂⟩, rfl⟩ := hsurj x
  simp only [Φ]
  rw [map_add, D.apply_K_comm hgC, D.apply_K_comm hgC, h1, h2]

theorem seress_e_two_arith {P a : ℕ} (hP : 2 * a + 1 ≤ P) :
    (a - 1) * P + 4 * a < P * P := by
  have h1 : (a - 1) * P ≤ a * P := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  nlinarith [Nat.mul_le_mul_right P hP, Nat.mul_le_mul_left a hP, Nat.le_mul_self a]

/-- **[Ser96, Theorem 2.1] for `e = 2`** (with `2a + 1 ≤ p^a`, true for `p = 3`). -/
theorem seressConclusion_e_two [Nontrivial V] (hFP : D.FixedPoints) (ha : 0 < D.a)
    (he : D.e = 2) (hP : 2 * D.a + 1 ≤ p ^ D.a) : SeressConclusion G := by
  have hp := (Fact.out : p.Prime).one_lt
  have : Finite (Module.End (ZMod p) V) := Module.finite_of_finite (ZMod p)
  have : Finite V := Module.finite_of_finite (ZMod p)
  have := Fintype.ofFinite V
  have := Fintype.ofFinite D.K
  have := Fintype.ofFinite (V ≃ₗ[ZMod p] V)
  have hV : Nat.card V = p ^ D.a * p ^ D.a := by
    rw [seress_card_V (p := p), D.finrank_eq, he, ← pow_add]
    congr 1
    ring
  obtain ⟨v₁, hv₁⟩ := exists_ne (0 : V)
  -- `v₂ ∉ K v₁`
  obtain ⟨v₂, -, hv₂⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := Finset.univ.image fun k : D.K => (k : Module.End (ZMod p) V) v₁)
    (t := (Finset.univ : Finset V)) (by
      refine lt_of_le_of_lt Finset.card_image_le ?_
      rw [Finset.card_univ, Finset.card_univ, ← Nat.card_eq_fintype_card,
        ← Nat.card_eq_fintype_card, D.card_K, hV]
      have : 2 ≤ p ^ D.a := by omega
      nlinarith)
  have hv₂' : ∀ k : D.K, (k : Module.End (ZMod p) V) v₁ ≠ v₂ := fun k hk =>
    hv₂ (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, hk⟩)
  set U := seressStab2 G v₁ v₂
  have hCU : ∀ g ∈ U, g ∈ D.C → g = 1 := fun g hg hgC =>
    D.eq_one_of_fix_pair he hv₁ hv₂' hgC hg.2.1 hg.2.2
  have hUa := D.card_le_a_of_inf_C ha U (fun g hg => hg.1) hCU
  set S := Finset.univ.filter fun g : V ≃ₗ[ZMod p] V => g ∈ U ∧ g ≠ 1
  have hSU : ∀ g ∈ S, g ∈ U ∧ g ≠ 1 := fun g hg => (Finset.mem_filter.mp hg).2
  have hScard : S.card ≤ D.a - 1 := by
    have := seress_card_add_one_le U S hSU
    omega
  have hfix : ∀ g ∈ S, Nat.card (fixedSpace g) ≤ p ^ D.a := by
    intro g hg
    obtain ⟨hgU, hg1⟩ := hSU g hg
    have := D.fix_le_GC hFP hgU.1 fun hgC => hg1 (hCU g hgU hgC)
    rwa [he, Nat.mul_div_cancel _ (by norm_num)] at this
  refine seressConclusion_of_regular G v₁ v₂ S
    (fun g => by simp only [S, U, Finset.mem_filter, Finset.mem_univ, true_and]) ?_
  rw [hV]
  calc ∑ g ∈ S, Nat.card (fixedSpace g) + 4 * Nat.card U
      ≤ (D.a - 1) * p ^ D.a + 4 * D.a := by
        refine add_le_add ?_ (Nat.mul_le_mul_left _ hUa)
        calc ∑ g ∈ S, Nat.card (fixedSpace g) ≤ S.card * p ^ D.a := by
              rw [← smul_eq_mul]; exact Finset.sum_le_card_nsmul _ _ _ hfix
          _ ≤ (D.a - 1) * p ^ D.a := Nat.mul_le_mul_right _ hScard
    _ < p ^ D.a * p ^ D.a := seress_e_two_arith hP

end SeressData

end SmallE

end ShortestVectorLIP.HM16
