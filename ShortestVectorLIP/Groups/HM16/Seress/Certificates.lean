import ShortestVectorLIP.Groups.HM16.Seress.Cert43
import ShortestVectorLIP.Groups.HM16.Seress.Cert83
import ShortestVectorLIP.Groups.HM16.Seress.Cert62

/-!
# WS3b: the computer-checked cases of [Ser96, Theorem 2.1]

`seressCertificates_holds : SeressCertificates` (plan `docs/notes/M5-plan.md`, §3.4; interface
in `Groups/HM16/Interfaces.lean`): for `SeressData` with `(p^a, e) = (4, 3)`, `(3, 4)` or
`(3, 8)`, the group satisfies `SeressConclusion`.

* `(4, 3)`: `seress_gl62` (`Seress/Cert62.lean`).
* `(3, 4)`, `(3, 8)`: `B` is extraspecial with centre `{±1}` (`SeressData.isSeressES2_B`); a
  chain of pairs (`SeressInvol.chain_exists`, the Witt decomposition of the squaring form)
  has all pairs hyperbolic except the last, of type `q`, and the four types are
  `seress_gl43DD`, `seress_gl43DQ` (`Seress/Cert43.lean`), `seress_gl83Plus`,
  `seress_gl83Minus` (`Seress/Cert83.lean`).

The hypothesis `IsMaxSolvablePrimitive G` of the interface is not used: every `SeressData`
(which includes the maximality field `A_max`) suffices.
-/

namespace ShortestVectorLIP.HM16

theorem seress_prod_primeFactors_two_pow {k : ℕ} (hk : k ≠ 0) :
    ∏ q ∈ (2 ^ k).primeFactors, q = 2 := by
  rw [Nat.primeFactors_prime_pow hk Nat.prime_two, Finset.prod_singleton]

section F3

variable {V : Type} [AddCommGroup V] [Module (ZMod 3) V] [FiniteDimensional (ZMod 3) V]
  {G : Subgroup (V ≃ₗ[ZMod 3] V)}

/-- **The case `(p^a, e) = (3, 4)`**. -/
theorem SeressData.seressConclusion_34 (D : SeressData 3 G) (ha : D.a = 1) (he : D.e = 4) :
    SeressConclusion G := by
  have hfr : Module.finrank (ZMod 3) V = 4 := by rw [D.finrank_eq, ha, he, one_mul]
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ZMod 3) (by rw [hfr]; norm_num)
  have hB := D.isSeressES2_B ha (by
    rw [he]; exact seress_prod_primeFactors_two_pow (k := 2) (by norm_num))
  have hcard : Nat.card D.B = 2 * 4 ^ (1 + 1) := by rw [D.card_B_eq ha, he]
  obtain ⟨L, q, hLq, hL⟩ := (seressInvol_neg (V := V)).chain_exists 1 D.B hB hcard
  have hlen : L.length = 2 := by simpa using congrArg List.length hLq
  rcases L with _ | ⟨⟨x₁, y₁, q₁⟩, _ | ⟨⟨x₂, y₂, q₂⟩, _ | ⟨t₃, L⟩⟩⟩ <;> simp at hlen
  simp only [List.map_cons, List.map_nil, List.replicate_one, List.singleton_append,
    List.cons.injEq, and_true] at hLq
  obtain ⟨h1, h2⟩ := hLq
  subst h1
  subst h2
  cases q₂
  · exact seress_gl43DD hfr hB x₁ y₁ x₂ y₂ hL G D.le_normalizer_B
  · exact seress_gl43DQ hfr hB x₁ y₁ x₂ y₂ hL G D.le_normalizer_B

/-- **The case `(p^a, e) = (3, 8)`**. -/
theorem SeressData.seressConclusion_38 (D : SeressData 3 G) (ha : D.a = 1) (he : D.e = 8) :
    SeressConclusion G := by
  have hfr : Module.finrank (ZMod 3) V = 8 := by rw [D.finrank_eq, ha, he, one_mul]
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ZMod 3) (by rw [hfr]; norm_num)
  have hB := D.isSeressES2_B ha (by
    rw [he]; exact seress_prod_primeFactors_two_pow (k := 3) (by norm_num))
  have hcard : Nat.card D.B = 2 * 4 ^ (2 + 1) := by rw [D.card_B_eq ha, he]; norm_num
  obtain ⟨L, q, hLq, hL⟩ := (seressInvol_neg (V := V)).chain_exists 2 D.B hB hcard
  have hlen : L.length = 3 := by simpa using congrArg List.length hLq
  rcases L with _ | ⟨⟨x₁, y₁, q₁⟩, _ | ⟨⟨x₂, y₂, q₂⟩, _ | ⟨⟨x₃, y₃, q₃⟩, _ | ⟨t₄, L⟩⟩⟩⟩ <;>
    simp at hlen
  simp only [List.map_cons, List.map_nil, List.replicate_succ, List.replicate_zero,
    List.cons_append, List.nil_append, List.cons.injEq, and_true] at hLq
  obtain ⟨h1, h2, h3⟩ := hLq
  subst h1
  subst h2
  subst h3
  cases q₃
  · exact seress_gl83Plus hfr hB x₁ y₁ x₂ y₂ x₃ y₃ hL G D.le_normalizer_B
  · exact seress_gl83Minus hfr hB x₁ y₁ x₂ y₂ x₃ y₃ hL G D.le_normalizer_B

end F3

/-- **WS3b target: the computer-checked cases of [Ser96, Theorem 2.1]** hold. -/
theorem seressCertificates_holds : SeressCertificates := by
  intro p _ V _ _ _ G _ D hcase
  have hp : p.Prime := Fact.out
  rcases hcase with ⟨h, he⟩ | ⟨h, he⟩ | ⟨h, he⟩
  · obtain ⟨rfl, ha⟩ := seress_prime_pow_eq_four hp h
    exact seress_gl62 D ha he
  · obtain ⟨rfl, ha⟩ := seress_prime_pow_eq_three hp h
    exact D.seressConclusion_34 ha he
  · obtain ⟨rfl, ha⟩ := seress_prime_pow_eq_three hp h
    exact D.seressConclusion_38 ha he

end ShortestVectorLIP.HM16
