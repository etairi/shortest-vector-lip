import Mathlib

/-!
# [HM16] for solvable groups: counting elements of prime order (M5, workstream WS2)

`PrimeCounts G a b`: the equation `x² = 1` has at most `a` solutions in `G`, the equation
`x³ = 1` at most `b`, and every element of prime order has order `2` or `3`. Then `G` has at
most `(a - 1) + (b - 1)` elements of prime order (`PrimeCounts.card_primeOrd_le`). The property
passes to subgroups and along injective homomorphisms (`PrimeCounts.of_injective`) and is
multiplicative on products (`PrimeCounts.prod`). This is the form in which [Ser96, Lemma 2.11]
("isomorphic to a subgroup of `S₃ ≀ S₄` or of `(3^{1+2} SL(2,3)) C₂ × S₃`") and the element counts
of [Ser96, §2] (`939 + 944`, `471 + 296`) are used for `Sp82Dichotomy`.

## References

* [Ser96] Á. Seress, *The minimal base size of primitive solvable permutation groups*, J. London
  Math. Soc. (2) 53 (1996), 243–255 (Lemma 2.11, the case `e = 16`).
-/

namespace ShortestVectorLIP.HM16

/-- At most `a` solutions of `x² = 1`, at most `b` solutions of `x³ = 1`, and all elements of
prime order have order `2` or `3`. -/
structure PrimeCounts (G : Type*) [Group G] (a b : ℕ) : Prop where
  two : Nat.card {g : G // g ^ 2 = 1} ≤ a
  three : Nat.card {g : G // g ^ 3 = 1} ≤ b
  prime : ∀ g : G, (orderOf g).Prime → orderOf g = 2 ∨ orderOf g = 3

namespace PrimeCounts

variable {G H : Type*} [Group G] [Group H] {a b c d : ℕ}

theorem mono (h : PrimeCounts G a b) (hac : a ≤ c) (hbd : b ≤ d) : PrimeCounts G c d :=
  ⟨h.two.trans hac, h.three.trans hbd, h.prime⟩

/-- Along an injective homomorphism. -/
theorem of_injective [Finite H] (f : G →* H) (hf : Function.Injective f)
    (h : PrimeCounts H a b) : PrimeCounts G a b := by
  have key : ∀ n : ℕ, Nat.card {g : G // g ^ n = 1} ≤ Nat.card {x : H // x ^ n = 1} := by
    intro n
    refine Nat.card_le_card_of_injective
      (fun g => ⟨f g, by rw [← map_pow, g.2, map_one]⟩) fun g g' hgg' => ?_
    exact Subtype.ext (hf (congrArg Subtype.val hgg'))
  refine ⟨(key 2).trans h.two, (key 3).trans h.three, fun g hg => ?_⟩
  rw [← orderOf_injective f hf g] at hg ⊢
  exact h.prime _ hg

/-- For subgroups. -/
theorem subgroup [Finite G] (h : PrimeCounts G a b) (K : Subgroup G) : PrimeCounts K a b :=
  of_injective K.subtype K.subtype_injective h

/-- **Products**: `(x, y)^r = 1` iff `x^r = 1` and `y^r = 1`; an element of prime order `r` of
`G × H` has a component of order `r`. -/
theorem prod [Finite G] [Finite H] (hG : PrimeCounts G a b) (hH : PrimeCounts H c d) :
    PrimeCounts (G × H) (a * c) (b * d) := by
  have key : ∀ n : ℕ, Nat.card {x : G × H // x ^ n = 1} =
      Nat.card {g : G // g ^ n = 1} * Nat.card {y : H // y ^ n = 1} := by
    intro n
    rw [← Nat.card_prod]
    refine Nat.card_congr
      { toFun := fun x => (⟨x.1.1, by have := congrArg Prod.fst x.2; simpa using this⟩,
          ⟨x.1.2, by have := congrArg Prod.snd x.2; simpa using this⟩)
        invFun := fun y => ⟨(y.1.1, y.2.1), by rw [Prod.pow_mk, y.1.2, y.2.2]; rfl⟩
        left_inv := fun x => rfl
        right_inv := fun y => rfl }
  refine ⟨?_, ?_, fun x hx => ?_⟩
  · rw [key]; exact Nat.mul_le_mul hG.two hH.two
  · rw [key]; exact Nat.mul_le_mul hG.three hH.three
  · set r := orderOf x with hr
    have hx1 : x.1 ^ r = 1 := by rw [← Prod.pow_fst, hr, pow_orderOf_eq_one, Prod.fst_one]
    have hx2 : x.2 ^ r = 1 := by rw [← Prod.pow_snd, hr, pow_orderOf_eq_one, Prod.snd_one]
    have h1 := (Nat.dvd_prime hx).mp (orderOf_dvd_of_pow_eq_one hx1)
    have h2 := (Nat.dvd_prime hx).mp (orderOf_dvd_of_pow_eq_one hx2)
    rcases h1 with h1 | h1
    · rcases h2 with h2 | h2
      · exfalso
        rw [orderOf_eq_one_iff] at h1 h2
        have : x = 1 := Prod.ext h1 h2
        rw [hr, this, orderOf_one] at hx
        exact Nat.not_prime_one hx
      · rw [← h2]; exact hH.prime _ (h2 ▸ hx)
    · rw [← h1]; exact hG.prime _ (h1 ▸ hx)

/-- **The count**: at most `(a - 1) + (b - 1)` elements of prime order. -/
theorem card_primeOrd_le [Finite G] (h : PrimeCounts G a b) :
    Nat.card {g : G // (orderOf g).Prime} ≤ (a - 1) + (b - 1) := by
  classical
  have : Fintype G := Fintype.ofFinite G
  have hsub : (Finset.univ.filter fun g : G => (orderOf g).Prime) ⊆
      (Finset.univ.filter fun g : G => g ^ 2 = 1).erase 1 ∪
        (Finset.univ.filter fun g : G => g ^ 3 = 1).erase 1 := by
    intro g hg
    rw [Finset.mem_filter] at hg
    have hg1 : g ≠ 1 := fun h1 => by
      rw [h1, orderOf_one] at hg; exact Nat.not_prime_one hg.2
    rcases h.prime g hg.2 with h2 | h3
    · refine Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hg1, ?_⟩)
      rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, h2 ▸ pow_orderOf_eq_one g⟩
    · refine Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hg1, ?_⟩)
      rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, h3 ▸ pow_orderOf_eq_one g⟩
  have hc : ∀ n : ℕ, (Finset.univ.filter fun g : G => g ^ n = 1).card =
      Nat.card {g : G // g ^ n = 1} := fun n => by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hmem : ∀ n : ℕ, (1 : G) ∈ Finset.univ.filter fun g : G => g ^ n = 1 := fun n => by
    rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, one_pow n⟩
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
  rw [Finset.card_erase_of_mem (hmem 2), Finset.card_erase_of_mem (hmem 3), hc, hc]
  exact Nat.add_le_add (Nat.sub_le_sub_right h.two 1) (Nat.sub_le_sub_right h.three 1)

end PrimeCounts

end ShortestVectorLIP.HM16
