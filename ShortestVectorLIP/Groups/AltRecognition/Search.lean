import ShortestVectorLIP.Groups.AltRecognition.PartitionBound

/-!
# Completeness of the large-branch search of the alternating-group recognition

This module combines the two cases of [Kan85b, Lemma 6.1] (W. M. Kantor, *Polynomial-time
algorithms for finding elements of prime order and Sylow subgroups*, J. Algorithms 6 (1985),
478–514), as used in the implementation of [LST26, Thm. 2.11] for alternating quotients, into one
search: when `G ≅ A_m` acts primitively and faithfully on `X` with `|G| > 80 |X|³`, fix `x ∈ X` and
run over all `y₁, …, y₅ ∈ X`; for some choice
`H = (G_x ∩ G_{y₁} ∩ G_{y₂}) ⊔ (G_{y₃} ∩ G_{y₄} ∩ G_{y₅})` has index `m` in `G`.

* `k`-set case (`exists_index_sup_inf_stabilizer_eq_card`): take `y₂ = y₁` and `y₅ = y₄`.
* Partition case (`exists_index_triple_sup_eq_card_of_partition`): blocks have size `k ≥ 7` by
  `seven_le_of_isEqPartition`.

Soundness of a found `H` needs no mathematics: `G` is simple, so the action on `G/H` is faithful of
degree `m`, and the order test identifies the image as `Alt(m)`.

## Main result

* `kantor_alt_search`: the search above succeeds.
-/

namespace ShortestVectorLIP

namespace AltRecognition

open Equiv Equiv.Perm MulAction

variable {α : Type*} [Fintype α] [DecidableEq α] {G X : Type*} [Group G] [MulAction G X]

/-- **The large-branch search succeeds.** Let `G` act primitively and faithfully on a finite set
`X`, let `ψ : G →* Sym(α)` be injective with image `Alt(α)`, and suppose `|G| > 80 |X|³`. Then for
every `x ∈ X` there are `y₁, …, y₅ ∈ X` with
`|G : (G_x ∩ G_{y₁} ∩ G_{y₂}) ⊔ (G_{y₃} ∩ G_{y₄} ∩ G_{y₅})| = m`. -/
theorem kantor_alt_search [Finite X] [IsPreprimitive G X] [FaithfulSMul G X]
    (ψ : G →* Perm α) (hψ : Function.Injective ψ) (hrange : ψ.range = alternatingGroup α)
    (hbig : 80 * Nat.card X ^ 3 < Nat.card G) (x : X) :
    ∃ y₁ y₂ y₃ y₄ y₅ : X, ((stabilizer G x ⊓ stabilizer G y₁ ⊓ stabilizer G y₂) ⊔
      (stabilizer G y₃ ⊓ stabilizer G y₄ ⊓ stabilizer G y₅)).index = Fintype.card α := by
  rcases kantor_alt_kset_or_partition ψ hψ hrange hbig x with ⟨y, z, w, h⟩ | ⟨P, k, hP, hx⟩
  · refine ⟨y, y, z, w, w, ?_⟩
    rw [inf_assoc, inf_idem, inf_assoc, inf_idem]
    exact h
  · exact exists_index_triple_sup_eq_card_of_partition ψ hψ hrange x hP
      (seven_le_of_isEqPartition ψ hψ hrange hbig hP hx) hx

end AltRecognition

end ShortestVectorLIP
