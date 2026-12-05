import ShortestVectorLIP.Groups.TheoremE.Interfaces

/-!
# The Chermak–Delgado step (M10, work package J)

This file proves `ChermakDelgadoStep` (`Groups/TheoremE/Interfaces.lean`): a finite group `G`
with an abelian subgroup `A` has an abelian normal subgroup of index at most `[G : A]²`. It
proves the stronger form with a characteristic subgroup
(`exists_characteristic_isMulCommutative_index_le_sq`).

The proof is the measuring argument of Chermak and Delgado [CD89, §1] for the measure
`m(H) = |H| |C_G(H)|` of subgroups `H ≤ G` (in [CD89]: `G` acting on `H := G` by conjugation,
with exponent `α = 1`). [CD89] measures only the nonidentity subgroups, which is why its
Lemma 1.1 carries the hypothesis "`A ∩ B ≠ 1` or `m_α ≥ |H|`"; here every subgroup, the trivial
one included, is measured, and no such hypothesis is needed.

1. `m(H) m(K) ≤ m(H ⊔ K) m(H ⊓ K)` (`chermakDelgadoMeasure_mul_le`). This is the product formula
   in the form `|H| |K| ≤ |H ⊔ K| |H ⊓ K|` (`card_mul_card_le_card_sup_mul_card_inf`), applied to
   `H, K` and to `C_G(H), C_G(K)`, with `C_G(H) ⊓ C_G(K) ≤ C_G(H ⊔ K)` and
   `C_G(H) ⊔ C_G(K) ≤ C_G(H ⊓ K)`. So the subgroups of maximal measure are closed under `⊓`, and
   among them there is a least one, `L` (a subgroup of maximal measure of least order).
2. `m(H) ≤ m(C_G(H))`, as `H ≤ C_G(C_G(H))` (`chermakDelgadoMeasure_le_centralizer`), and
   `m(H) ≤ m(φ(H))` for every automorphism `φ` (`chermakDelgadoMeasure_le_map`). So `C_G(L)` and
   every `φ(L)` have maximal measure and contain `L`: `L` is characteristic, and `L ≤ C_G(L)`,
   that is, `L` is abelian (`exists_chermakDelgado`).
3. For an abelian `A`: `|A|² ≤ |A| |C_G(A)| = m(A) ≤ m(L) = |L| |C_G(L)| ≤ |L| |G|`, which is
   `[G : L] ≤ [G : A]²`.

## Main results

* `chermakDelgadoMeasure H = |H| |C_G(H)|`; `chermakDelgadoMeasure_mul_le`,
  `chermakDelgadoMeasure_le_centralizer`, `chermakDelgadoMeasure_le_map`.
* `exists_chermakDelgado`: a characteristic abelian subgroup of maximal measure.
* `exists_characteristic_isMulCommutative_index_le_sq`, and `chermakDelgadoStep`, the proof of
  `ChermakDelgadoStep`.

## References

* [CD89] A. Chermak and A. Delgado, *A measuring argument for finite groups*, Proc. Amer. Math.
  Soc. 107 (1989), no. 4, 907–914 (`docs/papers/CD89`), §1, Lemma 1.1.
-/

open Subgroup

namespace ShortestVectorLIP.TheoremE

section ChermakDelgado

variable {G : Type*} [Group G]

/-- The product formula as an inequality: `|H| |K| ≤ |H ⊔ K| |H ⊓ K|` for subgroups `H, K` of a
finite group (the set `HK ⊆ H ⊔ K` has `|H| |K| / |H ⊓ K|` elements). Proved through
`[H : H ⊓ K] ≤ [H ⊔ K : K]`. -/
theorem card_mul_card_le_card_sup_mul_card_inf [Finite G] (H K : Subgroup G) :
    Nat.card H * Nat.card K ≤ Nat.card ↥(H ⊔ K) * Nat.card ↥(H ⊓ K) := by
  have h1 : K.relIndex H * Nat.card ↥(K ⊓ H) = Nat.card H := relIndex_mul_card K H
  have h2 : K.relIndex (H ⊔ K) * Nat.card ↥(K ⊓ (H ⊔ K)) = Nat.card ↥(H ⊔ K) :=
    relIndex_mul_card K (H ⊔ K)
  rw [inf_of_le_left le_sup_right] at h2
  rw [inf_comm] at h1
  have hne : K.relIndex (H ⊔ K) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at h2
    exact (Nat.card_pos (α := ↥(H ⊔ K))).ne h2
  have h3 : K.relIndex H ≤ K.relIndex (H ⊔ K) := relIndex_le_of_le_right le_sup_left hne
  calc Nat.card H * Nat.card K = K.relIndex H * Nat.card ↥(H ⊓ K) * Nat.card K := by rw [h1]
    _ ≤ K.relIndex (H ⊔ K) * Nat.card ↥(H ⊓ K) * Nat.card K := by gcongr
    _ = Nat.card ↥(H ⊔ K) * Nat.card ↥(H ⊓ K) := by rw [← h2]; ring

/-- `C_G(H) ⊓ C_G(K) ≤ C_G(H ⊔ K)`: an element centralizing `H` and `K` centralizes the subgroup
they generate. -/
theorem centralizer_inf_centralizer_le_centralizer_sup (H K : Subgroup G) :
    centralizer (H : Set G) ⊓ centralizer (K : Set G) ≤ centralizer (↑(H ⊔ K) : Set G) := by
  rw [le_centralizer_iff]
  exact sup_le (le_centralizer_iff.mp inf_le_left) (le_centralizer_iff.mp inf_le_right)

/-- `C_G(H) ⊔ C_G(K) ≤ C_G(H ⊓ K)`. -/
theorem centralizer_sup_centralizer_le_centralizer_inf (H K : Subgroup G) :
    centralizer (H : Set G) ⊔ centralizer (K : Set G) ≤ centralizer (↑(H ⊓ K) : Set G) :=
  sup_le (centralizer_le (SetLike.coe_subset_coe.mpr inf_le_left))
    (centralizer_le (SetLike.coe_subset_coe.mpr inf_le_right))

/-- The **Chermak–Delgado measure** `m(H) = |H| |C_G(H)|` of a subgroup `H` ([CD89, §1], for `G`
acting on itself by conjugation, with `α = 1`). -/
noncomputable def chermakDelgadoMeasure (H : Subgroup G) : ℕ :=
  Nat.card H * Nat.card (centralizer (H : Set G))

/-- The measure of a subgroup of a finite group is positive. -/
theorem chermakDelgadoMeasure_pos [Finite G] (H : Subgroup G) : 0 < chermakDelgadoMeasure H :=
  Nat.mul_pos Nat.card_pos Nat.card_pos

/-- The inequality behind **[CD89, Lemma 1.1]**: `m(H) m(K) ≤ m(H ⊔ K) m(H ⊓ K)`. So if `H` and
`K` have maximal measure, so do `H ⊔ K` and `H ⊓ K`. -/
theorem chermakDelgadoMeasure_mul_le [Finite G] (H K : Subgroup G) :
    chermakDelgadoMeasure H * chermakDelgadoMeasure K ≤
      chermakDelgadoMeasure (H ⊔ K) * chermakDelgadoMeasure (H ⊓ K) := by
  have h1 := card_mul_card_le_card_sup_mul_card_inf H K
  have h2 := card_mul_card_le_card_sup_mul_card_inf (centralizer (H : Set G))
    (centralizer (K : Set G))
  have h3 := card_le_of_le (centralizer_sup_centralizer_le_centralizer_inf H K)
  have h4 := card_le_of_le (centralizer_inf_centralizer_le_centralizer_sup H K)
  unfold chermakDelgadoMeasure
  calc Nat.card H * Nat.card ↥(centralizer (H : Set G)) *
        (Nat.card K * Nat.card ↥(centralizer (K : Set G)))
      = Nat.card H * Nat.card K *
        (Nat.card ↥(centralizer (H : Set G)) * Nat.card ↥(centralizer (K : Set G))) := by ring
    _ ≤ Nat.card ↥(H ⊔ K) * Nat.card ↥(H ⊓ K) *
        (Nat.card ↥(centralizer (H : Set G) ⊔ centralizer (K : Set G)) *
          Nat.card ↥(centralizer (H : Set G) ⊓ centralizer (K : Set G))) :=
        Nat.mul_le_mul h1 h2
    _ ≤ Nat.card ↥(H ⊔ K) * Nat.card ↥(H ⊓ K) *
        (Nat.card ↥(centralizer (↑(H ⊓ K) : Set G)) *
          Nat.card ↥(centralizer (↑(H ⊔ K) : Set G))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul h3 h4)
    _ = _ := by ring

/-- `m(H) ≤ m(C_G(H))`, since `H ≤ C_G(C_G(H))`. -/
theorem chermakDelgadoMeasure_le_centralizer [Finite G] (H : Subgroup G) :
    chermakDelgadoMeasure H ≤ chermakDelgadoMeasure (centralizer (H : Set G)) := by
  unfold chermakDelgadoMeasure
  rw [mul_comm]
  exact Nat.mul_le_mul_left _ (card_le_of_le (le_centralizer_iff.mp le_rfl))

/-- `m(H) ≤ m(φ(H))` for an automorphism `φ` (in fact equality holds). -/
theorem chermakDelgadoMeasure_le_map [Finite G] (H : Subgroup G) (φ : G ≃* G) :
    chermakDelgadoMeasure H ≤ chermakDelgadoMeasure (H.map φ.toMonoidHom) := by
  unfold chermakDelgadoMeasure
  rw [card_map_of_injective (f := φ.toMonoidHom) φ.injective]
  refine Nat.mul_le_mul_left _ ?_
  rw [← card_map_of_injective (K := centralizer (H : Set G)) (f := φ.toMonoidHom) φ.injective]
  refine card_le_of_le ?_
  rw [coe_map]
  exact map_centralizer_le_centralizer_image _ _

/-- **The least subgroup of maximal measure** ([CD89, §1]): a finite group has a characteristic
abelian subgroup `L` of maximal Chermak–Delgado measure. (`L` is the least subgroup of maximal
measure: those are closed under `⊓` by `chermakDelgadoMeasure_mul_le`.) -/
theorem exists_chermakDelgado [Finite G] :
    ∃ L : Subgroup G, (∀ H : Subgroup G, chermakDelgadoMeasure H ≤ chermakDelgadoMeasure L) ∧
      L.Characteristic ∧ IsMulCommutative L := by
  have : Finite (Subgroup G) :=
    Finite.of_injective (fun H : Subgroup G => (H : Set G)) SetLike.coe_injective
  obtain ⟨H₀, hH₀⟩ := Finite.exists_max (chermakDelgadoMeasure (G := G))
  have hpos : 0 < chermakDelgadoMeasure H₀ := chermakDelgadoMeasure_pos H₀
  -- The subgroups of maximal measure are closed under `⊓`.
  have hinf : ∀ H K : Subgroup G, chermakDelgadoMeasure H = chermakDelgadoMeasure H₀ →
      chermakDelgadoMeasure K = chermakDelgadoMeasure H₀ →
      chermakDelgadoMeasure (H ⊓ K) = chermakDelgadoMeasure H₀ := by
    intro H K hH hK
    have h := chermakDelgadoMeasure_mul_le H K
    rw [hH, hK] at h
    have h' := h.trans (Nat.mul_le_mul_right _ (hH₀ (H ⊔ K)))
    exact le_antisymm (hH₀ _) (Nat.le_of_mul_le_mul_left h' hpos)
  -- A subgroup of maximal measure of least order.
  have : Nonempty {H : Subgroup G // chermakDelgadoMeasure H = chermakDelgadoMeasure H₀} :=
    ⟨⟨H₀, rfl⟩⟩
  obtain ⟨⟨L, hL⟩, hLmin⟩ := Finite.exists_min
    (fun H : {H : Subgroup G // chermakDelgadoMeasure H = chermakDelgadoMeasure H₀} =>
      Nat.card H.1)
  -- It is contained in every subgroup of maximal measure.
  have hleast : ∀ H : Subgroup G, chermakDelgadoMeasure H₀ ≤ chermakDelgadoMeasure H →
      L ≤ H := by
    intro H hH
    have hLH := hinf L H hL (le_antisymm (hH₀ H) hH)
    have heq : L ⊓ H = L := eq_of_le_of_card_ge inf_le_left (hLmin ⟨L ⊓ H, hLH⟩)
    exact inf_eq_left.mp heq
  refine ⟨L, fun H => (hH₀ H).trans_eq hL.symm, ?_, ?_⟩
  · rw [characteristic_iff_le_map]
    intro φ
    exact hleast _ (hL.ge.trans (chermakDelgadoMeasure_le_map L φ))
  · rw [← le_centralizer_iff_isMulCommutative]
    exact hleast _ (hL.ge.trans (chermakDelgadoMeasure_le_centralizer L))

/-- **The Chermak–Delgado step, characteristic form**: a finite group with an abelian subgroup
`A` has a characteristic abelian subgroup of index at most `[G : A]²`. -/
theorem exists_characteristic_isMulCommutative_index_le_sq [Finite G] (A : Subgroup G)
    [IsMulCommutative A] :
    ∃ L : Subgroup G, L.Characteristic ∧ IsMulCommutative L ∧ L.index ≤ A.index ^ 2 := by
  obtain ⟨L, hmax, hchar, hcomm⟩ := exists_chermakDelgado (G := G)
  refine ⟨L, hchar, hcomm, ?_⟩
  have hA : Nat.card A * Nat.card A ≤ Nat.card L * Nat.card G :=
    calc Nat.card A * Nat.card A ≤ Nat.card A * Nat.card ↥(centralizer (A : Set G)) :=
          Nat.mul_le_mul_left _ (card_le_of_le (le_centralizer A))
      _ = chermakDelgadoMeasure A := rfl
      _ ≤ chermakDelgadoMeasure L := hmax A
      _ ≤ Nat.card L * Nat.card G := Nat.mul_le_mul_left _ (card_le_card_group _)
  have key : L.index * (Nat.card A * Nat.card A) ≤ A.index ^ 2 * (Nat.card A * Nat.card A) :=
    calc L.index * (Nat.card A * Nat.card A) ≤ L.index * (Nat.card L * Nat.card G) :=
          Nat.mul_le_mul_left _ hA
      _ = Nat.card L * L.index * Nat.card G := by ring
      _ = Nat.card A * A.index * (Nat.card A * A.index) := by
          rw [card_mul_index, card_mul_index]
      _ = A.index ^ 2 * (Nat.card A * Nat.card A) := by ring
  exact Nat.le_of_mul_le_mul_right key (Nat.mul_pos Nat.card_pos Nat.card_pos)

/-- **`ChermakDelgadoStep`** (`Groups/TheoremE/Interfaces.lean`): a finite group with an abelian
subgroup `A` has an abelian normal subgroup of index at most `[G : A]²`. -/
theorem chermakDelgadoStep : ChermakDelgadoStep := by
  intro G _ _ A hA
  obtain ⟨L, hchar, hcomm, hL⟩ := exists_characteristic_isMulCommutative_index_le_sq A
  exact ⟨L, normal_of_characteristic L, hcomm, hL⟩

end ChermakDelgado

end ShortestVectorLIP.TheoremE
