import Mathlib.GroupTheory.Perm.DomMulAct
import ShortestVectorLIP.Groups.AltRecognition.Partition

/-!
# Block size in the partition case of the alternating-group recognition

In the partition case of the alternating-group recognition (implementation of [LST26, Thm. 2.11]
for alternating quotients, after W. M. Kantor, *Polynomial-time algorithms for finding elements
of prime order and Sylow subgroups*, J. Algorithms 6 (1985), §7 [Kan85b]), the point stabilizer
of the primitive action of `G ≅ A_m` on `X` is the stabilizer of a partition of the `m`-set into
`l` blocks of size `k`. The search of `Partition.lean` is complete for `k ≥ 7`. This module shows
that the hypothesis `|G| > 80 |X|³` of the large branch forces `k ≥ 7`.

## Main results

* `IsEqPartition.card_mul_eq`: `l · k = m`.
* `IsEqPartition.card_stabilizer_le`: `|Stab(P)| ≤ (k!)^l · l!` (the stabilizer acts on the set of
  blocks; the kernel preserves every block, and is counted by `DomMulAct.stabilizer_ncard`).
* `factorial_pow_mul_factorial_cube_le`: `((k!)^l · l!)³ ≤ 20 · ((k l)!)²` for `2 ≤ k ≤ 6`,
  `l ≥ 2` (induction on `l`).
* `seven_le_of_isEqPartition`: if `|G| > 80 |X|³` and `ψ(G_x) = Stab(P) ∩ Alt(α)`, then `k ≥ 7`.
  Indeed `80 |G|² < |G_x|³ ≤ ((k!)^l l!)³` while `4 |G|² = (m!)²`.
-/

namespace ShortestVectorLIP

namespace AltRecognition

open Equiv Equiv.Perm MulAction

open scoped Pointwise

/-! ### Counting -/

namespace IsEqPartition

variable {α : Type*} [Fintype α] {P : Set (Set α)} {k : ℕ}

/-- **`l · k = m`** for a partition of `α` into `l` blocks of size `k`. -/
theorem card_mul_eq (hP : IsEqPartition P k) : Nat.card ↥P * k = Fintype.card α := by
  classical
  choose f hfP hfx using hP.exists_mem
  let f' : α → ↥P := fun x => ⟨f x, hfP x⟩
  have hfib : ∀ B : ↥P, Nat.card {x // f' x = B} = k := by
    intro B
    have e : {x // f' x = B} ≃ ↥(B : Set α) := Equiv.subtypeEquivRight fun x => by
      constructor
      · intro h
        rw [← h]
        exact hfx x
      · intro h
        exact Subtype.ext (hP.eq_of_mem (hfP x) B.2 (hfx x) h)
    rw [Nat.card_congr e, Nat.card_coe_set_eq, hP.ncard_eq B.2]
  rw [← Nat.card_eq_fintype_card, ← Nat.card_congr (Equiv.sigmaFiberEquiv f'), Nat.card_sigma]
  simp only [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  rw [Nat.card_eq_fintype_card (α := ↥P)]

/-- **`|Stab(P)| ≤ (k!)^l · l!`** for a partition `P` of `α` into `l` blocks of size `k`. -/
theorem card_stabilizer_le [DecidableEq α] (hP : IsEqPartition P k) :
    Nat.card (stabilizer (Perm α) P) ≤ k.factorial ^ Nat.card ↥P * (Nat.card ↥P).factorial := by
  classical
  choose f hfP hfx using hP.exists_mem
  let f' : α → ↥P := fun x => ⟨f x, hfP x⟩
  let φ := MulAction.toPermHom (stabilizer (Perm α) P) ↥P
  have h1 := φ.ker.card_mul_index
  rw [Subgroup.index_ker] at h1
  have hrange : Nat.card φ.range ≤ (Nat.card ↥P).factorial := by
    rw [← Nat.card_perm]
    exact Subgroup.card_le_card_group _
  have hfib : ∀ B : ↥P, {a | f' a = B}.ncard = k := by
    intro B
    have hB : {a | f' a = B} = (B : Set α) := by
      ext x
      show f' x = B ↔ x ∈ (B : Set α)
      constructor
      · intro h
        rw [← h]
        exact hfx x
      · intro h
        exact Subtype.ext (hP.eq_of_mem (hfP x) B.2 (hfx x) h)
    rw [hB, hP.ncard_eq B.2]
  have hK : {g : Perm α | f' ∘ g = f'}.ncard = k.factorial ^ Nat.card ↥P := by
    rw [DomMulAct.stabilizer_ncard, Finset.prod_congr rfl fun B _ => by rw [hfib B],
      Finset.prod_const, Finset.card_univ, Nat.card_eq_fintype_card]
  have hker : Nat.card φ.ker ≤ k.factorial ^ Nat.card ↥P := by
    rw [← hK, ← Nat.card_coe_set_eq]
    refine Nat.card_le_card_of_injective
      (fun g => ⟨((g : stabilizer (Perm α) P) : Perm α), ?_⟩) ?_
    · have hg := MonoidHom.mem_ker.mp g.2
      funext x
      have hgx : ((g : stabilizer (Perm α) P) • f' x : ↥P) = f' x := by
        have := DFunLike.congr_fun hg (f' x)
        simpa [φ] using this
      have hgx' : ((g : stabilizer (Perm α) P) : Perm α) • f x = f x :=
        congrArg Subtype.val hgx
      have hmem : ((g : stabilizer (Perm α) P) : Perm α) x ∈ f x := by
        have := Set.smul_mem_smul_set (a := ((g : stabilizer (Perm α) P) : Perm α)) (hfx x)
        rwa [hgx', Perm.smul_def] at this
      exact Subtype.ext (hP.eq_of_mem (hfP _) (hfP x) (hfx _) hmem)
    · intro g g' h
      simp only [Subtype.mk.injEq] at h
      exact Subtype.ext (Subtype.ext h)
  rw [← h1]
  exact Nat.mul_le_mul hker hrange

end IsEqPartition

/-! ### A factorial inequality -/

/-- `(k l)! · j! · (l + 1)^j ≤ (k l + j)!` for `j ≤ k`. -/
theorem factorial_mul_mul_pow_le (k l j : ℕ) (hj : j ≤ k) :
    (k * l).factorial * j.factorial * (l + 1) ^ j ≤ (k * l + j).factorial := by
  induction j with
  | zero => simp
  | succ j ih =>
    have ih := ih (by omega)
    have hl : (j + 1) * l ≤ k * l := Nat.mul_le_mul_right l hj
    have h1 : (j + 1) * (l + 1) ≤ k * l + j + 1 := by nlinarith
    calc (k * l).factorial * (j + 1).factorial * (l + 1) ^ (j + 1)
        = ((k * l).factorial * j.factorial * (l + 1) ^ j) * ((j + 1) * (l + 1)) := by
          rw [Nat.factorial_succ, pow_succ]
          ring
      _ ≤ (k * l + j).factorial * (k * l + j + 1) := Nat.mul_le_mul ih h1
      _ = (k * l + (j + 1)).factorial := by
          rw [← Nat.add_assoc, Nat.factorial_succ (k * l + j)]
          ring

/-- `k! ≤ 3^(2k - 3)` for `2 ≤ k ≤ 6`. -/
theorem factorial_le_three_pow (k : ℕ) (h2 : 2 ≤ k) (h6 : k ≤ 6) :
    k.factorial ≤ 3 ^ (2 * k - 3) := by
  interval_cases k <;> decide

/-- **`((k!)^l · l!)³ ≤ 20 · ((k l)!)²`** for `2 ≤ k ≤ 6` and `l ≥ 2`. -/
theorem factorial_pow_mul_factorial_cube_le (k l : ℕ) (hk2 : 2 ≤ k) (hk6 : k ≤ 6) (hl : 2 ≤ l) :
    (k.factorial ^ l * l.factorial) ^ 3 ≤ 20 * (k * l).factorial ^ 2 := by
  induction l, hl using Nat.le_induction with
  | base => interval_cases k <;> decide
  | succ l hl ih =>
    have hF := factorial_mul_mul_pow_le k l k le_rfl
    have hc : k.factorial * (l + 1) ^ 3 ≤ (l + 1) ^ (2 * k) := by
      calc k.factorial * (l + 1) ^ 3 ≤ 3 ^ (2 * k - 3) * (l + 1) ^ 3 :=
            Nat.mul_le_mul_right _ (factorial_le_three_pow k hk2 hk6)
        _ ≤ (l + 1) ^ (2 * k - 3) * (l + 1) ^ 3 :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)
        _ = (l + 1) ^ (2 * k) := by
            rw [← pow_add]
            congr 1
            omega
    calc (k.factorial ^ (l + 1) * (l + 1).factorial) ^ 3
        = (k.factorial ^ l * l.factorial) ^ 3 *
            (k.factorial ^ 2 * (k.factorial * (l + 1) ^ 3)) := by
          rw [pow_succ, Nat.factorial_succ]
          ring
      _ ≤ (20 * (k * l).factorial ^ 2) * (k.factorial ^ 2 * (l + 1) ^ (2 * k)) :=
          Nat.mul_le_mul ih (Nat.mul_le_mul_left _ hc)
      _ = 20 * ((k * l).factorial * k.factorial * (l + 1) ^ k) ^ 2 := by ring
      _ ≤ 20 * (k * l + k).factorial ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hF 2)
      _ = 20 * (k * (l + 1)).factorial ^ 2 := by rw [Nat.mul_succ]

/-! ### The large branch forces `k ≥ 7` -/

section Large

variable {α : Type*} [Fintype α] [DecidableEq α] {P : Set (Set α)} {k : ℕ}
  {G X : Type*} [Group G] [MulAction G X]

/-- **Blocks are large in the large branch.** Let `G` act transitively on a finite set `X`, let
`ψ : G →* Sym(α)` be injective with image `Alt(α)`, and suppose `|G| > 80 |X|³`. If `ψ(G_x)` is the
stabilizer in `Alt(α)` of a partition of `α` into blocks of size `k`, then `k ≥ 7`. -/
theorem seven_le_of_isEqPartition [Finite X] [IsPretransitive G X] (ψ : G →* Perm α)
    (hψ : Function.Injective ψ) (hrange : ψ.range = alternatingGroup α)
    (hbig : 80 * Nat.card X ^ 3 < Nat.card G) {x : X} (hP : IsEqPartition P k)
    (hx : (stabilizer G x).map ψ = stabilizer (Perm α) P ⊓ alternatingGroup α) : 7 ≤ k := by
  by_contra hk
  have hGfin : Finite G := Finite.of_injective ψ hψ
  have hml : Nat.card ↥P * k = Fintype.card α := hP.card_mul_eq
  have hk2 := hP.2.2.1
  have hkm := hP.2.2.2
  have hl2 : 2 ≤ Nat.card ↥P := by
    by_contra h
    interval_cases (Nat.card ↥P) <;> omega
  -- `|G| = |G_x| · |X|`
  have horb : Nat.card G = Nat.card (stabilizer G x) * Nat.card X := by
    rw [← (stabilizer G x).card_mul_index, index_stabilizer_of_transitive G x]
  -- `|G_x| ≤ (k!)^l · l!`
  have hs : Nat.card (stabilizer G x) ≤
      k.factorial ^ Nat.card ↥P * (Nat.card ↥P).factorial := by
    calc Nat.card (stabilizer G x) = Nat.card ((stabilizer G x).map ψ) :=
          (Subgroup.card_map_of_injective hψ).symm
      _ = Nat.card ↥(stabilizer (Perm α) P ⊓ alternatingGroup α) := by rw [hx]
      _ ≤ Nat.card (stabilizer (Perm α) P) := Subgroup.card_le_of_le inf_le_left
      _ ≤ _ := hP.card_stabilizer_le
  -- `2 |G| = m!`
  have hG2 : 2 * Nat.card G = (Fintype.card α).factorial := by
    have h1 : Nat.card G = Nat.card (alternatingGroup α) := by
      rw [← hrange]
      exact Nat.card_congr (MonoidHom.ofInjective hψ).toEquiv
    have : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    rw [h1, two_mul_nat_card_alternatingGroup, Nat.card_perm, Nat.card_eq_fintype_card]
  have hineq := factorial_pow_mul_factorial_cube_le k (Nat.card ↥P) hk2 (by omega) hl2
  rw [show k * Nat.card ↥P = Fintype.card α by rw [← hml, Nat.mul_comm]] at hineq
  -- `80 |X|² < |G_x|`, hence `80 |G|² < |G_x|³`
  have hn : 0 < Nat.card X := @Nat.card_pos _ ⟨x⟩ _
  have hs0 : 0 < Nat.card (stabilizer G x) := Nat.card_pos
  have h1 : 80 * Nat.card X ^ 2 < Nat.card (stabilizer G x) := by
    rw [horb] at hbig
    have : 80 * Nat.card X ^ 2 * Nat.card X < Nat.card (stabilizer G x) * Nat.card X := by
      calc 80 * Nat.card X ^ 2 * Nat.card X = 80 * Nat.card X ^ 3 := by ring
        _ < _ := hbig
    exact Nat.lt_of_mul_lt_mul_right this
  have h2 : 80 * Nat.card G ^ 2 < Nat.card (stabilizer G x) ^ 3 := by
    rw [horb]
    calc 80 * (Nat.card (stabilizer G x) * Nat.card X) ^ 2
        = (80 * Nat.card X ^ 2) * Nat.card (stabilizer G x) ^ 2 := by ring
      _ < Nat.card (stabilizer G x) * Nat.card (stabilizer G x) ^ 2 :=
          Nat.mul_lt_mul_of_pos_right h1 (by positivity)
      _ = Nat.card (stabilizer G x) ^ 3 := by ring
  have h3 := Nat.pow_le_pow_left hs 3
  have h4 : 20 * (Fintype.card α).factorial ^ 2 = 80 * Nat.card G ^ 2 := by
    rw [← hG2]
    ring
  exact absurd (h2.trans_le (h3.trans (hineq.trans h4.le))) (lt_irrefl _)

end Large

end AltRecognition

end ShortestVectorLIP
