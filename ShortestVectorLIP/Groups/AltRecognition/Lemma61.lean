import Mathlib.Data.Nat.Choose.Central
import Mathlib.GroupTheory.GroupAction.Jordan
import Mathlib.GroupTheory.GroupAction.Primitive
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.GroupTheory.GroupAction.SubMulAction.OfStabilizer
import Mathlib.Algebra.Group.Pointwise.Set.Card
import ShortestVectorLIP.Groups.AltRecognition.Bochert
import ShortestVectorLIP.Groups.AltRecognition.ThreeCycles

/-!
# Kantor's Lemma 6.1, alternating case

This module proves the alternating case of Lemma 6.1 of W. M. Kantor, *Polynomial-time
algorithms for finding elements of prime order and Sylow subgroups*, J. Algorithms 6 (1985)
478–514 [Kan85b, p. 492], in the form used by the implementation of [LST26, Thm. 2.11] for
alternating quotients:

> LEMMA 6.1. Let `G` be a primitive simple subgroup of `S_n`, where `|G| > n⁸`. Then one of the
> following holds: (i) `G` is `A_m`, acting on the set of `k`-sets of an `m`-set, for some `k`;
> (ii) `G` is `A_m` acting on the set of partitions of an `m`-set into `m/k` sets of size `k`, for
> some `k` satisfying `1 < k < m`; or (iii) [classical groups].

Kantor's proof of the alternating case: "If `G ≅ A_m`, and `M` is the `m`-set upon which `G`
naturally acts, then we may assume that `G_x` is primitive on `M`; for otherwise, (i) or (ii)
holds. By a classical result of Bochert (Wielandt [26, p. 41]), `n = |G : G_x| ≥ ½([½(m+1)]!)`.
Thus, `80n³ > |G|`, which is not the case." Section 7 uses only `|G| > 80n³` ("In fact, we only
need `|G| > 80n³`"), which is the hypothesis here.

## Setting

`G` is an abstract finite group acting primitively and faithfully on a finite set `X` (in the
algorithm, the image of the simple quotient in a faithful primitive action, of degree
`n = |X|`), and `ψ : G →* Sym(α)` is injective with image `Alt(α)` (the hypothesis `G ≅ A_m`,
`m = |α|`). The point stabilizer `G_x` is transported to `ψ(G_x) ≤ Alt(α)`.

## Main results

* `factorial_le_twenty_mul_factorial_half_cube`: `m! ≤ 20 · (⌊(m+1)/2⌋!)³` for every `m`
  (via `(2h)! = C(2h, h) (h!)² ≤ 4^h (h!)² ≤ 20 (h!)³`). Kantor's "`80n³ > |G|`" step is
  `m!/2 ≤ 10 (⌊(m+1)/2⌋!)³ ≤ 80 n³` with `n ≥ ⌊(m+1)/2⌋!/2`.
* `card_le_of_isPreprimitive_map_stabilizer` (the Bochert step): if `ψ(G_x)` is primitive on
  `α` and `G_x ≠ G`, then `|G| ≤ 80 |X|³`.
* `exists_structure_of_not_isPreprimitive`: a subgroup of `Sym(α)` that is not primitive
  stabilizes a nonempty proper subset or an equal partition (`IsEqPartition`). The statement
  mirrors `NikolovSegal.MS.exists_structure_of_not_preprimitive` of AxiomMath/LeanEval-solutions
  (stated there for `Fin n`); the proof here is written independently for a finite type.
* `kantor_lemma61_alt`: **Kantor's Lemma 6.1, alternating case.** If `|G| > 80 |X|³`, then
  `ψ(G_x) = Stab(K) ∩ Alt(α)` for a `k`-set `K` with `1 ≤ k < m/2` (case (i)), or
  `ψ(G_x) = Stab(P) ∩ Alt(α)` for a partition `P` of `α` into blocks of equal size `k`,
  `2 ≤ k < m` (case (ii)); moreover `m ≥ 7`.

The classical-group case (iii) is not needed: the algorithm only has to succeed when the simple
quotient is alternating, and its output is checked by the order test.
-/

namespace ShortestVectorLIP

namespace AltRecognition

open Equiv Equiv.Perm MulAction

open scoped Pointwise

/-! ### Arithmetic -/

/-- `4^h ≤ 20 · h!` for every `h`. -/
theorem four_pow_le_twenty_mul_factorial (h : ℕ) : 4 ^ h ≤ 20 * h.factorial := by
  induction h with
  | zero => simp
  | succ h ih =>
    rcases Nat.lt_or_ge h 3 with hh | hh
    · interval_cases h <;> simp [Nat.factorial]
    · rw [pow_succ, Nat.factorial_succ]
      calc 4 ^ h * 4 ≤ 20 * h.factorial * (h + 1) := Nat.mul_le_mul ih (by omega)
        _ = 20 * ((h + 1) * h.factorial) := by ring

/-- `m! ≤ 20 · (⌊(m+1)/2⌋!)³` for every `m`. -/
theorem factorial_le_twenty_mul_factorial_half_cube (m : ℕ) :
    m.factorial ≤ 20 * ((m + 1) / 2).factorial ^ 3 := by
  set h := (m + 1) / 2 with hh
  have hm : m ≤ 2 * h := by omega
  have hc : (2 * h).choose h * h.factorial * h.factorial = (2 * h).factorial := by
    have := Nat.choose_mul_factorial_mul_factorial (n := 2 * h) (k := h) (by omega)
    rwa [show 2 * h - h = h by omega] at this
  have h4 : (2 * h).choose h ≤ 4 ^ h := by
    rw [← Nat.centralBinom_eq_two_mul_choose]
    exact Nat.centralBinom_le_four_pow h
  calc m.factorial ≤ (2 * h).factorial := Nat.factorial_le hm
    _ = (2 * h).choose h * h.factorial * h.factorial := hc.symm
    _ ≤ 4 ^ h * h.factorial * h.factorial := by gcongr
    _ ≤ 20 * h.factorial * h.factorial * h.factorial := by
        gcongr; exact four_pow_le_twenty_mul_factorial h
    _ = 20 * h.factorial ^ 3 := by ring

/-! ### The Bochert step -/

variable {α : Type*} [Fintype α] [DecidableEq α]

section Transport

variable {G X : Type*} [Group G] [MulAction G X]

/-- If the image of the point stabilizer `G_x` under `ψ : G ≅ Alt(α)` is primitive on `α` and
`G_x ≠ G`, then `|G| ≤ 80 |X|³` (Kantor's Lemma 6.1, alternating case, with Bochert's
theorem). -/
theorem card_le_of_isPreprimitive_map_stabilizer [Finite X] [IsPretransitive G X]
    (ψ : G →* Perm α) (hψ : Function.Injective ψ) (hrange : ψ.range = alternatingGroup α)
    (x : X) (hne : stabilizer G x ≠ ⊤) (hprim : IsPreprimitive ((stabilizer G x).map ψ) α) :
    Nat.card G ≤ 80 * Nat.card X ^ 3 := by
  have hGfin : Finite G := Finite.of_injective ψ hψ
  set M := (stabilizer G x).map ψ with hMdef
  have hMcard : Nat.card M = Nat.card (stabilizer G x) := Subgroup.card_map_of_injective hψ
  have hGcard : Nat.card G = Nat.card (alternatingGroup α) := by
    rw [← hrange]
    exact (Nat.card_congr (MonoidHom.ofInjective hψ).toEquiv)
  -- `α` is nontrivial, since otherwise `G` is trivial
  have hnt : Nontrivial α := by
    by_contra hα
    rw [not_nontrivial_iff_subsingleton] at hα
    apply hne
    apply Subgroup.eq_top_of_card_eq
    have h1 : Nat.card (alternatingGroup α) = 1 := by
      exact Nat.card_eq_one_iff_unique.mpr
        ⟨⟨fun a b => Subtype.ext (Equiv.ext fun _ => Subsingleton.elim _ _)⟩, inferInstance⟩
    have h2 : Nat.card (stabilizer G x) ≤ Nat.card G := Subgroup.card_le_card_group _
    have h3 : 0 < Nat.card (stabilizer G x) := Nat.card_pos
    omega
  -- `Alt(α) ≰ M`
  have hnotle : ¬ alternatingGroup α ≤ M := by
    intro hle
    apply hne
    apply Subgroup.eq_top_of_card_eq
    have h1 : Nat.card (alternatingGroup α) ≤ Nat.card M := Subgroup.card_le_of_le hle
    have h2 : Nat.card (stabilizer G x) ≤ Nat.card G := Subgroup.card_le_card_group _
    omega
  have hB := factorial_le_index_of_isPreprimitive hprim hnotle
  -- `|Sym(α) : M| = 2 |X|`
  have hidx : M.index = 2 * Nat.card X := by
    have h1 := M.index_mul_card
    have h2 := (stabilizer G x).index_mul_card
    rw [index_stabilizer_of_transitive] at h2
    have h3 := two_mul_nat_card_alternatingGroup (α := α)
    have hpos : 0 < Nat.card M := Nat.card_pos
    have : M.index * Nat.card M = 2 * Nat.card X * Nat.card M := by
      rw [h1, ← h3, ← hGcard, ← h2, hMcard]; ring
    exact Nat.eq_of_mul_eq_mul_right hpos this
  rw [hidx] at hB
  have hF := factorial_le_twenty_mul_factorial_half_cube (Nat.card α)
  have h3 := two_mul_nat_card_alternatingGroup (α := α)
  rw [Nat.card_perm] at h3
  have hcube : ((Nat.card α + 1) / 2).factorial ^ 3 ≤ (2 * Nat.card X) ^ 3 :=
    Nat.pow_le_pow_left hB 3
  have : 2 * Nat.card G ≤ 2 * (80 * Nat.card X ^ 3) := by
    rw [hGcard, h3]
    calc (Nat.card α).factorial ≤ 20 * ((Nat.card α + 1) / 2).factorial ^ 3 := hF
      _ ≤ 20 * (2 * Nat.card X) ^ 3 := Nat.mul_le_mul_left 20 hcube
      _ = 2 * (80 * Nat.card X ^ 3) := by ring
  omega

/-- If `G_x` is a maximal subgroup of `G` and `ψ(G_x) ≤ T` for a subgroup `T` of `Sym(α)` not
containing `Alt(α) = ψ(G)`, then `ψ(G_x) = T ∩ Alt(α)`. -/
theorem map_stabilizer_eq_of_le (ψ : G →* Perm α) (hrange : ψ.range = alternatingGroup α)
    {x : X} (hco : IsCoatom (stabilizer G x)) {T : Subgroup (Perm α)}
    (hle : (stabilizer G x).map ψ ≤ T) (hnot : ¬ alternatingGroup α ≤ T) :
    (stabilizer G x).map ψ = T ⊓ alternatingGroup α := by
  have h1 : stabilizer G x ≤ T.comap ψ := Subgroup.map_le_iff_le_comap.mp hle
  have h2 : T.comap ψ ≠ ⊤ := by
    intro htop
    apply hnot
    rw [← hrange]
    rintro _ ⟨g, rfl⟩
    have : g ∈ T.comap ψ := htop ▸ Subgroup.mem_top g
    exact this
  have h3 : T.comap ψ = stabilizer G x := by
    by_contra hc
    exact h2 (hco.2 _ (lt_of_le_of_ne h1 (Ne.symm hc)))
  rw [← h3, Subgroup.map_comap_eq, hrange, inf_comm]

end Transport

/-! ### Non-primitive subgroups of `Sym(α)` -/

/-- `P` is a partition of `α` into blocks of size `k`, with `2 ≤ k < |α|`. -/
def IsEqPartition (P : Set (Set α)) (k : ℕ) : Prop :=
  (∀ x, ∃! b, b ∈ P ∧ x ∈ b) ∧ (∀ b ∈ P, b.ncard = k) ∧ 2 ≤ k ∧ k < Fintype.card α

omit [DecidableEq α] in
/-- A subgroup of `Sym(α)` that is not primitive on `α` stabilizes a nonempty proper subset of `α`
(if it is intransitive) or a partition of `α` into blocks of equal size `k`, `2 ≤ k < |α|` (if it is
transitive and imprimitive). -/
theorem exists_structure_of_not_isPreprimitive (H : Subgroup (Perm α))
    (h : ¬ IsPreprimitive H α) :
    (∃ O : Set α, O.Nonempty ∧ Oᶜ.Nonempty ∧ H ≤ stabilizer (Perm α) O) ∨
      (∃ (P : Set (Set α)) (k : ℕ), IsEqPartition P k ∧ H ≤ stabilizer (Perm α) P) := by
  by_cases htr : IsPretransitive H α
  · right
    obtain ⟨B, hB, hBnt⟩ : ∃ B : Set α, IsBlock H B ∧ ¬ IsTrivialBlock B := by
      by_contra hc
      push Not at hc
      exact h { toIsPretransitive := htr, isTrivialBlock_of_isBlock := fun {B} hB => hc B hB }
    rw [IsTrivialBlock, not_or] at hBnt
    obtain ⟨a, ha, b, hb, hab⟩ := Set.not_subsingleton_iff.mp hBnt.1
    refine ⟨Set.range fun g : H => g • B, B.ncard, ⟨fun y => ?_, ?_, ?_, ?_⟩, ?_⟩
    · obtain ⟨g, hg⟩ := exists_smul_eq H a y
      refine ⟨g • B, ⟨⟨g, rfl⟩, hg ▸ Set.smul_mem_smul_set ha⟩, ?_⟩
      rintro _ ⟨⟨g', rfl⟩, hy⟩
      by_contra hne
      exact Set.disjoint_left.mp (hB hne) hy (hg ▸ Set.smul_mem_smul_set ha)
    · rintro _ ⟨g, rfl⟩
      exact Set.ncard_smul_set g B
    · exact (Set.one_lt_ncard_iff).mpr ⟨a, b, ha, hb, hab⟩
    · rw [← Nat.card_eq_fintype_card, ← Set.ncard_univ]
      exact Set.ncard_lt_ncard (Set.ssubset_univ_iff.mpr hBnt.2)
    · intro σ hσ
      rw [mem_stabilizer_iff]
      ext b'
      rw [Set.mem_smul_set]
      constructor
      · rintro ⟨_, ⟨g, rfl⟩, rfl⟩
        exact ⟨⟨σ, hσ⟩ * g, (mul_smul (⟨σ, hσ⟩ : H) g B).trans rfl⟩
      · rintro ⟨g, rfl⟩
        refine ⟨(⟨σ, hσ⟩⁻¹ * g : H) • B, ⟨_, rfl⟩, ?_⟩
        change (⟨σ, hσ⟩ : H) • ((⟨σ, hσ⟩⁻¹ * g : H) • B) = g • B
        rw [smul_smul, mul_inv_cancel_left]
  · left
    obtain ⟨x, y, hxy⟩ : ∃ x y : α, ∀ g : H, g • x ≠ y := by
      by_contra hc
      push Not at hc
      exact htr ⟨fun x y => hc x y⟩
    refine ⟨orbit H x, ⟨x, mem_orbit_self x⟩, ⟨y, fun hy => ?_⟩, fun σ hσ => ?_⟩
    · obtain ⟨g, hg⟩ := mem_orbit_iff.mp hy
      exact hxy g hg
    · rw [mem_stabilizer_iff]
      exact smul_orbit (⟨σ, hσ⟩ : H) x

/-- The stabilizer of a nonempty proper subset does not contain `Alt(α)`, for `|α| ≥ 3`. -/
theorem not_alternatingGroup_le_stabilizer_set (h3 : 3 ≤ Fintype.card α) {O : Set α}
    (hO : O.Nonempty) (hOc : Oᶜ.Nonempty) : ¬ alternatingGroup α ≤ stabilizer (Perm α) O := by
  intro hle
  obtain ⟨a, ha⟩ := hO
  obtain ⟨z, hz⟩ := hOc
  have haz : a ≠ z := fun h => hz (h ▸ ha)
  obtain ⟨w, -, hwa, hwz⟩ := exists_mem_ne_ne_of_three_le_ncard (T := (Set.univ : Set α))
    (by rw [Set.ncard_univ, Nat.card_eq_fintype_card]; exact h3) a z
  have hc := hle (isThreeCycle_cyc3 haz (Ne.symm hwa) (Ne.symm hwz)).mem_alternatingGroup
  rw [mem_stabilizer_iff] at hc
  have hmem : cyc3 a z w • a ∈ cyc3 a z w • O := Set.smul_mem_smul_set ha
  rw [Perm.smul_def, cyc3_apply_left haz (Ne.symm hwz), hc] at hmem
  exact hz hmem

/-- The stabilizer of an equal partition does not contain `Alt(α)`. -/
theorem IsEqPartition.not_alternatingGroup_le_stabilizer {P : Set (Set α)} {k : ℕ}
    (hP : IsEqPartition P k) : ¬ alternatingGroup α ≤ stabilizer (Perm α) P := by
  intro hle
  obtain ⟨hP1, hP2, hk2, hkm⟩ := hP
  have hne : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨x⟩ := hne
  obtain ⟨b₀, ⟨hb₀, hxb₀⟩, huniq⟩ := hP1 x
  obtain ⟨y, hy, hyx⟩ := Set.exists_ne_of_one_lt_ncard (by rw [hP2 b₀ hb₀]; omega) x
  obtain ⟨z, hz⟩ : ∃ z, z ∉ b₀ := by
    by_contra hc
    push Not at hc
    have : b₀ = Set.univ := Set.eq_univ_of_forall hc
    have h2 := hP2 b₀ hb₀
    rw [this, Set.ncard_univ, Nat.card_eq_fintype_card] at h2
    omega
  have hyz : y ≠ z := fun h => hz (h ▸ hy)
  have hxz : x ≠ z := fun h => hz (h ▸ hxb₀)
  have h4 : 3 < (Set.univ : Set α).ncard := by
    rw [Set.ncard_univ, Nat.card_eq_fintype_card]
    -- two blocks of size at least two
    have hzb : ∃ b₁ ∈ P, z ∈ b₁ := (hP1 z).exists.imp fun _ h => ⟨h.1, h.2⟩
    obtain ⟨b₁, hb₁, hzb₁⟩ := hzb
    obtain ⟨z', hz', hz'z⟩ := Set.exists_ne_of_one_lt_ncard (by rw [hP2 b₁ hb₁]; omega) z
    have hz'b₀ : z' ∉ b₀ := fun h => hz ((hP1 z').unique ⟨hb₀, h⟩ ⟨hb₁, hz'⟩ ▸ hzb₁)
    have hs : ({x, y, z, z'} : Finset α).card = 4 := by
      have hxz' : x ≠ z' := fun h => hz'b₀ (h ▸ hxb₀)
      have hyz' : y ≠ z' := fun h => hz'b₀ (h ▸ hy)
      rw [Finset.card_insert_of_notMem (by simp [Ne.symm hyx, hxz, hxz']),
        Finset.card_insert_of_notMem (by simp [hyz, hyz']),
        Finset.card_insert_of_notMem (by simp [Ne.symm hz'z]), Finset.card_singleton]
    have := Finset.card_le_univ ({x, y, z, z'} : Finset α)
    omega
  obtain ⟨w, -, hwn⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard
    (s := ({x, y, z} : Set α)) (t := Set.univ) (by
      have := Set.ncard_insert_le x ({y, z} : Set α)
      have := Set.ncard_insert_le y ({z} : Set α)
      rw [Set.ncard_singleton] at this
      omega)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hwn
  obtain ⟨hwx, hwy, hwz⟩ := hwn
  have hc := hle (isThreeCycle_cyc3 hyz (Ne.symm hwy) (Ne.symm hwz)).mem_alternatingGroup
  rw [mem_stabilizer_iff] at hc
  have hcx : cyc3 y z w x = x :=
    cyc3_apply_of_ne (Ne.symm hyx) hxz (Ne.symm hwx)
  have h1 : cyc3 y z w • b₀ ∈ P := hc ▸ Set.smul_mem_smul_set hb₀
  have h2 : cyc3 y z w • b₀ = b₀ := by
    refine huniq _ ⟨h1, ?_⟩
    have hmem : cyc3 y z w • x ∈ cyc3 y z w • b₀ := Set.smul_mem_smul_set hxb₀
    rwa [Perm.smul_def, hcx] at hmem
  have hmem : cyc3 y z w • y ∈ cyc3 y z w • b₀ := Set.smul_mem_smul_set hy
  rw [Perm.smul_def, cyc3_apply_left hyz (Ne.symm hwz), h2] at hmem
  exact hz hmem

omit [DecidableEq α] in
/-- A set of exactly half the points and its complement form an equal partition. -/
theorem isEqPartition_pair_compl {O : Set α} (h4 : 4 ≤ Fintype.card α)
    (hO : 2 * O.ncard = Fintype.card α) : IsEqPartition {O, Oᶜ} O.ncard := by
  have hc : Oᶜ.ncard = O.ncard := by
    have := Set.ncard_add_ncard_compl O
    rw [Nat.card_eq_fintype_card] at this
    omega
  refine ⟨fun y => ?_, ?_, by omega, by omega⟩
  · by_cases hy : y ∈ O
    · refine ⟨O, ⟨Set.mem_insert _ _, hy⟩, ?_⟩
      rintro b ⟨hb | hb, hyb⟩
      · exact hb
      · rw [Set.mem_singleton_iff] at hb
        rw [hb] at hyb
        exact absurd hy hyb
    · refine ⟨Oᶜ, ⟨Set.mem_insert_of_mem _ rfl, hy⟩, ?_⟩
      rintro b ⟨hb | hb, hyb⟩
      · rw [hb] at hyb
        exact absurd hyb hy
      · exact hb
  · rintro b (rfl | hb)
    · rfl
    · rw [Set.mem_singleton_iff] at hb
      rw [hb, hc]

omit [Fintype α] [DecidableEq α] in
/-- The stabilizer of a set stabilizes the partition into the set and its complement. -/
theorem stabilizer_le_stabilizer_pair_compl (O : Set α) :
    stabilizer (Perm α) O ≤ stabilizer (Perm α) ({O, Oᶜ} : Set (Set α)) := by
  intro σ hσ
  rw [mem_stabilizer_iff] at hσ ⊢
  have hσc : σ • Oᶜ = Oᶜ := by rw [Set.smul_set_compl, hσ]
  rw [Set.smul_set_insert, Set.smul_set_singleton, hσ, hσc]

/-! ### Kantor's Lemma 6.1, alternating case -/

section Lemma61

variable {G X : Type*} [Group G] [MulAction G X]

/-- **Kantor's Lemma 6.1, alternating case** [Kan85b, p. 492], with the hypothesis
`|G| > 80 n³` of [Kan85b, §7]. Let `G` act primitively and faithfully on a finite set `X`, and
let `ψ : G →* Sym(α)` be injective with image `Alt(α)` (so `G ≅ A_m`, `m = |α|`). If
`|G| > 80 |X|³`, then `m ≥ 7`, and the image `ψ(G_x)` of a point stabilizer is either
(i) `Stab(K) ∩ Alt(α)` for a set `K` with `1 ≤ |K|` and `2|K| < m`, or
(ii) `Stab(P) ∩ Alt(α)` for a partition `P` of `α` into blocks of size `k`, `2 ≤ k < m`. -/
theorem kantor_lemma61_alt [Finite X] [IsPreprimitive G X] [FaithfulSMul G X]
    (ψ : G →* Perm α) (hψ : Function.Injective ψ) (hrange : ψ.range = alternatingGroup α)
    (hbig : 80 * Nat.card X ^ 3 < Nat.card G) (x : X) :
    7 ≤ Fintype.card α ∧
      ((∃ K : Finset α, 1 ≤ K.card ∧ 2 * K.card < Fintype.card α ∧
          (stabilizer G x).map ψ = stabilizer (Perm α) (K : Set α) ⊓ alternatingGroup α) ∨
        (∃ (P : Set (Set α)) (k : ℕ), IsEqPartition P k ∧
          (stabilizer G x).map ψ = stabilizer (Perm α) P ⊓ alternatingGroup α)) := by
  classical
  have hGfin : Finite G := Finite.of_injective ψ hψ
  have hGcard : Nat.card G = Nat.card (alternatingGroup α) := by
    rw [← hrange]
    exact (Nat.card_congr (MonoidHom.ofInjective hψ).toEquiv)
  -- `X` has at least two points
  have hX2 : 2 ≤ Nat.card X := by
    by_contra hlt
    have hsub : Subsingleton X := by
      rw [← Finite.card_le_one_iff_subsingleton]; omega
    have hG1 : Subsingleton G :=
      ⟨fun g h => FaithfulSMul.eq_of_smul_eq_smul (α := X) fun _ => Subsingleton.elim _ _⟩
    have : Nat.card G = 1 := Nat.card_unique
    have : Nonempty X := ⟨x⟩
    have : 1 ≤ Nat.card X ^ 3 := Nat.one_le_pow _ _ Nat.card_pos
    omega
  have hntX : Nontrivial X := by
    rw [← Finite.one_lt_card_iff_nontrivial]; omega
  have hco : IsCoatom (stabilizer G x) := IsPreprimitive.isCoatom_stabilizer_of_isPreprimitive (G := G) (a := x)
  -- `m ≥ 7`
  have hntα : Nontrivial α := by
    by_contra hα
    rw [not_nontrivial_iff_subsingleton] at hα
    have h1 : Nat.card (alternatingGroup α) = 1 := by
      exact Nat.card_eq_one_iff_unique.mpr
        ⟨⟨fun a b => Subtype.ext (Equiv.ext fun _ => Subsingleton.elim _ _)⟩, inferInstance⟩
    have : 80 * 2 ^ 3 ≤ 80 * Nat.card X ^ 3 := Nat.mul_le_mul_left 80 (Nat.pow_le_pow_left hX2 3)
    omega
  have h7 : 7 ≤ Fintype.card α := by
    by_contra hlt
    have h1 := nat_card_alternatingGroup (α := α)
    rw [Nat.card_eq_fintype_card (α := α)] at h1
    have h2 : (Fintype.card α).factorial ≤ (6 : ℕ).factorial := Nat.factorial_le (by omega)
    have h3 : (6 : ℕ).factorial = 720 := by decide
    have : 80 * 2 ^ 3 ≤ 80 * Nat.card X ^ 3 := Nat.mul_le_mul_left 80 (Nat.pow_le_pow_left hX2 3)
    have : (Fintype.card α).factorial / 2 ≤ 360 := by omega
    omega
  refine ⟨h7, ?_⟩
  -- `ψ(G_x)` is not primitive on `α`
  have hnp : ¬ IsPreprimitive ((stabilizer G x).map ψ) α := fun hprim =>
    absurd (card_le_of_isPreprimitive_map_stabilizer ψ hψ hrange x hco.1 hprim) (by omega)
  have h3 : 3 ≤ Fintype.card α := by omega
  rcases exists_structure_of_not_isPreprimitive _ hnp with ⟨O, hO, hOc, hle⟩ | ⟨P, k, hP, hle⟩
  · -- intransitive: a set stabilizer
    have hOeq := map_stabilizer_eq_of_le ψ hrange hco hle
      (not_alternatingGroup_le_stabilizer_set h3 hO hOc)
    have hsum := Set.ncard_add_ncard_compl O
    rw [Nat.card_eq_fintype_card] at hsum
    rcases lt_trichotomy (2 * O.ncard) (Fintype.card α) with hlt | heq | hgt
    · left
      refine ⟨O.toFinset, ?_, ?_, ?_⟩
      · rw [← Set.ncard_eq_toFinset_card']
        exact Nat.succ_le_of_lt ((Set.ncard_pos).mpr hO)
      · rw [← Set.ncard_eq_toFinset_card']; exact hlt
      · rw [Set.coe_toFinset]; exact hOeq
    · right
      refine ⟨{O, Oᶜ}, O.ncard, isEqPartition_pair_compl (by omega) heq, ?_⟩
      exact map_stabilizer_eq_of_le ψ hrange hco
        (hle.trans (stabilizer_le_stabilizer_pair_compl O))
        (isEqPartition_pair_compl (by omega) heq).not_alternatingGroup_le_stabilizer
    · left
      refine ⟨Oᶜ.toFinset, ?_, ?_, ?_⟩
      · rw [← Set.ncard_eq_toFinset_card']
        exact Nat.succ_le_of_lt ((Set.ncard_pos).mpr hOc)
      · rw [← Set.ncard_eq_toFinset_card']; omega
      · rw [Set.coe_toFinset, stabilizer_compl]; exact hOeq
  · -- imprimitive: a partition stabilizer
    right
    exact ⟨P, k, hP, map_stabilizer_eq_of_le ψ hrange hco hle
      hP.not_alternatingGroup_le_stabilizer⟩

end Lemma61

end AltRecognition

end ShortestVectorLIP
