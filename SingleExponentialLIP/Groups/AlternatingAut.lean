import Mathlib.GroupTheory.GroupAction.Jordan
import Mathlib.GroupTheory.SpecificGroups.Alternating.Centralizer
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.Group

/-!
# Automorphisms of alternating groups

This module proves the facts about alternating groups that Lemma 10 (*A faithful permutation
action of small degree*, §4) of the paper *Lattice Isomorphism in Single-Exponential Time via the
Geometry of Shortest Vectors* uses without citation. The proof of Lemma 10 states:

> To identify `I_A` without choices of simple-group names, test whether the computed degree `t_i`
> satisfies `t_i ≥ 7` and `|S_i| = t_i!/2`. Indeed, the image then has index two in `Sym(t_i)`.
> Conversely `Alt(t)` acts on `t` points and has order `t!/2 > (t − 1)!` for `t ≥ 7`. [...]
> There is a unique bijection `β_{h,i} : Ω_i → Ω_{hi}` such that for every `x ∈ S_i`,
> `β_{h,i} α_i(x) = α_{hi}(h x h⁻¹) β_{h,i}`. Indeed `α_i(S_i)` is the index-two alternating
> subgroup, `Aut(Alt(t_i)) = Sym(t_i)` for `t_i ≥ 7`, and the centralizer of this natural action
> is trivial. [...] Uniqueness gives `β_{gh,i} = β_{g,hi} β_{h,i}`, hence an action of `H`. [...]
> Since `v₂(t!/2) ≥ ⌊t/2⌋ − 1`, [...]

All statements are proved here, with no cited hypotheses. They are stated for an arbitrary finite
type `α` with `n = Fintype.card α` points, with specializations to `Fin t`.

## Main results

* `SingleExponentialLIP.factorial_pred_lt_factorial_div_two`: `(t - 1)! < t!/2` for `t ≥ 3`.
* `SingleExponentialLIP.div_two_sub_one_le_padicValNat_factorial_div_two`:
  `⌊t/2⌋ - 1 ≤ v₂(t!/2)` (Legendre), also in `multiplicity` form.
* `SingleExponentialLIP.not_injective_alternatingGroup_toPerm_of_card_lt`: `Alt(α)` (`n ≥ 3`)
  has no faithful action on fewer than `n` points.
* `SingleExponentialLIP.centralizer_alternatingGroup_eq_bot`: the centralizer of `Alt(α)` in
  `Sym(α)` is trivial for `n ≥ 4`.
* `SingleExponentialLIP.subgroup_eq_alternatingGroup_of_index_eq_two`,
  `SingleExponentialLIP.subgroup_eq_alternatingGroup_of_nat_card_eq`,
  `SingleExponentialLIP.range_eq_alternatingGroup_of_injective`: a subgroup of `Sym(α)` of index
  two, or of order `n!/2`, is `Alt(α)` (any `n`).
* `SingleExponentialLIP.isThreeCycle_mulAut_apply`: for `n ≥ 7` every automorphism of `Alt(α)`
  maps 3-cycles to 3-cycles.
* `SingleExponentialLIP.bijective_conjNormal_alternatingGroup`,
  `SingleExponentialLIP.bijective_conjNormal_alternatingGroup_fin`,
  `SingleExponentialLIP.permMulEquivMulAutAlternatingGroup`,
  `SingleExponentialLIP.existsUnique_perm_conj_eq_mulAut_fin`: `Aut(Alt(n)) = Sym(n)` for
  `n ≥ 7`; the conjugation map is injective already for `n ≥ 4`
  (`SingleExponentialLIP.injective_conjNormal_alternatingGroup`).
* `SingleExponentialLIP.existsUnique_equiv_of_mulEquiv_alternatingGroup`,
  `SingleExponentialLIP.existsUnique_equiv_comp_eq_of_mulEquiv_fin`,
  `SingleExponentialLIP.existsUnique_equiv_comp_eq_of_nat_card_eq_fin`: an isomorphism
  `φ : Alt(α) ≃* Alt(α')` with `n ≥ 7` is induced by a unique bijection `β : α ≃ α'`,
  `β ∘ x = φ x ∘ β`; in particular `|α| = |α'|`
  (`SingleExponentialLIP.card_eq_of_mulEquiv_alternatingGroup`).
* `SingleExponentialLIP.alternatingGroupTransportEquiv` (this unique `β`) and
  `SingleExponentialLIP.alternatingGroupTransportEquiv_trans`: the cocycle identity
  `β_{gh,i} = β_{g,hi} β_{h,i}` of Lemma 10.

## Proof of `Aut(Alt(n)) = Sym(n)` for `n ≥ 7`

1. *3-cycles are characteristic* (`isThreeCycle_mulAut_apply`). An element of order 3 has cycle
   type `3^k`. Its centralizer in `Sym(n)` has order `3^k k! (n - 3k)!`
   (`Equiv.Perm.nat_card_centralizer`) and, for `n ≥ 5`, contains an odd permutation
   (`Equiv.Perm.centralizer_le_alternating_iff`), so its centralizer in `Alt(n)` has half that
   order. An automorphism preserves orders of elements and of centralizers, and
   `3^k k! (n - 3k)! < 3 (n - 3)!` for `k ≥ 2`, `3k ≤ n`, `n ≥ 7`. At `n = 6`, `k = 2` the two
   sides are equal; this is where the argument (and the theorem) fails for `Alt(6)`.
2. *Point stabilizers go to point stabilizers* (`exists_stabilizer_map_eq`). The image `K` of the
   stabilizer `Alt(n)_a ≅ Alt(n - 1)` is a simple subgroup of order `(n - 1)!/2` containing a
   3-cycle. Every proper subgroup of `K` has index at least `n - 1` (the coset action is faithful
   since `K` is simple, `Subgroup.index_normalCore_dvd_factorial_index`, and
   `(n - 2)! < (n - 1)!/2`). Hence every `K`-orbit of a moved point has at least `n - 1` points;
   if `K` fixed no point it would be transitive, then primitive (a block system would give a
   proper subgroup of index dividing `n` properly, hence at most `n/2 < n - 1`), and Jordan's
   theorem (`Equiv.Perm.alternatingGroup_le_of_isPreprimitive_of_isThreeCycle_mem`) would give
   `Alt(n) ≤ K`, contradicting `|K| < |Alt(n)|`. So `K` fixes a point `b`, and `K = Alt(n)_b`
   by comparing orders. Simplicity of `Alt(n - 1)` for `n - 1 ≥ 5` is Mathlib's
   `alternatingGroup.isSimpleGroup`.
3. *Assembly* (`exists_conjNormal_eq_mulAut`). The point `b` is unique, so `a ↦ b` is a map `β`;
   it satisfies `β (g a) = φ(g) (β a)` and is injective, so `φ` is conjugation by the
   permutation `β`. Uniqueness of `β` is the triviality of the centralizer.

## Range of validity

The bijectivity of `Sym(n) → Aut(Alt(n))` is proved here for `n ≥ 7`, as Lemma 10 needs. It is
false for `n = 3` (`Alt(3)` is abelian, so conjugation is not injective;
`not_injective_conjNormal_alternatingGroup_fin_three`) and for `n = 2`; it is also false for
`n = 6`, where `Alt(6)` has an outer automorphism (a standard fact, not formalized here). For
`n ∈ {0, 1, 4, 5}` it holds (standard, not formalized here; injectivity for `n ≥ 4` is
`injective_conjNormal_alternatingGroup`).
-/

namespace SingleExponentialLIP

open Equiv Equiv.Perm

section Arithmetic

open scoped Nat

/-- **Lemma 10, order comparison.** `(t - 1)! < t!/2` for `t ≥ 3`, so `Alt(t)` does not embed into
`Sym(t - 1)`. -/
theorem factorial_pred_lt_factorial_div_two {t : ℕ} (ht : 3 ≤ t) : (t - 1)! < t ! / 2 := by
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  rw [Nat.add_sub_cancel, Nat.factorial_succ, Nat.lt_iff_add_one_le,
    Nat.le_div_iff_mul_le (by norm_num)]
  have h2 : 2 ≤ s ! := by
    simpa using Nat.factorial_le (show 2 ≤ s by omega)
  nlinarith

/-- **Lemma 10, 2-adic valuation.** `⌊t/2⌋ - 1 ≤ v₂(t!/2)`, in terms of `multiplicity`
(Legendre's formula `multiplicity_factorial_mul`). The subtraction is truncated, so the statement
is trivial for `t ≤ 3`. -/
theorem div_two_sub_one_le_multiplicity_factorial_div_two (t : ℕ) :
    t / 2 - 1 ≤ multiplicity 2 (t ! / 2) := by
  rcases Nat.lt_or_ge t 2 with ht | ht
  · have : t / 2 = 0 := Nat.div_eq_of_lt ht
    omega
  have hdvd : 2 ∣ t ! := Nat.dvd_factorial (by norm_num) ht
  have hpos : t ! / 2 ≠ 0 := by
    have := Nat.factorial_pos t
    omega
  have hsplit : t ! = 2 * (t ! / 2) := (Nat.mul_div_cancel' hdvd).symm
  have hval : multiplicity 2 (t !) = 1 + multiplicity 2 (t ! / 2) := by
    conv_lhs => rw [hsplit]
    rw [Nat.multiplicity_mul (by norm_num) hpos, Nat.Prime.multiplicity_self]
  have hleg : multiplicity 2 (t !) = multiplicity 2 (t / 2)! + t / 2 := by
    rw [← multiplicity_mul_div_factorial t, multiplicity_factorial_mul]
  omega

/-- **Lemma 10, 2-adic valuation.** `⌊t/2⌋ - 1 ≤ v₂(t!/2)`, with `v₂ = padicValNat 2`. -/
theorem div_two_sub_one_le_padicValNat_factorial_div_two (t : ℕ) :
    t / 2 - 1 ≤ padicValNat 2 (t ! / 2) := by
  rw [Nat.padicValNat_def]
  exact div_two_sub_one_le_multiplicity_factorial_div_two t

/-- `3^(j+1) (j+2)! m! ≤ (m + 3j + 3)!`, strictly unless `j = m = 0`. -/
private lemma three_pow_mul_factorial_mul_factorial_le (m j : ℕ) :
    3 ^ (j + 1) * (j + 2)! * m ! ≤ (m + 3 * j + 3)! ∧
      (1 ≤ m ∨ 1 ≤ j → 3 ^ (j + 1) * (j + 2)! * m ! < (m + 3 * j + 3)!) := by
  induction j with
  | zero =>
    have h : (m + 3 * 0 + 3)! = (m + 3) * (m + 2) * (m + 1) * m ! := by
      rw [show m + 3 * 0 + 3 = (m + 2) + 1 by ring, Nat.factorial_succ,
        show m + 2 = (m + 1) + 1 by ring, Nat.factorial_succ, Nat.factorial_succ]
      ring
    have h6 : 3 ^ (0 + 1) * (0 + 2)! * m ! = 6 * m ! := by
      norm_num [Nat.factorial]
    have hge : 6 ≤ (m + 3) * (m + 2) * (m + 1) := by
      calc 6 = 3 * 2 * 1 := by norm_num
        _ ≤ (m + 3) * (m + 2) * (m + 1) := by gcongr <;> omega
    refine ⟨?_, ?_⟩
    · rw [h, h6]
      exact Nat.mul_le_mul_right _ hge
    · intro hmj
      rcases hmj with hm1 | hj
      · rw [h, h6]
        have : 6 < (m + 3) * (m + 2) * (m + 1) := by
          calc 6 < 4 * 3 * 2 := by norm_num
            _ ≤ (m + 3) * (m + 2) * (m + 1) := by gcongr <;> omega
        exact Nat.mul_lt_mul_of_pos_right this (Nat.factorial_pos m)
      · omega
  | succ j ih =>
    have h : (m + 3 * (j + 1) + 3)! =
        (m + 3 * j + 6) * (m + 3 * j + 5) * (m + 3 * j + 4) * (m + 3 * j + 3)! := by
      rw [show m + 3 * (j + 1) + 3 = (m + 3 * j + 5) + 1 by ring, Nat.factorial_succ,
        show m + 3 * j + 5 = (m + 3 * j + 4) + 1 by ring, Nat.factorial_succ,
        show m + 3 * j + 4 = (m + 3 * j + 3) + 1 by ring, Nat.factorial_succ]
      ring
    have hl : 3 ^ (j + 1 + 1) * (j + 1 + 2)! * m ! =
        (3 * (j + 3)) * (3 ^ (j + 1) * (j + 2)! * m !) := by
      rw [show j + 1 + 2 = (j + 2) + 1 by ring, Nat.factorial_succ, pow_succ]
      ring
    have hk : 3 * (j + 3) < (m + 3 * j + 6) * (m + 3 * j + 5) * (m + 3 * j + 4) := by
      have h1 : 20 ≤ (m + 3 * j + 5) * (m + 3 * j + 4) := by nlinarith
      nlinarith
    have hlt : 3 ^ (j + 1 + 1) * (j + 1 + 2)! * m ! < (m + 3 * (j + 1) + 3)! := by
      rw [hl, h]
      calc 3 * (j + 3) * (3 ^ (j + 1) * (j + 2)! * m !)
          ≤ 3 * (j + 3) * (m + 3 * j + 3)! := Nat.mul_le_mul_left _ ih.1
        _ < (m + 3 * j + 6) * (m + 3 * j + 5) * (m + 3 * j + 4) * (m + 3 * j + 3)! :=
          Nat.mul_lt_mul_of_pos_right hk (Nat.factorial_pos _)
    exact ⟨hlt.le, fun _ => hlt⟩

/-- The centralizer orders of `k ≥ 2` disjoint 3-cycles and of one 3-cycle differ for `n ≥ 7`:
`3^k k! (n - 3k)! < 3 (n - 3)!`. (Equality holds at `n = 6`, `k = 2`.) -/
private lemma three_pow_mul_factorial_mul_factorial_lt {n k : ℕ} (hk : 2 ≤ k) (hkn : 3 * k ≤ n)
    (hn : 7 ≤ n) : 3 ^ k * k ! * (n - 3 * k)! < 3 * (n - 3)! := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  set m := n - 3 * (j + 2) with hm
  have hn3 : n - 3 = m + 3 * j + 3 := by omega
  have key := (three_pow_mul_factorial_mul_factorial_le m j).2 (by omega)
  rw [hn3, pow_succ]
  calc 3 ^ (j + 1) * 3 * (j + 2)! * m ! = 3 * (3 ^ (j + 1) * (j + 2)! * m !) := by ring
    _ < 3 * (m + 3 * j + 3)! := by omega

end Arithmetic

variable {α : Type*} [Fintype α] [DecidableEq α]

section Centralizer

/-- Two points different from two given points, when `4 ≤ |α|`. -/
private lemma exists_two_ne_of_four_le (h4 : 4 ≤ Fintype.card α) (a b : α) :
    ∃ c d : α, c ≠ a ∧ c ≠ b ∧ d ≠ a ∧ d ≠ b ∧ c ≠ d := by
  have : 1 < (({a, b} : Finset α)ᶜ).card := by
    rw [Finset.card_compl]
    have := Finset.card_le_two (a := a) (b := b)
    omega
  obtain ⟨c, hc, d, hd, hcd⟩ := Finset.one_lt_card.mp this
  simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hc hd
  exact ⟨c, d, hc.1, hc.2, hd.1, hd.2, hcd⟩

private lemma swap_mul_swap_mem_alternatingGroup' {a b c : α} (hab : a ≠ b) (hbc : b ≠ c) :
    swap a b * swap b c ∈ alternatingGroup α := by
  rw [Equiv.Perm.mem_alternatingGroup, map_mul, sign_swap hab, sign_swap hbc]
  decide

/-- **Lemma 10, trivial centralizer.** For `|α| ≥ 4`, the centralizer of `Alt(α)` in `Sym(α)` is
trivial. -/
theorem centralizer_alternatingGroup_eq_bot (h4 : 4 ≤ Fintype.card α) :
    Subgroup.centralizer (alternatingGroup α : Set (Perm α)) = ⊥ := by
  rw [eq_bot_iff]
  intro g hg
  rw [Subgroup.mem_bot]
  by_contra hne
  obtain ⟨a, ha⟩ : ∃ a, g a ≠ a := by
    by_contra h
    push Not at h
    exact hne (Equiv.ext h)
  obtain ⟨c, d, hca, hcga, hda, hdga, hcd⟩ := exists_two_ne_of_four_le h4 a (g a)
  have hxA := swap_mul_swap_mem_alternatingGroup' hca.symm hcd
  have hcomm := (Subgroup.mem_centralizer_iff.mp hg) _ hxA
  have h1 := congrArg (fun p : Perm α => p a) hcomm
  simp only [Perm.coe_mul, Function.comp_apply] at h1
  rw [swap_apply_of_ne_of_ne (Ne.symm hcga) (Ne.symm hdga),
    swap_apply_of_ne_of_ne ha (Ne.symm hcga), swap_apply_of_ne_of_ne hca.symm hda.symm,
    swap_apply_left] at h1
  exact hca (g.injective h1).symm

/-- **Lemma 10, trivial centralizer**, for `Fin t` with `t ≥ 4`. -/
theorem centralizer_alternatingGroup_fin_eq_bot {t : ℕ} (ht : 4 ≤ t) :
    Subgroup.centralizer (alternatingGroup (Fin t) : Set (Perm (Fin t))) = ⊥ :=
  centralizer_alternatingGroup_eq_bot (by rwa [Fintype.card_fin])

end Centralizer

section IndexTwo

/-- **Lemma 10, index two.** The only subgroup of index two of `Sym(α)` is `Alt(α)` (Mathlib's
`Equiv.Perm.eq_alternatingGroup_of_index_eq_two`). -/
theorem subgroup_eq_alternatingGroup_of_index_eq_two {H : Subgroup (Perm α)}
    (hH : H.index = 2) : H = alternatingGroup α :=
  Equiv.Perm.eq_alternatingGroup_of_index_eq_two hH

/-- **Lemma 10, index two.** A subgroup of `Sym(α)` of order `|α|!/2` is `Alt(α)`. (For
`|α| ≤ 1` the hypothesis says `Nat.card H = 0`, which is impossible.) -/
theorem subgroup_eq_alternatingGroup_of_nat_card_eq {H : Subgroup (Perm α)}
    (hH : Nat.card H = (Fintype.card α).factorial / 2) : H = alternatingGroup α := by
  apply Equiv.Perm.eq_alternatingGroup_of_index_eq_two
  have hmul := H.card_mul_index
  rw [Nat.card_perm, Nat.card_eq_fintype_card (α := α), hH] at hmul
  rcases Nat.lt_or_ge (Fintype.card α) 2 with h | h
  · rw [Nat.factorial_eq_one.mpr (by omega)] at hH
    have := Nat.card_pos (α := H)
    omega
  · have hdvd := Nat.dvd_factorial two_pos h
    have hpos : 0 < (Fintype.card α).factorial / 2 :=
      Nat.div_pos (Nat.le_of_dvd (Nat.factorial_pos _) hdvd) two_pos
    have : (Fintype.card α).factorial / 2 * H.index = (Fintype.card α).factorial / 2 * 2 := by
      rw [hmul, Nat.div_mul_cancel hdvd]
    exact Nat.eq_of_mul_eq_mul_left hpos this

/-- **Lemma 10, index two**, for `Fin t`: a subgroup of `Sym(t)` of index two is `Alt(t)`. -/
theorem subgroup_eq_alternatingGroup_fin_of_index_eq_two {t : ℕ}
    {H : Subgroup (Perm (Fin t))} (hH : H.index = 2) : H = alternatingGroup (Fin t) :=
  Equiv.Perm.eq_alternatingGroup_of_index_eq_two hH

/-- **Lemma 10, index two**, for `Fin t`: a subgroup of `Sym(t)` of order `t!/2` is `Alt(t)`. -/
theorem subgroup_eq_alternatingGroup_fin_of_nat_card_eq {t : ℕ}
    {H : Subgroup (Perm (Fin t))} (hH : Nat.card H = t.factorial / 2) :
    H = alternatingGroup (Fin t) :=
  subgroup_eq_alternatingGroup_of_nat_card_eq (by rwa [Fintype.card_fin])

/-- **Lemma 10, identifying `I_A`.** If a group `S` of order `|α|!/2` acts faithfully on `α`,
its image is `Alt(α)`. -/
theorem range_eq_alternatingGroup_of_injective {S : Type*} [Group S] {ρ : S →* Perm α}
    (hρ : Function.Injective ρ) (hS : Nat.card S = (Fintype.card α).factorial / 2) :
    ρ.range = alternatingGroup α :=
  subgroup_eq_alternatingGroup_of_nat_card_eq
    (by rw [← Nat.card_congr (MonoidHom.ofInjective hρ).toEquiv, hS])

/-- **Lemma 10, minimal degree.** For `|α| ≥ 3`, `Alt(α)` has no faithful action on a set with
fewer than `|α|` points, since `|Alt(α)| = |α|!/2 > (|α| - 1)!`. -/
theorem not_injective_alternatingGroup_toPerm_of_card_lt {β : Type*} [Fintype β]
    [DecidableEq β] (h3 : 3 ≤ Fintype.card α) (hlt : Fintype.card β < Fintype.card α)
    (ρ : alternatingGroup α →* Perm β) : ¬ Function.Injective ρ := by
  intro hρ
  have h1 : Nat.card (alternatingGroup α) ≤ Nat.card (Perm β) :=
    Nat.card_le_card_of_injective ρ hρ
  have : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  rw [nat_card_alternatingGroup, Nat.card_perm, Nat.card_eq_fintype_card (α := α),
    Nat.card_eq_fintype_card (α := β)] at h1
  have h2 : (Fintype.card β).factorial ≤ (Fintype.card α - 1).factorial :=
    Nat.factorial_le (by omega)
  have h4 := factorial_pred_lt_factorial_div_two h3
  omega

end IndexTwo

section ThreeCycles

private lemma nat_card_centralizer_mulEquiv_apply {G H : Type*} [Group G] [Group H]
    (φ : G ≃* H) (g : G) :
    Nat.card (Subgroup.centralizer {φ g}) = Nat.card (Subgroup.centralizer {g}) := by
  refine (Nat.card_congr (φ.toEquiv.subtypeEquiv fun x => ?_)).symm
  simp only [Subgroup.mem_centralizer_singleton_iff, MulEquiv.toEquiv_eq_coe,
    MulEquiv.coe_toEquiv, ← map_mul, φ.injective.eq_iff]

private lemma cycleType_eq_replicate_of_orderOf_eq_three {p : Perm α} (hp : orderOf p = 3) :
    p.cycleType = Multiset.replicate (Multiset.card p.cycleType) 3 := by
  obtain ⟨m, hm⟩ := Equiv.Perm.cycleType_prime_order (hp ▸ Nat.prime_three)
  rw [hm, hp, Multiset.card_replicate]

private lemma nat_card_centralizer_of_cycleType_eq_replicate_three {p : Perm α} {k : ℕ}
    (hk : p.cycleType = Multiset.replicate k 3) :
    Nat.card (Subgroup.centralizer {p}) =
      (Fintype.card α - 3 * k).factorial * 3 ^ k * k.factorial := by
  rw [Equiv.Perm.nat_card_centralizer, hk, Multiset.sum_replicate, Multiset.prod_replicate,
    smul_eq_mul, mul_comm k 3]
  rcases k with _ | k
  · simp
  · rw [Multiset.toFinset_replicate]
    simp only [Nat.add_one_ne_zero, ↓reduceIte, Finset.prod_singleton,
      Multiset.count_replicate_self]

private lemma centralizer_not_le_alternatingGroup_of_orderOf_eq_three
    (h5 : 5 ≤ Fintype.card α) {p : Perm α} (hp : orderOf p = 3) :
    ¬ Subgroup.centralizer {p} ≤ alternatingGroup α := by
  intro h
  rw [Equiv.Perm.centralizer_le_alternating_iff] at h
  obtain ⟨-, hcard, hcount⟩ := h
  have hrep := cycleType_eq_replicate_of_orderOf_eq_three hp
  have h3 := hcount 3
  rw [hrep, Multiset.count_replicate_self] at h3
  rw [hrep, Multiset.sum_replicate, smul_eq_mul] at hcard
  have : Multiset.card p.cycleType * 3 ≤ 3 := by
    calc Multiset.card p.cycleType * 3 ≤ 1 * 3 := Nat.mul_le_mul_right _ h3
      _ = 3 := by norm_num
  omega

private lemma two_mul_nat_card_centralizer_alternatingGroup {g : alternatingGroup α}
    (hg : ¬ Subgroup.centralizer {(g : Perm α)} ≤ alternatingGroup α) :
    2 * Nat.card (Subgroup.centralizer {g}) =
      Nat.card (Subgroup.centralizer {(g : Perm α)}) := by
  set C := Subgroup.centralizer {(g : Perm α)}
  have hrel : (alternatingGroup α).relIndex C = 2 := by
    have hdvd := Subgroup.relIndex_dvd_index_of_normal (alternatingGroup α) C
    have hne : (alternatingGroup α).relIndex C ≠ 1 := fun h =>
      hg (Subgroup.relIndex_eq_one.mp h)
    cases subsingleton_or_nontrivial α with
    | inl _ =>
      exact absurd (by rw [Subgroup.index_eq_one.mp alternatingGroup.index_eq_one]; exact le_top) hg
    | inr _ =>
      rw [alternatingGroup.index_eq_two] at hdvd
      rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h | h
      · exact absurd h hne
      · exact h
  have hmap : (Subgroup.centralizer {g}).map (alternatingGroup α).subtype =
      alternatingGroup α ⊓ C := by
    ext x
    simp only [Subgroup.mem_map, Subgroup.mem_centralizer_singleton_iff, Subgroup.mem_inf,
      Subgroup.coe_subtype, C]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.2, by simpa using congrArg Subtype.val hy⟩
    · rintro ⟨hx, hxg⟩
      exact ⟨⟨x, hx⟩, Subtype.ext (by simpa using hxg), rfl⟩
  have hcard : Nat.card (Subgroup.centralizer {g}) = Nat.card (alternatingGroup α ⊓ C :) := by
    rw [← hmap, Subgroup.card_map_of_injective (alternatingGroup α).subtype_injective]
  have := Subgroup.relIndex_mul_card (alternatingGroup α) C
  rw [hrel] at this
  rw [hcard, this]

/-- **3-cycles are characteristic in `Alt(n)`, `n ≥ 7`.** Every automorphism of `Alt(α)` maps
3-cycles to 3-cycles. The proof compares centralizer orders. These orders coincide for `n = 6`,
where (a standard fact, not used here) an outer automorphism of `Alt(6)` exchanges 3-cycles and
double 3-cycles. -/
theorem isThreeCycle_mulAut_apply (h7 : 7 ≤ Fintype.card α)
    (φ : MulAut (alternatingGroup α)) {g : alternatingGroup α}
    (hg : (g : Perm α).IsThreeCycle) : ((φ g : alternatingGroup α) : Perm α).IsThreeCycle := by
  set n := Fintype.card α
  set h := φ g with hh
  have hord : orderOf (h : Perm α) = 3 := by
    rw [Subgroup.orderOf_coe, hh, MulEquiv.orderOf_eq, ← Subgroup.orderOf_coe, hg.orderOf]
  have hrep := cycleType_eq_replicate_of_orderOf_eq_three hord
  set k := Multiset.card (h : Perm α).cycleType with hk
  have hk3 : 3 * k ≤ n := by
    have h1 : (h : Perm α).cycleType.sum = 3 * k := by
      rw [hrep, Multiset.sum_replicate, smul_eq_mul, mul_comm]
    have h2 := Equiv.Perm.sum_cycleType (h : Perm α)
    have h3 := Finset.card_le_univ (h : Perm α).support
    omega
  have hC : Nat.card (Subgroup.centralizer {(h : Perm α)}) =
      Nat.card (Subgroup.centralizer {(g : Perm α)}) := by
    rw [← two_mul_nat_card_centralizer_alternatingGroup
        (centralizer_not_le_alternatingGroup_of_orderOf_eq_three (by omega) hord),
      ← two_mul_nat_card_centralizer_alternatingGroup
        (centralizer_not_le_alternatingGroup_of_orderOf_eq_three (by omega) hg.orderOf),
      hh, nat_card_centralizer_mulEquiv_apply]
  have hg' : (g : Perm α).cycleType = Multiset.replicate 1 3 := by
    rw [Multiset.replicate_one]; exact hg
  rw [nat_card_centralizer_of_cycleType_eq_replicate_three hrep,
    nat_card_centralizer_of_cycleType_eq_replicate_three hg'] at hC
  have hk0 : k ≠ 0 := by
    intro h0
    rw [h0, Multiset.replicate_zero, Equiv.Perm.cycleType_eq_zero] at hrep
    rw [hrep, orderOf_one] at hord
    exact absurd hord (by norm_num)
  have hk1 : k = 1 := by
    by_contra hne
    have hk2 : 2 ≤ k := by omega
    have hlt := three_pow_mul_factorial_mul_factorial_lt hk2 hk3 h7
    have hC' : 3 ^ k * k.factorial * (n - 3 * k).factorial = 3 * (n - 3).factorial := by
      calc 3 ^ k * k.factorial * (n - 3 * k).factorial
          = (n - 3 * k).factorial * 3 ^ k * k.factorial := by ring
        _ = (n - 3 * 1).factorial * 3 ^ 1 * (1 : ℕ).factorial := hC
        _ = 3 * (n - 3).factorial := by simp [mul_comm]
    exact absurd hC' (ne_of_lt hlt)
  unfold Equiv.Perm.IsThreeCycle
  rw [hrep, hk1, Multiset.replicate_one]

end ThreeCycles

section Stabilizers

/-- The stabilizer of `a` in `Alt(α)` is `Alt(α ∖ {a})`, embedded by
`alternatingGroup.ofSubtype`. -/
theorem stabilizer_alternatingGroup_eq_range_ofSubtype (a : α) :
    MulAction.stabilizer (alternatingGroup α) a =
      (alternatingGroup.ofSubtype ({a}ᶜ : Finset α)).range := by
  ext k
  rw [alternatingGroup.mem_range_ofSubtype_iff, MulAction.mem_stabilizer_iff, Subgroup.smul_def,
    Perm.smul_def]
  constructor
  · intro h x hx
    rw [Finset.mem_compl, Finset.mem_singleton]
    rintro rfl
    exact (Equiv.Perm.mem_support.mp hx) h
  · intro h
    by_contra hka
    have := h (Equiv.Perm.mem_support.mpr hka)
    simp at this

private lemma nat_card_compl_singleton (a : α) :
    Nat.card ({a}ᶜ : Finset α) = Fintype.card α - 1 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_coe, Finset.card_compl, Finset.card_singleton]

/-- A point stabilizer in `Alt(α)` has order `(|α| - 1)!/2`, for `|α| ≥ 3`. -/
theorem nat_card_stabilizer_alternatingGroup (h3 : 3 ≤ Fintype.card α) (a : α) :
    Nat.card (MulAction.stabilizer (alternatingGroup α) a) =
      (Fintype.card α - 1).factorial / 2 := by
  rw [stabilizer_alternatingGroup_eq_range_ofSubtype,
    ← Nat.card_congr (MonoidHom.ofInjective alternatingGroup.ofSubtype_injective).toEquiv]
  have : Nontrivial ({a}ᶜ : Finset α) := by
    rw [← Finite.one_lt_card_iff_nontrivial, nat_card_compl_singleton]
    omega
  rw [nat_card_alternatingGroup, nat_card_compl_singleton]

/-- A point stabilizer in `Alt(α)` is simple for `|α| ≥ 6`: it is `Alt(α ∖ {a})`. -/
theorem isSimpleGroup_stabilizer_alternatingGroup (h6 : 6 ≤ Fintype.card α) (a : α) :
    IsSimpleGroup (MulAction.stabilizer (alternatingGroup α) a) := by
  have : IsSimpleGroup (alternatingGroup ({a}ᶜ : Finset α)) :=
    alternatingGroup.isSimpleGroup (by rw [nat_card_compl_singleton]; omega)
  exact ((MonoidHom.ofInjective alternatingGroup.ofSubtype_injective).trans
    (MulEquiv.subgroupCongr
      (stabilizer_alternatingGroup_eq_range_ofSubtype a).symm)).symm.isSimpleGroup

private lemma exists_isThreeCycle_mem_stabilizer_alternatingGroup (h4 : 4 ≤ Fintype.card α)
    (a : α) :
    ∃ x ∈ MulAction.stabilizer (alternatingGroup α) a, (x : Perm α).IsThreeCycle := by
  have : 2 < (({a} : Finset α)ᶜ).card := by
    rw [Finset.card_compl, Finset.card_singleton]; omega
  obtain ⟨b, c, d, hb, hc, hd, hbc, hbd, hcd⟩ := Finset.two_lt_card_iff.mp this
  simp only [Finset.mem_compl, Finset.mem_singleton] at hb hc hd
  have h3 := Equiv.Perm.isThreeCycle_swap_mul_swap_same hbc hbd hcd
  refine ⟨⟨swap b c * swap b d, h3.mem_alternatingGroup⟩, ?_, h3⟩
  rw [MulAction.mem_stabilizer_iff, Subgroup.mk_smul, Perm.smul_def, Perm.coe_mul,
    Function.comp_apply, swap_apply_of_ne_of_ne (Ne.symm hb) (Ne.symm hd),
    swap_apply_of_ne_of_ne (Ne.symm hb) (Ne.symm hc)]

/-- For `|α| ≥ 4`, a point stabilizer in `Alt(α)` determines the point. -/
theorem eq_of_stabilizer_alternatingGroup_le (h4 : 4 ≤ Fintype.card α) {c d : α}
    (h : MulAction.stabilizer (alternatingGroup α) c ≤
      MulAction.stabilizer (alternatingGroup α) d) : c = d := by
  by_contra hcd
  obtain ⟨e, f, hec, hed, hfc, hfd, hef⟩ := exists_two_ne_of_four_le h4 c d
  have hxA := swap_mul_swap_mem_alternatingGroup' (Ne.symm hed) hef
  have hxc : (⟨swap d e * swap e f, hxA⟩ : alternatingGroup α) ∈
      MulAction.stabilizer (alternatingGroup α) c := by
    rw [MulAction.mem_stabilizer_iff, Subgroup.mk_smul, Perm.smul_def, Perm.coe_mul,
      Function.comp_apply, swap_apply_of_ne_of_ne (Ne.symm hec) (Ne.symm hfc),
      swap_apply_of_ne_of_ne hcd (Ne.symm hec)]
  have hxd := h hxc
  rw [MulAction.mem_stabilizer_iff, Subgroup.mk_smul, Perm.smul_def, Perm.coe_mul,
    Function.comp_apply, swap_apply_of_ne_of_ne (Ne.symm hed) (Ne.symm hfd),
    swap_apply_left] at hxd
  exact hed hxd

/-- **Key lemma.** For `|α| = n ≥ 5`, a simple subgroup `G ≤ Sym(α)` of order `(n - 1)!/2` that
contains a 3-cycle fixes a point. (Otherwise it is transitive, hence primitive, and contains
`Alt(α)` by Jordan's theorem.) -/
theorem exists_forall_apply_eq_self_of_isSimpleGroup (h5 : 5 ≤ Fintype.card α)
    (G : Subgroup (Perm α)) [IsSimpleGroup G]
    (hcard : Nat.card G = (Fintype.card α - 1).factorial / 2)
    {c : Perm α} (hc : c.IsThreeCycle) (hcG : c ∈ G) :
    ∃ b : α, ∀ g ∈ G, g b = b := by
  set n := Fintype.card α with hn
  by_contra hfix
  push Not at hfix
  -- every proper subgroup of `G` has index at least `n - 1`
  have hL : ∀ L : Subgroup G, L ≠ ⊤ → n - 1 ≤ L.index := by
    intro L hLtop
    have hcore : L.normalCore = ⊥ := by
      rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal L.normalCore with h | h
      · exact h
      · exact absurd (top_le_iff.mp (h ▸ L.normalCore_le)) hLtop
    have hdvd := L.index_normalCore_dvd_factorial_index
    rw [hcore, Subgroup.index_bot] at hdvd
    have hle : Nat.card G ≤ L.index.factorial := Nat.le_of_dvd (Nat.factorial_pos _) hdvd
    by_contra hlt
    push Not at hlt
    have h1 : L.index.factorial ≤ (n - 2).factorial := Nat.factorial_le (by omega)
    have h2 := factorial_pred_lt_factorial_div_two (t := n - 1) (by omega)
    rw [show n - 1 - 1 = n - 2 by omega] at h2
    omega
  -- hence every orbit has at least `n - 1` points
  have horbit : ∀ b : α, n - 1 ≤ (MulAction.orbit G b).ncard := by
    intro b
    rw [← MulAction.index_stabilizer]
    apply hL
    intro htop
    obtain ⟨g, hgG, hgb⟩ := hfix b
    have hmem : (⟨g, hgG⟩ : G) ∈ MulAction.stabilizer G b := htop ▸ Subgroup.mem_top _
    rw [MulAction.mem_stabilizer_iff, Subgroup.mk_smul, Perm.smul_def] at hmem
    exact hgb hmem
  -- so `G` is transitive
  have htrans : ∀ b c : α, c ∈ MulAction.orbit G b := by
    intro b c
    by_contra hcb
    have hdisj : Disjoint (MulAction.orbit G c) (MulAction.orbit G b) := by
      rw [Set.disjoint_left]
      intro x hxc hxb
      apply hcb
      rw [← MulAction.orbit_eq_iff.mpr hxb, MulAction.orbit_eq_iff.mpr hxc]
      exact MulAction.mem_orbit_self c
    have hu := Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)
    have hle : (MulAction.orbit G c ∪ MulAction.orbit G b).ncard ≤ n := by
      calc _ ≤ (Set.univ : Set α).ncard := Set.ncard_le_ncard (Set.subset_univ _)
        _ = n := by rw [Set.ncard_univ, Nat.card_eq_fintype_card]
    have := horbit b
    have := horbit c
    omega
  have : MulAction.IsPretransitive G α :=
    ⟨fun x y => MulAction.mem_orbit_iff.mp (htrans x y)⟩
  have : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨a⟩ : Nonempty α := inferInstance
  have hindex : (MulAction.stabilizer G a).index = n := by
    rw [MulAction.index_stabilizer, MulAction.orbit_eq_univ, Set.ncard_univ,
      Nat.card_eq_fintype_card]
  -- and primitive: a subgroup strictly between `G_a` and `G` would have index at most `n / 2`
  have hprim : MulAction.IsPreprimitive G α := by
    rw [← MulAction.isCoatom_stabilizer_iff_preprimitive G a]
    refine ⟨?_, fun L hlt => ?_⟩
    · intro htop
      rw [htop, Subgroup.index_top] at hindex
      omega
    · by_contra hLtop
      have h1 := hL L hLtop
      have h2 := Subgroup.relIndex_mul_index hlt.le
      rw [hindex] at h2
      have h3 : (MulAction.stabilizer G a).relIndex L ≠ 1 := fun h =>
        (not_le_of_gt hlt) (Subgroup.relIndex_eq_one.mp h)
      have h4 : (MulAction.stabilizer G a).relIndex L ≠ 0 := by
        have := Subgroup.isFiniteRelIndex_of_finiteIndex (H := MulAction.stabilizer G a) (K := L)
        exact Subgroup.relIndex_ne_zero
      have h5 : 2 * L.index ≤ (MulAction.stabilizer G a).relIndex L * L.index :=
        Nat.mul_le_mul_right _ (by omega)
      omega
  -- Jordan's theorem now gives `Alt(α) ≤ G`, which is too large
  have hA := Equiv.Perm.alternatingGroup_le_of_isPreprimitive_of_isThreeCycle_mem hprim hc hcG
  have hle := Subgroup.card_le_of_le hA
  rw [nat_card_alternatingGroup, Nat.card_eq_fintype_card, hcard, ← hn] at hle
  have h1 : (n - 1).factorial * 2 ≤ n.factorial := by
    rw [← Nat.mul_factorial_pred (show n ≠ 0 by omega)]
    nlinarith [Nat.factorial_pos (n - 1)]
  have h2 : (n - 1).factorial ≤ n.factorial / 2 := (Nat.le_div_iff_mul_le (by norm_num)).mpr h1
  have h3 : (n - 1).factorial / 2 < (n - 1).factorial :=
    Nat.div_lt_self (Nat.factorial_pos _) (by norm_num)
  omega

/-- **Point stabilizers are permuted.** For `|α| ≥ 7`, an automorphism of `Alt(α)` maps the
stabilizer of a point onto the stabilizer of a point. -/
theorem exists_stabilizer_map_eq (h7 : 7 ≤ Fintype.card α) (φ : MulAut (alternatingGroup α))
    (a : α) : ∃ b : α, (MulAction.stabilizer (alternatingGroup α) a).map φ.toMonoidHom =
      MulAction.stabilizer (alternatingGroup α) b := by
  set S := MulAction.stabilizer (alternatingGroup α) a
  set f : alternatingGroup α →* Perm α := (alternatingGroup α).subtype.comp φ.toMonoidHom
  have hf : Function.Injective f := (alternatingGroup α).subtype_injective.comp φ.injective
  have : IsSimpleGroup S := isSimpleGroup_stabilizer_alternatingGroup (by omega) a
  have : IsSimpleGroup (S.map f) := (S.equivMapOfInjective f hf).symm.isSimpleGroup
  have hcard : Nat.card (S.map f) = (Fintype.card α - 1).factorial / 2 := by
    rw [Subgroup.card_map_of_injective hf, nat_card_stabilizer_alternatingGroup (by omega)]
  obtain ⟨x, hxS, hx3⟩ := exists_isThreeCycle_mem_stabilizer_alternatingGroup (by omega) a
  have hfx : (f x).IsThreeCycle := isThreeCycle_mulAut_apply h7 φ hx3
  obtain ⟨b, hb⟩ :=
    exists_forall_apply_eq_self_of_isSimpleGroup (by omega) (S.map f) hcard hfx ⟨x, hxS, rfl⟩
  refine ⟨b, Subgroup.eq_of_le_of_card_ge ?_ ?_⟩
  · rintro y ⟨z, hz, rfl⟩
    rw [MulAction.mem_stabilizer_iff, Subgroup.smul_def, Perm.smul_def]
    exact hb (f z) ⟨z, hz, rfl⟩
  · rw [Subgroup.card_map_of_injective φ.injective, nat_card_stabilizer_alternatingGroup (by omega),
      nat_card_stabilizer_alternatingGroup (by omega)]

end Stabilizers

section Automorphisms

/-- **`Aut(Alt(n)) = Sym(n)` for `n ≥ 7`, surjectivity.** Every automorphism of `Alt(α)`,
`|α| ≥ 7`, is conjugation by a permutation of `α`. -/
theorem exists_conjNormal_eq_mulAut (h7 : 7 ≤ Fintype.card α)
    (φ : MulAut (alternatingGroup α)) : ∃ σ : Perm α, MulAut.conjNormal σ = φ := by
  choose β hβ using exists_stabilizer_map_eq h7 φ
  have hequiv : ∀ (g : alternatingGroup α) (a : α), β (g • a) = φ g • β a := by
    intro g a
    have hle : MulAction.stabilizer (alternatingGroup α) (β a) ≤
        MulAction.stabilizer (alternatingGroup α) ((φ g)⁻¹ • β (g • a)) := by
      rw [← hβ a]
      rintro y ⟨x, hx, rfl⟩
      rw [SetLike.mem_coe, MulAction.mem_stabilizer_iff] at hx
      rw [MulAction.mem_stabilizer_iff]
      have hx' : g * x * g⁻¹ ∈ MulAction.stabilizer (alternatingGroup α) (g • a) := by
        rw [MulAction.mem_stabilizer_iff, mul_smul, mul_smul, inv_smul_smul, hx]
      have hmem : φ.toMonoidHom (g * x * g⁻¹) ∈
          MulAction.stabilizer (alternatingGroup α) (β (g • a)) := by
        rw [← hβ (g • a)]
        exact ⟨g * x * g⁻¹, hx', rfl⟩
      rw [MulAction.mem_stabilizer_iff, MulEquiv.coe_toMonoidHom, map_mul, map_mul, map_inv,
        mul_smul, mul_smul] at hmem
      rw [MulEquiv.coe_toMonoidHom, eq_inv_smul_iff]
      exact hmem
    have heq := eq_of_stabilizer_alternatingGroup_le (by omega) hle
    rw [heq, smul_inv_smul]
  have hinj : Function.Injective β := by
    intro a a' h
    have hS : MulAction.stabilizer (alternatingGroup α) a =
        MulAction.stabilizer (alternatingGroup α) a' := by
      apply Subgroup.map_injective (f := φ.toMonoidHom) φ.injective
      rw [hβ a, hβ a', h]
    exact eq_of_stabilizer_alternatingGroup_le (by omega) hS.le
  set σ : Perm α := Equiv.ofBijective β ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩ with hσ
  refine ⟨σ, ?_⟩
  ext g x
  rw [MulAut.conjNormal_apply]
  obtain ⟨y, rfl⟩ := σ.surjective x
  have := hequiv g y
  rw [Subgroup.smul_def, Perm.smul_def, Subgroup.smul_def, Perm.smul_def] at this
  simp only [Perm.coe_mul, Function.comp_apply, Perm.inv_def, Equiv.symm_apply_apply]
  exact this

/-- **Conjugation is injective for `n ≥ 4`.** The map `Sym(α) → Aut(Alt(α))` has trivial kernel,
since the centralizer of `Alt(α)` is trivial. -/
theorem injective_conjNormal_alternatingGroup (h4 : 4 ≤ Fintype.card α) :
    Function.Injective (MulAut.conjNormal : Perm α →* MulAut (alternatingGroup α)) := by
  rw [injective_iff_map_eq_one]
  intro σ hσ
  have hmem : σ ∈ Subgroup.centralizer (alternatingGroup α : Set (Perm α)) := by
    rw [Subgroup.mem_centralizer_iff]
    intro x hx
    have h := congrArg (fun ψ : MulAut (alternatingGroup α) =>
      ((ψ ⟨x, hx⟩ : alternatingGroup α) : Perm α)) hσ
    simp only [MulAut.conjNormal_apply, MulAut.one_apply] at h
    calc x * σ = σ * x * σ⁻¹ * σ := by rw [h]
      _ = σ * x := by group
  rw [centralizer_alternatingGroup_eq_bot h4] at hmem
  exact Subgroup.mem_bot.mp hmem

/-- **Lemma 10, `Aut(Alt(n)) = Sym(n)` for `n ≥ 7`.** Conjugation `Sym(α) →* Aut(Alt(α))` is
bijective when `|α| ≥ 7`. -/
theorem bijective_conjNormal_alternatingGroup (h7 : 7 ≤ Fintype.card α) :
    Function.Bijective (MulAut.conjNormal : Perm α →* MulAut (alternatingGroup α)) :=
  ⟨injective_conjNormal_alternatingGroup (by omega), fun φ => exists_conjNormal_eq_mulAut h7 φ⟩

/-- **Lemma 10, `Aut(Alt(t)) = Sym(t)` for `t ≥ 7`**: conjugation
`Perm (Fin t) →* MulAut (alternatingGroup (Fin t))` is bijective. -/
theorem bijective_conjNormal_alternatingGroup_fin {t : ℕ} (ht : 7 ≤ t) :
    Function.Bijective
      (MulAut.conjNormal : Perm (Fin t) →* MulAut (alternatingGroup (Fin t))) :=
  bijective_conjNormal_alternatingGroup (by rwa [Fintype.card_fin])

/-- The isomorphism `Sym(α) ≃* Aut(Alt(α))` given by conjugation, for `|α| ≥ 7`. -/
noncomputable def permMulEquivMulAutAlternatingGroup (h7 : 7 ≤ Fintype.card α) :
    Perm α ≃* MulAut (alternatingGroup α) :=
  MulEquiv.ofBijective MulAut.conjNormal (bijective_conjNormal_alternatingGroup h7)

/-- **Lemma 10, `Aut(Alt(n)) = Sym(n)` for `n ≥ 7`.** Every automorphism of `Alt(α)` is
conjugation by a unique permutation. -/
theorem existsUnique_perm_conj_eq_mulAut (h7 : 7 ≤ Fintype.card α)
    (φ : MulAut (alternatingGroup α)) :
    ∃! σ : Perm α, ∀ x : alternatingGroup α,
      ((φ x : alternatingGroup α) : Perm α) = σ * x * σ⁻¹ := by
  obtain ⟨σ, hσ⟩ := exists_conjNormal_eq_mulAut h7 φ
  refine ⟨σ, fun x => by rw [← hσ, MulAut.conjNormal_apply], fun τ hτ => ?_⟩
  apply injective_conjNormal_alternatingGroup (by omega)
  rw [hσ]
  exact MulEquiv.ext fun x => Subtype.ext (by rw [MulAut.conjNormal_apply, hτ x])

/-- **Lemma 10, `Aut(Alt(t)) = Sym(t)` for `t ≥ 7`**: every automorphism of
`alternatingGroup (Fin t)` is conjugation by a unique element of `Perm (Fin t)`. -/
theorem existsUnique_perm_conj_eq_mulAut_fin {t : ℕ} (ht : 7 ≤ t)
    (φ : MulAut (alternatingGroup (Fin t))) :
    ∃! σ : Perm (Fin t), ∀ x : alternatingGroup (Fin t),
      ((φ x : alternatingGroup (Fin t)) : Perm (Fin t)) = σ * x * σ⁻¹ :=
  existsUnique_perm_conj_eq_mulAut (by rwa [Fintype.card_fin]) φ

/-- The bijectivity of `Sym(t) → Aut(Alt(t))` fails for `t = 3`: `Alt(3)` is abelian, so
conjugation by a 3-cycle is the identity automorphism. -/
theorem not_injective_conjNormal_alternatingGroup_fin_three :
    ¬ Function.Injective
      (MulAut.conjNormal : Perm (Fin 3) →* MulAut (alternatingGroup (Fin 3))) := by
  intro hinj
  have hc : IsMulCommutative (alternatingGroup (Fin 3)) :=
    alternatingGroup.isMulCommutative_of_card_le_three (by simp)
  have hcA : (swap 0 1 * swap 1 2 : Perm (Fin 3)) ∈ alternatingGroup (Fin 3) :=
    swap_mul_swap_mem_alternatingGroup' (by decide) (by decide)
  have h1 : MulAut.conjNormal (H := alternatingGroup (Fin 3)) (swap 0 1 * swap 1 2) = 1 := by
    refine MulEquiv.ext fun x => Subtype.ext ?_
    have hcomm := congrArg Subtype.val (hc.is_comm.comm ⟨_, hcA⟩ x)
    simp only [Subgroup.coe_mul] at hcomm
    rw [MulAut.conjNormal_apply, MulAut.one_apply, hcomm, mul_inv_cancel_right]
  have h2 := hinj (h1.trans (map_one _).symm)
  have h3 := congrArg (fun p : Perm (Fin 3) => p 0) h2
  revert h3
  decide

end Automorphisms

section Isomorphisms

variable {α' : Type*} [Fintype α'] [DecidableEq α']

/-- Isomorphic alternating groups of degree at least `3` have the same degree. -/
theorem card_eq_of_mulEquiv_alternatingGroup (h3 : 3 ≤ Fintype.card α)
    (φ : alternatingGroup α ≃* alternatingGroup α') : Fintype.card α' = Fintype.card α := by
  have hA : Nat.card (alternatingGroup α) = Nat.card (alternatingGroup α') :=
    Nat.card_congr φ.toEquiv
  have : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  rw [nat_card_alternatingGroup, Nat.card_eq_fintype_card (α := α)] at hA
  have hlt := factorial_pred_lt_factorial_div_two h3
  have hpos := Nat.factorial_pos (Fintype.card α - 1)
  have h2 : 2 ≤ Fintype.card α' := by
    by_contra hlt2
    have : Subsingleton α' := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    rw [Nat.card_unique] at hA
    omega
  have : Nontrivial α' := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  rw [nat_card_alternatingGroup, Nat.card_eq_fintype_card (α := α')] at hA
  have e1 := Nat.div_mul_cancel (Nat.dvd_factorial two_pos (show 2 ≤ Fintype.card α by omega))
  have e2 := Nat.div_mul_cancel (Nat.dvd_factorial two_pos h2)
  have hfact : (Fintype.card α').factorial = (Fintype.card α).factorial := by
    rw [← e1, ← e2, hA]
  exact (Nat.factorial_inj (by omega)).mp hfact

/-- **Lemma 10, the bijections `β_{h,i}`.** For `|α| ≥ 7`, an isomorphism
`φ : Alt(α) ≃* Alt(α')` is induced by a unique bijection `β : α ≃ α'`:
`β (x ω) = (φ x) (β ω)` for all `x ∈ Alt(α)`, `ω ∈ α`. -/
theorem existsUnique_equiv_of_mulEquiv_alternatingGroup (h7 : 7 ≤ Fintype.card α)
    (φ : alternatingGroup α ≃* alternatingGroup α') :
    ∃! β : α ≃ α', ∀ (x : alternatingGroup α) (ω : α),
      β ((x : Perm α) ω) = ((φ x : alternatingGroup α') : Perm α') (β ω) := by
  have hcard := card_eq_of_mulEquiv_alternatingGroup (by omega) φ
  let e : α ≃ α' := Fintype.equivOfCardEq hcard.symm
  let ψ : MulAut (alternatingGroup α) := φ.trans e.altCongrHom.symm
  obtain ⟨σ, hσ⟩ := exists_conjNormal_eq_mulAut h7 ψ
  obtain ⟨B, hB⟩ : ∃ B : α ≃ α', ∀ (x : alternatingGroup α) (ω : α),
      ((φ x : alternatingGroup α') : Perm α') (B ω) = B ((x : Perm α) ω) := by
    refine ⟨σ.trans e, fun x ω => ?_⟩
    have hφ : φ x = e.altCongrHom (ψ x) := by simp [ψ]
    rw [hφ, Equiv.altCongrHom_apply_coe, Equiv.permCongr_apply, ← hσ, MulAut.conjNormal_apply]
    simp
  refine ⟨B, fun x ω => (hB x ω).symm, fun β' hβ' => ?_⟩
  have hτ : β'.trans B.symm ∈ Subgroup.centralizer (alternatingGroup α : Set (Perm α)) := by
    rw [Subgroup.mem_centralizer_iff]
    intro x hx
    ext ω
    simp only [Perm.coe_mul, Function.comp_apply, Equiv.trans_apply]
    have h1 : β' (x ω) = ((φ ⟨x, hx⟩ : alternatingGroup α') : Perm α') (β' ω) := hβ' ⟨x, hx⟩ ω
    have h2 : ((φ ⟨x, hx⟩ : alternatingGroup α') : Perm α') (β' ω) =
        B (x (B.symm (β' ω))) := by
      have := hB ⟨x, hx⟩ (B.symm (β' ω))
      rwa [B.apply_symm_apply] at this
    rw [h1, h2, B.symm_apply_apply]
  rw [centralizer_alternatingGroup_eq_bot (by omega), Subgroup.mem_bot] at hτ
  ext ω
  have := congrArg (fun p : Perm α => p ω) hτ
  simp only [Equiv.trans_apply, Perm.one_apply] at this
  exact B.symm_apply_eq.mp this

/-- Isomorphic alternating groups `Alt(t) ≃* Alt(t')` with `t ≥ 3` have `t = t'`. -/
theorem eq_of_mulEquiv_alternatingGroup_fin {t t' : ℕ} (ht : 3 ≤ t)
    (φ : alternatingGroup (Fin t) ≃* alternatingGroup (Fin t')) : t = t' := by
  have := card_eq_of_mulEquiv_alternatingGroup (by rwa [Fintype.card_fin]) φ
  simpa using this.symm

/-- **Lemma 10, the bijections `β_{h,i}`**, in the form used there: for subgroups
`A = Alt(t) ≤ Sym(t)` and `A' = Alt(t') ≤ Sym(t')` with `t ≥ 7` and an isomorphism `φ : A ≃* A'`,
there is a unique bijection `β : Fin t ≃ Fin t'` with `β ∘ x = φ x ∘ β` for all `x ∈ A`. The
hypothesis `t' ≥ 7` is not needed: `t' = t` follows (`eq_of_mulEquiv_alternatingGroup_fin`). -/
theorem existsUnique_equiv_comp_eq_of_mulEquiv_fin {t t' : ℕ} (ht : 7 ≤ t)
    {A : Subgroup (Perm (Fin t))} {A' : Subgroup (Perm (Fin t'))}
    (hA : A = alternatingGroup (Fin t)) (hA' : A' = alternatingGroup (Fin t'))
    (φ : A ≃* A') :
    ∃! β : Fin t ≃ Fin t', ∀ x : A,
      ⇑β ∘ ⇑(x : Perm (Fin t)) = ⇑((φ x : A') : Perm (Fin t')) ∘ ⇑β := by
  subst hA hA'
  obtain ⟨β, hβ, huniq⟩ :=
    existsUnique_equiv_of_mulEquiv_alternatingGroup (by rwa [Fintype.card_fin]) φ
  exact ⟨β, fun x => funext (hβ x), fun β' hβ' => huniq β' fun x ω => congrFun (hβ' x) ω⟩

/-- **Lemma 10, the bijections `β_{h,i}`**, with the test of Lemma 10 as hypothesis: subgroups
`A ≤ Sym(t)`, `A' ≤ Sym(t')` of orders `t!/2` and `t'!/2`, `t ≥ 7`. -/
theorem existsUnique_equiv_comp_eq_of_nat_card_eq_fin {t t' : ℕ} (ht : 7 ≤ t)
    {A : Subgroup (Perm (Fin t))} {A' : Subgroup (Perm (Fin t'))}
    (hA : Nat.card A = t.factorial / 2) (hA' : Nat.card A' = t'.factorial / 2)
    (φ : A ≃* A') :
    ∃! β : Fin t ≃ Fin t', ∀ x : A,
      ⇑β ∘ ⇑(x : Perm (Fin t)) = ⇑((φ x : A') : Perm (Fin t')) ∘ ⇑β :=
  existsUnique_equiv_comp_eq_of_mulEquiv_fin ht
    (subgroup_eq_alternatingGroup_fin_of_nat_card_eq hA)
    (subgroup_eq_alternatingGroup_fin_of_nat_card_eq hA') φ

/-- The unique bijection `β : α ≃ α'` inducing an isomorphism `φ : Alt(α) ≃* Alt(α')`,
`|α| ≥ 7` (the map `β_{h,i}` of Lemma 10). -/
noncomputable def alternatingGroupTransportEquiv (h7 : 7 ≤ Fintype.card α)
    (φ : alternatingGroup α ≃* alternatingGroup α') : α ≃ α' :=
  (existsUnique_equiv_of_mulEquiv_alternatingGroup h7 φ).exists.choose

/-- The defining property of `alternatingGroupTransportEquiv`. -/
theorem alternatingGroupTransportEquiv_apply (h7 : 7 ≤ Fintype.card α)
    (φ : alternatingGroup α ≃* alternatingGroup α') (x : alternatingGroup α) (ω : α) :
    alternatingGroupTransportEquiv h7 φ ((x : Perm α) ω) =
      ((φ x : alternatingGroup α') : Perm α') (alternatingGroupTransportEquiv h7 φ ω) :=
  (existsUnique_equiv_of_mulEquiv_alternatingGroup h7 φ).exists.choose_spec x ω

/-- Uniqueness of `alternatingGroupTransportEquiv`. -/
theorem eq_alternatingGroupTransportEquiv (h7 : 7 ≤ Fintype.card α)
    (φ : alternatingGroup α ≃* alternatingGroup α') (β : α ≃ α')
    (hβ : ∀ (x : alternatingGroup α) (ω : α),
      β ((x : Perm α) ω) = ((φ x : alternatingGroup α') : Perm α') (β ω)) :
    β = alternatingGroupTransportEquiv h7 φ :=
  (existsUnique_equiv_of_mulEquiv_alternatingGroup h7 φ).unique hβ
    (alternatingGroupTransportEquiv_apply h7 φ)

/-- **Lemma 10, the cocycle identity `β_{gh,i} = β_{g,hi} β_{h,i}`**: the bijection inducing a
composite isomorphism is the composite of the bijections. -/
theorem alternatingGroupTransportEquiv_trans {α'' : Type*} [Fintype α''] [DecidableEq α'']
    (h7 : 7 ≤ Fintype.card α) (h7' : 7 ≤ Fintype.card α')
    (φ₁ : alternatingGroup α ≃* alternatingGroup α')
    (φ₂ : alternatingGroup α' ≃* alternatingGroup α'') :
    alternatingGroupTransportEquiv h7 (φ₁.trans φ₂) =
      (alternatingGroupTransportEquiv h7 φ₁).trans (alternatingGroupTransportEquiv h7' φ₂) := by
  symm
  apply eq_alternatingGroupTransportEquiv
  intro x ω
  simp only [Equiv.trans_apply, MulEquiv.trans_apply]
  rw [alternatingGroupTransportEquiv_apply, alternatingGroupTransportEquiv_apply]

/-- The bijection inducing the identity automorphism is the identity. -/
theorem alternatingGroupTransportEquiv_refl (h7 : 7 ≤ Fintype.card α) :
    alternatingGroupTransportEquiv h7 (MulEquiv.refl (alternatingGroup α)) = Equiv.refl α :=
  (eq_alternatingGroupTransportEquiv h7 _ _ fun _ _ => rfl).symm

end Isomorphisms

end SingleExponentialLIP
