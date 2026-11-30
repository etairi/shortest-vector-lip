import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.Sylow
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.Group

/-!
# Abelian quotients of permutation groups: the bound `2^n`

This module proves the bound on abelian sections that Lemma 14 (*Halving the permutation domain*,
§5.1) of the paper *Lattice Isomorphism in Single-Exponential Time via the Geometry of Shortest
Vectors* takes from Lemma 12 (*Indices controlled by the permutation action*, §5.1), by an
elementary argument that uses neither [KP89] nor the classification of finite simple groups.

The paper's bound (22) is `|U/V| ≤ 2w² 3^{m/3}` for an abelian section `U/V` of the paired image,
from the Kovács–Praeger bound `|G/G'| ≤ 3^{n/3}` for permutation groups of degree `n`
[KP89, Corollary, p. 284]. That bound is proved in
`ShortestVectorLIP.Groups.KovacsPraeger.Corollary` (`kovacsPraeger`), and (22) in its sharp form in
`ShortestVectorLIP.Groups.AbelianSections` (`card_quotient_cube_le`). Lemma 14 uses (22) only
through `3^{m/3} ≤ 2^m`, and Theorem 1 uses the weaker bound `|G/G'| ≤ 2^n` proved here, in the
form `|U/V| ≤ |ker σ| · 2^m` (`card_quotient_le_two_pow`, used by `Halving.lemma12_index_le`).
Steps 2–4 below are reused in the proof of [KP89, Corollary], with [KP89, (14)] in place of
step 1.

## Proof

1. *`p`-groups* (`AbelianQuotientBound.index_normalCore_le_two_pow`). If `P` is a finite
   `p`-group and `T ≤ P`, then `[P : core_P(T)] ≤ 2^{[P : T] - 1}`. The quotient `P/core_P(T)`
   embeds into `Sym(P/T)`, so its order `p^k` divides `d!` with `d = [P : T]`. By Legendre's
   formula `(p - 1) k < d`, and `p ≤ 2^{p-1}`.
2. *Groups whose Sylow subgroups are normal* (`AbelianQuotientBound.card_le_two_pow_sum_index`).
   Let every Sylow subgroup `P_p` of `H` be normal and let `S_i ≤ H` be subgroups with
   `⋂_i core_H(S_i) = 1`. Then `|H| ≤ 2^{Σ_i ([H : S_i] - 1)}`, from `|H| = ∏_p |P_p|` and:
   * Sylow subgroups for distinct primes commute elementwise, so `C_H(P_p) P_p = H`
     (`AbelianQuotientBound.centralizer_sup_eq_top`) and
     `core_{P_p}(S_i ∩ P_p) ≤ core_H(S_i)` (`AbelianQuotientBound.normalCore_subgroupOf_le`).
     So `P_p` embeds into `∏_i P_p/core_{P_p}(S_i ∩ P_p)`, and step 1 gives
     `|P_p| ≤ 2^{Σ_i (d_{p,i} - 1)}` with `d_{p,i} = [P_p : S_i ∩ P_p]`
     (`AbelianQuotientBound.card_le_two_pow_sum_subgroupOf`).
   * In `H/S_i` the `P_p`-orbit of the base point has `d_{p,i}` elements, and the orbits for
     distinct primes meet only in the base point: if `u ∈ P_p`, `v ∈ P_q` and `u⁻¹ v ∈ S_i`,
     then `(u⁻¹ v)^{q^b} = u^{-q^b}` for `v^{q^b} = 1`, and `u` is a power of `u^{q^b}`, so
     `u ∈ S_i` (`AbelianQuotientBound.mem_of_inv_mul_mem`). Hence
     `Σ_p (d_{p,i} - 1) ≤ [H : S_i] - 1`
     (`AbelianQuotientBound.sum_index_subgroupOf_sub_one_le`).
3. *Nilpotent permutation groups* (`AbelianQuotientBound.card_le_two_pow_of_sylow_normal`). For
   `G ≤ Sym(α)` with normal Sylow subgroups, take for `S_i` the stabilizers of orbit
   representatives: their cores fix every point
   (`AbelianQuotientBound.iInf_normalCore_stabilizer_out_eq_bot`), and `Σ_i [G : S_i] = |α|`
   (`AbelianQuotientBound.sum_index_stabilizer_out`). So `|G| ≤ 2^{|α|}`.
4. *Frattini step* (`AbelianQuotientBound.surjective_map_normalizer_abelianization`). If `P` is a
   Sylow subgroup of `G`, then `P G'` is normal and contains `P`, so `N_G(P) G' = G` by Frattini's
   argument, and `G/G'` is a quotient of `N_G(P)/N_G(P)'`
   (`AbelianQuotientBound.card_abelianization_le_normalizer`,
   `AbelianQuotientBound.card_abelianization_dvd_normalizer`).
5. *Induction on `|G|`* (`card_abelianization_le_two_pow`). If every Sylow subgroup of `G` is
   normal, then `|G/G'| ≤ |G| ≤ 2^{|α|}` by step 3. Otherwise some `N_G(P)` is a proper subgroup,
   and step 4 and the induction hypothesis give `|G/G'| ≤ |N_G(P)/N_G(P)'| ≤ 2^{|α|}`.

## Main results

* `ShortestVectorLIP.card_abelianization_le_two_pow`: `|G/G'| ≤ 2^{|α|}` for every
  `G ≤ Sym(α)`.
* `ShortestVectorLIP.card_quotient_le_two_pow`: `|U/V| ≤ |ker σ| · 2^m` for
  `σ : U →* Sym(Fin m)` and `V ⊴ U` with `U/V` abelian (the weak form of the second bound of
  (22), with `|ker σ|` in place of `2w²`; `Halving.lemma12_index_le` bounds `|ker σ|`).

## References

* [KP89] L. G. Kovács and C. E. Praeger, *Finite permutation groups with large abelian
  quotients*, Pacific J. Math. 136 (1989), 283–292 (the sharp bound, proved in
  `ShortestVectorLIP.Groups.KovacsPraeger.Corollary` and not used here).
-/

namespace ShortestVectorLIP

namespace AbelianQuotientBound

/-! ## `p`-groups -/

/-- `p ≤ 2^(p-1)` for every natural number `p`. -/
theorem le_two_pow_pred (p : ℕ) : p ≤ 2 ^ (p - 1) := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · exact Nat.zero_le _
  · have h : p - 1 < 2 ^ (p - 1) := Nat.lt_two_pow_self
    omega

/-- **`p`-groups acting on cosets.** If `P` is a finite `p`-group and `T ≤ P`, then
`[P : core_P(T)] ≤ 2^([P : T] - 1)`: the index of the core is a power `p^k` dividing `[P : T]!`,
so `(p - 1) k < [P : T]` by Legendre's formula, and `p ≤ 2^(p-1)`. -/
theorem index_normalCore_le_two_pow {p : ℕ} [hp : Fact p.Prime] {P : Type*} [Group P]
    [Finite P] (hP : IsPGroup p P) (T : Subgroup P) :
    T.normalCore.index ≤ 2 ^ (T.index - 1) := by
  have hd : T.index ≠ 0 := Subgroup.index_ne_zero_of_finite
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp hP
  have hdvd : T.normalCore.index ∣ p ^ n := by
    rw [← hn]
    exact T.normalCore.index_dvd_card
  obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow hp.out).mp hdvd
  have hfac : p ^ k ∣ T.index.factorial := by
    rw [← hk]
    exact T.index_normalCore_dvd_factorial_index
  have hkle : k ≤ multiplicity p T.index.factorial :=
    (Nat.pow_dvd_iff_le_multiplicity hp.out.ne_one (Nat.factorial_ne_zero _)).mp hfac
  have hleg := sub_one_mul_multiplicity_factorial_lt_of_ne_zero p hd
  have hpk : (p - 1) * k ≤ T.index - 1 := by
    have := Nat.mul_le_mul_left (p - 1) hkle
    omega
  rw [hk]
  calc p ^ k ≤ (2 ^ (p - 1)) ^ k := Nat.pow_le_pow_left (le_two_pow_pred p) k
    _ = 2 ^ ((p - 1) * k) := (pow_mul 2 (p - 1) k).symm
    _ ≤ 2 ^ (T.index - 1) := Nat.pow_le_pow_right (by norm_num) hpk

/-! ## Groups whose Sylow subgroups are normal -/

section SylowNormal

variable {H : Type*} [Group H]

/-- If `u` lies in a `p`-subgroup and `v` in a `q`-subgroup with `p ≠ q`, `u` and `v` commute,
and `u⁻¹ v ∈ S`, then `u ∈ S`: the power `(u⁻¹ v)^(q^b) = u^(-q^b)` lies in `S`, and `q^b` is
prime to the order of `u`. -/
theorem mem_of_inv_mul_mem {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime] (hpq : p ≠ q)
    {P Q : Subgroup H} (hP : IsPGroup p P) (hQ : IsPGroup q Q) {S : Subgroup H} {u v : H}
    (hu : u ∈ P) (hv : v ∈ Q) (huv : Commute u v) (h : u⁻¹ * v ∈ S) : u ∈ S := by
  obtain ⟨a, ha⟩ := hP ⟨u, hu⟩
  obtain ⟨b, hb⟩ := hQ ⟨v, hv⟩
  have ha' : u ^ p ^ a = 1 := by
    have := congrArg Subtype.val ha
    simpa using this
  have hb' : v ^ q ^ b = 1 := by
    have := congrArg Subtype.val hb
    simpa using this
  have hpow : (u⁻¹ * v) ^ q ^ b = (u ^ q ^ b)⁻¹ := by
    rw [huv.inv_left.mul_pow, hb', mul_one, inv_pow]
  have hmem : u ^ q ^ b ∈ S := by
    have := S.pow_mem h (q ^ b)
    rw [hpow] at this
    exact inv_mem_iff.mp this
  have hcop : (q ^ b).Coprime (orderOf u) :=
    Nat.Coprime.coprime_dvd_right (orderOf_dvd_of_pow_eq_one ha')
      (Nat.Coprime.pow b a ((Nat.coprime_primes hq.out hp.out).mpr hpq.symm))
  obtain ⟨m, hm⟩ := exists_pow_eq_self_of_coprime hcop
  rw [← hm]
  exact S.pow_mem hmem m

/-- If all Sylow subgroups of `H` are normal, then a Sylow `p`-subgroup and its centralizer
generate `H`: the join contains a Sylow `q`-subgroup for every prime `q` (for `q ≠ p` inside the
centralizer), so its index has no prime divisor. -/
theorem centralizer_sup_eq_top [Finite H]
    (hH : ∀ (p : ℕ) [Fact p.Prime] (P : Sylow p H), (P : Subgroup H).Normal)
    {p : ℕ} [Fact p.Prime] (P : Sylow p H) :
    Subgroup.centralizer (P : Set H) ⊔ (P : Subgroup H) = ⊤ := by
  rw [← Subgroup.index_eq_one, Nat.eq_one_iff_not_exists_prime_dvd]
  intro q hq hdvd
  have : Fact q.Prime := ⟨hq⟩
  by_cases hqp : q = p
  · subst hqp
    exact P.not_dvd_index (hdvd.trans (Subgroup.index_dvd_of_le le_sup_right))
  · obtain ⟨Q⟩ : Nonempty (Sylow q H) := inferInstance
    have hQ : (Q : Subgroup H) ≤ Subgroup.centralizer (P : Set H) := by
      intro y hy
      rw [Subgroup.mem_centralizer_iff]
      intro x hx
      exact Subgroup.commute_of_normal_of_disjoint _ _ (hH p P) (hH q Q)
        (IsPGroup.disjoint_of_ne p q (Ne.symm hqp) _ _ P.isPGroup Q.isPGroup) x y hx hy
    exact Q.not_dvd_index (hdvd.trans (Subgroup.index_dvd_of_le (hQ.trans le_sup_left)))

/-- Let `P ⊴ H` with `C_H(P) ⊔ P = H`. For `S ≤ H`, the core in `P` of `S ∩ P` lies in the
core of `S` in `H`: write `h = c v` with `c` centralizing `P` and `v ∈ P`. -/
theorem normalCore_subgroupOf_le {P : Subgroup H} [P.Normal]
    (hP : Subgroup.centralizer (P : Set H) ⊔ P = ⊤) (S : Subgroup H) :
    (S.subgroupOf P).normalCore ≤ S.normalCore.subgroupOf P := by
  intro u hu
  rw [Subgroup.mem_subgroupOf]
  intro h
  have hh : h ∈ ((Subgroup.centralizer (P : Set H) ⊔ P : Subgroup H) : Set H) := by
    rw [hP]
    exact Set.mem_univ h
  rw [Subgroup.mul_normal] at hh
  obtain ⟨c, hc, v, hv, rfl⟩ := Set.mem_mul.mp hh
  have h1 : v * (u : H) * v⁻¹ ∈ S := Subgroup.mem_subgroupOf.mp (hu ⟨v, hv⟩)
  have h2 : v * (u : H) * v⁻¹ ∈ P := P.mul_mem (P.mul_mem hv u.2) (P.inv_mem hv)
  have hcomm : v * (u : H) * v⁻¹ * c = c * (v * (u : H) * v⁻¹) :=
    Subgroup.mem_centralizer_iff.mp hc _ h2
  have heq : c * v * (u : H) * (c * v)⁻¹ = v * (u : H) * v⁻¹ := by
    calc c * v * (u : H) * (c * v)⁻¹ = c * (v * (u : H) * v⁻¹) * c⁻¹ := by group
      _ = v * (u : H) * v⁻¹ := by rw [← hcomm, mul_inv_cancel_right]
  rw [heq]
  exact h1

/-- **One prime.** Let `P ⊴ H` be a `p`-subgroup with `C_H(P) ⊔ P = H`, and let `S_i ≤ H` be
subgroups whose cores meet trivially. Then `|P| ≤ 2^{Σ_i ([P : S_i ∩ P] - 1)}`. -/
theorem card_le_two_pow_sum_subgroupOf [Finite H] {p : ℕ} [Fact p.Prime] {P : Subgroup H}
    [P.Normal] (hP : IsPGroup p P) (hPC : Subgroup.centralizer (P : Set H) ⊔ P = ⊤)
    {ι : Type*} [Fintype ι] (S : ι → Subgroup H) (hS : ⨅ i, (S i).normalCore = ⊥) :
    Nat.card P ≤ 2 ^ ∑ i, (((S i).subgroupOf P).index - 1) := by
  have hbot : ⨅ i, ((S i).subgroupOf P).normalCore = ⊥ := by
    rw [eq_bot_iff]
    intro u hu
    rw [Subgroup.mem_iInf] at hu
    have hmem : (u : H) ∈ ⨅ i, (S i).normalCore := by
      rw [Subgroup.mem_iInf]
      intro i
      exact Subgroup.mem_subgroupOf.mp (normalCore_subgroupOf_le hPC (S i) (hu i))
    rw [hS, Subgroup.mem_bot] at hmem
    rw [Subgroup.mem_bot]
    exact Subtype.ext hmem
  calc Nat.card P = (⨅ i, ((S i).subgroupOf P).normalCore).index := by
        rw [hbot, Subgroup.index_bot]
    _ ≤ ∏ i, ((S i).subgroupOf P).normalCore.index := Subgroup.index_iInf_le _
    _ ≤ ∏ i, 2 ^ (((S i).subgroupOf P).index - 1) :=
        Finset.prod_le_prod fun i _ => index_normalCore_le_two_pow hP _
    _ = 2 ^ ∑ i, (((S i).subgroupOf P).index - 1) := Finset.prod_pow_eq_pow_sum _ _ _

/-- **Distinct primes.** Let `P_p` (`p ∈ s`) be `p`-subgroups for distinct primes, commuting
elementwise. For `S ≤ H`, the orbits of the base point of `H/S` under the `P_p` meet only in the
base point, so `Σ_p ([P_p : S ∩ P_p] - 1) ≤ [H : S] - 1`. -/
theorem sum_index_subgroupOf_sub_one_le [Finite H] (s : Finset ℕ) (P : ℕ → Subgroup H)
    (hprime : ∀ p ∈ s, p.Prime) (hP : ∀ p ∈ s, IsPGroup p (P p))
    (hcomm : ∀ p ∈ s, ∀ q ∈ s, p ≠ q → ∀ x ∈ P p, ∀ y ∈ P q, Commute x y)
    (S : Subgroup H) :
    ∑ p ∈ s, ((S.subgroupOf (P p)).index - 1) ≤ S.index - 1 := by
  classical
  have : Fintype (H ⧸ S) := Fintype.ofFinite _
  set x₀ : H ⧸ S := ((1 : H) : H ⧸ S) with hx₀
  have hsmul : ∀ p, ∀ u : P p, u • x₀ = ((u : H) : H ⧸ S) := fun p u => by
    rw [hx₀, Subgroup.smul_def, MulAction.Quotient.smul_coe, smul_eq_mul, mul_one]
  have hstab : ∀ p, MulAction.stabilizer (P p) x₀ = S.subgroupOf (P p) := fun p => by
    ext u
    rw [MulAction.mem_stabilizer_iff, Subgroup.mem_subgroupOf, hsmul, hx₀, QuotientGroup.eq,
      mul_one, inv_mem_iff]
  let A : ℕ → Finset (H ⧸ S) := fun p => (MulAction.orbit (P p) x₀).toFinset.erase x₀
  have hA : ∀ p, (A p).card = (S.subgroupOf (P p)).index - 1 := fun p => by
    have hx : x₀ ∈ (MulAction.orbit (P p) x₀).toFinset :=
      Set.mem_toFinset.mpr (MulAction.mem_orbit_self x₀)
    rw [Finset.card_erase_of_mem hx, ← Set.ncard_eq_toFinset_card', ← hstab p,
      MulAction.index_stabilizer]
  have hdisj : (s : Set ℕ).PairwiseDisjoint A := by
    intro p hp q hq hpq
    rw [Function.onFun, Finset.disjoint_left]
    intro x hxp hxq
    obtain ⟨hx0, hxp⟩ := Finset.mem_erase.mp hxp
    obtain ⟨-, hxq⟩ := Finset.mem_erase.mp hxq
    obtain ⟨u, hu⟩ := MulAction.mem_orbit_iff.mp (Set.mem_toFinset.mp hxp)
    obtain ⟨v, hv⟩ := MulAction.mem_orbit_iff.mp (Set.mem_toFinset.mp hxq)
    rw [hsmul] at hu hv
    have := Fact.mk (hprime p hp)
    have := Fact.mk (hprime q hq)
    have huv : (u : H)⁻¹ * (v : H) ∈ S := QuotientGroup.eq.mp (hu.trans hv.symm)
    have huS : (u : H) ∈ S := mem_of_inv_mul_mem hpq (hP p hp) (hP q hq) u.2 v.2
      (hcomm p hp q hq hpq _ u.2 _ v.2) huv
    apply hx0
    rw [← hu, hx₀, QuotientGroup.eq, mul_one, inv_mem_iff]
    exact huS
  have hsub : s.biUnion A ⊆ Finset.univ.erase x₀ := by
    intro x hx
    obtain ⟨p, -, hxp⟩ := Finset.mem_biUnion.mp hx
    exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hxp).1, Finset.mem_univ _⟩
  calc ∑ p ∈ s, ((S.subgroupOf (P p)).index - 1) = ∑ p ∈ s, (A p).card :=
        Finset.sum_congr rfl fun p _ => (hA p).symm
    _ = (s.biUnion A).card := (Finset.card_biUnion hdisj).symm
    _ ≤ (Finset.univ.erase x₀).card := Finset.card_le_card hsub
    _ = S.index - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Subgroup.index,
          Nat.card_eq_fintype_card]

/-- **All primes.** Let `P_p` (`p ∈ s`) be normal `p`-subgroups for distinct primes with
`C_H(P_p) ⊔ P_p = H` and `|H| = ∏_p |P_p|`, and let `S_i ≤ H` be subgroups whose cores meet
trivially. Then `|H| ≤ 2^{Σ_i ([H : S_i] - 1)}`. -/
theorem card_le_two_pow_sum_index_of_family [Finite H] (s : Finset ℕ) (P : ℕ → Subgroup H)
    (hprime : ∀ p ∈ s, p.Prime) (hP : ∀ p ∈ s, IsPGroup p (P p)) (hN : ∀ p ∈ s, (P p).Normal)
    (hC : ∀ p ∈ s, Subgroup.centralizer (P p : Set H) ⊔ P p = ⊤)
    (hcard : Nat.card H = ∏ p ∈ s, Nat.card (P p))
    {ι : Type*} [Fintype ι] (S : ι → Subgroup H) (hS : ⨅ i, (S i).normalCore = ⊥) :
    Nat.card H ≤ 2 ^ ∑ i, ((S i).index - 1) := by
  have hcomm : ∀ p ∈ s, ∀ q ∈ s, p ≠ q → ∀ x ∈ P p, ∀ y ∈ P q, Commute x y := by
    intro p hp q hq hpq x hx y hy
    have := Fact.mk (hprime p hp)
    have := Fact.mk (hprime q hq)
    exact Subgroup.commute_of_normal_of_disjoint _ _ (hN p hp) (hN q hq)
      (IsPGroup.disjoint_of_ne p q hpq _ _ (hP p hp) (hP q hq)) x y hx hy
  calc Nat.card H = ∏ p ∈ s, Nat.card (P p) := hcard
    _ ≤ ∏ p ∈ s, 2 ^ ∑ i, (((S i).subgroupOf (P p)).index - 1) := by
        refine Finset.prod_le_prod fun p hp => ?_
        have := Fact.mk (hprime p hp)
        have := hN p hp
        exact card_le_two_pow_sum_subgroupOf (hP p hp) (hC p hp) S hS
    _ = 2 ^ ∑ p ∈ s, ∑ i, (((S i).subgroupOf (P p)).index - 1) :=
        Finset.prod_pow_eq_pow_sum _ _ _
    _ = 2 ^ ∑ i, ∑ p ∈ s, (((S i).subgroupOf (P p)).index - 1) := by
        rw [Finset.sum_comm]
    _ ≤ 2 ^ ∑ i, ((S i).index - 1) :=
        Nat.pow_le_pow_right (by norm_num) (Finset.sum_le_sum fun i _ =>
          sum_index_subgroupOf_sub_one_le s P hprime hP hcomm (S i))

/-- **Groups with normal Sylow subgroups.** If every Sylow subgroup of `H` is normal and the
cores of the subgroups `S_i ≤ H` meet trivially, then `|H| ≤ 2^{Σ_i ([H : S_i] - 1)}`. -/
theorem card_le_two_pow_sum_index [Finite H]
    (hH : ∀ (p : ℕ) [Fact p.Prime] (P : Sylow p H), (P : Subgroup H).Normal)
    {ι : Type*} [Fintype ι] (S : ι → Subgroup H) (hS : ⨅ i, (S i).normalCore = ⊥) :
    Nat.card H ≤ 2 ^ ∑ i, ((S i).index - 1) := by
  have hex : ∀ p ∈ (Nat.card H).primeFactors, ∃ P : Subgroup H, IsPGroup p P ∧ P.Normal ∧
      Subgroup.centralizer (P : Set H) ⊔ P = ⊤ ∧
      Nat.card P = p ^ (Nat.card H).factorization p := by
    intro p hp
    have := Fact.mk (Nat.prime_of_mem_primeFactors hp)
    obtain ⟨Q⟩ : Nonempty (Sylow p H) := inferInstance
    exact ⟨(Q : Subgroup H), Q.isPGroup, hH p Q, centralizer_sup_eq_top hH Q,
      Q.card_eq_multiplicity⟩
  choose! P hPp hPn hPC hPcard using hex
  refine card_le_two_pow_sum_index_of_family _ P (fun p hp => Nat.prime_of_mem_primeFactors hp)
    hPp hPn hPC ?_ S hS
  calc Nat.card H = (Nat.card H).factorization.prod (· ^ ·) :=
        (Nat.prod_factorization_pow_eq_self Nat.card_pos.ne').symm
    _ = ∏ p ∈ (Nat.card H).primeFactors, p ^ (Nat.card H).factorization p := by
        rw [Finsupp.prod, Nat.support_factorization]
    _ = ∏ p ∈ (Nat.card H).primeFactors, Nat.card (P p) :=
        Finset.prod_congr rfl fun p hp => (hPcard p hp).symm

end SylowNormal

/-! ## Permutation groups -/

/-- The stabilizers of representatives of the orbits of a permutation group `G` have cores meeting
trivially: an element of every core fixes every point. -/
theorem iInf_normalCore_stabilizer_out_eq_bot {α : Type*} (G : Subgroup (Equiv.Perm α)) :
    ⨅ ω : MulAction.orbitRel.Quotient G α, (MulAction.stabilizer G ω.out).normalCore = ⊥ := by
  rw [eq_bot_iff]
  intro g hg
  rw [Subgroup.mem_iInf] at hg
  rw [Subgroup.mem_bot]
  apply Subtype.ext
  apply Equiv.ext
  intro y
  obtain ⟨h, hh⟩ := MulAction.mem_orbit_iff.mp
    (MulAction.orbitRel_apply.mp (Quotient.mk_out' (s₁ := MulAction.orbitRel G α) y))
  have h1 := hg (Quotient.mk'' y) h
  rw [MulAction.mem_stabilizer_iff, ← hh, mul_smul, mul_smul, inv_smul_smul] at h1
  have h2 : g • y = y := smul_left_cancel h h1
  simpa [Subgroup.smul_def, Equiv.Perm.smul_def] using h2

/-- The indices of the stabilizers of orbit representatives are the orbit lengths, which sum to
the degree. -/
theorem sum_index_stabilizer_out {α : Type*} [Finite α] (G : Subgroup (Equiv.Perm α))
    [Fintype (MulAction.orbitRel.Quotient G α)] :
    ∑ ω : MulAction.orbitRel.Quotient G α, (MulAction.stabilizer G ω.out).index = Nat.card α := by
  calc ∑ ω : MulAction.orbitRel.Quotient G α, (MulAction.stabilizer G ω.out).index
      = ∑ ω : MulAction.orbitRel.Quotient G α, Nat.card (MulAction.orbit G ω.out) :=
        Finset.sum_congr rfl fun ω _ => by
          rw [MulAction.index_stabilizer, Nat.card_coe_set_eq]
    _ = Nat.card α := by
        rw [Nat.card_congr (MulAction.selfEquivSigmaOrbits G α), Nat.card_sigma]

/-- **Permutation groups with normal Sylow subgroups.** If `G ≤ Sym(α)` and every Sylow
subgroup of `G` is normal (that is, `G` is nilpotent), then `|G| ≤ 2^{|α|}`: the stabilizers of
orbit representatives have cores meeting trivially, and their indices are the orbit lengths,
which sum to `|α|`. -/
theorem card_le_two_pow_of_sylow_normal {α : Type*} [Fintype α] (G : Subgroup (Equiv.Perm α))
    (hG : ∀ (p : ℕ) [Fact p.Prime] (P : Sylow p G), (P : Subgroup G).Normal) :
    Nat.card G ≤ 2 ^ Fintype.card α := by
  have : Fintype (MulAction.orbitRel.Quotient G α) := Fintype.ofFinite _
  have hsum : ∑ ω : MulAction.orbitRel.Quotient G α,
      ((MulAction.stabilizer G ω.out).index - 1) ≤ Fintype.card α := by
    calc ∑ ω : MulAction.orbitRel.Quotient G α, ((MulAction.stabilizer G ω.out).index - 1)
        ≤ ∑ ω : MulAction.orbitRel.Quotient G α, (MulAction.stabilizer G ω.out).index :=
          Finset.sum_le_sum fun ω _ => Nat.sub_le _ _
      _ = Nat.card α := sum_index_stabilizer_out G
      _ = Fintype.card α := Nat.card_eq_fintype_card
  exact (card_le_two_pow_sum_index hG _ (iInf_normalCore_stabilizer_out_eq_bot G)).trans
    (Nat.pow_le_pow_right (by norm_num) hsum)

/-- **Frattini step.** If `P` is a Sylow subgroup of a finite group `G`, then `N_G(P) G' = G`
(Frattini's argument for `P G' ⊴ G`), so `G/G'` is a quotient of `N_G(P)/N_G(P)'`: the map
`N_G(P)/N_G(P)' → G/G'` induced by the inclusion is onto. -/
theorem surjective_map_normalizer_abelianization {G : Type*} [Group G] [Finite G] {p : ℕ}
    [Fact p.Prime] (P : Sylow p G) :
    Function.Surjective (Group.Abelianization.map (Subgroup.normalizer (P : Set G)).subtype) := by
  set M := Subgroup.normalizer (P : Set G)
  have : ((P : Subgroup G) ⊔ commutator G).Normal :=
    Subgroup.Normal.of_commutator_le G le_sup_right
  have hF : M ⊔ ((P : Subgroup G) ⊔ commutator G) = ⊤ :=
    Sylow.normalizer_sup_eq_top' P le_sup_left
  have hMG : M ⊔ commutator G = ⊤ := by
    have hPM : (P : Subgroup G) ≤ M := Subgroup.le_normalizer
    rw [← hF, ← sup_assoc, sup_eq_left.mpr hPM]
  intro x
  obtain ⟨g, rfl⟩ := Group.Abelianization.surjective_of G x
  have hg : g ∈ ((M ⊔ commutator G : Subgroup G) : Set G) := by
    rw [hMG]
    exact Set.mem_univ g
  rw [Subgroup.mul_normal] at hg
  obtain ⟨m, hm, c, hc, rfl⟩ := Set.mem_mul.mp hg
  refine ⟨Group.Abelianization.of ⟨m, hm⟩, ?_⟩
  have hc' : Group.Abelianization.of c = 1 := by
    rw [← MonoidHom.mem_ker, Group.Abelianization.ker_of]
    exact hc
  rw [Group.Abelianization.map_of, map_mul, hc', mul_one]
  rfl

/-- **Frattini step**, order form: `|G/G'| ≤ |N_G(P)/N_G(P)'|`. -/
theorem card_abelianization_le_normalizer {G : Type*} [Group G] [Finite G] {p : ℕ}
    [Fact p.Prime] (P : Sylow p G) :
    Nat.card (Group.Abelianization G) ≤
      Nat.card (Group.Abelianization (Subgroup.normalizer (P : Set G))) := by
  have : Finite (Group.Abelianization (Subgroup.normalizer (P : Set G))) :=
    Finite.of_surjective _ (Group.Abelianization.surjective_of _)
  exact Nat.card_le_card_of_surjective _ (surjective_map_normalizer_abelianization P)

/-- **Frattini step**, divisibility form: `|G/G'|` divides `|N_G(P)/N_G(P)'|`. -/
theorem card_abelianization_dvd_normalizer {G : Type*} [Group G] [Finite G] {p : ℕ}
    [Fact p.Prime] (P : Sylow p G) :
    Nat.card (Group.Abelianization G) ∣
      Nat.card (Group.Abelianization (Subgroup.normalizer (P : Set G))) :=
  Subgroup.card_dvd_of_surjective (surjective_map_normalizer_abelianization P)

end AbelianQuotientBound

/-- **Abelian quotients of permutation groups.** For every permutation group `G` of a finite
set `α`, `|G/G'| ≤ 2^{|α|}`. Elementary (no classification of finite simple groups): by strong
induction on `|G|`, either all Sylow subgroups of `G` are normal and
`|G/G'| ≤ |G| ≤ 2^{|α|}` (`AbelianQuotientBound.card_le_two_pow_of_sylow_normal`), or some
Sylow subgroup `P` is not, and `|G/G'| ≤ |N_G(P)/N_G(P)'|` with `N_G(P) < G`
(`AbelianQuotientBound.card_abelianization_le_normalizer`). This is weaker than the sharp bound
`|G/G'| ≤ 3^{n/3}` of [KP89, Corollary] (`kovacsPraeger`, proved in
`ShortestVectorLIP.Groups.KovacsPraeger.Corollary`), and it is the form that Theorem 1 uses,
through Lemma 14. -/
theorem card_abelianization_le_two_pow {α : Type*} [Fintype α] [DecidableEq α]
    (G : Subgroup (Equiv.Perm α)) :
    Nat.card (Group.Abelianization G) ≤ 2 ^ Fintype.card α := by
  suffices h : ∀ n, ∀ G : Subgroup (Equiv.Perm α), Nat.card G = n →
      Nat.card (Group.Abelianization G) ≤ 2 ^ Fintype.card α from h _ G rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro G hn
    by_cases hall : ∀ (p : ℕ) [Fact p.Prime] (P : Sylow p G), (P : Subgroup G).Normal
    · exact (Nat.card_le_card_of_surjective _ (Group.Abelianization.surjective_of G)).trans
        (AbelianQuotientBound.card_le_two_pow_of_sylow_normal G hall)
    · push Not at hall
      obtain ⟨p, hp, P, hP⟩ := hall
      set M := Subgroup.normalizer (P : Set G)
      have hM : M ≠ ⊤ := fun h => hP (Subgroup.normalizer_eq_top_iff.mp h)
      let e := M.equivMapOfInjective G.subtype G.subtype_injective
      have hlt : Nat.card (M.map G.subtype) < n := by
        rw [← hn, ← Nat.card_congr e.toEquiv]
        exact lt_of_le_of_ne (Subgroup.card_le_card_group M)
          fun h => hM ((Subgroup.card_eq_iff_eq_top M).mp h)
      calc Nat.card (Group.Abelianization G)
          ≤ Nat.card (Group.Abelianization M) :=
            AbelianQuotientBound.card_abelianization_le_normalizer P
        _ = Nat.card (Group.Abelianization (M.map G.subtype)) :=
            Nat.card_congr e.abelianizationCongr.toEquiv
        _ ≤ 2 ^ Fintype.card α := ih _ hlt _ rfl

/-- A normal subgroup with abelian quotient contains the commutator subgroup. -/
theorem commutator_le_of_quotient_comm {G : Type*} [Group G] (N : Subgroup G) [N.Normal]
    (hN : ∀ a b : G ⧸ N, a * b = b * a) : commutator G ≤ N :=
  Subgroup.Normal.quotient_commutative_iff_commutator_le.mp (isMulCommutative_iff.mpr hN)

/-- **Lemma 12, abelian sections through a permutation action (weak form).** If
`σ : U →* Perm (Fin m)`, `V ⊴ U` and `U/V` is abelian, then `|U/V| ≤ |ker σ| · 2^m`. The proof is
that of the sharp `card_quotient_cube_le` (`ShortestVectorLIP.Groups.AbelianSections`), with
`card_abelianization_le_two_pow` in place of [KP89, Corollary]. This is the form of (22) that
Theorem 1 uses (through `Halving.lemma12_index_le`). -/
theorem card_quotient_le_two_pow {U : Type*} [Group U] [Finite U] {m : ℕ}
    (σ : U →* Equiv.Perm (Fin m)) (V : Subgroup U) [V.Normal]
    (hV : ∀ a b : U ⧸ V, a * b = b * a) : Nat.card (U ⧸ V) ≤ Nat.card σ.ker * 2 ^ m := by
  -- `τ : U → σ(U)` is surjective with kernel `ker σ`.
  have hτ : Function.Surjective σ.rangeRestrict := σ.rangeRestrict_surjective
  -- `M = σ(V)` contains the commutator subgroup of `σ(U)`, i.e. `σ(U)/σ(V)` is abelian.
  have hcomm : commutator σ.range ≤ V.map σ.rangeRestrict := by
    rw [← map_commutator_of_surjective hτ]
    exact Subgroup.map_mono (commutator_le_of_quotient_comm V hV)
  -- `[σ(U) : M]` is at most the order of the abelianization of `σ(U)`.
  have hM : (V.map σ.rangeRestrict).index ≤ Nat.card (Group.Abelianization σ.range) :=
    Subgroup.index_antitone hcomm
  -- `[σ(U) : M] = [U : V ⊔ ker σ]`.
  have hMN : (V.map σ.rangeRestrict).index = (V ⊔ σ.ker).index := by
    rw [Subgroup.index_map, σ.ker_rangeRestrict, σ.rangeRestrict.range_eq_top_of_surjective hτ,
      Subgroup.index_top, mul_one]
  -- `[V ⊔ ker σ : V] = [ker σ : ker σ ⊓ V] ≤ |ker σ|`.
  have hNV : V.relIndex (V ⊔ σ.ker) ≤ Nat.card σ.ker := by
    rw [Subgroup.relIndex_sup_left]
    exact Nat.le_of_dvd Nat.card_pos (V.relIndex_dvd_card σ.ker)
  -- `[U : V] = [V ⊔ ker σ : V] [U : V ⊔ ker σ]`.
  have hUV : Nat.card (U ⧸ V) ≤ Nat.card σ.ker * Nat.card (Group.Abelianization σ.range) := by
    rw [← Subgroup.index_eq_card, ← Subgroup.relIndex_mul_index (le_sup_left : V ≤ V ⊔ σ.ker),
      ← hMN]
    exact Nat.mul_le_mul hNV hM
  -- `|σ(U)/σ(U)'| ≤ 2^m`.
  have hab := card_abelianization_le_two_pow σ.range
  rw [Fintype.card_fin] at hab
  exact hUV.trans (Nat.mul_le_mul_left _ hab)

end ShortestVectorLIP
