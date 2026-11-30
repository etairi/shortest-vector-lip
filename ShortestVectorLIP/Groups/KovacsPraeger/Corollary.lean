import ShortestVectorLIP.Groups.KovacsPraeger.Theorem
import ShortestVectorLIP.Groups.AbelianQuotientBound

/-!
# Kovács–Praeger [KP89]: the Corollary

This module proves the Corollary of [KP89, p. 284], all three sentences:

> COROLLARY. If `G` is a permutation group of degree `n` and if `|G/G′|` denotes the order of its
> largest abelian quotient, then either `|G/G′| = 1` or `|G/G′|` has a prime divisor `p` such that
> `|G/G′| ≤ p^{n/p}`. Consequently, `|G/G′| ≤ 3^{n/3}`. Given a prime `p`, one has
> `|G/G′| = p^{n/p}` if and only if `G` is the direct product of its transitive constituents and
> each constituent is as in (i) or (ii) above (so in particular `G` is a `p`-group).

To avoid real exponents, `|G/G′| ≤ p^{n/p}` is stated as `|G/G′|^p ≤ p^n`, and `|G/G′| = p^{n/p}`
as `|G/G′|^p = p^n`. The proposition `KovacsPraeger` (the second sentence for `Ω = Fin n`, in the
cubed form `|G/G′|³ ≤ 3ⁿ`) is a theorem: `kovacsPraeger`.

## The first sentence: a per-prime bound

[KP89, pp. 291–292] argue with a counterexample `G` of least degree `n` and, for this `n`, of
least order: "By the Frattini argument applied with the normal subgroup `PG′`, we
have that `N_G(P)G′ = G` so `G/G′` is a homomorphic image of `N_G(P)/N_G(P)′`: as `|G|` is
minimal, this can only happen if `N_G(P) = G`." As written this step needs more than the
statement being proved: the property "`|X| = 1` or `|X|` has a prime divisor `p` with
`|X| ≤ p^{n/p}`" is not inherited by the divisors of `|X|` (for `n = 300`, `|X| = 3 · 2^{156}`
has it through `p = 3`, while `2^{156} > 2^{150}` does not), so it does not pass from
`N_G(P)/N_G(P)′` to its quotient `G/G′`. The formalization therefore proves a statement that is
inherited by quotients and implies the first sentence
(`sum_mul_factorization_card_abelianization_le`):

  `Σ_q q · v_q(|G/G′|) ≤ n`,

the sum over the primes `q`, with `v_q` the exponent of `q`. Its proof follows KP89's:

* *Frattini step.* If a Sylow subgroup `P` of `G` is not normal, then `|G/G′|` divides
  `|N_G(P)/N_G(P)′|` (`AbelianQuotientBound.card_abelianization_dvd_normalizer`), so the bound for
  the smaller group `N_G(P)` (of the same degree) gives it for `G`
  (`sum_mul_factorization_le_of_dvd`).
* *Nilpotent `G`.* "Any orbit of a direct product of a `p`-group `P` and a `p′`-group `Q` may be
  viewed as the cartesian product `Γ × Δ` of a `P`-orbit `Γ` and a `Q`-orbit `Δ`. If there were a
  `G`-orbit `Γ × Δ` on which both `P` and `Q` acted nontrivially, one could replace it by the
  disjoint union `Γ ∪ Δ`." Here, for every prime `q` the Sylow subgroup `P_q` acts faithfully on
  the disjoint union of the coset spaces `P_q/(S_i ∩ P_q)` of length `d_{q,i} ≥ 2`, where the
  `S_i` are the stabilizers of orbit representatives (these coset spaces are the `P_q`-orbits of
  the representatives); faithfully because `C_G(P_q) P_q = G`. Statement (14) for this `q`-group
  of degree `Σ_{i : d_{q,i} ≥ 2} d_{q,i}`, together with `q^{v_q(|G/G′|)} ∣ |P_q/P_q′|`
  (`pow_factorization_dvd_card_abelianization`, the argument of the Theorem's first sentence),
  gives `q · v_q(|G/G′|) ≤ Σ_{i : d_{q,i} ≥ 2} d_{q,i}` (`mul_factorization_le_of_sylow_normal`).
  The `i`-th `G`-orbit has length `[G : S_i]`, divisible by the pairwise coprime `d_{q,i}`
  (`relIndex_dvd_index_of_normal'`), so `Σ_{q : d_{q,i} ≥ 2} d_{q,i} ≤ ∏_q d_{q,i} ≤ [G : S_i]`
  (`sum_ite_index_subgroupOf_le`): this is KP89's replacement of `Γ × Δ` by `Γ ∪ Δ`. Summing over
  the orbits gives `Σ_q q v_q ≤ n`.

"Since the function `x^{1/x}` is decreasing when `x ≥ e`", the first sentence follows by taking
for `p` a prime divisor of `|G/G′|` maximizing `log p / p`: then `q^p ≤ p^q` for every prime
divisor `q`, and `|G/G′|^p = ∏_q (q^p)^{v_q} ≤ p^{Σ_q q v_q} ≤ p^n`
(`eq_one_or_exists_prime_pow_le`); this is KP89's final step "`p^{a/p} q^{b/q}` cannot be larger
than both `p^{n/p}` and `q^{n/q}`".

## The second and third sentences

The second sentence follows since `p³ ≤ 3^p` for every `p` (`pow_three_le_three_pow`). For the
third, "if": the transitive constituents are `p`-groups (so `G` is one,
`isPGroup_of_forall_isListed`), and (14) applies. "Only if": `|G/G′|^p = p^n` makes `|G/G′|` a
power of `p`, so `G* = G′`, and `G` is a `p`-group by the Theorem's proof
(`isPGroup_of_index_pStar_pow_eq`); then (14) applies.

## Main results

* `KP89.kp89_corollary_one`: the first sentence.
* `KP89.kp89_corollary_two`: the second sentence, `|G/G′|³ ≤ 3ⁿ`.
* `KP89.kp89_corollary_three`: the third sentence, and `KP89.isPGroup_of_card_abelianization_pow_eq`
  ("so in particular `G` is a `p`-group").
* `KP89.kp89_corollary`: the three sentences together.
* `KovacsPraeger` and `kovacsPraeger : KovacsPraeger`.
* `KP89.sum_mul_factorization_card_abelianization_le`: `Σ_q q · v_q(|G/G′|) ≤ n`.

## References

* [KP89] L. G. Kovács and C. E. Praeger, *Finite permutation groups with large abelian
  quotients*, Pacific J. Math. 136 (1989), no. 2, 283–292.
-/

universe u

namespace ShortestVectorLIP

/-- **[KP89, Corollary, second sentence, p. 284]** (Kovács–Praeger, *Finite permutation groups
with large abelian quotients*, Pacific J. Math. 136 (1989)): "If `G` is a permutation group of
degree `n` and if `|G/G′|` denotes the order of its largest abelian quotient, then ...
`|G/G′| ≤ 3^{n/3}`", for `G ≤ Sym(n)`, stated in cubed form: `|G/G′|³ ≤ 3ⁿ`. The bound is attained
at `n = 3k` by `C₃^k`. It is proved: `kovacsPraeger`. It gives the sharp form of (22) in Lemma 12
(`card_quotient_cube_le`); Theorem 1 uses the weaker `card_abelianization_le_two_pow`
(`|G/G′| ≤ 2ⁿ`) through Lemma 14. -/
def KovacsPraeger : Prop :=
  ∀ (n : ℕ) (G : Subgroup (Equiv.Perm (Fin n))), Nat.card (Group.Abelianization G) ^ 3 ≤ 3 ^ n

namespace KP89

open Equiv MulAction Function

/-! ### Arithmetic -/

/-- For numbers `f i ≥ 1`, the sum of those that are at least 2 is at most the product. -/
theorem sum_ite_two_le_prod {ι : Type*} (s : Finset ι) (f : ι → ℕ) (hf : ∀ i ∈ s, 1 ≤ f i) :
    ∑ i ∈ s, (if 2 ≤ f i then f i else 0) ≤ ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have hs : ∀ i ∈ s, 1 ≤ f i := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have ih' := ih hs
    have hfa : 1 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hP : 0 < ∏ i ∈ s, f i := Finset.prod_pos fun i hi => hs i hi
    by_cases h2 : 2 ≤ f a
    · rw [ite_eq_left h2]
      rcases Nat.lt_or_ge (∏ i ∈ s, f i) 2 with hP1 | hP2
      · have hone : ∏ i ∈ s, f i = 1 := by omega
        have hzero : ∑ i ∈ s, (if 2 ≤ f i then f i else 0) = 0 := by
          refine Finset.sum_eq_zero fun i hi => ?_
          have h1 : f i = 1 := Nat.dvd_one.mp (hone ▸ Finset.dvd_prod_of_mem f hi)
          rw [h1]
          rfl
        rw [hzero, hone]
        omega
      · nlinarith
    · rw [ite_eq_right h2]
      nlinarith

/-- Pairwise coprime divisors of `N` have their product dividing `N`. -/
theorem prod_dvd_of_pairwise_coprime {ι : Type*} (s : Finset ι) (f : ι → ℕ) (N : ℕ)
    (hcop : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Nat.Coprime (f i) (f j)) (hdvd : ∀ i ∈ s, f i ∣ N) :
    ∏ i ∈ s, f i ∣ N := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    refine Nat.Coprime.mul_dvd_of_dvd_of_dvd ?_ (hdvd a (Finset.mem_insert_self a s))
      (ih (fun i hi j hj hij => hcop i (Finset.mem_insert_of_mem hi) j
        (Finset.mem_insert_of_mem hj) hij) (fun i hi => hdvd i (Finset.mem_insert_of_mem hi)))
    exact Nat.Coprime.prod_right fun i hi => hcop a (Finset.mem_insert_self a s) i
      (Finset.mem_insert_of_mem hi) fun h => ha (h ▸ hi)

/-- `Σ_q q v_q(a) ≤ Σ_q q v_q(b)` when `a ∣ b ≠ 0`. -/
theorem sum_mul_factorization_le_of_dvd {a b : ℕ} (hb : b ≠ 0) (h : a ∣ b) :
    ∑ q ∈ a.primeFactors, q * a.factorization q ≤ ∑ q ∈ b.primeFactors, q * b.factorization q := by
  have ha : a ≠ 0 := fun h0 => hb (Nat.eq_zero_of_zero_dvd (h0 ▸ h))
  calc ∑ q ∈ a.primeFactors, q * a.factorization q
      ≤ ∑ q ∈ a.primeFactors, q * b.factorization q :=
        Finset.sum_le_sum fun q _ =>
          Nat.mul_le_mul_left q ((Nat.factorization_le_iff_dvd ha hb).mpr h q)
    _ ≤ ∑ q ∈ b.primeFactors, q * b.factorization q :=
        Finset.sum_le_sum_of_subset (Nat.primeFactors_mono h hb)

/-- **[KP89, proof of the Corollary, last step].** If `Σ_q q · v_q(N) ≤ n`, then `N = 1` or
`N^p ≤ p^n` for a prime divisor `p` of `N`: take for `p` a prime divisor of `N` maximizing
`log p / p`, so that `q^p ≤ p^q` for every prime divisor `q` of `N`. -/
theorem eq_one_or_exists_prime_pow_le {N n : ℕ} (hN : N ≠ 0)
    (h : ∑ q ∈ N.primeFactors, q * N.factorization q ≤ n) :
    N = 1 ∨ ∃ p, p.Prime ∧ p ∣ N ∧ N ^ p ≤ p ^ n := by
  rcases Nat.lt_or_ge N 2 with hN1 | hN2
  · left
    omega
  right
  have hne : N.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr hN2
  obtain ⟨p, hp, hmax⟩ := Finset.exists_max_image N.primeFactors
    (fun q : ℕ => Real.log q / q) hne
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  refine ⟨p, hpp, Nat.dvd_of_mem_primeFactors hp, ?_⟩
  have hqp : ∀ q ∈ N.primeFactors, q ^ p ≤ p ^ q := by
    intro q hq
    have hqq : q.Prime := Nat.prime_of_mem_primeFactors hq
    have h1 : Real.log q / q ≤ Real.log p / p := hmax q hq
    have hq0 : (0 : ℝ) < q := by exact_mod_cast hqq.pos
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
    rw [div_le_div_iff₀ hq0 hp0] at h1
    have h2 : Real.log ((q : ℝ) ^ p) ≤ Real.log ((p : ℝ) ^ q) := by
      rw [Real.log_pow, Real.log_pow]
      linarith
    have h3 : (q : ℝ) ^ p ≤ (p : ℝ) ^ q :=
      (Real.log_le_log_iff (by positivity) (by positivity)).mp h2
    exact_mod_cast h3
  calc N ^ p = (∏ q ∈ N.primeFactors, q ^ N.factorization q) ^ p := by
        rw [← Nat.prod_primeFactors_pow_factorization hN]
    _ = ∏ q ∈ N.primeFactors, (q ^ p) ^ N.factorization q := by
        rw [← Finset.prod_pow]
        exact Finset.prod_congr rfl fun q _ => by rw [← pow_mul, ← pow_mul, mul_comm]
    _ ≤ ∏ q ∈ N.primeFactors, (p ^ q) ^ N.factorization q :=
        Finset.prod_le_prod fun q hq => Nat.pow_le_pow_left (hqp q hq) _
    _ = p ^ ∑ q ∈ N.primeFactors, q * N.factorization q := by
        rw [← Finset.prod_pow_eq_pow_sum]
        exact Finset.prod_congr rfl fun q _ => (pow_mul p q _).symm
    _ ≤ p ^ n := Nat.pow_le_pow_right hpp.pos h

/-- `n³ ≤ 3ⁿ` for every natural number `n`. -/
theorem pow_three_le_three_pow (n : ℕ) : n ^ 3 ≤ 3 ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rcases Nat.lt_or_ge n 3 with h | h
    · interval_cases n <;> norm_num
    · have h1 : (n + 1) ^ 3 ≤ 3 * n ^ 3 := by
        nlinarith [Nat.mul_le_mul h (le_refl (n * n)), Nat.mul_le_mul h (le_refl n)]
      calc (n + 1) ^ 3 ≤ 3 * n ^ 3 := h1
        _ ≤ 3 * 3 ^ n := Nat.mul_le_mul_left 3 ih
        _ = 3 ^ (n + 1) := by ring

/-! ### The `q`-part of `|G/G′|` -/

/-- The order of the abelianization of a finite group is not zero. -/
theorem card_abelianization_ne_zero (K : Type*) [Group K] [Finite K] :
    Nat.card (Group.Abelianization K) ≠ 0 :=
  Subgroup.index_ne_zero_of_finite (H := commutator K)

/-- **The `q`-part of `|G/G′|` divides `|P/P′|`** for a Sylow `q`-subgroup `P`: `[G : G′]` is the
product of `[PG′ : G′] = [P : P ∩ G′]`, a divisor of `[P : P′]`, and `[G : PG′]`, a divisor of
`[G : P]`, which is prime to `q`. (This is the Theorem's first sentence, in the form
`|G/G*| ≤ |P/P′|`, for the `q`-part of `G/G′`.) -/
theorem pow_factorization_dvd_card_abelianization {H : Type*} [Group H] [Finite H] {q : ℕ}
    [hq : Fact q.Prime] (P : Sylow q H) :
    q ^ (Nat.card (Group.Abelianization H)).factorization q ∣
      Nat.card (Group.Abelianization (P : Subgroup H)) := by
  set C := commutator H
  set K := (P : Subgroup H) ⊔ C
  have h1 : C.relIndex K * K.index = C.index := Subgroup.relIndex_mul_index le_sup_right
  have h2 : C.relIndex K = C.relIndex P := Subgroup.relIndex_sup_right _ _
  have h3 : C.relIndex P ∣ (commutator (P : Subgroup H)).index :=
    Subgroup.index_dvd_of_le (commutator_le_subgroupOf (P : Subgroup H))
  have h4 : ¬ q ∣ K.index := fun h =>
    P.not_dvd_index (h.trans (Subgroup.index_dvd_of_le le_sup_left))
  have hC : Nat.card (Group.Abelianization H) = C.relIndex P * K.index := by
    rw [← h2, h1]
    rfl
  have hne1 : C.relIndex P ≠ 0 := Subgroup.index_ne_zero_of_finite
  have hne2 : K.index ≠ 0 := Subgroup.index_ne_zero_of_finite
  rw [hC, Nat.factorization_mul hne1 hne2, Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd h4, add_zero]
  exact (Nat.ordProj_dvd _ _).trans h3

/-! ### Groups whose Sylow subgroups are normal -/

/-- **One orbit.** Let `P_p` (`p ∈ s`) be normal `p`-subgroups for distinct primes and `S ≤ H`.
The lengths `d_p = [P_p : S ∩ P_p]` of the `P_p`-orbits of the base point of `H/S` are pairwise
coprime divisors of `[H : S]`, so `Σ_{p : d_p ≥ 2} d_p ≤ ∏_p d_p ≤ [H : S]`. -/
theorem sum_ite_index_subgroupOf_le {H : Type*} [Group H] [Finite H] (s : Finset ℕ)
    (P : ℕ → Subgroup H) (hprime : ∀ p ∈ s, p.Prime) (hP : ∀ p ∈ s, IsPGroup p (P p))
    (hN : ∀ p ∈ s, (P p).Normal) (S : Subgroup H) :
    ∑ p ∈ s, (if 2 ≤ (S.subgroupOf (P p)).index then (S.subgroupOf (P p)).index else 0) ≤
      S.index := by
  have hd1 : ∀ p ∈ s, 1 ≤ (S.subgroupOf (P p)).index := fun p _ =>
    Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
  have hdvd : ∀ p ∈ s, (S.subgroupOf (P p)).index ∣ S.index := fun p hp => by
    have := hN p hp
    exact relIndex_dvd_index_of_normal' S (P p)
  have hpow : ∀ p ∈ s, ∃ k, (S.subgroupOf (P p)).index = p ^ k := fun p hp => by
    have := Fact.mk (hprime p hp)
    exact (hP p hp).index _
  have hcop : ∀ p ∈ s, ∀ q ∈ s, p ≠ q →
      Nat.Coprime (S.subgroupOf (P p)).index (S.subgroupOf (P q)).index := by
    intro p hp q hq hpq
    obtain ⟨a, ha⟩ := hpow p hp
    obtain ⟨b, hb⟩ := hpow q hq
    rw [ha, hb]
    exact Nat.Coprime.pow a b ((Nat.coprime_primes (hprime p hp) (hprime q hq)).mpr hpq)
  calc ∑ p ∈ s, (if 2 ≤ (S.subgroupOf (P p)).index then (S.subgroupOf (P p)).index else 0)
      ≤ ∏ p ∈ s, (S.subgroupOf (P p)).index := sum_ite_two_le_prod s _ hd1
    _ ≤ S.index := Nat.le_of_dvd (Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite)
        (prod_dvd_of_pairwise_coprime s _ _ hcop hdvd)

/-- **One prime.** Let every Sylow subgroup of `H` be normal, let the subgroups `S_i ≤ H` have
cores meeting trivially, and let `P` be a Sylow `q`-subgroup. Then
`q · v_q(|H/H′|) ≤ Σ_{i : d_i ≥ 2} d_i` with `d_i = [P : S_i ∩ P]`: `P` acts faithfully on the
disjoint union of the coset spaces `P/(S_i ∩ P)` with `d_i ≥ 2`, and (14) bounds `|P/P′|`. -/
theorem mul_factorization_le_of_sylow_normal {H : Type*} [Group H] [Finite H]
    (hH : ∀ (p : ℕ) [Fact p.Prime] (P : Sylow p H), (P : Subgroup H).Normal)
    {ι : Type*} [Fintype ι] (S : ι → Subgroup H) (hS : ⨅ i, (S i).normalCore = ⊥)
    {q : ℕ} [hq : Fact q.Prime] (P : Sylow q H) :
    q * (Nat.card (Group.Abelianization H)).factorization q ≤
      ∑ i, if 2 ≤ ((S i).subgroupOf P).index then ((S i).subgroupOf P).index else 0 := by
  classical
  have hPn : (P : Subgroup H).Normal := hH q P
  have hPp : IsPGroup q (P : Subgroup H) := P.isPGroup
  have hPC := AbelianQuotientBound.centralizer_sup_eq_top hH P
  -- `P` acts on the disjoint union `X` of the coset spaces `P/(S_i ∩ P)` of length at least 2
  set sJ := Finset.univ.filter fun i => 2 ≤ ((S i).subgroupOf P).index with hsJ
  let X := Σ j : sJ, (P : Subgroup H) ⧸ (S j.1).subgroupOf P
  let φ := MulAction.toPermHom (P : Subgroup H) X
  have hφ : Function.Injective φ := by
    rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
    intro u hu
    rw [MonoidHom.mem_ker] at hu
    have hcore : ∀ i, u ∈ ((S i).subgroupOf P).normalCore := by
      intro i
      by_cases hi : 2 ≤ ((S i).subgroupOf P).index
      · have hiJ : i ∈ sJ := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
        rw [Subgroup.normalCore_eq_ker, MonoidHom.mem_ker]
        refine Perm.ext fun c => ?_
        have h1 : (u • (⟨⟨i, hiJ⟩, c⟩ : X)) = ⟨⟨i, hiJ⟩, c⟩ :=
          congrArg (fun f : Perm X => f ⟨⟨i, hiJ⟩, c⟩) hu
        rw [Sigma.smul_mk, Sigma.mk.inj_iff] at h1
        exact heq_iff_eq.mp h1.2
      · have h1 : ((S i).subgroupOf P).index = 1 := by
          have := ((S i).subgroupOf P).index_ne_zero_of_finite
          omega
        rw [Subgroup.index_eq_one.mp h1, Subgroup.normalCore_eq_self]
        exact Subgroup.mem_top u
    have hmem : (u : H) ∈ ⨅ i, (S i).normalCore := by
      rw [Subgroup.mem_iInf]
      intro i
      exact Subgroup.mem_subgroupOf.mp
        (AbelianQuotientBound.normalCore_subgroupOf_le hPC (S i) (hcore i))
    rw [hS, Subgroup.mem_bot] at hmem
    rw [Subgroup.mem_bot]
    exact Subtype.ext hmem
  -- its image is a `q`-group isomorphic to `P`, of degree `Σ_{i : d_i ≥ 2} d_i`
  let e : (P : Subgroup H) ≃* φ.range := MonoidHom.ofInjective hφ
  have hRp : IsPGroup q φ.range := hPp.of_equiv e
  have h14 := (kp89_fourteen_degree φ.range hRp).1
  have hab : Nat.card (Group.Abelianization φ.range) =
      Nat.card (Group.Abelianization (P : Subgroup H)) :=
    (Nat.card_congr e.abelianizationCongr.toEquiv).symm
  have hX : Nat.card X =
      ∑ i, if 2 ≤ ((S i).subgroupOf P).index then ((S i).subgroupOf P).index else 0 := by
    rw [Nat.card_sigma, ← Finset.sum_filter]
    exact Finset.sum_coe_sort sJ (fun i => ((S i).subgroupOf P).index)
  -- `q^{v_q(|H/H′|)}` divides `|P/P′| = q^e`, and `|P/P′|^q ≤ q^{|X|}`
  obtain ⟨e', he'⟩ := hPp.index (commutator (P : Subgroup H))
  have hPab : Nat.card (Group.Abelianization (P : Subgroup H)) = q ^ e' := he'
  have hv := pow_factorization_dvd_card_abelianization P
  rw [hPab] at hv
  have hve : (Nat.card (Group.Abelianization H)).factorization q ≤ e' :=
    (Nat.pow_dvd_pow_iff_le_right hq.out.one_lt).mp hv
  rw [hab, hPab, ← pow_mul, hX] at h14
  have h2 := (Nat.pow_le_pow_iff_right hq.out.one_lt).mp h14
  calc q * (Nat.card (Group.Abelianization H)).factorization q ≤ q * e' :=
        Nat.mul_le_mul_left q hve
    _ = e' * q := mul_comm _ _
    _ ≤ _ := h2

/-- **Groups whose Sylow subgroups are normal.** If every Sylow subgroup of `H` is normal and the
cores of the subgroups `S_i ≤ H` meet trivially, then `Σ_q q · v_q(|H/H′|) ≤ Σ_i [H : S_i]`. -/
theorem sum_mul_factorization_le_of_sylow_normal {H : Type*} [Group H] [Finite H]
    (hH : ∀ (p : ℕ) [Fact p.Prime] (P : Sylow p H), (P : Subgroup H).Normal)
    {ι : Type*} [Fintype ι] (S : ι → Subgroup H) (hS : ⨅ i, (S i).normalCore = ⊥) :
    ∑ q ∈ (Nat.card (Group.Abelianization H)).primeFactors,
      q * (Nat.card (Group.Abelianization H)).factorization q ≤ ∑ i, (S i).index := by
  classical
  set s := (Nat.card (Group.Abelianization H)).primeFactors with hs
  have hex : ∀ q ∈ s, ∃ P : Subgroup H, IsPGroup q P ∧ P.Normal ∧
      q * (Nat.card (Group.Abelianization H)).factorization q ≤
        ∑ i, if 2 ≤ ((S i).subgroupOf P).index then ((S i).subgroupOf P).index else 0 := by
    intro q hq
    have := Fact.mk (Nat.prime_of_mem_primeFactors hq)
    obtain ⟨Q⟩ : Nonempty (Sylow q H) := inferInstance
    exact ⟨Q, Q.isPGroup, hH q Q, mul_factorization_le_of_sylow_normal hH S hS Q⟩
  choose! P hPp hPn hPle using hex
  calc ∑ q ∈ s, q * (Nat.card (Group.Abelianization H)).factorization q
      ≤ ∑ q ∈ s, ∑ i,
          (if 2 ≤ ((S i).subgroupOf (P q)).index then ((S i).subgroupOf (P q)).index else 0) :=
        Finset.sum_le_sum hPle
    _ = ∑ i, ∑ q ∈ s,
          (if 2 ≤ ((S i).subgroupOf (P q)).index then ((S i).subgroupOf (P q)).index else 0) :=
        Finset.sum_comm
    _ ≤ ∑ i, (S i).index := Finset.sum_le_sum fun i _ =>
        sum_ite_index_subgroupOf_le s P (fun q hq => Nat.prime_of_mem_primeFactors hq) hPp hPn
          (S i)

/-- **Nilpotent permutation groups.** If every Sylow subgroup of `G ≤ Sym(Ω)` is normal, then
`Σ_q q · v_q(|G/G′|) ≤ |Ω|`: take for `S_i` the stabilizers of orbit representatives. -/
theorem sum_mul_factorization_le_of_sylow_normal_perm {Ω : Type*} [Finite Ω]
    (G : Subgroup (Perm Ω))
    (hG : ∀ (p : ℕ) [Fact p.Prime] (P : Sylow p G), (P : Subgroup G).Normal) :
    ∑ q ∈ (Nat.card (Group.Abelianization G)).primeFactors,
      q * (Nat.card (Group.Abelianization G)).factorization q ≤ Nat.card Ω := by
  have : Fintype (orbitRel.Quotient G Ω) := Fintype.ofFinite _
  calc ∑ q ∈ (Nat.card (Group.Abelianization G)).primeFactors,
        q * (Nat.card (Group.Abelianization G)).factorization q
      ≤ ∑ ω : orbitRel.Quotient G Ω, (stabilizer G ω.out).index :=
        sum_mul_factorization_le_of_sylow_normal hG _
          (AbelianQuotientBound.iInf_normalCore_stabilizer_out_eq_bot G)
    _ = Nat.card Ω := AbelianQuotientBound.sum_index_stabilizer_out G

/-! ### The per-prime bound -/

/-- **`Σ_q q · v_q(|G/G′|) ≤ n`** for a permutation group `G` of degree `n`, the sum over the
primes `q`, with `v_q` the exponent of `q`. By induction on `|G|`: the Frattini step
(`AbelianQuotientBound.card_abelianization_dvd_normalizer`) passes to `N_G(P)` when a Sylow
subgroup `P` is not normal, and otherwise `G` is nilpotent
(`sum_mul_factorization_le_of_sylow_normal_perm`). -/
theorem sum_mul_factorization_card_abelianization_le {Ω : Type*} [Finite Ω]
    (G : Subgroup (Perm Ω)) :
    ∑ q ∈ (Nat.card (Group.Abelianization G)).primeFactors,
      q * (Nat.card (Group.Abelianization G)).factorization q ≤ Nat.card Ω := by
  suffices h : ∀ m, ∀ G : Subgroup (Perm Ω), Nat.card G = m →
      ∑ q ∈ (Nat.card (Group.Abelianization G)).primeFactors,
        q * (Nat.card (Group.Abelianization G)).factorization q ≤ Nat.card Ω from h _ G rfl
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro G hm
    by_cases hall : ∀ (q : ℕ) [Fact q.Prime] (Q : Sylow q G), (Q : Subgroup G).Normal
    · exact sum_mul_factorization_le_of_sylow_normal_perm G hall
    · push Not at hall
      obtain ⟨q, hq, Q, hQ⟩ := hall
      set M := Subgroup.normalizer (Q : Set G)
      have hM : M ≠ ⊤ := fun h => hQ (Subgroup.normalizer_eq_top_iff.mp h)
      let e := M.equivMapOfInjective G.subtype G.subtype_injective
      have hlt : Nat.card (M.map G.subtype) < m := by
        rw [← hm, ← Nat.card_congr e.toEquiv]
        exact lt_of_le_of_ne (Subgroup.card_le_card_group M)
          fun h => hM ((Subgroup.card_eq_iff_eq_top M).mp h)
      have hdvd : Nat.card (Group.Abelianization G) ∣
          Nat.card (Group.Abelianization (M.map G.subtype)) := by
        rw [← Nat.card_congr e.abelianizationCongr.toEquiv]
        exact AbelianQuotientBound.card_abelianization_dvd_normalizer Q
      exact (sum_mul_factorization_le_of_dvd (card_abelianization_ne_zero _) hdvd).trans
        (ih _ hlt _ rfl)

/-! ### The Corollary -/

/-- **[KP89, Corollary, first sentence, p. 284].** "If `G` is a permutation group of degree `n`
and if `|G/G′|` denotes the order of its largest abelian quotient, then either `|G/G′| = 1` or
`|G/G′|` has a prime divisor `p` such that `|G/G′| ≤ p^{n/p}`." Here `n = |Ω|`, and
`|G/G′| ≤ p^{n/p}` is stated as `|G/G′|^p ≤ p^n`. -/
theorem kp89_corollary_one {Ω : Type*} [Finite Ω] (G : Subgroup (Perm Ω)) :
    Nat.card (Group.Abelianization G) = 1 ∨
      ∃ p, p.Prime ∧ p ∣ Nat.card (Group.Abelianization G) ∧
        Nat.card (Group.Abelianization G) ^ p ≤ p ^ Nat.card Ω :=
  eq_one_or_exists_prime_pow_le (card_abelianization_ne_zero G)
    (sum_mul_factorization_card_abelianization_le G)

/-- **[KP89, Corollary, second sentence, p. 284].** "Consequently, `|G/G′| ≤ 3^{n/3}`", stated as
`|G/G′|³ ≤ 3ⁿ`: from the first sentence and `p³ ≤ 3^p`. -/
theorem kp89_corollary_two {Ω : Type*} [Finite Ω] (G : Subgroup (Perm Ω)) :
    Nat.card (Group.Abelianization G) ^ 3 ≤ 3 ^ Nat.card Ω := by
  rcases kp89_corollary_one G with h | ⟨p, hp, -, hle⟩
  · rw [h, one_pow]
    exact Nat.one_le_pow _ _ (by norm_num)
  · have h1 : (Nat.card (Group.Abelianization G) ^ 3) ^ p ≤ (3 ^ Nat.card Ω) ^ p := by
      calc (Nat.card (Group.Abelianization G) ^ 3) ^ p
          = (Nat.card (Group.Abelianization G) ^ p) ^ 3 := by
            rw [← pow_mul, ← pow_mul, mul_comm]
        _ ≤ (p ^ Nat.card Ω) ^ 3 := Nat.pow_le_pow_left hle 3
        _ = (p ^ 3) ^ Nat.card Ω := by rw [← pow_mul, ← pow_mul, mul_comm]
        _ ≤ (3 ^ p) ^ Nat.card Ω := Nat.pow_le_pow_left (pow_three_le_three_pow p) _
        _ = (3 ^ Nat.card Ω) ^ p := by rw [← pow_mul, ← pow_mul, mul_comm]
    exact (Nat.pow_le_pow_iff_left hp.ne_zero).mp h1

section Three

variable {p : ℕ} [hp : Fact p.Prime]

/-- If every transitive constituent of `G` is one of the listed groups (i)–(ii), then `G` is a
`p`-group: an element of `G` has a `p`-power power acting trivially on each orbit. -/
theorem isPGroup_of_forall_isListed {Ω : Type*} [Finite Ω] (G : Subgroup (Perm Ω))
    (h : ∀ x : Ω, IsListed p (constituent G x)) : IsPGroup p G := by
  classical
  have : Fintype Ω := Fintype.ofFinite Ω
  intro g
  have hk : ∀ x : Ω, ∃ k : ℕ, ((g ^ p ^ k : G) : Perm Ω) x = x := by
    intro x
    obtain ⟨k, hk⟩ :=
      (h x).isPGroup ((restr G (orbit G x) (isInvariant_orbit G x)).rangeRestrict g)
    refine ⟨k, ?_⟩
    have h1 : (restr G (orbit G x) (isInvariant_orbit G x)) (g ^ p ^ k) = 1 := by
      have h2 : (restr G (orbit G x) (isInvariant_orbit G x)).rangeRestrict (g ^ p ^ k) = 1 := by
        rw [map_pow]
        exact hk
      exact congrArg Subtype.val h2
    have h3 := congrArg (fun σ : Perm (orbit G x) =>
      ((σ ⟨x, mem_orbit_self x⟩ : orbit G x) : Ω)) h1
    simp only [restr_apply, Perm.one_apply] at h3
    exact h3
  choose k hk using hk
  refine ⟨∑ x, k x, Subtype.ext (Perm.ext fun x => ?_)⟩
  obtain ⟨c, hc⟩ : p ^ k x ∣ p ^ ∑ y, k y :=
    pow_dvd_pow p (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ x))
  rw [hc, pow_mul, Subgroup.coe_pow]
  exact Perm.pow_apply_eq_self_of_apply_eq_self (hk x) c

/-- **[KP89, Corollary, third sentence, "so in particular `G` is a `p`-group"].** If
`|G/G′|^p = p^n` for the degree `n`, then `G` is a `p`-group: `|G/G′|` is a power of `p`, so
`G* = G′` and the Theorem's proof applies (`isPGroup_of_index_pStar_pow_eq`). -/
theorem isPGroup_of_card_abelianization_pow_eq {Ω : Type u} [Finite Ω] (G : Subgroup (Perm Ω))
    (h : Nat.card (Group.Abelianization G) ^ p = p ^ Nat.card Ω) : IsPGroup p G := by
  apply isPGroup_of_index_pStar_pow_eq G
  have hdvd : Nat.card (Group.Abelianization G) ∣ p ^ Nat.card Ω := by
    rw [← h]
    exact dvd_pow_self _ hp.out.ne_zero
  obtain ⟨a, -, ha⟩ := (Nat.dvd_prime_pow hp.out).mp hdvd
  have hq : IsPGroup p (Group.Abelianization G) := IsPGroup.of_card ha
  have hle : pStar p G ≤ commutator G := pStar_le le_rfl fun g => by
    obtain ⟨k, hk⟩ := hq (Group.Abelianization.of g)
    refine ⟨k, ?_⟩
    rw [← map_pow, ← MonoidHom.mem_ker, Group.Abelianization.ker_of] at hk
    exact hk
  rw [le_antisymm hle commutator_le_pStar]
  exact h

/-- **[KP89, Corollary, third sentence, p. 284].** "Given a prime `p`, one has `|G/G′| = p^{n/p}`
if and only if `G` is the direct product of its transitive constituents and each constituent is
as in (i) or (ii) above (so in particular `G` is a `p`-group)." Here `n = |Ω|`, and
`|G/G′| = p^{n/p}` is stated as `|G/G′|^p = p^n`; the last clause is
`isPGroup_of_card_abelianization_pow_eq`. -/
theorem kp89_corollary_three {Ω : Type u} [Finite Ω] (G : Subgroup (Perm Ω)) :
    Nat.card (Group.Abelianization G) ^ p = p ^ Nat.card Ω ↔
      IsDirectProductOfConstituents G ∧ ∀ x : Ω, IsListed p (constituent G x) := by
  constructor
  · intro h
    exact (kp89_fourteen_degree G (isPGroup_of_card_abelianization_pow_eq G h)).2.mp h
  · rintro ⟨hdp, hl⟩
    exact (kp89_fourteen_degree G (isPGroup_of_forall_isListed G hl)).2.mpr ⟨hdp, hl⟩

end Three

/-- **[KP89, Corollary, p. 284]**, the three sentences together, for a permutation group `G` of
degree `n = |Ω|` (with `|G/G′| ≤ p^{n/p}` written `|G/G′|^p ≤ p^n`, and similarly for `3^{n/3}`
and `p^{n/p}`). -/
theorem kp89_corollary {Ω : Type u} [Finite Ω] (G : Subgroup (Perm Ω)) :
    (Nat.card (Group.Abelianization G) = 1 ∨
      ∃ p, p.Prime ∧ p ∣ Nat.card (Group.Abelianization G) ∧
        Nat.card (Group.Abelianization G) ^ p ≤ p ^ Nat.card Ω) ∧
    Nat.card (Group.Abelianization G) ^ 3 ≤ 3 ^ Nat.card Ω ∧
    ∀ p, p.Prime → (Nat.card (Group.Abelianization G) ^ p = p ^ Nat.card Ω ↔
      IsDirectProductOfConstituents G ∧ ∀ x : Ω, IsListed p (constituent G x)) :=
  ⟨kp89_corollary_one G, kp89_corollary_two G, fun p hp =>
    have : Fact p.Prime := ⟨hp⟩
    kp89_corollary_three G⟩

end KP89

/-- **[KP89, Corollary, p. 284]**, second sentence, for `G ≤ Sym(n)`: `|G/G′|³ ≤ 3ⁿ`. -/
theorem kovacsPraeger : KovacsPraeger := fun n G => by
  have h := KP89.kp89_corollary_two G
  rwa [Nat.card_fin] at h

end ShortestVectorLIP
