import ShortestVectorLIP.Groups.KovacsPraeger.PGroup

/-!
# Kovács–Praeger [KP89]: the Theorem, first sentence

This module proves the first sentence of the Theorem of [KP89, p. 283]:

> THEOREM. If `G` is a group of permutations on a finite set and if `kp` denotes the number of
> points moved by a Sylow `p`-subgroup of `G`, then the largest abelian `p`-quotient of `G` has
> order at most `p^k`.

and the restriction of the proof of its second sentence [KP89, pp. 289–290] to groups in which a
Sylow `p`-subgroup moves every point, in the form needed for the Corollary (`Corollary.lean`): if a
permutation group `G` of degree `n` has `|G/G*|^p = p^n`, then `G` is a `p`-group
(`isPGroup_of_index_pStar_pow_eq`). Here `G* = G′Oᵖ(G)` (`pStar`), so `G/G*` is the largest
abelian `p`-quotient of `G`.

The second sentence of the Theorem (the groups attaining the bound, among them the affine groups
`AGL(1,3)`, `AGL(1,5)`, `AGL(1,p+1)`) is not formalized: its proof needs [KP89, (13)], which rests
on theorems of Deskins–Janko–Thompson and Zassenhaus.

## The first sentence

[KP89, p. 289]: "The first sentence of the theorem is an immediate consequence of applying the
inductive hypothesis to a Sylow `p`-subgroup of `G`." For a Sylow `p`-subgroup `P`, the index
`[G : PG*]` divides both `[G : P]` (prime to `p`) and `[G : G*]` (a power of `p`), so `PG* = G`
(`sylow_sup_pStar_eq_top`), and `G/G* ≅ P/(P ∩ G*)` is a quotient of `P/P′`
(`index_pStar_le_card_abelianization_sylow`). Statement (14) for `P` (`kp89_fourteen`), which
plays the role of the inductive hypothesis, gives `|P/P′|^p ≤ p^{kp}`.

## When `|G/G*|^p = p^n`: `G` is a `p`-group

KP89 prove the second sentence "by induction, firstly on the degree of `G` and secondly on the
order of `G`". When `|G/G*|^p = p^n`, the first sentence shows that a Sylow `p`-subgroup moves all
`n` points (`mem_support_of_index_pStar_pow_eq`), and their argument shows that `G` is a `p`-group;
the case "transitive `G` of degree prime to `p`", the only one that uses (13), cannot occur. The
steps:

* (15) "a proper subgroup which supplements `G′Oᵖ(G)` in `G` must have the required structure and
  its Sylow `p`-subgroup must move precisely `kp` points": here, a proper supplement `K` of `G*`
  has `|K/K*| ≥ |G/G*|` (`index_pStar_le_of_sup_eq_top`), hence `|K/K*|^p = p^n`, and the
  inductive hypothesis on the order makes `K` a `p`-group.
* *Intransitive `G`* (`isPGroup_of_intransitive`): "The case of intransitive `G` can be handled by
  adapting the corresponding step from the proof of (14)". For an orbit `O`, `G` is a subdirect
  product of its constituents `A` on `O` and `B` on `Oᶜ`; the first sentence bounds `ψ(A)` and
  `ψ(B)` (`psi_mul_le_card`), and (4)–(9′) give `|A/A*|^p = p^{|O|}` and `|B/B*|^p = p^{|Oᶜ|}`. By
  the inductive hypothesis on the degree, `A` and `B` are `p`-groups, and so is `G ≤ A × B`.
* *Transitive `G`* (`isPGroup_of_transitive`), following [KP89, pp. 289–290]: if `G` is not a
  `p`-group, let `q ≠ p` be a prime divisor of `|G|` and `Q` a Sylow `q`-subgroup. "By the
  Frattini argument, the normalizer `N_G(Q)` of a Sylow `q`-subgroup `Q` supplements `G′Oᵖ(G)`; by
  the previous sentence, `N_G(Q)` cannot be a proper subgroup: so `Q` is normal in `G`. By a
  similar argument, `PQ = G`." The `Q`-orbits have lengths that are powers of `q` dividing `n`
  (`Q` is normal in the transitive `G`), and `p` divides `n` (`P` has no fixed points), so neither
  `P` nor `Q` is transitive ("The degree `kp` being divisible both by `q^b` and by `p`, neither `P`
  nor `Q` is transitive"), and "each `P`-orbit meets each `Q`-orbit". "Since `P` is the direct
  product of its transitive constituents", by (14) for `P`, there is `v ∈ P` fixing a point `δ`
  of a `Q`-orbit `Δ` and moving a point of `Δ` in another `P`-orbit `Γ` to a point of `Γ` outside
  `Δ`; but `v` fixes the block `Δ` setwise. "This contradiction shows that the case under
  consideration cannot arise."

## Main results

* `KP89.kp89_theorem`: the first sentence, `|G/G*|^p ≤ p^m` for `m` the number of points moved
  by a Sylow `p`-subgroup; `KP89.kp89_theorem_of_card_support`: the same as `|G/G*| ≤ p^k` when
  `m = kp`.
* `KP89.index_pStar_pow_le_card`: `|G/G*|^p ≤ p^n` for `G` of degree `n`.
* `KP89.isPGroup_of_index_pStar_pow_eq`: if `|G/G*|^p = p^n`, then `G` is a `p`-group.

## References

* [KP89] L. G. Kovács and C. E. Praeger, *Finite permutation groups with large abelian
  quotients*, Pacific J. Math. 136 (1989), no. 2, 283–292.
-/

universe u

namespace ShortestVectorLIP

namespace KP89

open Equiv MulAction Function

section Theorem

variable {p : ℕ} [hp : Fact p.Prime]

/-! ### `G*`, supplements and Sylow subgroups -/

/-- An isomorphism `G ≃* H` carries `G*` onto `H*`. -/
theorem map_pStar_eq {G H : Type*} [Group G] [Group H] [Finite G] (e : G ≃* H) :
    (pStar p G).map (e : G →* H) = pStar p H := by
  have : Finite H := Finite.of_equiv G e.toEquiv
  refine le_antisymm ?_ (pStar_le_map e.surjective)
  have h := Subgroup.map_mono (f := (e : G →* H))
    (pStar_le_map (p := p) (σ := (e.symm : H →* G)) e.symm.surjective)
  have hid : (e : G →* H).comp (e.symm : H →* G) = MonoidHom.id H := by
    ext x
    simp
  rwa [Subgroup.map_map, hid, Subgroup.map_id] at h

/-- `|G/G*|` is an isomorphism invariant. -/
theorem index_pStar_congr {G H : Type*} [Group G] [Group H] [Finite G] (e : G ≃* H) :
    (pStar p G).index = (pStar p H).index := by
  rw [← map_pStar_eq e, Subgroup.index_map_equiv]

/-- **Supplements of `G*`.** If `K G* = G`, then `|G/G*| = |K/(K ∩ G*)| ≤ |K/K*|`. -/
theorem index_pStar_le_of_sup_eq_top {G : Type*} [Group G] [Finite G] (K : Subgroup G)
    (hK : K ⊔ pStar p G = ⊤) : (pStar p G).index ≤ (pStar p K).index := by
  have h1 : (pStar p G).index = ((pStar p G).subgroupOf K).index := by
    rw [← Subgroup.relIndex_top_right, ← hK, Subgroup.relIndex_sup_right]
    rfl
  rw [h1]
  exact Subgroup.index_antitone (pStar_le_subgroupOf K)

/-- A Sylow `p`-subgroup supplements `G*`: `P G* = G`, since `[G : PG*]` divides both `[G : P]`,
which is prime to `p`, and `[G : G*]`, which is a power of `p`. -/
theorem sylow_sup_pStar_eq_top {G : Type*} [Group G] [Finite G] (P : Sylow p G) :
    (P : Subgroup G) ⊔ pStar p G = ⊤ := by
  set K := (P : Subgroup G) ⊔ pStar p G
  have h1 : K.index ∣ (P : Subgroup G).index := Subgroup.index_dvd_of_le le_sup_left
  have h2 : K.index ∣ (pStar p G).index := Subgroup.index_dvd_of_le le_sup_right
  obtain ⟨e, he⟩ := exists_index_pStar_eq (p := p) (G := G)
  rw [he] at h2
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hp.out).mp h2
  rcases j with _ | j
  · rw [pow_zero] at hj
    exact Subgroup.index_eq_one.mp hj
  · exfalso
    apply P.not_dvd_index
    rw [hj] at h1
    exact (dvd_pow_self p (Nat.succ_ne_zero j)).trans h1

/-- `|G/G*| ≤ |P/P′|` for a Sylow `p`-subgroup `P` of `G`: `G/G* ≅ P/(P ∩ G*)`. -/
theorem index_pStar_le_card_abelianization_sylow {G : Type*} [Group G] [Finite G]
    (P : Sylow p G) :
    (pStar p G).index ≤ Nat.card (Group.Abelianization (P : Subgroup G)) := by
  rw [← index_pStar_eq_card_abelianization (P.isPGroup : IsPGroup p (P : Subgroup G))]
  exact index_pStar_le_of_sup_eq_top _ (sylow_sup_pStar_eq_top P)

/-! ### The first sentence of the Theorem -/

/-- **[KP89, Theorem, first sentence, p. 283].** "If `G` is a group of permutations on a finite
set and if `kp` denotes the number of points moved by a Sylow `p`-subgroup of `G`, then the largest
abelian `p`-quotient of `G` has order at most `p^k`." Here the largest abelian `p`-quotient is
`G/G*` with `G* = G′Oᵖ(G)` (`pStar`), the Sylow subgroup `P ≤ G` acts on `Ω` through `G`, and the
bound is stated as `|G/G*|^p ≤ p^{kp}` to avoid real exponents
(`kp89_theorem_of_card_support` has the form `|G/G*| ≤ p^k`). -/
theorem kp89_theorem {Ω : Type u} [Finite Ω] (G : Subgroup (Perm Ω)) (P : Sylow p G) :
    Nat.card (G ⧸ pStar p G) ^ p ≤ p ^ Nat.card (support ((P : Subgroup G).map G.subtype)) := by
  set P' := (P : Subgroup G).map G.subtype
  let e : (P : Subgroup G) ≃* P' := (P : Subgroup G).equivMapOfInjective _ G.subtype_injective
  have hP' : IsPGroup p P' := (P.isPGroup : IsPGroup p (P : Subgroup G)).of_equiv e
  have h1 : Nat.card (Group.Abelianization (P : Subgroup G)) =
      Nat.card (Group.Abelianization P') :=
    Nat.card_congr e.abelianizationCongr.toEquiv
  calc Nat.card (G ⧸ pStar p G) ^ p
      ≤ Nat.card (Group.Abelianization (P : Subgroup G)) ^ p :=
        Nat.pow_le_pow_left (index_pStar_le_card_abelianization_sylow P) p
    _ = Nat.card (Group.Abelianization P') ^ p := by rw [h1]
    _ ≤ p ^ Nat.card (support P') := (kp89_fourteen P' hP').1

/-- **[KP89, Theorem, first sentence]**, with `kp` the number of points moved by a Sylow
`p`-subgroup `P`: `|G/G*| ≤ p^k`. -/
theorem kp89_theorem_of_card_support {Ω : Type u} [Finite Ω] (G : Subgroup (Perm Ω))
    (P : Sylow p G) {k : ℕ} (hk : Nat.card (support ((P : Subgroup G).map G.subtype)) = k * p) :
    Nat.card (G ⧸ pStar p G) ≤ p ^ k := by
  have h := kp89_theorem G P
  rw [hk, pow_mul] at h
  exact (Nat.pow_le_pow_iff_left hp.out.ne_zero).mp h

/-- For a permutation group of degree `n`, `|G/G*|^p ≤ p^n`. -/
theorem index_pStar_pow_le_card {Ω : Type u} [Finite Ω] (G : Subgroup (Perm Ω)) :
    (pStar p G).index ^ p ≤ p ^ Nat.card Ω := by
  obtain ⟨P⟩ : Nonempty (Sylow p G) := inferInstance
  exact (kp89_theorem G P).trans (Nat.pow_le_pow_right hp.out.pos (Finite.card_subtype_le _))

/-- For a permutation group of degree `n`, `ψ(G) p ≤ n`: every section `K/K*` with `K ≤ G` has
`|K/K*|^p ≤ p^n`. -/
theorem psi_mul_le_card {Ω : Type u} [Finite Ω] (G : Subgroup (Perm Ω)) :
    psi p G * p ≤ Nat.card Ω := by
  obtain ⟨K, hK⟩ := exists_index_pStar_eq_pow_psi (p := p) (G := G)
  let e : K ≃* K.map G.subtype := K.equivMapOfInjective _ G.subtype_injective
  have h1 := index_pStar_pow_le_card (p := p) (K.map G.subtype)
  rw [← index_pStar_congr e, hK, ← pow_mul] at h1
  exact (Nat.pow_le_pow_iff_right hp.out.one_lt).mp h1

/-- If `|G/G*|^p = p^n`, then every Sylow `p`-subgroup of `G` moves every point. -/
theorem mem_support_of_index_pStar_pow_eq {Ω : Type u} [Finite Ω] (G : Subgroup (Perm Ω))
    (hG : (pStar p G).index ^ p = p ^ Nat.card Ω) (P : Sylow p G) (x : Ω) :
    x ∈ support ((P : Subgroup G).map G.subtype) := by
  by_contra hx
  have h1 : p ^ Nat.card Ω ≤ p ^ Nat.card (support ((P : Subgroup G).map G.subtype)) :=
    hG.symm.le.trans (kp89_theorem G P)
  have h2 : Nat.card (support ((P : Subgroup G).map G.subtype)) < Nat.card Ω :=
    Finite.card_subtype_lt hx
  exact absurd h1 (not_le.mpr (Nat.pow_lt_pow_right hp.out.one_lt h2))

/-! ### When `|G/G*|^p = p^n`, `G` is a `p`-group -/

/-- `[N : N ∩ S] [G : S ⊔ N] = [G : S]` for `N` normal: `SN/S ≅ N/(N ∩ S)`. -/
theorem relIndex_mul_index_sup_of_normal {G : Type*} [Group G] [Finite G] (S N : Subgroup G)
    [N.Normal] : S.relIndex N * (S ⊔ N).index = S.index := by
  have h1 := Subgroup.relIndex_inf_mul_relIndex S N ⊤
  have h2 := Subgroup.relIndex_inf_mul_relIndex N S ⊤
  have h3 := Subgroup.relIndex_mul_index (le_sup_right : N ≤ S ⊔ N)
  rw [Subgroup.relIndex_sup_right] at h3
  simp only [inf_top_eq, Subgroup.relIndex_top_right] at h1 h2
  rw [inf_comm] at h2
  have hne : N.relIndex S ≠ 0 := Subgroup.index_ne_zero_of_finite
  refine Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hne) ?_
  calc N.relIndex S * (S.relIndex N * (S ⊔ N).index)
      = S.relIndex N * (N.relIndex S * (S ⊔ N).index) := by ring
    _ = N.relIndex S * S.index := by rw [h3, h1, h2]

/-- `[N : N ∩ S]` divides `[G : S]` for `N` normal. -/
theorem relIndex_dvd_index_of_normal' {G : Type*} [Group G] [Finite G] (S N : Subgroup G)
    [N.Normal] : S.relIndex N ∣ S.index :=
  Dvd.intro _ (relIndex_mul_index_sup_of_normal S N)

/-- The inductive hypothesis on the degree: groups of degree less than `n` with `|G/G*|^p = p^n`
are `p`-groups. -/
def PGroupBelow (p n : ℕ) : Prop :=
  ∀ (Ω : Type u) [Finite Ω], Nat.card Ω < n → ∀ G : Subgroup (Perm Ω),
    (pStar p G).index ^ p = p ^ Nat.card Ω → IsPGroup p G

/-- **[KP89, proof of the Theorem], intransitive case, when `|G/G*|^p = p^n`.** For an orbit `O`,
`G` is a subdirect product of its constituents `A` (on `O`) and `B` (on `Oᶜ`): the first sentence
bounds `ψ(A)` and `ψ(B)`, so (5) holds, (9) and (9′) give `|A/A*|^p = p^{|O|}` and
`|B/B*|^p = p^{|Oᶜ|}`, and by the inductive hypothesis `A`, `B`, and hence `G ≤ A × B`, are
`p`-groups. -/
theorem isPGroup_of_intransitive {n : ℕ} (ih : PGroupBelow.{u} p n) {Ω : Type u} [Finite Ω]
    (hn : Nat.card Ω = n) (G : Subgroup (Perm Ω)) (hG : (pStar p G).index ^ p = p ^ Nat.card Ω)
    (x₀ y₀ : Ω) (hy₀ : y₀ ∉ orbit G x₀) : IsPGroup p G := by
  set O := orbit G x₀ with hOdef
  have hO : IsInvariant G O := isInvariant_orbit G x₀
  set A := (restr G O hO).range with hAdef
  set B := (restr G Oᶜ hO.compl).range with hBdef
  set τ := (restr G O hO).rangeRestrict with hτdef
  set σ := (restr G Oᶜ hO.compl).rangeRestrict with hσdef
  have hτ : Surjective τ := MonoidHom.rangeRestrict_surjective _
  have hσ : Surjective σ := MonoidHom.rangeRestrict_surjective _
  have hinj : τ.ker ⊓ σ.ker = ⊥ := restr_ker_inf_ker G O hO
  have hcard : Nat.card O + Nat.card (Oᶜ : Set Ω) = n := by
    rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq, Set.ncard_add_ncard_compl, hn]
  have : Nonempty O := ⟨⟨x₀, mem_orbit_self x₀⟩⟩
  have : Nonempty (Oᶜ : Set Ω) := ⟨⟨y₀, hy₀⟩⟩
  have hO1 : 0 < Nat.card O := Nat.card_pos
  have hR1 : 0 < Nat.card (Oᶜ : Set Ω) := Nat.card_pos
  have hOlt : Nat.card O < n := by omega
  have hRlt : Nat.card (Oᶜ : Set Ω) < n := by omega
  have hψA := psi_mul_le_card (p := p) A
  have hψB := psi_mul_le_card (p := p) B
  have hbound : (pStar p G).index ≤ p ^ (psi p A + psi p B) :=
    index_pStar_le_pow_psi_add_of_surjective hσ hinj
  have hsum : psi p A * p + psi p B * p = n := by
    have h1 : p ^ n ≤ p ^ ((psi p A + psi p B) * p) := by
      rw [← hn, ← hG, pow_mul]
      exact Nat.pow_le_pow_left hbound p
    have h2 := (Nat.pow_le_pow_iff_right hp.out.one_lt).mp h1
    rw [add_mul] at h2
    omega
  have hidx : (pStar p G).index = p ^ (psi p A + psi p B) := by
    refine Nat.pow_left_injective hp.out.ne_zero ?_
    simp only
    rw [hG, hn, ← pow_mul, add_mul, hsum]
  obtain ⟨-, -, -, h9⟩ := subdirect_six_to_nine_of_le hσ hinj hidx.ge
  obtain ⟨-, -, -, h9'⟩ := subdirect_six_to_nine_of_le (τ := σ) (σ := τ) hτ
    (by rwa [inf_comm]) (by rw [add_comm]; exact hidx.ge)
  have h9B : (pStar p B).index = p ^ psi p B := h9
  have h9A : (pStar p A).index = p ^ psi p A := h9'
  have hAp : IsPGroup p A := by
    refine ih O hOlt A ?_
    rw [h9A, ← pow_mul]
    congr 1
    omega
  have hBp : IsPGroup p B := by
    refine ih _ hRlt B ?_
    rw [h9B, ← pow_mul]
    congr 1
    omega
  -- `G` embeds into `A × B`
  intro g
  obtain ⟨a, ha⟩ := hAp (τ g)
  obtain ⟨b, hb⟩ := hBp (σ g)
  refine ⟨a + b, ?_⟩
  have h1 : g ^ p ^ (a + b) ∈ τ.ker := by
    rw [MonoidHom.mem_ker, map_pow, pow_add, pow_mul, ha, one_pow]
  have h2 : g ^ p ^ (a + b) ∈ σ.ker := by
    rw [MonoidHom.mem_ker, map_pow, pow_add, mul_comm (p ^ a), pow_mul, hb, one_pow]
  have h3 : g ^ p ^ (a + b) ∈ τ.ker ⊓ σ.ker := ⟨h1, h2⟩
  rwa [hinj, Subgroup.mem_bot] at h3

/-- **[KP89, proof of the Theorem], transitive case, when `|G/G*|^p = p^n`.** Suppose that every
proper subgroup of `G` supplementing `G*` is a `p`-group ((15), from the inductive hypothesis on
the order). Then the transitive `G` is a `p`-group: otherwise, for a prime `q ≠ p` dividing `|G|`
and a Sylow `q`-subgroup `Q`, the Frattini argument makes `Q` normal and `PQ = G`, and the
`Q`-orbits, which are blocks for `G`, contradict the structure of `P` given by (14). -/
theorem isPGroup_of_transitive {Ω : Type u} [Finite Ω] (G : Subgroup (Perm Ω))
    [IsPretransitive G Ω] (hG : (pStar p G).index ^ p = p ^ Nat.card Ω)
    (hsupp : ∀ K : Subgroup G, K ⊔ pStar p G = ⊤ → K ≠ ⊤ → IsPGroup p K) : IsPGroup p G := by
  classical
  by_contra hnp
  -- a prime `q ≠ p` divides `|G|`
  obtain ⟨q, hq, hqG, hqp⟩ : ∃ q, q.Prime ∧ q ∣ Nat.card G ∧ q ≠ p := by
    by_contra h
    push Not at h
    exact hnp (IsPGroup.of_card
      (Nat.eq_prime_pow_of_unique_prime_dvd Nat.card_pos.ne' fun hd hdG => h _ hd hdG))
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨Q⟩ : Nonempty (Sylow q G) := inferInstance
  have hQp : IsPGroup q (Q : Subgroup G) := Q.isPGroup
  have hQne : (Q : Subgroup G) ≠ ⊥ := Q.ne_bot_of_dvd_card hqG
  -- no subgroup containing `Q` is a `p`-group
  have hnotp : ∀ K : Subgroup G, (Q : Subgroup G) ≤ K → ¬ IsPGroup p K := by
    intro K hQK hK
    exact hQne (disjoint_self.mp
      (IsPGroup.disjoint_of_ne p q hqp.symm _ _ (hK.to_le hQK) hQp))
  -- `Q ≤ G*`: the image of `Q` in the `p`-group `G/G*` is trivial
  have hQstar : (Q : Subgroup G) ≤ pStar p G := by
    intro x hx
    obtain ⟨a, ha⟩ := hQp ⟨x, hx⟩
    obtain ⟨b, hb⟩ := isPGroup_quotient_pStar (p := p) (G := G) (x : G ⧸ pStar p G)
    have hxa : x ^ q ^ a = 1 := by
      have := congrArg Subtype.val ha
      simpa using this
    have h1 : orderOf (x : G ⧸ pStar p G) ∣ q ^ a := by
      apply orderOf_dvd_of_pow_eq_one
      rw [← QuotientGroup.mk_pow, hxa, QuotientGroup.mk_one]
    have h2 : orderOf (x : G ⧸ pStar p G) ∣ p ^ b := orderOf_dvd_of_pow_eq_one hb
    have hcop : Nat.Coprime (q ^ a) (p ^ b) :=
      Nat.Coprime.pow a b ((Nat.coprime_primes hq hp.out).mpr hqp)
    have h3 : orderOf (x : G ⧸ pStar p G) = 1 := (hcop.coprime_dvd_left h1).eq_one_of_dvd h2
    rw [orderOf_eq_one_iff, QuotientGroup.eq_one_iff] at h3
    exact h3
  -- Frattini: `N_G(Q) G* = G`, so `Q` is normal
  have hQn : (Q : Subgroup G).Normal := by
    have hF : Subgroup.normalizer (Q : Set G) ⊔ pStar p G = ⊤ :=
      Sylow.normalizer_sup_eq_top' Q hQstar
    by_contra hN
    have hne : Subgroup.normalizer (Q : Set G) ≠ ⊤ := fun h =>
      hN (Subgroup.normalizer_eq_top_iff.mp h)
    exact hnotp _ Subgroup.le_normalizer (hsupp _ hF hne)
  -- `PQ = G`
  obtain ⟨P⟩ : Nonempty (Sylow p G) := inferInstance
  have hPp : IsPGroup p (P : Subgroup G) := P.isPGroup
  have hPQ : (Q : Subgroup G) ⊔ P = ⊤ := by
    by_contra hne
    refine hnotp _ le_sup_left (hsupp _ ?_ hne)
    rw [eq_top_iff, ← sylow_sup_pStar_eq_top P]
    exact sup_le_sup_right le_sup_right _
  have hGQP : ∀ g : G, ∃ w ∈ (Q : Subgroup G), ∃ v ∈ (P : Subgroup G), w * v = g := by
    intro g
    have hg : g ∈ (((Q : Subgroup G) ⊔ P : Subgroup G) : Set G) := by
      rw [hPQ]
      exact Set.mem_univ g
    rw [Subgroup.normal_mul] at hg
    exact Set.mem_mul.mp hg
  -- (14) for `P`: `P` is the direct product of its transitive constituents
  set P' := (P : Subgroup G).map G.subtype with hP'def
  let eP : (P : Subgroup G) ≃* P' := (P : Subgroup G).equivMapOfInjective _ G.subtype_injective
  have hP'p : IsPGroup p P' := hPp.of_equiv eP
  have hP'ab : Nat.card (Group.Abelianization P') ^ p = p ^ Nat.card Ω := by
    have h2 : (pStar p G).index ≤ Nat.card (Group.Abelianization P') := by
      rw [← Nat.card_congr eP.abelianizationCongr.toEquiv]
      exact index_pStar_le_card_abelianization_sylow P
    refine le_antisymm (kp89_fourteen_degree P' hP'p).1 ?_
    rw [← hG]
    exact Nat.pow_le_pow_left h2 p
  have hpatch : HasPatching P' := (isDirectProductOfConstituents_iff_hasPatching P').mp
    ((kp89_fourteen_degree P' hP'p).2.mp hP'ab).1
  -- `P` fixes no point
  have hmove : ∀ x : Ω, ∃ v ∈ (P : Subgroup G), ((v : G) : Perm Ω) x ≠ x := by
    intro x
    obtain ⟨g, hg, hgx⟩ := mem_support_of_index_pStar_pow_eq G hG P x
    obtain ⟨v, hv, rfl⟩ := Subgroup.mem_map.mp hg
    exact ⟨v, hv, hgx⟩
  -- `Q` moves some point
  obtain ⟨w₀, hw₀, y₀, hy₀⟩ : ∃ w ∈ (Q : Subgroup G), ∃ y : Ω, ((w : G) : Perm Ω) y ≠ y := by
    by_contra h
    push Not at h
    apply hQne
    rw [eq_bot_iff]
    intro w hw
    rw [Subgroup.mem_bot]
    exact Subtype.ext (Perm.ext (h w hw))
  -- the `Q`-orbits have lengths dividing `n`
  have hQorb : ∀ y : Ω, Nat.card (orbit (Q : Subgroup G) y) ∣ Nat.card Ω := by
    intro y
    have h1 : stabilizer (Q : Subgroup G) y = (stabilizer G y).subgroupOf Q := by
      ext
      rfl
    rw [← index_stabilizer_of_transitive G y, Nat.card_coe_set_eq, ← index_stabilizer, h1]
    exact relIndex_dvd_index_of_normal' _ _
  -- each `P`-orbit meets each `Q`-orbit
  have hmeet : ∀ x y : Ω, ∃ z, z ∈ orbit (P : Subgroup G) x ∧ z ∈ orbit (Q : Subgroup G) y := by
    intro x y
    obtain ⟨g, hg⟩ := exists_smul_eq G x y
    obtain ⟨w, hw, v, hv, rfl⟩ := hGQP g
    refine ⟨(v : G) • x, ⟨⟨v, hv⟩, rfl⟩, ⟨⟨w, hw⟩⁻¹, ?_⟩⟩
    rw [mul_smul] at hg
    change (w : G)⁻¹ • y = (v : G) • x
    rw [← hg, inv_smul_smul]
  -- `Q` is not transitive: `p` divides `n`, which would be a power of `q`
  have hQnt : ∃ y₁ y₂ : Ω, y₂ ∉ orbit (Q : Subgroup G) y₁ := by
    by_contra h
    push Not at h
    obtain ⟨b, hb⟩ := hQp.card_orbit y₀
    rw [Set.eq_univ_of_forall (h y₀), Nat.card_univ] at hb
    have hfix : Nat.card (fixedPoints (P : Subgroup G) Ω) = 0 := by
      rw [Nat.card_eq_zero]
      left
      refine ⟨fun ⟨x, hx⟩ => ?_⟩
      obtain ⟨v, hv, hvx⟩ := hmove x
      exact hvx (hx ⟨v, hv⟩)
    have hmod := hPp.card_modEq_card_fixedPoints Ω
    rw [hfix] at hmod
    have hdvd : p ∣ Nat.card Ω := Nat.modEq_zero_iff_dvd.mp hmod
    rw [hb] at hdvd
    exact hqp ((Nat.prime_dvd_prime_iff_eq hp.out hq).mp (hp.out.dvd_of_dvd_pow hdvd)).symm
  -- `P` is not transitive: the `Q`-orbits would have `p`-power length
  have hPnt : ∃ x₁ x₂ : Ω, x₂ ∉ orbit (P : Subgroup G) x₁ := by
    by_contra h
    push Not at h
    obtain ⟨a, ha⟩ := hPp.card_orbit y₀
    rw [Set.eq_univ_of_forall (h y₀), Nat.card_univ] at ha
    obtain ⟨b, hb⟩ := hQp.card_orbit y₀
    have h1 := hQorb y₀
    rw [hb, ha] at h1
    have hb0 : b ≠ 0 := by
      rintro rfl
      rw [pow_zero] at hb
      have hsub := (Nat.card_eq_one_iff_unique.mp hb).1
      have h2 : (⟨w₀, hw₀⟩ : (Q : Subgroup G)) • y₀ ∈ orbit (Q : Subgroup G) y₀ := mem_orbit _ _
      exact hy₀ (congrArg Subtype.val
        (Subsingleton.elim (⟨_, h2⟩ : orbit (Q : Subgroup G) y₀) ⟨y₀, mem_orbit_self y₀⟩))
    have h4 : q ∣ p ^ a := (dvd_pow_self q hb0).trans h1
    exact hqp ((Nat.prime_dvd_prime_iff_eq hq hp.out).mp (hq.dvd_of_dvd_pow h4))
  -- the contradiction with the block `Δ = Q y₁`
  obtain ⟨x₁, x₂, hx₂⟩ := hPnt
  obtain ⟨y₁, y₂, hy₂⟩ := hQnt
  obtain ⟨δ, hδP, hδQ⟩ := hmeet x₂ y₁
  obtain ⟨γ, hγP, hγQ⟩ := hmeet x₁ y₁
  obtain ⟨γ', hγ'P, hγ'Q⟩ := hmeet x₁ y₂
  have hδ : δ ∉ orbit (P : Subgroup G) x₁ := by
    intro h
    apply hx₂
    rw [← MulAction.orbit_eq_iff.mpr h]
    exact MulAction.mem_orbit_symm.mp hδP
  -- an element `u ∈ P` with `u γ = γ'`
  obtain ⟨u, hu⟩ : ∃ u : (P : Subgroup G), u • γ = γ' := by
    obtain ⟨u₁, hu₁⟩ := id hγP
    obtain ⟨u₂, hu₂⟩ := id hγ'P
    exact ⟨u₂ * u₁⁻¹, by rw [← hu₁, ← hu₂, mul_smul, inv_smul_smul]⟩
  -- patching: some `v ∈ P` acts as `u` on the orbit `P x₁` and trivially elsewhere
  have hu' : ((u : G) : Perm Ω) ∈ P' := Subgroup.mem_map_of_mem _ u.2
  obtain ⟨g, hg⟩ := hpatch
    (fun y => if y ∈ orbit (P : Subgroup G) x₁ then ⟨_, hu'⟩ else 1) fun g y => by
      obtain ⟨v, hv, hgv⟩ := Subgroup.mem_map.mp g.2
      have hinv : (g : Perm Ω) y ∈ orbit (P : Subgroup G) x₁ ↔
          y ∈ orbit (P : Subgroup G) x₁ := by
        rw [← hgv]
        change (⟨v, hv⟩ : (P : Subgroup G)) • y ∈ _ ↔ _
        rw [← MulAction.orbit_eq_iff, MulAction.orbit_smul, MulAction.orbit_eq_iff]
      by_cases hy : y ∈ orbit (P : Subgroup G) x₁
      · rw [ite_eq_left (hinv.mpr hy), ite_eq_left hy]
      · rw [ite_eq_right (fun h => hy (hinv.mp h)), ite_eq_right hy]
  obtain ⟨v, -, hgv⟩ := Subgroup.mem_map.mp g.2
  have hgv' : ∀ y, ((v : G) : Perm Ω) y = (g : Perm Ω) y := fun y => by
    rw [← hgv]
    rfl
  have hvγ : ((v : G) : Perm Ω) γ = γ' := by
    rw [hgv', hg, ite_eq_left hγP]
    exact hu
  have hvδ : ((v : G) : Perm Ω) δ = δ := by
    rw [hgv', hg, ite_eq_right hδ]
    rfl
  -- `γ = w δ` for some `w ∈ Q`
  obtain ⟨w, hw⟩ : ∃ w : (Q : Subgroup G), w • δ = γ := by
    have h1 : γ ∈ orbit (Q : Subgroup G) δ := by
      rw [MulAction.orbit_eq_iff.mpr hδQ]
      exact hγQ
    exact MulAction.mem_orbit_iff.mp h1
  -- `v` fixes the block `Δ = Q δ` setwise, so `γ' = v γ = (v w v⁻¹) δ` lies in `Δ`
  have hγ'δ : γ' ∈ orbit (Q : Subgroup G) δ := by
    refine ⟨⟨v * (w : G) * v⁻¹, hQn.conj_mem _ w.2 v⟩, ?_⟩
    have hvδ' : v⁻¹ • δ = δ := inv_smul_eq_iff.mpr hvδ.symm
    change (v * (w : G) * v⁻¹) • δ = γ'
    rw [mul_smul, mul_smul, hvδ']
    have hwδ : (w : G) • δ = γ := hw
    rw [hwδ]
    exact hvγ
  -- but `γ'` lies in the `Q`-orbit of `y₂ ∉ Δ`
  apply hy₂
  rw [← MulAction.orbit_eq_iff.mpr hδQ, ← MulAction.orbit_eq_iff.mpr hγ'δ]
  exact MulAction.mem_orbit_symm.mp hγ'Q

/-- **[KP89, proof of the Theorem], for groups with `|G/G*|^p = p^n`.** If a permutation group
`G` of degree `n` has `|G/G*|^p = p^n` (that is, `|G/G*| = p^k` with `kp = n`), then `G` is a
`p`-group. This is KP89's proof of the "only if" part of the second sentence of the Theorem,
"by induction, firstly on the degree of `G` and secondly on the order of `G`", in the case where a
Sylow `p`-subgroup moves every point (here a consequence of the first sentence); its case
"transitive `G` of degree prime to `p`", which uses (13), cannot occur. -/
theorem isPGroup_of_index_pStar_pow_eq {Ω : Type u} [Finite Ω] (G : Subgroup (Perm Ω))
    (hG : (pStar p G).index ^ p = p ^ Nat.card Ω) : IsPGroup p G := by
  suffices h : ∀ n, PGroupBelow.{u} p n from h (Nat.card Ω + 1) Ω (Nat.lt_succ_self _) G hG
  intro n
  induction n with
  | zero => intro Ω _ h; omega
  | succ n ih =>
    intro Ω _ hΩ G hG
    have ih' : PGroupBelow.{u} p (Nat.card Ω) := fun Ω' _ h => ih Ω' (by omega)
    -- induction on the order
    suffices key : ∀ m, ∀ G : Subgroup (Perm Ω), Nat.card G = m →
        (pStar p G).index ^ p = p ^ Nat.card Ω → IsPGroup p G from key _ G rfl hG
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ihm =>
      intro G hm hG
      by_cases htr : IsPretransitive G Ω
      · -- (15): a proper supplement `K` of `G*` has `|K/K*|^p = p^n`, so it is a `p`-group
        refine isPGroup_of_transitive G hG fun K hK hKne => ?_
        let e : K ≃* K.map G.subtype := K.equivMapOfInjective _ G.subtype_injective
        have hlt : Nat.card (K.map G.subtype) < m := by
          rw [← hm, ← Nat.card_congr e.toEquiv]
          exact lt_of_le_of_ne K.card_le_card_group fun h =>
            hKne ((Subgroup.card_eq_iff_eq_top K).mp h)
        have hKeq : (pStar p (K.map G.subtype)).index ^ p = p ^ Nat.card Ω := by
          refine le_antisymm (index_pStar_pow_le_card _) ?_
          rw [← hG, ← index_pStar_congr e]
          exact Nat.pow_le_pow_left (index_pStar_le_of_sup_eq_top K hK) p
        exact (ihm _ hlt _ rfl hKeq).of_equiv e.symm
      · obtain ⟨x₀, y₀, h⟩ : ∃ x₀ y₀ : Ω, y₀ ∉ orbit G x₀ := by
          by_contra hall
          push Not at hall
          exact htr ⟨fun x y => MulAction.mem_orbit_iff.mp (hall x y)⟩
        exact isPGroup_of_intransitive ih' rfl G hG x₀ y₀ h

end Theorem

end KP89

end ShortestVectorLIP
