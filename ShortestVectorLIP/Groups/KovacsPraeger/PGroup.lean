import ShortestVectorLIP.Groups.KovacsPraeger.Listed

/-!
# Kovács–Praeger [KP89, (14)]: the abelian quotients of permutation `p`-groups

This module proves statement (14) of [KP89, §3, p. 287], the theorem of [KP89] for `p`-groups:

> (14) If a `p`-group `G` is a permutation group of degree `kp`, then `|G/G′| ≤ p^k`. Equality
> holds if and only if `G` is the direct product of its transitive constituents and each of these
> is one of the groups listed in (i) and (ii) of the theorem.

following the proof of [KP89, pp. 287–289]: "we shall show by induction on `k` that if
`|G/G′| ≥ p^k` then `G` is the product of its transitive constituents and each of these is one
of the groups listed".

To avoid real exponents the bound is stated as `|G/G′|^p ≤ p^n` for degree `n` (when `n = kp`
this is `|G/G′| ≤ p^k`). The induction is on the degree `n` (`KP14Below`), for permutation groups
on arbitrary finite types of one universe.

* **Intransitive `G`** (`kp14_intransitive`). For an orbit `O` with constituent `A` and the
  constituent `B` on `Oᶜ`, `G` is a subdirect product of `A` and `B`; the inductive hypothesis
  bounds `ψ(A)` and `ψ(B)`, and §2 gives `|G/G′| ≤ p^{ψ(A) + ψ(B)}`. In the equality case (6)–(9′)
  hold, `A` is listed, (2), (6) and (12) give `A ∩ G = A`, so `G = A × B` by (3), and the
  inductive hypothesis applies to `B`.
* **Transitive `G`** (`kp14_transitive`). The degree is `p^m`. The cases `m ≤ 1` are direct; `m = 2`
  is (10) (`kp89_ten`) and `p = 2`, `m = 3` is (11) (`transitive_deg8_eq_translationGroup`, from
  `ShortestVectorLIP.Groups.KovacsPraeger.Degree8`). Otherwise
  (`kp14_transitive_large`) a maximal subgroup `H ⊇ G_α` is normal of index `p` with `p` orbits of
  length `k = n/p = mp`, and with `A` the constituent of `H` on one orbit and `B` that on the
  others, KP89's two cases both contradict `|G/G′| ≥ p^k`.

## Notes on the formalization

* KP89 induct on `k`; here the induction is on the degree `n`, with the bound in the form
  `|G/G′|^p ≤ p^n`, which also covers degrees not divisible by `p` (groups with fixed points).
* KP89 write `k = mp` for the orbit length of `H`; the code calls `m` the exponent of the degree
  `n = p^m` and `mm = p^{m-2}` KP89's `m`.
* "Now `H` is the product of the `G`-conjugates of `A` which in the abelian `G/G′` have common
  image `AG′/G′`": proved by induction on the number of points moved by `h ∈ H`
  (`le_sup_commutator_of_split`), followed by the count `|G/G′| ≤ p |A/A′|`
  (`card_abelianization_le_of_le_sup`).
* "As `A ∩ H` is normal in the transitive `A`, these constituents are all conjugate in `A`: this
  contradicts (2′) unless `A ∩ H` is transitive": `isPretransitive_of_commutator_le` shows that
  otherwise a listed transitive constituent of `A ∩ H` would be perfect.
* In the last case KP89 conclude `A ≅ B ≅ D₈ ∘ D₈` and use `|G′| ≥ |B ∩ H| = |H|/|A|`. With
  `p = 2` the two blocks play symmetric roles; the formal proof shows that `B` is transitive and
  listed of degree 8 (so `|B| = 32`) and embeds `A ∩ H` into `G′` by `x ↦ [x, g]`, `g ∉ H`, so
  `|G/G′| ≤ 2|B| = 2^6 < 2^8`.

## Main results

* `KP89.kp89_fourteen_degree`: (14) for a `p`-group of degree `n`:
  `|G/G′|^p ≤ p^n`, with equality iff `G` is the direct product of its transitive constituents
  and each of them is listed (in particular `G` has no fixed points).
* `KP89.kp89_fourteen`: (14) for a `p`-group moving `m` points:
  `|G/G′|^p ≤ p^m`, with equality iff `G` is the direct product of its transitive constituents
  and each transitive constituent on an orbit of moved points is listed.
* `KP89.kp89_fourteen_of_card_support`: the same with `m = kp`, as `|G/G′| ≤ p^k`.

## References

* [KP89] L. G. Kovács and C. E. Praeger, *Finite permutation groups with large abelian
  quotients*, Pacific J. Math. 136 (1989), no. 2, 283–292.
-/

universe u

namespace ShortestVectorLIP

namespace KP89

open Equiv MulAction Function

open scoped commutatorElement

/-- The conclusion of (14) for a permutation group `G` of degree `n = |Ω|`, in the form
`|G/G′|^p ≤ p^n`, with equality iff `G` is the direct product of its transitive constituents
and each of them is listed. -/
def KP14Conclusion (p : ℕ) {Ω : Type*} (G : Subgroup (Perm Ω)) : Prop :=
  Nat.card (Group.Abelianization G) ^ p ≤ p ^ Nat.card Ω ∧
    (Nat.card (Group.Abelianization G) ^ p = p ^ Nat.card Ω ↔
      HasPatching G ∧ ∀ x : Ω, IsListed p (constituent G x))

/-- The inductive hypothesis: (14) for all `p`-groups of degree less than `n`. -/
def KP14Below (p n : ℕ) : Prop :=
  ∀ (Ω : Type u) [Finite Ω], Nat.card Ω < n → ∀ G : Subgroup (Perm Ω), IsPGroup p G →
    KP14Conclusion p G

section Helpers

variable {p : ℕ} [hp : Fact p.Prime]

/-- The inductive hypothesis bounds `ψ`: if (14) holds in degree `|O|`, then `ψ(A) p ≤ |O|` for
every `p`-group `A ≤ Sym(O)` ("the inductive hypothesis gives that `ψ(A) ≤ l`"). -/
theorem psi_mul_le_of_below {n : ℕ} (ih : KP14Below.{u} p n) {O : Type u} [Finite O]
    (hO : Nat.card O < n) (A : Subgroup (Perm O)) (hA : IsPGroup p A) :
    psi p A * p ≤ Nat.card O := by
  obtain ⟨K, hK⟩ := exists_index_pStar_eq_pow_psi (p := p) (G := A)
  let e : K ≃* K.map A.subtype := K.equivMapOfInjective _ A.subtype_injective
  have hKp : IsPGroup p (K.map A.subtype) := (hA.to_subgroup K).of_equiv e
  have h1 := (ih O hO _ hKp).1
  have h2 : Nat.card (Group.Abelianization (K.map A.subtype)) = p ^ psi p A := by
    rw [← Nat.card_congr e.abelianizationCongr.toEquiv,
      ← index_pStar_eq_card_abelianization (hA.to_subgroup K), hK]
  rw [h2, ← pow_mul] at h1
  exact (Nat.pow_le_pow_iff_right hp.out.one_lt).mp h1

/-- `|(A × B)/(A × B)′| = |A/A′| |B/B′|`. -/
theorem card_abelianization_prod (A B : Type*) [Group A] [Group B] :
    Nat.card (Group.Abelianization (A × B)) =
      Nat.card (Group.Abelianization A) * Nat.card (Group.Abelianization B) := by
  change (commutator (A × B)).index = (commutator A).index * (commutator B).index
  rw [commutator_def, ← Subgroup.top_prod_top, Subgroup.commutator_prod_prod, Subgroup.index_prod,
    ← commutator_def, ← commutator_def]

/-- In a finite `p`-group, a subgroup `S` of order `p^b` lies in subgroups of every order `p^c`,
`b ≤ c ≤ a`, where `|G| = p^a`. -/
theorem exists_le_card_eq_pow {G : Type*} [Group G] [Finite G] {a : ℕ}
    (hG : Nat.card G = p ^ a) (S : Subgroup G) {b : ℕ} (hS : Nat.card S = p ^ b) :
    ∀ c, b ≤ c → c ≤ a → ∃ K : Subgroup G, S ≤ K ∧ Nat.card K = p ^ c := by
  intro c hbc hca
  induction c, hbc using Nat.le_induction with
  | base => exact ⟨S, le_rfl, hS⟩
  | succ c hbc ih =>
    obtain ⟨K, hSK, hK⟩ := ih (by omega)
    obtain ⟨K', hK', hKK'⟩ := Sylow.exists_subgroup_card_pow_succ
      (by rw [hG]; exact pow_dvd_pow p hca) hK
    exact ⟨K', hSK.trans hKK', hK'⟩

/-- A proper subgroup of a finite `p`-group lies in a normal subgroup of index `p` ("a maximal
subgroup ... is a normal subgroup of index `p`"). -/
theorem exists_normal_index_eq_prime {G : Type*} [Group G] [Finite G] (hG : IsPGroup p G)
    (S : Subgroup G) (hS : S ≠ ⊤) : ∃ H : Subgroup G, S ≤ H ∧ H.index = p ∧ H.Normal := by
  obtain ⟨a, ha⟩ := IsPGroup.iff_card.mp hG
  obtain ⟨b, hb⟩ := IsPGroup.iff_card.mp (hG.to_subgroup S)
  have hba : b < a := by
    have h1 : Nat.card S < Nat.card G := by
      refine lt_of_le_of_ne S.card_le_card_group fun h => hS ?_
      exact (Subgroup.card_eq_iff_eq_top S).mp h
    rw [ha, hb] at h1
    exact (Nat.pow_lt_pow_iff_right hp.out.one_lt).mp h1
  obtain ⟨H, hSH, hH⟩ := exists_le_card_eq_pow ha S hb (a - 1) (by omega) (by omega)
  have hidx : H.index = p := by
    have h1 := H.card_mul_index
    rw [hH, ha] at h1
    have h2 : p ^ (a - 1) * H.index = p ^ (a - 1) * p := by
      rw [h1, ← pow_succ, Nat.sub_add_cancel (by omega)]
    exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.out.pos _) h2
  refine ⟨H, hSH, hidx, Subgroup.normal_of_index_eq_minFac_card ?_⟩
  rw [hidx, ha, hp.out.pow_minFac (by omega)]

/-- A normal subgroup of prime index contains the commutator subgroup. -/
theorem commutator_le_of_index_eq_prime {G : Type*} [Group G] (H : Subgroup G) [H.Normal]
    (hH : H.index = p) : commutator G ≤ H := by
  have hcard : Nat.card (G ⧸ H) = p := hH
  have : IsCyclic (G ⧸ H) := isCyclic_of_prime_card hcard
  exact Subgroup.Normal.quotient_commutative_iff_commutator_le.mp IsCyclic.isMulCommutative

/-- **From (2) and (6) to (2′).** Let `τ : H → A` (onto) and `σ : H → B`, and suppose
(6) `(A ∩ H)′ = A ∩ H′`, i.e. `(ker σ)′ = ker σ ⊓ H′`. Then `A₁ = τ(ker σ)` satisfies
`[A₁, A] ≤ A₁′` (as permutation groups). -/
theorem commutator_le_of_commutator_ker {O HH B : Type*} [Group HH] [Group B]
    (A : Subgroup (Perm O)) (τ : HH →* A) (hτ : Surjective τ) (σ : HH →* B)
    (h6 : commutator σ.ker = (commutator HH).subgroupOf σ.ker) :
    ⁅σ.ker.map (A.subtype.comp τ), A⁆ ≤
      ⁅σ.ker.map (A.subtype.comp τ), σ.ker.map (A.subtype.comp τ)⁆ := by
  have e1 : (σ.ker ⊓ commutator HH).map τ = ⁅σ.ker.map τ, σ.ker.map τ⁆ := by
    rw [inf_comm, ← Subgroup.subgroupOf_map_subtype, ← h6, Subgroup.map_subtype_commutator,
      Subgroup.map_commutator]
  have h2 := commutator_map_ker_le hτ σ
  rw [e1] at h2
  have h3 := Subgroup.map_mono (f := A.subtype) h2
  rw [Subgroup.map_commutator, Subgroup.map_commutator, ← MonoidHom.range_eq_map,
    Subgroup.range_subtype, Subgroup.map_map] at h3
  exact h3

/-- **`A ∩ H` is transitive.** Let `A` be transitive on `X` and `[A₁, A] ≤ A₁′`.
If `A₁` is the direct product of its transitive constituents and each of them is listed, then
`A₁` is transitive: "As `A ∩ H` is normal in the transitive `A`, these constituents are all
conjugate in `A`: this contradicts (2′) unless `A ∩ H` is transitive." -/
theorem isPretransitive_of_commutator_le {X : Type*} [Finite X] {A A₁ : Subgroup (Perm X)}
    [IsPretransitive A X] (hcomm : ⁅A₁, A⁆ ≤ ⁅A₁, A₁⁆) (hpatch : HasPatching A₁)
    (hlist : ∀ x, IsListed p (constituent A₁ x)) : IsPretransitive A₁ X := by
  classical
  by_contra hntr
  obtain ⟨u, v, huv⟩ : ∃ u v : X, v ∉ orbit A₁ u := by
    by_contra h
    push Not at h
    exact hntr ⟨fun u v => MulAction.mem_orbit_iff.mp (h u v)⟩
  obtain ⟨⟨a, ha⟩, hav⟩ := exists_smul_eq A u v
  change a u = v at hav
  -- `A` normalizes `A₁`
  have hnorm : ∀ t ∈ A₁, a * t * a⁻¹ ∈ A₁ := by
    intro t ht
    have h1 : ⁅t⁻¹, a⁆ ∈ ⁅A₁, A₁⁆ := hcomm (Subgroup.commutator_mem_commutator (A₁.inv_mem ht) ha)
    have h2 : a * t * a⁻¹ = t * ⁅t⁻¹, a⁆ := by rw [commutatorElement_def]; group
    rw [h2]
    exact A₁.mul_mem ht (commutator_self_le A₁ h1)
  -- `a⁻¹` moves the orbit `O₁ = A₁ u` off itself
  have hdisj : ∀ y ∈ orbit A₁ u, a⁻¹ y ∉ orbit A₁ u := by
    rintro y ⟨⟨t, ht⟩, rfl⟩ ⟨⟨t', ht'⟩, hy⟩
    change t' u = a⁻¹ (t u) at hy
    apply huv
    refine ⟨⟨(a * t' * a⁻¹)⁻¹ * t, A₁.mul_mem (A₁.inv_mem (hnorm t' ht')) ht⟩, ?_⟩
    change ((a * t' * a⁻¹)⁻¹ * t) u = v
    have h1 : a⁻¹ (t u) = t' u := hy.symm
    calc ((a * t' * a⁻¹)⁻¹ * t) u = a (t'⁻¹ (a⁻¹ (t u))) := by
          rw [mul_inv_rev, mul_inv_rev, inv_inv]
          rfl
      _ = v := by rw [h1]; simp [hav]
  -- the constituent `C₁` of `A₁` on `O₁` is perfect
  have htop : commutator (constituent A₁ u) = ⊤ := by
    rw [eq_top_iff]
    intro t _
    obtain ⟨x₁, hx₁⟩ := exists_restr_eq t
    obtain ⟨x, hx⟩ := hpatch (fun y => if y ∈ orbit A₁ u then x₁ else 1) fun g y => by
      by_cases hy : y ∈ orbit A₁ u
      · rw [ite_eq_left ((isInvariant_orbit A₁ u g y).mpr hy), ite_eq_left hy]
      · rw [ite_eq_right (fun h' => hy ((isInvariant_orbit A₁ u g y).mp h')), ite_eq_right hy]
    have hxout : ∀ y ∉ orbit A₁ u, (x : Perm X) y = y := by
      intro y hy
      rw [hx, ite_eq_right hy]
      rfl
    have hxin : ∀ y ∈ orbit A₁ u, (x : Perm X) y = (x₁ : Perm X) y := by
      intro y hy
      rw [hx, ite_eq_left hy]
    have hw : ⁅(x : Perm X), a⁆ ∈ ⁅A₁, A₁⁆ :=
      hcomm (Subgroup.commutator_mem_commutator x.2 ha)
    rw [← Subgroup.map_subtype_commutator] at hw
    obtain ⟨w, hwc, hwx⟩ := hw
    have hwx' : (w : Perm X) = ⁅(x : Perm X), a⁆ := hwx
    have hρ : (restr A₁ (orbit A₁ u) (isInvariant_orbit A₁ u)).rangeRestrict w = t := by
      apply Subtype.ext
      rw [MonoidHom.coe_rangeRestrict, ← hx₁]
      refine Perm.ext fun y => Subtype.ext ?_
      rw [restr_apply, restr_apply]
      rw [hwx', commutatorElement_def, Perm.mul_apply, Perm.mul_apply, Perm.mul_apply]
      have hy1 : a⁻¹ (y : X) ∉ orbit A₁ u := hdisj y y.2
      have hy2 : (x : Perm X)⁻¹ (a⁻¹ y) = a⁻¹ y := by
        rw [Perm.inv_eq_iff_eq]
        exact (hxout _ hy1).symm
      rw [hy2]
      have hy3 : a (a⁻¹ (y : X)) = y := by simp
      rw [hy3]
      exact hxin y y.2
    have hmap := map_commutator_of_surjective
      (restr A₁ (orbit A₁ u) (isInvariant_orbit A₁ u)).rangeRestrict_surjective
    have hmem := Subgroup.mem_map_of_mem
      (restr A₁ (orbit A₁ u) (isInvariant_orbit A₁ u)).rangeRestrict hwc
    rw [hmap, hρ] at hmem
    exact hmem
  have hab : Nat.card (Group.Abelianization (constituent A₁ u)) = 1 := by
    change (commutator (constituent A₁ u)).index = 1
    rw [htop, Subgroup.index_top]
  have h1 := (hlist u).card_abelianization_pow
  rw [hab, one_pow] at h1
  have : Nonempty (orbit A₁ u) := ⟨⟨u, mem_orbit_self u⟩⟩
  have hpos : 0 < Nat.card (orbit A₁ u) := Nat.card_pos
  have := Nat.one_lt_pow hpos.ne' hp.out.one_lt
  omega

/-! ### The intransitive case -/

/-- **[KP89, (14)], intransitive case.** "Consider first the case of intransitive `G`. Let `A` be
a nontrivial transitive constituent of `G`, and `B` the restriction of `G` to the union of the
other orbits: then (1) holds." -/
theorem kp14_intransitive {n : ℕ} (ih : KP14Below.{u} p n) {Ω : Type u} [Finite Ω]
    (hn : Nat.card Ω = n) (G : Subgroup (Perm Ω)) (hG : IsPGroup p G) (x₀ y₀ : Ω)
    (hy₀ : y₀ ∉ orbit G x₀) : KP14Conclusion p G := by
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
  have hAp : IsPGroup p A := hG.of_surjective τ hτ
  have hBp : IsPGroup p B := hG.of_surjective σ hσ
  have hψA := psi_mul_le_of_below ih hOlt A hAp
  have hψB := psi_mul_le_of_below ih hRlt B hBp
  have hGab : Nat.card (Group.Abelianization G) = (pStar p G).index :=
    (index_pStar_eq_card_abelianization hG).symm
  have hbound : (pStar p G).index ≤ p ^ (psi p A + psi p B) :=
    index_pStar_le_pow_psi_add_of_surjective hσ hinj
  have hle : Nat.card (Group.Abelianization G) ^ p ≤ p ^ n := by
    rw [hGab]
    calc (pStar p G).index ^ p ≤ (p ^ (psi p A + psi p B)) ^ p := Nat.pow_le_pow_left hbound p
      _ = p ^ (psi p A * p + psi p B * p) := by rw [← pow_mul, add_mul]
      _ ≤ p ^ n := Nat.pow_le_pow_right hp.out.pos (by omega)
  refine ⟨hn ▸ hle, ⟨fun heq => ?_, fun ⟨hpatch, hlist⟩ => ?_⟩⟩
  · -- equality: `G` is the direct product of listed transitive constituents
    rw [hn, hGab] at heq
    have hsum : psi p A * p + psi p B * p = n := by
      have h1 : p ^ n ≤ p ^ (psi p A * p + psi p B * p) := by
        rw [← heq, ← add_mul, pow_mul]
        exact Nat.pow_le_pow_left hbound p
      have h2 := (Nat.pow_le_pow_iff_right hp.out.one_lt).mp h1
      omega
    have hψA' : psi p A * p = Nat.card O := by omega
    have hψB' : psi p B * p = Nat.card (Oᶜ : Set Ω) := by omega
    have hidx : (pStar p G).index = p ^ (psi p A + psi p B) := by
      refine Nat.pow_left_injective hp.out.ne_zero ?_
      simp only
      rw [heq, ← pow_mul, add_mul, hsum]
    obtain ⟨h6, h7, -, h9⟩ := subdirect_six_to_nine_of_le hσ hinj hidx.ge
    obtain ⟨-, -, -, h9'⟩ := subdirect_six_to_nine_of_le (τ := σ) (σ := τ) hτ
      (by rwa [inf_comm]) (by rw [add_comm]; exact hidx.ge)
    -- `A` is listed, by the inductive hypothesis and (9′)
    have hAab : Nat.card (Group.Abelianization A) ^ p = p ^ Nat.card O := by
      rw [← index_pStar_eq_card_abelianization hAp, h9', ← pow_mul, hψA']
    obtain ⟨-, hAlist⟩ := (ih O hOlt A hAp).2.mp hAab
    have : IsPretransitive A O := isPretransitive_restr_orbit G x₀
    have hAlisted : IsListed p A := (isListed_congr
      (isPermIso_constituent_of_pretransitive A ⟨x₀, mem_orbit_self x₀⟩)).mp (hAlist _)
    -- `B` is a direct product of listed constituents, by the inductive hypothesis and (9)
    have hBab : Nat.card (Group.Abelianization B) ^ p = p ^ Nat.card (Oᶜ : Set Ω) := by
      rw [← index_pStar_eq_card_abelianization hBp, h9, ← pow_mul, hψB']
    obtain ⟨hBpatch, hBlist⟩ := (ih _ hRlt B hBp).2.mp hBab
    -- (2), (6), (7) and (12): `A ∩ G = A`
    have hσk : IsPGroup p σ.ker := hG.to_subgroup _
    have h6' : commutator σ.ker = (commutator G).subgroupOf σ.ker := by
      rw [← pStar_eq_commutator hσk, ← pStar_eq_commutator hG]
      exact h6
    have hcomm := commutator_le_of_commutator_ker A τ hτ σ h6'
    set f := A.subtype.comp τ with hfdef
    have hfinj : Injective (f.subgroupMap σ.ker) := by
      intro x y hxy
      have h1 : f x = f y := by
        have := congrArg Subtype.val hxy
        exact this
      have h2 : τ x = τ y := A.subtype_injective h1
      exact injective_comp_ker_subtype hinj h2
    have hpsi : psi p A ≤ psi p (σ.ker.map f) :=
      le_psi_of_index_pStar (f.subgroupMap σ.ker) hfinj (by rw [h6, h7])
    have hA₁le : σ.ker.map f ≤ A := by
      rw [hfdef, ← Subgroup.map_map]
      exact Subgroup.map_subtype_le _
    have h12 := kp89_twelve hA₁le (Or.inl hAlisted) hcomm hpsi
    have htop : σ.ker.map τ = ⊤ := by
      apply Subgroup.map_injective A.subtype_injective
      rw [Subgroup.map_map, ← hfdef, h12, ← MonoidHom.range_eq_map, Subgroup.range_subtype]
    have hsurj := surjective_prod_of_map_ker_eq_top hσ htop
    refine ⟨hasPatching_of_split O hO hsurj (hasPatching_of_pretransitive A) hBpatch,
      fun x => ?_⟩
    by_cases hx : x ∈ O
    · exact (isListed_congr (isPermIso_constituent_restr_orbit G x₀ x hx)).mpr hAlisted
    · exact (isListed_congr (isPermIso_constituent_restr G Oᶜ hO.compl x hx)).mpr
        (hBlist ⟨x, hx⟩)
  · -- converse: a direct product of listed transitive constituents attains the bound
    obtain ⟨hsurj, -, hBpatch⟩ := (hasPatching_iff_split G O hO).mp hpatch
    have hAlisted : IsListed p A := (isListed_congr
      (isPermIso_constituent_restr_orbit G x₀ x₀ (mem_orbit_self x₀))).mp (hlist x₀)
    have hBlist : ∀ r : (Oᶜ : Set Ω), IsListed p (constituent B r) := fun r =>
      (isListed_congr (isPermIso_constituent_restr G Oᶜ hO.compl r r.2)).mp (hlist r)
    have hBab := (ih _ hRlt B hBp).2.mpr ⟨hBpatch, hBlist⟩
    have hAab := hAlisted.card_abelianization_pow
    have hker : (τ.prod σ).ker = ⊥ := by rw [MonoidHom.ker_prod, hinj]
    have hbij : Bijective (τ.prod σ) := ⟨(MonoidHom.ker_eq_bot_iff _).mp hker, hsurj⟩
    let e : G ≃* A × B := MulEquiv.ofBijective (τ.prod σ) hbij
    rw [Nat.card_congr e.abelianizationCongr.toEquiv, card_abelianization_prod, mul_pow, hAab,
      hBab, ← pow_add, hcard, hn]

/-! ### The general transitive case -/

theorem perm_inv_apply_self' {α : Type*} (f : Perm α) (x : α) : f⁻¹ (f x) = x :=
  Perm.inv_eq_iff_eq.mpr rfl

theorem perm_apply_inv_self' {α : Type*} (f : Perm α) (x : α) : f (f⁻¹ x) = x :=
  (eq_symm_apply f).mp rfl

/-- `L′ ≤ L ∩ G′`. -/
theorem commutator_le_subgroupOf {G : Type*} [Group G] (L : Subgroup G) :
    commutator L ≤ (commutator G).subgroupOf L := by
  intro x hx
  rw [Subgroup.mem_subgroupOf]
  have hx' : (x : G) ∈ (commutator L).map L.subtype := ⟨x, hx, rfl⟩
  rw [Subgroup.map_subtype_commutator] at hx'
  rw [commutator_def]
  exact Subgroup.commutator_mono le_top le_top hx'

/-- **The counting step in the first case.** If `H ⊴ G` has index `p` and `H ≤ L G′`, then
`|G/G′| = p |H/G′| ≤ p |L/(L ∩ G′)| ≤ p |L/L′|`. -/
theorem card_abelianization_le_of_le_sup {G : Type*} [Group G] [Finite G] (H L : Subgroup G)
    [H.Normal] (hH : H.index = p) (hHL : H ≤ L ⊔ commutator G) :
    Nat.card (Group.Abelianization G) ≤ p * Nat.card (Group.Abelianization L) := by
  have hGH : commutator G ≤ H := commutator_le_of_index_eq_prime H hH
  have h1 := Subgroup.relIndex_mul_index hGH
  have h2 : (commutator G).relIndex H ≤ (commutator G).relIndex (L ⊔ commutator G) :=
    Subgroup.relIndex_le_of_le_right hHL Subgroup.index_ne_zero_of_finite
  have h3 : (commutator G).relIndex (L ⊔ commutator G) = (commutator G).relIndex L :=
    Subgroup.relIndex_sup_right L (commutator G)
  have h4 : (commutator G).relIndex L ≤ (commutator L).index :=
    Subgroup.index_antitone (commutator_le_subgroupOf L)
  change (commutator G).index ≤ p * (commutator L).index
  rw [← h1, hH, mul_comm]
  exact Nat.mul_le_mul_left p (h2.trans (h3 ▸ h4))

/-- **`H` is the product of the conjugates of `A ∩ H`.** Let `G` be transitive, `H ⊴ G`, and let
`Δ ∋ α` be an `H`-invariant set such that every `h ∈ H` agrees on `Δ` with an element of `H`
fixing `Ωᶜ ∖ Δ` pointwise ("`H = A × B`"). Then `H ≤ L G′` for every `L ≤ G` containing the
elements of `H` that fix the complement of `Δ`: every `h ∈ H` is a product of conjugates of such
elements (one for each block `cΔ` that it moves), and each conjugate is congruent to its
conjugand modulo `G′`. -/
theorem le_sup_commutator_of_split {Ω : Type*} [Finite Ω] (G : Subgroup (Perm Ω))
    [IsPretransitive G Ω] (H : Subgroup G) [hHn : H.Normal] (Δ : Set Ω) (α : Ω) (hα : α ∈ Δ)
    (hΔ : ∀ h ∈ H, ∀ y, (h : Perm Ω) y ∈ Δ ↔ y ∈ Δ) (L : Subgroup G)
    (hL : ∀ z ∈ H, (∀ y ∉ Δ, (z : Perm Ω) y = y) → z ∈ L)
    (hsplit : ∀ h ∈ H, ∃ z ∈ H,
      (∀ δ ∈ Δ, (z : Perm Ω) δ = (h : Perm Ω) δ) ∧ ∀ y ∉ Δ, (z : Perm Ω) y = y) :
    H ≤ L ⊔ commutator G := by
  classical
  suffices key : ∀ s : ℕ, ∀ h : G, h ∈ H → Set.ncard {y | (h : Perm Ω) y ≠ y} ≤ s →
      h ∈ L ⊔ commutator G by
    intro h hh
    exact key _ h hh le_rfl
  intro s
  induction s with
  | zero =>
    intro h _ hs
    have hemp : {y | (h : Perm Ω) y ≠ y} = ∅ :=
      (Set.ncard_eq_zero (Set.toFinite _)).mp (Nat.le_zero.mp hs)
    have h1 : h = 1 := by
      refine Subtype.ext (Perm.ext fun y => ?_)
      by_contra hy
      have hy' : y ∈ {y | (h : Perm Ω) y ≠ y} := hy
      rw [hemp] at hy'
      exact hy'
    rw [h1]
    exact Subgroup.one_mem _
  | succ s ihs =>
    intro h hh hs
    by_cases hfix : ∀ y, (h : Perm Ω) y = y
    · have h1 : h = 1 := Subtype.ext (Perm.ext hfix)
      rw [h1]
      exact Subgroup.one_mem _
    push Not at hfix
    obtain ⟨x, hx⟩ := hfix
    obtain ⟨c, hc⟩ := exists_smul_eq G α x
    have hc' : (c : Perm Ω) α = x := hc
    have hk : c⁻¹ * h * c ∈ H := by
      have := hHn.conj_mem h hh c⁻¹
      rwa [inv_inv] at this
    obtain ⟨z₀, hz₀H, hz₀Δ, hz₀out⟩ := hsplit _ hk
    set z := c * z₀ * c⁻¹ with hzdef
    have hzH : z ∈ H := hHn.conj_mem z₀ hz₀H c
    have hzL : z ∈ L ⊔ commutator G := by
      have hz : z = z₀ * ⁅z₀⁻¹, c⁆ := by
        rw [hzdef, commutatorElement_def]
        group
      rw [hz]
      refine Subgroup.mul_mem _ (Subgroup.mem_sup_left (hL z₀ hz₀H hz₀out))
        (Subgroup.mem_sup_right ?_)
      rw [commutator_def]
      exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
    -- `z` agrees with `h` on the block `D = cΔ` and is trivial off `D`
    have hzD : ∀ y, (c : Perm Ω)⁻¹ y ∈ Δ → (z : Perm Ω) y = (h : Perm Ω) y := by
      intro y hy
      have h1 := hz₀Δ _ hy
      change (c : Perm Ω) ((z₀ : Perm Ω) ((c : Perm Ω)⁻¹ y)) = (h : Perm Ω) y
      rw [h1]
      change (c : Perm Ω) ((c : Perm Ω)⁻¹ ((h : Perm Ω) ((c : Perm Ω) ((c : Perm Ω)⁻¹ y)))) =
        (h : Perm Ω) y
      rw [perm_apply_inv_self', perm_apply_inv_self']
    have hzout : ∀ y, (c : Perm Ω)⁻¹ y ∉ Δ → (z : Perm Ω) y = y := by
      intro y hy
      change (c : Perm Ω) ((z₀ : Perm Ω) ((c : Perm Ω)⁻¹ y)) = y
      rw [hz₀out _ hy, perm_apply_inv_self']
    -- `h` preserves `D`
    have hhD : ∀ y, (c : Perm Ω)⁻¹ ((h : Perm Ω) y) ∈ Δ ↔ (c : Perm Ω)⁻¹ y ∈ Δ := by
      intro y
      have h1 : (c : Perm Ω)⁻¹ ((h : Perm Ω) y) =
          ((c⁻¹ * h * c : G) : Perm Ω) ((c : Perm Ω)⁻¹ y) := by
        change _ = (c : Perm Ω)⁻¹ ((h : Perm Ω) ((c : Perm Ω) ((c : Perm Ω)⁻¹ y)))
        rw [perm_apply_inv_self']
      rw [h1]
      exact hΔ _ hk _
    set h' := z⁻¹ * h with hh'def
    have hh' : h' ∈ H := H.mul_mem (H.inv_mem hzH) hh
    have hsupp : {y | (h' : Perm Ω) y ≠ y} ⊆ {y | (h : Perm Ω) y ≠ y} \ {x} := by
      intro y hy
      change (z : Perm Ω)⁻¹ ((h : Perm Ω) y) ≠ y at hy
      by_cases hyD : (c : Perm Ω)⁻¹ y ∈ Δ
      · exfalso
        apply hy
        rw [← hzD y hyD, perm_inv_apply_self']
      · have h1 : (z : Perm Ω) ((h : Perm Ω) y) = (h : Perm Ω) y :=
          hzout _ (fun h2 => hyD ((hhD y).mp h2))
        have h2 : (z : Perm Ω)⁻¹ ((h : Perm Ω) y) = (h : Perm Ω) y := by
          rw [Perm.inv_eq_iff_eq]
          exact h1.symm
        rw [h2] at hy
        refine ⟨hy, ?_⟩
        rintro rfl
        apply hyD
        rw [← hc', perm_inv_apply_self']
        exact hα
    have hcard : Set.ncard {y | (h' : Perm Ω) y ≠ y} ≤ s := by
      have h1 := Set.ncard_le_ncard hsupp (Set.toFinite _)
      rw [Set.ncard_sdiff_singleton_of_mem (show x ∈ {y | (h : Perm Ω) y ≠ y} from hx)] at h1
      omega
    have hrec := ihs h' hh' hcard
    have hh_eq : h = z * h' := by rw [hh'def, mul_inv_cancel_left]
    rw [hh_eq]
    exact Subgroup.mul_mem _ hzL hrec

/-- **[KP89, (14)], transitive case, `k > p` and `kp > 8`.** A transitive `p`-group of degree
`n = p^m` with `m ≥ 3` and `(p, m) ≠ (2, 3)` has `|G/G′|^p < p^n`: "Let `H` be a maximal subgroup
of `G` containing a point stabilizer ... Consider the case `|(A ∩ H)/(A ∩ H′)| ≥ p^m` ... In the
remaining case, that is, when `|(A ∩ H)/(A ∩ H′)| < p^m` ... This contradiction completes the
inductive step." -/
theorem kp14_transitive_large {n : ℕ} (ih : KP14Below.{u} p n) {Ω : Type u} [Finite Ω]
    (hn : Nat.card Ω = n) (G : Subgroup (Perm Ω)) (hG : IsPGroup p G) [IsPretransitive G Ω]
    {m : ℕ} (hm : n = p ^ m) (hm3 : 3 ≤ m) (h8 : ¬ (p = 2 ∧ m = 3)) :
    Nat.card (Group.Abelianization G) ^ p < p ^ n := by
  classical
  by_contra hcon
  push Not at hcon
  have hp2 := hp.out.two_le
  -- `k = n/p` and `mm = k/p` (KP89's `k = mp`)
  set k := p ^ (m - 1) with hkdef
  set mm := p ^ (m - 2) with hmmdef
  have hk : k = mm * p := by
    rw [hkdef, hmmdef, ← pow_succ]
    congr 1
    omega
  have hnk : n = k * p := by
    rw [hm, hkdef, ← pow_succ]
    congr 1
    omega
  have hmm2 : p ≤ mm := by
    rw [hmmdef]
    exact Nat.le_self_pow (by omega) p
  have hGab : p ^ k ≤ Nat.card (Group.Abelianization G) := by
    rw [hnk, pow_mul] at hcon
    exact (Nat.pow_le_pow_iff_left hp.out.ne_zero).mp hcon
  have hkpos : 0 < k := pow_pos hp.out.pos _
  have hkn : k < n := by
    rw [hnk]
    exact (Nat.lt_mul_iff_one_lt_right hkpos).mpr hp.out.one_lt
  -- a point stabilizer and a maximal subgroup `H ⊇ G_α`
  obtain ⟨α⟩ : Nonempty Ω := (Nat.card_pos_iff.mp (by omega)).1
  have hSidx : (stabilizer G α).index = n := by rw [index_stabilizer_of_transitive, hn]
  have hSne : stabilizer G α ≠ ⊤ := by
    intro h
    rw [h, Subgroup.index_top] at hSidx
    omega
  obtain ⟨H, hSH, hHidx, hHn⟩ := exists_normal_index_eq_prime hG (stabilizer G α) hSne
  have hstabH : ∀ ω : Ω, stabilizer G ω ≤ H := by
    intro ω
    obtain ⟨t, rfl⟩ := exists_smul_eq G α ω
    rw [stabilizer_smul_eq_stabilizer_map_conj]
    rintro _ ⟨s, hs, rfl⟩
    exact hHn.conj_mem s (hSH hs) t
  -- `H` as a permutation group
  set HH : Subgroup (Perm Ω) := H.map G.subtype with hHHdef
  have hHHG : HH ≤ G := Subgroup.map_subtype_le H
  let eH : H ≃* HH := H.equivMapOfInjective _ G.subtype_injective
  have hHHp : IsPGroup p HH := (hG.to_subgroup H).of_equiv eH
  have hmemHH : ∀ h : G, (h : Perm Ω) ∈ HH ↔ h ∈ H := fun h =>
    Subgroup.mem_map_iff_mem G.subtype_injective
  have horbeq : ∀ ω : Ω, orbit HH ω = orbit H ω := by
    intro ω
    ext x
    constructor
    · rintro ⟨⟨σ', hσ'⟩, rfl⟩
      obtain ⟨h, hh, rfl⟩ := Subgroup.mem_map.mp hσ'
      exact ⟨⟨h, hh⟩, rfl⟩
    · rintro ⟨h, rfl⟩
      exact ⟨⟨((h : G) : Perm Ω), Subgroup.mem_map_of_mem _ h.2⟩, rfl⟩
  -- the `H`-orbits have length `k`
  have horbcard : ∀ ω : Ω, Nat.card (orbit HH ω) = k := by
    intro ω
    rw [horbeq]
    have hstab : stabilizer H ω = (stabilizer G ω).subgroupOf H := by
      ext
      rfl
    have h1 := (stabilizer H ω).card_mul_index
    rw [index_stabilizer, ← Nat.card_coe_set_eq, hstab,
      Nat.card_congr (Subgroup.subgroupOfEquivOfLe (hstabH ω)).toEquiv] at h1
    have h2 := (stabilizer G ω).card_mul_index
    rw [index_stabilizer_of_transitive, hn] at h2
    have h3 := H.card_mul_index
    rw [hHidx] at h3
    have hSpos : 0 < Nat.card (stabilizer G ω) := Nat.card_pos
    have h4 : Nat.card (stabilizer G ω) * (Nat.card (orbit H ω) * p) =
        Nat.card (stabilizer G ω) * (k * p) := by
      rw [← mul_assoc, h1, h3, ← h2, hnk]
    exact Nat.eq_of_mul_eq_mul_right hp.out.pos (Nat.eq_of_mul_eq_mul_left hSpos h4)
  -- the block `Δ` of `α`, the constituents `A` (on `Δ`) and `B` (on `Δᶜ`)
  set Δ := orbit HH α with hΔdef
  have hΔinv : IsInvariant HH Δ := isInvariant_orbit HH α
  have hΔcard : Nat.card Δ = k := horbcard α
  have hΔccard : Nat.card (Δᶜ : Set Ω) = n - k := by
    have h1 := Set.ncard_add_ncard_compl Δ
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq, hΔcard, hn] at h1
    omega
  set A := (restr HH Δ hΔinv).range with hAdef
  set B := (restr HH Δᶜ hΔinv.compl).range with hBdef
  set τ := (restr HH Δ hΔinv).rangeRestrict with hτdef
  set σ := (restr HH Δᶜ hΔinv.compl).rangeRestrict with hσdef
  have hτ : Surjective τ := MonoidHom.rangeRestrict_surjective _
  have hσ : Surjective σ := MonoidHom.rangeRestrict_surjective _
  have hinj : τ.ker ⊓ σ.ker = ⊥ := restr_ker_inf_ker HH Δ hΔinv
  have hAp : IsPGroup p A := hHHp.of_surjective τ hτ
  have hBp : IsPGroup p B := hHHp.of_surjective σ hσ
  have : IsPretransitive A Δ := isPretransitive_restr_orbit HH α
  have hψA : psi p A * p ≤ k := hΔcard ▸ psi_mul_le_of_below ih (hΔcard ▸ hkn) A hAp
  have hψA' : psi p A ≤ mm := by
    rw [hk] at hψA
    exact Nat.le_of_mul_le_mul_right hψA hp.out.pos
  have hGH : commutator G ≤ H := commutator_le_of_index_eq_prime H hHidx
  have hcardG : Nat.card H * p = Nat.card G := by rw [← hHidx]; exact H.card_mul_index
  have hcardHH : Nat.card HH = Nat.card H := (Nat.card_congr eH.toEquiv).symm
  obtain ⟨g, hgH⟩ : ∃ g : G, g ∉ H := by
    by_contra hall
    push Not at hall
    have htop : H = ⊤ := eq_top_iff.mpr fun x _ => hall x
    rw [htop, Subgroup.index_top] at hHidx
    exact hp.out.one_lt.ne hHidx
  -- `g⁻¹` moves `Δ` off itself
  have hgΔ : ∀ δ ∈ Δ, (g : Perm Ω)⁻¹ δ ∉ Δ := by
    rintro δ ⟨⟨h₁, hh₁⟩, rfl⟩ ⟨⟨h₂, hh₂⟩, he⟩
    obtain ⟨h₁', hh₁', rfl⟩ := Subgroup.mem_map.mp hh₁
    obtain ⟨h₂', hh₂', rfl⟩ := Subgroup.mem_map.mp hh₂
    change (h₂' : Perm Ω) α = (g : Perm Ω)⁻¹ ((h₁' : Perm Ω) α) at he
    have hst : h₁'⁻¹ * g * h₂' ∈ stabilizer G α := by
      rw [mem_stabilizer_iff]
      change (h₁' : Perm Ω)⁻¹ ((g : Perm Ω) ((h₂' : Perm Ω) α)) = α
      rw [he, perm_apply_inv_self', perm_inv_apply_self']
    have hgH' : g = h₁' * (h₁'⁻¹ * g * h₂') * h₂'⁻¹ := by group
    exact hgH (hgH' ▸ H.mul_mem (H.mul_mem hh₁' (hSH hst)) (H.inv_mem hh₂'))
  have hσk : IsPGroup p σ.ker := hHHp.to_subgroup _
  have hpStarHH : pStar p HH = commutator HH := pStar_eq_commutator hHHp
  by_cases hI : p ^ mm ≤ ((commutator HH).subgroupOf σ.ker).index
  · -- **Case `|(A ∩ H)/(A ∩ H′)| ≥ p^m`**
    have hX1 : ((commutator HH).subgroupOf σ.ker).index ≤ (pStar p σ.ker).index := by
      rw [← hpStarHH]
      exact Subgroup.index_antitone (pStar_le_subgroupOf σ.ker)
    have hX2 : (pStar p σ.ker).index ≤ p ^ mm :=
      (index_pStar_le_pow_psi _ (injective_comp_ker_subtype hinj)).trans
        (Nat.pow_le_pow_right hp.out.pos hψA')
    have hX : (pStar p σ.ker).index = p ^ mm := le_antisymm hX2 (hI.trans hX1)
    have h6 : commutator σ.ker = (commutator HH).subgroupOf σ.ker := by
      rw [← pStar_eq_commutator hσk]
      refine eq_of_le_of_index_le ?_ Subgroup.index_ne_zero_of_finite (by rw [hX]; exact hI)
      rw [← hpStarHH]
      exact pStar_le_subgroupOf σ.ker
    set f := A.subtype.comp τ with hfdef
    have hfinj : Injective (f.subgroupMap σ.ker) := by
      intro x y hxy
      have h1 : f x = f y := by
        have := congrArg Subtype.val hxy
        exact this
      exact injective_comp_ker_subtype hinj (A.subtype_injective h1)
    let eK : σ.ker ≃* σ.ker.map f :=
      MulEquiv.ofBijective (f.subgroupMap σ.ker) ⟨hfinj, f.subgroupMap_surjective σ.ker⟩
    have hA₁p : IsPGroup p (σ.ker.map f) := hσk.of_equiv eK
    have hA₁ab : Nat.card (Group.Abelianization (σ.ker.map f)) = p ^ mm := by
      rw [← Nat.card_congr eK.abelianizationCongr.toEquiv, ← index_pStar_eq_card_abelianization hσk,
        hX]
    have hA₁le : σ.ker.map f ≤ A := by
      rw [hfdef, ← Subgroup.map_map]
      exact Subgroup.map_subtype_le _
    have hA₁eq : Nat.card (Group.Abelianization (σ.ker.map f)) ^ p = p ^ Nat.card Δ := by
      rw [hA₁ab, ← pow_mul, hΔcard, hk]
    obtain ⟨hA₁patch, hA₁list⟩ := (ih Δ (hΔcard ▸ hkn) _ hA₁p).2.mp hA₁eq
    -- (2′), and `A ∩ H` is transitive
    have hcomm := commutator_le_of_commutator_ker A τ hτ σ h6
    have hA₁tr : IsPretransitive (σ.ker.map f) Δ :=
      isPretransitive_of_commutator_le hcomm hA₁patch hA₁list
    have hA₁listed : IsListed p (σ.ker.map f) := (isListed_congr
      (isPermIso_constituent_of_pretransitive _ ⟨α, mem_orbit_self α⟩)).mp (hA₁list _)
    -- (12): `A ∩ H = A`, so `H = A × B` by (3)
    have hpsi : psi p A ≤ psi p (σ.ker.map f) := hψA'.trans
      (le_psi_of_index_pStar (MonoidHom.id _) injective_id
        (by rw [index_pStar_eq_card_abelianization hA₁p, hA₁ab]))
    have h12 := kp89_twelve hA₁le (Or.inr hA₁listed) hcomm hpsi
    have htop : σ.ker.map τ = ⊤ := by
      apply Subgroup.map_injective A.subtype_injective
      rw [Subgroup.map_map, ← hfdef, h12, ← MonoidHom.range_eq_map, Subgroup.range_subtype]
    have hsurj := surjective_prod_of_map_ker_eq_top hσ htop
    -- `H` is the product of the conjugates of `A`, so `H/G′ = AG′/G′`
    let ι : HH →* G := Subgroup.inclusion hHHG
    have hι : Injective ι := Subgroup.inclusion_injective hHHG
    have hLsup : H ≤ σ.ker.map ι ⊔ commutator G := by
      refine le_sup_commutator_of_split G H Δ α (mem_orbit_self α) ?_ _ ?_ ?_
      · intro h hh y
        exact hΔinv ⟨(h : Perm Ω), (hmemHH h).mpr hh⟩ y
      · intro z hz hzout
        refine ⟨⟨(z : Perm Ω), (hmemHH z).mpr hz⟩, ?_, rfl⟩
        rw [SetLike.mem_coe, MonoidHom.mem_ker]
        apply Subtype.ext
        refine Perm.ext fun y => Subtype.ext ?_
        exact hzout y y.2
      · intro h hh
        obtain ⟨x, hx⟩ := hsurj (τ ⟨(h : Perm Ω), (hmemHH h).mpr hh⟩, 1)
        rw [MonoidHom.prod_apply, Prod.ext_iff] at hx
        refine ⟨ι x, (hmemHH (ι x)).mp x.2, fun δ hδ => ?_, fun y hy => ?_⟩
        · have h1 := congrArg (fun u : A => (((u : Perm Δ) ⟨δ, hδ⟩ : Δ) : Ω)) hx.1
          exact h1
        · have h1 := congrArg (fun u : B => (((u : Perm (Δᶜ : Set Ω)) ⟨y, hy⟩ :
            (Δᶜ : Set Ω)) : Ω)) hx.2
          exact h1
    have hLab : Nat.card (Group.Abelianization (σ.ker.map ι)) = p ^ mm := by
      rw [← Nat.card_congr (σ.ker.equivMapOfInjective ι hι).abelianizationCongr.toEquiv,
        ← index_pStar_eq_card_abelianization hσk, hX]
    have hC := card_abelianization_le_of_le_sup H _ hHidx hLsup
    rw [hLab] at hC
    have h1 : p ^ k ≤ p ^ (mm + 1) := hGab.trans (by rw [pow_succ, mul_comm]; exact hC)
    have h2 := (Nat.pow_le_pow_iff_right hp.out.one_lt).mp h1
    rw [hk] at h2
    nlinarith
  · -- **Case `|(A ∩ H)/(A ∩ H′)| < p^m`**
    push Not at hI
    obtain ⟨j, hj⟩ := hσk.index ((commutator HH).subgroupOf σ.ker)
    have hj' : j + 1 ≤ mm := by
      rw [hj] at hI
      exact (Nat.pow_lt_pow_iff_right hp.out.one_lt).mp hI
    -- `|H/H′| ≥ |H/G′| ≥ p^{k-1}`
    have hHHab : p ^ k ≤ p * Nat.card (Group.Abelianization HH) := by
      have h1 := Subgroup.relIndex_mul_index hGH
      have h2 : (commutator G).relIndex H ≤ (commutator H).index :=
        Subgroup.index_antitone (commutator_le_subgroupOf H)
      have h3 : Nat.card (Group.Abelianization H) = Nat.card (Group.Abelianization HH) :=
        Nat.card_congr eH.abelianizationCongr.toEquiv
      calc p ^ k ≤ Nat.card (Group.Abelianization G) := hGab
        _ = (commutator G).relIndex H * p := by rw [← hHidx, h1]; rfl
        _ ≤ (commutator H).index * p := Nat.mul_le_mul_right p h2
        _ = p * Nat.card (Group.Abelianization HH) := by rw [mul_comm, ← h3]; rfl
    -- Figure 1 for `H`: `|H/H′| = |(A ∩ H)/(A ∩ H′)| |B/(AH′ ∩ B)|`
    have hfig := index_pStar_eq_mul p hσ
    rw [hpStarHH] at hfig
    have hBY : ((commutator HH).map σ).index ≤ (pStar p B).index := by
      have := Subgroup.index_antitone (pStar_le_map (p := p) hσ)
      rwa [hpStarHH] at this
    obtain ⟨b, hb⟩ := exists_index_pStar_eq (p := p) (G := B)
    have hkb : k ≤ mm + b := by
      have h1 : p ^ k ≤ p ^ (mm + b) := by
        calc p ^ k ≤ p * Nat.card (Group.Abelianization HH) := hHHab
          _ = p * (((commutator HH).subgroupOf σ.ker).index * ((commutator HH).map σ).index) := by
              rw [← hfig]
              rfl
          _ ≤ p * (p ^ j * p ^ b) := by
              rw [hj]
              exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (hb ▸ hBY))
          _ = p ^ (j + 1 + b) := by ring
          _ ≤ p ^ (mm + b) := Nat.pow_le_pow_right hp.out.pos (by omega)
      exact (Nat.pow_le_pow_iff_right hp.out.one_lt).mp h1
    -- so `|B/B′|^p = p^{|Δᶜ|}`, and the inductive hypothesis applies to `B`
    have hRlt : Nat.card (Δᶜ : Set Ω) < n := by omega
    have hBeq : Nat.card (Group.Abelianization B) ^ p = p ^ Nat.card (Δᶜ : Set Ω) := by
      have hle := (ih _ hRlt B hBp).1
      rw [← index_pStar_eq_card_abelianization hBp, hb, ← pow_mul, hΔccard] at hle ⊢
      have h3 := (Nat.pow_le_pow_iff_right hp.out.one_lt).mp hle
      have h4 : (k - mm) * p = n - k := by
        rw [Nat.sub_mul, ← hk, ← hnk]
      have h5 : (k - mm) * p ≤ b * p := Nat.mul_le_mul_right p (by omega)
      congr 1
      omega
    obtain ⟨-, hBlist⟩ := (ih _ hRlt B hBp).2.mp hBeq
    -- a constituent of `B` is a listed group of degree `k`
    obtain ⟨r, hr⟩ : ∃ r : Ω, r ∉ Δ := by
      have : Nonempty (Δᶜ : Set Ω) := (Nat.card_pos_iff.mp (by omega)).1
      obtain ⟨⟨r, hr⟩⟩ := this
      exact ⟨r, hr⟩
    have hrlist := hBlist ⟨r, hr⟩
    have hriso := isPermIso_constituent_restr HH Δᶜ hΔinv.compl r hr
    have hrdeg : Nat.card (orbit B (⟨r, hr⟩ : (Δᶜ : Set Ω))) = k := by
      rw [← hriso.card_eq_card]
      exact horbcard r
    have hkp : p < k := by
      rw [hkdef]
      calc p = p ^ 1 := (pow_one p).symm
        _ < p ^ (m - 1) := Nat.pow_lt_pow_right hp.out.one_lt (by omega)
    rcases hrlist.card_degree with hdeg | ⟨hp2', hdeg⟩
    · rw [hrdeg] at hdeg
      omega
    subst hp2'
    rw [hrdeg] at hdeg
    have hm4 : m = 4 := by
      rcases hdeg with hdeg | hdeg
      · exfalso
        apply h8
        refine ⟨rfl, ?_⟩
        have : 2 ^ (m - 1) = 2 ^ 2 := hdeg
        have := Nat.pow_right_injective (le_refl 2) this
        omega
      · have : 2 ^ (m - 1) = 2 ^ 3 := hdeg
        have := Nat.pow_right_injective (le_refl 2) this
        omega
    subst hm4
    have hk8 : k = 8 := by rw [hkdef]; rfl
    have hn16 : n = 16 := by rw [hm]; rfl
    -- `B` is transitive on `Δᶜ`, so it is `D₈ ∘ D₈`, of order 32
    have horbr : orbit HH r = Δᶜ := by
      apply Set.eq_of_subset_of_ncard_le
      · rintro y ⟨h, rfl⟩ hy
        exact hr ((hΔinv h r).mp hy)
      · rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq, hΔccard, horbcard r]
        omega
      · exact Set.toFinite _
    have hBtr : IsPretransitive B (Δᶜ : Set Ω) := by
      refine ⟨fun y z => ?_⟩
      have hy : (y : Ω) ∈ orbit HH r := by rw [horbr]; exact y.2
      have hz : (z : Ω) ∈ orbit HH r := by rw [horbr]; exact z.2
      obtain ⟨h₁, hh₁⟩ := hy
      obtain ⟨h₂, hh₂⟩ := hz
      refine ⟨σ (h₂ * h₁⁻¹), Subtype.ext ?_⟩
      change (((h₂ * h₁⁻¹ : HH) : Perm Ω)) y = z
      rw [← hh₁, ← hh₂]
      change ((h₂ * h₁⁻¹ : HH) : Perm Ω) ((h₁ : Perm Ω) r) = (h₂ : Perm Ω) r
      rw [Subgroup.coe_mul, Subgroup.coe_inv, Perm.mul_apply, perm_inv_apply_self']
    have hBlisted : IsListed 2 B :=
      (isListed_congr (isPermIso_constituent_of_pretransitive B ⟨r, hr⟩)).mp hrlist
    have hBcard : Nat.card B = 32 :=
      hBlisted.card_of_degree_eight (by rw [hΔccard, hn16, hk8])
    -- `x ↦ [x, g]` embeds `A ∩ H` into `G′`
    let ι : HH →* G := Subgroup.inclusion hHHG
    have hout : ∀ w : σ.ker, ∀ y ∉ Δ, ((w : HH) : Perm Ω) y = y := by
      intro w y hy
      have h1 := congrArg (fun u : B => (((u : Perm (Δᶜ : Set Ω)) ⟨y, hy⟩ :
        (Δᶜ : Set Ω)) : Ω)) (MonoidHom.mem_ker.mp w.2)
      exact h1
    have hkey : ∀ w : σ.ker, ∀ δ ∈ Δ,
        ⁅((w : HH) : Perm Ω), (g : Perm Ω)⁆ δ = ((w : HH) : Perm Ω) δ := by
      intro w δ hδ
      rw [commutatorElement_def, Perm.mul_apply, Perm.mul_apply, Perm.mul_apply]
      have h2 : ((w : HH) : Perm Ω)⁻¹ ((g : Perm Ω)⁻¹ δ) = (g : Perm Ω)⁻¹ δ := by
        rw [Perm.inv_eq_iff_eq]
        exact (hout w _ (hgΔ δ hδ)).symm
      rw [h2, perm_apply_inv_self']
    have hcommG : ∀ w : σ.ker, ⁅ι w, g⁆ ∈ commutator G := fun w => by
      rw [commutator_def]
      exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
    have hinjc : Injective (fun w : σ.ker => (⟨⁅ι w, g⁆, hcommG w⟩ : commutator G)) := by
      intro x y hxy
      have hxy' : ⁅((x : HH) : Perm Ω), (g : Perm Ω)⁆ = ⁅((y : HH) : Perm Ω), (g : Perm Ω)⁆ := by
        have := congrArg (fun w : commutator G => ((w : G) : Perm Ω)) hxy
        exact this
      apply Subtype.ext
      apply Subtype.ext
      refine Perm.ext fun z => ?_
      by_cases hz : z ∈ Δ
      · rw [← hkey x z hz, ← hkey y z hz, hxy']
      · rw [hout x z hz, hout y z hz]
    have hkerG : Nat.card σ.ker ≤ Nat.card (commutator G) :=
      Nat.card_le_card_of_injective _ hinjc
    have hσcard : Nat.card σ.ker * Nat.card B = Nat.card HH := by
      rw [← Subgroup.card_mul_index σ.ker, Subgroup.index_ker,
        MonoidHom.range_eq_top_of_surjective _ hσ, Subgroup.card_top]
    have hfinal : Nat.card (Group.Abelianization G) ≤ 64 := by
      have hpos : 0 < Nat.card (commutator G) := Nat.card_pos
      refine Nat.le_of_mul_le_mul_left ?_ hpos
      calc Nat.card (commutator G) * Nat.card (Group.Abelianization G)
          = Nat.card G := (commutator G).card_mul_index
        _ = Nat.card H * 2 := hcardG.symm
        _ = Nat.card σ.ker * Nat.card B * 2 := by rw [hσcard, hcardHH]
        _ = Nat.card σ.ker * 64 := by rw [hBcard]; ring
        _ ≤ Nat.card (commutator G) * 64 := Nat.mul_le_mul_right _ hkerG
    have h256 : 2 ^ 8 ≤ 64 := (hk8 ▸ hGab).trans hfinal
    norm_num at h256

/-! ### The transitive case -/

/-- **[KP89, (14)], transitive case.** "Suppose next that `G` is transitive. For this case (10)
and (11) provide a more generous initial step: so we now assume not just `k > 1` but `k > p` and
`kp > 8`." -/
theorem kp14_transitive {n : ℕ} (ih : KP14Below.{u} p n) {Ω : Type u} [Finite Ω]
    (hn : Nat.card Ω = n) (G : Subgroup (Perm Ω)) (hG : IsPGroup p G) [IsPretransitive G Ω] :
    KP14Conclusion p G := by
  classical
  have hpatch := hasPatching_of_pretransitive G
  by_cases hΩ : IsEmpty Ω
  · have hn0 : Nat.card Ω = 0 := Nat.card_of_isEmpty
    have hG1 : Nat.card (Group.Abelianization G) = 1 := by
      have hperm : Nat.card (Perm Ω) = 1 := by rw [Nat.card_perm, hn0]; rfl
      have h1 : Nat.card G = 1 := by
        have := Subgroup.card_subgroup_dvd_card G
        rw [hperm] at this
        exact Nat.dvd_one.mp this
      have h2 : Nat.card (Group.Abelianization G) ∣ Nat.card G :=
        (commutator G).index_dvd_card
      rw [h1] at h2
      exact Nat.dvd_one.mp h2
    refine ⟨by rw [hG1, hn0, one_pow, pow_zero], ⟨fun _ => ⟨hpatch, fun x => isEmptyElim x⟩,
      fun _ => by rw [hG1, hn0, one_pow, pow_zero]⟩⟩
  rw [not_isEmpty_iff] at hΩ
  obtain ⟨α⟩ := hΩ
  have : Nonempty Ω := ⟨α⟩
  have hlistiff : (∀ x : Ω, IsListed p (constituent G x)) ↔ IsListed p G :=
    ⟨fun h => (isListed_congr (isPermIso_constituent_of_pretransitive G α)).mp (h α),
      fun h x => (isListed_congr (isPermIso_constituent_of_pretransitive G x)).mpr h⟩
  suffices key : Nat.card (Group.Abelianization G) ^ p ≤ p ^ Nat.card Ω ∧
      (Nat.card (Group.Abelianization G) ^ p = p ^ Nat.card Ω ↔ IsListed p G) by
    refine ⟨key.1, ?_⟩
    rw [key.2, hlistiff]
    exact ⟨fun h => ⟨hpatch, h⟩, fun h => h.2⟩
  -- the degree is a power of `p`
  obtain ⟨m, hm⟩ : ∃ m, Nat.card Ω = p ^ m := by
    have h1 : Nat.card Ω ∣ Nat.card G := card_dvd_card_of_pretransitive G
    obtain ⟨a, ha⟩ := IsPGroup.iff_card.mp hG
    rw [ha] at h1
    obtain ⟨m, -, hm⟩ := (Nat.dvd_prime_pow hp.out).mp h1
    exact ⟨m, hm⟩
  have hp2 := hp.out.two_le
  have hlistdeg : IsListed p G → Nat.card Ω = p ∨ (p = 2 ∧ (Nat.card Ω = 4 ∨ Nat.card Ω = 8)) :=
    fun h => h.card_degree
  rcases (show m = 0 ∨ m = 1 ∨ m = 2 ∨ (p = 2 ∧ m = 3) ∨ (3 ≤ m ∧ ¬ (p = 2 ∧ m = 3)) by omega)
    with hm0 | hm1 | hm2 | ⟨rfl, rfl⟩ | ⟨hm3, h8⟩
  · -- degree 1
    subst hm0
    have hG1 : Nat.card (Group.Abelianization G) = 1 := by
      have hperm : Nat.card (Perm Ω) = 1 := by rw [Nat.card_perm, hm]; rfl
      have h1 : Nat.card G = 1 := by
        have := Subgroup.card_subgroup_dvd_card G
        rw [hperm] at this
        exact Nat.dvd_one.mp this
      have h2 : Nat.card (Group.Abelianization G) ∣ Nat.card G :=
        (commutator G).index_dvd_card
      rw [h1] at h2
      exact Nat.dvd_one.mp h2
    rw [hG1, hm, one_pow, pow_zero, pow_one]
    refine ⟨hp.out.one_lt.le, ⟨fun h => absurd h.symm hp.out.one_lt.ne', fun h => ?_⟩⟩
    exfalso
    rcases hlistdeg h with h' | ⟨-, h' | h'⟩ <;> rw [hm, pow_zero] at h' <;> omega
  · -- degree `p`: `G = C_p`
    subst hm1
    rw [pow_one] at hm
    have hl : IsListed p G := isListed_of_card_eq_prime G hG hm
    exact ⟨hl.card_abelianization_pow.le, ⟨fun _ => hl, fun h => h.card_abelianization_pow⟩⟩
  · -- degree `p²`: (10)
    subst hm2
    obtain ⟨h10, h10eq⟩ := kp89_ten G hG hm
    have hbound : Nat.card (Group.Abelianization G) ^ p ≤ p ^ Nat.card Ω := by
      rw [hm, sq, pow_mul]
      exact Nat.pow_le_pow_left h10 p
    refine ⟨hbound, ⟨fun heq => ?_, fun h => h.card_abelianization_pow⟩⟩
    have heq' : Nat.card (Group.Abelianization G) = p ^ p := by
      refine Nat.pow_left_injective hp.out.ne_zero ?_
      simp only
      rw [heq, hm, sq, pow_mul]
    obtain ⟨rfl, h4 | h4 | h4⟩ := h10eq heq'
    · exact Or.inr ⟨rfl, Or.inl h4⟩
    · exact Or.inr ⟨rfl, Or.inr (Or.inl h4)⟩
    · exact Or.inr ⟨rfl, Or.inr (Or.inr (Or.inl h4))⟩
  · -- `p = 2`, degree 8: (11)
    have h8 : Nat.card Ω = 8 := by rw [hm]; rfl
    have h11 : 16 ≤ Nat.card (Group.Abelianization G) → IsListed 2 G := by
      intro h16
      have : Fintype Ω := Fintype.ofFinite Ω
      obtain ⟨e, he⟩ := transitive_deg8_eq_translationGroup
        (by rw [← Nat.card_eq_fintype_card, h8]) G hG inferInstance h16
      exact Or.inr ⟨rfl, Or.inr (Or.inr (Or.inr ⟨e, he⟩))⟩
    have hbound : Nat.card (Group.Abelianization G) ^ 2 ≤ 2 ^ Nat.card Ω := by
      by_cases h16 : 16 ≤ Nat.card (Group.Abelianization G)
      · exact (h11 h16).card_abelianization_pow.le
      · rw [h8]
        push Not at h16
        calc Nat.card (Group.Abelianization G) ^ 2 ≤ 15 ^ 2 :=
              Nat.pow_le_pow_left (by omega) 2
          _ ≤ 2 ^ 8 := by norm_num
    refine ⟨hbound, ⟨fun heq => h11 ?_, fun h => h.card_abelianization_pow⟩⟩
    rw [h8] at heq
    have h16 : Nat.card (Group.Abelianization G) = 16 :=
      Nat.pow_left_injective (n := 2) (by norm_num) (by simp only; rw [heq]; norm_num)
    omega
  · -- the general case: the bound is strict
    have hlt := kp14_transitive_large ih hn G hG (hn ▸ hm) hm3 h8
    rw [← hn] at hlt
    refine ⟨hlt.le, ⟨fun h => absurd h hlt.ne, fun h => ?_⟩⟩
    exfalso
    have hpm : p < p ^ m := by
      calc p = p ^ 1 := (pow_one p).symm
        _ < p ^ m := Nat.pow_lt_pow_right hp.out.one_lt (by omega)
    rcases hlistdeg h with h' | ⟨rfl, h' | h'⟩
    · omega
    · rw [hm] at h'
      have : (2 : ℕ) ^ m = 2 ^ 2 := h'
      have := Nat.pow_right_injective (le_refl 2) this
      omega
    · rw [hm] at h'
      have : (2 : ℕ) ^ m = 2 ^ 3 := h'
      have := Nat.pow_right_injective (le_refl 2) this
      omega

/-! ### The theorem -/

/-- **[KP89, (14)], degree form.** For a `p`-group `G ≤ Sym(Ω)` of degree `n = |Ω|`:
`|G/G′|^p ≤ p^n` (that is, `|G/G′| ≤ p^k` when `n = kp`), with equality iff `G` is the direct
product of its transitive constituents and each of them is one of the groups listed in (i) and
(ii) of the Theorem. -/
theorem kp89_fourteen_degree {Ω : Type u} [Finite Ω] (G : Subgroup (Perm Ω)) (hG : IsPGroup p G) :
    Nat.card (Group.Abelianization G) ^ p ≤ p ^ Nat.card Ω ∧
      (Nat.card (Group.Abelianization G) ^ p = p ^ Nat.card Ω ↔
        IsDirectProductOfConstituents G ∧ ∀ x : Ω, IsListed p (constituent G x)) := by
  suffices h : ∀ n, KP14Below.{u} p n by
    have := h (Nat.card Ω + 1) Ω (Nat.lt_succ_self _) G hG
    rwa [KP14Conclusion, ← isDirectProductOfConstituents_iff_hasPatching] at this
  intro n
  induction n with
  | zero => intro Ω _ h; omega
  | succ n ih =>
    intro Ω _ hΩ G hG
    have ih' : KP14Below.{u} p (Nat.card Ω) := fun Ω' _ h => ih Ω' (by omega)
    by_cases htr : IsPretransitive G Ω
    · exact kp14_transitive ih' rfl G hG
    · obtain ⟨x₀, y₀, h⟩ : ∃ x₀ y₀ : Ω, y₀ ∉ orbit G x₀ := by
        by_contra hall
        push Not at hall
        exact htr ⟨fun x y => MulAction.mem_orbit_iff.mp (hall x y)⟩
      exact kp14_intransitive ih' rfl G hG x₀ y₀ h

/-- The support of a permutation group is invariant. -/
theorem isInvariant_support {X : Type*} (G : Subgroup (Perm X)) : IsInvariant G (support G) := by
  intro g x
  constructor
  · rintro ⟨h, hh, hx⟩
    refine ⟨(g : Perm X)⁻¹ * h * g, G.mul_mem (G.mul_mem (G.inv_mem g.2) hh) g.2, fun he => hx ?_⟩
    have h1 : (g : Perm X)⁻¹ (h ((g : Perm X) x)) = x := he
    rw [Perm.inv_eq_iff_eq] at h1
    exact h1
  · rintro ⟨h, hh, hx⟩
    refine ⟨(g : Perm X) * h * (g : Perm X)⁻¹, G.mul_mem (G.mul_mem g.2 hh) (G.inv_mem g.2),
      fun he => hx ?_⟩
    have h1 : (g : Perm X) (h ((g : Perm X)⁻¹ ((g : Perm X) x))) = (g : Perm X) x := he
    rw [perm_inv_apply_self'] at h1
    exact (g : Perm X).injective h1

/-- **[KP89, (14)].** Let `G` be a permutation `p`-group moving `m` points. Then
`|G/G′|^p ≤ p^m` (so `|G/G′| ≤ p^k` when `m = kp`), and equality holds iff `G` is the direct
product of its transitive constituents and each transitive constituent on an orbit of moved
points is one of the groups listed in (i) and (ii) of the Theorem. -/
theorem kp89_fourteen {Ω : Type u} [Finite Ω] (G : Subgroup (Perm Ω)) (hG : IsPGroup p G) :
    Nat.card (Group.Abelianization G) ^ p ≤ p ^ Nat.card (support G) ∧
      (Nat.card (Group.Abelianization G) ^ p = p ^ Nat.card (support G) ↔
        IsDirectProductOfConstituents G ∧ ∀ x ∈ support G, IsListed p (constituent G x)) := by
  set S := support G with hSdef
  have hS : IsInvariant G S := isInvariant_support G
  set B := (restr G S hS).range with hBdef
  have hfix : ∀ g : G, ∀ x ∉ S, (g : Perm Ω) x = x := fun g x hx => by
    by_contra h
    exact hx ⟨g, g.2, h⟩
  have hinj : Injective (restr G S hS).rangeRestrict := by
    rw [← MonoidHom.ker_eq_bot_iff, MonoidHom.ker_rangeRestrict, eq_bot_iff]
    intro g hg
    rw [MonoidHom.mem_ker] at hg
    rw [Subgroup.mem_bot]
    refine Subtype.ext (Perm.ext fun x => ?_)
    by_cases hx : x ∈ S
    · exact congrArg Subtype.val (Perm.ext_iff.mp hg ⟨x, hx⟩)
    · exact hfix g x hx
  let e : G ≃* B := MulEquiv.ofBijective _ ⟨hinj, (restr G S hS).rangeRestrict_surjective⟩
  have hBp : IsPGroup p B := hG.of_equiv e
  have hab : Nat.card (Group.Abelianization G) = Nat.card (Group.Abelianization B) :=
    Nat.card_congr e.abelianizationCongr.toEquiv
  obtain ⟨hle, hiff⟩ := kp89_fourteen_degree B hBp
  rw [hab]
  refine ⟨hle, hiff.trans ?_⟩
  rw [isDirectProductOfConstituents_iff_hasPatching, isDirectProductOfConstituents_iff_hasPatching]
  have hC : ∀ g : G, (restr G Sᶜ hS.compl).rangeRestrict g = 1 := fun g => by
    apply Subtype.ext
    refine Perm.ext fun y => Subtype.ext ?_
    exact hfix g y y.2
  have hpatch : HasPatching G ↔ HasPatching B := by
    rw [hasPatching_iff_split G S hS]
    constructor
    · rintro ⟨-, hB, -⟩
      exact hB
    · intro hB
      refine ⟨?_, hB, ?_⟩
      · rintro ⟨a, b⟩
        obtain ⟨g, hg⟩ := (restr G S hS).rangeRestrict_surjective a
        obtain ⟨g', rfl⟩ := (restr G Sᶜ hS.compl).rangeRestrict_surjective b
        refine ⟨g, Prod.ext hg ?_⟩
        change (restr G Sᶜ hS.compl).rangeRestrict g = (restr G Sᶜ hS.compl).rangeRestrict g'
        rw [hC, hC]
      · intro c _
        refine ⟨1, fun y => ?_⟩
        obtain ⟨g, hg⟩ := (restr G Sᶜ hS.compl).rangeRestrict_surjective (c y)
        rw [← hg, hC]
  rw [← hpatch]
  apply and_congr_right
  intro _
  constructor
  · intro h x hx
    exact (isListed_congr (isPermIso_constituent_restr G S hS x hx)).mpr (h ⟨x, hx⟩)
  · intro h y
    exact (isListed_congr (isPermIso_constituent_restr G S hS y y.2)).mp (h y y.2)

/-- **[KP89, (14)], as stated.** "If a `p`-group `G` is a permutation group of degree `kp`, then
`|G/G′| ≤ p^k`. Equality holds if and only if `G` is the direct product of its transitive
constituents and each of these is one of the groups listed in (i) and (ii) of the theorem."
Here `kp` is the number of points moved by `G`. -/
theorem kp89_fourteen_of_card_support {Ω : Type u} [Finite Ω] (G : Subgroup (Perm Ω))
    (hG : IsPGroup p G) {k : ℕ} (hk : Nat.card (support G) = k * p) :
    Nat.card (Group.Abelianization G) ≤ p ^ k ∧
      (Nat.card (Group.Abelianization G) = p ^ k ↔
        IsDirectProductOfConstituents G ∧ ∀ x ∈ support G, IsListed p (constituent G x)) := by
  obtain ⟨hle, hiff⟩ := kp89_fourteen G hG
  rw [hk, pow_mul] at hle hiff
  refine ⟨(Nat.pow_le_pow_iff_left hp.out.ne_zero).mp hle, ?_⟩
  rw [← hiff]
  exact ⟨fun h => by rw [h], fun h => Nat.pow_left_injective hp.out.ne_zero h⟩

end Helpers

end KP89

end ShortestVectorLIP
