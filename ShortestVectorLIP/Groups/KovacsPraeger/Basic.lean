import Mathlib

/-!
# Kovács–Praeger [KP89], §2: subdirect products and abelian `p`-sections

This module formalizes the group-theoretic preliminaries (1)–(9′) of §2 of [KP89]
(pp. 284–286), for arbitrary finite groups and a fixed prime `p`:

> For a fixed prime `p` and each finite group `G`, write `G* = G′Oᵖ(G)`, so the largest abelian
> `p`-quotient of `G` is `G/G*`. Let `p^ψ(G)` denote the maximum of the orders of the abelian
> `p`-sections of `G` (that is, of the abelian `p`-quotients `K/L` where `L ⊴ K ≤ G`). Let `G` be a
> subdirect product of `A` and `B`: that is,
>
> (1) `G ≤ A × B = AG = BG`.

## Definitions

* `KP89.pStar p G`: the subgroup `G* = G′Oᵖ(G)`, defined as the intersection of the subgroups
  `N ≥ G′` in which every element of `G` has a `p`-power power. These `N` are exactly the normal
  subgroups with an abelian `p`-group as quotient (`commutator_le_pStar`, `pStar_le`,
  `isPGroup_quotient_pStar`), and `pStar p G = G′` when `G` is a `p`-group
  (`pStar_eq_commutator`).
* `KP89.psi p G`: `ψ(G)`, the supremum of the exponents `e` for which there are subgroups
  `L ≤ K ≤ G` with `K′ ≤ L` and `[K : L] = p^e` (`K′ ≤ L` makes `L` normal in `K` with `K/L`
  abelian). For finite `G` the supremum is attained, and `p^ψ(G)` is the largest index
  `[K : K*]`, `K ≤ G` (`exists_index_pStar_eq_pow_psi`, `index_pStar_le_pow_psi`).

## Subdirect products

A subgroup `G ≤ A × B` is encoded by its coordinate maps `τ : G →* A` and `σ : G →* B`, which are
jointly injective: `τ.ker ⊓ σ.ker = ⊥`. KP89 identify `A` with `A × 1` and `B` with `1 × B`; the
dictionary is

* (1) `G ≤ A × B = AG = BG`: `τ` and `σ` are surjective;
* `A ∩ G` and `B ∩ G`: `σ.ker` and `τ.ker` (as subgroups of `G`);
* `A ∩ G*`: `(pStar p G).subgroupOf σ.ker` (as a subgroup of `A ∩ G`);
* `AG* ∩ B`: `(pStar p G).map σ` (as a subgroup of `B`);
* `[A ∩ G, A]` and `A ∩ G′`: `⁅σ.ker, ⊤⁆` and `σ.ker ⊓ commutator G`, mapped into `A` by `τ`.

## Main results

* `KP89.commutator_ker_le` and `KP89.commutator_map_ker_le`: (2) `[A ∩ G, A] ≤ A ∩ G′`.
* `KP89.surjective_prod_of_map_ker_eq_top`: (3) if `A ≤ G` then `G = A × B`.
* `KP89.index_pStar_eq_mul`: the identity read off Figure 1,
  `|G/G*| = |(A ∩ G)G*/G*| |G/(A ∩ G)G*| = |(A ∩ G)/(A ∩ G*)| |B/(AG* ∩ B)|`.
* `KP89.index_pStar_le_pow_psi_add`: `|G/G*| ≤ p^{ψ(A) + ψ(B)}` for `G ≤ A × B`.
* `KP89.psi_prod`: (4) `ψ(A) + ψ(B) = ψ(A × B)`.
* `KP89.subdirect_six_to_nine` and `KP89.subdirect_six'_to_nine'`: (1) and (5)
  `p^{ψ(A × B)} = |G/G*|` imply (6) `(A ∩ G)* = A ∩ G*`, (7) `|(A ∩ G)/(A ∩ G*)| = p^{ψ(A)}`,
  (8) `B* = AG* ∩ B`, (9) `|B/B*| = p^{ψ(B)}`, and the symmetric (6′)–(9′).
* `KP89.subdirect_le_prod`: the bound `|G/G*| ≤ p^{ψ(A) + ψ(B)}` and, under (5), (7), (9),
  (7′), (9′), stated literally for a subgroup `G : Subgroup (A × B)` with both projections onto.
* `KP89.psi_le_psi_of_surjective`, `KP89.pow_psi_eq_card_abelianization`: `ψ` does not grow
  under quotients, and `p^ψ(G) = |G/G′|` for a `p`-group with `|G′| ≤ p`.

## References

* [KP89] L. G. Kovács and C. E. Praeger, *Finite permutation groups with large abelian
  quotients*, Pacific J. Math. 136 (1989), no. 2, 283–292.
-/

namespace ShortestVectorLIP

namespace KP89

open Function

/-! ### The subgroup `G* = G′Oᵖ(G)` -/

section PStar

variable (p : ℕ) (G : Type*) [Group G]

/-- **[KP89, §2, p. 284]** `G* = G′Oᵖ(G)`, so that `G/G*` is the largest abelian `p`-quotient of
`G`. It is the intersection of the subgroups `N ≥ G′` in which every element of `G` has a
`p`-power power, i.e. of the normal subgroups `N` with `G/N` an abelian `p`-group. -/
def pStar : Subgroup G :=
  ⨅ (N : Subgroup G) (_ : commutator G ≤ N) (_ : ∀ g : G, ∃ k : ℕ, g ^ p ^ k ∈ N), N

variable {p G}

/-- `G′ ≤ G*`. -/
theorem commutator_le_pStar : commutator G ≤ pStar p G :=
  le_iInf fun _ => le_iInf fun h => le_iInf fun _ => h

/-- `G*` lies in every `N ≥ G′` with `G/N` a `p`-group. -/
theorem pStar_le {N : Subgroup G} (hN : commutator G ≤ N)
    (hpow : ∀ g : G, ∃ k : ℕ, g ^ p ^ k ∈ N) : pStar p G ≤ N :=
  iInf_le_of_le N <| iInf_le_of_le hN <| iInf_le _ hpow

instance pStar_normal : (pStar p G).Normal :=
  Subgroup.Normal.of_commutator_le G commutator_le_pStar

/-- Every element of a finite group has a `p`-power power in `G*`. -/
theorem exists_pow_mem_pStar [Finite G] [hp : Fact p.Prime] (g : G) :
    ∃ k : ℕ, g ^ p ^ k ∈ pStar p G := by
  refine ⟨Nat.card G, ?_⟩
  simp only [pStar, Subgroup.mem_iInf]
  intro N hN hpow
  have : N.Normal := Subgroup.Normal.of_commutator_le G hN
  obtain ⟨j, hj⟩ := hpow g
  have hx : (g : G ⧸ N) ^ p ^ j = 1 := by
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
    exact hj
  obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow hp.out).mp (orderOf_dvd_of_pow_eq_one hx)
  have hdvd : orderOf (g : G ⧸ N) ∣ orderOf g := orderOf_map_dvd (QuotientGroup.mk' N) g
  have hle : orderOf (g : G ⧸ N) ≤ Nat.card G :=
    (Nat.le_of_dvd (orderOf_pos g) hdvd).trans orderOf_le_card
  have hi' : i ≤ Nat.card G := (Nat.lt_pow_self hp.out.one_lt).le.trans (hi ▸ hle)
  rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow, ← orderOf_dvd_iff_pow_eq_one, hi]
  exact pow_dvd_pow p hi'

/-- `G/G*` is a `p`-group. -/
theorem isPGroup_quotient_pStar [Finite G] [Fact p.Prime] : IsPGroup p (G ⧸ pStar p G) := by
  intro x
  induction x using QuotientGroup.induction_on with
  | H g =>
    obtain ⟨k, hk⟩ := exists_pow_mem_pStar (p := p) g
    exact ⟨k, by rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]; exact hk⟩

/-- `|G/G*|` is a power of `p`. -/
theorem exists_index_pStar_eq [Finite G] [Fact p.Prime] : ∃ e : ℕ, (pStar p G).index = p ^ e :=
  IsPGroup.iff_card.mp isPGroup_quotient_pStar

/-- For a `p`-group, `G* = G′`. -/
theorem pStar_eq_commutator (hG : IsPGroup p G) : pStar p G = commutator G :=
  le_antisymm
    (pStar_le le_rfl fun g => (hG g).imp fun _ hk => by rw [hk]; exact Subgroup.one_mem _)
    commutator_le_pStar

/-- For a `p`-group, `|G/G*| = |G/G′|`. -/
theorem index_pStar_eq_card_abelianization (hG : IsPGroup p G) :
    (pStar p G).index = Nat.card (Group.Abelianization G) := by
  rw [pStar_eq_commutator hG]
  rfl

end PStar

/-! ### The exponent `ψ(G)` -/

section Psi

variable (p : ℕ) (G : Type*) [Group G]

/-- The exponents `e` of the abelian `p`-sections of order `p^e` of `G`: there are subgroups
`L ≤ K ≤ G` with `K′ ≤ L` (so `L ⊴ K` and `K/L` is abelian) and `[K : L] = p^e`. -/
def sectionExponents : Set ℕ :=
  {e | ∃ (K : Subgroup G) (L : Subgroup K), commutator K ≤ L ∧ L.index = p ^ e}

/-- **[KP89, §2, p. 284]** `ψ(G)`: `p^ψ(G)` is the largest order of an abelian `p`-section `K/L`
(`L ⊴ K ≤ G`) of the finite group `G`. -/
noncomputable def psi : ℕ := sSup (sectionExponents p G)

variable {p G}

theorem zero_mem_sectionExponents : 0 ∈ sectionExponents p G :=
  ⟨⊤, ⊤, le_top, by rw [Subgroup.index_top, pow_zero]⟩

theorem bddAbove_sectionExponents [Finite G] (hp : 1 < p) :
    BddAbove (sectionExponents p G) := by
  refine ⟨Nat.card G, fun e ⟨K, L, _, he⟩ => ?_⟩
  have h1 : L.index ≤ Nat.card K := Nat.le_of_dvd Nat.card_pos L.index_dvd_card
  have h2 : Nat.card K ≤ Nat.card G := K.card_le_card_group
  rw [he] at h1
  exact ((Nat.lt_pow_self hp).trans_le (h1.trans h2)).le

theorem le_psi [Finite G] (hp : 1 < p) {e : ℕ} (he : e ∈ sectionExponents p G) :
    e ≤ psi p G :=
  le_csSup (bddAbove_sectionExponents hp) he

theorem psi_mem_sectionExponents [Finite G] (hp : 1 < p) : psi p G ∈ sectionExponents p G :=
  Nat.sSup_mem ⟨0, zero_mem_sectionExponents⟩ (bddAbove_sectionExponents hp)

/-- An abelian `p`-section of a group `K` embedded into `G` is an abelian `p`-section of `G`. -/
theorem mem_sectionExponents_of_injective {K : Type*} [Group K] (f : K →* G) (hf : Injective f)
    (N : Subgroup K) (hN : commutator K ≤ N) {e : ℕ} (he : N.index = p ^ e) :
    e ∈ sectionExponents p G := by
  let φ : K ≃* f.range := MonoidHom.ofInjective hf
  refine ⟨f.range, N.map (φ : K →* f.range), ?_, ?_⟩
  · rw [← map_commutator_of_surjective (f := (φ : K →* f.range)) φ.surjective]
    exact Subgroup.map_mono hN
  · rw [Subgroup.index_map_equiv]
    exact he

/-- If `K` embeds into `G`, then `|K/K*| ≤ p^ψ(G)`. -/
theorem index_pStar_le_pow_psi [Finite G] [hp : Fact p.Prime] {K : Type*} [Group K] [Finite K]
    (f : K →* G) (hf : Injective f) : (pStar p K).index ≤ p ^ psi p G := by
  obtain ⟨e, he⟩ := exists_index_pStar_eq (p := p) (G := K)
  rw [he]
  exact Nat.pow_le_pow_right hp.out.pos
    (le_psi hp.out.one_lt (mem_sectionExponents_of_injective f hf _ commutator_le_pStar he))

/-- `p^ψ(G)` is attained as `|K/K*|` for some `K ≤ G`. -/
theorem exists_index_pStar_eq_pow_psi [Finite G] [hp : Fact p.Prime] :
    ∃ K : Subgroup G, (pStar p K).index = p ^ psi p G := by
  obtain ⟨K, L, hL, he⟩ := psi_mem_sectionExponents (p := p) (G := G) hp.out.one_lt
  refine ⟨K, le_antisymm (index_pStar_le_pow_psi K.subtype K.subtype_injective) ?_⟩
  have : L.Normal := Subgroup.Normal.of_commutator_le K hL
  have hle : pStar p K ≤ L := by
    refine pStar_le hL fun g => ⟨psi p G, ?_⟩
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow, ← he]
    exact pow_card_eq_one'
  rw [← he]
  exact Subgroup.index_antitone hle

/-- A section exponent of `G`: if `K ≤ G` has `|K/K*| = p^e`, then `e ≤ ψ(G)`. -/
theorem le_psi_of_index_pStar [Finite G] [hp : Fact p.Prime] {K : Type*} [Group K]
    (f : K →* G) (hf : Injective f) {e : ℕ} (he : (pStar p K).index = p ^ e) : e ≤ psi p G :=
  le_psi hp.out.one_lt (mem_sectionExponents_of_injective f hf _ commutator_le_pStar he)

/-- `ψ(G) ≤ e` as soon as `|K/K*| ≤ p^e` for every `K ≤ G`. -/
theorem psi_le_of_forall [Finite G] [hp : Fact p.Prime] {e : ℕ}
    (h : ∀ K : Subgroup G, (pStar p K).index ≤ p ^ e) : psi p G ≤ e := by
  obtain ⟨K, hK⟩ := exists_index_pStar_eq_pow_psi (p := p) (G := G)
  exact (Nat.pow_le_pow_iff_right hp.out.one_lt).mp (hK ▸ h K)

/-- `ψ` is monotone under embeddings. -/
theorem psi_le_psi_of_injective [Finite G] {H : Type*} [Group H] [Finite H] [hp : Fact p.Prime]
    (f : G →* H) (hf : Injective f) : psi p G ≤ psi p H := by
  obtain ⟨K, L, hL, he⟩ := psi_mem_sectionExponents (p := p) (G := G) hp.out.one_lt
  exact le_psi hp.out.one_lt (mem_sectionExponents_of_injective (f.comp K.subtype)
    (hf.comp K.subtype_injective) L hL he)

/-- `ψ` is an isomorphism invariant. -/
theorem psi_congr [Finite G] {H : Type*} [Group H] [Finite H] [Fact p.Prime] (e : G ≃* H) :
    psi p G = psi p H :=
  le_antisymm (psi_le_psi_of_injective (e : G →* H) e.injective)
    (psi_le_psi_of_injective (e.symm : H →* G) e.symm.injective)

/-- `ψ` does not increase under quotients: an abelian `p`-section of `Q = f(G)` lifts to `G`. -/
theorem psi_le_psi_of_surjective [Finite G] {Q : Type*} [Group Q] [Finite Q] [hp : Fact p.Prime]
    (π : G →* Q) (hπ : Surjective π) : psi p Q ≤ psi p G := by
  obtain ⟨K, L, hL, he⟩ := psi_mem_sectionExponents (p := p) (G := Q) hp.out.one_lt
  have hπK : Surjective (π.subgroupComap K) := π.subgroupComap_surjective K hπ
  refine le_psi hp.out.one_lt ⟨K.comap π, L.comap (π.subgroupComap K), ?_, ?_⟩
  · rw [← Subgroup.map_le_iff_le_comap, map_commutator_of_surjective hπK]
    exact hL
  · rw [Subgroup.index_comap_of_surjective L hπK]
    exact he

/-- For a finite `p`-group `G` with `|G′| ≤ p`, `p^ψ(G) = |G/G′|`: an abelian section larger
than `G/G′` would have order `|G|`. -/
theorem pow_psi_eq_card_abelianization [Finite G] [hp : Fact p.Prime] (hG : IsPGroup p G)
    (h : Nat.card (commutator G) ≤ p) :
    p ^ psi p G = Nat.card (Group.Abelianization G) := by
  obtain ⟨e, he⟩ := hG.index (commutator G)
  have hab : Nat.card (Group.Abelianization G) = p ^ e := he
  rw [hab]
  apply le_antisymm
  · refine Nat.pow_le_pow_right hp.out.pos (psi_le_of_forall fun K => ?_)
    by_cases hK : K = ⊤
    · subst hK
      rw [index_pStar_eq_card_abelianization (hG.to_subgroup ⊤), ← hab]
      exact (Nat.card_congr Subgroup.topEquiv.abelianizationCongr.toEquiv).le
    · obtain ⟨j, hj⟩ := hG.index K
      have hj0 : j ≠ 0 := by
        rintro rfl
        exact hK (Subgroup.index_eq_one.mp (by rw [hj, pow_zero]))
      have h1 : (pStar p K).index ≤ Nat.card K := Nat.le_of_dvd Nat.card_pos
        (pStar p K).index_dvd_card
      have h2 := K.card_mul_index
      have h3 := (commutator G).card_mul_index
      rw [hj] at h2
      rw [show (commutator G).index = p ^ e from he] at h3
      have h4 : Nat.card K * p ≤ Nat.card K * p ^ j :=
        Nat.mul_le_mul_left _ (Nat.le_self_pow hj0 p)
      have h5 : Nat.card K * p ≤ p * p ^ e := by
        calc Nat.card K * p ≤ Nat.card G := h4.trans h2.le
          _ = Nat.card (commutator G) * p ^ e := h3.symm
          _ ≤ p * p ^ e := Nat.mul_le_mul_right _ h
      have h6 : Nat.card K ≤ p ^ e := by
        refine Nat.le_of_mul_le_mul_left ?_ hp.out.pos
        rw [mul_comm]
        exact h5
      exact h1.trans h6
  · exact Nat.pow_le_pow_right hp.out.pos (le_psi_of_index_pStar (MonoidHom.id G) injective_id
      (by rw [index_pStar_eq_card_abelianization hG]; exact hab))

end Psi

/-! ### Subdirect products: (1)–(9′) -/

section Subdirect

variable {p : ℕ} {G A B : Type*} [Group G] [Group A] [Group B]

/-- **[KP89, (2)]** `[A ∩ G, A] ≤ A ∩ G′`, inside `G`: `⁅ker σ, G⁆ ≤ ker σ ⊓ G′`. -/
theorem commutator_ker_le (σ : G →* B) : ⁅σ.ker, ⊤⁆ ≤ σ.ker ⊓ commutator G := by
  rw [Subgroup.commutator_le]
  intro x hx g _
  refine Subgroup.mem_inf.mpr ⟨?_, ?_⟩
  · rw [MonoidHom.mem_ker, map_commutatorElement, (MonoidHom.mem_ker).mp hx,
      commutatorElement_one_left]
  · rw [commutator_def]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top g)

/-- **[KP89, (2)]** `[A ∩ G, A] ≤ A ∩ G′`, inside `A`: with `A₁ = τ(ker σ)` (the image of
`A ∩ G` in `A`) and `τ` surjective, `⁅A₁, A⁆ ≤ τ(ker σ ⊓ G′)`. -/
theorem commutator_map_ker_le {τ : G →* A} (hτ : Surjective τ) (σ : G →* B) :
    ⁅σ.ker.map τ, ⊤⁆ ≤ (σ.ker ⊓ commutator G).map τ := by
  rw [← Subgroup.map_top_of_surjective τ hτ, ← Subgroup.map_commutator]
  exact Subgroup.map_mono (commutator_ker_le σ)

/-- **[KP89, (3)]** If `A ≤ G` (that is, `τ(A ∩ G) = A`), then `G = A × B`: the map
`(τ, σ) : G → A × B` is surjective. -/
theorem surjective_prod_of_map_ker_eq_top {τ : G →* A} {σ : G →* B} (hσ : Surjective σ)
    (h : σ.ker.map τ = ⊤) : Surjective (τ.prod σ) := by
  rintro ⟨a, b⟩
  obtain ⟨g, rfl⟩ := hσ b
  obtain ⟨x, hx, hxa⟩ : a * (τ g)⁻¹ ∈ σ.ker.map τ := h ▸ Subgroup.mem_top _
  refine ⟨x * g, ?_⟩
  rw [MonoidHom.prod_apply, map_mul, map_mul, hxa, (MonoidHom.mem_ker).mp hx, one_mul,
    inv_mul_cancel_right]

/-- **[KP89, Figure 1]** `|G/G*| = |(A ∩ G)G*/G*| · |G/(A ∩ G)G*|
= |(A ∩ G)/(A ∩ G*)| · |B/(AG* ∩ B)|`, for `σ : G → B` surjective. -/
theorem index_pStar_eq_mul (p : ℕ) {σ : G →* B} (hσ : Surjective σ) :
    (pStar p G).index = ((pStar p G).subgroupOf σ.ker).index * ((pStar p G).map σ).index := by
  rw [← Subgroup.relIndex_mul_index (le_sup_left : pStar p G ≤ pStar p G ⊔ σ.ker),
    Subgroup.relIndex_sup_left, Subgroup.index_map, σ.range_eq_top_of_surjective hσ,
    Subgroup.index_top, mul_one]
  rfl

/-- `(A ∩ G)* ≤ A ∩ G*`: for every subgroup `H` of `G`, `H* ≤ H ∩ G*`. -/
theorem pStar_le_subgroupOf [Finite G] [Fact p.Prime] (H : Subgroup G) :
    pStar p H ≤ (pStar p G).subgroupOf H := by
  refine pStar_le ?_ fun g => ?_
  · intro x hx
    rw [Subgroup.mem_subgroupOf]
    apply commutator_le_pStar
    have hx' : (x : G) ∈ (commutator H).map H.subtype := ⟨x, hx, rfl⟩
    rw [Subgroup.map_subtype_commutator] at hx'
    rw [commutator_def]
    exact Subgroup.commutator_mono le_top le_top hx'
  · obtain ⟨k, hk⟩ := exists_pow_mem_pStar (p := p) (g : G)
    exact ⟨k, by rw [Subgroup.mem_subgroupOf, Subgroup.coe_pow]; exact hk⟩

/-- `B* ≤ AG* ∩ B`: for `σ : G → B` surjective, `B* ≤ σ(G*)`. -/
theorem pStar_le_map [Finite G] [Fact p.Prime] {σ : G →* B} (hσ : Surjective σ) :
    pStar p B ≤ (pStar p G).map σ := by
  refine pStar_le ?_ fun b => ?_
  · rw [← map_commutator_of_surjective hσ]
    exact Subgroup.map_mono commutator_le_pStar
  · obtain ⟨g, rfl⟩ := hσ b
    obtain ⟨k, hk⟩ := exists_pow_mem_pStar (p := p) g
    exact ⟨k, g ^ p ^ k, hk, map_pow σ g _⟩

/-- On `A ∩ G = ker σ`, the coordinate map `τ` is injective. -/
theorem injective_comp_ker_subtype {τ : G →* A} {σ : G →* B} (hinj : τ.ker ⊓ σ.ker = ⊥) :
    Injective (τ.comp σ.ker.subtype) := by
  rw [injective_iff_map_eq_one]
  intro x hx
  have hmem : (x : G) ∈ τ.ker ⊓ σ.ker := ⟨hx, x.2⟩
  rw [hinj, Subgroup.mem_bot] at hmem
  exact Subtype.ext hmem

/-- **[KP89, Figure 1]** `|G/G*| ≤ |(A ∩ G)/(A ∩ G)*| · |B/B*|`. -/
theorem index_pStar_le_mul [Finite G] [Finite B] [Fact p.Prime] {σ : G →* B}
    (hσ : Surjective σ) :
    (pStar p G).index ≤ (pStar p σ.ker).index * (pStar p B).index := by
  rw [index_pStar_eq_mul p hσ]
  exact Nat.mul_le_mul (Subgroup.index_antitone (pStar_le_subgroupOf σ.ker))
    (Subgroup.index_antitone (pStar_le_map hσ))

/-- **[KP89, proof of (4)]** If `G ≤ A × B` is a subdirect product, then
`|G/G*| ≤ p^{ψ(A) + ψ(B)}`. -/
theorem index_pStar_le_pow_psi_add_of_surjective [Finite G] [Finite A] [Finite B]
    [hp : Fact p.Prime] {τ : G →* A} {σ : G →* B} (hσ : Surjective σ)
    (hinj : τ.ker ⊓ σ.ker = ⊥) : (pStar p G).index ≤ p ^ (psi p A + psi p B) := by
  rw [pow_add]
  exact (index_pStar_le_mul hσ).trans (Nat.mul_le_mul
    (index_pStar_le_pow_psi _ (injective_comp_ker_subtype hinj))
    (index_pStar_le_pow_psi (MonoidHom.id B) injective_id))

/-- **[KP89, proof of (4)]** If `G ≤ A × B` (not necessarily subdirect), then
`|G/G*| ≤ p^{ψ(A) + ψ(B)}`: KP89 first replace `B` by `AG ∩ B` (here: `σ(G)`). -/
theorem index_pStar_le_pow_psi_add [Finite G] [Finite A] [Finite B] [hp : Fact p.Prime]
    {τ : G →* A} {σ : G →* B} (hinj : τ.ker ⊓ σ.ker = ⊥) :
    (pStar p G).index ≤ p ^ (psi p A + psi p B) := by
  have h := index_pStar_le_pow_psi_add_of_surjective (p := p) (τ := τ) (σ := σ.rangeRestrict)
    σ.rangeRestrict_surjective (by rwa [MonoidHom.ker_rangeRestrict])
  exact h.trans (Nat.pow_le_pow_right hp.out.pos (Nat.add_le_add_left
    (psi_le_psi_of_injective σ.range.subtype σ.range.subtype_injective) _))

/-- **[KP89, (4)]** `ψ(A) + ψ(B) = ψ(A × B)`. -/
theorem psi_prod [Finite A] [Finite B] [hp : Fact p.Prime] :
    psi p (A × B) = psi p A + psi p B := by
  apply le_antisymm
  · obtain ⟨K, hK⟩ := exists_index_pStar_eq_pow_psi (p := p) (G := A × B)
    have hinj : ((MonoidHom.fst A B).comp K.subtype).ker ⊓
        ((MonoidHom.snd A B).comp K.subtype).ker = ⊥ := by
      rw [eq_bot_iff]
      rintro x ⟨h1, h2⟩
      rw [Subgroup.mem_bot]
      exact Subtype.ext (Prod.ext h1 h2)
    have h := index_pStar_le_pow_psi_add (p := p) hinj
    rw [hK] at h
    exact (Nat.pow_le_pow_iff_right hp.out.one_lt).mp h
  · obtain ⟨K₁, h₁⟩ := exists_index_pStar_eq_pow_psi (p := p) (G := A)
    obtain ⟨K₂, h₂⟩ := exists_index_pStar_eq_pow_psi (p := p) (G := B)
    refine le_psi hp.out.one_lt (mem_sectionExponents_of_injective
      (K₁.subtype.prodMap K₂.subtype) ?_ ((pStar p K₁).prod (pStar p K₂)) ?_ ?_)
    · exact K₁.subtype_injective.prodMap K₂.subtype_injective
    · rw [commutator_def, ← Subgroup.top_prod_top, Subgroup.commutator_prod_prod]
      refine Subgroup.prod_mono ?_ ?_
      · rw [← commutator_def]
        exact commutator_le_pStar
      · rw [← commutator_def]
        exact commutator_le_pStar
    · rw [Subgroup.index_prod, h₁, h₂, pow_add]

/-- If `H ≤ K` and `[G : H] ≤ [G : K]` (finite), then `H = K`. -/
theorem eq_of_le_of_index_le {H K : Subgroup G} (hle : H ≤ K) (hH : H.index ≠ 0)
    (h : H.index ≤ K.index) : H = K := by
  have h1 := Subgroup.relIndex_mul_index hle
  have hK : 0 < K.index := Nat.pos_of_ne_zero (fun h0 => hH (by rw [← h1, h0, mul_zero]))
  have hr : H.relIndex K ≤ 1 := by
    refine Nat.le_of_mul_le_mul_right ?_ hK
    rw [h1, one_mul]
    exact h
  have hr' : H.relIndex K ≠ 0 := fun h0 => hH (by rw [← h1, h0, zero_mul])
  exact le_antisymm hle (Subgroup.relIndex_eq_one.mp (by omega))

/-- Two factors bounded by `a` and `b` whose product is at least `a * b` are equal to them. -/
theorem eq_and_eq_of_mul_le {x₁ x₂ a b : ℕ} (h₁ : x₁ ≤ a) (h₂ : x₂ ≤ b) (hx₁ : 0 < x₁)
    (hx₂ : 0 < x₂) (h : a * b ≤ x₁ * x₂) : x₁ = a ∧ x₂ = b := by
  have hab₁ : a * x₂ ≤ x₁ * x₂ := (Nat.mul_le_mul_left a h₂).trans h
  have hab₂ : x₁ * b ≤ x₁ * x₂ := (Nat.mul_le_mul_right b h₁).trans h
  exact ⟨le_antisymm h₁ (Nat.le_of_mul_le_mul_right hab₁ hx₂),
    le_antisymm h₂ (Nat.le_of_mul_le_mul_left hab₂ hx₁)⟩

/-- **[KP89, (6)–(9)]** For a subdirect product `G ≤ A × B` with `|G/G*| ≥ p^{ψ(A) + ψ(B)}`
(i.e. (5), given (4)): (6) `(A ∩ G)* = A ∩ G*`, (7) `|(A ∩ G)/(A ∩ G*)| = p^{ψ(A)}`,
(8) `B* = AG* ∩ B`, (9) `|B/B*| = p^{ψ(B)}`. -/
theorem subdirect_six_to_nine_of_le [Finite G] [Finite A] [Finite B] [hp : Fact p.Prime]
    {τ : G →* A} {σ : G →* B} (hσ : Surjective σ) (hinj : τ.ker ⊓ σ.ker = ⊥)
    (h5 : p ^ (psi p A + psi p B) ≤ (pStar p G).index) :
    pStar p σ.ker = (pStar p G).subgroupOf σ.ker ∧
      ((pStar p G).subgroupOf σ.ker).index = p ^ psi p A ∧
      pStar p B = (pStar p G).map σ ∧ (pStar p B).index = p ^ psi p B := by
  have hx₁ : ((pStar p G).subgroupOf σ.ker).index ≤ (pStar p σ.ker).index :=
    Subgroup.index_antitone (pStar_le_subgroupOf σ.ker)
  have hx₂ : ((pStar p G).map σ).index ≤ (pStar p B).index :=
    Subgroup.index_antitone (pStar_le_map hσ)
  have hy₁ : (pStar p σ.ker).index ≤ p ^ psi p A :=
    index_pStar_le_pow_psi _ (injective_comp_ker_subtype hinj)
  have hy₂ : (pStar p B).index ≤ p ^ psi p B :=
    index_pStar_le_pow_psi (MonoidHom.id B) injective_id
  have hprod := index_pStar_eq_mul p hσ
  rw [pow_add, hprod] at h5
  obtain ⟨e₁, e₂⟩ := eq_and_eq_of_mul_le (hx₁.trans hy₁) (hx₂.trans hy₂)
    (Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite)
    (Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite) h5
  refine ⟨eq_of_le_of_index_le (pStar_le_subgroupOf σ.ker) Subgroup.index_ne_zero_of_finite
      (by omega), e₁, eq_of_le_of_index_le (pStar_le_map hσ) Subgroup.index_ne_zero_of_finite
      (by omega), by omega⟩

/-- **[KP89, (6)–(9)]** (1) and (5) `p^{ψ(A × B)} = |G/G*|` imply (6) `(A ∩ G)* = A ∩ G*`,
(7) `|(A ∩ G)/(A ∩ G*)| = p^{ψ(A)}`, (8) `B* = AG* ∩ B` and (9) `|B/B*| = p^{ψ(B)}`. -/
theorem subdirect_six_to_nine [Finite G] [Finite A] [Finite B] [hp : Fact p.Prime]
    {τ : G →* A} {σ : G →* B} (hσ : Surjective σ) (hinj : τ.ker ⊓ σ.ker = ⊥)
    (h5 : p ^ psi p (A × B) = (pStar p G).index) :
    pStar p σ.ker = (pStar p G).subgroupOf σ.ker ∧
      ((pStar p G).subgroupOf σ.ker).index = p ^ psi p A ∧
      pStar p B = (pStar p G).map σ ∧ (pStar p B).index = p ^ psi p B :=
  subdirect_six_to_nine_of_le hσ hinj (by rw [← psi_prod, h5])

/-- **[KP89, (6′)–(9′)]** By symmetry, (1) and (5) also imply (6′) `(B ∩ G)* = B ∩ G*`,
(7′) `|(B ∩ G)/(B ∩ G*)| = p^{ψ(B)}`, (8′) `A* = A ∩ BG*` and (9′) `|A/A*| = p^{ψ(A)}`. -/
theorem subdirect_six'_to_nine' [Finite G] [Finite A] [Finite B] [hp : Fact p.Prime]
    {τ : G →* A} {σ : G →* B} (hτ : Surjective τ) (hinj : τ.ker ⊓ σ.ker = ⊥)
    (h5 : p ^ psi p (A × B) = (pStar p G).index) :
    pStar p τ.ker = (pStar p G).subgroupOf τ.ker ∧
      ((pStar p G).subgroupOf τ.ker).index = p ^ psi p B ∧
      pStar p A = (pStar p G).map τ ∧ (pStar p A).index = p ^ psi p A :=
  subdirect_six_to_nine_of_le (τ := σ) hτ (by rwa [inf_comm])
    (by rw [add_comm, ← psi_prod, h5])

/-- **[KP89, (4)–(9′)] for `G : Subgroup (A × B)`.** With `G` subdirect ((1): both projections
of `G` are onto), `|G/G*| ≤ p^{ψ(A × B)} = p^{ψ(A) + ψ(B)}`, and if equality (5) holds, then
(7) `|(A ∩ G)/(A ∩ G*)| = p^{ψ(A)}`, (9) `|B/B*| = p^{ψ(B)}`, (7′) and (9′) hold; here `A ∩ G`
is `G ⊓ ker snd`. The groups `A ∩ G*` etc. are as in `subdirect_six_to_nine`. -/
theorem subdirect_le_prod [Finite A] [Finite B] [hp : Fact p.Prime] (G : Subgroup (A × B))
    (h1A : G.map (MonoidHom.fst A B) = ⊤) (h1B : G.map (MonoidHom.snd A B) = ⊤) :
    (pStar p G).index ≤ p ^ (psi p A + psi p B) ∧
      (p ^ psi p (A × B) = (pStar p G).index →
        ((pStar p G).subgroupOf ((MonoidHom.snd A B).comp G.subtype).ker).index =
            p ^ psi p A ∧ (pStar p B).index = p ^ psi p B ∧
          ((pStar p G).subgroupOf ((MonoidHom.fst A B).comp G.subtype).ker).index =
            p ^ psi p B ∧ (pStar p A).index = p ^ psi p A) := by
  have hτ : Surjective ((MonoidHom.fst A B).comp G.subtype) := by
    intro a
    obtain ⟨x, hx, rfl⟩ : a ∈ G.map (MonoidHom.fst A B) := h1A ▸ Subgroup.mem_top a
    exact ⟨⟨x, hx⟩, rfl⟩
  have hσ : Surjective ((MonoidHom.snd A B).comp G.subtype) := by
    intro b
    obtain ⟨x, hx, rfl⟩ : b ∈ G.map (MonoidHom.snd A B) := h1B ▸ Subgroup.mem_top b
    exact ⟨⟨x, hx⟩, rfl⟩
  have hinj : ((MonoidHom.fst A B).comp G.subtype).ker ⊓
      ((MonoidHom.snd A B).comp G.subtype).ker = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨h1, h2⟩
    rw [Subgroup.mem_bot]
    exact Subtype.ext (Prod.ext h1 h2)
  refine ⟨index_pStar_le_pow_psi_add_of_surjective hσ hinj, fun h5 => ?_⟩
  obtain ⟨-, h7, -, h9⟩ := subdirect_six_to_nine hσ hinj h5
  obtain ⟨-, h7', -, h9'⟩ := subdirect_six'_to_nine' hτ hinj h5
  exact ⟨h7, h9, h7', h9'⟩

end Subdirect

end KP89

end ShortestVectorLIP
