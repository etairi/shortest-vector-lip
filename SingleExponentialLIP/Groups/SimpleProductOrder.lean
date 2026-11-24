import SingleExponentialLIP.Algorithm.SocleFactors
import SingleExponentialLIP.Groups.DegreeBound
import Mathlib.GroupTheory.NoncommPiCoprod

/-!
# The order of a direct product of simple sections (Lemma 10)

The proof of Lemma 10 (*A faithful permutation action of small degree*, §4) of the paper *Lattice
Isomorphism in Single-Exponential Time via the Geometry of Shortest Vectors* writes the socle of
`Ḡ = G/R` as `S = ∏_{i∈I} S_i`, a direct product of nonabelian simple groups, and then uses the
order of this direct product twice:

> The order formula for `GL_d(3)` gives `∑_{i∈I_A} v₂(t_i!/2) ≤ v₂(|GL_d(3)|) = d + 2m + v₂(m!)`
> `≤ 5d/2`. [...] The orbit has size at most `∏_{i∈I_B} |S_i|² = |S_B|²`.

The first inequality uses that `∏_{i∈I_A} |S_i|` divides `|G|`: the `S_i ≅ Alt(t_i)`, `i ∈ I_A`,
are distinct direct factors of `S`, so their orders multiply to a divisor of `|S| = ∏_{i∈I} |S_i|`,
which divides `|Ḡ|`, which divides `|G|`. This file proves these facts in the preimage
representation of `Algorithm/SocleFactors.lean` (a subgroup of `G/K` is given by its preimage, a
subgroup of the ambient group `α` containing `K`), and combines them with the degree bound of
`Groups/DegreeBound.lean`.

## Main results

1. **The order formula** for `IsSimpleProductMod K X 𝓕` (`X/K` is the internal direct product of
   the nonabelian simple groups `F/K`, `F ∈ 𝓕`):
   * index form, for any ambient group: `[X : K] = ∏_{F ∈ 𝓕} [F : K]`
     (`IsSimpleProductMod.relIndex_eq_prod`, `IsSimpleProductMod.relIndex_eq_finprod`, and
     `IsSimpleProductMod.relIndex_eq_prod_of_coe_eq` for any finset enumerating `𝓕`), from the
     step `[X : K] = [F : K] [K ⊔ ∏_{F' ≠ F} F' : K]` (`IsSimpleProductMod.relIndex_eq_mul`). The
     step uses the independence `F ∩ ∏_{F' ≠ F} F' = K` (`IsSimpleProductMod.inf_sup_sSup_sdiff`)
     and Noether's second isomorphism theorem in its normalizer form (the factor `F` is normal in
     `X`). Sub-products: `IsSimpleProductMod.relIndex_sup_sSup_eq_prod` (the paper's
     `|S_B| = ∏_{i∈I_B} |S_i|`).
   * order form, for finite `X`: `|X| = |K| ∏_{F ∈ 𝓕} (|F| / |K|)`
     (`IsSimpleProductMod.natCard_eq_mul_prod`, `IsSimpleProductMod.natCard_eq_mul_finprod`,
     `IsSimpleProductMod.natCard_div_eq_prod`).
   * divisibility for a family of distinct factors `T_i`, `i ∈ I_A`:
     `∏_{i∈I_A} [T_i : K]` divides `[X : K]` (`IsSimpleProductMod.prod_relIndex_dvd`), hence divides
     `|G|` for `X ≤ G` (`IsSimpleProductMod.prod_relIndex_dvd_natCard`, via `[G : K] ∣ |G|`).
   * **the section form**: for distinct factors `T_i` (any finite index type), the homomorphism
     `∏_i (T_i/K) → X/K` induced by the inclusions (`IsSimpleProductMod.piQuotientHom`, built with
     `MonoidHom.noncommPiCoprod` from `inclusionMod`) is injective
     (`IsSimpleProductMod.piQuotientHom_injective`; its components are injective, commute by
     `CommuteMod`, and have independent ranges by `inf_sup_sSup_sdiff`), and bijective when the
     `T_i` enumerate `𝓕` and `X` is finite (`IsSimpleProductMod.piQuotientHom_bijective`): `X/K` is
     the internal direct product of the `F/K`.
2. **The factor list of `socleFactorsF`** (`IsSimpleFactorList K S Ts`):
   `|S| = |K| ∏_{T ∈ Ts} (|T| / |K|)` (`IsSimpleFactorList.natCard_eq_mul_prod`; index form
   `IsSimpleFactorList.relIndex_eq_prod`; for the output of `socleFactorsF` itself,
   `natCard_socleMod_eq_mul_prod_socleFactorsF`). For every sublist `Ts'` (the alternating
   factors), `∏_{T ∈ Ts'} (|T| / |K|)` divides `|S| / |K|`
   (`IsSimpleFactorList.prod_dvd_of_sublist`), divides `[G : K]` when `S ≤ G`
   (`IsSimpleFactorList.prod_dvd_relIndex_of_sublist`,
   `IsSimpleFactorList.prod_dvd_natCard_div_of_sublist`), and divides `|G_M|` for every group `G_M`
   whose order is divisible by `|G|` (`IsSimpleFactorList.prod_dvd_natCard_of_sublist`), in
   particular for a finite matrix group `G_M ≤ GL_d(ℤ)` with permutation image `G = ρ(G_M)`
   (`IsSimpleFactorList.prod_dvd_natCard_of_sublist_of_le_map`). Section form:
   `IsSimpleFactorList.exists_injective_piQuotient` (distinct listed factors) and
   `IsSimpleFactorList.exists_injective_piQuotient_fin` (all listed factors, indexed by position).
3. **The degree bound for the alternating factors**: if `T_i/K ≅ Alt(t_i)` with `t_i ≥ 7`
   (`i ∈ I_A`) for distinct simple factors `T_i/K` of `X/K`, `X ≤ G`, and `|G|` divides the order of
   a finite `G_M ≤ GL_d(ℤ)`, then `∑_{i∈I_A} t_i ≤ 9d`
   (`IsSimpleProductMod.sum_le_nine_mul_of_isAlt`, by `sum_le_nine_mul` of
   `Groups/DegreeBound.lean` through the divisibility; the isomorphism is
   used only through `[T_i : K] = t_i!/2`, `relIndex_eq_factorial_div_two`). Variants: for factor
   lists (`IsSimpleFactorList.sum_le_nine_mul_of_isAlt`, and
   `IsSimpleFactorList.sum_le_nine_mul_of_isAlt_map` indexed as in `Algorithm/AltFactors.lean`),
   for the socle of `G/K` (`sum_le_nine_mul_of_socleMod`), and for a finite `G ≤ GL_d(ℤ)` itself
   (`IsSimpleFactorList.sum_le_nine_mul_of_isAlt_of_le`). The hypothesis `X/K ≅ Alt(t)` is stated
   as in `AltFactors.IsAltMod` (a surjection `X → Alt(t)` with kernel `K`), unfolded.

The divisibility `|G| ∣ |G_M|` holds for the image `G = ρ(G_M)` of a finite matrix group under any
homomorphism `ρ` (`Subgroup.card_map_dvd`); faithfulness of the permutation action (Lemma 8) is not
needed for these divisibilities.

## Findings

No gap: the order formula and the divisibility `∏_{i∈I_A} |S_i| ∣ |G|` used implicitly by the
paper hold as stated.
-/

namespace SingleExponentialLIP.Algorithm

open scoped Nat

variable {α : Type*} [Group α]

/-! ### Generalities on indices -/

section Generalities

/-- If `X` normalizes `F` and `Y ≤ X`, then `Y` lies in the normalizer of `F`. -/
private theorem simpleProductOrder_le_normalizer {X Y F : Subgroup α} (hF : Normalizes X F)
    (hY : Y ≤ X) : Y ≤ Subgroup.normalizer (F : Set α) := by
  intro y hy
  rw [Subgroup.mem_normalizer_iff]
  intro b
  refine ⟨fun hb => hF y (hY hy) b hb, fun hb => ?_⟩
  convert hF y⁻¹ (X.inv_mem (hY hy)) _ hb using 1
  group

/-- Noether's second isomorphism theorem, normalizer form, as an index identity:
`[Y ⊔ F : F] = [Y : Y ⊓ F]` when `Y` normalizes `F`. -/
private theorem simpleProductOrder_relIndex_sup {Y F : Subgroup α}
    (hY : Y ≤ Subgroup.normalizer (F : Set α)) : F.relIndex (Y ⊔ F) = F.relIndex Y := by
  have := Subgroup.normal_subgroupOf_of_le_normalizer hY
  have := Subgroup.normal_subgroupOf_sup_of_le_normalizer hY
  exact Nat.card_congr (QuotientGroup.quotientInfEquivProdNormalizerQuotient Y F hY).toEquiv.symm

/-- `|X| = |K| [X : K]` for `K ≤ X`. -/
private theorem simpleProductOrder_natCard_eq {K X : Subgroup α} (hKX : K ≤ X) :
    Nat.card X = Nat.card K * K.relIndex X := by
  rw [← Subgroup.relIndex_mul_card K X, inf_eq_left.2 hKX, mul_comm]

/-- A subgroup of a finite subgroup has nonzero order. -/
private theorem simpleProductOrder_natCard_ne_zero {K X : Subgroup α} [Finite X] (hKX : K ≤ X) :
    Nat.card K ≠ 0 := by
  intro h0
  have h := simpleProductOrder_natCard_eq hKX
  rw [h0, zero_mul] at h
  exact (Nat.card_pos (α := X)).ne' h

/-- `[F : K] = |F| / |K|` for `K ≤ F` with `K` finite. -/
private theorem simpleProductOrder_relIndex_eq_div {K F : Subgroup α} (hKF : K ≤ F)
    (hK : Nat.card K ≠ 0) : K.relIndex F = Nat.card F / Nat.card K := by
  rw [simpleProductOrder_natCard_eq hKF, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hK)]

/-- A subgroup of a finite subgroup is finite. -/
private theorem simpleProductOrder_finite_of_le {S G : Subgroup α} [Finite G] (hSG : S ≤ G) :
    Finite S :=
  Finite.of_injective _ (Subgroup.inclusion_injective hSG)

/-- **`X/K ≅ Alt(t)` gives `[X : K] = t!/2`** (for `t ≥ 2`), with the isomorphism given as in
`AltFactors.IsAltMod`: a surjection `X → Alt(t)` with kernel `K`. -/
theorem relIndex_eq_factorial_div_two {K X : Subgroup α} {t : ℕ} (ht : 2 ≤ t)
    (hA : ∃ ψ : X →* alternatingGroup (Fin t), Function.Surjective ψ ∧ ψ.ker = K.subgroupOf X) :
    K.relIndex X = t ! / 2 := by
  obtain ⟨ψ, hψ, hk⟩ := hA
  have : Nontrivial (Fin t) := Fin.nontrivial_iff_two_le.2 ht
  rw [Subgroup.relIndex, ← hk, Subgroup.index_ker, MonoidHom.range_eq_top.2 hψ, Subgroup.card_top,
    nat_card_alternatingGroup, Nat.card_fin]

end Generalities

/-! ### The induced maps `F/K → X/K` -/

section InclusionMod

/-- The homomorphism `F/K → X/K` induced by the inclusion `F ≤ X` (quotients of the subtype groups
by `K`, which is assumed normal in both). -/
def inclusionMod (K : Subgroup α) {F X : Subgroup α} (hFX : F ≤ X) [(K.subgroupOf F).Normal]
    [(K.subgroupOf X).Normal] : F ⧸ K.subgroupOf F →* X ⧸ K.subgroupOf X :=
  QuotientGroup.map _ _ (Subgroup.inclusion hFX) fun x hx => by
    rw [Subgroup.mem_comap, Subgroup.mem_subgroupOf, Subgroup.coe_inclusion]
    exact hx

/-- `inclusionMod` on cosets. -/
theorem inclusionMod_mk (K : Subgroup α) {F X : Subgroup α} (hFX : F ≤ X)
    [(K.subgroupOf F).Normal] [(K.subgroupOf X).Normal] (x : F) :
    inclusionMod K hFX (x : F ⧸ K.subgroupOf F) =
      (Subgroup.inclusion hFX x : X ⧸ K.subgroupOf X) :=
  QuotientGroup.map_mk _ _ _ _ x

/-- `inclusionMod` is injective: an element of `F` whose image in `X/K` is trivial lies in `K`. -/
theorem inclusionMod_injective (K : Subgroup α) {F X : Subgroup α} (hFX : F ≤ X)
    [(K.subgroupOf F).Normal] [(K.subgroupOf X).Normal] :
    Function.Injective (inclusionMod K hFX) := by
  intro a b hab
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective a
  obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective b
  rw [inclusionMod_mk, inclusionMod_mk, QuotientGroup.eq, Subgroup.mem_subgroupOf] at hab
  rw [QuotientGroup.eq, Subgroup.mem_subgroupOf]
  simpa using hab

/-- Subgroups `F, F'` of `X` that commute modulo `K` have commuting images in `X/K`. -/
theorem inclusionMod_commute {K F F' X : Subgroup α} (hFX : F ≤ X) (hF'X : F' ≤ X)
    [(K.subgroupOf F).Normal] [(K.subgroupOf F').Normal] [(K.subgroupOf X).Normal]
    (hc : CommuteMod K F F') (x : F ⧸ K.subgroupOf F) (y : F' ⧸ K.subgroupOf F') :
    Commute (inclusionMod K hFX x) (inclusionMod K hF'X y) := by
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective y
  rw [inclusionMod_mk, inclusionMod_mk]
  show _ * _ = _ * _
  rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq, Subgroup.mem_subgroupOf]
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_inclusion]
  convert hc.symm _ (F'.inv_mem b.2) _ (F.inv_mem a.2) using 1
  group

end InclusionMod

/-! ### The order formula for direct products modulo `K` -/

namespace IsSimpleProductMod

variable {K X : Subgroup α} {𝓕 : Set (Subgroup α)}

/-- **The step of the order formula**: `[X : K] = [F : K] [K ⊔ ∏_{F' ≠ F} F' : K]` for a factor
`F`. By the second isomorphism theorem (`F ⊴ X`), `[X : F] = [Y : Y ∩ F]` for
`Y = K ⊔ ∏_{F' ≠ F} F'`, and `Y ∩ F = K` by independence. -/
theorem relIndex_eq_mul (h : IsSimpleProductMod K X 𝓕) {F : Subgroup α} (hF : F ∈ 𝓕) :
    K.relIndex X = K.relIndex F * K.relIndex (K ⊔ sSup (𝓕 \ {F})) := by
  have hX : (K ⊔ sSup (𝓕 \ {F})) ⊔ F = X := by
    rw [sup_comm]
    exact h.sup_sup_sSup_sdiff hF
  have hYF := simpleProductOrder_le_normalizer (h.normalIn_of_mem hF).2 (h.sup_sSup_sdiff_le F)
  rw [← Subgroup.relIndex_mul_relIndex K F X (h.base_lt hF).le (h.le_of_mem hF), ← hX,
    simpleProductOrder_relIndex_sup hYF, ← Subgroup.inf_relIndex_right F,
    h.inf_sup_sSup_sdiff hF]

/-- **The order formula, index form**, for any finset `s` enumerating the factors:
`[X : K] = ∏_{F ∈ s} [F : K]`. -/
theorem relIndex_eq_prod_of_coe_eq (h : IsSimpleProductMod K X 𝓕) (s : Finset (Subgroup α))
    (hs : (s : Set (Subgroup α)) = 𝓕) : K.relIndex X = ∏ F ∈ s, K.relIndex F := by
  classical
  subst hs
  induction s using Finset.induction_on generalizing X with
  | empty =>
    rw [Finset.prod_empty, ← h.sup_eq, Finset.coe_empty, sSup_empty, sup_bot_eq,
      Subgroup.relIndex_self]
  | insert a s ha ih =>
    have haF : a ∈ ((insert a s : Finset (Subgroup α)) : Set (Subgroup α)) := by simp
    have hsd : ((insert a s : Finset (Subgroup α)) : Set (Subgroup α)) \ {a} = s := by
      rw [Finset.coe_insert, Set.insert_sdiff_self_of_notMem (fun h' => ha (Finset.mem_coe.1 h'))]
    have h' := h.sdiff a
    rw [hsd] at h'
    rw [h.relIndex_eq_mul haF, Finset.prod_insert ha, hsd, ih h']

/-- **The order formula, index form**: `[X : K] = ∏_{F ∈ 𝓕} [F : K]`. -/
theorem relIndex_eq_prod (h : IsSimpleProductMod K X 𝓕) :
    K.relIndex X = ∏ F ∈ h.finite.toFinset, K.relIndex F :=
  h.relIndex_eq_prod_of_coe_eq _ h.finite.coe_toFinset

/-- **The order formula, index form**, as a finite product over the set `𝓕`. -/
theorem relIndex_eq_finprod (h : IsSimpleProductMod K X 𝓕) :
    K.relIndex X = ∏ᶠ F ∈ 𝓕, K.relIndex F := by
  rw [h.relIndex_eq_prod, ← finprod_mem_coe_finset, h.finite.coe_toFinset]

/-- **Sub-products**: for `𝓕' ⊆ 𝓕` enumerated by a finset `s`,
`[K ⊔ ∏_{F ∈ 𝓕'} F : K] = ∏_{F ∈ s} [F : K]` (in Lemma 10: `|S_B| = ∏_{i∈I_B} |S_i|`). -/
theorem relIndex_sup_sSup_eq_prod (h : IsSimpleProductMod K X 𝓕) {𝓕' : Set (Subgroup α)}
    (h' : 𝓕' ⊆ 𝓕) (s : Finset (Subgroup α)) (hs : (s : Set (Subgroup α)) = 𝓕') :
    K.relIndex (K ⊔ sSup 𝓕') = ∏ F ∈ s, K.relIndex F :=
  (h.subset h').relIndex_eq_prod_of_coe_eq s hs

/-- **The order formula** for any finset `s` enumerating the factors:
`|X| = |K| ∏_{F ∈ s} (|F| / |K|)`. -/
theorem natCard_eq_mul_prod_of_coe_eq [Finite X] (h : IsSimpleProductMod K X 𝓕)
    (s : Finset (Subgroup α)) (hs : (s : Set (Subgroup α)) = 𝓕) :
    Nat.card X = Nat.card K * ∏ F ∈ s, (Nat.card F / Nat.card K) := by
  have hK := simpleProductOrder_natCard_ne_zero h.normalIn.1
  rw [simpleProductOrder_natCard_eq h.normalIn.1, h.relIndex_eq_prod_of_coe_eq s hs]
  congr 1
  refine Finset.prod_congr rfl fun F hF => simpleProductOrder_relIndex_eq_div ?_ hK
  rw [← hs] at h
  exact (h.base_lt hF).le

/-- **The order formula** (Lemma 10, `|S| = ∏_{i∈I} |S_i|` modulo `K`):
`|X| = |K| ∏_{F ∈ 𝓕} (|F| / |K|)`. -/
theorem natCard_eq_mul_prod [Finite X] (h : IsSimpleProductMod K X 𝓕) :
    Nat.card X = Nat.card K * ∏ F ∈ h.finite.toFinset, (Nat.card F / Nat.card K) :=
  h.natCard_eq_mul_prod_of_coe_eq _ h.finite.coe_toFinset

/-- **The order formula**, as a finite product over the set `𝓕`. -/
theorem natCard_eq_mul_finprod [Finite X] (h : IsSimpleProductMod K X 𝓕) :
    Nat.card X = Nat.card K * ∏ᶠ F ∈ 𝓕, (Nat.card F / Nat.card K) := by
  rw [h.natCard_eq_mul_prod, ← finprod_mem_coe_finset, h.finite.coe_toFinset]

/-- **The order formula, quotient form**: `|X| / |K| = ∏_{F ∈ 𝓕} (|F| / |K|)`. -/
theorem natCard_div_eq_prod [Finite X] (h : IsSimpleProductMod K X 𝓕) :
    Nat.card X / Nat.card K = ∏ F ∈ h.finite.toFinset, (Nat.card F / Nat.card K) := by
  rw [h.natCard_eq_mul_prod, Nat.mul_div_cancel_left _
    (Nat.pos_of_ne_zero (simpleProductOrder_natCard_ne_zero h.normalIn.1))]

/-- **Distinct factors divide**: for distinct factors `T i ∈ 𝓕`, `i ∈ I_A`,
`∏_{i∈I_A} [T i : K]` divides `[X : K]`. -/
theorem prod_relIndex_dvd (h : IsSimpleProductMod K X 𝓕) {ι : Type*} (IA : Finset ι)
    (T : ι → Subgroup α) (hT : ∀ i ∈ IA, T i ∈ 𝓕) (hinj : Set.InjOn T IA) :
    ∏ i ∈ IA, K.relIndex (T i) ∣ K.relIndex X := by
  classical
  rw [← Finset.prod_image hinj, h.relIndex_eq_prod]
  refine Finset.prod_dvd_prod_of_subset _ _ _ fun F hF => ?_
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hF
  exact h.finite.mem_toFinset.2 (hT i hi)

/-- **Distinct factors divide `|G|`**: for distinct factors `T i ∈ 𝓕`, `i ∈ I_A`, and `X ≤ G`,
`∏_{i∈I_A} [T i : K]` divides `[G : K]`, which divides `|G|`. -/
theorem prod_relIndex_dvd_natCard (h : IsSimpleProductMod K X 𝓕) {G : Subgroup α} (hXG : X ≤ G)
    {ι : Type*} (IA : Finset ι) (T : ι → Subgroup α) (hT : ∀ i ∈ IA, T i ∈ 𝓕)
    (hinj : Set.InjOn T IA) : ∏ i ∈ IA, K.relIndex (T i) ∣ Nat.card G :=
  ((h.prod_relIndex_dvd IA T hT hinj).trans
    (Dvd.intro _ (Subgroup.relIndex_mul_relIndex K X G h.normalIn.1 hXG))).trans
    (Subgroup.relIndex_dvd_card K G)

/-! ### The section form -/

/-- `K` is normal in `X`, as a subgroup of the subtype group `X`. -/
theorem normal_subgroupOf (h : IsSimpleProductMod K X 𝓕) : (K.subgroupOf X).Normal :=
  (normalIn_iff_normal_subgroupOf h.normalIn.1).1 h.normalIn

/-- `K` is normal in each factor, as a subgroup of the subtype group. -/
theorem normal_subgroupOf_of_mem (h : IsSimpleProductMod K X 𝓕) {F : Subgroup α} (hF : F ∈ 𝓕) :
    (K.subgroupOf F).Normal :=
  (normalIn_iff_normal_subgroupOf (h.base_lt hF).le).1
    ⟨(h.base_lt hF).le, fun a ha => h.normalizes a (h.le_of_mem hF ha)⟩

variable {ι : Type*} [Fintype ι]

/-- **The section form**: for distinct factors `T i ∈ 𝓕` (`i` in a finite type), the homomorphism
`∏_i (T i / K) → X/K` induced by the inclusions `T i ≤ X` (`inclusionMod`), defined because the
images of distinct factors commute (`CommuteMod`). It is injective (`piQuotientHom_injective`), and
bijective when the `T i` enumerate `𝓕` (`piQuotientHom_bijective`). -/
def piQuotientHom (h : IsSimpleProductMod K X 𝓕) (T : ι → Subgroup α) (hT : ∀ i, T i ∈ 𝓕)
    (hinj : Function.Injective T) [(K.subgroupOf X).Normal] [∀ i, (K.subgroupOf (T i)).Normal] :
    ((i : ι) → T i ⧸ K.subgroupOf (T i)) →* X ⧸ K.subgroupOf X :=
  MonoidHom.noncommPiCoprod (fun i => inclusionMod K (h.le_of_mem (hT i)))
    fun i j hij => inclusionMod_commute _ _ (h.family.commuteMod _ (hT i) _ (hT j) (hinj.ne hij))

/-- `piQuotientHom` on the `i`-th factor is `inclusionMod`. -/
theorem piQuotientHom_mulSingle [DecidableEq ι] (h : IsSimpleProductMod K X 𝓕)
    (T : ι → Subgroup α) (hT : ∀ i, T i ∈ 𝓕) (hinj : Function.Injective T)
    [(K.subgroupOf X).Normal] [∀ i, (K.subgroupOf (T i)).Normal] (i : ι)
    (y : T i ⧸ K.subgroupOf (T i)) :
    h.piQuotientHom T hT hinj (Pi.mulSingle i y) = inclusionMod K (h.le_of_mem (hT i)) y :=
  MonoidHom.noncommPiCoprod_mulSingle (fun i => inclusionMod K (h.le_of_mem (hT i))) i y

/-- **The section form is injective**: the components are injective (`inclusionMod_injective`)
and their ranges are independent: the range of `T i / K` meets the image of
`K ⊔ ∏_{F ≠ T i} F` trivially, since `T i ∩ (K ⊔ ∏_{F ≠ T i} F) = K` (`inf_sup_sSup_sdiff`). -/
theorem piQuotientHom_injective (h : IsSimpleProductMod K X 𝓕) (T : ι → Subgroup α)
    (hT : ∀ i, T i ∈ 𝓕) (hinj : Function.Injective T) [(K.subgroupOf X).Normal]
    [∀ i, (K.subgroupOf (T i)).Normal] : Function.Injective (h.piQuotientHom T hT hinj) := by
  refine MonoidHom.injective_noncommPiCoprod_of_iSupIndep _ ?_ fun i => inclusionMod_injective K _
  rw [iSupIndep_def]
  intro i
  have hle : (⨆ j, ⨆ (_ : j ≠ i), (inclusionMod K (h.le_of_mem (hT j))).range) ≤
      ((K ⊔ sSup (𝓕 \ {T i})).subgroupOf X).map (QuotientGroup.mk' (K.subgroupOf X)) := by
    refine iSup₂_le fun j hj => ?_
    rintro _ ⟨y, rfl⟩
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective y
    rw [inclusionMod_mk]
    refine Subgroup.mem_map.2 ⟨Subgroup.inclusion (h.le_of_mem (hT j)) b, ?_, rfl⟩
    rw [Subgroup.mem_subgroupOf, Subgroup.coe_inclusion]
    exact (le_sup_of_le_right (le_sSup ⟨hT j, fun hji => hj (hinj hji)⟩) :
      T j ≤ K ⊔ sSup (𝓕 \ {T i})) b.2
  refine Disjoint.mono_right hle ?_
  rw [Subgroup.disjoint_def]
  rintro _ ⟨x, rfl⟩ hxC
  obtain ⟨c, hc, hcx⟩ := Subgroup.mem_map.1 hxC
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
  rw [inclusionMod_mk] at hcx ⊢
  rw [QuotientGroup.mk'_apply, QuotientGroup.eq, Subgroup.mem_subgroupOf] at hcx
  rw [Subgroup.mem_subgroupOf] at hc
  rw [QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf, Subgroup.coe_inclusion]
  have hca : (c : α)⁻¹ * a ∈ K := by simpa using hcx
  have haY : (a : α) ∈ K ⊔ sSup (𝓕 \ {T i}) := by
    have := (K ⊔ sSup (𝓕 \ {T i})).mul_mem hc ((le_sup_left : K ≤ K ⊔ sSup (𝓕 \ {T i})) hca)
    simpa using this
  rw [← h.inf_sup_sSup_sdiff (hT i)]
  exact ⟨a.2, haY⟩

/-- **The section form** (existence): for distinct factors `T i ∈ 𝓕`, some injective homomorphism
maps `∏_i (T i / K)` into `X/K`. -/
theorem exists_injective_piQuotient (h : IsSimpleProductMod K X 𝓕) (T : ι → Subgroup α)
    (hT : ∀ i, T i ∈ 𝓕) (hinj : Function.Injective T) [(K.subgroupOf X).Normal]
    [∀ i, (K.subgroupOf (T i)).Normal] :
    ∃ f : ((i : ι) → T i ⧸ K.subgroupOf (T i)) →* X ⧸ K.subgroupOf X, Function.Injective f :=
  ⟨h.piQuotientHom T hT hinj, h.piQuotientHom_injective T hT hinj⟩

/-- **`X/K` is the internal direct product of the `F/K`**: if the distinct factors `T i` enumerate
`𝓕` and `X` is finite, `piQuotientHom` is bijective (injective between groups of the same order,
by the order formula). -/
theorem piQuotientHom_bijective [Finite X] (h : IsSimpleProductMod K X 𝓕) (T : ι → Subgroup α)
    (hT : ∀ i, T i ∈ 𝓕) (hinj : Function.Injective T) (hsurj : ∀ F ∈ 𝓕, ∃ i, T i = F)
    [(K.subgroupOf X).Normal] [∀ i, (K.subgroupOf (T i)).Normal] :
    Function.Bijective (h.piQuotientHom T hT hinj) := by
  classical
  have : Finite (X ⧸ K.subgroupOf X) := inferInstance
  refine (h.piQuotientHom_injective T hT hinj).bijective_of_nat_card_le (le_of_eq ?_)
  have hs : ((Finset.univ.image T : Finset (Subgroup α)) : Set (Subgroup α)) = 𝓕 := by
    ext F
    simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range]
    exact ⟨fun ⟨i, hi⟩ => hi ▸ hT i, hsurj F⟩
  rw [Nat.card_pi]
  change K.relIndex X = ∏ i, K.relIndex (T i)
  rw [h.relIndex_eq_prod_of_coe_eq _ hs, Finset.prod_image (fun i _ j _ hij => hinj hij)]

end IsSimpleProductMod

/-! ### The factor list of `socleFactorsF` -/

namespace IsSimpleFactorList

variable {K S : Subgroup α} {Ts : List (Subgroup α)}

/-- **The order formula for a factor list, index form**: `[S : K] = ∏_{T ∈ Ts} [T : K]`. -/
theorem relIndex_eq_prod (h : IsSimpleFactorList K S Ts) :
    K.relIndex S = (Ts.map fun T => K.relIndex T).prod := by
  classical
  rw [h.isSimpleProductMod.relIndex_eq_prod_of_coe_eq Ts.toFinset (by ext; simp),
    List.prod_toFinset _ h.nodup]

/-- **The order formula for a factor list** (Lemma 10, `|S| = ∏_{i∈I} |S_i|` modulo `K`):
`|S| = |K| ∏_{T ∈ Ts} (|T| / |K|)`. -/
theorem natCard_eq_mul_prod [Finite S] (h : IsSimpleFactorList K S Ts) :
    Nat.card S = Nat.card K * (Ts.map fun T : Subgroup α => Nat.card T / Nat.card K).prod := by
  classical
  rw [h.isSimpleProductMod.natCard_eq_mul_prod_of_coe_eq Ts.toFinset (by ext; simp),
    List.prod_toFinset _ h.nodup]

/-- **The order formula for a factor list, quotient form**:
`|S| / |K| = ∏_{T ∈ Ts} (|T| / |K|)`. -/
theorem natCard_div_eq_prod [Finite S] (h : IsSimpleFactorList K S Ts) :
    Nat.card S / Nat.card K = (Ts.map fun T : Subgroup α => Nat.card T / Nat.card K).prod := by
  rw [h.natCard_eq_mul_prod, Nat.mul_div_cancel_left _
    (Nat.pos_of_ne_zero (simpleProductOrder_natCard_ne_zero h.base_normalIn.1))]

/-- For finite `S`, the quotient orders `|T| / |K|` of the listed factors are the indices
`[T : K]`. -/
private theorem map_div_eq_map_relIndex [Finite S] (h : IsSimpleFactorList K S Ts)
    {Ts' : List (Subgroup α)} (hs : Ts'.Sublist Ts) :
    (Ts'.map fun T : Subgroup α => Nat.card T / Nat.card K) = Ts'.map fun T => K.relIndex T :=
  List.map_congr_left fun T hT => (simpleProductOrder_relIndex_eq_div
    (h.isSimpleMod T (hs.subset hT)).1.le
    (simpleProductOrder_natCard_ne_zero h.base_normalIn.1)).symm

/-- **Sublists, index form**: for a sublist `Ts'` of the factors, `∏_{T ∈ Ts'} [T : K]` divides
`[S : K]`. -/
theorem prod_relIndex_dvd_of_sublist (h : IsSimpleFactorList K S Ts) {Ts' : List (Subgroup α)}
    (hs : Ts'.Sublist Ts) : (Ts'.map fun T => K.relIndex T).prod ∣ K.relIndex S := by
  rw [h.relIndex_eq_prod]
  exact (hs.map _).prod_dvd_prod

/-- **Sublists** (the alternating factors): for a sublist `Ts'` of the factors,
`∏_{T ∈ Ts'} (|T| / |K|)` divides `|S| / |K|`. -/
theorem prod_dvd_of_sublist [Finite S] (h : IsSimpleFactorList K S Ts) {Ts' : List (Subgroup α)}
    (hs : Ts'.Sublist Ts) :
    (Ts'.map fun T : Subgroup α => Nat.card T / Nat.card K).prod ∣ Nat.card S / Nat.card K := by
  rw [h.natCard_div_eq_prod]
  exact (hs.map _).prod_dvd_prod

/-- **Sublists divide `[G : K]`**: for a sublist `Ts'` of the factors and `S ≤ G`,
`∏_{T ∈ Ts'} (|T| / |K|)` divides `[G : K]`. -/
theorem prod_dvd_relIndex_of_sublist [Finite S] (h : IsSimpleFactorList K S Ts)
    {Ts' : List (Subgroup α)} (hs : Ts'.Sublist Ts) {G : Subgroup α} (hSG : S ≤ G) :
    (Ts'.map fun T : Subgroup α => Nat.card T / Nat.card K).prod ∣ K.relIndex G := by
  rw [h.map_div_eq_map_relIndex hs]
  exact (h.prod_relIndex_dvd_of_sublist hs).trans
    (Dvd.intro _ (Subgroup.relIndex_mul_relIndex K S G h.base_normalIn.1 hSG))

/-- **Sublists divide `|G| / |K|`**: for a sublist `Ts'` of the factors and `S ≤ G` with `G`
finite, `∏_{T ∈ Ts'} (|T| / |K|)` divides `|G| / |K|`. -/
theorem prod_dvd_natCard_div_of_sublist {G : Subgroup α} [Finite G]
    (h : IsSimpleFactorList K S Ts) {Ts' : List (Subgroup α)} (hs : Ts'.Sublist Ts) (hSG : S ≤ G) :
    (Ts'.map fun T : Subgroup α => Nat.card T / Nat.card K).prod ∣ Nat.card G / Nat.card K := by
  have := simpleProductOrder_finite_of_le hSG
  rw [← simpleProductOrder_relIndex_eq_div (h.base_normalIn.1.trans hSG)
    (simpleProductOrder_natCard_ne_zero (h.base_normalIn.1.trans hSG))]
  exact h.prod_dvd_relIndex_of_sublist hs hSG

/-- **Sublists divide the order of the matrix group**: for a sublist `Ts'` of the factors, `S ≤ G`,
and any group `G_M` whose order is divisible by `|G|` (in Lemma 10: the matrix group, whose
permutation image is `G`), `∏_{T ∈ Ts'} (|T| / |K|)` divides `|G_M|`. -/
theorem prod_dvd_natCard_of_sublist [Finite S] (h : IsSimpleFactorList K S Ts)
    {Ts' : List (Subgroup α)} (hs : Ts'.Sublist Ts) {G : Subgroup α} (hSG : S ≤ G)
    {β : Type*} [Group β] {Gm : Subgroup β} (hG : Nat.card G ∣ Nat.card Gm) :
    (Ts'.map fun T : Subgroup α => Nat.card T / Nat.card K).prod ∣ Nat.card Gm :=
  ((h.prod_dvd_relIndex_of_sublist hs hSG).trans (Subgroup.relIndex_dvd_card K G)).trans hG

/-- **Sublists divide the order of the matrix group**, for the permutation image: if `S` lies in
the image `ρ(G_M)` of a finite matrix group `G_M ≤ GL_d(ℤ)` under a homomorphism `ρ` (in the paper
the faithful action on `M/3M`; faithfulness is not needed here), then `∏_{T ∈ Ts'} (|T| / |K|)`
divides `|G_M|`. -/
theorem prod_dvd_natCard_of_sublist_of_le_map (h : IsSimpleFactorList K S Ts)
    {Ts' : List (Subgroup α)} (hs : Ts'.Sublist Ts) {d : ℕ} (Gm : Subgroup (GL (Fin d) ℤ))
    [Finite Gm] (ρ : GL (Fin d) ℤ →* α) (hSG : S ≤ Gm.map ρ) :
    (Ts'.map fun T : Subgroup α => Nat.card T / Nat.card K).prod ∣ Nat.card Gm := by
  have hne : Nat.card (Gm.map ρ) ≠ 0 := fun h0 =>
    (Nat.card_pos (α := Gm)).ne' (Nat.eq_zero_of_zero_dvd (h0 ▸ Subgroup.card_map_dvd Gm ρ))
  have := Nat.finite_of_card_ne_zero hne
  have := simpleProductOrder_finite_of_le hSG
  exact h.prod_dvd_natCard_of_sublist hs hSG (Subgroup.card_map_dvd Gm ρ)

/-- **Distinct listed factors divide**: for distinct listed factors `T i`, `i ∈ I_A`,
`∏_{i∈I_A} [T i : K]` divides `[S : K]`. -/
theorem prod_relIndex_dvd (h : IsSimpleFactorList K S Ts) {ι : Type*} (IA : Finset ι)
    (T : ι → Subgroup α) (hT : ∀ i ∈ IA, T i ∈ Ts) (hinj : Set.InjOn T IA) :
    ∏ i ∈ IA, K.relIndex (T i) ∣ K.relIndex S :=
  h.isSimpleProductMod.prod_relIndex_dvd IA T hT hinj

/-- `K` is normal in `S`, as a subgroup of the subtype group `S`. -/
theorem normal_subgroupOf (h : IsSimpleFactorList K S Ts) : (K.subgroupOf S).Normal :=
  h.isSimpleProductMod.normal_subgroupOf

/-- `K` is normal in each listed factor, as a subgroup of the subtype group. -/
theorem normal_subgroupOf_of_mem (h : IsSimpleFactorList K S Ts) {T : Subgroup α} (hT : T ∈ Ts) :
    (K.subgroupOf T).Normal :=
  h.isSimpleProductMod.normal_subgroupOf_of_mem hT

/-- **The section form for a factor list**: for distinct listed factors `T i` (`i` in a finite
type), some injective homomorphism maps `∏_i (T i / K)` into `S/K` (`piQuotientHom`). -/
theorem exists_injective_piQuotient (h : IsSimpleFactorList K S Ts) {ι : Type*} [Fintype ι]
    (T : ι → Subgroup α) (hT : ∀ i, T i ∈ Ts) (hinj : Function.Injective T)
    [(K.subgroupOf S).Normal] [∀ i, (K.subgroupOf (T i)).Normal] :
    ∃ f : ((i : ι) → T i ⧸ K.subgroupOf (T i)) →* S ⧸ K.subgroupOf S, Function.Injective f :=
  h.isSimpleProductMod.exists_injective_piQuotient T hT hinj

/-- **The section form for all listed factors**: some injective homomorphism maps
`∏_{i < |Ts|} (Ts[i] / K)` into `S/K`. -/
theorem exists_injective_piQuotient_fin (h : IsSimpleFactorList K S Ts)
    [hKS : (K.subgroupOf S).Normal] [hKT : ∀ i : Fin Ts.length, (K.subgroupOf Ts[i]).Normal] :
    ∃ f : ((i : Fin Ts.length) → Ts[i] ⧸ K.subgroupOf Ts[i]) →* S ⧸ K.subgroupOf S,
      Function.Injective f :=
  @exists_injective_piQuotient _ _ K S Ts h (Fin Ts.length) _ (fun i : Fin Ts.length => Ts[i])
    (fun i => List.getElem_mem _) (fun i j hij => Fin.ext ((h.nodup.getElem_inj_iff).1 hij)) hKS
    hKT

end IsSimpleFactorList

/-- **The order formula for the output of `socleFactorsF`**: with `R = ⟨gR⟩` the solvable radical
of `G = ⟨gG⟩`, `|S̃| = |R| ∏ᵢ (|S̃ᵢ| / |R|)` for the socle preimage `S̃` and the computed factor
preimages `S̃ᵢ = ⟨gTᵢ, R⟩`. -/
theorem natCard_socleMod_eq_mul_prod_socleFactorsF {N : ℕ} (O15 : QuotientSocleOracle)
    (O11 : QuotientChiefSeriesOracle) (O6 : QuotientCentralizerOracle)
    {gG gR : List (Equiv.Perm (Fin N))}
    (hR : IsSolvableRadicalMod ⊥ (closureList gG) (closureList gR)) :
    Nat.card (socleMod (closureList gR) (closureList gG)) = Nat.card (closureList gR) *
      ((socleFactorsF O15 O11 O6 gG gR).map fun gT =>
        Nat.card (preimageClosure gT gR) / Nat.card (closureList gR)).prod := by
  rw [(socleFactorsF_spec O15 O11 O6 hR).natCard_eq_mul_prod, List.map_map]
  rfl

/-! ### The degree bound for the alternating factors -/

namespace IsSimpleProductMod

variable {K X : Subgroup α} {𝓕 : Set (Subgroup α)}

/-- **Lemma 10, the degree bound for the alternating factors.** Let `X/K` be a direct product of
nonabelian simple groups (`IsSimpleProductMod K X 𝓕`) with `X ≤ G`, and let `G_M ≤ GL_d(ℤ)` be a
finite group whose order is divisible by `|G|` (in Lemma 10, `G` is the permutation image of the
matrix group `G_M`; `Subgroup.card_map_dvd`). If distinct factors `T i ∈ 𝓕`, `i ∈ I_A`, satisfy
`T i / K ≅ Alt(t i)` (as in `AltFactors.IsAltMod`) with `t i ≥ 7`, then `∑_{i∈I_A} t i ≤ 9d`:
`∏_{i∈I_A} t i!/2 = ∏_{i∈I_A} [T i : K]` divides `|G|`, hence `|G_M|`, and `sum_le_nine_mul`
applies. -/
theorem sum_le_nine_mul_of_isAlt (h : IsSimpleProductMod K X 𝓕) {G : Subgroup α} (hXG : X ≤ G)
    {d : ℕ} (Gm : Subgroup (GL (Fin d) ℤ)) [Finite Gm] (hG : Nat.card G ∣ Nat.card Gm)
    {ι : Type*} (IA : Finset ι) (T : ι → Subgroup α) (t : ι → ℕ) (hT : ∀ i ∈ IA, T i ∈ 𝓕)
    (hinj : Set.InjOn T IA) (ht : ∀ i ∈ IA, 7 ≤ t i)
    (hA : ∀ i ∈ IA, ∃ ψ : T i →* alternatingGroup (Fin (t i)),
      Function.Surjective ψ ∧ ψ.ker = K.subgroupOf (T i)) :
    ∑ i ∈ IA, t i ≤ 9 * d := by
  refine SingleExponentialLIP.sum_le_nine_mul Gm IA t ht ?_
  have hprod : ∏ i ∈ IA, (t i)! / 2 = ∏ i ∈ IA, K.relIndex (T i) :=
    Finset.prod_congr rfl fun i hi =>
      (relIndex_eq_factorial_div_two (by have := ht i hi; omega) (hA i hi)).symm
  rw [hprod]
  exact (h.prod_relIndex_dvd_natCard hXG IA T hT hinj).trans hG

end IsSimpleProductMod

namespace IsSimpleFactorList

variable {K S : Subgroup α} {Ts : List (Subgroup α)}

/-- **Lemma 10, the degree bound, for a factor list**: if distinct listed factors `T i`,
`i ∈ I_A`, satisfy `T i / K ≅ Alt(t i)` with `t i ≥ 7`, `S ≤ G`, and `|G|` divides the order of a
finite `G_M ≤ GL_d(ℤ)`, then `∑_{i∈I_A} t i ≤ 9d`. -/
theorem sum_le_nine_mul_of_isAlt (h : IsSimpleFactorList K S Ts) {G : Subgroup α} (hSG : S ≤ G)
    {d : ℕ} (Gm : Subgroup (GL (Fin d) ℤ)) [Finite Gm] (hG : Nat.card G ∣ Nat.card Gm)
    {ι : Type*} (IA : Finset ι) (T : ι → Subgroup α) (t : ι → ℕ) (hT : ∀ i ∈ IA, T i ∈ Ts)
    (hinj : Set.InjOn T IA) (ht : ∀ i ∈ IA, 7 ≤ t i)
    (hA : ∀ i ∈ IA, ∃ ψ : T i →* alternatingGroup (Fin (t i)),
      Function.Surjective ψ ∧ ψ.ker = K.subgroupOf (T i)) :
    ∑ i ∈ IA, t i ≤ 9 * d :=
  h.isSimpleProductMod.sum_le_nine_mul_of_isAlt hSG Gm hG IA T t hT hinj ht hA

/-- **Lemma 10, the degree bound, indexed as in `Algorithm/AltFactors.lean`**: for a factor list
`Ls.map f` (in Lemma 10, `Ls` the generator lists of the factors and `f gT = ⟨gT, R⟩`), indices
`I_A ⊆ Fin |Ls|` with `f Ls[i] / K ≅ Alt(t i)` and `t i ≥ 7`, `S ≤ G`, and `|G|` dividing the
order of a finite `G_M ≤ GL_d(ℤ)`, `∑_{i∈I_A} t i ≤ 9d`. -/
theorem sum_le_nine_mul_of_isAlt_map {β : Type*} {Ls : List β} {f : β → Subgroup α}
    (h : IsSimpleFactorList K S (Ls.map f)) {G : Subgroup α} (hSG : S ≤ G) {d : ℕ}
    (Gm : Subgroup (GL (Fin d) ℤ)) [Finite Gm] (hG : Nat.card G ∣ Nat.card Gm)
    (IA : Finset (Fin Ls.length)) (t : Fin Ls.length → ℕ) (ht : ∀ i ∈ IA, 7 ≤ t i)
    (hA : ∀ i ∈ IA, ∃ ψ : f Ls[i] →* alternatingGroup (Fin (t i)),
      Function.Surjective ψ ∧ ψ.ker = K.subgroupOf (f Ls[i])) :
    ∑ i ∈ IA, t i ≤ 9 * d := by
  refine h.sum_le_nine_mul_of_isAlt hSG Gm hG IA (fun i => f Ls[i]) t
    (fun i _ => List.mem_map_of_mem (List.getElem_mem _)) ?_ ht hA
  intro i _ j _ hij
  have hij' : (Ls.map f)[(i : ℕ)]'(by simp) = (Ls.map f)[(j : ℕ)]'(by simp) := by
    simpa only [List.getElem_map, Fin.getElem_fin] using hij
  exact Fin.ext ((h.nodup.getElem_inj_iff).1 hij')

/-- **Lemma 10, the degree bound, for a finite `G ≤ GL_d(ℤ)`**: if `S ≤ G` and distinct listed
factors `T i`, `i ∈ I_A`, satisfy `T i / K ≅ Alt(t i)` with `t i ≥ 7`, then
`∑_{i∈I_A} t i ≤ 9d`. -/
theorem sum_le_nine_mul_of_isAlt_of_le {d : ℕ} {K S : Subgroup (GL (Fin d) ℤ)}
    {Ts : List (Subgroup (GL (Fin d) ℤ))} (h : IsSimpleFactorList K S Ts)
    (G : Subgroup (GL (Fin d) ℤ)) [Finite G] (hSG : S ≤ G) {ι : Type*} (IA : Finset ι)
    (T : ι → Subgroup (GL (Fin d) ℤ)) (t : ι → ℕ) (hT : ∀ i ∈ IA, T i ∈ Ts)
    (hinj : Set.InjOn T IA) (ht : ∀ i ∈ IA, 7 ≤ t i)
    (hA : ∀ i ∈ IA, ∃ ψ : T i →* alternatingGroup (Fin (t i)),
      Function.Surjective ψ ∧ ψ.ker = K.subgroupOf (T i)) :
    ∑ i ∈ IA, t i ≤ 9 * d :=
  h.sum_le_nine_mul_of_isAlt hSG G dvd_rfl IA T t hT hinj ht hA

end IsSimpleFactorList

/-- **Lemma 10, the degree bound for the alternating factors of the socle**: let `K ⊴ G` with `G/K`
without nontrivial abelian normal subgroups (for `K` the solvable radical,
`NoAbelianNormalMod.of_isSolvableRadicalMod_bot`), and let `|G|` divide the order of a finite
`G_M ≤ GL_d(ℤ)` (for the permutation image `G = ρ(G_M)`, `Subgroup.card_map_dvd`). If distinct
simple factors `T i / K` of the socle of `G/K` (minimal normal subgroups of `S/K`), `i ∈ I_A`,
satisfy `T i / K ≅ Alt(t i)` with `t i ≥ 7`, then `∑_{i∈I_A} t i ≤ 9d`. -/
theorem sum_le_nine_mul_of_socleMod [Finite α] {K G : Subgroup α} (hKG : NormalIn K G)
    (hab : NoAbelianNormalMod K G) {d : ℕ} (Gm : Subgroup (GL (Fin d) ℤ)) [Finite Gm]
    (hG : Nat.card G ∣ Nat.card Gm) {ι : Type*} (IA : Finset ι) (T : ι → Subgroup α) (t : ι → ℕ)
    (hT : ∀ i ∈ IA, IsMinimalNormalMod K (socleMod K G) (T i)) (hinj : Set.InjOn T IA)
    (ht : ∀ i ∈ IA, 7 ≤ t i)
    (hA : ∀ i ∈ IA, ∃ ψ : T i →* alternatingGroup (Fin (t i)),
      Function.Surjective ψ ∧ ψ.ker = K.subgroupOf (T i)) :
    ∑ i ∈ IA, t i ≤ 9 * d :=
  (isSimpleProductMod_socleMod hKG hab).sum_le_nine_mul_of_isAlt (socleMod_le hKG) Gm hG IA T t
    hT hinj ht hA

end SingleExponentialLIP.Algorithm
