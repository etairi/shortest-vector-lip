import ShortestVectorLIP.Algorithm.AltFactors
import ShortestVectorLIP.Algorithm.PairStabilizer
import ShortestVectorLIP.Groups.SimpleProductOrder

/-!
# A faithful permutation action of small degree (Lemma 10, assembly at Level F)

Lemma 10 of the paper (*A faithful permutation action of small degree*, Section 4): "In
deterministic `2^{O(d)} poly(b)` time one can compute `J ≤ G`, a left transversal of size
`[G : J] ≤ 2^{O(d)}`, and a faithful action `ρ : J ↪ Sym(Ω)` with `|Ω| = O(d)`. The same bound
suffices to convert elements between the matrix and permutation representations of `J`."

This module composes the Level-F pieces of the proof (Lemma 9 and the modules `SocleFactors`,
`AltFactors`, `PairStabilizer`, `SimpleProductOrder`, `DegreeBound`) into one computable function
and proves its specification, with the explicit constants `[G : J] ≤ |T| ≤ 2^{24 d}` and
`|Ω| ≤ 17 d`. Running time is not treated here. Group elements are `GL (Fin d) ℤ`; the input is a
list `S` of `Q`-isometries of a positive definite `Q` and `G = ⟨S⟩`. Permutation-group
computations run on the images `permOf3 S` in `Sym(M/3M) = Sym(Fin (3^d))`, and are transported
back through Lemma 8 (`permOf3` is injective on `G`).

## The algorithm (`lemma10F`)

1. **Lemma 9** (`RadicalRemoval.removeRadical`): generators `Hg` of `H ≤ G` with `H ∩ R = 1`, for
   the solvable radical `R`, and a left transversal `T₁` of `G/H` with `|T₁| ≤ 3^{3d} 2^{3d}`. If
   the search fails (excluded by [HM16]), the harmless default `([], [])` is used.
2. **The socle factors** `S̃ᵢ/R` of `Ḡ = G/R` (`factorsF`: `socleFactorsF` on `permOf3 S`, with
   `R` from [KL90, P16(i)] as in Lemma 9).
3. **`I_A` and `I_B`** by the test `AltFactors.isAltTest` (`t ≥ 7` and `|Sᵢ| = t!/2`); `I_B` as the
   increasing index list `ibIdx` and as factor lists `ibGens`.
4. **`J = H_p`** (`jGensOf`: `PairStabilizer.pairStabGens` on `permOf3 Hg`, its programs evaluated
   on `Hg`), and the **transversal** of `G/J` (`transOf`: the products of `T₁` with the transversal
   of `H/J`, `PairStabilizer.pairTransversal`, its programs evaluated on `Hg`).
5. **The action** on `Ω = Ω_A ⊔ I_B = Fin (altTotal + |I_B|)` (`omegaSize`):
   `rhoF g = omegaPerm (permOf3 g)` acts on `Ω_A` by the bijections `β_{h,i}`
   (`AltFactors.altActionF`) and on `I_B` by conjugation of the factors
   (`AltFactors.factorPermF`, restricted to the invariant list `I_B` by `restrictPerm`), combined by
   `sumPerm` (`finSumFinEquiv`, `Equiv.Perm.sumCongr`). The output lists `perms = gens.map rhoF`.

## Main results

* `lemma10F_spec`: assuming `HalasiMaroti` ([HM16]), `GuralnickKantor` ([GK00]) and
  `RobinsonBound` ([Rob24]), and for oracles meeting their specifications ([KL90] P6, P11(iii),
  P15, P16; [LST26, Thm. 2.11]; constructive membership),
  `IsLemma10Output S (lemma10F … S) (rhoF … S)`: `J = ⟨gens⟩ ≤ G`; `ρ` is multiplicative and
  injective on `J` and `perms = gens.map ρ` (exactly the three fields of
  `IsFaithfulRep gens perms ρ` of `Algorithm/CanonTransporter.lean`, so
  `⟨h.map_mul, h.injOn, h.perms_eq⟩` is the adapter);
  `T ⊆ G`, every `g ∈ G` has `t⁻¹ g ∈ J` for some `t ∈ T`, distinct elements of `T` lie in distinct
  cosets, `|T| ≤ 2^{24 d}`; and `|Ω| ≤ 17 d`. Corollary: `relIndex_lemma10F_le`
  (`[G : J] ≤ 2^{24 d}`).
* Faithfulness: `eq_one_of_omegaPerm_eq_one` (permutation level, from
  `AltFactors.centralizesMod_of_altActionF_eq_one` and `PairStabilizer.eq_one_of_mem_pairStab`) and
  `rhoCore_injOn` (matrix level, with `eq_one_of_mem_map_radical`: Lemma 9's `H ∩ R = 1` passes to
  `M/3M`). Homomorphism: `omegaPerm_mul`, `rhoCore_mul` (on all of `G`).
* `I_B` is invariant under `G` (`isAltTest_factorPermF`, `factorPermF_mem_ibIdx_iff`,
  `exists_ibGens_conj`, the hypothesis `hinv` of `PairStabilizer`).
* The transversal: `transOf_spec`, through `mem_jGensOf_iff` (`J` is the preimage of `H_p`).
* The degree: `altTotal_le` (`Σ_{i∈I_A} tᵢ ≤ 9 d`, from
  `IsSimpleFactorList.sum_le_nine_mul_of_isAlt_map`), `two_pow_length_ibGens_le`
  (`2^{|I_B|} ≤ |S_B|`), `relIndex_ibGens_eq_prod` (`|S_B| = ∏_{i∈I_B} |Sᵢ|`), and
  `prod_relIndex_ibGens_le` (`|S_B| ≤ 60^{d−1} ≤ 240^d`, from `RobinsonBound`); hence
  `|I_B| ≤ 8 d` and `|Ω| ≤ 9 d + 8 d`, and `|T| ≤ 3^{3d} 2^{3d} |S_B|² ≤ 2^{24 d}`.
* **`F(E) ≤ R`** (the sentence "Since `F(E)` is solvable and normal in `E`, and `E/R ≃ S_B` has no
  nontrivial solvable normal subgroup, `F(E) ≤ R`"):
  `noAbelianNormalMod_of_isSimpleProductMod` and its quotient form
  `eq_bot_of_normal_of_isSimpleProductMod` (a direct product of nonabelian simple groups has no
  nontrivial abelian normal subgroup). For the nilpotent normal subgroup of Robinson's bound this
  suffices (`le_ker_of_isNilpotent_of_noAbelianNormal`, `Groups/DegreeBound.lean`: a nontrivial
  nilpotent normal subgroup of `E/R` would have a nontrivial centre).
* **Composition factors** (the sentence "Its composition factors come from `R` and the `Sᵢ` for
  `i ∈ I_B`. Thus none is alternating of degree greater than six", needed by Robinson's bound and
  not provided by the other modules): `compositionFactorsSatisfy_of_isSimpleProductMod` (for a
  direct product `X/K` of simple groups `F/K`, the composition factors of `X` are those of `K` and
  the `F/K`; by induction, with `normalIn_sup_sSup_sdiff`) and `compositionFactorsSatisfy_ibGens`
  (for `E = R ⊔ ∏_{i∈I_B} S̃ᵢ`); in `prod_relIndex_ibGens_le` it is transported to the matrix group
  `G ∩ permOf3⁻¹(E) ≅ E`.
* Generic tools: `mem_closureList_iff_map_mem` (membership through a homomorphism injective on
  `⟨S⟩`), `restrictPerm` with `get_restrictPerm`, `restrictPerm_mul`,
  `apply_eq_of_restrictPerm_eq_one`.

## Notes

* `T` is a left transversal in the sense of `RadicalRemoval.removeRadical_spec`: it covers the
  cosets and distinct listed elements lie in distinct cosets. The list itself is not claimed to be
  duplicate-free (Lemma 9's specification does not state it).
* The conversion from matrices to permutations is `rhoF` itself; the conversion back (constructive
  membership in `⟨perms⟩`, programs evaluated on `gens`) is provided for any `IsFaithfulRep` in
  `Algorithm/CanonTransporter.lean`.
* `PairStabilizer.transversalGJ_spec` (stated for a transversal `T₁` of permutations) is not used:
  the product of transversals is formed directly on matrices
  (`PairStabilizer.prodTransversal_spec`).
* The definitions are computable. As for `PermGroup.order` and the other Level-F modules, the axiom
  report for them also lists `Classical.choice` (from the oracle structure types and from proofs
  inside `List.Nodup.getEquiv`).

## Findings

No gap was found in the paper's argument for Lemma 10. The step "Its composition factors come from
`R` and the `Sᵢ` for `i ∈ I_B`" (a direct product of simple groups over a solvable normal subgroup)
and the step `F(E) ≤ R` are proved here; the identification of `I_B` uses that conjugation
preserves the alternating test in both directions.

## References (as in the paper's bibliography)

* [GK00] R. M. Guralnick and W. M. Kantor, *Probabilistic generation of finite simple groups*,
  J. Algebra 234(2) (2000), 743–792.
* [HM16] Z. Halasi and A. Maróti, *The minimal base size for a p-solvable linear group*, Proc.
  Amer. Math. Soc. 144 (2016), 3231–3242.
* [KL90] W. M. Kantor and E. M. Luks, *Computing in quotient groups*, 22nd ACM STOC (1990),
  524–534.
* [LST26] M. Levet, P. Srivastava and D. Thakkar, *Complexity of constructing minimal faithful
  permutation representations for Fitting-free groups*, arXiv:2501.16039v4 (2026).
* [Rob24] G. R. Robinson, *Bounding the order of complex linear groups and permutation groups with
  selected composition factors*, Trans. Amer. Math. Soc. 377(3) (2024), 2205–2230; full version
  arXiv:2303.06011v7.
-/

universe u

namespace ShortestVectorLIP.Algorithm.Lemma10

open Equiv

/-! ### Transport through a homomorphism injective on a generated subgroup -/

section Transport

variable {A B : Type*} [Group A] [Group B]

/-- For a homomorphism `φ` injective on `⟨S⟩` and a list `L` inside `⟨S⟩`, an element `g ∈ ⟨S⟩`
lies in `⟨L⟩` exactly when `φ g` lies in `⟨φ L⟩`. -/
theorem mem_closureList_iff_map_mem {φ : A →* B} {S L : List A}
    (hφ : Set.InjOn φ (closureList S)) (hL : ∀ x ∈ L, x ∈ closureList S) {g : A}
    (hg : g ∈ closureList S) : g ∈ closureList L ↔ φ g ∈ closureList (L.map φ) := by
  rw [← RadicalRemoval.map_closureList]
  constructor
  · exact Subgroup.mem_map_of_mem φ
  · intro h
    obtain ⟨x, hx, hxg⟩ := Subgroup.mem_map.1 h
    rwa [← hφ (AltFactors.closureList_le_iff.2 hL hx) hg hxg]

end Transport

/-! ### Restricting a permutation to an invariant list of points -/

section Restrict

variable {n : ℕ}

/-- **The restriction of a permutation to an invariant list of points**, as a permutation of the
positions: for `σ` mapping the points of the duplicate-free list `l` onto themselves,
`restrictPerm l hl σ` is the permutation of `Fin l.length` with
`l.get (restrictPerm l hl σ k) = σ (l.get k)` (`get_restrictPerm`); it is `1` if `σ` does not
preserve `l`. -/
def restrictPerm (l : List (Fin n)) (hl : l.Nodup) (σ : Perm (Fin n)) : Perm (Fin l.length) :=
  if h : ∀ x, σ x ∈ l ↔ x ∈ l then
    (List.Nodup.getEquiv l hl).symm.permCongr (σ.subtypePerm h)
  else 1

/-- The defining property of `restrictPerm`. -/
theorem get_restrictPerm {l : List (Fin n)} (hl : l.Nodup) {σ : Perm (Fin n)}
    (h : ∀ x, σ x ∈ l ↔ x ∈ l) (k : Fin l.length) :
    l.get (restrictPerm l hl σ k) = σ (l.get k) := by
  have key : ∀ y : {x // x ∈ l}, l.get ((List.Nodup.getEquiv l hl).symm y) = y := fun y => by
    rw [← List.Nodup.getEquiv_apply_coe l hl, Equiv.apply_symm_apply]
  rw [restrictPerm, dite_eq_left h, Equiv.permCongr_apply, Equiv.symm_symm, key,
    Perm.subtypePerm_apply]
  exact congrArg σ (List.Nodup.getEquiv_apply_coe l hl k)

/-- `restrictPerm` is multiplicative on permutations preserving the list. -/
theorem restrictPerm_mul {l : List (Fin n)} (hl : l.Nodup) {σ τ : Perm (Fin n)}
    (hσ : ∀ x, σ x ∈ l ↔ x ∈ l) (hτ : ∀ x, τ x ∈ l ↔ x ∈ l) :
    restrictPerm l hl (σ * τ) = restrictPerm l hl σ * restrictPerm l hl τ := by
  have hστ : ∀ x, (σ * τ) x ∈ l ↔ x ∈ l := fun x => by rw [Perm.mul_apply, hσ, hτ]
  refine Equiv.ext fun k => List.nodup_iff_injective_get.1 hl ?_
  rw [get_restrictPerm hl hστ]
  simp only [Perm.mul_apply]
  rw [get_restrictPerm hl hσ, get_restrictPerm hl hτ]

/-- A permutation preserving the list whose restriction is trivial fixes every point of the
list. -/
theorem apply_eq_of_restrictPerm_eq_one {l : List (Fin n)} (hl : l.Nodup) {σ : Perm (Fin n)}
    (h : ∀ x, σ x ∈ l ↔ x ∈ l) (h1 : restrictPerm l hl σ = 1) {x : Fin n} (hx : x ∈ l) :
    σ x = x := by
  obtain ⟨k, rfl⟩ := List.get_of_mem hx
  rw [← get_restrictPerm hl h, h1, Perm.one_apply]

end Restrict

/-! ### Composition factors of a direct product of simple sections -/

section CompositionFactors

variable {α : Type u} [Group α]

/-- In a direct product `X/K` of simple groups `F/K`, the product of the factors other than `F`
is normal in `X`: it is the centralizer of `F/K` in `X/K` (`mem_sup_sSup_sdiff_iff`), and `F/K` is
normal. -/
theorem normalIn_sup_sSup_sdiff {K X : Subgroup α} {𝓕 : Set (Subgroup α)}
    (h : IsSimpleProductMod K X 𝓕) {F : Subgroup α} (hF : F ∈ 𝓕) :
    NormalIn (K ⊔ sSup (𝓕 \ {F})) X := by
  refine ⟨h.sup_sSup_sdiff_le F, fun g hg x hx => ?_⟩
  rw [h.mem_sup_sSup_sdiff_iff hF] at hx ⊢
  refine ⟨X.mul_mem (X.mul_mem hg hx.1) (X.inv_mem hg), fun b hb => ?_⟩
  have hb' : g⁻¹ * b * g⁻¹⁻¹ ∈ F := (h.normalIn_of_mem hF).2 g⁻¹ (X.inv_mem hg) b hb
  convert h.normalIn.2 g hg _ (hx.2 _ hb') using 1
  group

/-- **Composition factors of a direct product of simple sections** (Lemma 10: "Its composition
factors come from `R` and the `Sᵢ` for `i ∈ I_B`"). Let `X/K` be the direct product of the simple
groups `F/K`, `F ∈ 𝓕` (`IsSimpleProductMod`), and let `P` be a property of groups invariant under
isomorphism. If every composition factor of `K` has `P`, and every group `Q` onto which some
`F ∈ 𝓕` maps with kernel `K` (that is, `Q ≅ F/K`) has `P`, then every composition factor of `X`
has `P`. By induction on `𝓕`: `X' = K ⊔ ∏_{F' ≠ F} F'` is normal in `X` with `X/X' ≅ F/K` simple
(`CompositionFactorsSatisfy.of_normal`, `CompositionFactorsSatisfy.of_isSimpleGroup`). -/
theorem compositionFactorsSatisfy_of_isSimpleProductMod
    {P : ∀ (Q : Type u) [Group Q], Prop}
    (hP : ∀ (Q Q' : Type u) [Group Q] [Group Q'], (Q ≃* Q') → P Q → P Q')
    {K X : Subgroup α} {𝓕 : Set (Subgroup α)} (h : IsSimpleProductMod K X 𝓕)
    (hK : CompositionFactorsSatisfy K P)
    (hF : ∀ F ∈ 𝓕, ∀ (Q : Type u) [Group Q] (ψ : F →* Q), Function.Surjective ψ →
      ψ.ker = K.subgroupOf F → P Q) :
    CompositionFactorsSatisfy X P := by
  classical
  obtain ⟨s, rfl⟩ : ∃ s : Finset (Subgroup α), (s : Set (Subgroup α)) = 𝓕 :=
    ⟨h.finite.toFinset, h.finite.coe_toFinset⟩
  induction s using Finset.induction_on generalizing X with
  | empty =>
    have hX : K = X := by
      rw [← h.sup_eq, Finset.coe_empty, sSup_empty, sup_bot_eq]
    exact hK.of_mulEquiv hP (MulEquiv.subgroupCongr hX)
  | insert F s hFs ih =>
    have hFmem : F ∈ ((insert F s : Finset (Subgroup α)) : Set (Subgroup α)) := by simp
    have hsd : ((insert F s : Finset (Subgroup α)) : Set (Subgroup α)) \ {F} = s := by
      rw [Finset.coe_insert,
        Set.insert_sdiff_self_of_notMem (fun h' => hFs (Finset.mem_coe.1 h'))]
    have h' : IsSimpleProductMod K (K ⊔ sSup (s : Set (Subgroup α))) s := by
      have := h.sdiff F
      rwa [hsd] at this
    have ihX' : CompositionFactorsSatisfy (K ⊔ sSup (s : Set (Subgroup α)) : Subgroup α) P :=
      ih h' fun F' hF' => hF F' (by
        rw [Finset.coe_insert]
        exact Set.mem_insert_of_mem _ hF')
    have hX'X : K ⊔ sSup (s : Set (Subgroup α)) ≤ X := by
      have := h.sup_sSup_sdiff_le F
      rwa [hsd] at this
    have hX'n : NormalIn (K ⊔ sSup (s : Set (Subgroup α))) X := by
      have := normalIn_sup_sSup_sdiff h hFmem
      rwa [hsd] at this
    have : ((K ⊔ sSup (s : Set (Subgroup α))).subgroupOf X).Normal :=
      (normalIn_iff_normal_subgroupOf hX'X).1 hX'n
    have hFX : F ≤ X := h.le_of_mem hFmem
    let φ : F →* X ⧸ (K ⊔ sSup (s : Set (Subgroup α))).subgroupOf X :=
      (QuotientGroup.mk' _).comp (Subgroup.inclusion hFX)
    have hinf : F ⊓ (K ⊔ sSup (s : Set (Subgroup α))) = K := by
      have := h.inf_sup_sSup_sdiff hFmem
      rwa [hsd] at this
    have hker : φ.ker = K.subgroupOf F := by
      ext f
      rw [MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
        QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf, Subgroup.mem_subgroupOf,
        Subgroup.coe_inclusion]
      constructor
      · intro hf
        rw [← hinf]
        exact ⟨f.2, hf⟩
      · intro hf
        exact (le_sup_left : K ≤ K ⊔ sSup (s : Set (Subgroup α))) hf
    have hsurj : Function.Surjective φ := by
      intro q
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
      have hxX : (x : α) ∈ ((F ⊔ (K ⊔ sSup (s : Set (Subgroup α))) : Subgroup α) : Set α) := by
        have := h.sup_sup_sSup_sdiff hFmem
        rw [hsd] at this
        rw [this]
        exact x.2
      rw [Subgroup.coe_mul_of_right_le_normalizer_left F _
        (hX'X.trans (RadicalRemoval.le_normalizer_of_normalIn (h.normalIn_of_mem hFmem)))] at hxX
      obtain ⟨f, hf, y, hy, hfy⟩ := Set.mem_mul.1 hxX
      refine ⟨⟨f, hf⟩, ?_⟩
      rw [MonoidHom.comp_apply, QuotientGroup.mk'_apply, QuotientGroup.eq,
        Subgroup.mem_subgroupOf]
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_inclusion]
      rw [← hfy, inv_mul_cancel_left]
      exact hy
    have hrange : IsSimpleGroup φ.range :=
      PairStabilizer.isSimpleGroup_range_of_isSimpleMod φ hker (h.family.isSimpleMod F hFmem)
    have : IsSimpleGroup (X ⧸ (K ⊔ sSup (s : Set (Subgroup α))).subgroupOf X) :=
      ((MulEquiv.subgroupCongr (MonoidHom.range_eq_top.2 hsurj)).trans
        Subgroup.topEquiv).symm.isSimpleGroup
    refine CompositionFactorsSatisfy.of_normal hP
      ((K ⊔ sSup (s : Set (Subgroup α))).subgroupOf X) ?_ ?_
    · exact ihX'.of_mulEquiv hP (Subgroup.subgroupOfEquivOfLe hX'X).symm
    · exact CompositionFactorsSatisfy.of_isSimpleGroup hP (hF F hFmem _ φ hsurj hker)

end CompositionFactors

/-! ### No abelian normal subgroups in a direct product of nonabelian simple sections -/

section NoAbelianNormal

variable {α : Type u} [Group α]

/-- **A direct product of nonabelian simple groups has no nontrivial abelian normal subgroup**
(Lemma 10: "`E/R ≃ S_B` has no nontrivial solvable normal subgroup", for abelian ones). Let `X/K`
be the direct product of the nonabelian simple groups `F/K`, `F ∈ 𝓕`. A normal subgroup `A/K` of
`X/K` is the product of the factors it contains (`IsSimpleProductMod.eq_sup_sSup_of_normalIn`). If
`A/K` is abelian, it contains no factor, since the factors are nonabelian, so `A = K`. -/
theorem noAbelianNormalMod_of_isSimpleProductMod {K X : Subgroup α} {𝓕 : Set (Subgroup α)}
    (h : IsSimpleProductMod K X 𝓕) : NoAbelianNormalMod K X := by
  intro A hKA hA hc
  refine (h.eq_sup_sSup_of_normalIn hA hKA).symm.le.trans (sup_le le_rfl (sSup_le fun F hF => ?_))
  obtain ⟨a, ha, b, hb, hab⟩ := h.family.isNonabelianMod F hF.1
  exact absurd (hc a (hF.2 ha) b (hF.2 hb)) hab

/-- **`X ⧸ K` has no nontrivial abelian normal subgroup**, for a direct product `X/K` of nonabelian
simple groups, stated for Mathlib's quotient group `X ⧸ K` (the form that
`natCard_le_two_hundred_forty_pow_of_surjective_of_robinsonBound` takes). The preimage in `α` of an
abelian normal subgroup of `X ⧸ K` is normal in `X`, contains `K` and is abelian modulo `K`, so it
is `K` (`noAbelianNormalMod_of_isSimpleProductMod`). -/
theorem eq_bot_of_normal_of_isSimpleProductMod {K X : Subgroup α} {𝓕 : Set (Subgroup α)}
    (h : IsSimpleProductMod K X 𝓕) [(K.subgroupOf X).Normal]
    (A : Subgroup (X ⧸ K.subgroupOf X)) (hA : A.Normal) (hc : IsMulCommutative A) : A = ⊥ := by
  set π : X →* X ⧸ K.subgroupOf X := QuotientGroup.mk' (K.subgroupOf X) with hπ
  have hπ1 : ∀ x : X, π x = 1 ↔ (x : α) ∈ K := fun x => by
    rw [← MonoidHom.mem_ker, hπ, QuotientGroup.ker_mk', Subgroup.mem_subgroupOf]
  -- the preimage `B` of `A` in `α`
  set B : Subgroup α := (A.comap π).map X.subtype
  have hKX : K ≤ X := h.normalIn.1
  have hKB : K ≤ B := fun k hk => ⟨⟨k, hKX hk⟩, by
    show π ⟨k, hKX hk⟩ ∈ A
    rw [(hπ1 ⟨k, hKX hk⟩).2 hk]
    exact A.one_mem, rfl⟩
  have hBn : NormalIn B X := by
    refine ⟨?_, fun g hg b hb => ?_⟩
    · rintro _ ⟨x, -, rfl⟩
      exact x.2
    · obtain ⟨x, hx, rfl⟩ := hb
      refine ⟨⟨g, hg⟩ * x * ⟨g, hg⟩⁻¹, ?_, rfl⟩
      show π (⟨g, hg⟩ * x * ⟨g, hg⟩⁻¹) ∈ A
      rw [map_mul, map_mul, map_inv]
      exact hA.conj_mem (π x) hx (π ⟨g, hg⟩)
  have hBc : CommuteMod K B B := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    have hxy : π x * π y = π y * π x :=
      congrArg Subtype.val ((isMulCommutative_iff.1 hc) ⟨π x, hx⟩ ⟨π y, hy⟩)
    have h1 : π (x * y * x⁻¹ * y⁻¹) = 1 := by
      rw [map_mul, map_mul, map_mul, map_inv, map_inv, hxy]
      group
    simpa using (hπ1 _).1 h1
  have hBK := noAbelianNormalMod_of_isSimpleProductMod h B hKB hBn hBc
  rw [eq_bot_iff]
  intro q hq
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (K.subgroupOf X) q
  rw [Subgroup.mem_bot]
  exact (hπ1 x).2 (hBK ⟨x, hq, rfl⟩)

end NoAbelianNormal

/-! ### The action on `Ω = Ω_A ⊔ I_B` (permutation level) -/

section Omega

variable {N : ℕ} (M : MembershipOracle) (OL : SimpleQuotientRepOracle)
  (Ts : List (List (Perm (Fin N)))) (gR : List (Perm (Fin N)))

/-- **`I_B`**: the indices `i` of the factors `S̃ᵢ/R` failing the alternating test
(`AltFactors.isAltTest`), in increasing order. -/
def ibIdx : List (Fin Ts.length) :=
  (List.finRange Ts.length).filter fun i =>
    !AltFactors.isAltTest M OL (AltFactors.factorGens Ts gR i) gR

/-- `I_B` has no repetition. -/
theorem nodup_ibIdx : (ibIdx M OL Ts gR).Nodup :=
  (List.nodup_finRange _).filter _

/-- The generator lists of the factors of `I_B` (the index convention of
`PairStabilizer.sublist_map_getElem`). -/
def ibGens : List (List (Perm (Fin N))) :=
  (ibIdx M OL Ts gR).map fun i => Ts[i]

/-- The generator lists of the factors of `I_A` (those passing the alternating test). -/
def iaGens : List (List (Perm (Fin N))) :=
  ((List.finRange Ts.length).filter fun i =>
    AltFactors.isAltTest M OL (AltFactors.factorGens Ts gR i) gR).map fun i => Ts[i]

/-- The action on `I_B` induced by a permutation of the factor indices (`restrictPerm`), as a
permutation of the positions `Fin |I_B|`. -/
def ibPerm (σ : Perm (Fin Ts.length)) : Perm (Fin (ibIdx M OL Ts gR).length) :=
  restrictPerm (ibIdx M OL Ts gR) (nodup_ibIdx M OL Ts gR) σ

/-- **The action on `Ω = Ω_A ⊔ I_B`** (Lemma 10: "Define `Ω = (⊔_{i∈I_A} Ωᵢ) ⊔ I_B` with `J`
acting by the `β_{h,i}` and by conjugation on factor indices"): the action `β` of
`AltFactors.altActionF` on `Ω_A = Fin altTotal`, and the conjugation action on the factor indices
(`AltFactors.factorPermF`) restricted to `I_B`, combined on `Fin (altTotal + |I_B|)` by
`sumPerm`. -/
def omegaPerm (h : Perm (Fin N)) :
    Perm (Fin (AltFactors.altTotal M OL Ts gR + (ibIdx M OL Ts gR).length)) :=
  sumPerm (AltFactors.altActionF M OL Ts gR h)
    (ibPerm M OL Ts gR (AltFactors.factorPermF M Ts gR h))

variable {M OL Ts gR} {gG : List (Perm (Fin N))} {Sg : Subgroup (Perm (Fin N))}

/-- Membership in `I_B`. -/
theorem mem_ibIdx_iff {i : Fin Ts.length} :
    i ∈ ibIdx M OL Ts gR ↔
      AltFactors.isAltTest M OL (AltFactors.factorGens Ts gR i) gR = false := by
  simp [ibIdx]

/-- Membership in the index list of `I_A`. -/
theorem mem_filter_isAltTest_iff {i : Fin Ts.length} :
    i ∈ (List.finRange Ts.length).filter (fun i =>
      AltFactors.isAltTest M OL (AltFactors.factorGens Ts gR i) gR) ↔
      AltFactors.isAltTest M OL (AltFactors.factorGens Ts gR i) gR = true := by
  simp

/-- **Conjugation preserves the alternating test** (in both directions): for `h ∈ G`, the factor
`hi` passes the test exactly when `i` does. -/
theorem isAltTest_factorPermF (hs : AltFactors.Setup gG gR Sg Ts) {h : Perm (Fin N)}
    (hh : h ∈ closureList gG) (i : Fin Ts.length) :
    AltFactors.isAltTest M OL (AltFactors.factorGens Ts gR (AltFactors.factorPermF M Ts gR h i))
      gR = AltFactors.isAltTest M OL (AltFactors.factorGens Ts gR i) gR := by
  rw [AltFactors.coe_factorPermF hs hh]
  cases hA : AltFactors.isAltTest M OL (AltFactors.factorGens Ts gR i) gR with
  | true => exact AltFactors.isAltTest_factorIndex hs hh hA
  | false =>
    cases hB : AltFactors.isAltTest M OL
        (AltFactors.factorGens Ts gR (AltFactors.factorIndex M Ts gR h i)) gR with
    | false => rfl
    | true =>
      have h' := AltFactors.isAltTest_factorIndex hs (inv_mem hh) hB
      rw [← AltFactors.factorIndex_mul hs (inv_mem hh) hh, inv_mul_cancel,
        AltFactors.factorIndex_one hs, hA] at h'
      exact absurd h' Bool.false_ne_true

/-- **`I_B` is invariant under conjugation by `G`.** -/
theorem factorPermF_mem_ibIdx_iff (hs : AltFactors.Setup gG gR Sg Ts) {h : Perm (Fin N)}
    (hh : h ∈ closureList gG) (x : Fin Ts.length) :
    AltFactors.factorPermF M Ts gR h x ∈ ibIdx M OL Ts gR ↔ x ∈ ibIdx M OL Ts gR := by
  rw [mem_ibIdx_iff, mem_ibIdx_iff, isAltTest_factorPermF hs hh]

/-- **The action on `Ω` is a homomorphism on `G`.** -/
theorem omegaPerm_mul (hs : AltFactors.Setup gG gR Sg Ts) {g h : Perm (Fin N)}
    (hg : g ∈ closureList gG) (hh : h ∈ closureList gG) :
    omegaPerm M OL Ts gR (g * h) = omegaPerm M OL Ts gR g * omegaPerm M OL Ts gR h := by
  unfold omegaPerm ibPerm
  rw [AltFactors.altActionF_mul hs hg hh, AltFactors.factorPermF_mul hs hg hh,
    restrictPerm_mul _ (factorPermF_mem_ibIdx_iff hs hg) (factorPermF_mem_ibIdx_iff hs hh),
    sumPerm_mul]

/-- **The kernel of the action on `Ω`**: an element of `G` acting trivially on `Ω` acts trivially
on `Ω_A` and fixes every index of `I_B`. -/
theorem altActionF_eq_one_of_omegaPerm_eq_one (hs : AltFactors.Setup gG gR Sg Ts)
    {h : Perm (Fin N)} (hh : h ∈ closureList gG) (h1 : omegaPerm M OL Ts gR h = 1) :
    AltFactors.altActionF M OL Ts gR h = 1 ∧
      ∀ i ∈ ibIdx M OL Ts gR, AltFactors.factorPermF M Ts gR h i = i := by
  obtain ⟨h1a, h1b⟩ := sumPerm_inj.1 (h1.trans sumPerm_one.symm)
  exact ⟨h1a, fun i hi =>
    apply_eq_of_restrictPerm_eq_one _ (factorPermF_mem_ibIdx_iff hs hh) h1b hi⟩

/-- `I_B` as factor lists is a sublist of the factor list. -/
theorem ibGens_sublist : (ibGens M OL Ts gR).Sublist Ts :=
  PairStabilizer.sublist_map_getElem List.filter_sublist

/-- Every factor lies in `I_A` or in `I_B`. -/
theorem mem_iaGens_or_mem_ibGens {gT : List (Perm (Fin N))} (hgT : gT ∈ Ts) :
    gT ∈ iaGens M OL Ts gR ∨ gT ∈ ibGens M OL Ts gR := by
  obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hgT
  cases hA : AltFactors.isAltTest M OL (AltFactors.factorGens Ts gR ⟨n, hn⟩) gR
  · exact Or.inr (List.mem_map.2 ⟨⟨n, hn⟩, mem_ibIdx_iff.2 hA, rfl⟩)
  · exact Or.inl (List.mem_map.2 ⟨⟨n, hn⟩, mem_filter_isAltTest_iff.2 hA, rfl⟩)

/-- **`H` permutes the factors of `I_B`** (the hypothesis `hinv` of `PairStabilizer`): for `h ∈ G`
and a factor `S̃ᵢ` of `I_B`, `h S̃ᵢ h⁻¹` is a factor of `I_B`. -/
theorem exists_ibGens_conj (hs : AltFactors.Setup gG gR Sg Ts) {h : Perm (Fin N)}
    (hh : h ∈ closureList gG) {gT : List (Perm (Fin N))} (hgT : gT ∈ ibGens M OL Ts gR) :
    ∃ gT' ∈ ibGens M OL Ts gR,
      preimageClosure gT' gR = (preimageClosure gT gR).map (MulAut.conj h).toMonoidHom := by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hgT
  exact ⟨Ts[AltFactors.factorPermF M Ts gR h i],
    List.mem_map.2 ⟨_, (factorPermF_mem_ibIdx_iff hs hh i).2 hi, rfl⟩,
    AltFactors.factorPermF_spec hs hh i⟩

/-- **Faithfulness** (Lemma 10: "An element in the kernel centralizes each `Sᵢ` for `i ∈ I_A` by
faithfulness of `αᵢ`. For `i ∈ I_B` it fixes `i` and hence fixes its ordered generating pair. It
therefore centralizes `S`, and is the identity in `H`"), assuming [GK00]. Let `R = ⟨gR⟩` be the
solvable radical of `G = ⟨gG⟩` (through `NoAbelianNormalMod`), `Ts` the simple factors of the
socle of `G/R` (`Setup`), and `H = ⟨gH⟩ ≤ G` with `H ∩ R = 1`. An element of
`J = PairStabilizer.pairStab` acting trivially on `Ω` is `1`. -/
theorem eq_one_of_omegaPerm_eq_one (hGK : GuralnickKantor.{0})
    (hs : AltFactors.Setup gG gR (socleMod (closureList gR) (closureList gG)) Ts)
    (hab : NoAbelianNormalMod (closureList gR) (closureList gG)) {gH : List (Perm (Fin N))}
    (hHG : closureList gH ≤ closureList gG)
    (hHR : ∀ g ∈ closureList gH, g ∈ closureList gR → g = 1) {h : Perm (Fin N)}
    (hJ : h ∈ PairStabilizer.pairStab M OL gR gH (ibGens M OL Ts gR))
    (h1 : omegaPerm M OL Ts gR h = 1) : h = 1 := by
  have hHRn : Normalizes (closureList gH) (closureList gR) := fun a ha => hs.normalIn.2 a (hHG ha)
  have hhG : h ∈ closureList gG := hHG (PairStabilizer.pairStab_le M OL _ hHRn hJ)
  obtain ⟨hA1, hfix⟩ := altActionF_eq_one_of_omegaPerm_eq_one hs hhG h1
  refine PairStabilizer.eq_one_of_mem_pairStab hGK M OL (IA := iaGens M OL Ts gR) hs.normalIn hab
    hs.factors (fun gT hgT => mem_iaGens_or_mem_ibGens hgT) ibGens_sublist hHG hHR hJ ?_ ?_
  · intro gT hgT
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hgT
    exact AltFactors.centralizesMod_of_altActionF_eq_one hs hhG hA1
      (mem_filter_isAltTest_iff.1 hi)
  · intro gT hgT
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hgT
    exact (AltFactors.factorPermF_spec (M := M) hs hhG i).symm.trans
      (congrArg (fun j : Fin Ts.length => preimageClosure Ts[j] gR) (hfix i hi))

end Omega

/-! ### `S_B`: order, number of factors, composition factors (permutation level) -/

section SB

variable {N : ℕ} {M : MembershipOracle} {OL : SimpleQuotientRepOracle}
  {Ts : List (List (Perm (Fin N)))} {gR gG : List (Perm (Fin N))} {Sg : Subgroup (Perm (Fin N))}

/-- The preimage `E = R ⊔ ∏_{i ∈ I_B} S̃ᵢ` of `S_B` is, modulo `R`, the direct product of the
factors of `I_B`. -/
theorem isSimpleProductMod_ibGens (hs : AltFactors.Setup gG gR Sg Ts) :
    IsSimpleProductMod (closureList gR)
      (closureList gR ⊔ sSup {T | T ∈ (ibGens M OL Ts gR).map fun gT => preimageClosure gT gR})
      {T | T ∈ (ibGens M OL Ts gR).map fun gT => preimageClosure gT gR} :=
  hs.factors.isSimpleProductMod.subset fun _ hT => (ibGens_sublist.map _).subset hT

/-- **`|S_B| = ∏_{i ∈ I_B} |Sᵢ|`**: `[E : R] = ∏_{i ∈ I_B} [S̃ᵢ : R]`. -/
theorem relIndex_ibGens_eq_prod (hs : AltFactors.Setup gG gR Sg Ts) :
    (closureList gR).relIndex
        (closureList gR ⊔ sSup {T | T ∈ (ibGens M OL Ts gR).map fun gT => preimageClosure gT gR}) =
      ((ibGens M OL Ts gR).map fun gT =>
        (closureList gR).relIndex (preimageClosure gT gR)).prod := by
  classical
  have hnd : ((ibGens M OL Ts gR).map fun gT => preimageClosure gT gR).Nodup :=
    hs.factors.nodup.sublist (ibGens_sublist.map _)
  rw [hs.factors.isSimpleProductMod.relIndex_sup_sSup_eq_prod
      (fun _ hT => (ibGens_sublist.map _).subset hT)
      ((ibGens M OL Ts gR).map fun gT => preimageClosure gT gR).toFinset (List.coe_toFinset _),
    List.prod_toFinset _ hnd, List.map_map]
  rfl

/-- **`|I_B| ≤ log₂ |S_B|`**: `2^{|I_B|} ≤ ∏_{i ∈ I_B} [S̃ᵢ : R]`, as every factor is
nontrivial. -/
theorem two_pow_length_ibGens_le (hs : AltFactors.Setup gG gR Sg Ts) :
    2 ^ (ibGens M OL Ts gR).length ≤
      ((ibGens M OL Ts gR).map fun gT =>
        (closureList gR).relIndex (preimageClosure gT gR)).prod := by
  have h := List.pow_length_le_prod
    ((ibGens M OL Ts gR).map fun gT => (closureList gR).relIndex (preimageClosure gT gR)) 2
    (fun r hr => by
      obtain ⟨gT, hgT, rfl⟩ := List.mem_map.1 hr
      have hsimp := hs.factors.isSimpleMod _ (List.mem_map_of_mem (ibGens_sublist.subset hgT))
      have h1 : (closureList gR).relIndex (preimageClosure gT gR) ≠ 1 := by
        rw [Ne, Subgroup.relIndex_eq_one]
        exact hsimp.1.not_ge
      have h0 : (closureList gR).relIndex (preimageClosure gT gR) ≠ 0 :=
        Subgroup.index_ne_zero_of_finite
      omega)
  rwa [List.length_map] at h

/-- **The composition factors of `E`** (Lemma 10: "Let `E` be the preimage of `S_B` in `G`. Its
composition factors come from `R` and the `Sᵢ` for `i ∈ I_B`. Thus none is alternating of degree
greater than six"): for `R` solvable, no composition factor of `E = R ⊔ ∏_{i ∈ I_B} S̃ᵢ` is
alternating of degree greater than six. A factor of `I_B` fails the test, so it is not
`≅ Alt(t)` with `t ≥ 7` (`AltFactors.isAltTest_factor_iff_exists`). -/
theorem compositionFactorsSatisfy_ibGens (hs : AltFactors.Setup gG gR Sg Ts)
    [Group.IsSolvable (closureList gR)] :
    CompositionFactorsSatisfy
      (closureList gR ⊔ sSup {T | T ∈ (ibGens M OL Ts gR).map fun gT => preimageClosure gT gR} :
        Subgroup (Perm (Fin N))) (NotAlternatingAbove 6) := by
  refine compositionFactorsSatisfy_of_isSimpleProductMod (fun _ _ _ _ e hQ => hQ.of_mulEquiv e)
    (isSimpleProductMod_ibGens hs)
    (CompositionFactorsSatisfy.notAlternatingAbove_of_isSolvable (by norm_num)) ?_
  intro F hF Q _ ψ hψ hker m hm
  refine ⟨fun e => ?_⟩
  have hF' : F ∈ (ibGens M OL Ts gR).map fun gT => preimageClosure gT gR := hF
  obtain ⟨gT, hgT, rfl⟩ := List.mem_map.1 hF'
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hgT
  have htrue : AltFactors.isAltTest M OL (AltFactors.factorGens Ts gR i) gR = true :=
    (AltFactors.isAltTest_factor_iff_exists hs i).2 ⟨m, hm,
      (e : Q →* alternatingGroup (Fin m)).comp ψ, e.surjective.comp hψ,
      (MonoidHom.ker_mulEquiv_comp ψ e).trans hker⟩
  rw [mem_ibIdx_iff.1 hi] at htrue
  exact Bool.false_ne_true htrue

end SB

/-! ### Lemma 10 at Level F -/

section MatrixDefs

variable {d : ℕ} (M : MembershipOracle) (P16 : QuotientSolvableRadicalOracle)
  (O15 : QuotientSocleOracle) (O11 : QuotientChiefSeriesOracle) (O6 : QuotientCentralizerOracle)
  (OL : SimpleQuotientRepOracle)

/-- **The simple factors of the socle of `Ḡ = G/R`** (Lemma 10, first paragraph), as generator
lists modulo `R`: `socleFactorsF` on the permutation images `permOf3 S` of `G` on `M/3M`, with
`R` from [KL90, P16(i)] as in Lemma 9 (`RadicalRemoval.radicalPerms`). -/
def factorsF (S : List (GL (Fin d) ℤ)) : List (List (Perm (Fin (3 ^ d)))) :=
  socleFactorsF O15 O11 O6 (S.map permOf3) (RadicalRemoval.radicalPerms P16 S)

/-- **`|Ω| = Σ_{i ∈ I_A} tᵢ + |I_B|`**, the degree of the action of Lemma 10. -/
abbrev omegaSize (S : List (GL (Fin d) ℤ)) : ℕ :=
  AltFactors.altTotal M OL (factorsF P16 O15 O11 O6 S) (RadicalRemoval.radicalPerms P16 S) +
    (ibIdx M OL (factorsF P16 O15 O11 O6 S) (RadicalRemoval.radicalPerms P16 S)).length

/-- **The action `ρ` of Lemma 10** on `Ω = Fin |Ω|`, for every `g ∈ GL_d(ℤ)`: the action
`omegaPerm` (on `Ω_A` by the `β_{h,i}`, on `I_B` by conjugation of the factors) of the
permutation `permOf3 g` of `M/3M`. It is a homomorphism on `G = ⟨S⟩` (`rhoCore_mul`) and faithful
on `J` (`rhoCore_injOn`). -/
def rhoCore (S : List (GL (Fin d) ℤ)) (g : GL (Fin d) ℤ) :
    Perm (Fin (omegaSize M P16 O15 O11 O6 OL S)) :=
  omegaPerm M OL (factorsF P16 O15 O11 O6 S) (RadicalRemoval.radicalPerms P16 S) (permOf3 g)

/-- **Generators of `J`** as matrices: the generators of `J = H_p` computed on `M/3M`
(`PairStabilizer.pairStabGens`, with programs over the permutation images of the generators `Hg`
of `H`), converted by evaluating their programs on `Hg`. -/
def jGensOf (gR : List (Perm (Fin (3 ^ d)))) (Ts : List (List (Perm (Fin (3 ^ d)))))
    (Hg : List (GL (Fin d) ℤ)) : List (GL (Fin d) ℤ) :=
  (PairStabilizer.pairStabGens M OL gR (Hg.map permOf3) (ibGens M OL Ts gR)).map
    fun x => SLP.eval Hg x.2

/-- **The left transversal of `G/J`** as matrices (Lemma 10: "Multiply the two transversals to
obtain one for `G/J`"): the products `t₁ t₂` of the transversal `T₁` of `G/H` (Lemma 9) and the
transversal of `H/J` (`PairStabilizer.pairTransversal`, programs evaluated on `Hg`). -/
def transOf (gR : List (Perm (Fin (3 ^ d)))) (Ts : List (List (Perm (Fin (3 ^ d)))))
    (Hg T₁ : List (GL (Fin d) ℤ)) : List (GL (Fin d) ℤ) :=
  PairStabilizer.prodTransversal T₁
    ((PairStabilizer.pairTransversal M OL gR (Hg.map permOf3) (ibGens M OL Ts gR)).map
      fun t => SLP.eval Hg t.2)

end MatrixDefs

/-- **The output of Lemma 10**: the degree `m = |Ω|`, generators `gens` of `J ≤ G` (matrices),
their images `perms` in `Sym(Fin m)`, and a left transversal `T` of `G/J` (matrices). -/
structure Lemma10Out (d : ℕ) where
  /-- The degree `|Ω|`. -/
  m : ℕ
  /-- Generators of `J`. -/
  gens : List (GL (Fin d) ℤ)
  /-- The images of the generators under `ρ`. -/
  perms : List (Perm (Fin m))
  /-- A left transversal of `G/J`. -/
  T : List (GL (Fin d) ℤ)

section Main

variable {d : ℕ} (M : MembershipOracle) (P16 : QuotientSolvableRadicalOracle)
  (O15 : QuotientSocleOracle) (O11 : QuotientChiefSeriesOracle) (O6 : QuotientCentralizerOracle)
  (OL : SimpleQuotientRepOracle)

/-- **Lemma 10** (*A faithful permutation action of small degree*), Level F. From generators `S`
of `G` (`Q`-isometries): `H` and the transversal `T₁` of `G/H` by Lemma 9
(`RadicalRemoval.removeRadical`; on failure, impossible under [HM16], the empty lists), the
socle factors `Ts` of `G/R` (`factorsF`), `J = H_p` (`jGensOf`), the transversal of `G/J`
(`transOf`), the degree `|Ω|` (`omegaSize`) and the images of the generators of `J` under `ρ`
(`rhoCore`). Specification: `lemma10F_spec`. -/
def lemma10F (S : List (GL (Fin d) ℤ)) : Lemma10Out d :=
  let HT := (RadicalRemoval.removeRadical M P16 S).getD ([], [])
  { m := omegaSize M P16 O15 O11 O6 OL S
    gens := jGensOf M OL (RadicalRemoval.radicalPerms P16 S) (factorsF P16 O15 O11 O6 S) HT.1
    perms := (jGensOf M OL (RadicalRemoval.radicalPerms P16 S) (factorsF P16 O15 O11 O6 S)
      HT.1).map (rhoCore M P16 O15 O11 O6 OL S)
    T := transOf M OL (RadicalRemoval.radicalPerms P16 S) (factorsF P16 O15 O11 O6 S) HT.1 HT.2 }

/-- **The faithful action `ρ : J ↪ Sym(Ω)` of Lemma 10**, `Ω = Fin (lemma10F … S).m`, computed
for every matrix (`rhoCore`). -/
def rhoF (S : List (GL (Fin d) ℤ)) (g : GL (Fin d) ℤ) :
    Perm (Fin (lemma10F M P16 O15 O11 O6 OL S).m) :=
  rhoCore M P16 O15 O11 O6 OL S g

end Main

/-- **The specification of Lemma 10** for an output `out` and a map `ρ` on `G = ⟨S⟩`:
`J = ⟨out.gens⟩ ≤ G`; `ρ` is multiplicative and injective on `J` with `out.perms` the images of the
generators (the three fields of `IsFaithfulRep out.gens out.perms ρ` of
`Algorithm/CanonTransporter.lean`); `out.T` is a left transversal of `G/J` (contained in `G`,
covering, distinct cosets) with `|T| ≤ 2^{24 d}`; and `|Ω| ≤ 17 d`. -/
structure IsLemma10Output {d : ℕ} (S : List (GL (Fin d) ℤ)) (out : Lemma10Out d)
    (ρ : GL (Fin d) ℤ → Perm (Fin out.m)) : Prop where
  /-- `J ≤ G`. -/
  gens_mem : ∀ g ∈ out.gens, g ∈ closureList S
  /-- `ρ` is multiplicative on `J`. -/
  map_mul : ∀ x ∈ closureList out.gens, ∀ y ∈ closureList out.gens, ρ (x * y) = ρ x * ρ y
  /-- `ρ` is injective on `J` (the action is faithful). -/
  injOn : Set.InjOn ρ (closureList out.gens)
  /-- `perms` lists the images of the generators. -/
  perms_eq : out.perms = out.gens.map ρ
  /-- `T ⊆ G`. -/
  T_mem : ∀ t ∈ out.T, t ∈ closureList S
  /-- `T` covers the left cosets of `J` in `G`. -/
  T_cover : ∀ g ∈ closureList S, ∃ t ∈ out.T, t⁻¹ * g ∈ closureList out.gens
  /-- Distinct elements of `T` lie in distinct cosets. -/
  T_distinct : ∀ t ∈ out.T, ∀ t' ∈ out.T, t⁻¹ * t' ∈ closureList out.gens → t = t'
  /-- `|T| ≤ 2^{24 d}`. -/
  T_length : out.T.length ≤ 2 ^ (24 * d)
  /-- `|Ω| ≤ 17 d`. -/
  m_le : out.m ≤ 17 * d

/-! ### Correctness -/

section Facts

variable {d : ℕ} {Q : Matrix (Fin d) (Fin d) ℚ}

/-- Lemma 8 on `G = ⟨S⟩`: `permOf3` is injective on `G`. -/
theorem injOn_permOf3_closureList (hQ : Q.PosDef) {S : List (GL (Fin d) ℤ)}
    (hS : ∀ s ∈ S, IsQIsometry Q s) : Set.InjOn (permOf3 (d := d)) (closureList S) :=
  (permOf3_injOn hQ).mono fun _ hg => closure_le_aut hS hg

/-- `G = ⟨S⟩` is finite. -/
theorem finite_closureList (hQ : Q.PosDef) {S : List (GL (Fin d) ℤ)}
    (hS : ∀ s ∈ S, IsQIsometry Q s) : Finite (closureList S) := by
  have := finite_aut hQ
  exact Finite.of_injective _ (Subgroup.inclusion_injective (closure_le_aut hS))

/-- The permutation image of an element of `⟨S⟩` lies in `⟨permOf3 S⟩`. -/
theorem permOf3_mem_closureList {S : List (GL (Fin d) ℤ)} {g : GL (Fin d) ℤ}
    (hg : g ∈ closureList S) : permOf3 g ∈ closureList (S.map permOf3) := by
  rw [← RadicalRemoval.map_closureList]
  exact Subgroup.mem_map_of_mem _ hg

/-- `⟨Hg⟩ ≤ ⟨S⟩` passes to the permutation images. -/
theorem closureList_map_permOf3_le {Hg S : List (GL (Fin d) ℤ)}
    (h : closureList Hg ≤ closureList S) :
    closureList (Hg.map permOf3) ≤ closureList (S.map permOf3) := by
  rw [← RadicalRemoval.map_closureList, ← RadicalRemoval.map_closureList]
  exact Subgroup.map_mono h

/-- **The standing hypotheses of `AltFactors`** hold for the computed socle factors. -/
theorem setup_factorsF (P16 : QuotientSolvableRadicalOracle) (O15 : QuotientSocleOracle)
    (O11 : QuotientChiefSeriesOracle) (O6 : QuotientCentralizerOracle)
    (S : List (GL (Fin d) ℤ)) :
    AltFactors.Setup (S.map permOf3) (RadicalRemoval.radicalPerms P16 S)
      (socleMod (closureList (RadicalRemoval.radicalPerms P16 S)) (closureList (S.map permOf3)))
      (factorsF P16 O15 O11 O6 S) :=
  AltFactors.Setup.of_radicalOracle P16 O15 O11 O6 (S.map permOf3)

variable (M : MembershipOracle) (P16 : QuotientSolvableRadicalOracle) (O15 : QuotientSocleOracle)
  (O11 : QuotientChiefSeriesOracle) (O6 : QuotientCentralizerOracle)
  (OL : SimpleQuotientRepOracle)

/-- **`ρ` is a homomorphism on `G`.** -/
theorem rhoCore_mul (S : List (GL (Fin d) ℤ)) {x y : GL (Fin d) ℤ} (hx : x ∈ closureList S)
    (hy : y ∈ closureList S) :
    rhoCore M P16 O15 O11 O6 OL S (x * y) =
      rhoCore M P16 O15 O11 O6 OL S x * rhoCore M P16 O15 O11 O6 OL S y := by
  unfold rhoCore
  rw [map_mul]
  exact omegaPerm_mul (setup_factorsF P16 O15 O11 O6 S) (permOf3_mem_closureList hx)
    (permOf3_mem_closureList hy)

/-- The permutation images of the generators of `J` are the generators computed on `M/3M`. -/
theorem map_permOf3_jGensOf (gR : List (Perm (Fin (3 ^ d)))) (Ts : List (List (Perm (Fin (3 ^ d)))))
    (Hg : List (GL (Fin d) ℤ)) :
    (jGensOf M OL gR Ts Hg).map permOf3 =
      (PairStabilizer.pairStabGens M OL gR (Hg.map permOf3) (ibGens M OL Ts gR)).map Prod.fst := by
  rw [jGensOf, List.map_map]
  refine List.map_congr_left fun x hx => ?_
  rw [Function.comp_apply, permOf3_eval]
  exact PairStabilizer.eval_pairStabGens M OL gR _ _ x hx

/-- `J ≤ H`. -/
theorem closureList_jGensOf_le (gR : List (Perm (Fin (3 ^ d))))
    (Ts : List (List (Perm (Fin (3 ^ d))))) (Hg : List (GL (Fin d) ℤ)) :
    closureList (jGensOf M OL gR Ts Hg) ≤ closureList Hg := by
  rw [AltFactors.closureList_le_iff]
  intro x hx
  obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
  exact SLP.eval_mem_closure _ _

/-- **`J` is the preimage of `H_p`**: for `H ≤ G`, an element `g ∈ G` lies in `J` exactly when
its permutation image lies in the stabilizer computed on `M/3M` (Lemma 8). -/
theorem mem_jGensOf_iff (hQ : Q.PosDef) {S : List (GL (Fin d) ℤ)}
    (hS : ∀ s ∈ S, IsQIsometry Q s) (gR : List (Perm (Fin (3 ^ d))))
    (Ts : List (List (Perm (Fin (3 ^ d))))) {Hg : List (GL (Fin d) ℤ)}
    (hHG : closureList Hg ≤ closureList S) {g : GL (Fin d) ℤ} (hg : g ∈ closureList S) :
    g ∈ closureList (jGensOf M OL gR Ts Hg) ↔
      permOf3 g ∈ PairStabilizer.pairStab M OL gR (Hg.map permOf3) (ibGens M OL Ts gR) := by
  show _ ↔ permOf3 g ∈ closureList
    ((PairStabilizer.pairStabGens M OL gR (Hg.map permOf3) (ibGens M OL Ts gR)).map Prod.fst)
  rw [← map_permOf3_jGensOf]
  exact mem_closureList_iff_map_mem (injOn_permOf3_closureList hQ hS)
    (fun x hx => hHG (closureList_jGensOf_le M OL gR Ts Hg (Subgroup.subset_closure hx))) hg

/-- **`H ∩ R = 1` on `M/3M`**: Lemma 9's `H ∩ R = 1` for matrices passes to the permutation images
(Lemma 8: `permOf3` is injective on `G`). -/
theorem eq_one_of_mem_map_radical (hQ : Q.PosDef) {S : List (GL (Fin d) ℤ)}
    (hS : ∀ s ∈ S, IsQIsometry Q s) {Hg : List (GL (Fin d) ℤ)}
    (hHG : closureList Hg ≤ closureList S)
    (hHR : ∀ g ∈ closureList Hg, g ∈ closureList (RadicalRemoval.radicalGens M P16 S) → g = 1) :
    ∀ g ∈ closureList (Hg.map permOf3), g ∈ closureList (RadicalRemoval.radicalPerms P16 S) →
      g = 1 := by
  intro g hgH hgR
  rw [← RadicalRemoval.map_closureList] at hgH
  obtain ⟨a, ha, rfl⟩ := Subgroup.mem_map.1 hgH
  rw [← RadicalRemoval.map_permOf3_radicalGens M P16 S, ← RadicalRemoval.map_closureList] at hgR
  obtain ⟨r, hr, hra⟩ := Subgroup.mem_map.1 hgR
  have hra' : r = a :=
    injOn_permOf3_closureList hQ hS (RadicalRemoval.closureList_radicalGens_le M P16 S hr)
      (hHG ha) hra
  subst hra'
  rw [hHR r ha hr, map_one]

/-- **`ρ` is faithful on `J`** (Lemma 10, kernel argument), assuming [GK00]: for the output `H` of
Lemma 9 (`H ≤ G`, `H ∩ R = 1`), `rhoCore` is injective on `J = ⟨jGensOf … H⟩`. -/
theorem rhoCore_injOn (hGK : GuralnickKantor.{0}) (hQ : Q.PosDef) {S : List (GL (Fin d) ℤ)}
    (hS : ∀ s ∈ S, IsQIsometry Q s) {Hg : List (GL (Fin d) ℤ)}
    (hHG : closureList Hg ≤ closureList S)
    (hHR : ∀ g ∈ closureList Hg, g ∈ closureList (RadicalRemoval.radicalGens M P16 S) → g = 1) :
    Set.InjOn (rhoCore M P16 O15 O11 O6 OL S)
      (closureList (jGensOf M OL (RadicalRemoval.radicalPerms P16 S) (factorsF P16 O15 O11 O6 S)
        Hg)) := by
  intro x hx y hy hxy
  have hinj := injOn_permOf3_closureList hQ hS
  have hJS := (closureList_jGensOf_le M OL (RadicalRemoval.radicalPerms P16 S)
    (factorsF P16 O15 O11 O6 S) Hg).trans hHG
  have hxS : x ∈ closureList S := hJS hx
  have hyS : y ∈ closureList S := hJS hy
  have hmul : ∀ a ∈ closureList S, ∀ b ∈ closureList S,
      rhoCore M P16 O15 O11 O6 OL S (a * b) =
        rhoCore M P16 O15 O11 O6 OL S a * rhoCore M P16 O15 O11 O6 OL S b :=
    fun a ha b hb => rhoCore_mul M P16 O15 O11 O6 OL S ha hb
  have hz : rhoCore M P16 O15 O11 O6 OL S (x⁻¹ * y) = 1 := by
    rw [hmul _ (inv_mem hxS) _ hyS, RadicalRemoval.map_inv_of_mulOn hmul hxS, hxy, inv_mul_cancel]
  have hzS : x⁻¹ * y ∈ closureList S := mul_mem (inv_mem hxS) hyS
  have hzJ := (mem_jGensOf_iff M OL hQ hS (RadicalRemoval.radicalPerms P16 S)
    (factorsF P16 O15 O11 O6 S) hHG hzS).1 (mul_mem (inv_mem hx) hy)
  have h1 := eq_one_of_omegaPerm_eq_one hGK (setup_factorsF P16 O15 O11 O6 S)
    (NoAbelianNormalMod.of_isSolvableRadicalMod_bot
      (RadicalRemoval.isSolvableRadicalMod_radicalPerms P16 S))
    (closureList_map_permOf3_le hHG) (eq_one_of_mem_map_radical M P16 hQ hS hHG hHR) hzJ hz
  have hz1 : x⁻¹ * y = 1 := hinj hzS (one_mem _) (by rw [h1, map_one])
  exact inv_mul_eq_one.1 hz1

/-- **The transversal of `G/J`** (Lemma 10: "Multiply the two transversals to obtain one for
`G/J`"): for the output `(H, T₁)` of Lemma 9, `transOf` lies in `G`, covers the left cosets of `J`
(every `g ∈ G` has `t⁻¹ g ∈ J` for some listed `t`), distinct listed elements lie in distinct
cosets, and `|transOf| = |T₁| |T₂| ≤ 3^{3d} 2^{3d} |T₂|` for the transversal `T₂` of `H/J`
(`PairStabilizer.pairTransversal`). The matrix-level `H`, `J` and `T₂` are transported from
`M/3M` through `permOf3` (Lemma 8). -/
theorem transOf_spec (hQ : Q.PosDef) {S : List (GL (Fin d) ℤ)} (hS : ∀ s ∈ S, IsQIsometry Q s)
    {Hg T₁ : List (GL (Fin d) ℤ)} (hrr : RadicalRemoval.removeRadical M P16 S = some (Hg, T₁)) :
    (∀ t ∈ transOf M OL (RadicalRemoval.radicalPerms P16 S) (factorsF P16 O15 O11 O6 S) Hg T₁,
        t ∈ closureList S) ∧
      (∀ g ∈ closureList S, ∃ t ∈ transOf M OL (RadicalRemoval.radicalPerms P16 S)
          (factorsF P16 O15 O11 O6 S) Hg T₁,
        t⁻¹ * g ∈ closureList (jGensOf M OL (RadicalRemoval.radicalPerms P16 S)
          (factorsF P16 O15 O11 O6 S) Hg)) ∧
      (∀ t ∈ transOf M OL (RadicalRemoval.radicalPerms P16 S) (factorsF P16 O15 O11 O6 S) Hg T₁,
        ∀ t' ∈ transOf M OL (RadicalRemoval.radicalPerms P16 S) (factorsF P16 O15 O11 O6 S) Hg T₁,
          t⁻¹ * t' ∈ closureList (jGensOf M OL (RadicalRemoval.radicalPerms P16 S)
            (factorsF P16 O15 O11 O6 S) Hg) → t = t') ∧
      (transOf M OL (RadicalRemoval.radicalPerms P16 S) (factorsF P16 O15 O11 O6 S) Hg T₁).length ≤
        3 ^ (3 * d) * 2 ^ (3 * d) *
          (PairStabilizer.pairTransversal M OL (RadicalRemoval.radicalPerms P16 S) (Hg.map permOf3)
            (ibGens M OL (factorsF P16 O15 O11 O6 S)
              (RadicalRemoval.radicalPerms P16 S))).length := by
  obtain ⟨hHG, -, hT₁, hcov₁, hdist₁, hlen₁⟩ := RadicalRemoval.removeRadical_spec M P16 hQ hS hrr
  have hs := setup_factorsF P16 O15 O11 O6 S
  have hHRn : Normalizes (closureList (Hg.map permOf3))
      (closureList (RadicalRemoval.radicalPerms P16 S)) :=
    fun a ha => hs.normalIn.2 a (closureList_map_permOf3_le hHG ha)
  obtain ⟨hev, -, hcovP, hdistP, -⟩ := PairStabilizer.pairTransversal_spec M OL
    (ibGens M OL (factorsF P16 O15 O11 O6 S) (RadicalRemoval.radicalPerms P16 S)) hHRn
  have hJH := closureList_jGensOf_le M OL (RadicalRemoval.radicalPerms P16 S)
    (factorsF P16 O15 O11 O6 S) Hg
  have hmemJ : ∀ g ∈ closureList S, (g ∈ closureList (jGensOf M OL
      (RadicalRemoval.radicalPerms P16 S) (factorsF P16 O15 O11 O6 S) Hg) ↔
      permOf3 g ∈ PairStabilizer.pairStab M OL (RadicalRemoval.radicalPerms P16 S) (Hg.map permOf3)
        (ibGens M OL (factorsF P16 O15 O11 O6 S) (RadicalRemoval.radicalPerms P16 S))) :=
    fun g hg => mem_jGensOf_iff M OL hQ hS _ _ hHG hg
  obtain ⟨hT, hcov, hdist⟩ := PairStabilizer.prodTransversal_spec hJH hHG hT₁ hcov₁ hdist₁
    (T₂ := (PairStabilizer.pairTransversal M OL (RadicalRemoval.radicalPerms P16 S)
      (Hg.map permOf3)
      (ibGens M OL (factorsF P16 O15 O11 O6 S) (RadicalRemoval.radicalPerms P16 S))).map
        fun t => SLP.eval Hg t.2)
    (fun t ht => by
      obtain ⟨u, -, rfl⟩ := List.mem_map.1 ht
      exact SLP.eval_mem_closure _ _)
    (fun h hh => by
      obtain ⟨u, hu, j, hj, hhuj⟩ := hcovP (permOf3 h) (by
        rw [← RadicalRemoval.map_closureList]
        exact Subgroup.mem_map_of_mem _ hh)
      have huS : SLP.eval Hg u.2 ∈ closureList S := hHG (SLP.eval_mem_closure _ _)
      refine ⟨SLP.eval Hg u.2, List.mem_map_of_mem hu, (SLP.eval Hg u.2)⁻¹ * h, ?_,
        (mul_inv_cancel_left _ _).symm⟩
      rw [hmemJ _ (mul_mem (inv_mem huS) (hHG hh)), map_mul, map_inv, permOf3_eval, hev u hu, hhuj,
        inv_mul_cancel_left]
      exact hj)
    (fun t ht t' ht' hJ => by
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
      obtain ⟨u', hu', rfl⟩ := List.mem_map.1 ht'
      have hp := (hmemJ _ ((hJH.trans hHG) hJ)).1 hJ
      rw [map_mul, map_inv, permOf3_eval, permOf3_eval, hev u hu, hev u' hu'] at hp
      rw [hdistP u hu u' hu' hp])
  refine ⟨hT, fun g hg => ?_, hdist, ?_⟩
  · obtain ⟨t, ht, j, hj, rfl⟩ := hcov g hg
    exact ⟨t, ht, by rwa [inv_mul_cancel_left]⟩
  · rw [transOf, PairStabilizer.length_prodTransversal, List.length_map]
    exact Nat.mul_le_mul_right _ hlen₁

/-- **`Σ_{i ∈ I_A} tᵢ ≤ 9 d`** (Lemma 10, the degree bound for the alternating factors), from
`IsSimpleFactorList.sum_le_nine_mul_of_isAlt_map`: `|⟨permOf3 S⟩|` divides `|G|`. -/
theorem altTotal_le (hQ : Q.PosDef) {S : List (GL (Fin d) ℤ)} (hS : ∀ s ∈ S, IsQIsometry Q s) :
    AltFactors.altTotal M OL (factorsF P16 O15 O11 O6 S) (RadicalRemoval.radicalPerms P16 S) ≤
      9 * d := by
  have hs := setup_factorsF P16 O15 O11 O6 S
  have := finite_closureList hQ hS
  rw [AltFactors.altTotal_eq_sum_filter]
  refine hs.factors.sum_le_nine_mul_of_isAlt_map (socleMod_le hs.normalIn) (closureList S) ?_ _ _
    ?_ ?_
  · rw [← RadicalRemoval.map_closureList]
    exact Subgroup.card_map_dvd _ _
  · intro i hi
    exact ((AltFactors.isAltTest_factor_iff hs i).1 (Finset.mem_filter.1 hi).2).1
  · intro i hi
    exact ((AltFactors.isAltTest_factor_iff hs i).1 (Finset.mem_filter.1 hi).2).2

/-- **`|S_B| ≤ 240^d`** (Lemma 10, assuming [Rob24] through `RobinsonBound`):
`∏_{i ∈ I_B} [S̃ᵢ : R] = [E : R] ≤ 60^{d−1} ≤ 240^d`, where `E = R ⊔ ∏_{i ∈ I_B} S̃ᵢ` is the
preimage of `S_B`. Robinson's bound applies to the matrix group `E_M = G ∩ permOf3⁻¹(E) ≅ E`
(Lemma 8), whose composition factors are not alternating of degree greater than six
(`compositionFactorsSatisfy_ibGens`), and which maps onto `E/R`. The quotient `E/R`, a direct
product of nonabelian simple groups, has no nontrivial abelian normal subgroup
(`eq_bot_of_normal_of_isSimpleProductMod`), so the nilpotent normal subgroup of Robinson's bound
lies in the kernel `R` (`le_ker_of_isNilpotent_of_noAbelianNormal`: the paper's `F(E) ≤ R`). -/
theorem prod_relIndex_ibGens_le (hRob : RobinsonBound) (hQ : Q.PosDef)
    {S : List (GL (Fin d) ℤ)} (hS : ∀ s ∈ S, IsQIsometry Q s) :
    ((ibGens M OL (factorsF P16 O15 O11 O6 S) (RadicalRemoval.radicalPerms P16 S)).map fun gT =>
      (closureList (RadicalRemoval.radicalPerms P16 S)).relIndex
        (preimageClosure gT (RadicalRemoval.radicalPerms P16 S))).prod ≤ 240 ^ d := by
  have hs := setup_factorsF P16 O15 O11 O6 S
  have hsolv : Group.IsSolvable (closureList (RadicalRemoval.radicalPerms P16 S)) :=
    (isSolvableMod_bot_iff _).1 (RadicalRemoval.isSolvableRadicalMod_radicalPerms P16 S).2.2.1
  have hinj := injOn_permOf3_closureList hQ hS
  have hfin := finite_closureList hQ hS
  have hEprod := isSimpleProductMod_ibGens (M := M) (OL := OL) hs
  have hEcf := compositionFactorsSatisfy_ibGens (M := M) (OL := OL) hs
  rw [← relIndex_ibGens_eq_prod hs]
  set K := closureList (RadicalRemoval.radicalPerms P16 S) with hK
  set E := K ⊔ sSup {T | T ∈ (ibGens M OL (factorsF P16 O15 O11 O6 S)
    (RadicalRemoval.radicalPerms P16 S)).map
      fun gT => preimageClosure gT (RadicalRemoval.radicalPerms P16 S)} with hE
  have hEG : E ≤ closureList (S.map permOf3) := by
    refine (sup_le base_le_socleMod (sSup_le fun F hF => ?_)).trans (socleMod_le hs.normalIn)
    exact (hs.factors.normalIn F ((ibGens_sublist.map _).subset hF)).1
  let Em : Subgroup (GL (Fin d) ℤ) := closureList S ⊓ E.comap permOf3
  have : Finite Em :=
    Finite.of_injective _ (Subgroup.inclusion_injective (inf_le_left : Em ≤ closureList S))
  let ι : Em →* E :=
    (permOf3.comp Em.subtype).codRestrict E fun x => (Subgroup.mem_inf.1 x.2).2
  have hιinj : Function.Injective ι := fun a b hab =>
    Subtype.ext (hinj (Subgroup.mem_inf.1 a.2).1 (Subgroup.mem_inf.1 b.2).1
      (congrArg Subtype.val hab))
  have hιsurj : Function.Surjective ι := by
    intro y
    have hy : (y : Perm (Fin (3 ^ d))) ∈ (closureList S).map permOf3 := by
      rw [RadicalRemoval.map_closureList]
      exact hEG y.2
    obtain ⟨x, hx, hxy⟩ := Subgroup.mem_map.1 hy
    refine ⟨⟨x, Subgroup.mem_inf.2 ⟨hx, ?_⟩⟩, Subtype.ext hxy⟩
    rw [Subgroup.mem_comap, hxy]
    exact y.2
  have hEm : CompositionFactorsSatisfy Em (NotAlternatingAbove 6) :=
    hEcf.of_mulEquiv (fun _ _ _ _ e hQ => hQ.of_mulEquiv e)
      (MulEquiv.ofBijective ι ⟨hιinj, hιsurj⟩).symm
  have : (K.subgroupOf E).Normal := hEprod.normal_subgroupOf
  exact natCard_le_two_hundred_forty_pow_of_surjective_of_robinsonBound hRob Em hEm
    ((QuotientGroup.mk' (K.subgroupOf E)).comp ι) ((QuotientGroup.mk'_surjective _).comp hιsurj)
    (eq_bot_of_normal_of_isSimpleProductMod hEprod)

end Facts

/-! ### Lemma 10 -/

section MainTheorem

variable {d : ℕ}

/-- `∏ r(x)² = (∏ r(x))²` for a list product. -/
private theorem lemma10_prod_map_sq {β : Type*} (l : List β) (r : β → ℕ) :
    (l.map fun x => r x ^ 2).prod = (l.map r).prod ^ 2 := by
  simp only [sq]
  exact List.prod_map_mul

/-- **Lemma 10** (*A faithful permutation action of small degree*): "In deterministic
`2^{O(d)} poly(b)` time one can compute `J ≤ G`, a left transversal of size `[G : J] ≤ 2^{O(d)}`,
and a faithful action `ρ : J ↪ Sym(Ω)` with `|Ω| = O(d)`." Correctness at Level F, with the
explicit constants `[G : J] ≤ |T| ≤ 2^{24 d}` and `|Ω| ≤ 17 d` (running time not treated here).

For a positive definite `Q` and `Q`-isometries `S` generating `G`, assuming [HM16, Thm. 1.1]
(`HalasiMaroti`, for Lemma 9), [GK00] (`GuralnickKantor`, generating pairs) and
[Rob24, Thm. 1.2(i), the bound on `α`] (`RobinsonBound`, for `|S_B| ≤ 240^d`), and for oracles
meeting their specifications ([KL90] P6, P11(iii), P15, P16; [LST26, Thm. 2.11]; constructive
membership), the output of `lemma10F` satisfies `IsLemma10Output` with `ρ = rhoF`:
`J = ⟨gens⟩ ≤ G`, `ρ` multiplicative and injective on `J` with `perms = gens.map ρ`, `T` a left
transversal of `G/J` with `|T| ≤ 2^{24 d}`, and `|Ω| = m ≤ 17 d`. -/
theorem lemma10F_spec (hHM : HalasiMaroti) (hGK : GuralnickKantor.{0}) (hRob : RobinsonBound)
    (M : MembershipOracle) (P16 : QuotientSolvableRadicalOracle) (O15 : QuotientSocleOracle)
    (O11 : QuotientChiefSeriesOracle) (O6 : QuotientCentralizerOracle)
    (OL : SimpleQuotientRepOracle) {Q : Matrix (Fin d) (Fin d) ℚ} (hQ : Q.PosDef)
    {S : List (GL (Fin d) ℤ)} (hS : ∀ s ∈ S, IsQIsometry Q s) :
    IsLemma10Output S (lemma10F M P16 O15 O11 O6 OL S) (rhoF M P16 O15 O11 O6 OL S) := by
  obtain ⟨⟨Hg, T₁⟩, hrr⟩ := Option.isSome_iff_exists.1
    (RadicalRemoval.isSome_removeRadical hHM M P16 hQ hS)
  obtain ⟨hHG, hHR, -, -, -, -⟩ := RadicalRemoval.removeRadical_spec M P16 hQ hS hrr
  have hgens : (lemma10F M P16 O15 O11 O6 OL S).gens =
      jGensOf M OL (RadicalRemoval.radicalPerms P16 S) (factorsF P16 O15 O11 O6 S) Hg := by
    simp only [lemma10F, hrr, Option.getD_some]
  have hT : (lemma10F M P16 O15 O11 O6 OL S).T =
      transOf M OL (RadicalRemoval.radicalPerms P16 S) (factorsF P16 O15 O11 O6 S) Hg T₁ := by
    simp only [lemma10F, hrr, Option.getD_some]
  have hs := setup_factorsF P16 O15 O11 O6 S
  have hJS := (closureList_jGensOf_le M OL (RadicalRemoval.radicalPerms P16 S)
    (factorsF P16 O15 O11 O6 S) Hg).trans hHG
  obtain ⟨hTmem, hTcov, hTdist, hTlen⟩ := transOf_spec M P16 O15 O11 O6 OL hQ hS hrr
  have hsB := prod_relIndex_ibGens_le M P16 O15 O11 O6 OL hRob hQ hS
  have h2sB := two_pow_length_ibGens_le (M := M) (OL := OL) hs
  have hlenPT := PairStabilizer.length_pairTransversal_le hGK M OL hs.factors
    (ibGens_sublist (M := M) (OL := OL)) (gH := Hg.map permOf3)
    (fun a ha => hs.normalIn.2 a (closureList_map_permOf3_le hHG ha))
    (fun h hh gT hgT =>
      exists_ibGens_conj (M := M) (OL := OL) hs (closureList_map_permOf3_le hHG hh) hgT)
  refine ⟨?_, ?_, ?_, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hgens]
    exact fun g hg => hJS (Subgroup.subset_closure hg)
  · rw [hgens]
    exact fun x hx y hy => rhoCore_mul M P16 O15 O11 O6 OL S (hJS hx) (hJS hy)
  · rw [hgens]
    exact rhoCore_injOn M P16 O15 O11 O6 OL hGK hQ hS hHG hHR
  · rw [hT]
    exact hTmem
  · rw [hT, hgens]
    exact hTcov
  · rw [hT, hgens]
    exact hTdist
  · rw [hT]
    calc _ ≤ _ := hTlen
      _ ≤ 3 ^ (3 * d) * 2 ^ (3 * d) * ((ibGens M OL (factorsF P16 O15 O11 O6 S)
            (RadicalRemoval.radicalPerms P16 S)).map fun gT =>
              (closureList (RadicalRemoval.radicalPerms P16 S)).relIndex
                (preimageClosure gT (RadicalRemoval.radicalPerms P16 S))).prod ^ 2 :=
          Nat.mul_le_mul_left _ (hlenPT.trans_eq (lemma10_prod_map_sq _ _))
      _ ≤ 2 ^ (24 * d) := three_pow_mul_two_pow_mul_sq_le hsB
  · show AltFactors.altTotal M OL (factorsF P16 O15 O11 O6 S) (RadicalRemoval.radicalPerms P16 S) +
      (ibIdx M OL (factorsF P16 O15 O11 O6 S) (RadicalRemoval.radicalPerms P16 S)).length ≤ 17 * d
    have h8 := le_eight_mul_of_two_pow_le h2sB hsB
    rw [ibGens, List.length_map] at h8
    have h9 := altTotal_le M P16 O15 O11 O6 OL hQ hS
    omega

/-- **Lemma 10, `[G : J] ≤ 2^{24 d}`**, under the hypotheses of `lemma10F_spec`. -/
theorem relIndex_lemma10F_le (hHM : HalasiMaroti) (hGK : GuralnickKantor.{0})
    (hRob : RobinsonBound) (M : MembershipOracle) (P16 : QuotientSolvableRadicalOracle)
    (O15 : QuotientSocleOracle) (O11 : QuotientChiefSeriesOracle) (O6 : QuotientCentralizerOracle)
    (OL : SimpleQuotientRepOracle) {Q : Matrix (Fin d) (Fin d) ℚ} (hQ : Q.PosDef)
    {S : List (GL (Fin d) ℤ)} (hS : ∀ s ∈ S, IsQIsometry Q s) :
    (closureList (lemma10F M P16 O15 O11 O6 OL S).gens).relIndex (closureList S) ≤
      2 ^ (24 * d) := by
  have h := lemma10F_spec hHM hGK hRob M P16 O15 O11 O6 OL hQ hS
  refine (RadicalRemoval.relIndex_le_length _ h.T_mem fun g hg => ?_).trans h.T_length
  obtain ⟨t, ht, htg⟩ := h.T_cover g hg
  exact ⟨t, ht, t⁻¹ * g, htg, (mul_inv_cancel_left t g).symm⟩

end MainTheorem

end ShortestVectorLIP.Algorithm.Lemma10
