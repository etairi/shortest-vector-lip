import SingleExponentialLIP.Algorithm.SocleFactors
import SingleExponentialLIP.Groups.AlternatingAut
import Mathlib.GroupTheory.GroupAction.MultipleTransitivity

/-!
# Alternating factors and their transport bijections (Lemma 10, second paragraph)

The proof of Lemma 10 continues (after computing the simple factors `S̃ᵢ/R` of the socle,
`Algorithm/SocleFactors.lean`): "Determine the simple types and compute minimum-degree permutation
representations by [LST26, Thm. 2.11]. [...] Write `I_A = {i : S_i ≃ Alt(t_i), t_i ≥ 7}` [...].
For `i ∈ I_A` let `α_i : S_i → Sym(Ω_i)` be its representation on `t_i` points. To identify `I_A`
without choices of simple-group names, test whether the computed degree `t_i` satisfies `t_i ≥ 7`
and `|S_i| = t_i!/2`. Indeed, the image then has index two in `Sym(t_i)`. Conversely `Alt(t)` acts
on `t` points and has order `t!/2 > (t − 1)!` for `t ≥ 7`. Conjugation by `h ∈ H` permutes the
factors, `h S_i h⁻¹ = S_{hi}`. There is a unique bijection `β_{h,i} : Ω_i → Ω_{hi}` such that for
every `x ∈ S_i`, `β_{h,i} α_i(x) = α_{hi}(h x h⁻¹) β_{h,i}`. [...] Try all images of one point and
propagate these equations under generators, using transitivity. Uniqueness gives
`β_{gh,i} = β_{g,hi} β_{h,i}`, hence an action of `H`."

This file implements these steps at Level F (computable functions over `Equiv.Perm (Fin N)`, with
subgroups of quotients given by preimages modulo `R = ⟨gR⟩`) and proves their specifications.
Everything is stated for a list `Ts` of generator lists of the factor preimages
`S̃ᵢ = ⟨Tsᵢ, R⟩` satisfying the standing hypotheses `AltFactors.Setup gG gR S Ts`: `R ⊴ G`, `G`
normalizes `S`, and the `S̃ᵢ` list the simple factors of `S/R` (`IsSimpleFactorList`). This holds for
the output of `socleFactorsF` with `S` the socle (`Setup.of_socleFactorsF`, and with `R` from
[KL90, P16(i)], `Setup.of_radicalOracle`).

## Main definitions

* `memTest`, `subgroupEqTest`: membership and equality of generated subgroups by constructive
  membership (`MembershipOracle`).
* `permOfFun f`: the permutation with underlying function `f` when `f` is injective (inverse by
  search), and `1` otherwise.
* `factorGens Ts gR i = Tsᵢ ++ gR`: generators of `S̃ᵢ`, as passed to the oracles.
* `factorIndex M Ts gR h i`: the index `hi` with `S̃_{hi} = h S̃ᵢ h⁻¹`, found by testing subgroup
  equality on generators; `factorPermF M Ts gR h : Perm (Fin k)`, `k = Ts.length`.
* `repDeg O X gR`, `repImgs O X gR`: the degree `t` and the images of the generators `X` returned by
  [LST26, Thm. 2.11] (`SimpleQuotientRepOracle`) for `⟨X⟩/⟨gR⟩`; `repApply M O X gR y`: the value
  `α(y)` at any `y ∈ ⟨X⟩`, by constructive membership and evaluation of the straight-line program
  on the images; `repHom`: the same as a homomorphism on `⟨X⟩`.
* `orderQuot M X gR = |⟨X⟩| / |⟨gR⟩|` and the test `isAltTest M O X gR`:
  `t ≥ 7 ∧ |⟨X⟩/⟨gR⟩| = t!/2`.
* `IsAltMod K X t`: `X/K ≅ Alt(t)`, as a homomorphism from `X` onto `Alt(t)` with kernel `K`
  (equivalent to an isomorphism of the quotient group, `isAltMod_iff_nonempty_mulEquiv`).
* `betaSearch a b`: for generator images `a` in `Sym(t)` and `b` in `Sym(t')`, try all images
  `c` of the point `0`, propagate along the orbit transversal of `0` under `⟨a⟩`
  (`betaCand`: `ω = a_p(0) ↦ b_p(c)` for the transversal program `p`), and return the first
  candidate that is injective, has `t = t'` and satisfies `f ∘ aᵣ = bᵣ ∘ f` for all generators.
* `betaF M O Ts gR h i`: `betaSearch` for `aᵣ = αᵢ(xᵣ)` and `bᵣ = α_{hi}(h xᵣ h⁻¹)` over the
  generators `xᵣ` of `S̃ᵢ` (`conjImgs`, evaluated by constructive membership in `S̃_{hi}`);
  `betaVal M O Ts gR h i : ℕ → ℕ` the computed bijection on local coordinates.
* `altDeg M O Ts gR i` (`tᵢ` if the test holds for `i`, else `0`), `altTotal = Σᵢ altDeg i`
  (`= Σ_{i ∈ I_A} tᵢ`, `altTotal_eq_sum_filter`), and the combined action
  `altActionF M O Ts gR h : Perm (Fin altTotal)` on `Ω_A = Σ_{i∈I_A} Fin tᵢ`, encoded by
  `finSigmaFinEquiv`: `(i, ω) ↦ (hi, β_{h,i}(ω))`. `altActionHom`, `factorPermHom`: the actions as
  homomorphisms on any `H ≤ G`.

## Main results

1. **Identifying `I_A`** (for `⟨X⟩/⟨gR⟩` nonabelian simple, `IsSimpleQuot`):
   `isAltTest_iff_isAltMod` (the test holds iff `7 ≤ t` and `⟨X⟩/⟨gR⟩ ≅ Alt(t)` for the computed
   degree `t`), `isAltTest_iff_exists` (iff `⟨X⟩/⟨gR⟩ ≅ Alt(t')` for some `t' ≥ 7`; this uses the
   minimality of the degree: `repDeg_eq_of_isAltMod`), `isAltTest_iff_range`, and then the image of
   `α` is exactly `Alt(t)`: `closureList_repImgs_eq_of_isAltTest`,
   `range_eq_alternatingGroup_of_spec` (for every homomorphism meeting the oracle's
   specification). Factor versions: `isAltTest_factor_iff`, `isAltTest_factor_iff_exists`.
2. **Conjugation permutes the factors**: `factorPermF_spec` (`h S̃ᵢ h⁻¹ = S̃_{hi}` as preimages),
   `factorPermF_unique`, and the action property `factorPermF_mul`, `factorPermF_one`,
   `factorPermHom`; from `isMinimalNormalMod_comap_conj` and `IsSimpleFactorList.mem_iff`.
3. **The bijections `β_{h,i}`**: for `h ∈ G` and `i ∈ I_A`, `hi ∈ I_A`
   (`isAltTest_factorIndex`, with `t_{hi} = tᵢ`, `repDeg_factorIndex`), there is a unique bijection
   `β : Fin tᵢ ≃ Fin t_{hi}` with `β (αᵢ(y) ω) = α_{hi}(h y h⁻¹) (β ω)` for all `y ∈ S̃ᵢ`
   (`existsUnique_betaF`, from `existsUnique_equiv_comp_eq_of_nat_card_eq_fin`), and the search
   returns it: `betaF_eq_some`, `betaVal_eq`. Cocycle identity: `intertwiner_mul` (for the unique
   bijections) and `betaVal_mul` (for the computed ones), `β_{gh,i} = β_{g,hi} β_{h,i}`. The
   combined map is an action:
   `altActionF_apply` (`(i, ω) ↦ (hi, β_{h,i} ω)`), `altActionF_mul`, `altActionF_one`,
   `altActionHom`.
4. **Kernel**: an element of `G` acting trivially on `Ω_A` centralizes every `S̃ᵢ/R`, `i ∈ I_A`
   (`centralizesMod_of_altActionF_eq_one`; with the redundant hypothesis that it fixes every index
   in `I_A`, `centralizesMod_of_altActionF_eq_one_of_fix`; for the kernel of `altActionHom`,
   `centralizesMod_of_mem_ker_altActionHom`), by faithfulness of `αᵢ`.

The uniqueness of `β` (trivial centralizer of `Alt(t)`, `centralizer_alternatingGroup_fin_eq_bot`)
is `isIntertwiner_unique`; the existence uses `Aut(Alt(t)) = Sym(t)` for `t ≥ 7`
(`Groups/AlternatingAut.lean`), applied to the isomorphism `αᵢ(S̃ᵢ) ≅ S̃ᵢ/R ≅ S̃_{hi}/R ≅ α_{hi}(S̃_{hi})`
induced by conjugation (`exists_mulEquiv_range_of_ker_eq`).

The paper's argument has no gap. Two points are implicit in the paper and proved here: `hi ∈ I_A`
whenever `i ∈ I_A` (the test is intrinsic, `isAltTest_iff_exists`, and conjugation preserves
`S̃ᵢ/R ≅ Alt(t)`), and the computed `β_{h,i}` is defined for every `h ∈ G`, so that the action
extends from the generators of `H` to all of `G`. The definitions are computable; as for
`PermGroup.order`, the axiom report for them also lists `Classical.choice`, inherited from the
oracle structure types.
-/

namespace SingleExponentialLIP.Algorithm

namespace AltFactors

open Equiv

/-! ### Generalities on generated subgroups and conjugation -/

section General

variable {α : Type*} [Group α]

/-- The subgroup generated by a list lies in `K` iff every entry does. -/
theorem closureList_le_iff {L : List α} {K : Subgroup α} :
    closureList L ≤ K ↔ ∀ x ∈ L, x ∈ K := by
  rw [closureList, Subgroup.closure_le]
  exact ⟨fun h x hx => h hx, fun h x hx => h x hx⟩

/-- Entries of a list lie in the generated subgroup. -/
theorem mem_closureList {L : List α} {x : α} (hx : x ∈ L) : x ∈ closureList L :=
  Subgroup.subset_closure hx

/-- The subgroup generated by `S ++ T` is the preimage `⟨S, T⟩`. -/
theorem closureList_append_eq (S T : List α) : closureList (S ++ T) = preimageClosure S T := by
  apply le_antisymm
  · rw [closureList_le_iff]
    intro x hx
    rcases List.mem_append.1 hx with h | h
    · exact (le_sup_left : closureList S ≤ preimageClosure S T) (mem_closureList h)
    · exact (le_sup_right : closureList T ≤ preimageClosure S T) (mem_closureList h)
  · exact sup_le (closureList_le_iff.2 fun x hx => mem_closureList (List.mem_append_left _ hx))
      (closureList_le_iff.2 fun x hx => mem_closureList (List.mem_append_right _ hx))

/-- The conjugates `h x h⁻¹` of the entries of a list. -/
def conjList (h : α) (L : List α) : List α :=
  L.map fun x => h * x * h⁻¹

/-- The conjugated list generates the conjugated subgroup. -/
theorem closureList_conjList (h : α) (L : List α) :
    closureList (conjList h L) = (closureList L).map (MulAut.conj h).toMonoidHom := by
  rw [closureList, closureList, MonoidHom.map_closure]
  congr 1
  ext x
  simp [conjList, MulAut.conj_apply]

/-- Conjugating by `g * h` is conjugating by `h`, then by `g`. -/
theorem conjList_mul (g h : α) (L : List α) :
    conjList (g * h) L = conjList g (conjList h L) := by
  simp only [conjList, List.map_map]
  congr 1
  funext x
  simp only [Function.comp_apply]
  group

/-- Conjugating by `1` does nothing. -/
theorem conjList_one (L : List α) : conjList 1 L = L := by
  simp [conjList]

/-- Membership in a conjugated subgroup. -/
theorem mem_map_conj_iff {K : Subgroup α} {h x : α} :
    x ∈ K.map (MulAut.conj h).toMonoidHom ↔ h⁻¹ * x * h ∈ K := by
  rw [Subgroup.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    convert hy using 1
    group
  · intro hx
    refine ⟨h⁻¹ * x * h, hx, ?_⟩
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    group

/-- `F.comap (conj h⁻¹) = h F h⁻¹`. -/
theorem comap_conj_inv_eq_map_conj (F : Subgroup α) (h : α) :
    F.comap (MulAut.conj h⁻¹).toMonoidHom = F.map (MulAut.conj h).toMonoidHom := by
  ext x
  rw [mem_map_conj_iff, Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv]

/-- If `⟨Y⟩ = h ⟨X⟩ h⁻¹`, then `h y h⁻¹ ∈ ⟨Y⟩` for `y ∈ ⟨X⟩`. -/
theorem conj_mem_of_closureList_eq {X Y : List α} {h y : α}
    (hXY : closureList Y = closureList (conjList h X)) (hy : y ∈ closureList X) :
    h * y * h⁻¹ ∈ closureList Y := by
  rw [hXY, closureList_conjList, mem_map_conj_iff]
  convert hy using 1
  group

/-- If `⟨Y⟩ = h ⟨X⟩ h⁻¹`, then `h⁻¹ z h ∈ ⟨X⟩` for `z ∈ ⟨Y⟩`. -/
theorem conj_inv_mem_of_closureList_eq {X Y : List α} {h z : α}
    (hXY : closureList Y = closureList (conjList h X)) (hz : z ∈ closureList Y) :
    h⁻¹ * z * h ∈ closureList X := by
  rw [hXY, closureList_conjList, mem_map_conj_iff] at hz
  exact hz

/-- Conjugation by `h` as an isomorphism `⟨X⟩ ≃* ⟨Y⟩`, when `⟨Y⟩ = h ⟨X⟩ h⁻¹`. -/
def conjEquiv (h : α) {X Y : List α} (hXY : closureList Y = closureList (conjList h X)) :
    closureList X ≃* closureList Y where
  toFun y := ⟨h * y.1 * h⁻¹, conj_mem_of_closureList_eq hXY y.2⟩
  invFun z := ⟨h⁻¹ * z.1 * h, conj_inv_mem_of_closureList_eq hXY z.2⟩
  left_inv y := Subtype.ext (by
    show h⁻¹ * (h * y.1 * h⁻¹) * h = y.1
    group)
  right_inv z := Subtype.ext (by
    show h * (h⁻¹ * z.1 * h) * h⁻¹ = z.1
    group)
  map_mul' y z := Subtype.ext (by
    show h * (y.1 * z.1) * h⁻¹ = h * y.1 * h⁻¹ * (h * z.1 * h⁻¹)
    group)

/-- The value of `conjEquiv`. -/
theorem coe_conjEquiv_apply (h : α) {X Y : List α}
    (hXY : closureList Y = closureList (conjList h X)) (y : closureList X) :
    (conjEquiv h hXY y : α) = h * y * h⁻¹ :=
  rfl

/-- **First isomorphism theorem, two maps with the same kernel**: if `f` and `g` on `G` have the
same kernel, then `f(x) ↦ g(x)` is an isomorphism of their images. -/
theorem exists_mulEquiv_range_of_ker_eq {G A B : Type*} [Group G] [Group A] [Group B]
    (f : G →* A) (g : G →* B) (hk : f.ker = g.ker) :
    ∃ φ : f.range ≃* g.range, ∀ x : G, (φ ⟨f x, x, rfl⟩ : B) = g x := by
  refine ⟨(QuotientGroup.quotientKerEquivRange f).symm.trans
    ((QuotientGroup.quotientMulEquivOfEq hk).trans (QuotientGroup.quotientKerEquivRange g)),
    fun x => ?_⟩
  have h1 : (QuotientGroup.quotientKerEquivRange f).symm ⟨f x, x, rfl⟩ = (x : G ⧸ f.ker) := by
    rw [MulEquiv.symm_apply_eq]
    rfl
  rw [MulEquiv.trans_apply, MulEquiv.trans_apply, h1, QuotientGroup.quotientMulEquivOfEq_mk]
  rfl

end General

variable {N : ℕ}

/-! ### Tests by constructive membership, and permutations from functions -/

section Tests

/-- Membership test by constructive membership. -/
def memTest (M : MembershipOracle) (X : List (Perm (Fin N))) (y : Perm (Fin N)) : Bool :=
  (M.run X y).isSome

/-- `memTest` decides membership in the generated subgroup. -/
theorem memTest_eq_true_iff (M : MembershipOracle) (X : List (Perm (Fin N))) (y : Perm (Fin N)) :
    memTest M X y = true ↔ y ∈ closureList X := by
  rw [memTest, Option.isSome_iff_ne_none, Ne, M.run_eq_none, not_not]

/-- Equality test for generated subgroups: every generator of each lies in the other. -/
def subgroupEqTest (M : MembershipOracle) (A B : List (Perm (Fin N))) : Bool :=
  A.all (memTest M B) && B.all (memTest M A)

/-- `subgroupEqTest` decides equality of the generated subgroups. -/
theorem subgroupEqTest_eq_true_iff (M : MembershipOracle) (A B : List (Perm (Fin N))) :
    subgroupEqTest M A B = true ↔ closureList A = closureList B := by
  simp only [subgroupEqTest, Bool.and_eq_true, List.all_eq_true, memTest_eq_true_iff]
  constructor
  · rintro ⟨h1, h2⟩
    exact le_antisymm (closureList_le_iff.2 h1) (closureList_le_iff.2 h2)
  · intro h
    refine ⟨fun a ha => ?_, fun b hb => ?_⟩
    · rw [← h]
      exact mem_closureList ha
    · rw [h]
      exact mem_closureList hb

/-- A preimage of `y` under `f`, by search (`y` itself if there is none). -/
def invBySearch {n : ℕ} (f : Fin n → Fin n) (y : Fin n) : Fin n :=
  ((List.finRange n).find? fun x => f x = y).getD y

/-- The permutation with underlying function `f` if `f` is injective (the inverse is found by
search), and `1` otherwise. -/
def permOfFun {n : ℕ} (f : Fin n → Fin n) : Perm (Fin n) :=
  if h : ∀ x, invBySearch f (f x) = x then Equiv.ofLeftInverseOfCardLE le_rfl f (invBySearch f) h
  else 1

/-- For injective `f`, the search finds the preimage. -/
theorem invBySearch_apply {n : ℕ} {f : Fin n → Fin n} (hf : Function.Injective f) (x : Fin n) :
    invBySearch f (f x) = x := by
  unfold invBySearch
  obtain ⟨x', hx'⟩ : ∃ x', ((List.finRange n).find? fun x' => f x' = f x) = some x' := by
    apply Option.isSome_iff_exists.1
    rw [List.find?_isSome]
    exact ⟨x, List.mem_finRange x, by simp⟩
  rw [hx', Option.getD_some]
  exact hf (by simpa using List.find?_some hx')

/-- For injective `f`, `permOfFun f` is `f`. -/
theorem coe_permOfFun {n : ℕ} {f : Fin n → Fin n} (hf : Function.Injective f) :
    ⇑(permOfFun f) = f := by
  unfold permOfFun
  rw [dite_eq_left (invBySearch_apply hf)]
  rfl

end Tests

/-! ### The factors and the standing hypotheses -/

/-- Generators of the factor preimage `S̃ᵢ = ⟨Tsᵢ, R⟩` (with `R = ⟨gR⟩`), in the form passed to
the oracles: the list `Tsᵢ ++ gR`. -/
def factorGens (Ts : List (List (Perm (Fin N)))) (gR : List (Perm (Fin N))) (i : Fin Ts.length) :
    List (Perm (Fin N)) :=
  Ts[i] ++ gR

/-- `factorGens Ts gR i` generates the preimage `⟨Tsᵢ, R⟩`. -/
theorem closureList_factorGens (Ts : List (List (Perm (Fin N)))) (gR : List (Perm (Fin N)))
    (i : Fin Ts.length) : closureList (factorGens Ts gR i) = preimageClosure Ts[i] gR :=
  closureList_append_eq _ _

/-- **The standing hypotheses of Lemma 10**: `R = ⟨gR⟩ ⊴ G = ⟨gG⟩`, `G` normalizes `S`, and the
preimages `S̃ᵢ = ⟨Tsᵢ, R⟩` list the simple direct factors of `S/R`, each once
(`IsSimpleFactorList`). For the output of `socleFactorsF` and `S` the socle, see
`Setup.of_socleFactorsF`. -/
structure Setup (gG gR : List (Perm (Fin N))) (S : Subgroup (Perm (Fin N)))
    (Ts : List (List (Perm (Fin N)))) : Prop where
  /-- `R ⊴ G`. -/
  normalIn : NormalIn (closureList gR) (closureList gG)
  /-- `G` normalizes `S`. -/
  normalizes : Normalizes (closureList gG) S
  /-- The `S̃ᵢ` list the simple factors of `S/R`. -/
  factors : IsSimpleFactorList (closureList gR) S (Ts.map fun gT => preimageClosure gT gR)

/-- **The standing hypotheses hold for the computed socle factors**: with `R` the solvable radical
of `G`, the output of `socleFactorsF` (Lemma 10, first paragraph) and `S` the socle preimage. -/
theorem Setup.of_socleFactorsF (O15 : QuotientSocleOracle) (O11 : QuotientChiefSeriesOracle)
    (O6 : QuotientCentralizerOracle) {gG gR : List (Perm (Fin N))}
    (hR : IsSolvableRadicalMod ⊥ (closureList gG) (closureList gR)) :
    Setup gG gR (socleMod (closureList gR) (closureList gG)) (socleFactorsF O15 O11 O6 gG gR) :=
  ⟨hR.2.1, (normalIn_socleMod hR.2.1).2, socleFactorsF_spec O15 O11 O6 hR⟩

/-- **The standing hypotheses hold for the computed socle factors**, with the solvable radical
computed by [KL90, P16(i)] (`QuotientSolvableRadicalOracle` with `K = 1`, as in Lemma 9). -/
theorem Setup.of_radicalOracle (O16 : QuotientSolvableRadicalOracle) (O15 : QuotientSocleOracle)
    (O11 : QuotientChiefSeriesOracle) (O6 : QuotientCentralizerOracle)
    (gG : List (Perm (Fin N))) :
    Setup gG (O16.run gG []) (socleMod (closureList (O16.run gG [])) (closureList gG))
      (socleFactorsF O15 O11 O6 gG (O16.run gG [])) := by
  have hnil : closureList ([] : List (Perm (Fin N))) = ⊥ := by
    rw [closureList, ← Subgroup.closure_empty]
    congr 1
    ext x
    simp
  have h := O16.spec gG [] ⟨by rw [hnil]; exact bot_le, fun a _ b hb => by
    rw [hnil, Subgroup.mem_bot] at hb ⊢
    rw [hb, mul_one, mul_inv_cancel]⟩
  rw [hnil, preimageClosure, hnil, sup_bot_eq] at h
  exact Setup.of_socleFactorsF O15 O11 O6 h

/-! ### The representations of [LST26] -/

section Rep

variable (M : MembershipOracle) (O : SimpleQuotientRepOracle)

/-- The degree `t` of the minimal faithful representation of `⟨X⟩/⟨gR⟩` returned by
[LST26, Thm. 2.11]. -/
def repDeg (X gR : List (Perm (Fin N))) : ℕ :=
  (O.run X gR).1

/-- The images in `Sym(t)` of the generators `X`, returned by [LST26, Thm. 2.11]. -/
def repImgs (X gR : List (Perm (Fin N))) : List (Perm (Fin (repDeg O X gR))) :=
  (O.run X gR).2

/-- **Evaluating the representation `α`** at `y ∈ ⟨X⟩`: a straight-line program for `y` over `X`
from constructive membership, evaluated on the images of the generators (`1` if `y ∉ ⟨X⟩`). -/
def repApply (X gR : List (Perm (Fin N))) (y : Perm (Fin N)) : Perm (Fin (repDeg O X gR)) :=
  ((M.run X y).map (SLP.eval (repImgs O X gR))).getD 1

/-- The preconditions of [LST26, Thm. 2.11] for `⟨X⟩/⟨gR⟩`: `⟨gR⟩ ⊴ ⟨X⟩` and the quotient is
nonabelian simple. -/
structure IsSimpleQuot (X gR : List (Perm (Fin N))) : Prop where
  /-- `⟨gR⟩ ⊴ ⟨X⟩`. -/
  normalIn : NormalIn (closureList gR) (closureList X)
  /-- `⟨X⟩/⟨gR⟩` is simple. -/
  isSimpleMod : IsSimpleMod (closureList gR) (closureList X)
  /-- `⟨X⟩/⟨gR⟩` is nonabelian. -/
  isNonabelianMod : IsNonabelianMod (closureList gR) (closureList X)

variable {X gR : List (Perm (Fin N))}

/-- The specification of [LST26] (`SimpleQuotientRepOracle.rep`), with the degree written as
`repDeg`: a homomorphism on `⟨X⟩` with kernel `⟨gR⟩` taking the generators to the returned
images. -/
theorem exists_rep (hq : IsSimpleQuot X gR) :
    ∃ φ : closureList X →* Perm (Fin (repDeg O X gR)),
      φ.ker = (closureList gR).subgroupOf (closureList X) ∧
        repImgs O X gR = X.attach.map fun x => φ ⟨x.1, Subgroup.subset_closure x.2⟩ :=
  O.rep X gR hq.normalIn hq.isSimpleMod hq.isNonabelianMod

/-- The values of `repApply` lie in the group generated by the images. -/
theorem repApply_mem_closureList (y : Perm (Fin N)) :
    repApply M O X gR y ∈ closureList (repImgs O X gR) := by
  unfold repApply
  cases M.run X y with
  | none => exact Subgroup.one_mem _
  | some p => exact SLP.eval_mem_closure _ p

/-- `repApply` agrees with every homomorphism taking the generators to the returned images. -/
theorem repApply_eq_of_spec (φ : closureList X →* Perm (Fin (repDeg O X gR)))
    (hφ : repImgs O X gR = X.attach.map fun x => φ ⟨x.1, Subgroup.subset_closure x.2⟩)
    {y : Perm (Fin N)} (hy : y ∈ closureList X) : repApply M O X gR y = φ ⟨y, hy⟩ := by
  obtain ⟨p, hp⟩ : ∃ p, M.run X y = some p :=
    Option.ne_none_iff_exists'.1 (by rw [Ne, M.run_eq_none, not_not]; exact hy)
  have hev : SLP.eval X p = y := M.eval_run X y p hp
  obtain ⟨X', hX'⟩ : ∃ X' : List (closureList X),
      X' = X.attach.map fun x => ⟨x.1, Subgroup.subset_closure x.2⟩ := ⟨_, rfl⟩
  have h1 : X'.map (closureList X).subtype = X := by
    rw [hX', List.map_map]
    exact List.attach_map_subtype_val X
  have h2 : SLP.eval X' p = ⟨y, hy⟩ := by
    apply Subtype.ext
    have := SLP.eval_map (closureList X).subtype X' p
    rw [h1, hev] at this
    exact this.symm
  have h3 : repImgs O X gR = X'.map φ := by
    rw [hφ, hX', List.map_map]
    rfl
  unfold repApply
  rw [hp, Option.map_some, Option.getD_some, h3, SLP.eval_map, h2]

/-- `repApply` agrees with every homomorphism taking the generators to the returned images. -/
theorem repApply_coe_eq_of_spec (φ : closureList X →* Perm (Fin (repDeg O X gR)))
    (hφ : repImgs O X gR = X.attach.map fun x => φ ⟨x.1, Subgroup.subset_closure x.2⟩)
    (y : closureList X) : repApply M O X gR y = φ y :=
  repApply_eq_of_spec M O φ hφ y.2

/-- **The representation `α` of [LST26]** as a homomorphism on `⟨X⟩`, evaluated by `repApply`. -/
def repHom (hq : IsSimpleQuot X gR) : closureList X →* Perm (Fin (repDeg O X gR)) where
  toFun y := repApply M O X gR y
  map_one' := by
    obtain ⟨φ, -, hφ⟩ := exists_rep O hq
    rw [repApply_coe_eq_of_spec M O φ hφ, map_one]
  map_mul' y z := by
    obtain ⟨φ, -, hφ⟩ := exists_rep O hq
    rw [repApply_coe_eq_of_spec M O φ hφ, repApply_coe_eq_of_spec M O φ hφ,
      repApply_coe_eq_of_spec M O φ hφ, map_mul]

/-- The value of `repHom`. -/
theorem repHom_apply (hq : IsSimpleQuot X gR) (y : closureList X) :
    repHom M O hq y = repApply M O X gR y :=
  rfl

/-- `repHom` is the homomorphism of the oracle's specification. -/
theorem repHom_eq_of_spec (hq : IsSimpleQuot X gR) (φ : closureList X →* Perm (Fin (repDeg O X gR)))
    (hφ : repImgs O X gR = X.attach.map fun x => φ ⟨x.1, Subgroup.subset_closure x.2⟩) :
    repHom M O hq = φ :=
  MonoidHom.ext fun y => repApply_coe_eq_of_spec M O φ hφ y

/-- The returned images are the values of `repHom` on the generators. -/
theorem repImgs_eq (hq : IsSimpleQuot X gR) :
    repImgs O X gR = X.attach.map fun x => repHom M O hq ⟨x.1, Subgroup.subset_closure x.2⟩ := by
  obtain ⟨φ, -, hφ⟩ := exists_rep O hq
  rw [repHom_eq_of_spec M O hq φ hφ]
  exact hφ

/-- The kernel of `repHom` is `⟨gR⟩`: `α` is a faithful representation of `⟨X⟩/⟨gR⟩`. -/
theorem ker_repHom (hq : IsSimpleQuot X gR) :
    (repHom M O hq).ker = (closureList gR).subgroupOf (closureList X) := by
  obtain ⟨φ, hker, hφ⟩ := exists_rep O hq
  rw [repHom_eq_of_spec M O hq φ hφ, hker]

/-- The image of `repHom` is generated by the returned images. -/
theorem range_repHom (hq : IsSimpleQuot X gR) :
    (repHom M O hq).range = closureList (repImgs O X gR) := by
  apply le_antisymm
  · rintro _ ⟨y, rfl⟩
    exact repApply_mem_closureList M O _
  · rw [closureList_le_iff, repImgs_eq M O hq]
    intro z hz
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 hz
    exact ⟨_, rfl⟩

end Rep

/-! ### Identifying the alternating factors -/

section AltTest

/-- `|⟨X⟩| / |⟨gR⟩|`, computed by `PermGroup.order`. -/
def orderQuot (M : MembershipOracle) (X gR : List (Perm (Fin N))) : ℕ :=
  PermGroup.order M X / PermGroup.order M gR

/-- For `⟨gR⟩ ≤ ⟨X⟩`, `orderQuot` is the order `[⟨X⟩ : ⟨gR⟩]` of the quotient. -/
theorem orderQuot_eq_index (M : MembershipOracle) {X gR : List (Perm (Fin N))}
    (hle : closureList gR ≤ closureList X) :
    orderQuot M X gR = ((closureList gR).subgroupOf (closureList X)).index := by
  unfold orderQuot
  rw [PermGroup.order_eq_card, PermGroup.order_eq_card]
  have h1 := ((closureList gR).subgroupOf (closureList X)).card_mul_index
  rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hle).toEquiv] at h1
  rw [← h1, Nat.mul_div_cancel_left _ Nat.card_pos]

/-- **The test of Lemma 10** for `⟨X⟩/⟨gR⟩`: the degree `t` computed by [LST26] satisfies
`t ≥ 7` and `|⟨X⟩/⟨gR⟩| = t!/2`. -/
def isAltTest (M : MembershipOracle) (O : SimpleQuotientRepOracle) (X gR : List (Perm (Fin N))) :
    Bool :=
  decide (7 ≤ repDeg O X gR) && decide (orderQuot M X gR = (repDeg O X gR).factorial / 2)

/-- `X/K ≅ Alt(t)`: some homomorphism from `X` onto `Alt(t)` has kernel `K` (for `K ⊴ X`,
equivalently `X ⧸ K ≃* Alt(t)`, `isAltMod_iff_nonempty_mulEquiv`). -/
def IsAltMod {α : Type*} [Group α] (K X : Subgroup α) (t : ℕ) : Prop :=
  ∃ φ : X →* alternatingGroup (Fin t), Function.Surjective φ ∧ φ.ker = K.subgroupOf X

/-- `IsAltMod` is the existence of an isomorphism of the quotient group with `Alt(t)`. -/
theorem isAltMod_iff_nonempty_mulEquiv {α : Type*} [Group α] {K X : Subgroup α} {t : ℕ}
    [(K.subgroupOf X).Normal] :
    IsAltMod K X t ↔ Nonempty (X ⧸ K.subgroupOf X ≃* alternatingGroup (Fin t)) := by
  constructor
  · rintro ⟨φ, hs, hk⟩
    exact ⟨(QuotientGroup.quotientMulEquivOfEq hk.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective φ hs)⟩
  · rintro ⟨e⟩
    refine ⟨e.toMonoidHom.comp (QuotientGroup.mk' _),
      e.surjective.comp (QuotientGroup.mk'_surjective _), ?_⟩
    rw [MonoidHom.ker_comp_of_injective _ _ e.injective, QuotientGroup.ker_mk']

/-- `IsAltMod` is transported along isomorphisms preserving membership in `K`. -/
theorem IsAltMod.of_mulEquiv {α : Type*} [Group α] {K X Y : Subgroup α} {t : ℕ}
    (hA : IsAltMod K X t) (c : X ≃* Y) (hc : ∀ y : X, (c y : α) ∈ K ↔ (y : α) ∈ K) :
    IsAltMod K Y t := by
  obtain ⟨φ, hφs, hφk⟩ := hA
  refine ⟨φ.comp c.symm.toMonoidHom, hφs.comp c.symm.surjective, ?_⟩
  ext z
  rw [MonoidHom.mem_ker, MonoidHom.comp_apply, ← MonoidHom.mem_ker, hφk,
    Subgroup.mem_subgroupOf, Subgroup.mem_subgroupOf, MulEquiv.coe_toMonoidHom, ← hc,
    MulEquiv.apply_symm_apply]

/-- `|Alt(t)| = t!/2` for `t ≥ 2`. -/
theorem nat_card_alternatingGroup_fin {t : ℕ} (ht : 2 ≤ t) :
    Nat.card (alternatingGroup (Fin t)) = t.factorial / 2 := by
  have : Nontrivial (Fin t) := Fin.nontrivial_iff_two_le.2 ht
  rw [nat_card_alternatingGroup, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- If `X/K ≅ Alt(t)`, `t ≥ 2`, then `[X : K] = t!/2`. -/
theorem index_of_isAltMod {α : Type*} [Group α] {K X : Subgroup α} {t : ℕ}
    (hA : IsAltMod K X t) (ht : 2 ≤ t) : (K.subgroupOf X).index = t.factorial / 2 := by
  obtain ⟨φ, hs, hk⟩ := hA
  rw [← hk, Subgroup.index_ker, MonoidHom.range_eq_top.2 hs, Subgroup.card_top,
    nat_card_alternatingGroup_fin ht]

variable (M : MembershipOracle) (O : SimpleQuotientRepOracle) {X gR : List (Perm (Fin N))}

/-- `[⟨X⟩ : ⟨gR⟩]` is the order of the image of `α`. -/
theorem index_eq_card_range (hq : IsSimpleQuot X gR) :
    ((closureList gR).subgroupOf (closureList X)).index = Nat.card (repHom M O hq).range := by
  rw [← ker_repHom M O hq, Subgroup.index_ker]

/-- **Lemma 10, the test**: it holds iff `t ≥ 7` and the image of `α` is `Alt(t)` ("the image then
has index two in `Sym(t_i)`"). -/
theorem isAltTest_iff_range (hq : IsSimpleQuot X gR) :
    isAltTest M O X gR = true ↔
      7 ≤ repDeg O X gR ∧ (repHom M O hq).range = alternatingGroup (Fin (repDeg O X gR)) := by
  rw [isAltTest, Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff,
    orderQuot_eq_index M hq.normalIn.1, index_eq_card_range M O hq]
  constructor
  · rintro ⟨h7, hc⟩
    exact ⟨h7, subgroup_eq_alternatingGroup_fin_of_nat_card_eq hc⟩
  · rintro ⟨h7, hr⟩
    refine ⟨h7, ?_⟩
    rw [hr, nat_card_alternatingGroup_fin (by omega)]

/-- **Lemma 10, identifying `I_A`**: the test holds iff `t ≥ 7` and `⟨X⟩/⟨gR⟩ ≅ Alt(t)` for the
computed degree `t`. -/
theorem isAltTest_iff_isAltMod (hq : IsSimpleQuot X gR) :
    isAltTest M O X gR = true ↔
      7 ≤ repDeg O X gR ∧ IsAltMod (closureList gR) (closureList X) (repDeg O X gR) := by
  rw [isAltTest_iff_range M O hq]
  constructor
  · rintro ⟨h7, hr⟩
    refine ⟨h7, (repHom M O hq).codRestrict (alternatingGroup _)
      (fun y => by rw [← hr]; exact ⟨y, rfl⟩), ?_, ?_⟩
    · rintro ⟨z, hz⟩
      have hz' : z ∈ (repHom M O hq).range := by
        rw [hr]
        exact hz
      obtain ⟨y, hy⟩ := hz'
      exact ⟨y, Subtype.ext hy⟩
    · rw [MonoidHom.ker_codRestrict, ker_repHom]
  · rintro ⟨h7, hA⟩
    refine ⟨h7, subgroup_eq_alternatingGroup_fin_of_nat_card_eq ?_⟩
    rw [← index_eq_card_range M O hq, index_of_isAltMod hA (by omega)]

/-- **Minimality of the degree**: if `⟨X⟩/⟨gR⟩ ≅ Alt(t)` with `t ≥ 7`, the degree computed by
[LST26] is `t` ("`Alt(t)` acts on `t` points and has order `t!/2 > (t − 1)!`"). -/
theorem repDeg_eq_of_isAltMod {O : SimpleQuotientRepOracle} (hq : IsSimpleQuot X gR) {t : ℕ}
    (ht : 7 ≤ t) (hA : IsAltMod (closureList gR) (closureList X) t) : repDeg O X gR = t := by
  obtain ⟨ψ, hψs, hψk⟩ := hA
  obtain ⟨φ, hφk, -⟩ := exists_rep O hq
  have hle : repDeg O X gR ≤ t := by
    apply O.minimal X gR hq.normalIn hq.isSimpleMod hq.isNonabelianMod t
      ((alternatingGroup (Fin t)).subtype.comp ψ)
    rw [MonoidHom.ker_comp_of_injective _ _ (alternatingGroup (Fin t)).subtype_injective, hψk]
  have hidx := index_of_isAltMod ⟨ψ, hψs, hψk⟩ (by omega)
  have hcard : t.factorial / 2 ≤ (repDeg O X gR).factorial := by
    rw [← hidx, ← hφk, Subgroup.index_ker]
    calc Nat.card φ.range ≤ Nat.card (Perm (Fin (repDeg O X gR))) :=
          Subgroup.card_le_card_group _
      _ = (repDeg O X gR).factorial := by
          rw [Nat.card_perm, Nat.card_eq_fintype_card, Fintype.card_fin]
  by_contra hne
  have h1 := Nat.factorial_le (show repDeg O X gR ≤ t - 1 by omega)
  have h2 := factorial_pred_lt_factorial_div_two (show 3 ≤ t by omega)
  omega

/-- **Lemma 10, identifying `I_A` without names**: the test holds iff `⟨X⟩/⟨gR⟩ ≅ Alt(t)` for some
`t ≥ 7` (and then `t` is the computed degree, `repDeg_eq_of_isAltMod`). -/
theorem isAltTest_iff_exists (hq : IsSimpleQuot X gR) :
    isAltTest M O X gR = true ↔ ∃ t, 7 ≤ t ∧ IsAltMod (closureList gR) (closureList X) t := by
  rw [isAltTest_iff_isAltMod M O hq]
  constructor
  · rintro ⟨h7, hA⟩
    exact ⟨_, h7, hA⟩
  · rintro ⟨t, h7, hA⟩
    rw [repDeg_eq_of_isAltMod hq h7 hA]
    exact ⟨h7, hA⟩

/-- **Lemma 10, the image of `α_i`**: if the test holds, the returned images generate exactly
`Alt(t)`. -/
theorem closureList_repImgs_eq_of_isAltTest (hq : IsSimpleQuot X gR)
    (hA : isAltTest M O X gR = true) :
    closureList (repImgs O X gR) = alternatingGroup (Fin (repDeg O X gR)) := by
  rw [← range_repHom M O hq]
  exact ((isAltTest_iff_range M O hq).1 hA).2

/-- **Lemma 10, the image of `α_i`**: if the test holds, every homomorphism meeting the oracle's
specification (generators to the returned images) has image `Alt(t)`. -/
theorem range_eq_alternatingGroup_of_spec (hq : IsSimpleQuot X gR) (hA : isAltTest M O X gR = true)
    (φ : closureList X →* Perm (Fin (repDeg O X gR)))
    (hφ : repImgs O X gR = X.attach.map fun x => φ ⟨x.1, Subgroup.subset_closure x.2⟩) :
    φ.range = alternatingGroup (Fin (repDeg O X gR)) := by
  rw [← repHom_eq_of_spec M O hq φ hφ]
  exact ((isAltTest_iff_range M O hq).1 hA).2

/-- If the test holds, the image of `α` has order `t!/2`. -/
theorem card_range_of_isAltTest (hq : IsSimpleQuot X gR) (hA : isAltTest M O X gR = true) :
    Nat.card (repHom M O hq).range = (repDeg O X gR).factorial / 2 := by
  obtain ⟨h7, hr⟩ := (isAltTest_iff_range M O hq).1 hA
  rw [hr, nat_card_alternatingGroup_fin (by omega)]

end AltTest

/-! ### Searching for a bijection by propagation -/

section Transport

variable {t t' : ℕ}

/-- The candidate bijection with `0 ↦ c` (more generally `ω₀ ↦ c`), propagated along the orbit
transversal of `ω₀` under `⟨a⟩`: the point `a_p(ω₀)` (for the transversal program `p`) goes to
`b_p(c)`. -/
def betaCand (a : List (Perm (Fin t))) (b : List (Perm (Fin t'))) (ω₀ : Fin t) (c : Fin t') :
    Fin t → Fin t' :=
  let L := PermGroup.orbitTransversal a ω₀
  fun ω => SLP.eval b (PermGroup.transProg L ω) c

/-- `f` intertwines the generator lists: `f ∘ aᵣ = bᵣ ∘ f` for corresponding entries. -/
def Intertw (a : List (Perm (Fin t))) (b : List (Perm (Fin t'))) (f : Fin t → Fin t') : Prop :=
  ∀ pq ∈ a.zip b, ∀ ω, f (pq.1 ω) = pq.2 (f ω)

/-- `Intertw` is decidable (finitely many entries and points). -/
instance decidableIntertw (a : List (Perm (Fin t))) (b : List (Perm (Fin t')))
    (f : Fin t → Fin t') : Decidable (Intertw a b f) := by
  unfold Intertw
  infer_instance

/-- The check of a candidate: `t = t'`, injective, and intertwining. -/
def betaTest (a : List (Perm (Fin t))) (b : List (Perm (Fin t'))) (f : Fin t → Fin t') : Bool :=
  decide (t = t') && decide (Function.Injective f) && decide (Intertw a b f)

/-- **"Try all images of one point and propagate these equations under generators, using
transitivity"**: the first candidate `betaCand a b 0 c` passing `betaTest`, or `none`. -/
def betaSearch (a : List (Perm (Fin t))) (b : List (Perm (Fin t'))) : Option (Fin t → Fin t') :=
  if ht : 0 < t then
    ((List.finRange t').find? fun c => betaTest a b (betaCand a b ⟨0, ht⟩ c)).map
      (betaCand a b ⟨0, ht⟩)
  else none

/-- A returned function passes the check. -/
theorem betaSearch_sound {a : List (Perm (Fin t))} {b : List (Perm (Fin t'))}
    {f : Fin t → Fin t'} (h : betaSearch a b = some f) :
    t = t' ∧ Function.Injective f ∧ Intertw a b f := by
  unfold betaSearch at h
  split_ifs at h with ht
  obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 h
  have := List.find?_some hc
  simp only [betaTest, Bool.and_eq_true, decide_eq_true_eq] at this
  exact ⟨this.1.1, this.1.2, this.2⟩

/-- An intertwining bijection conjugates the values of all programs. -/
theorem eval_conj {a : List (Perm (Fin t))} {b : List (Perm (Fin t'))}
    (hlen : a.length = b.length) (β : Fin t ≃ Fin t') (hβ : Intertw a b β) (p : SLP)
    (ω : Fin t) : SLP.eval b p (β ω) = β (SLP.eval a p ω) := by
  have hb : b = a.map β.permCongrHom.toMonoidHom := by
    apply List.ext_getElem (by rw [List.length_map, hlen])
    intro r hr1 hr2
    rw [List.getElem_map]
    apply Equiv.ext
    intro y
    have hmem : (a[r], b[r]) ∈ a.zip b := by
      rw [List.mem_iff_getElem]
      exact ⟨r, by rw [List.length_zip]; omega, List.getElem_zip⟩
    have := hβ _ hmem (β.symm y)
    rw [Equiv.apply_symm_apply] at this
    rw [← this]
    rfl
  rw [hb, SLP.eval_map]
  simp [Equiv.permCongrHom, Equiv.permCongr_apply]

/-- **Correctness of the search**: if `⟨a⟩` is transitive and there is a unique intertwining
bijection `β`, the search returns `β`. -/
theorem betaSearch_eq_some {a : List (Perm (Fin t))} {b : List (Perm (Fin t'))}
    (hlen : a.length = b.length) (ht : 0 < t)
    (htrans : ∀ ω, ω ∈ MulAction.orbit (closureList a) (⟨0, ht⟩ : Fin t))
    (β : Fin t ≃ Fin t') (hβ : Intertw a b β)
    (huniq : ∀ β' : Fin t ≃ Fin t', Intertw a b β' → β' = β) :
    betaSearch a b = some ⇑β := by
  have hcand : betaCand a b ⟨0, ht⟩ (β ⟨0, ht⟩) = ⇑β := by
    funext ω
    obtain ⟨x, hx, rfl⟩ :=
      List.mem_map.1 ((PermGroup.mem_orbitTransversal_iff a ⟨0, ht⟩ ω).2 (htrans ω))
    simp only [betaCand]
    rw [PermGroup.transProg_of_mem (PermGroup.nodup_orbitTransversal a ⟨0, ht⟩) hx,
      eval_conj hlen β hβ, PermGroup.eval_orbitTransversal a ⟨0, ht⟩ x hx]
  have htt' : t = t' := by simpa using Fintype.card_congr β
  have htest : betaTest a b (betaCand a b ⟨0, ht⟩ (β ⟨0, ht⟩)) = true := by
    rw [hcand]
    simp only [betaTest, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨htt', β.injective⟩, hβ⟩
  unfold betaSearch
  rw [dite_eq_left ht]
  obtain ⟨c, hc⟩ : ∃ c, ((List.finRange t').find? fun c =>
      betaTest a b (betaCand a b ⟨0, ht⟩ c)) = some c := by
    apply Option.isSome_iff_exists.1
    rw [List.find?_isSome]
    exact ⟨β ⟨0, ht⟩, List.mem_finRange _, htest⟩
  rw [hc, Option.map_some]
  congr 1
  have hok := List.find?_some hc
  simp only [betaTest, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨-, hinj⟩, hint⟩ := hok
  have hbij : Function.Bijective (betaCand a b ⟨0, ht⟩ c) := by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨hinj, by simp [htt']⟩
  have := huniq (Equiv.ofBijective _ hbij) hint
  rw [← this]
  rfl

end Transport

/-! ### Intertwiners between representations -/

section Intertwiners

variable (M : MembershipOracle) (O : SimpleQuotientRepOracle)

/-- The images `α_Y(h xᵣ h⁻¹)` of the generators `xᵣ` of `⟨X⟩`, evaluated by constructive
membership in `⟨Y⟩` (`repApply`). -/
def conjImgs (X Y gR : List (Perm (Fin N))) (h : Perm (Fin N)) :
    List (Perm (Fin (repDeg O Y gR))) :=
  X.map fun x => repApply M O Y gR (h * x * h⁻¹)

/-- `β` intertwines `α_X` with `y ↦ α_Y(h y h⁻¹)` on `⟨X⟩`:
`β (α_X(y) ω) = α_Y(h y h⁻¹) (β ω)` for all `y ∈ ⟨X⟩` (the paper's
`β_{h,i} α_i(x) = α_{hi}(h x h⁻¹) β_{h,i}`). -/
def IsIntertwiner (X Y gR : List (Perm (Fin N))) (h : Perm (Fin N))
    (β : Fin (repDeg O X gR) → Fin (repDeg O Y gR)) : Prop :=
  ∀ y ∈ closureList X, ∀ ω, β (repApply M O X gR y ω) = repApply M O Y gR (h * y * h⁻¹) (β ω)

variable {X Y gR : List (Perm (Fin N))}

/-- The zipped lists of images, as a map over the generators. -/
theorem zip_repImgs_conjImgs (hq : IsSimpleQuot X gR) (h : Perm (Fin N)) :
    (repImgs O X gR).zip (conjImgs M O X Y gR h) =
      X.attach.map fun x => (repApply M O X gR x.1, repApply M O Y gR (h * x.1 * h⁻¹)) := by
  rw [repImgs_eq M O hq, conjImgs,
    ← List.attach_map_val (l := X) (f := fun x => repApply M O Y gR (h * x * h⁻¹)), List.zip_map']
  rfl

/-- An intertwiner on `⟨X⟩` intertwines the generator images. -/
theorem intertw_of_isIntertwiner (hq : IsSimpleQuot X gR) {h : Perm (Fin N)}
    {β : Fin (repDeg O X gR) → Fin (repDeg O Y gR)} (hβ : IsIntertwiner M O X Y gR h β) :
    Intertw (repImgs O X gR) (conjImgs M O X Y gR h) β := by
  intro pq hpq ω
  rw [zip_repImgs_conjImgs M O hq] at hpq
  obtain ⟨x, -, rfl⟩ := List.mem_map.1 hpq
  exact hβ x.1 (mem_closureList x.2) ω

/-- **Propagation under generators**: a bijection intertwining the generator images is an
intertwiner on all of `⟨X⟩`. -/
theorem isIntertwiner_of_intertw (hq : IsSimpleQuot X gR) (hqY : IsSimpleQuot Y gR)
    {h : Perm (Fin N)} (hXY : closureList Y = closureList (conjList h X))
    (β : Fin (repDeg O X gR) ≃ Fin (repDeg O Y gR))
    (hβ : Intertw (repImgs O X gR) (conjImgs M O X Y gR h) β) :
    IsIntertwiner M O X Y gR h β := by
  let F₁ : closureList X →* Perm (Fin (repDeg O Y gR)) :=
    β.permCongrHom.toMonoidHom.comp (repHom M O hq)
  let F₂ : closureList X →* Perm (Fin (repDeg O Y gR)) :=
    (repHom M O hqY).comp (conjEquiv h hXY).toMonoidHom
  have hF : F₁ = F₂ := by
    apply MonoidHom.eq_of_eqOn_dense Subgroup.closure_closure_coe_preimage
    intro y hy
    apply Equiv.ext
    intro z
    have hmem : (repApply M O X gR y.1, repApply M O Y gR (h * y.1 * h⁻¹)) ∈
        (repImgs O X gR).zip (conjImgs M O X Y gR h) := by
      rw [zip_repImgs_conjImgs M O hq]
      exact List.mem_map.2 ⟨⟨y.1, hy⟩, List.mem_attach _ _, rfl⟩
    have h' : β (repApply M O X gR y.1 (β.symm z)) =
        repApply M O Y gR (h * y.1 * h⁻¹) (β (β.symm z)) := hβ _ hmem (β.symm z)
    rw [Equiv.apply_symm_apply] at h'
    exact h'
  intro y hy ω
  have := congrArg (fun F : closureList X →* Perm (Fin (repDeg O Y gR)) => F ⟨y, hy⟩ (β ω)) hF
  have e1 : (F₁ ⟨y, hy⟩) (β ω) = β (repApply M O X gR y ω) := by
    show β (repApply M O X gR y (β.symm (β ω))) = β (repApply M O X gR y ω)
    rw [Equiv.symm_apply_apply]
  have e2 : (F₂ ⟨y, hy⟩) (β ω) = repApply M O Y gR (h * y * h⁻¹) (β ω) := rfl
  rw [e1, e2] at this
  exact this

/-- **Uniqueness of intertwiners** (trivial centralizer of `Alt(t)`): if the test holds for `X`,
two intertwining bijections coincide. -/
theorem isIntertwiner_unique (hq : IsSimpleQuot X gR) (hA : isAltTest M O X gR = true)
    {h : Perm (Fin N)} {β β' : Fin (repDeg O X gR) ≃ Fin (repDeg O Y gR)}
    (hβ : IsIntertwiner M O X Y gR h β) (hβ' : IsIntertwiner M O X Y gR h β') : β = β' := by
  obtain ⟨h7, hr⟩ := (isAltTest_iff_range M O hq).1 hA
  have hτ : β.trans β'.symm ∈
      Subgroup.centralizer (alternatingGroup (Fin (repDeg O X gR)) : Set (Perm (Fin _))) := by
    rw [Subgroup.mem_centralizer_iff]
    intro x hx
    have hx' : x ∈ (repHom M O hq).range := by
      rw [hr]
      exact hx
    obtain ⟨y, rfl⟩ := hx'
    apply Equiv.ext
    intro ω
    simp only [Perm.mul_apply, Equiv.trans_apply, repHom_apply]
    apply β'.injective
    rw [Equiv.apply_symm_apply, hβ' y.1 y.2, Equiv.apply_symm_apply, hβ y.1 y.2]
  rw [centralizer_alternatingGroup_fin_eq_bot (by omega), Subgroup.mem_bot] at hτ
  apply Equiv.ext
  intro ω
  have := congrArg (fun σ : Perm (Fin (repDeg O X gR)) => β' (σ ω)) hτ
  simpa using this

/-- Intertwiners for equal target lists have equal values. -/
theorem val_eq_of_isIntertwiner (hq : IsSimpleQuot X gR) (hA : isAltTest M O X gR = true)
    {Y' : List (Perm (Fin N))} (hY : Y = Y') {h : Perm (Fin N)}
    (β : Fin (repDeg O X gR) ≃ Fin (repDeg O Y gR)) (β' : Fin (repDeg O X gR) ≃ Fin (repDeg O Y' gR))
    (hβ : IsIntertwiner M O X Y gR h β) (hβ' : IsIntertwiner M O X Y' gR h β')
    (ω : Fin (repDeg O X gR)) : (β ω : ℕ) = β' ω := by
  subst hY
  rw [isIntertwiner_unique M O hq hA hβ hβ']

/-- Composition of intertwiners (for the cocycle identity). -/
theorem isIntertwiner_comp {Z : List (Perm (Fin N))} {g h : Perm (Fin N)}
    {β₁ : Fin (repDeg O X gR) → Fin (repDeg O Y gR)} {β₂ : Fin (repDeg O Y gR) → Fin (repDeg O Z gR)}
    (h1 : IsIntertwiner M O X Y gR h β₁) (h2 : IsIntertwiner M O Y Z gR g β₂)
    (hmem : ∀ y ∈ closureList X, h * y * h⁻¹ ∈ closureList Y) :
    IsIntertwiner M O X Z gR (g * h) (β₂ ∘ β₁) := by
  intro y hy ω
  simp only [Function.comp_apply]
  rw [h1 y hy ω, h2 _ (hmem y hy) (β₁ ω)]
  have : g * (h * y * h⁻¹) * g⁻¹ = g * h * y * (g * h)⁻¹ := by group
  rw [this]

/-- **Existence and uniqueness of the bijection** (`Aut(Alt(t)) = Sym(t)`, `t ≥ 7`): if
`⟨Y⟩ = h ⟨X⟩ h⁻¹`, `h` normalizes `⟨gR⟩`, and the test holds for `X` and `Y`, there is a unique
intertwining bijection `Fin t_X ≃ Fin t_Y`. -/
theorem existsUnique_isIntertwiner (hq : IsSimpleQuot X gR) (hqY : IsSimpleQuot Y gR)
    {h : Perm (Fin N)} (hR : ∀ y, h * y * h⁻¹ ∈ closureList gR ↔ y ∈ closureList gR)
    (hXY : closureList Y = closureList (conjList h X))
    (hA : isAltTest M O X gR = true) (hB : isAltTest M O Y gR = true) :
    ∃! β : Fin (repDeg O X gR) ≃ Fin (repDeg O Y gR), IsIntertwiner M O X Y gR h β := by
  let ψ : closureList X →* Perm (Fin (repDeg O Y gR)) :=
    (repHom M O hqY).comp (conjEquiv h hXY).toMonoidHom
  have hk : (repHom M O hq).ker = ψ.ker := by
    ext y
    rw [ker_repHom M O hq, Subgroup.mem_subgroupOf, MonoidHom.mem_ker]
    simp only [ψ, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
    rw [← MonoidHom.mem_ker, ker_repHom M O hqY, Subgroup.mem_subgroupOf, coe_conjEquiv_apply, hR]
  have hr : ψ.range = (repHom M O hqY).range := by
    rw [MonoidHom.range_comp, MonoidHom.range_eq_top.2 (conjEquiv h hXY).surjective,
      ← MonoidHom.range_eq_map]
  obtain ⟨φ₀, hφ₀⟩ := exists_mulEquiv_range_of_ker_eq (repHom M O hq) ψ hk
  let φ := φ₀.trans (MulEquiv.subgroupCongr hr)
  have hφ : ∀ y : closureList X, ((φ ⟨repHom M O hq y, y, rfl⟩ : (repHom M O hqY).range) :
      Perm (Fin (repDeg O Y gR))) = repApply M O Y gR (h * y * h⁻¹) := by
    intro y
    simp only [φ, MulEquiv.trans_apply, MulEquiv.subgroupCongr_apply]
    rw [hφ₀]
    rfl
  have h7 := ((isAltTest_iff_range M O hq).1 hA).1
  obtain ⟨β, hβ, huniq⟩ := existsUnique_equiv_comp_eq_of_nat_card_eq_fin h7
    (card_range_of_isAltTest M O hq hA) (card_range_of_isAltTest M O hqY hB) φ
  refine ⟨β, ?_, fun β' hβ' => huniq β' ?_⟩
  · intro y hy ω
    have := congrFun (hβ ⟨repHom M O hq ⟨y, hy⟩, ⟨y, hy⟩, rfl⟩) ω
    simp only [Function.comp_apply] at this
    rw [hφ] at this
    exact this
  · rintro ⟨_, y, rfl⟩
    funext ω
    simp only [Function.comp_apply]
    rw [hφ]
    exact hβ' y.1 y.2 ω

end Intertwiners

/-! ### The factor permutation (conjugation permutes the factors) -/

section FactorIndex

variable (M : MembershipOracle) (Ts : List (List (Perm (Fin N)))) (gR : List (Perm (Fin N)))

/-- **The factor index `hi`**: the first `j` with `S̃_j = h S̃ᵢ h⁻¹`, tested by membership of
generators (`subgroupEqTest`); `i` if there is none. -/
def factorIndex (h : Perm (Fin N)) (i : Fin Ts.length) : Fin Ts.length :=
  ((List.finRange Ts.length).find? fun j =>
    subgroupEqTest M (conjList h (factorGens Ts gR i)) (factorGens Ts gR j)).getD i

/-- **The permutation of the factor indices** induced by `h` (by conjugation). -/
def factorPermF (h : Perm (Fin N)) : Perm (Fin Ts.length) :=
  permOfFun (factorIndex M Ts gR h)

variable {M Ts gR} {gG : List (Perm (Fin N))} {S : Subgroup (Perm (Fin N))}

/-- Each `S̃ᵢ` is listed. -/
theorem closureList_factorGens_mem (i : Fin Ts.length) :
    closureList (factorGens Ts gR i) ∈ Ts.map fun gT => preimageClosure gT gR := by
  rw [closureList_factorGens]
  exact List.mem_map.2 ⟨Ts[i], List.getElem_mem _, rfl⟩

namespace Setup

/-- Distinct indices give distinct factors. -/
theorem injective (hs : Setup gG gR S Ts) :
    Function.Injective fun i : Fin Ts.length => closureList (factorGens Ts gR i) := by
  intro i j hij
  simp only [closureList_factorGens] at hij
  apply Fin.ext
  have hi : (i : ℕ) < (Ts.map fun gT => preimageClosure gT gR).length := by simp
  have hj : (j : ℕ) < (Ts.map fun gT => preimageClosure gT gR).length := by simp
  exact (hs.factors.nodup.getElem_inj_iff (hi := hi) (hj := hj)).1 (by simpa using hij)

/-- Elements of `G` normalize `R`. -/
theorem conj_mem (hs : Setup gG gR S Ts) {h : Perm (Fin N)} (hh : h ∈ closureList gG)
    (y : Perm (Fin N)) : h * y * h⁻¹ ∈ closureList gR ↔ y ∈ closureList gR := by
  constructor
  · intro hy
    convert hs.normalIn.2 h⁻¹ (inv_mem hh) _ hy using 1
    group
  · exact hs.normalIn.2 h hh y

/-- **Conjugation permutes the factors** (from `isMinimalNormalMod_comap_conj` and
`IsSimpleFactorList.mem_iff`): `h S̃ᵢ h⁻¹` is some `S̃_j`. -/
theorem exists_conj (hs : Setup gG gR S Ts) {h : Perm (Fin N)} (hh : h ∈ closureList gG)
    (i : Fin Ts.length) :
    ∃ j : Fin Ts.length,
      closureList (factorGens Ts gR j) = closureList (conjList h (factorGens Ts gR i)) := by
  have hF := hs.factors.isMinimalNormalMod (closureList_factorGens_mem i)
  have hc := isMinimalNormalMod_comap_conj hs.normalIn.2 hs.normalizes (inv_mem hh) hF
  rw [comap_conj_inv_eq_map_conj, ← closureList_conjList] at hc
  obtain ⟨gT, hgT, heq⟩ := List.mem_map.1 (hs.factors.mem_iff.2 hc)
  obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hgT
  exact ⟨⟨n, hn⟩, by rw [closureList_factorGens]; exact heq⟩

/-- Each `S̃ᵢ/R` meets the preconditions of [LST26]. -/
theorem isSimpleQuot (hs : Setup gG gR S Ts) (i : Fin Ts.length) :
    IsSimpleQuot (factorGens Ts gR i) gR := by
  have hmem : preimageClosure Ts[i] gR ∈ Ts.map fun gT => preimageClosure gT gR :=
    List.mem_map.2 ⟨Ts[i], List.getElem_mem _, rfl⟩
  have hF := hs.factors
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [closureList_factorGens]
    exact le_sup_right
  · intro a ha b hb
    rw [closureList_factorGens] at ha
    exact hF.base_normalIn.2 a ((hF.normalIn _ hmem).1 ha) b hb
  · rw [closureList_factorGens]
    exact hF.isSimpleMod _ hmem
  · rw [closureList_factorGens]
    exact hF.isNonabelianMod _ hmem

end Setup

/-- **The factor index is correct**: `S̃_{hi} = h S̃ᵢ h⁻¹` for `h ∈ G`. -/
theorem closureList_factorGens_factorIndex (hs : Setup gG gR S Ts) {h : Perm (Fin N)}
    (hh : h ∈ closureList gG) (i : Fin Ts.length) :
    closureList (factorGens Ts gR (factorIndex M Ts gR h i)) =
      closureList (conjList h (factorGens Ts gR i)) := by
  obtain ⟨j, hj⟩ := hs.exists_conj hh i
  obtain ⟨j', hj'⟩ : ∃ j', ((List.finRange Ts.length).find? fun j =>
      subgroupEqTest M (conjList h (factorGens Ts gR i)) (factorGens Ts gR j)) = some j' := by
    apply Option.isSome_iff_exists.1
    rw [List.find?_isSome]
    exact ⟨j, List.mem_finRange j, (subgroupEqTest_eq_true_iff M _ _).2 hj.symm⟩
  have hj'' := List.find?_some hj'
  replace hj'' :
      subgroupEqTest M (conjList h (factorGens Ts gR i)) (factorGens Ts gR j') = true := hj''
  unfold factorIndex
  rw [hj', Option.getD_some]
  exact ((subgroupEqTest_eq_true_iff M _ _).1 hj'').symm

/-- The factor index is the unique `j` with `S̃_j = h S̃ᵢ h⁻¹`. -/
theorem factorIndex_eq_iff (hs : Setup gG gR S Ts) {h : Perm (Fin N)} (hh : h ∈ closureList gG)
    (i j : Fin Ts.length) :
    factorIndex M Ts gR h i = j ↔
      closureList (factorGens Ts gR j) = closureList (conjList h (factorGens Ts gR i)) := by
  constructor
  · rintro rfl
    exact closureList_factorGens_factorIndex hs hh i
  · intro hj
    exact hs.injective ((closureList_factorGens_factorIndex hs hh i).trans hj.symm)

/-- The factor indices form an action: `(gh)i = g(hi)`. -/
theorem factorIndex_mul (hs : Setup gG gR S Ts) {g h : Perm (Fin N)} (hg : g ∈ closureList gG)
    (hh : h ∈ closureList gG) (i : Fin Ts.length) :
    factorIndex M Ts gR (g * h) i = factorIndex M Ts gR g (factorIndex M Ts gR h i) := by
  rw [factorIndex_eq_iff hs (mul_mem hg hh), closureList_factorGens_factorIndex hs hg,
    closureList_conjList, closureList_factorGens_factorIndex hs hh, ← closureList_conjList,
    conjList_mul]

/-- `1i = i`. -/
theorem factorIndex_one (hs : Setup gG gR S Ts) (i : Fin Ts.length) :
    factorIndex M Ts gR 1 i = i := by
  rw [factorIndex_eq_iff hs (one_mem _), conjList_one]

/-- The factor index map of `h ∈ G` is injective. -/
theorem factorIndex_injective (hs : Setup gG gR S Ts) {h : Perm (Fin N)}
    (hh : h ∈ closureList gG) : Function.Injective (factorIndex M Ts gR h) := by
  intro i i' hii'
  have := congrArg (factorIndex M Ts gR h⁻¹) hii'
  rwa [← factorIndex_mul hs (inv_mem hh) hh, ← factorIndex_mul hs (inv_mem hh) hh,
    inv_mul_cancel, factorIndex_one hs, factorIndex_one hs] at this

/-- `factorPermF` is the factor index map. -/
theorem coe_factorPermF (hs : Setup gG gR S Ts) {h : Perm (Fin N)} (hh : h ∈ closureList gG) :
    ⇑(factorPermF M Ts gR h) = factorIndex M Ts gR h :=
  coe_permOfFun (factorIndex_injective hs hh)

/-- **Lemma 10, conjugation permutes the factors**: `h S̃ᵢ h⁻¹ = S̃_{hi}` as preimages, for
`h ∈ G` and `hi = factorPermF M Ts gR h i`. -/
theorem factorPermF_spec (hs : Setup gG gR S Ts) {h : Perm (Fin N)} (hh : h ∈ closureList gG)
    (i : Fin Ts.length) :
    preimageClosure Ts[factorPermF M Ts gR h i] gR =
      (preimageClosure Ts[i] gR).map (MulAut.conj h).toMonoidHom := by
  rw [← closureList_factorGens, ← closureList_factorGens, coe_factorPermF hs hh,
    closureList_factorGens_factorIndex hs hh, closureList_conjList]

/-- The index `hi` is the only `j` with `S̃_j = h S̃ᵢ h⁻¹`. -/
theorem factorPermF_unique (hs : Setup gG gR S Ts) {h : Perm (Fin N)} (hh : h ∈ closureList gG)
    {i j : Fin Ts.length}
    (hj : preimageClosure Ts[j] gR = (preimageClosure Ts[i] gR).map (MulAut.conj h).toMonoidHom) :
    factorPermF M Ts gR h i = j := by
  rw [coe_factorPermF hs hh, factorIndex_eq_iff hs hh, closureList_factorGens,
    closureList_conjList, closureList_factorGens, hj]

/-- **The factor permutation is an action**: `π_{gh} = π_g π_h` on `G`. -/
theorem factorPermF_mul (hs : Setup gG gR S Ts) {g h : Perm (Fin N)} (hg : g ∈ closureList gG)
    (hh : h ∈ closureList gG) :
    factorPermF M Ts gR (g * h) = factorPermF M Ts gR g * factorPermF M Ts gR h :=
  Equiv.ext fun i => by
    rw [Perm.mul_apply, coe_factorPermF hs (mul_mem hg hh), coe_factorPermF hs hg,
      coe_factorPermF hs hh, factorIndex_mul hs hg hh]

/-- `π_1 = 1`. -/
theorem factorPermF_one (hs : Setup gG gR S Ts) : factorPermF M Ts gR 1 = 1 :=
  Equiv.ext fun i => by
    rw [coe_factorPermF hs (one_mem _), factorIndex_one hs, Perm.one_apply]

variable (M) in
/-- **The action on factor indices** as a homomorphism on any `H ≤ G` (for instance
`H = ⟨gH⟩` from Lemma 9). -/
def factorPermHom (hs : Setup gG gR S Ts) (H : Subgroup (Perm (Fin N)))
    (hH : H ≤ closureList gG) : H →* Perm (Fin Ts.length) where
  toFun h := factorPermF M Ts gR h
  map_one' := factorPermF_one hs
  map_mul' g h := factorPermF_mul hs (hH g.2) (hH h.2)

variable (M) in
/-- The value of `factorPermHom`. -/
theorem factorPermHom_apply (hs : Setup gG gR S Ts) (H : Subgroup (Perm (Fin N)))
    (hH : H ≤ closureList gG) (h : H) : factorPermHom M hs H hH h = factorPermF M Ts gR h :=
  rfl

end FactorIndex

/-! ### The alternating factors under conjugation -/

section Factors

variable {M : MembershipOracle} {O : SimpleQuotientRepOracle} {Ts : List (List (Perm (Fin N)))}
  {gR gG : List (Perm (Fin N))} {S : Subgroup (Perm (Fin N))}

/-- **Lemma 10, identifying `I_A`** for the factors: the test holds for `i` iff
`S̃ᵢ/R ≅ Alt(t)` for some `t ≥ 7`. -/
theorem isAltTest_factor_iff_exists (hs : Setup gG gR S Ts) (i : Fin Ts.length) :
    isAltTest M O (factorGens Ts gR i) gR = true ↔
      ∃ t, 7 ≤ t ∧ IsAltMod (closureList gR) (preimageClosure Ts[i] gR) t := by
  rw [isAltTest_iff_exists M O (hs.isSimpleQuot i), closureList_factorGens]

/-- **Lemma 10, identifying `I_A`** for the factors: the test holds for `i` iff `tᵢ ≥ 7` and
`S̃ᵢ/R ≅ Alt(tᵢ)`. -/
theorem isAltTest_factor_iff (hs : Setup gG gR S Ts) (i : Fin Ts.length) :
    isAltTest M O (factorGens Ts gR i) gR = true ↔
      7 ≤ repDeg O (factorGens Ts gR i) gR ∧
        IsAltMod (closureList gR) (preimageClosure Ts[i] gR) (repDeg O (factorGens Ts gR i) gR) := by
  rw [isAltTest_iff_isAltMod M O (hs.isSimpleQuot i), closureList_factorGens]

/-- **`hi ∈ I_A` for `i ∈ I_A`**: conjugation preserves `S̃ᵢ/R ≅ Alt(t)`. -/
theorem isAltTest_factorIndex (hs : Setup gG gR S Ts) {h : Perm (Fin N)}
    (hh : h ∈ closureList gG) {i : Fin Ts.length}
    (hA : isAltTest M O (factorGens Ts gR i) gR = true) :
    isAltTest M O (factorGens Ts gR (factorIndex M Ts gR h i)) gR = true := by
  obtain ⟨t, h7, hAlt⟩ := (isAltTest_iff_exists M O (hs.isSimpleQuot i)).1 hA
  exact (isAltTest_iff_exists M O (hs.isSimpleQuot _)).2 ⟨t, h7,
    hAlt.of_mulEquiv (conjEquiv h (closureList_factorGens_factorIndex hs hh i))
      fun y => hs.conj_mem hh y⟩

/-- **`t_{hi} = tᵢ`** for `i ∈ I_A`. -/
theorem repDeg_factorIndex (hs : Setup gG gR S Ts) {h : Perm (Fin N)}
    (hh : h ∈ closureList gG) {i : Fin Ts.length}
    (hA : isAltTest M O (factorGens Ts gR i) gR = true) :
    repDeg O (factorGens Ts gR (factorIndex M Ts gR h i)) gR = repDeg O (factorGens Ts gR i) gR := by
  obtain ⟨h7, hAlt⟩ := (isAltTest_iff_isAltMod M O (hs.isSimpleQuot i)).1 hA
  exact repDeg_eq_of_isAltMod (hs.isSimpleQuot _) h7
    (hAlt.of_mulEquiv (conjEquiv h (closureList_factorGens_factorIndex hs hh i))
      fun y => hs.conj_mem hh y)

end Factors

/-! ### The bijections `β_{h,i}` -/

section Beta

variable (M : MembershipOracle) (O : SimpleQuotientRepOracle) (Ts : List (List (Perm (Fin N))))
  (gR : List (Perm (Fin N)))

/-- **The bijection `β_{h,i}`**, computed as in the paper: `betaSearch` on the images
`αᵢ(xᵣ)` (returned by [LST26]) and `α_{hi}(h xᵣ h⁻¹)` (by constructive membership in `S̃_{hi}`)
of the generators `xᵣ` of `S̃ᵢ`. -/
def betaF (h : Perm (Fin N)) (i : Fin Ts.length) :
    Option (Fin (repDeg O (factorGens Ts gR i) gR) →
      Fin (repDeg O (factorGens Ts gR (factorIndex M Ts gR h i)) gR)) :=
  betaSearch (repImgs O (factorGens Ts gR i) gR)
    (conjImgs M O (factorGens Ts gR i) (factorGens Ts gR (factorIndex M Ts gR h i)) gR h)

/-- The computed `β_{h,i}` on local coordinates, as a function `ℕ → ℕ` (identity off
`Fin tᵢ` and when the search fails). -/
def betaVal (h : Perm (Fin N)) (i : Fin Ts.length) (ω : ℕ) : ℕ :=
  match betaF M O Ts gR h i with
  | some f => if hω : ω < repDeg O (factorGens Ts gR i) gR then (f ⟨ω, hω⟩ : ℕ) else ω
  | none => ω

variable {M O Ts gR} {gG : List (Perm (Fin N))} {S : Subgroup (Perm (Fin N))}

/-- **Lemma 10, the bijections `β_{h,i}`**: for `h ∈ G` and `i ∈ I_A`, there is a unique
bijection `β : Ω_i ≃ Ω_{hi}` with `β (αᵢ(y) ω) = α_{hi}(h y h⁻¹) (β ω)` for all `y ∈ S̃ᵢ`. -/
theorem existsUnique_betaF (hs : Setup gG gR S Ts) {h : Perm (Fin N)} (hh : h ∈ closureList gG)
    {i : Fin Ts.length} (hA : isAltTest M O (factorGens Ts gR i) gR = true) :
    ∃! β : Fin (repDeg O (factorGens Ts gR i) gR) ≃
        Fin (repDeg O (factorGens Ts gR (factorIndex M Ts gR h i)) gR),
      IsIntertwiner M O (factorGens Ts gR i) (factorGens Ts gR (factorIndex M Ts gR h i)) gR h β :=
  existsUnique_isIntertwiner M O (hs.isSimpleQuot i) (hs.isSimpleQuot _) (hs.conj_mem hh)
    (closureList_factorGens_factorIndex hs hh i) hA (isAltTest_factorIndex hs hh hA)

/-- **The search computes `β_{h,i}`**: for `h ∈ G` and `i ∈ I_A`, `betaF` returns the unique
intertwining bijection. -/
theorem betaF_eq_some (hs : Setup gG gR S Ts) {h : Perm (Fin N)} (hh : h ∈ closureList gG)
    {i : Fin Ts.length} (hA : isAltTest M O (factorGens Ts gR i) gR = true)
    (β : Fin (repDeg O (factorGens Ts gR i) gR) ≃
      Fin (repDeg O (factorGens Ts gR (factorIndex M Ts gR h i)) gR))
    (hβ : IsIntertwiner M O (factorGens Ts gR i) (factorGens Ts gR (factorIndex M Ts gR h i)) gR
      h β) :
    betaF M O Ts gR h i = some ⇑β := by
  have hq := hs.isSimpleQuot i
  obtain ⟨β₀, -, huniq⟩ := existsUnique_betaF hs hh hA
  have h7 := ((isAltTest_iff_range M O hq).1 hA).1
  refine betaSearch_eq_some ?_ (by omega) (fun ω => ?_) β (intertw_of_isIntertwiner M O hq hβ)
    (fun β' hβ' => ?_)
  · rw [repImgs_eq M O hq, conjImgs, List.length_map, List.length_map, List.length_attach]
  · rw [closureList_repImgs_eq_of_isAltTest M O hq hA]
    have : MulAction.IsPretransitive (alternatingGroup (Fin (repDeg O (factorGens Ts gR i) gR)))
        (Fin (repDeg O (factorGens Ts gR i) gR)) :=
      alternatingGroup.isPretransitive_of_three_le_card _
        (by rw [Nat.card_eq_fintype_card, Fintype.card_fin]; omega)
    exact MulAction.mem_orbit_iff.2 (MulAction.exists_smul_eq _ _ _)
  · rw [huniq β' (isIntertwiner_of_intertw M O hq (hs.isSimpleQuot _)
      (closureList_factorGens_factorIndex hs hh i) β' hβ'), huniq β hβ]

/-- `betaVal` gives the values of `β_{h,i}`. -/
theorem betaVal_eq (hs : Setup gG gR S Ts) {h : Perm (Fin N)} (hh : h ∈ closureList gG)
    {i : Fin Ts.length} (hA : isAltTest M O (factorGens Ts gR i) gR = true)
    (β : Fin (repDeg O (factorGens Ts gR i) gR) ≃
      Fin (repDeg O (factorGens Ts gR (factorIndex M Ts gR h i)) gR))
    (hβ : IsIntertwiner M O (factorGens Ts gR i) (factorGens Ts gR (factorIndex M Ts gR h i)) gR
      h β)
    (ω : ℕ) (hω : ω < repDeg O (factorGens Ts gR i) gR) :
    betaVal M O Ts gR h i ω = β ⟨ω, hω⟩ := by
  unfold betaVal
  rw [betaF_eq_some hs hh hA β hβ]
  simp [hω]

/-- **The cocycle identity `β_{gh,i} = β_{g,hi} β_{h,i}`** (from uniqueness), on local
coordinates. -/
theorem betaVal_mul (hs : Setup gG gR S Ts) {g h : Perm (Fin N)} (hg : g ∈ closureList gG)
    (hh : h ∈ closureList gG) {i : Fin Ts.length}
    (hA : isAltTest M O (factorGens Ts gR i) gR = true) (ω : ℕ)
    (hω : ω < repDeg O (factorGens Ts gR i) gR) :
    betaVal M O Ts gR (g * h) i ω =
      betaVal M O Ts gR g (factorIndex M Ts gR h i) (betaVal M O Ts gR h i ω) := by
  have hq := hs.isSimpleQuot i
  have hAj := isAltTest_factorIndex (M := M) hs hh hA
  obtain ⟨β₁, hβ₁, -⟩ := existsUnique_betaF hs hh hA
  obtain ⟨β₂, hβ₂, -⟩ := existsUnique_betaF hs hg hAj
  obtain ⟨β₃, hβ₃, -⟩ := existsUnique_betaF hs (mul_mem hg hh) hA
  rw [betaVal_eq hs hh hA β₁ hβ₁ ω hω, betaVal_eq hs hg hAj β₂ hβ₂ _ (β₁ ⟨ω, hω⟩).2,
    betaVal_eq hs (mul_mem hg hh) hA β₃ hβ₃ ω hω, Fin.eta]
  have hcomp := isIntertwiner_comp M O hβ₁ hβ₂
    (fun y hy => conj_mem_of_closureList_eq (closureList_factorGens_factorIndex hs hh i) hy)
  exact val_eq_of_isIntertwiner M O hq hA
    (congrArg (factorGens Ts gR) (factorIndex_mul hs hg hh i)) β₃ (β₁.trans β₂) hβ₃ hcomp
    ⟨ω, hω⟩

/-- **The cocycle identity `β_{gh,i} = β_{g,hi} β_{h,i}`** for the unique intertwining bijections
(`existsUnique_betaF`), compared by values (the blocks `Ω_{(gh)i}` and `Ω_{g(hi)}` coincide since
`(gh)i = g(hi)`, `factorIndex_mul`). -/
theorem intertwiner_mul (hs : Setup gG gR S Ts) {g h : Perm (Fin N)} (hg : g ∈ closureList gG)
    (hh : h ∈ closureList gG) {i : Fin Ts.length}
    (hA : isAltTest M O (factorGens Ts gR i) gR = true)
    (β₁ : Fin (repDeg O (factorGens Ts gR i) gR) ≃
      Fin (repDeg O (factorGens Ts gR (factorIndex M Ts gR h i)) gR))
    (hβ₁ : IsIntertwiner M O (factorGens Ts gR i) (factorGens Ts gR (factorIndex M Ts gR h i)) gR
      h β₁)
    (β₂ : Fin (repDeg O (factorGens Ts gR (factorIndex M Ts gR h i)) gR) ≃
      Fin (repDeg O (factorGens Ts gR (factorIndex M Ts gR g (factorIndex M Ts gR h i))) gR))
    (hβ₂ : IsIntertwiner M O (factorGens Ts gR (factorIndex M Ts gR h i))
      (factorGens Ts gR (factorIndex M Ts gR g (factorIndex M Ts gR h i))) gR g β₂)
    (β₃ : Fin (repDeg O (factorGens Ts gR i) gR) ≃
      Fin (repDeg O (factorGens Ts gR (factorIndex M Ts gR (g * h) i)) gR))
    (hβ₃ : IsIntertwiner M O (factorGens Ts gR i)
      (factorGens Ts gR (factorIndex M Ts gR (g * h) i)) gR (g * h) β₃)
    (ω : Fin (repDeg O (factorGens Ts gR i) gR)) : (β₃ ω : ℕ) = β₂ (β₁ ω) := by
  have hcomp := isIntertwiner_comp M O hβ₁ hβ₂
    (fun y hy => conj_mem_of_closureList_eq (closureList_factorGens_factorIndex hs hh i) hy)
  exact val_eq_of_isIntertwiner M O (hs.isSimpleQuot i) hA
    (congrArg (factorGens Ts gR) (factorIndex_mul hs hg hh i)) β₃ (β₁.trans β₂) hβ₃ hcomp ω

/-- `β_{1,i}` is the identity. -/
theorem betaVal_one (hs : Setup gG gR S Ts) {i : Fin Ts.length}
    (hA : isAltTest M O (factorGens Ts gR i) gR = true) (ω : ℕ)
    (hω : ω < repDeg O (factorGens Ts gR i) gR) : betaVal M O Ts gR 1 i ω = ω := by
  have hq := hs.isSimpleQuot i
  obtain ⟨β, hβ, -⟩ := existsUnique_betaF hs (one_mem _) hA
  rw [betaVal_eq hs (one_mem _) hA β hβ ω hω]
  have hid : IsIntertwiner M O (factorGens Ts gR i) (factorGens Ts gR i) gR 1 (Equiv.refl _) := by
    intro y _ ω
    simp
  exact val_eq_of_isIntertwiner M O hq hA (congrArg (factorGens Ts gR) (factorIndex_one hs i))
    β (Equiv.refl _) hβ hid ⟨ω, hω⟩

/-- `β_{h,i}` lands in `Fin t_{hi}`. -/
theorem betaVal_lt (hs : Setup gG gR S Ts) {h : Perm (Fin N)} (hh : h ∈ closureList gG)
    {i : Fin Ts.length} (hA : isAltTest M O (factorGens Ts gR i) gR = true) (ω : ℕ)
    (hω : ω < repDeg O (factorGens Ts gR i) gR) :
    betaVal M O Ts gR h i ω < repDeg O (factorGens Ts gR (factorIndex M Ts gR h i)) gR := by
  obtain ⟨β, hβ, -⟩ := existsUnique_betaF hs hh hA
  rw [betaVal_eq hs hh hA β hβ ω hω]
  exact (β ⟨ω, hω⟩).2

end Beta

/-! ### The combined action on `Ω_A` -/

section Action

variable (M : MembershipOracle) (O : SimpleQuotientRepOracle) (Ts : List (List (Perm (Fin N))))
  (gR : List (Perm (Fin N)))

/-- The block size of factor `i` in `Ω_A`: `tᵢ` if `i ∈ I_A` (the test holds), else `0`. -/
def altDeg (i : Fin Ts.length) : ℕ :=
  if isAltTest M O (factorGens Ts gR i) gR then repDeg O (factorGens Ts gR i) gR else 0

/-- `|Ω_A| = Σ_{i ∈ I_A} tᵢ`. -/
abbrev altTotal : ℕ :=
  ∑ i, altDeg M O Ts gR i

/-- `altTotal` is the sum of the degrees over `I_A`. -/
theorem altTotal_eq_sum_filter :
    altTotal M O Ts gR = ∑ i ∈ Finset.univ.filter
      (fun i => isAltTest M O (factorGens Ts gR i) gR = true), repDeg O (factorGens Ts gR i) gR := by
  rw [Finset.sum_filter]
  rfl

/-- The action of `h` on `Σᵢ Fin (altDeg i)`: `(i, ω) ↦ (hi, β_{h,i}(ω))` (identity where the
computed data is inconsistent, which does not happen for `h ∈ G`). -/
def altSigma (h : Perm (Fin N)) (p : (i : Fin Ts.length) × Fin (altDeg M O Ts gR i)) :
    (i : Fin Ts.length) × Fin (altDeg M O Ts gR i) :=
  if hv : betaVal M O Ts gR h p.1 p.2 < altDeg M O Ts gR (factorIndex M Ts gR h p.1) then
    ⟨factorIndex M Ts gR h p.1, ⟨betaVal M O Ts gR h p.1 p.2, hv⟩⟩
  else p

/-- The action of `h` on `Ω_A = Fin altTotal`, through `finSigmaFinEquiv`. -/
def altFun (h : Perm (Fin N)) (p : Fin (altTotal M O Ts gR)) : Fin (altTotal M O Ts gR) :=
  finSigmaFinEquiv (n := altDeg M O Ts gR)
    (altSigma M O Ts gR h ((finSigmaFinEquiv (n := altDeg M O Ts gR)).symm p))

/-- **The combined action of Lemma 10 on `Ω_A`** (`J` "acting by the `β_{h,i}` and by conjugation
on factor indices", restricted to the alternating factors) as a permutation of `Fin altTotal`. -/
def altActionF (h : Perm (Fin N)) : Perm (Fin (altTotal M O Ts gR)) :=
  permOfFun (altFun M O Ts gR h)

variable {M O Ts gR} {gG : List (Perm (Fin N))} {S : Subgroup (Perm (Fin N))}

/-- For `i ∈ I_A`, the block of `i` has size `tᵢ`. -/
theorem altDeg_of_isAltTest {i : Fin Ts.length}
    (hA : isAltTest M O (factorGens Ts gR i) gR = true) :
    altDeg M O Ts gR i = repDeg O (factorGens Ts gR i) gR :=
  ite_eq_left hA

/-- Nonempty blocks belong to `I_A`. -/
theorem isAltTest_of_lt_altDeg {i : Fin Ts.length} {ω : ℕ} (hω : ω < altDeg M O Ts gR i) :
    isAltTest M O (factorGens Ts gR i) gR = true := by
  unfold altDeg at hω
  split_ifs at hω with hA
  · exact hA
  · omega

/-- The value `β_{h,i}(ω)` lies in the block of `hi`. -/
theorem betaVal_lt_altDeg (hs : Setup gG gR S Ts) {h : Perm (Fin N)} (hh : h ∈ closureList gG)
    (i : Fin Ts.length) (ω : Fin (altDeg M O Ts gR i)) :
    betaVal M O Ts gR h i ω < altDeg M O Ts gR (factorIndex M Ts gR h i) := by
  have hA := isAltTest_of_lt_altDeg ω.2
  rw [altDeg_of_isAltTest (isAltTest_factorIndex hs hh hA)]
  exact betaVal_lt hs hh hA ω (by rw [← altDeg_of_isAltTest hA]; exact ω.2)

/-- `altSigma` on a point whose image lies in the right block. -/
theorem altSigma_mk_of_lt {h : Perm (Fin N)} {i : Fin Ts.length} {ω : Fin (altDeg M O Ts gR i)}
    (hv : betaVal M O Ts gR h i ω < altDeg M O Ts gR (factorIndex M Ts gR h i)) :
    altSigma M O Ts gR h ⟨i, ω⟩ = ⟨factorIndex M Ts gR h i, ⟨betaVal M O Ts gR h i ω, hv⟩⟩ :=
  dite_eq_left hv

/-- `altSigma` is an action on `G`. -/
theorem altSigma_mul (hs : Setup gG gR S Ts) {g h : Perm (Fin N)} (hg : g ∈ closureList gG)
    (hh : h ∈ closureList gG) (p : (i : Fin Ts.length) × Fin (altDeg M O Ts gR i)) :
    altSigma M O Ts gR (g * h) p = altSigma M O Ts gR g (altSigma M O Ts gR h p) := by
  obtain ⟨i, ω⟩ := p
  have hA := isAltTest_of_lt_altDeg ω.2
  have hωt : (ω : ℕ) < repDeg O (factorGens Ts gR i) gR := by
    rw [← altDeg_of_isAltTest hA]
    exact ω.2
  have hv1 := betaVal_lt_altDeg hs hh i ω
  rw [altSigma_mk_of_lt hv1]
  have hv2 := betaVal_lt_altDeg hs hg (factorIndex M Ts gR h i) ⟨_, hv1⟩
  rw [altSigma_mk_of_lt hv2]
  have hv3 := betaVal_lt_altDeg hs (mul_mem hg hh) i ω
  rw [altSigma_mk_of_lt hv3, Sigma.mk.injEq]
  have e1 := factorIndex_mul (M := M) hs hg hh i
  refine ⟨e1, (Fin.heq_ext_iff (congrArg (altDeg M O Ts gR) e1)).2 ?_⟩
  exact betaVal_mul hs hg hh hA ω hωt

/-- `altSigma 1` is the identity. -/
theorem altSigma_one (hs : Setup gG gR S Ts) (p : (i : Fin Ts.length) × Fin (altDeg M O Ts gR i)) :
    altSigma M O Ts gR 1 p = p := by
  obtain ⟨i, ω⟩ := p
  have hA := isAltTest_of_lt_altDeg ω.2
  have hωt : (ω : ℕ) < repDeg O (factorGens Ts gR i) gR := by
    rw [← altDeg_of_isAltTest hA]
    exact ω.2
  have hv := betaVal_lt_altDeg hs (one_mem _) i ω
  rw [altSigma_mk_of_lt hv, Sigma.mk.injEq]
  have e1 := factorIndex_one (M := M) hs i
  refine ⟨e1, (Fin.heq_ext_iff (congrArg (altDeg M O Ts gR) e1)).2 ?_⟩
  exact betaVal_one hs hA ω hωt

/-- `altFun` is an action on `G`. -/
theorem altFun_mul (hs : Setup gG gR S Ts) {g h : Perm (Fin N)} (hg : g ∈ closureList gG)
    (hh : h ∈ closureList gG) (p : Fin (altTotal M O Ts gR)) :
    altFun M O Ts gR (g * h) p = altFun M O Ts gR g (altFun M O Ts gR h p) := by
  unfold altFun
  rw [Equiv.symm_apply_apply, altSigma_mul hs hg hh]

/-- `altFun 1` is the identity. -/
theorem altFun_one (hs : Setup gG gR S Ts) (p : Fin (altTotal M O Ts gR)) :
    altFun M O Ts gR 1 p = p := by
  unfold altFun
  rw [altSigma_one hs, Equiv.apply_symm_apply]

/-- `altFun h` is injective for `h ∈ G`. -/
theorem altFun_injective (hs : Setup gG gR S Ts) {h : Perm (Fin N)} (hh : h ∈ closureList gG) :
    Function.Injective (altFun M O Ts gR h) := by
  intro p q hpq
  have := congrArg (altFun M O Ts gR h⁻¹) hpq
  rwa [← altFun_mul hs (inv_mem hh) hh, ← altFun_mul hs (inv_mem hh) hh, inv_mul_cancel,
    altFun_one hs, altFun_one hs] at this

/-- `altActionF h` is `altFun h` for `h ∈ G`. -/
theorem coe_altActionF (hs : Setup gG gR S Ts) {h : Perm (Fin N)} (hh : h ∈ closureList gG) :
    ⇑(altActionF M O Ts gR h) = altFun M O Ts gR h :=
  coe_permOfFun (altFun_injective hs hh)

/-- **Lemma 10, the action on `Ω_A`**: for `h ∈ G` and `i ∈ I_A`, the point `ω` of the block `Ω_i`
goes to the point `β_{h,i}(ω)` of the block `Ω_{hi}`, where `β_{h,i}` is the unique intertwining
bijection (`existsUnique_betaF`). -/
theorem altActionF_apply (hs : Setup gG gR S Ts) {h : Perm (Fin N)} (hh : h ∈ closureList gG)
    {i : Fin Ts.length} (hA : isAltTest M O (factorGens Ts gR i) gR = true)
    (β : Fin (repDeg O (factorGens Ts gR i) gR) ≃
      Fin (repDeg O (factorGens Ts gR (factorIndex M Ts gR h i)) gR))
    (hβ : IsIntertwiner M O (factorGens Ts gR i) (factorGens Ts gR (factorIndex M Ts gR h i)) gR
      h β)
    (ω : Fin (altDeg M O Ts gR i)) :
    altActionF M O Ts gR h (finSigmaFinEquiv ⟨i, ω⟩) =
      finSigmaFinEquiv ⟨factorIndex M Ts gR h i,
        Fin.cast (altDeg_of_isAltTest (isAltTest_factorIndex hs hh hA)).symm
          (β (Fin.cast (altDeg_of_isAltTest hA) ω))⟩ := by
  rw [coe_altActionF hs hh]
  simp only [altFun, Equiv.symm_apply_apply]
  rw [altSigma_mk_of_lt (betaVal_lt_altDeg hs hh i ω)]
  congr 2
  apply Fin.ext
  rw [Fin.val_cast, Fin.val_mk,
    betaVal_eq hs hh hA β hβ ω (by rw [← altDeg_of_isAltTest hA]; exact ω.2)]
  rfl

/-- **Lemma 10, the action is a homomorphism**: `altActionF (g h) = altActionF g * altActionF h`
for `g, h ∈ G`. -/
theorem altActionF_mul (hs : Setup gG gR S Ts) {g h : Perm (Fin N)} (hg : g ∈ closureList gG)
    (hh : h ∈ closureList gG) :
    altActionF M O Ts gR (g * h) = altActionF M O Ts gR g * altActionF M O Ts gR h :=
  Equiv.ext fun p => by
    rw [Perm.mul_apply, coe_altActionF hs (mul_mem hg hh), coe_altActionF hs hg,
      coe_altActionF hs hh, altFun_mul hs hg hh]

/-- `altActionF 1 = 1`. -/
theorem altActionF_one (hs : Setup gG gR S Ts) : altActionF M O Ts gR 1 = 1 :=
  Equiv.ext fun p => by
    rw [coe_altActionF hs (one_mem _), altFun_one hs, Perm.one_apply]

variable (M O) in
/-- **The action of Lemma 10 on `Ω_A`** as a homomorphism on any `H ≤ G` (for instance
`H = ⟨gH⟩` from Lemma 9). -/
def altActionHom (hs : Setup gG gR S Ts) (H : Subgroup (Perm (Fin N)))
    (hH : H ≤ closureList gG) : H →* Perm (Fin (altTotal M O Ts gR)) where
  toFun h := altActionF M O Ts gR h
  map_one' := altActionF_one hs
  map_mul' g h := altActionF_mul hs (hH g.2) (hH h.2)

variable (M O) in
/-- The value of `altActionHom`. -/
theorem altActionHom_apply (hs : Setup gG gR S Ts) (H : Subgroup (Perm (Fin N)))
    (hH : H ≤ closureList gG) (h : H) : altActionHom M O hs H hH h = altActionF M O Ts gR h :=
  rfl

end Action

/-! ### The kernel -/

section Kernel

variable {M : MembershipOracle} {O : SimpleQuotientRepOracle} {Ts : List (List (Perm (Fin N)))}
  {gR gG : List (Perm (Fin N))} {S : Subgroup (Perm (Fin N))}

/-- An intertwiner from `⟨X⟩` to itself with identity values shows `α(g y g⁻¹) = α(y)`. -/
theorem repApply_conj_eq_of_isIntertwiner {X Y : List (Perm (Fin N))} (hY : Y = X)
    {g : Perm (Fin N)} (β : Fin (repDeg O X gR) ≃ Fin (repDeg O Y gR))
    (hβ : IsIntertwiner M O X Y gR g β) (hval : ∀ ω, (β ω : ℕ) = ω) {y : Perm (Fin N)}
    (hy : y ∈ closureList X) : repApply M O X gR (g * y * g⁻¹) = repApply M O X gR y := by
  subst hY
  have hβ1 : β = Equiv.refl _ := Equiv.ext fun ω => Fin.ext (hval ω)
  subst hβ1
  apply Equiv.ext
  intro ω
  have := hβ y hy ω
  simpa using this.symm

/-- **Lemma 10, the kernel on `Ω_A`**: an element `g ∈ G` acting trivially on `Ω_A` centralizes
every alternating factor modulo `R`: `g⁻¹ b g b⁻¹ ∈ R` for all `b ∈ S̃ᵢ`, `i ∈ I_A` (by faithfulness
of `αᵢ`). In particular this holds for `g` in the kernel of `altActionHom` on `H ≤ G`. -/
theorem centralizesMod_of_altActionF_eq_one (hs : Setup gG gR S Ts) {g : Perm (Fin N)}
    (hg : g ∈ closureList gG) (h1 : altActionF M O Ts gR g = 1) {i : Fin Ts.length}
    (hA : isAltTest M O (factorGens Ts gR i) gR = true) :
    CentralizesMod (closureList gR) g (preimageClosure Ts[i] gR) := by
  have hq := hs.isSimpleQuot i
  have h7 := ((isAltTest_iff_range M O hq).1 hA).1
  have hfix : ∀ ω : Fin (altDeg M O Ts gR i), altSigma M O Ts gR g ⟨i, ω⟩ = ⟨i, ω⟩ := by
    intro ω
    have := congrArg (fun σ : Perm (Fin (altTotal M O Ts gR)) => σ (finSigmaFinEquiv ⟨i, ω⟩)) h1
    simp only [Perm.one_apply] at this
    rw [coe_altActionF hs hg] at this
    simp only [altFun, Equiv.symm_apply_apply] at this
    exact finSigmaFinEquiv.injective this
  have hdeg : 0 < altDeg M O Ts gR i := by
    rw [altDeg_of_isAltTest hA]
    omega
  have hidx : factorIndex M Ts gR g i = i := by
    have := hfix ⟨0, hdeg⟩
    rw [altSigma_mk_of_lt (betaVal_lt_altDeg hs hg i _), Sigma.mk.injEq] at this
    exact this.1
  obtain ⟨β, hβ, -⟩ := existsUnique_betaF hs hg hA
  have hval : ∀ ω, (β ω : ℕ) = ω := by
    intro ω
    have hω' : (ω : ℕ) < altDeg M O Ts gR i := by
      rw [altDeg_of_isAltTest hA]
      exact ω.2
    have := hfix ⟨ω, hω'⟩
    rw [altSigma_mk_of_lt (betaVal_lt_altDeg hs hg i _), Sigma.mk.injEq] at this
    have h2 := (Fin.heq_ext_iff (congrArg (altDeg M O Ts gR) this.1)).1 this.2
    simp only at h2
    rw [betaVal_eq hs hg hA β hβ ω ω.2, Fin.eta] at h2
    exact h2
  have hfixrep : ∀ y ∈ closureList (factorGens Ts gR i),
      repApply M O (factorGens Ts gR i) gR (g * y * g⁻¹) = repApply M O (factorGens Ts gR i) gR y :=
    fun y hy => repApply_conj_eq_of_isIntertwiner (congrArg (factorGens Ts gR) hidx) β hβ hval hy
  intro b hb
  rw [← closureList_factorGens] at hb
  have hy : g⁻¹ * b * g ∈ closureList (factorGens Ts gR i) := by
    have hb2 : b ∈ (closureList (factorGens Ts gR i)).map (MulAut.conj g).toMonoidHom := by
      rw [← closureList_conjList, ← closureList_factorGens_factorIndex hs hg i, hidx]
      exact hb
    exact mem_map_conj_iff.1 hb2
  have hrep := hfixrep _ hy
  have hb' : g * (g⁻¹ * b * g) * g⁻¹ = b := by group
  rw [hb'] at hrep
  have hk : (⟨g⁻¹ * b * g, hy⟩ * (⟨b, hb⟩ : closureList (factorGens Ts gR i))⁻¹ :
      closureList (factorGens Ts gR i)) ∈ (repHom M O hq).ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, repHom_apply, repHom_apply]
    simp only
    rw [← hrep, mul_inv_cancel]
  rw [ker_repHom M O hq, Subgroup.mem_subgroupOf] at hk
  exact hk

/-- **Lemma 10, the kernel on `Ω_A`**, in the form stated in the assignment: an element `g ∈ G`
acting trivially on `Ω_A` and fixing every index of `I_A` centralizes every `S̃ᵢ/R`, `i ∈ I_A`.
(The second hypothesis follows from the first.) -/
theorem centralizesMod_of_altActionF_eq_one_of_fix (hs : Setup gG gR S Ts) {g : Perm (Fin N)}
    (hg : g ∈ closureList gG) (h1 : altActionF M O Ts gR g = 1)
    (_hfix : ∀ i : Fin Ts.length, isAltTest M O (factorGens Ts gR i) gR = true →
      factorPermF M Ts gR g i = i) {i : Fin Ts.length}
    (hA : isAltTest M O (factorGens Ts gR i) gR = true) :
    CentralizesMod (closureList gR) g (preimageClosure Ts[i] gR) :=
  centralizesMod_of_altActionF_eq_one hs hg h1 hA

/-- **Lemma 10, the kernel on `Ω_A`**, for the homomorphism `altActionHom` on `H ≤ G`: every
element of its kernel centralizes every `S̃ᵢ/R`, `i ∈ I_A`. -/
theorem centralizesMod_of_mem_ker_altActionHom (hs : Setup gG gR S Ts)
    (H : Subgroup (Perm (Fin N))) (hH : H ≤ closureList gG) {g : H}
    (hg : g ∈ (altActionHom M O hs H hH).ker) {i : Fin Ts.length}
    (hA : isAltTest M O (factorGens Ts gR i) gR = true) :
    CentralizesMod (closureList gR) g (preimageClosure Ts[i] gR) :=
  centralizesMod_of_altActionF_eq_one hs (hH g.2) (MonoidHom.mem_ker.1 hg) hA

end Kernel

end AltFactors

end SingleExponentialLIP.Algorithm
