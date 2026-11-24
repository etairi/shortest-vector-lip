import SingleExponentialLIP.Algorithm.CitedOracles
import SingleExponentialLIP.Algorithm.PermGroups

/-!
# The simple factors of the socle (Lemma 10, first paragraph)

The proof of Lemma 10 begins: "Let `H, R` be as in Lemma 9. The quotient map identifies `H` with
its image in `Ḡ = G/R`. The socle of `Ḡ` is `S = ∏_{i∈I} S_i`, a direct product of nonabelian
simple groups, since `Ḡ` has trivial solvable radical. Further, `C_Ḡ(S) = 1`, since a nontrivial
normal centralizer would contain a minimal normal subgroup of `Ḡ`, hence a subgroup of
`S ∩ C_Ḡ(S) = Z(S) = 1`. Compute the socle by problem P15(i) of [KL90]. To recover its simple
factors, repeatedly take a minimal normal subgroup of the remaining direct product and replace
that product by its centralizer of the chosen factor (problems P11 and P6)."

This file proves the mathematics of that paragraph and implements the computation (Level F).

## Representation

Everything is stated in the preimage representation of `Algorithm/CitedOracles.lean`, for
subgroups of an arbitrary group `α` (finite where needed): a subgroup of `G/K` is given by its
preimage, a subgroup of `α` containing `K`, and "modulo `K`" notions are stated on preimages
(`NormalIn`, `CentralizesMod`, `IsSimpleMod`, `IsNonabelianMod`, `IsMinimalNormalMod`,
`socleMod`). In addition:

* `CommuteMod K A B`: `A` and `B` commute modulo `K` (all commutators `a b a⁻¹ b⁻¹` lie in `K`);
* `centMod G K B hK`: the centralizer of `B` modulo `K` in `G`, a subgroup since `G` normalizes
  `K` (`hK`);
* `NoAbelianNormalMod K G`: `G/K` has no nontrivial abelian normal subgroup. It follows from the
  solvable radical of `G/K` being trivial (`NoAbelianNormalMod.of_isSolvableRadicalMod_self`) and
  from `K` being the solvable radical of `G` (`NoAbelianNormalMod.of_isSolvableRadicalMod_bot`),
  which is the situation of the paper (`R` from Lemma 9, computed by [KL90, P16(i)]).
* `IsSimpleProductMod K X 𝓕`: `X/K` is the internal direct product of the nonabelian simple
  groups `F/K`, `F ∈ 𝓕`: `𝓕` is finite, each `F/K` is nonabelian simple, distinct members commute
  modulo `K`, `K ⊴ X` and `K ⊔ sSup 𝓕 = X`. The members are then normal in `X`
  (`IsSimpleProductMod.normalIn_of_mem`) and independent (`IsSimpleProductMod.inf_sup_sSup_sdiff`:
  `F ∩ ∏_{F' ≠ F} F' = K`).

## Mathematics

* (c) Direct products of nonabelian simple groups (`IsSimpleProductMod`): the centre is trivial
  (`mem_of_commute`); the centralizer of a factor is the product of the other factors
  (`mem_sup_sSup_sdiff_iff`); the minimal normal subgroups are exactly the factors
  (`isMinimalNormalMod_iff`); every normal subgroup is the product of the factors it contains
  (`eq_sup_sSup_of_normalIn`); removing a factor leaves a direct product of the remaining factors
  (`sdiff`); and `2^{|𝓕|} |K| ≤ |X|` (`two_pow_ncard_mul_card_le`), so `|𝓕| ≤ log₂ |X|`
  (`ncard_le_log_card`; for the socle, `ncard_isMinimalNormalMod_socleMod_le`).
* (a) If `G/K` has no nontrivial abelian normal subgroup, the socle `S/K` is the direct product of
  its minimal normal subgroups, each nonabelian simple (`isSimpleProductMod_socleMod`), and every
  minimal normal subgroup `M/K` of `G/K` is the direct product of the simple factors of the socle
  that it contains (`isSimpleProductMod_of_isMinimalNormalMod`).
* (b) `C_Ḡ(S) = 1` (`mem_of_centralizesMod_socleMod`), by the paper's argument.
* Conjugation by `g ∈ G` permutes the minimal normal subgroups of `S/K`
  (`isMinimalNormalMod_comap_conj`; used for "conjugation by `h ∈ H` permutes the factors").
* Tools: the centre of a nonabelian simple section is trivial (`mem_of_commute_of_isSimpleMod`);
  a minimal normal subgroup lies in, or commutes with, any normal subgroup
  (`le_or_commuteMod_of_isMinimalNormalMod`); distinct minimal normal subgroups commute
  (`commuteMod_of_isMinimalNormalMod`); nontrivial normal subgroups of finite quotients contain
  minimal normal ones (`exists_isMinimalNormalMod_le`).

## Level F

* `socleFactorsLoop O11 O6 gG gR fuel gP`: while the chief series of `P/R` from [KL90, P11(iii)]
  (`QuotientChiefSeriesOracle`) is nontrivial, output its first term `T` (a minimal normal
  subgroup of `P/R`) and replace `P` by `C_P(T)` modulo `R` from [KL90, P6(i)]
  (`QuotientCentralizerOracle`), with the original `G` as the ambient group. Here `P` is the
  current product, given by generators modulo `R`.
* `socleFactorsF O15 O11 O6 gG gR`: the loop started at the socle from [KL90, P15(i)]
  (`QuotientSocleOracle`), with fuel `N²` for degree `N`.
* Correctness: `socleFactorsLoop_spec` (for every direct product of nonabelian simple groups and
  enough fuel, the outputs list the factors, each exactly once) and the main theorems
  `socleFactorsF_spec` (`R` the solvable radical of `G`), `socleFactorsF_spec_of_radicalOracle`
  (`R` computed by [KL90, P16(i)]) and `socleFactorsF_spec_of_noAbelianNormalMod` (the general
  form): the output preimages form an `IsSimpleFactorList` of the socle preimage `socleMod R G`
  (each `S̃ᵢ/R` nonabelian simple and normal in `S̃/R`, pairwise commuting modulo `R`, pairwise
  distinct, generating `S̃` with `R`, and every minimal normal subgroup of `S̃/R` listed; derived:
  independence `IsSimpleFactorList.inf_sup_sSup_eq` and the centralizers of the factors
  `IsSimpleFactorList.mem_sup_sSup_iff`).
  The fuel suffices because the number of factors `k` satisfies `2^k ≤ |S| ≤ N!`, so
  `k ≤ log₂ N! ≤ N²` (`PermGroup.log_card_le`). Also: the product of the outputs is the socle
  (`preimageClosure_flatten_socleFactorsF`), the output length is at most `N²`
  (`length_socleFactorsF_le`), and `C_Ḡ(S) = 1` for the socle returned by P15(i)
  (`mem_of_centralizesMod_socleOracle`).

The paper's argument has no gap. The definitions are computable; the axiom report for them also
lists `Classical.choice`, inherited from the oracle structure types, as for `PermGroup.order`.
-/

namespace SingleExponentialLIP.Algorithm

open Equiv
open scoped Pointwise

section DirectProducts

variable {α : Type*} [Group α]

/-! ### Commuting and centralizing modulo a subgroup -/

/-- `A` and `B` commute modulo `K`: every commutator `a b a⁻¹ b⁻¹` with `a ∈ A`, `b ∈ B` lies in
`K`. -/
def CommuteMod (K A B : Subgroup α) : Prop :=
  ∀ a ∈ A, ∀ b ∈ B, a * b * a⁻¹ * b⁻¹ ∈ K

/-- Commuting modulo `K` is symmetric. -/
theorem CommuteMod.symm {K A B : Subgroup α} (h : CommuteMod K A B) : CommuteMod K B A := by
  intro b hb a ha
  convert K.inv_mem (h a ha b hb) using 1
  group

/-- Commuting modulo `K` passes to subgroups. -/
theorem CommuteMod.mono {K A B A' B' : Subgroup α} (h : CommuteMod K A B) (hA : A' ≤ A)
    (hB : B' ≤ B) : CommuteMod K A' B' :=
  fun a ha b hb => h a (hA ha) b (hB hb)

/-- `Normalizes` passes to subgroups of the normalizing group. -/
private theorem Normalizes.mono_left {A A' B : Subgroup α} (h : Normalizes A B) (hA : A' ≤ A) :
    Normalizes A' B :=
  fun a ha => h a (hA ha)

/-- `A` normalizes `B` exactly when `A` lies in the normalizer of `B`. -/
private theorem normalizes_iff_le_normalizer {A B : Subgroup α} :
    Normalizes A B ↔ A ≤ Subgroup.normalizer (B : Set α) := by
  constructor
  · intro h a ha
    rw [Subgroup.mem_normalizer_iff]
    intro b
    refine ⟨fun hb => h a ha b hb, fun hb => ?_⟩
    convert h a⁻¹ (A.inv_mem ha) _ hb using 1
    group
  · intro h a ha b hb
    exact (Subgroup.mem_normalizer_iff.1 (h ha) b).1 hb

/-- Commutators of mutually normalizing subgroups lie in their intersection. -/
private theorem commutator_mem_inf_of_normalizes {A B : Subgroup α} (hBA : Normalizes B A)
    (hAB : Normalizes A B) {a b : α} (ha : a ∈ A) (hb : b ∈ B) :
    a * b * a⁻¹ * b⁻¹ ∈ A ⊓ B := by
  refine Subgroup.mem_inf.2 ⟨?_, B.mul_mem (hAB a ha b hb) (B.inv_mem hb)⟩
  convert A.mul_mem ha (hBA b hb _ (A.inv_mem ha)) using 1
  group

/-- If `X` normalizes `K` and every member of `𝓕`, it normalizes `K ⊔ sSup 𝓕`. -/
private theorem normalizes_sup_sSup {X K : Subgroup α} {𝓕 : Set (Subgroup α)} (hK : Normalizes X K)
    (h𝓕 : ∀ F ∈ 𝓕, Normalizes X F) : Normalizes X (K ⊔ sSup 𝓕) := by
  intro g hg x hx
  have hle : K ⊔ sSup 𝓕 ≤ (K ⊔ sSup 𝓕).comap (MulAut.conj g).toMonoidHom := by
    refine sup_le (fun k hk => ?_) (sSup_le fun F hF y hy => ?_)
    · rw [Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
      exact (le_sup_left : K ≤ K ⊔ sSup 𝓕) (hK g hg k hk)
    · rw [Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
      exact (le_sup_of_le_right (le_sSup hF) : F ≤ K ⊔ sSup 𝓕) (h𝓕 F hF g hg y hy)
  have := hle hx
  rwa [Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at this

/-- The centralizer of `B` modulo `K` in `G`: the `x ∈ G` with `x b x⁻¹ b⁻¹ ∈ K` for all `b ∈ B`.
It is a subgroup because `G` normalizes `K`. -/
def centMod (G K B : Subgroup α) (hK : Normalizes G K) : Subgroup α where
  carrier := {x | x ∈ G ∧ ∀ b ∈ B, x * b * x⁻¹ * b⁻¹ ∈ K}
  mul_mem' := by
    rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
    refine ⟨G.mul_mem hx hy, fun b hb => ?_⟩
    convert K.mul_mem (hK x hx _ (hy' b hb)) (hx' b hb) using 1
    group
  one_mem' := ⟨G.one_mem, fun b _ => by simp⟩
  inv_mem' := by
    rintro x ⟨hx, hx'⟩
    refine ⟨G.inv_mem hx, fun b hb => ?_⟩
    convert hK x⁻¹ (G.inv_mem hx) _ (K.inv_mem (hx' b hb)) using 1
    group

/-- Membership in `centMod`. -/
theorem mem_centMod {G K B : Subgroup α} {hK : Normalizes G K} {x : α} :
    x ∈ centMod G K B hK ↔ x ∈ G ∧ ∀ b ∈ B, x * b * x⁻¹ * b⁻¹ ∈ K :=
  Iff.rfl

/-- `A ≤ G` commutes with `B` modulo `K` exactly when it lies in the centralizer modulo `K`. -/
theorem commuteMod_iff_le_centMod {G K A B : Subgroup α} (hK : Normalizes G K) (hA : A ≤ G) :
    CommuteMod K A B ↔ A ≤ centMod G K B hK :=
  ⟨fun h a ha => ⟨hA ha, h a ha⟩, fun h _ ha => (h ha).2⟩

/-- For `x ∈ G`, `CentralizesMod K x B` (stated with `x⁻¹ b x b⁻¹`) is membership in the
centralizer modulo `K`. -/
theorem centralizesMod_iff_mem_centMod {G K B : Subgroup α} (hK : Normalizes G K) {x : α}
    (hx : x ∈ G) : CentralizesMod K x B ↔ x ∈ centMod G K B hK := by
  constructor
  · intro h
    have : x⁻¹ ∈ centMod G K B hK := ⟨G.inv_mem hx, fun b hb => by simpa using h b hb⟩
    simpa using (centMod G K B hK).inv_mem this
  · intro h b hb
    simpa using ((centMod G K B hK).inv_mem h).2 b hb

/-- `K` centralizes every `B ≤ G` modulo `K`. -/
theorem le_centMod {G K B : Subgroup α} (hK : Normalizes G K) (hKG : K ≤ G) (hB : B ≤ G) :
    K ≤ centMod G K B hK := by
  intro k hk
  refine ⟨hKG hk, fun b hb => ?_⟩
  convert K.mul_mem hk (hK b (hB hb) _ (K.inv_mem hk)) using 1
  group

/-- If `K` and every member of `𝓕` (all inside `G`) commute with `B` modulo `K`, so does
`K ⊔ sSup 𝓕`. -/
theorem commuteMod_sup_sSup {G K B : Subgroup α} {𝓕 : Set (Subgroup α)} (hK : Normalizes G K)
    (hKG : K ≤ G) (hB : B ≤ G) (h𝓕 : ∀ F ∈ 𝓕, F ≤ G ∧ CommuteMod K F B) :
    CommuteMod K (K ⊔ sSup 𝓕) B :=
  (commuteMod_iff_le_centMod hK (sup_le hKG (sSup_le fun F hF => (h𝓕 F hF).1))).2
    (sup_le (le_centMod hK hKG hB) (sSup_le fun F hF =>
      (commuteMod_iff_le_centMod hK (h𝓕 F hF).1).1 (h𝓕 F hF).2))

/-- An element that centralizes `A` and `B` modulo `K` centralizes `A ⊔ B` modulo `K`. -/
theorem mem_centMod_sup {G K A B : Subgroup α} (hK : Normalizes G K) (hA : A ≤ G) (hB : B ≤ G)
    {x : α} (hxA : x ∈ centMod G K A hK) (hxB : x ∈ centMod G K B hK) :
    x ∈ centMod G K (A ⊔ B) hK := by
  have hx : x ∈ G := hxA.1
  have hz : Subgroup.zpowers x ≤ G := Subgroup.zpowers_le.2 hx
  have hZ : ∀ C : Subgroup α, C ≤ G → x ∈ centMod G K C hK →
      C ≤ centMod G K (Subgroup.zpowers x) hK := fun C hC hxC =>
    (commuteMod_iff_le_centMod hK hC).1
      ((commuteMod_iff_le_centMod hK hz).2 (Subgroup.zpowers_le.2 hxC)).symm
  have hAB := (commuteMod_iff_le_centMod hK (sup_le hA hB)).2 (sup_le (hZ A hA hxA) (hZ B hB hxB))
  exact Subgroup.zpowers_le.1 ((commuteMod_iff_le_centMod hK hz).1 hAB.symm)

/-! ### Nonabelian simple sections -/

/-- **The centre of a nonabelian simple section is trivial**: an element of `F` commuting modulo
`K` with every element of `F` lies in `K`. -/
theorem mem_of_commute_of_isSimpleMod {K F : Subgroup α} (hs : IsSimpleMod K F)
    (hna : IsNonabelianMod K F) (hK : Normalizes F K) {f : α} (hf : f ∈ F)
    (hc : ∀ b ∈ F, f * b * f⁻¹ * b⁻¹ ∈ K) : f ∈ K := by
  have hKC : K ≤ centMod F K F hK := le_centMod hK hs.1.le le_rfl
  have hCF : centMod F K F hK ≤ F := fun x hx => hx.1
  have hCn : NormalIn (centMod F K F hK) F := by
    refine ⟨hCF, fun g hg c hc' => ⟨F.mul_mem (F.mul_mem hg (hCF hc')) (F.inv_mem hg),
      fun b hb => ?_⟩⟩
    have hb' : g⁻¹ * b * g ∈ F := F.mul_mem (F.mul_mem (F.inv_mem hg) hb) hg
    convert hK g hg _ ((mem_centMod.1 hc').2 _ hb') using 1
    group
  by_contra hfK
  have hlt : K < centMod F K F hK :=
    lt_of_le_of_ne hKC fun h => hfK (by rw [h]; exact ⟨hf, hc⟩)
  have hCeq : centMod F K F hK = F := by
    by_contra hne
    exact hs.2 _ hCn hlt (lt_of_le_of_ne hCF hne)
  obtain ⟨a, ha, b, hb, hab⟩ := hna
  have ha' : a ∈ centMod F K F hK := by rw [hCeq]; exact ha
  exact hab ((mem_centMod.1 ha').2 b hb)

/-- A minimal normal subgroup `T/K` of `X/K` either lies in a normal subgroup `M/K` or commutes
with it modulo `K`. -/
theorem le_or_commuteMod_of_isMinimalNormalMod {K X T M : Subgroup α}
    (hT : IsMinimalNormalMod K X T) (hM : NormalIn M X) (hKM : K ≤ M) :
    T ≤ M ∨ CommuteMod K T M := by
  have hI : NormalIn (T ⊓ M) X :=
    ⟨inf_le_left.trans hT.2.1.1, fun g hg x hx => Subgroup.mem_inf.2
      ⟨hT.2.1.2 g hg x (Subgroup.mem_inf.1 hx).1, hM.2 g hg x (Subgroup.mem_inf.1 hx).2⟩⟩
  by_cases hKI : K < T ⊓ M
  · exact Or.inl (inf_eq_left.1 (eq_of_le_of_not_lt inf_le_left (hT.2.2 _ hI hKI)))
  · right
    have hIK : T ⊓ M = K := (eq_of_le_of_not_lt (le_inf hT.1.le hKM) hKI).symm
    intro t ht m hm
    have := commutator_mem_inf_of_normalizes (hT.2.1.2.mono_left hM.1)
      (hM.2.mono_left hT.2.1.1) ht hm
    rwa [hIK] at this

/-- A minimal normal subgroup `T/K` of `X/K` either equals a simple normal subgroup `F/K` or
commutes with it modulo `K`. -/
theorem eq_or_commuteMod_of_isMinimalNormalMod {K X T F : Subgroup α}
    (hT : IsMinimalNormalMod K X T) (hF : NormalIn F X) (hs : IsSimpleMod K F) :
    T = F ∨ CommuteMod K T F := by
  rcases le_or_commuteMod_of_isMinimalNormalMod hT hF hs.1.le with hTF | hc
  · left
    by_contra hne
    exact hs.2 T ⟨hTF, hT.2.1.2.mono_left hF.1⟩ hT.1 (lt_of_le_of_ne hTF hne)
  · exact Or.inr hc

/-- Distinct minimal normal subgroups commute modulo `K`. -/
theorem commuteMod_of_isMinimalNormalMod {K X F F' : Subgroup α} (hF : IsMinimalNormalMod K X F)
    (hF' : IsMinimalNormalMod K X F') (hne : F ≠ F') : CommuteMod K F F' := by
  rcases le_or_commuteMod_of_isMinimalNormalMod hF hF'.2.1 hF'.1.le with hle | hc
  · exact absurd (eq_of_le_of_not_lt hle (hF'.2.2 F hF.2.1 hF.1)) hne
  · exact hc

/-- A simple normal subgroup `F/K` of `X/K` is minimal normal. -/
theorem isMinimalNormalMod_of_isSimpleMod {K X F : Subgroup α} (hF : NormalIn F X)
    (hs : IsSimpleMod K F) : IsMinimalNormalMod K X F :=
  ⟨hs.1, hF, fun L hL hKL hLF => hs.2 L ⟨hLF.le, hL.2.mono_left hF.1⟩ hKL hLF⟩

/-- Every nontrivial normal subgroup `C/K` of a finite `X/K` contains a minimal normal subgroup. -/
theorem exists_isMinimalNormalMod_le [Finite α] {K X C : Subgroup α} (hC : NormalIn C X)
    (hKC : K < C) : ∃ M, IsMinimalNormalMod K X M ∧ M ≤ C := by
  obtain ⟨M, ⟨hMX, hKM, hMC⟩, hmin⟩ := WellFounded.has_min
    (InvImage.wf (fun L : Subgroup α => (L : Set α).ncard) wellFounded_lt)
    {L | NormalIn L X ∧ K < L ∧ L ≤ C} ⟨C, hC, hKC, le_rfl⟩
  exact ⟨M, ⟨hKM, hMX, fun L hL hKL hLM => hmin L ⟨hL, hKL, hLM.le.trans hMC⟩
    (Set.ncard_lt_ncard (SetLike.coe_ssubset_coe.2 hLM))⟩, hMC⟩

/-! ### Direct products of nonabelian simple groups -/

/-- A family of subgroups `F` such that each `F/K` is nonabelian simple and distinct members
commute modulo `K`. -/
structure IsSimpleFamilyMod (K : Subgroup α) (𝓕 : Set (Subgroup α)) : Prop where
  /-- Each `F/K` is simple. -/
  isSimpleMod : ∀ F ∈ 𝓕, IsSimpleMod K F
  /-- Each `F/K` is nonabelian. -/
  isNonabelianMod : ∀ F ∈ 𝓕, IsNonabelianMod K F
  /-- Distinct members commute modulo `K`. -/
  commuteMod : ∀ F ∈ 𝓕, ∀ F' ∈ 𝓕, F ≠ F' → CommuteMod K F F'

/-- Subfamilies of simple families are simple families. -/
theorem IsSimpleFamilyMod.mono {K : Subgroup α} {𝓕 𝓕' : Set (Subgroup α)}
    (h : IsSimpleFamilyMod K 𝓕) (h' : 𝓕' ⊆ 𝓕) : IsSimpleFamilyMod K 𝓕' :=
  ⟨fun F hF => h.isSimpleMod F (h' hF), fun F hF => h.isNonabelianMod F (h' hF),
    fun F hF F' hF' hne => h.commuteMod F (h' hF) F' (h' hF') hne⟩

/-- `X/K` is the (internal) direct product of the nonabelian simple groups `F/K`, `F ∈ 𝓕`: the
family is finite, each `F/K` is nonabelian simple, distinct members commute modulo `K`, `K ⊴ X`,
and `X = K ⊔ sSup 𝓕`. The members are then normal in `X` (`normalIn_of_mem`) and independent
(`inf_sup_sSup_sdiff`). -/
structure IsSimpleProductMod (K X : Subgroup α) (𝓕 : Set (Subgroup α)) : Prop where
  /-- The family is finite. -/
  finite : 𝓕.Finite
  /-- Its members are nonabelian simple modulo `K` and commute pairwise modulo `K`. -/
  family : IsSimpleFamilyMod K 𝓕
  /-- `K ⊴ X`. -/
  normalIn : NormalIn K X
  /-- The members generate `X` together with `K`. -/
  sup_eq : K ⊔ sSup 𝓕 = X

namespace IsSimpleProductMod

variable {K X : Subgroup α} {𝓕 : Set (Subgroup α)}

/-- `X` normalizes `K`. -/
theorem normalizes (h : IsSimpleProductMod K X 𝓕) : Normalizes X K :=
  h.normalIn.2

/-- Each factor contains `K` strictly. -/
theorem base_lt (h : IsSimpleProductMod K X 𝓕) {F : Subgroup α} (hF : F ∈ 𝓕) : K < F :=
  (h.family.isSimpleMod F hF).1

/-- Each factor lies in `X`. -/
theorem le_of_mem (h : IsSimpleProductMod K X 𝓕) {F : Subgroup α} (hF : F ∈ 𝓕) : F ≤ X := by
  rw [← h.sup_eq]
  exact le_sup_of_le_right (le_sSup hF)

/-- Each factor is normal in `X`. -/
theorem normalIn_of_mem (h : IsSimpleProductMod K X 𝓕) {F : Subgroup α} (hF : F ∈ 𝓕) :
    NormalIn F X := by
  refine ⟨h.le_of_mem hF, ?_⟩
  rw [normalizes_iff_le_normalizer, ← h.sup_eq]
  refine sup_le ((h.base_lt hF).le.trans Subgroup.le_normalizer) (sSup_le fun F' hF' => ?_)
  by_cases hFF : F' = F
  · rw [hFF]
    exact Subgroup.le_normalizer
  · rw [← normalizes_iff_le_normalizer]
    intro a ha b hb
    convert F.mul_mem ((h.base_lt hF).le (h.family.commuteMod F' hF' F hF hFF a ha b hb)) hb
      using 1
    group

/-- A subfamily generates a direct product of its members. -/
theorem subset (h : IsSimpleProductMod K X 𝓕) {𝓕' : Set (Subgroup α)} (h' : 𝓕' ⊆ 𝓕) :
    IsSimpleProductMod K (K ⊔ sSup 𝓕') 𝓕' :=
  ⟨h.finite.subset h', h.family.mono h', ⟨le_sup_left, h.normalizes.mono_left
    (sup_le h.normalIn.1 (sSup_le fun _ hF => h.le_of_mem (h' hF)))⟩, rfl⟩

/-- The product of the factors other than `F` lies in `X`. -/
theorem sup_sSup_sdiff_le (h : IsSimpleProductMod K X 𝓕) (F : Subgroup α) :
    K ⊔ sSup (𝓕 \ {F}) ≤ X :=
  sup_le h.normalIn.1 (sSup_le fun _ hF' => h.le_of_mem hF'.1)

/-- Removing a factor `F` leaves the direct product of the other factors. -/
theorem sdiff (h : IsSimpleProductMod K X 𝓕) (F : Subgroup α) :
    IsSimpleProductMod K (K ⊔ sSup (𝓕 \ {F})) (𝓕 \ {F}) :=
  h.subset Set.sdiff_subset

/-- `X` is the join of a factor `F` and the product of the other factors. -/
theorem sup_sup_sSup_sdiff (h : IsSimpleProductMod K X 𝓕) {F : Subgroup α} (hF : F ∈ 𝓕) :
    F ⊔ (K ⊔ sSup (𝓕 \ {F})) = X := by
  have h𝓕 : insert F (𝓕 \ {F}) = 𝓕 := by rw [Set.insert_sdiff_singleton, Set.insert_eq_of_mem hF]
  calc F ⊔ (K ⊔ sSup (𝓕 \ {F})) = K ⊔ sSup (insert F (𝓕 \ {F})) := by
        rw [sSup_insert, sup_left_comm]
    _ = X := by rw [h𝓕, h.sup_eq]

/-- The other factors commute with `F` modulo `K`. -/
theorem commuteMod_sup_sSup_sdiff (h : IsSimpleProductMod K X 𝓕) {F : Subgroup α} (hF : F ∈ 𝓕) :
    CommuteMod K (K ⊔ sSup (𝓕 \ {F})) F :=
  commuteMod_sup_sSup h.normalizes h.normalIn.1 (h.le_of_mem hF) fun F' hF' =>
    ⟨h.le_of_mem hF'.1, h.family.commuteMod F' hF'.1 F hF hF'.2⟩

/-- **The centralizer of a factor is the product of the other factors** (modulo `K`):
`C_X(F) = K ⊔ sSup (𝓕 \ {F})`. -/
theorem mem_sup_sSup_sdiff_iff (h : IsSimpleProductMod K X 𝓕) {F : Subgroup α} (hF : F ∈ 𝓕)
    {x : α} : x ∈ K ⊔ sSup (𝓕 \ {F}) ↔ x ∈ X ∧ CentralizesMod K x F := by
  have hY := h.sup_sSup_sdiff_le F
  have hYc := (commuteMod_iff_le_centMod h.normalizes hY).1 (h.commuteMod_sup_sSup_sdiff hF)
  constructor
  · intro hx
    exact ⟨hY hx, (centralizesMod_iff_mem_centMod h.normalizes (hY hx)).2 (hYc hx)⟩
  · rintro ⟨hxX, hxc⟩
    have hFn := h.normalIn_of_mem hF
    have hmul : ((F ⊔ (K ⊔ sSup (𝓕 \ {F})) : Subgroup α) : Set α) =
        (F : Set α) * ((K ⊔ sSup (𝓕 \ {F}) : Subgroup α) : Set α) :=
      Subgroup.coe_mul_of_right_le_normalizer_left _ _
        (hY.trans (normalizes_iff_le_normalizer.1 hFn.2))
    have hx : x ∈ ((F ⊔ (K ⊔ sSup (𝓕 \ {F})) : Subgroup α) : Set α) := by
      rw [SetLike.mem_coe, h.sup_sup_sSup_sdiff hF]
      exact hxX
    rw [hmul] at hx
    obtain ⟨f, hf, y, hy, rfl⟩ := Set.mem_mul.1 hx
    have hxC := (centralizesMod_iff_mem_centMod h.normalizes hxX).1 hxc
    have hfC : f ∈ centMod X K F h.normalizes := by
      convert (centMod X K F h.normalizes).mul_mem hxC
        ((centMod X K F h.normalizes).inv_mem (hYc hy)) using 1
      group
    have hfK : f ∈ K := mem_of_commute_of_isSimpleMod (h.family.isSimpleMod F hF)
      (h.family.isNonabelianMod F hF) (h.normalizes.mono_left (h.le_of_mem hF)) hf
      (mem_centMod.1 hfC).2
    exact (K ⊔ sSup (𝓕 \ {F})).mul_mem ((le_sup_left : K ≤ K ⊔ sSup (𝓕 \ {F})) hfK) hy

/-- **Independence of the factors**: `F ⊓ (K ⊔ sSup (𝓕 \ {F})) = K`. -/
theorem inf_sup_sSup_sdiff (h : IsSimpleProductMod K X 𝓕) {F : Subgroup α} (hF : F ∈ 𝓕) :
    F ⊓ (K ⊔ sSup (𝓕 \ {F})) = K := by
  refine le_antisymm (fun x hx => ?_) (le_inf (h.base_lt hF).le le_sup_left)
  exact mem_of_commute_of_isSimpleMod (h.family.isSimpleMod F hF) (h.family.isNonabelianMod F hF)
    (h.normalizes.mono_left (h.le_of_mem hF)) (Subgroup.mem_inf.1 hx).1
    fun b hb => h.commuteMod_sup_sSup_sdiff hF x (Subgroup.mem_inf.1 hx).2 b hb

/-- **The centre of `X/K` is trivial**: an element of `X` commuting modulo `K` with every element
of `X` lies in `K`. -/
theorem mem_of_commute (h : IsSimpleProductMod K X 𝓕) {z : α} (hz : z ∈ X)
    (hc : ∀ y ∈ X, z * y * z⁻¹ * y⁻¹ ∈ K) : z ∈ K := by
  suffices H : ∀ (n : ℕ) (X : Subgroup α) (𝓕 : Set (Subgroup α)), IsSimpleProductMod K X 𝓕 →
      𝓕.ncard = n → ∀ z ∈ X, (∀ y ∈ X, z * y * z⁻¹ * y⁻¹ ∈ K) → z ∈ K from
    H _ X 𝓕 h rfl z hz hc
  intro n
  induction n with
  | zero =>
    intro X 𝓕 h hn z hz _
    rw [← h.sup_eq, (Set.ncard_eq_zero h.finite).1 hn, sSup_empty, sup_bot_eq] at hz
    exact hz
  | succ n ih =>
    intro X 𝓕 h hn z hz hc
    obtain ⟨F, hF⟩ : 𝓕.Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
    have hzF : CentralizesMod K z F := (centralizesMod_iff_mem_centMod h.normalizes hz).2
      ⟨hz, fun b hb => hc b (h.le_of_mem hF hb)⟩
    exact ih _ _ (h.sdiff F) (by rw [Set.ncard_sdiff_singleton_of_mem hF]; omega) z
      ((h.mem_sup_sSup_sdiff_iff hF).2 ⟨hz, hzF⟩) fun y hy => hc y (h.sup_sSup_sdiff_le F hy)

/-- **The minimal normal subgroups of `X/K` are exactly the factors.** -/
theorem isMinimalNormalMod_iff (h : IsSimpleProductMod K X 𝓕) {T : Subgroup α} :
    IsMinimalNormalMod K X T ↔ T ∈ 𝓕 := by
  constructor
  · intro hT
    by_contra hT𝓕
    have hcomm : ∀ F ∈ 𝓕, CommuteMod K T F := fun F hF => by
      rcases eq_or_commuteMod_of_isMinimalNormalMod hT (h.normalIn_of_mem hF)
        (h.family.isSimpleMod F hF) with hTF | hc
      · subst hTF
        exact absurd hF hT𝓕
      · exact hc
    have hTX : CommuteMod K (K ⊔ sSup 𝓕) T := commuteMod_sup_sSup h.normalizes h.normalIn.1
      hT.2.1.1 fun F hF => ⟨h.le_of_mem hF, (hcomm F hF).symm⟩
    rw [h.sup_eq] at hTX
    obtain ⟨t, ht, htK⟩ := IsConcreteLE.exists_of_lt hT.1
    exact htK (h.mem_of_commute (hT.2.1.1 ht) fun y hy => hTX.symm t ht y hy)
  · intro hT
    exact isMinimalNormalMod_of_isSimpleMod (h.normalIn_of_mem hT) (h.family.isSimpleMod T hT)

/-- **Normal subgroups are subproducts**: a normal subgroup `M/K` of `X/K` is the product of the
factors it contains. -/
theorem eq_sup_sSup_of_normalIn (h : IsSimpleProductMod K X 𝓕) {M : Subgroup α}
    (hM : NormalIn M X) (hKM : K ≤ M) : K ⊔ sSup {F | F ∈ 𝓕 ∧ F ≤ M} = M := by
  have hAM : K ⊔ sSup {F | F ∈ 𝓕 ∧ F ≤ M} ≤ M := sup_le hKM (sSup_le fun F hF => hF.2)
  refine le_antisymm hAM fun m hm => ?_
  have hAX : K ⊔ sSup {F | F ∈ 𝓕 ∧ F ≤ M} ≤ X :=
    sup_le h.normalIn.1 (sSup_le fun F hF => h.le_of_mem hF.1)
  have hBX : K ⊔ sSup {F | F ∈ 𝓕 ∧ ¬F ≤ M} ≤ X :=
    sup_le h.normalIn.1 (sSup_le fun F hF => h.le_of_mem hF.1)
  have hAn : Normalizes X (K ⊔ sSup {F | F ∈ 𝓕 ∧ F ≤ M}) :=
    normalizes_sup_sSup h.normalizes fun F hF => (h.normalIn_of_mem hF.1).2
  have hX : (K ⊔ sSup {F | F ∈ 𝓕 ∧ F ≤ M}) ⊔ (K ⊔ sSup {F | F ∈ 𝓕 ∧ ¬F ≤ M}) = X := by
    have h𝓕 : 𝓕 = {F | F ∈ 𝓕 ∧ F ≤ M} ∪ {F | F ∈ 𝓕 ∧ ¬F ≤ M} := by
      ext F
      by_cases hF : F ≤ M <;> simp [hF]
    rw [← sup_sup_distrib_left, ← sSup_union, ← h𝓕, h.sup_eq]
  have hBM : CommuteMod K (K ⊔ sSup {F | F ∈ 𝓕 ∧ ¬F ≤ M}) M :=
    commuteMod_sup_sSup h.normalizes h.normalIn.1 hM.1 fun F hF => ⟨h.le_of_mem hF.1,
      (le_or_commuteMod_of_isMinimalNormalMod (h.isMinimalNormalMod_iff.2 hF.1) hM hKM).resolve_left
        hF.2⟩
  have hmX : m ∈ (((K ⊔ sSup {F | F ∈ 𝓕 ∧ F ≤ M}) ⊔ (K ⊔ sSup {F | F ∈ 𝓕 ∧ ¬F ≤ M}) :
      Subgroup α) : Set α) := by
    rw [SetLike.mem_coe, hX]
    exact hM.1 hm
  rw [Subgroup.coe_mul_of_right_le_normalizer_left _ _
    (hBX.trans (normalizes_iff_le_normalizer.1 hAn))] at hmX
  obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_mul.1 hmX
  have hbM : b ∈ M := by
    convert M.mul_mem (M.inv_mem (hAM ha)) hm using 1
    group
  have hbA : b ∈ centMod X K (K ⊔ sSup {F | F ∈ 𝓕 ∧ F ≤ M}) h.normalizes :=
    ⟨hBX hb, fun y hy => hBM b hb y (hAM hy)⟩
  have hbB : b ∈ centMod X K (K ⊔ sSup {F | F ∈ 𝓕 ∧ ¬F ≤ M}) h.normalizes :=
    ⟨hBX hb, fun y hy => hBM.symm b hbM y hy⟩
  have hbX := mem_centMod_sup h.normalizes hAX hBX hbA hbB
  rw [hX] at hbX
  have hbK : b ∈ K := h.mem_of_commute (hBX hb) (mem_centMod.1 hbX).2
  exact (K ⊔ sSup {F | F ∈ 𝓕 ∧ F ≤ M}).mul_mem ha
    ((le_sup_left : K ≤ K ⊔ sSup {F | F ∈ 𝓕 ∧ F ≤ M}) hbK)

/-- **Counting the factors**: `2^{|𝓕|} |K| ≤ |X|`. -/
theorem two_pow_ncard_mul_card_le [Finite α] (h : IsSimpleProductMod K X 𝓕) :
    2 ^ 𝓕.ncard * Nat.card K ≤ Nat.card X := by
  suffices H : ∀ (n : ℕ) (X : Subgroup α) (𝓕 : Set (Subgroup α)), IsSimpleProductMod K X 𝓕 →
      𝓕.ncard = n → 2 ^ n * Nat.card K ≤ Nat.card X from H _ X 𝓕 h rfl
  intro n
  induction n with
  | zero =>
    intro X 𝓕 h hn
    rw [← h.sup_eq, (Set.ncard_eq_zero h.finite).1 hn, sSup_empty, sup_bot_eq, pow_zero, one_mul]
  | succ n ih =>
    intro X 𝓕 h hn
    obtain ⟨F, hF⟩ : 𝓕.Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
    have hY := h.sup_sSup_sdiff_le F
    have ih' := ih _ _ (h.sdiff F) (by rw [Set.ncard_sdiff_singleton_of_mem hF]; omega)
    have hne : Nat.card (K ⊔ sSup (𝓕 \ {F}) : Subgroup α) ≠ Nat.card X := by
      intro hc
      have hYX := Subgroup.eq_of_le_of_card_ge hY hc.ge
      have := h.inf_sup_sSup_sdiff hF
      rw [hYX, inf_eq_left.2 (h.le_of_mem hF)] at this
      exact (h.base_lt hF).ne this.symm
    obtain ⟨c, hc⟩ := Subgroup.card_dvd_of_le hY
    have hpos : 0 < Nat.card X := Nat.card_pos
    have hc2 : 2 ≤ c := by
      rcases Nat.lt_or_ge c 2 with hlt | hge
      · interval_cases c
        · rw [mul_zero] at hc
          omega
        · rw [mul_one] at hc
          exact absurd hc.symm hne
      · exact hge
    calc 2 ^ (n + 1) * Nat.card K = 2 * (2 ^ n * Nat.card K) := by ring
      _ ≤ 2 * Nat.card (K ⊔ sSup (𝓕 \ {F}) : Subgroup α) := Nat.mul_le_mul_left _ ih'
      _ ≤ c * Nat.card (K ⊔ sSup (𝓕 \ {F}) : Subgroup α) := Nat.mul_le_mul_right _ hc2
      _ = Nat.card X := by rw [hc, mul_comm]

/-- **The number of factors is at most `log₂ |X|`.** -/
theorem ncard_le_log_card [Finite α] (h : IsSimpleProductMod K X 𝓕) :
    𝓕.ncard ≤ Nat.log 2 (Nat.card X) :=
  Nat.le_log_of_pow_le one_lt_two
    ((Nat.le_mul_of_pos_right _ Nat.card_pos).trans h.two_pow_ncard_mul_card_le)

end IsSimpleProductMod

/-- `Ts` lists the simple direct factors of `S/K`, each exactly once: every `T/K` is a
nonabelian simple normal subgroup of `S/K`, the factors commute pairwise modulo `K`, they are
pairwise distinct, they generate `S` together with `K`, and every minimal normal subgroup of `S/K`
(that is, every simple factor) occurs. With `K ⊴ S`, this says that `S/K` is the direct product of
the `T/K` (`IsSimpleFactorList.isSimpleProductMod`, `IsSimpleFactorList.inf_sup_sSup_eq`). -/
structure IsSimpleFactorList (K S : Subgroup α) (Ts : List (Subgroup α)) : Prop where
  /-- `K ⊴ S`. -/
  base_normalIn : NormalIn K S
  /-- Each `T/K` is simple. -/
  isSimpleMod : ∀ T ∈ Ts, IsSimpleMod K T
  /-- Each `T/K` is nonabelian. -/
  isNonabelianMod : ∀ T ∈ Ts, IsNonabelianMod K T
  /-- Each `T/K` is normal in `S/K`. -/
  normalIn : ∀ T ∈ Ts, NormalIn T S
  /-- The factors commute pairwise modulo `K`. -/
  pairwise_commuteMod : Ts.Pairwise (CommuteMod K)
  /-- The factors are pairwise distinct. -/
  nodup : Ts.Nodup
  /-- Together with `K`, the factors generate `S`. -/
  sup_eq : K ⊔ sSup {T | T ∈ Ts} = S
  /-- Every simple factor occurs: every minimal normal subgroup of `S/K` is listed. -/
  mem_of_isMinimalNormalMod : ∀ M, IsMinimalNormalMod K S M → M ∈ Ts

namespace IsSimpleFactorList

variable {K S : Subgroup α} {Ts : List (Subgroup α)}

/-- The listed factors are minimal normal subgroups of `S/K`. -/
theorem isMinimalNormalMod (h : IsSimpleFactorList K S Ts) {T : Subgroup α} (hT : T ∈ Ts) :
    IsMinimalNormalMod K S T :=
  isMinimalNormalMod_of_isSimpleMod (h.normalIn T hT) (h.isSimpleMod T hT)

/-- The listed factors are exactly the minimal normal subgroups of `S/K`. -/
theorem mem_iff (h : IsSimpleFactorList K S Ts) {T : Subgroup α} :
    T ∈ Ts ↔ IsMinimalNormalMod K S T :=
  ⟨h.isMinimalNormalMod, h.mem_of_isMinimalNormalMod T⟩

/-- Every simple normal subgroup of `S/K` is listed. -/
theorem mem_of_isSimpleMod (h : IsSimpleFactorList K S Ts) {M : Subgroup α} (hM : NormalIn M S)
    (hs : IsSimpleMod K M) : M ∈ Ts :=
  h.mem_of_isMinimalNormalMod M (isMinimalNormalMod_of_isSimpleMod hM hs)

/-- `S/K` is the direct product of the listed factors. -/
theorem isSimpleProductMod (h : IsSimpleFactorList K S Ts) :
    IsSimpleProductMod K S {T | T ∈ Ts} := by
  have : Std.Symm (CommuteMod K) := ⟨fun _ _ h' => h'.symm⟩
  exact ⟨Ts.finite_toSet, ⟨h.isSimpleMod, h.isNonabelianMod,
    fun T hT T' hT' hne => h.pairwise_commuteMod.forall hT hT' hne⟩, h.base_normalIn, h.sup_eq⟩

/-- **Independence**: each listed factor meets the product of the others in `K`. -/
theorem inf_sup_sSup_eq (h : IsSimpleFactorList K S Ts) {T : Subgroup α} (hT : T ∈ Ts) :
    T ⊓ (K ⊔ sSup ({T' | T' ∈ Ts} \ {T})) = K :=
  h.isSimpleProductMod.inf_sup_sSup_sdiff hT

/-- The list has one entry per minimal normal subgroup of `S/K`. -/
theorem length_eq_ncard (h : IsSimpleFactorList K S Ts) :
    Ts.length = {M | IsMinimalNormalMod K S M}.ncard := by
  classical
  have hset : {M | IsMinimalNormalMod K S M} = (Ts.toFinset : Set (Subgroup α)) := by
    ext M
    rw [Finset.mem_coe, List.mem_toFinset, h.mem_iff]
    rfl
  rw [hset, Set.ncard_coe_finset, List.toFinset_card_of_nodup h.nodup]

/-- The centralizer of a listed factor in `S` (modulo `K`) is the product of the others. -/
theorem mem_sup_sSup_iff (h : IsSimpleFactorList K S Ts) {T : Subgroup α} (hT : T ∈ Ts) {x : α} :
    x ∈ K ⊔ sSup ({T' | T' ∈ Ts} \ {T}) ↔ x ∈ S ∧ CentralizesMod K x T :=
  h.isSimpleProductMod.mem_sup_sSup_sdiff_iff hT

end IsSimpleFactorList

/-- A direct product of nonabelian simple groups, listed without repetition, gives an
`IsSimpleFactorList`. -/
theorem IsSimpleProductMod.isSimpleFactorList {K X : Subgroup α} {𝓕 : Set (Subgroup α)}
    (h : IsSimpleProductMod K X 𝓕) {Ts : List (Subgroup α)} (hnd : Ts.Nodup)
    (hmem : ∀ T, T ∈ Ts ↔ T ∈ 𝓕) : IsSimpleFactorList K X Ts where
  base_normalIn := h.normalIn
  isSimpleMod T hT := h.family.isSimpleMod T ((hmem T).1 hT)
  isNonabelianMod T hT := h.family.isNonabelianMod T ((hmem T).1 hT)
  normalIn T hT := h.normalIn_of_mem ((hmem T).1 hT)
  pairwise_commuteMod := List.Pairwise.imp_of_mem (R := (· ≠ ·))
    (fun ha hb hne => h.family.commuteMod _ ((hmem _).1 ha) _ ((hmem _).1 hb) hne) hnd
  nodup := hnd
  sup_eq := by
    have : {T | T ∈ Ts} = 𝓕 := Set.ext hmem
    rw [this, h.sup_eq]
  mem_of_isMinimalNormalMod M hM := (hmem M).2 (h.isMinimalNormalMod_iff.1 hM)

/-! ### Conjugation -/

/-- Membership in a subgroup pulled back along conjugation by `g`. -/
private theorem mem_comap_conj {H : Subgroup α} {g x : α} :
    x ∈ H.comap (MulAut.conj g).toMonoidHom ↔ g * x * g⁻¹ ∈ H := by
  rw [Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]

private theorem comap_conj_eq_of_normalizes {G H : Subgroup α} (hH : Normalizes G H) {g : α}
    (hg : g ∈ G) : H.comap (MulAut.conj g).toMonoidHom = H := by
  ext x
  rw [mem_comap_conj]
  refine ⟨fun hx => ?_, hH g hg x⟩
  convert hH g⁻¹ (G.inv_mem hg) _ hx using 1
  group

private theorem comap_conj_inv_comap_conj (H : Subgroup α) (g : α) :
    (H.comap (MulAut.conj g).toMonoidHom).comap (MulAut.conj g⁻¹).toMonoidHom = H := by
  ext x
  rw [mem_comap_conj, mem_comap_conj]
  constructor <;> intro hx <;> convert hx using 1 <;> group

private theorem comap_conj_lt {H H' : Subgroup α} (hlt : H < H') (g : α) :
    H.comap (MulAut.conj g).toMonoidHom < H'.comap (MulAut.conj g).toMonoidHom :=
  lt_of_le_of_ne (Subgroup.comap_mono hlt.le) fun heq => hlt.ne (by
    rw [← comap_conj_inv_comap_conj H g, heq, comap_conj_inv_comap_conj])

private theorem normalIn_comap {H S : Subgroup α} (f : α →* α) (h : NormalIn H S) :
    NormalIn (H.comap f) (S.comap f) :=
  ⟨Subgroup.comap_mono h.1, fun a ha b hb => by
    rw [Subgroup.mem_comap] at ha hb ⊢
    simpa only [map_mul, map_inv] using h.2 _ ha _ hb⟩

/-- **Conjugation permutes the minimal normal subgroups**: for `K, S` normalized by `G` and
`g ∈ G`, conjugation by `g` maps minimal normal subgroups of `S/K` to minimal normal subgroups
(`F.comap (conj g) = g⁻¹ F g`). In Lemma 10 this is "conjugation by `h ∈ H` permutes the factors,
`h S_i h⁻¹ = S_{hi}`". -/
theorem isMinimalNormalMod_comap_conj {G K S F : Subgroup α} (hK : Normalizes G K)
    (hS : Normalizes G S) {g : α} (hg : g ∈ G) (hF : IsMinimalNormalMod K S F) :
    IsMinimalNormalMod K S (F.comap (MulAut.conj g).toMonoidHom) := by
  have hKc := comap_conj_eq_of_normalizes hK hg
  have hSc := comap_conj_eq_of_normalizes hS hg
  have hKc' := comap_conj_eq_of_normalizes hK (G.inv_mem hg)
  have hSc' := comap_conj_eq_of_normalizes hS (G.inv_mem hg)
  refine ⟨?_, ?_, fun L hL hKL hLF => ?_⟩
  · have := comap_conj_lt hF.1 g
    rwa [hKc] at this
  · have := normalIn_comap (MulAut.conj g).toMonoidHom hF.2.1
    rwa [hSc] at this
  · have h1 := normalIn_comap (MulAut.conj g⁻¹).toMonoidHom hL
    rw [hSc'] at h1
    have h2 := comap_conj_lt hKL g⁻¹
    rw [hKc'] at h2
    have h3 := comap_conj_lt hLF g⁻¹
    rw [comap_conj_inv_comap_conj] at h3
    exact hF.2.2 _ h1 h2 h3

/-! ### The socle of a quotient without abelian normal subgroups -/

section Socle

variable {K G : Subgroup α}

/-- `G/K` has no nontrivial abelian normal subgroup: every normal subgroup `A/K` of `G/K` that
commutes with itself modulo `K` is trivial. -/
def NoAbelianNormalMod (K G : Subgroup α) : Prop :=
  ∀ A : Subgroup α, K ≤ A → NormalIn A G → CommuteMod K A A → A ≤ K

private theorem derivedIn_mono {A B : Subgroup α} (h : A ≤ B) :
    ∀ n, derivedIn A n ≤ derivedIn B n
  | 0 => h
  | n + 1 => Subgroup.commutator_mono (derivedIn_mono h n) (derivedIn_mono h n)

private theorem derivedIn_add (A : Subgroup α) (n : ℕ) :
    ∀ m, derivedIn A (n + m) = derivedIn (derivedIn A n) m
  | 0 => rfl
  | m + 1 => by
    show ⁅derivedIn A (n + m), derivedIn A (n + m)⁆ =
      ⁅derivedIn (derivedIn A n) m, derivedIn (derivedIn A n) m⁆
    rw [derivedIn_add A n m]

private theorem derivedIn_one_le_iff {K A : Subgroup α} :
    derivedIn A 1 ≤ K ↔ CommuteMod K A A := by
  show ⁅A, A⁆ ≤ K ↔ _
  rw [Subgroup.commutator_le]
  simp only [commutatorElement_def]
  rfl

/-- If the solvable radical of `G/K` is trivial, `G/K` has no nontrivial abelian normal
subgroup. -/
theorem NoAbelianNormalMod.of_isSolvableRadicalMod_self (h : IsSolvableRadicalMod K G K) :
    NoAbelianNormalMod K G :=
  fun A hKA hA hc => h.2.2.2 A hKA hA ⟨1, derivedIn_one_le_iff.2 hc⟩

/-- If `R` is the solvable radical of `G`, then `G/R` has no nontrivial abelian normal subgroup:
for such `A/R`, `A` is solvable, being an extension of the solvable `R` by the abelian `A/R`. -/
theorem NoAbelianNormalMod.of_isSolvableRadicalMod_bot {R : Subgroup α}
    (h : IsSolvableRadicalMod ⊥ G R) : NoAbelianNormalMod R G := by
  intro A _ hA hc
  obtain ⟨m, hm⟩ := h.2.2.1
  refine h.2.2.2 A bot_le hA ⟨1 + m, ?_⟩
  rw [derivedIn_add]
  exact (derivedIn_mono (derivedIn_one_le_iff.2 hc) m).trans hm

/-- `socleMod` as a supremum over the set of minimal normal subgroups. -/
theorem socleMod_eq_sup_sSup (K G : Subgroup α) :
    socleMod K G = K ⊔ sSup {M | IsMinimalNormalMod K G M} := by
  rw [socleMod, sSup_eq_iSup]
  rfl

/-- Minimal normal subgroups lie in the socle. -/
theorem le_socleMod {M : Subgroup α} (hM : IsMinimalNormalMod K G M) : M ≤ socleMod K G := by
  rw [socleMod_eq_sup_sSup]
  exact le_sup_of_le_right (le_sSup hM)

/-- The socle preimage contains `K`. -/
theorem base_le_socleMod : K ≤ socleMod K G := by
  rw [socleMod_eq_sup_sSup]
  exact le_sup_left

/-- The socle preimage lies in `G`. -/
theorem socleMod_le (hKG : NormalIn K G) : socleMod K G ≤ G := by
  rw [socleMod_eq_sup_sSup]
  exact sup_le hKG.1 (sSup_le fun M hM => hM.2.1.1)

/-- The socle is normal. -/
theorem normalIn_socleMod (hKG : NormalIn K G) : NormalIn (socleMod K G) G := by
  refine ⟨socleMod_le hKG, ?_⟩
  rw [socleMod_eq_sup_sSup]
  exact normalizes_sup_sSup hKG.2 fun M hM => hM.2.1.2

/-- `K` is normal in the socle preimage. -/
theorem base_normalIn_socleMod (hKG : NormalIn K G) : NormalIn K (socleMod K G) :=
  ⟨base_le_socleMod, hKG.2.mono_left (socleMod_le hKG)⟩

/-- **(b) `C_Ḡ(S) = 1`** (Lemma 10): if `G/K` has no nontrivial abelian normal subgroup, every
`x ∈ G` centralizing the socle `S/K` modulo `K` lies in `K`. The paper's argument: the centralizer
is normal in `G/K`; if it were nontrivial it would contain a minimal normal subgroup `M/K` of
`G/K`, which lies in `S/K`, so `M/K` would be abelian. -/
theorem mem_of_centralizesMod_socleMod [Finite α] (hKG : NormalIn K G)
    (hab : NoAbelianNormalMod K G) {x : α} (hx : x ∈ G)
    (hc : CentralizesMod K x (socleMod K G)) : x ∈ K := by
  have hSG := socleMod_le hKG
  have hKC : K ≤ centMod G K (socleMod K G) hKG.2 := le_centMod hKG.2 hKG.1 hSG
  have hCn : NormalIn (centMod G K (socleMod K G) hKG.2) G := by
    refine ⟨fun y hy => (mem_centMod.1 hy).1, fun g hg c hc' =>
      ⟨G.mul_mem (G.mul_mem hg (mem_centMod.1 hc').1) (G.inv_mem hg), fun s hs => ?_⟩⟩
    have hs' : g⁻¹ * s * g ∈ socleMod K G := by
      simpa using (normalIn_socleMod hKG).2 g⁻¹ (G.inv_mem hg) s hs
    convert hKG.2 g hg _ ((mem_centMod.1 hc').2 _ hs') using 1
    group
  have hCK : centMod G K (socleMod K G) hKG.2 = K := by
    by_contra hne
    obtain ⟨M, hM, hMC⟩ := exists_isMinimalNormalMod_le hCn (lt_of_le_of_ne hKC (Ne.symm hne))
    exact hM.1.not_ge (hab M hM.1.le hM.2.1 fun a ha b hb =>
      (mem_centMod.1 (hMC ha)).2 b (le_socleMod hM hb))
  have := (centralizesMod_iff_mem_centMod hKG.2 hx).1 hc
  rwa [hCK] at this

/-- Conjugation by `G` permutes the minimal normal subgroups of the socle, so `G` normalizes the
subgroup they generate. -/
theorem normalizes_sup_sSup_isMinimalNormalMod_socleMod (hKG : NormalIn K G) :
    Normalizes G (K ⊔ sSup {F | IsMinimalNormalMod K (socleMod K G) F}) := by
  intro g hg x hx
  have hle : K ⊔ sSup {F | IsMinimalNormalMod K (socleMod K G) F} ≤
      (K ⊔ sSup {F | IsMinimalNormalMod K (socleMod K G) F}).comap
        (MulAut.conj g).toMonoidHom := by
    refine sup_le (fun k hk => ?_) (sSup_le fun F hF y hy => ?_)
    · rw [mem_comap_conj]
      exact (le_sup_left : K ≤ K ⊔ sSup {F | IsMinimalNormalMod K (socleMod K G) F})
        (hKG.2 g hg k hk)
    · rw [mem_comap_conj]
      have hF' := isMinimalNormalMod_comap_conj hKG.2 (normalIn_socleMod hKG).2 (G.inv_mem hg) hF
      refine (le_sup_of_le_right (le_sSup hF') :
        _ ≤ K ⊔ sSup {F | IsMinimalNormalMod K (socleMod K G) F}) ?_
      rw [mem_comap_conj]
      convert hy using 1
      group
  exact mem_comap_conj.1 (hle hx)

/-- **The socle is generated by the minimal normal subgroups of `S/K`.** For a minimal normal
`M/K` of `G/K`, `M ∩ J` is normal in `G` (`J` the subgroup generated by the minimal normal
subgroups of `S/K`); if it were `K`, a minimal normal subgroup of `S/K` inside `M` would lie in
`M ∩ J = K`. -/
theorem sup_sSup_isMinimalNormalMod_socleMod [Finite α] (hKG : NormalIn K G) :
    K ⊔ sSup {F | IsMinimalNormalMod K (socleMod K G) F} = socleMod K G := by
  have hJS : K ⊔ sSup {F | IsMinimalNormalMod K (socleMod K G) F} ≤ socleMod K G :=
    sup_le base_le_socleMod (sSup_le fun F hF => hF.2.1.1)
  refine le_antisymm hJS ?_
  have hJn : NormalIn (K ⊔ sSup {F | IsMinimalNormalMod K (socleMod K G) F}) G :=
    ⟨hJS.trans (socleMod_le hKG), normalizes_sup_sSup_isMinimalNormalMod_socleMod hKG⟩
  refine (socleMod_eq_sup_sSup K G).le.trans (sup_le le_sup_left (sSup_le fun M hM => ?_))
  have hI : NormalIn (M ⊓ (K ⊔ sSup {F | IsMinimalNormalMod K (socleMod K G) F})) G :=
    ⟨inf_le_left.trans hM.2.1.1, fun g hg x hx => Subgroup.mem_inf.2
      ⟨hM.2.1.2 g hg x (Subgroup.mem_inf.1 hx).1, hJn.2 g hg x (Subgroup.mem_inf.1 hx).2⟩⟩
  by_cases hKI : K < M ⊓ (K ⊔ sSup {F | IsMinimalNormalMod K (socleMod K G) F})
  · exact inf_eq_left.1 (eq_of_le_of_not_lt inf_le_left (hM.2.2 _ hI hKI))
  · exfalso
    have hIK : M ⊓ (K ⊔ sSup {F | IsMinimalNormalMod K (socleMod K G) F}) = K :=
      (eq_of_le_of_not_lt (le_inf hM.1.le le_sup_left) hKI).symm
    obtain ⟨F, hF, hFM⟩ := exists_isMinimalNormalMod_le
      (⟨le_socleMod hM, hM.2.1.2.mono_left (socleMod_le hKG)⟩ : NormalIn M (socleMod K G)) hM.1
    exact hF.1.not_ge ((le_inf hFM (le_sup_of_le_right (le_sSup hF))).trans hIK.le)

/-- The minimal normal subgroups of the socle `S/K` are simple: a normal subgroup `L/K` of `F/K`
is normalized by `F` and by the other factors (which commute with `F`), hence by `S`. -/
theorem isSimpleMod_of_isMinimalNormalMod_socleMod [Finite α] (hKG : NormalIn K G)
    {F : Subgroup α} (hF : IsMinimalNormalMod K (socleMod K G) F) : IsSimpleMod K F := by
  refine ⟨hF.1, fun L hL hKL hLF => hF.2.2 L ⟨hLF.le.trans hF.2.1.1, ?_⟩ hKL hLF⟩
  rw [normalizes_iff_le_normalizer, ← sup_sSup_isMinimalNormalMod_socleMod hKG]
  refine sup_le (hKL.le.trans Subgroup.le_normalizer) (sSup_le fun F' hF' => ?_)
  rw [← normalizes_iff_le_normalizer]
  by_cases hFF : F' = F
  · rw [hFF]
    exact hL.2
  · intro a ha l hl
    convert L.mul_mem (hKL.le (commuteMod_of_isMinimalNormalMod hF' hF hFF a ha l (hLF.le hl))) hl
      using 1
    group

/-- The minimal normal subgroups of the socle `S/K` are nonabelian: an abelian one would
centralize `S/K`, against `C_Ḡ(S) = 1`. -/
theorem isNonabelianMod_of_isMinimalNormalMod_socleMod [Finite α] (hKG : NormalIn K G)
    (hab : NoAbelianNormalMod K G) {F : Subgroup α}
    (hF : IsMinimalNormalMod K (socleMod K G) F) : IsNonabelianMod K F := by
  by_contra hna
  have hFF : CommuteMod K F F := fun a ha b hb => by
    by_contra hk
    exact hna ⟨a, ha, b, hb, hk⟩
  have hSG := socleMod_le hKG
  have hFS : CommuteMod K (K ⊔ sSup {F' | IsMinimalNormalMod K (socleMod K G) F'}) F :=
    commuteMod_sup_sSup hKG.2 hKG.1 (hF.2.1.1.trans hSG) fun F' hF' =>
      ⟨hF'.2.1.1.trans hSG, by
        by_cases h : F' = F
        · rw [h]
          exact hFF
        · exact commuteMod_of_isMinimalNormalMod hF' hF h⟩
  rw [sup_sSup_isMinimalNormalMod_socleMod hKG] at hFS
  obtain ⟨f, hf, hfK⟩ := IsConcreteLE.exists_of_lt hF.1
  refine hfK (mem_of_centralizesMod_socleMod hKG hab (hSG (hF.2.1.1 hf)) fun s hs => ?_)
  simpa using hFS.symm f⁻¹ (F.inv_mem hf) s hs

/-- **(a) The socle is a direct product of nonabelian simple groups** (Lemma 10: "The socle of
`Ḡ` is `S = ∏_{i∈I} S_i`, a direct product of nonabelian simple groups, since `Ḡ` has trivial
solvable radical"): if `G/K` has no nontrivial abelian normal subgroup, `S/K` is the direct
product of its minimal normal subgroups, each nonabelian simple. -/
theorem isSimpleProductMod_socleMod [Finite α] (hKG : NormalIn K G)
    (hab : NoAbelianNormalMod K G) :
    IsSimpleProductMod K (socleMod K G) {F | IsMinimalNormalMod K (socleMod K G) F} :=
  ⟨Set.toFinite _, ⟨fun _ hF => isSimpleMod_of_isMinimalNormalMod_socleMod hKG hF,
    fun _ hF => isNonabelianMod_of_isMinimalNormalMod_socleMod hKG hab hF,
    fun _ hF _ hF' hne => commuteMod_of_isMinimalNormalMod hF hF' hne⟩,
    base_normalIn_socleMod hKG, sup_sSup_isMinimalNormalMod_socleMod hKG⟩

/-- **The number of simple factors of the socle is at most `log₂ |S|`.** -/
theorem ncard_isMinimalNormalMod_socleMod_le [Finite α] (hKG : NormalIn K G)
    (hab : NoAbelianNormalMod K G) :
    {F | IsMinimalNormalMod K (socleMod K G) F}.ncard ≤ Nat.log 2 (Nat.card (socleMod K G)) :=
  (isSimpleProductMod_socleMod hKG hab).ncard_le_log_card

/-- **(a) Every minimal normal subgroup is a direct product of nonabelian simple groups**: if
`G/K` has no nontrivial abelian normal subgroup, every minimal normal subgroup `M/K` of `G/K` is
the direct product of the simple factors of the socle that it contains. -/
theorem isSimpleProductMod_of_isMinimalNormalMod [Finite α] (hKG : NormalIn K G)
    (hab : NoAbelianNormalMod K G) {M : Subgroup α} (hM : IsMinimalNormalMod K G M) :
    IsSimpleProductMod K M {F | IsMinimalNormalMod K (socleMod K G) F ∧ F ≤ M} := by
  have h := isSimpleProductMod_socleMod hKG hab
  have heq : K ⊔ sSup {F | IsMinimalNormalMod K (socleMod K G) F ∧ F ≤ M} = M :=
    h.eq_sup_sSup_of_normalIn ⟨le_socleMod hM, hM.2.1.2.mono_left (socleMod_le hKG)⟩ hM.1.le
  exact ⟨h.finite.subset fun _ hF => hF.1, h.family.mono fun _ hF => hF.1,
    ⟨hM.1.le, hKG.2.mono_left hM.2.1.1⟩, heq⟩

end Socle

end DirectProducts

/-! ### Level F: the iteration of Lemma 10 -/

section LevelF

variable {N : ℕ}

private theorem closureList_append {β : Type*} [Group β] (S T : List β) :
    closureList (S ++ T) = closureList S ⊔ closureList T := by
  rw [closureList, closureList, closureList, ← Subgroup.closure_union]
  congr 1
  ext x
  simp

private theorem closureList_nil {β : Type*} [Group β] : closureList ([] : List β) = ⊥ := by
  rw [closureList, ← Subgroup.closure_empty]
  congr 1
  ext x
  simp

/-- The subgroup generated by the concatenation of the lists `Ls` together with `⟨T⟩` is the join
of `⟨T⟩` and the preimages `⟨l, T⟩`, `l ∈ Ls`. -/
theorem preimageClosure_flatten {β : Type*} [Group β] (Ls : List (List β)) (T : List β) :
    preimageClosure Ls.flatten T =
      closureList T ⊔ sSup {M | M ∈ Ls.map fun l => preimageClosure l T} := by
  apply le_antisymm
  · refine sup_le ?_ le_sup_left
    rw [closureList, Subgroup.closure_le]
    intro x hx
    obtain ⟨l, hl, hxl⟩ := List.mem_flatten.1 hx
    exact (le_sup_of_le_right
        (le_sSup (List.mem_map_of_mem (f := fun l => preimageClosure l T) hl)) :
      preimageClosure l T ≤ _)
      ((le_sup_left : closureList l ≤ preimageClosure l T) (Subgroup.subset_closure hxl))
  · refine sup_le le_sup_right (sSup_le fun M hM => ?_)
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hM
    exact sup_le_sup_right (Subgroup.closure_mono fun x hx => List.mem_flatten.2 ⟨l, hl, hx⟩) _

/-- The first term of the chief series returned by [KL90, P11(iii)] is a minimal normal subgroup
of `G/K`. -/
theorem QuotientChiefSeriesOracle.isMinimalNormalMod_of_head?_eq_some
    (O : QuotientChiefSeriesOracle) {gG gK gT : List (Perm (Fin N))}
    (hK : NormalIn (closureList gK) (closureList gG)) (h : (O.run gG gK).head? = some gT) :
    IsMinimalNormalMod (closureList gK) (closureList gG) (preimageClosure gT gK) := by
  obtain ⟨-, -, hchain⟩ := O.spec gG gK hK
  cases hr : O.run gG gK with
  | nil =>
    rw [hr] at h
    simp at h
  | cons gT' rest =>
    rw [hr] at h hchain
    simp only [List.head?_cons, Option.some.injEq] at h
    subst h
    simpa [preimageChain] using hchain 0 (by simp [preimageChain])

/-- If the chief series returned by [KL90, P11(iii)] has no nontrivial term, then `G = K`. -/
theorem QuotientChiefSeriesOracle.eq_of_head?_eq_none (O : QuotientChiefSeriesOracle)
    {gG gK : List (Perm (Fin N))} (hK : NormalIn (closureList gK) (closureList gG))
    (h : (O.run gG gK).head? = none) : closureList gK = closureList gG := by
  obtain ⟨-, hlast, -⟩ := O.spec gG gK hK
  rw [List.head?_eq_none_iff.1 h] at hlast
  simpa [preimageChain] using hlast

/-- **The iteration of Lemma 10**, with fuel: "repeatedly take a minimal normal subgroup of the
remaining direct product and replace that product by its centralizer of the chosen factor
(problems P11 and P6)". The current product `P̃` is given by generators `gP` modulo `R = ⟨gR⟩`.
[KL90, P11(iii)] (`O11`) on `P̃/R` (generators `gP ++ gR`) returns a chief series. If it has no
nontrivial term, then `P̃ = R` and the loop stops. Otherwise its first term `T̃` (generators `gT`
modulo `R`) is output, and `P̃` is replaced by its centralizer of `T̃/R` modulo `R`, computed in
`G/R` by [KL90, P6(i)] (`O6`). -/
def socleFactorsLoop (O11 : QuotientChiefSeriesOracle) (O6 : QuotientCentralizerOracle)
    (gG gR : List (Perm (Fin N))) : ℕ → List (Perm (Fin N)) → List (List (Perm (Fin N)))
  | 0, _ => []
  | fuel + 1, gP =>
    match (O11.run (gP ++ gR) gR).head? with
    | none => []
    | some gT => gT :: socleFactorsLoop O11 O6 gG gR fuel (O6.run gG gR gP gT)

/-- **Lemma 10, the simple factors of the socle** (Level F): the socle of `G/R` from
[KL90, P15(i)] (`O15`), then `socleFactorsLoop` with fuel `N²` for degree `N`. The output lists
generators, modulo `R`, of the simple factors `S̃ᵢ/R` of the socle (`socleFactorsF_spec`). -/
def socleFactorsF (O15 : QuotientSocleOracle) (O11 : QuotientChiefSeriesOracle)
    (O6 : QuotientCentralizerOracle) (gG gR : List (Perm (Fin N))) :
    List (List (Perm (Fin N))) :=
  socleFactorsLoop O11 O6 gG gR (N * N) (O15.run gG gR)

/-- The iteration outputs at most `fuel` factors. -/
theorem length_socleFactorsLoop_le (O11 : QuotientChiefSeriesOracle)
    (O6 : QuotientCentralizerOracle) (gG gR : List (Perm (Fin N))) :
    ∀ (fuel : ℕ) (gP : List (Perm (Fin N))),
      (socleFactorsLoop O11 O6 gG gR fuel gP).length ≤ fuel
  | 0, _ => by simp [socleFactorsLoop]
  | fuel + 1, gP => by
    unfold socleFactorsLoop
    split
    · simp
    · rw [List.length_cons]
      exact Nat.succ_le_succ (length_socleFactorsLoop_le O11 O6 gG gR fuel _)

/-- `socleFactorsF` outputs at most `N²` factors. -/
theorem length_socleFactorsF_le (O15 : QuotientSocleOracle) (O11 : QuotientChiefSeriesOracle)
    (O6 : QuotientCentralizerOracle) (gG gR : List (Perm (Fin N))) :
    (socleFactorsF O15 O11 O6 gG gR).length ≤ N * N :=
  length_socleFactorsLoop_le O11 O6 gG gR _ _

/-- **Correctness of the iteration.** Let `R ⊴ G`, and let `P̃ = ⟨gP, R⟩ ≤ G` be, modulo `R`, the
direct product of a family `𝓕` of nonabelian simple groups. If the fuel is at least `|𝓕|`, the
preimages `⟨gT, R⟩` of the outputs list the members of `𝓕`, each exactly once. (At each step the
head of the chief series is a minimal normal subgroup of `P̃/R`, hence a factor
(`IsSimpleProductMod.isMinimalNormalMod_iff`), and its centralizer is the product of the other
factors (`IsSimpleProductMod.mem_sup_sSup_sdiff_iff`).) -/
theorem socleFactorsLoop_spec (O11 : QuotientChiefSeriesOracle) (O6 : QuotientCentralizerOracle)
    {gG gR : List (Perm (Fin N))} (hR : NormalIn (closureList gR) (closureList gG)) :
    ∀ (fuel : ℕ) (gP : List (Perm (Fin N))) (𝓕 : Set (Subgroup (Perm (Fin N)))),
      IsSimpleProductMod (closureList gR) (preimageClosure gP gR) 𝓕 →
      preimageClosure gP gR ≤ closureList gG → 𝓕.ncard ≤ fuel →
      ((socleFactorsLoop O11 O6 gG gR fuel gP).map fun gT => preimageClosure gT gR).Nodup ∧
        ∀ T, T ∈ (socleFactorsLoop O11 O6 gG gR fuel gP).map (fun gT => preimageClosure gT gR) ↔
          T ∈ 𝓕 := by
  intro fuel
  induction fuel with
  | zero =>
    intro gP 𝓕 h _ hn
    have h0 : 𝓕 = ∅ := (Set.ncard_eq_zero h.finite).1 (Nat.le_zero.1 hn)
    subst h0
    simp [socleFactorsLoop]
  | succ fuel ih =>
    intro gP 𝓕 h hPG hn
    have hX : closureList (gP ++ gR) = preimageClosure gP gR := closureList_append gP gR
    have hRX : NormalIn (closureList gR) (closureList (gP ++ gR)) := by
      rw [hX]
      exact h.normalIn
    cases hhead : (O11.run (gP ++ gR) gR).head? with
    | none =>
      have hRP := O11.eq_of_head?_eq_none hRX hhead
      rw [hX] at hRP
      have h0 : 𝓕 = ∅ := Set.eq_empty_of_forall_notMem fun F hF =>
        (h.base_lt hF).not_ge (by rw [hRP]; exact h.le_of_mem hF)
      subst h0
      simp [socleFactorsLoop, hhead]
    | some gT =>
      have hT := O11.isMinimalNormalMod_of_head?_eq_some hRX hhead
      rw [hX] at hT
      have hT𝓕 : preimageClosure gT gR ∈ 𝓕 := h.isMinimalNormalMod_iff.1 hT
      have hC : preimageClosure (O6.run gG gR gP gT) gR =
          closureList gR ⊔ sSup (𝓕 \ {preimageClosure gT gR}) := by
        ext x
        rw [O6.spec gG gR gP gT hR (le_sup_left.trans hPG)
          ((le_sup_left.trans hT.2.1.1).trans hPG) hT.2.1.2, h.mem_sup_sSup_sdiff_iff hT𝓕]
      obtain ⟨hnd, hmem⟩ := ih (O6.run gG gR gP gT) (𝓕 \ {preimageClosure gT gR})
        (by rw [hC]; exact h.sdiff _) (by rw [hC]; exact (h.sup_sSup_sdiff_le _).trans hPG)
        (by rw [Set.ncard_sdiff_singleton_of_mem hT𝓕]; omega)
      simp only [socleFactorsLoop, hhead, List.map_cons]
      refine ⟨List.nodup_cons.2 ⟨fun hmem' => ((hmem _).1 hmem').2 rfl, hnd⟩, fun T => ?_⟩
      rw [List.mem_cons, hmem]
      constructor
      · rintro (rfl | ⟨hT', -⟩)
        · exact hT𝓕
        · exact hT'
      · intro hT'
        by_cases hTT : T = preimageClosure gT gR
        · exact Or.inl hTT
        · exact Or.inr ⟨hT', hTT⟩

/-- **Lemma 10, the simple factors of the socle (general form).** Let `R ⊴ G` with `G/R` without
nontrivial abelian normal subgroups. The preimages `S̃ᵢ = ⟨gTᵢ, R⟩` of the outputs `gTᵢ` of
`socleFactorsF` are the simple factors of the socle `S̃ = socleMod R G`, each exactly once: every
`S̃ᵢ/R` is a nonabelian simple normal subgroup of `S̃/R`, they commute pairwise modulo `R`, are
pairwise distinct, generate `S̃` together with `R`, and every minimal normal subgroup of `S̃/R`
occurs (`IsSimpleFactorList`). -/
theorem socleFactorsF_spec_of_noAbelianNormalMod (O15 : QuotientSocleOracle)
    (O11 : QuotientChiefSeriesOracle) (O6 : QuotientCentralizerOracle)
    {gG gR : List (Perm (Fin N))} (hR : NormalIn (closureList gR) (closureList gG))
    (hab : NoAbelianNormalMod (closureList gR) (closureList gG)) :
    IsSimpleFactorList (closureList gR) (socleMod (closureList gR) (closureList gG))
      ((socleFactorsF O15 O11 O6 gG gR).map fun gT => preimageClosure gT gR) := by
  have h := isSimpleProductMod_socleMod hR hab
  have hS := O15.spec gG gR hR
  have hn : {F | IsMinimalNormalMod (closureList gR) (socleMod (closureList gR) (closureList gG))
      F}.ncard ≤ N * N := by
    exact h.ncard_le_log_card.trans (PermGroup.log_card_le _)
  obtain ⟨hnd, hmem⟩ := socleFactorsLoop_spec O11 O6 hR (N * N) (O15.run gG gR) _
    (by rw [hS]; exact h) (by rw [hS]; exact socleMod_le hR) hn
  exact h.isSimpleFactorList hnd hmem

/-- **Lemma 10, the simple factors of the socle**, for `R` the solvable radical of `G` (the
setting of the paper, with `R` from Lemma 9): the output preimages `S̃ᵢ = ⟨gTᵢ, R⟩` list the
simple factors of the socle of `G/R`, each exactly once (`IsSimpleFactorList`). -/
theorem socleFactorsF_spec (O15 : QuotientSocleOracle) (O11 : QuotientChiefSeriesOracle)
    (O6 : QuotientCentralizerOracle) {gG gR : List (Perm (Fin N))}
    (hR : IsSolvableRadicalMod ⊥ (closureList gG) (closureList gR)) :
    IsSimpleFactorList (closureList gR) (socleMod (closureList gR) (closureList gG))
      ((socleFactorsF O15 O11 O6 gG gR).map fun gT => preimageClosure gT gR) :=
  socleFactorsF_spec_of_noAbelianNormalMod O15 O11 O6 hR.2.1
    (NoAbelianNormalMod.of_isSolvableRadicalMod_bot hR)

/-- **Lemma 10, the simple factors of the socle**, with the solvable radical computed by
[KL90, P16(i)] (`QuotientSolvableRadicalOracle` with `K = 1`, as in Lemma 9). -/
theorem socleFactorsF_spec_of_radicalOracle (O16 : QuotientSolvableRadicalOracle)
    (O15 : QuotientSocleOracle) (O11 : QuotientChiefSeriesOracle) (O6 : QuotientCentralizerOracle)
    (gG : List (Perm (Fin N))) :
    IsSimpleFactorList (closureList (O16.run gG []))
      (socleMod (closureList (O16.run gG [])) (closureList gG))
      ((socleFactorsF O15 O11 O6 gG (O16.run gG [])).map
        fun gT => preimageClosure gT (O16.run gG [])) := by
  have h := O16.spec gG [] ⟨by rw [closureList_nil]; exact bot_le, fun a _ b hb => by
    rw [closureList_nil, Subgroup.mem_bot] at hb ⊢
    rw [hb, mul_one, mul_inv_cancel]⟩
  rw [closureList_nil, preimageClosure, closureList_nil, sup_bot_eq] at h
  exact socleFactorsF_spec O15 O11 O6 h

/-- The outputs of `socleFactorsF` generate the socle together with `R`. -/
theorem preimageClosure_flatten_socleFactorsF (O15 : QuotientSocleOracle)
    (O11 : QuotientChiefSeriesOracle) (O6 : QuotientCentralizerOracle)
    {gG gR : List (Perm (Fin N))} (hR : NormalIn (closureList gR) (closureList gG))
    (hab : NoAbelianNormalMod (closureList gR) (closureList gG)) :
    preimageClosure (socleFactorsF O15 O11 O6 gG gR).flatten gR =
      socleMod (closureList gR) (closureList gG) := by
  rw [preimageClosure_flatten]
  exact (socleFactorsF_spec_of_noAbelianNormalMod O15 O11 O6 hR hab).sup_eq

/-- **`C_Ḡ(S) = 1` for the computed socle**: with `R` the solvable radical of `G`, an element of
`G` centralizing the output of [KL90, P15(i)] modulo `R` lies in `R`. -/
theorem mem_of_centralizesMod_socleOracle (O15 : QuotientSocleOracle)
    {gG gR : List (Perm (Fin N))} (hR : IsSolvableRadicalMod ⊥ (closureList gG) (closureList gR))
    {x : Perm (Fin N)} (hx : x ∈ closureList gG)
    (hc : CentralizesMod (closureList gR) x (preimageClosure (O15.run gG gR) gR)) :
    x ∈ closureList gR := by
  rw [O15.spec gG gR hR.2.1] at hc
  exact mem_of_centralizesMod_socleMod hR.2.1 (NoAbelianNormalMod.of_isSolvableRadicalMod_bot hR)
    hx hc

end LevelF

end SingleExponentialLIP.Algorithm
