import ShortestVectorLIP.Algorithm.KL90.RepCoset
import ShortestVectorLIP.Groups.AltRecognition.Search
import ShortestVectorLIP.Groups.AltRecognition.TwoGen

/-!
# [LST26, Thm. 2.11] at Level F (stage F6): the primitive action and the natural-action search

Second part of the implementation of `SimpleQuotientRepOracle`.

* **The primitive action** `maxImg O gG gK` of `G = ⟨gG⟩` on the cosets of the maximal subgroup
  `maxSub O gG gK` (`Algorithm/KL90/RepCoset.lean`), of degree `maxDeg O gG gK ≤ N`: for `K ⊴ G`
  with `G/K` simple it is a homomorphism on `G` with kernel `K` (`maxImg_spec`); its image
  `Sb = ⟨maxGens O gG gK⟩` is simple (`isSimpleMod_bot_closure_map`), of order `|G : K|`
  (`card_closure_map`), isomorphic to `Alt(t)` when `G/K` is (`exists_alt_closure_map`), and acts
  preprimitively on `Fin (maxDeg O gG gK)` (`isPreprimitive_maxGens`: the stabilizer of the coset
  of `maxSub` is a maximal subgroup, Mathlib's `isCoatom_stabilizer_iff_preprimitive`).
* **The order test** `altDeg? s bound`: the `t < bound` with `t ≥ 5` and `t!/2 = s`.
* **The search** `altSub? O T` for a subgroup of index `t` in `⟨T⟩ ≤ Sym(p)`, by the order test
  (`pickIdx`): if `|⟨T⟩| ≤ 80 p³`, among the pairs of elements (`bruteCands`, complete by
  `AltRecognition.exists_index_closure_pair_eq_card`, the 2-generation of `Alt(t - 1)`); otherwise
  among the joins of two three-point stabilizers through a fixed point (`kantorCands`, complete by
  `AltRecognition.kantor_alt_search`, W. M. Kantor, *Polynomial-time algorithms for finding
  elements of prime order and Sylow subgroups*, J. Algorithms 6 (1985), 478–514, Lemma 6.1,
  alternating case; one search over five extra points in place of the Pairing procedures of §7,
  as proved in `Groups/AltRecognition/Search.lean`). Soundness needs no
  mathematics: a candidate is accepted only if its index is `t` (`altSub?_sound`); completeness
  for `⟨T⟩ ≅ Alt(t)`, `t ≥ 5`, acting preprimitively: `altSub?_complete`.

All definitions are computable with explicit bounds: at most `(80 p³)²` (brute force) or `p⁵`
(three-point stabilizers) candidates, each tested by one order computation.
-/

namespace ShortestVectorLIP.Algorithm.KL90

open Equiv

/-! ### Orders and pointwise stabilizers, stated with `closureList` -/

/-- `PermGroup.order_eq_card`, stated with `closureList`. -/
theorem order_eq_card_closureList (O : MembershipOracle) {n : ℕ} (S : List (Perm (Fin n))) :
    PermGroup.order O S = Nat.card (closureList S) :=
  PermGroup.order_eq_card O S

/-- `PermGroup.closure_pstab`, stated with `closureList`. -/
theorem closureList_pstab (O : MembershipOracle) {n : ℕ} (S : List (Perm (Fin n)))
    (βs : List (Fin n)) :
    closureList ((PermGroup.pstab O S βs).map Prod.fst) =
      closureList S ⊓ ⨅ β ∈ βs, MulAction.stabilizer (Perm (Fin n)) β :=
  PermGroup.closure_pstab O S βs

/-! ### Preimages under homomorphisms on a subgroup -/

section Preimage

variable {α β : Type*} [Group α] [Group β]

/-- The preimage of `L` under `φ`, a homomorphism on `G`, inside `G`. -/
def preimOn (G : Subgroup α) {φ : α → β} (hφ : IsHomOn G φ) (L : Subgroup β) : Subgroup α where
  carrier := {g | g ∈ G ∧ φ g ∈ L}
  mul_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    refine ⟨G.mul_mem ha hb, ?_⟩
    rw [hφ a ha b hb]
    exact L.mul_mem ha' hb'
  one_mem' := ⟨G.one_mem, by rw [hφ.map_one]; exact L.one_mem⟩
  inv_mem' := by
    rintro a ⟨ha, ha'⟩
    refine ⟨G.inv_mem ha, ?_⟩
    rw [hφ.map_inv ha]
    exact L.inv_mem ha'

theorem mem_preimOn {G : Subgroup α} {φ : α → β} (hφ : IsHomOn G φ) {L : Subgroup β} {g : α} :
    g ∈ preimOn G hφ L ↔ g ∈ G ∧ φ g ∈ L :=
  Iff.rfl

end Preimage

/-! ### Images of `G` with kernel `K` -/

section Image

variable {N p : ℕ} {gG gK : List (Perm (Fin N))} {φ : Perm (Fin N) → Perm (Fin p)}

/-- **The image is simple.** If `φ` is a homomorphism on `G` with kernel `K` and `G/K` is simple,
then `⟨φ(gG)⟩` is simple (`IsSimpleMod ⊥`). -/
theorem isSimpleMod_bot_closure_map (hK : NormalIn (closureList gK) (closureList gG))
    (hS : IsSimpleMod (closureList gK) (closureList gG)) (hφ : IsHomOn (closureList gG) φ)
    (hker : ∀ g ∈ closureList gG, φ g = 1 ↔ g ∈ closureList gK) :
    IsSimpleMod ⊥ (closureList (gG.map φ)) := by
  obtain ⟨g₀, hg₀G, hg₀K⟩ := Set.not_subset.1 (not_le_of_gt hS.1)
  refine ⟨bot_lt_iff_ne_bot.2 fun hbot => hg₀K ((hker g₀ hg₀G).1 ?_), fun L hL hbotL hLS => ?_⟩
  · have : φ g₀ ∈ closureList (gG.map φ) := hφ.mem_closure_map hg₀G
    rwa [hbot, Subgroup.mem_bot] at this
  · obtain ⟨u, huL, hu1⟩ : ∃ u ∈ L, u ≠ 1 := by
      by_contra hne
      simp only [not_exists, not_and, ne_eq, not_not] at hne
      exact hbotL.ne' (eq_bot_iff.2 fun u hu => (Subgroup.mem_bot).2 (hne u hu))
    obtain ⟨g₁, hg₁, rfl⟩ := hφ.exists_of_mem_closure_map (hL.1 huL)
    have hN : NormalIn (preimOn (closureList gG) hφ L) (closureList gG) := by
      refine ⟨fun g hg => hg.1, fun a ha b hb => ⟨Subgroup.mul_mem _ (Subgroup.mul_mem _ ha hb.1)
        (Subgroup.inv_mem _ ha), ?_⟩⟩
      rw [hφ _ (Subgroup.mul_mem _ ha hb.1) _ (Subgroup.inv_mem _ ha), hφ a ha b hb.1,
        hφ.map_inv ha]
      exact hL.2 _ (hφ.mem_closure_map ha) _ hb.2
    have hlt : closureList gK < preimOn (closureList gG) hφ L := by
      refine lt_of_le_of_ne (fun k hk => ⟨hK.1 hk, ?_⟩) fun heq => hu1 ?_
      · rw [(hker k (hK.1 hk)).2 hk]
        exact L.one_mem
      · exact (hker g₁ hg₁).2 (heq ▸ ⟨hg₁, huL⟩ : g₁ ∈ closureList gK)
    have hGL : closureList gG ≤ preimOn (closureList gG) hφ L := by
      by_contra hne
      exact hS.2 _ hN hlt (lt_of_le_of_ne (fun g hg => hg.1) fun heq => hne heq.ge)
    refine not_lt_of_ge (fun v hv => ?_) hLS
    obtain ⟨g, hg, rfl⟩ := hφ.exists_of_mem_closure_map hv
    exact (hGL hg).2

/-- The restriction of `φ` to `G` with kernel `K` and image `⟨φ(gG)⟩`. -/
theorem toMonoidHom_ker_range (hφ : IsHomOn (closureList gG) φ)
    (hker : ∀ g ∈ closureList gG, φ g = 1 ↔ g ∈ closureList gK) :
    hφ.toMonoidHom.ker = (closureList gK).subgroupOf (closureList gG) ∧
      hφ.toMonoidHom.range = closureList (gG.map φ) := by
  refine ⟨?_, ?_⟩
  · ext x
    rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf]
    exact hker x x.2
  · ext u
    rw [MonoidHom.mem_range]
    constructor
    · rintro ⟨x, rfl⟩
      exact hφ.mem_closure_map x.2
    · intro hu
      obtain ⟨g, hg, rfl⟩ := hφ.exists_of_mem_closure_map hu
      exact ⟨⟨g, hg⟩, rfl⟩

/-- **The order of the image** is `|G : K|`. -/
theorem card_closure_map (hφ : IsHomOn (closureList gG) φ)
    (hker : ∀ g ∈ closureList gG, φ g = 1 ↔ g ∈ closureList gK) :
    Nat.card (closureList (gG.map φ)) = ((closureList gK).subgroupOf (closureList gG)).index := by
  obtain ⟨h1, h2⟩ := toMonoidHom_ker_range hφ hker
  rw [← h1, Subgroup.index_ker, h2]

/-- **The image is `Alt(t)`** when `G/K ≅ Alt(t)`: an injective homomorphism of `⟨φ(gG)⟩` onto
`Alt(t) ≤ Sym(t)`. -/
theorem exists_alt_closure_map (hφ : IsHomOn (closureList gG) φ)
    (hker : ∀ g ∈ closureList gG, φ g = 1 ↔ g ∈ closureList gK) {t : ℕ}
    (hA : AltFactors.IsAltMod (closureList gK) (closureList gG) t) :
    ∃ ψ : closureList (gG.map φ) →* Perm (Fin t), Function.Injective ψ ∧
      ψ.range = alternatingGroup (Fin t) := by
  obtain ⟨φA, hsA, hkA⟩ := hA
  obtain ⟨h1, h2⟩ := toMonoidHom_ker_range hφ hker
  let F : closureList gG →* closureList (gG.map φ) :=
    hφ.toMonoidHom.codRestrict _ fun x => hφ.mem_closure_map x.2
  have hF : Function.Surjective F := by
    rintro ⟨u, hu⟩
    obtain ⟨g, hg, rfl⟩ := hφ.exists_of_mem_closure_map hu
    exact ⟨⟨g, hg⟩, rfl⟩
  have hkF : F.ker = φA.ker := by
    rw [hkA, ← h1]
    ext x
    rw [MonoidHom.mem_ker, MonoidHom.mem_ker]
    exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
  let e : closureList (gG.map φ) ≃* alternatingGroup (Fin t) :=
    (QuotientGroup.quotientKerEquivOfSurjective F hF).symm.trans
      ((QuotientGroup.quotientMulEquivOfEq hkF).trans
        (QuotientGroup.quotientKerEquivOfSurjective φA hsA))
  refine ⟨(alternatingGroup (Fin t)).subtype.comp e.toMonoidHom,
    Subtype.val_injective.comp e.injective, ?_⟩
  ext u
  rw [MonoidHom.mem_range]
  constructor
  · rintro ⟨s, rfl⟩
    exact (e s).2
  · intro hu
    exact ⟨e.symm ⟨u, hu⟩, by simp⟩

end Image

/-! ### The primitive action -/

section MaxAction

variable (O : MembershipOracle) {N : ℕ}

/-- The degree of the primitive action: the number of cosets of `maxSub O gG gK`. -/
def maxDeg (gG gK : List (Perm (Fin N))) : ℕ :=
  (maxPts O gG gK).length

/-- **The primitive action** of `g` on the cosets of `maxSub O gG gK`. -/
def maxImg (gG gK : List (Perm (Fin N))) (g : Perm (Fin N)) : Perm (Fin (maxDeg O gG gK)) :=
  inducedPerm (cosetRel O (maxSub O gG gK)) (maxPts O gG gK) g

/-- The images of the generators. -/
def maxGens (gG gK : List (Perm (Fin N))) : List (Perm (Fin (maxDeg O gG gK))) :=
  gG.map (maxImg O gG gK)

variable {O}

/-- **Specification of the primitive action.** For `K ⊴ G` with `G/K` simple: a homomorphism on
`G` with kernel `K`, of degree between `2` and `N`. -/
theorem maxImg_spec {gG gK : List (Perm (Fin N))} (hK : NormalIn (closureList gK) (closureList gG))
    (hS : IsSimpleMod (closureList gK) (closureList gG)) :
    IsHomOn (closureList gG) (maxImg O gG gK) ∧
      (∀ g ∈ closureList gG, maxImg O gG gK g = 1 ↔ g ∈ closureList gK) ∧
      2 ≤ maxDeg O gG gK ∧ maxDeg O gG gK ≤ N := by
  obtain ⟨h1, -, h3, -, hfuel⟩ := maxSub_spec (O := O) hK hS.1
  refine ⟨isHomOn_cosetPts hfuel, fun g hg => ?_, two_le_length_cosetPts hfuel h3, ?_⟩
  · refine (inducedPerm_eq_one_iff hfuel hg).trans ?_
    rw [coreIn_eq_of_isSimpleMod hK hS h1 h3]
  · unfold maxDeg maxPts cosetPts
    rw [length_orbitPts]
    exact hfuel

/-- **Preprimitivity.** For `K ⊴ G` with `G/K` simple, the image `⟨maxGens O gG gK⟩` acts
preprimitively on `Fin (maxDeg O gG gK)`. -/
theorem isPreprimitive_maxGens {gG gK : List (Perm (Fin N))}
    (hK : NormalIn (closureList gK) (closureList gG))
    (hS : IsSimpleMod (closureList gK) (closureList gG)) :
    MulAction.IsPreprimitive (closureList (maxGens O gG gK)) (Fin (maxDeg O gG gK)) := by
  obtain ⟨-, hMG, hGM, hmax, hfuel⟩ := maxSub_spec (O := O) hK hS.1
  obtain ⟨hφ, -, h2, -⟩ := maxImg_spec (O := O) hK hS
  set Sb := closureList (maxGens O gG gK)
  have hex : ∃ i : Fin (maxDeg O gG gK), (maxPts O gG gK)[i] ∈ closureList (maxSub O gG gK) :=
    exists_cosetPts_mem O gG (maxSub O gG gK) N
  obtain ⟨i₀, hi₀⟩ := hex
  have hfix : ∀ g ∈ closureList gG, maxImg O gG gK g i₀ = i₀ ↔ g ∈ closureList (maxSub O gG gK) :=
    fun g hg => inducedPerm_apply_eq_self_iff hfuel hg hi₀
  have htrans : ∀ i j : Fin (maxDeg O gG gK), ∃ u ∈ Sb, u i = j :=
    transitive_actImages (actRel_cosetRel O gG (maxSub O gG gK)) 1
      (closed_actOrbit (actRel_cosetRel O gG (maxSub O gG gK)) [1] hfuel)
  have : MulAction.IsPretransitive Sb (Fin (maxDeg O gG gK)) := by
    refine ⟨fun i j => ?_⟩
    obtain ⟨u, hu, hij⟩ := htrans i j
    exact ⟨⟨u, hu⟩, hij⟩
  have : Nontrivial (Fin (maxDeg O gG gK)) := Fin.nontrivial_iff_two_le.2 h2
  refine (MulAction.isCoatom_stabilizer_iff_preprimitive Sb i₀).1 ⟨fun htop => ?_, fun L hL => ?_⟩
  · obtain ⟨g, hgG, hgM⟩ := Set.not_subset.1 hGM
    have hu : (⟨maxImg O gG gK g, hφ.mem_closure_map hgG⟩ : Sb) ∈ MulAction.stabilizer Sb i₀ := by
      rw [htop]
      exact Subgroup.mem_top _
    exact hgM ((hfix g hgG).1 hu)
  · obtain ⟨u, huL, hus⟩ := IsConcreteLE.exists_of_lt hL
    obtain ⟨g₁, hg₁, hg₁u⟩ := hφ.exists_of_mem_closure_map u.2
    set L' := preimOn (closureList gG) hφ (L.map Sb.subtype)
    have hML : closureList (maxSub O gG gK) ≤ L' := by
      intro g hg
      refine ⟨hMG hg, ⟨⟨maxImg O gG gK g, hφ.mem_closure_map (hMG hg)⟩, hL.le ?_, rfl⟩⟩
      exact (hfix g (hMG hg)).2 hg
    by_cases hGL : closureList gG ≤ L'
    · rw [eq_top_iff]
      intro v _
      obtain ⟨g, hg, hgv⟩ := hφ.exists_of_mem_closure_map v.2
      obtain ⟨w, hwL, hwv⟩ := (hGL hg).2
      have : w = v := Subtype.ext (hwv.trans hgv)
      rw [← this]
      exact hwL
    · have hg₁M := hmax L' hML hGL (Subgroup.mem_inf.2 ⟨hg₁, hg₁, ⟨u, huL, hg₁u.symm⟩⟩)
      exfalso
      apply hus
      change (u : Perm (Fin (maxDeg O gG gK))) i₀ = i₀
      rw [← hg₁u]
      exact (hfix g₁ hg₁).2 hg₁M

end MaxAction

/-! ### The order test -/

section OrderTest

/-- `t ↦ t!/2` is injective on `t ≥ 2`. -/
theorem factorial_div_two_injective {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (h : a.factorial / 2 = b.factorial / 2) : a = b := by
  have key : ∀ {a b : ℕ}, 2 ≤ a → a < b → a.factorial / 2 < b.factorial / 2 := by
    intro a b ha hab
    exact Nat.div_lt_div_of_lt_of_dvd (Nat.dvd_factorial (by norm_num) (by omega))
      ((Nat.factorial_lt (by omega)).2 hab)
  rcases lt_trichotomy a b with hab | hab | hab
  · exact absurd h (key ha hab).ne
  · exact hab
  · exact absurd h (key hb hab).ne'

/-- If `t!/2 ≤ p!` then `t < p + 3`. -/
theorem lt_add_three_of_factorial_div_two_le {t p : ℕ} (h : t.factorial / 2 ≤ p.factorial) :
    t < p + 3 := by
  by_contra hlt
  have h1 : (p + 3).factorial ≤ t.factorial := Nat.factorial_le (by omega)
  have h6 : 6 * p.factorial ≤ (p + 3).factorial := by
    rw [Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]
    calc 6 * p.factorial = 3 * (2 * (1 * p.factorial)) := by ring
      _ ≤ (p + 2 + 1) * ((p + 1 + 1) * ((p + 1) * p.factorial)) :=
        Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) le_rfl))
  have := Nat.factorial_pos p
  omega

/-- **The order test**: the `t < bound` with `t ≥ 5` and `t!/2 = s`, if any. -/
def altDeg? (s bound : ℕ) : Option ℕ :=
  (List.range bound).find? fun t => decide (5 ≤ t) && t.factorial / 2 == s

/-- A returned degree passes the test. -/
theorem altDeg?_sound {s bound t : ℕ} (h : altDeg? s bound = some t) :
    5 ≤ t ∧ t.factorial / 2 = s := by
  have := List.find?_some h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at this
  exact this

/-- **Completeness of the order test.** -/
theorem altDeg?_eq_some {s bound t : ℕ} (ht : 5 ≤ t) (hs : t.factorial / 2 = s)
    (hb : t < bound) : altDeg? s bound = some t := by
  have hsome : (altDeg? s bound).isSome := by
    unfold altDeg?
    rw [List.find?_isSome]
    exact ⟨t, List.mem_range.2 hb, by simp [ht, hs]⟩
  obtain ⟨t', ht'⟩ := Option.isSome_iff_exists.1 hsome
  obtain ⟨h5, hs'⟩ := altDeg?_sound ht'
  rw [ht', factorial_div_two_injective (by omega) (by omega) (hs'.trans hs.symm)]

end OrderTest

/-! ### The search for a subgroup of index `t` -/

section Search

variable (O : MembershipOracle) {p : ℕ}

/-- The first candidate `H` with `s / |⟨H⟩| = t` (one order computation per candidate). -/
def pickIdx (s t : ℕ) (cands : List (List (Perm (Fin p)))) : Option (List (Perm (Fin p))) :=
  cands.find? fun H => s / PermGroup.order O H == t

/-- Brute-force candidates: all pairs of elements of `⟨T⟩` (when `|⟨T⟩| ≤ fuel`). -/
def bruteCands (T : List (Perm (Fin p))) (fuel : ℕ) : List (List (Perm (Fin p))) :=
  (elementsList T fuel).flatMap fun a => (elementsList T fuel).map fun b => [a, b]

/-- Kantor-search candidates through `x`: generators of `⟨T⟩_{x y₁ y₂} ⊔ ⟨T⟩_{y₃ y₄ y₅}`. -/
def kantorCands (T : List (Perm (Fin p))) (x : Fin p) : List (List (Perm (Fin p))) :=
  (List.finRange p).flatMap fun y₁ => (List.finRange p).flatMap fun y₂ =>
    (List.finRange p).flatMap fun y₃ => (List.finRange p).flatMap fun y₄ =>
      (List.finRange p).map fun y₅ =>
        (PermGroup.pstab O T [x, y₁, y₂]).map Prod.fst ++
          (PermGroup.pstab O T [y₃, y₄, y₅]).map Prod.fst

/-- The candidates for `|⟨T⟩| = s`: brute force if `s ≤ 80 p³`, Kantor's search otherwise. -/
def searchCands (T : List (Perm (Fin p))) (s : ℕ) : List (List (Perm (Fin p))) :=
  if s ≤ 80 * p ^ 3 then bruteCands T (80 * p ^ 3)
  else if h : 0 < p then kantorCands O T ⟨0, h⟩ else []

/-- **The natural-action search**: the degree `t` from the order test and a subgroup of index
`t` of `⟨T⟩`, if found. -/
def altSub? (T : List (Perm (Fin p))) : Option (ℕ × List (Perm (Fin p))) :=
  match altDeg? (PermGroup.order O T) (p + 3) with
  | none => none
  | some t =>
    (pickIdx O (PermGroup.order O T) t (searchCands O T (PermGroup.order O T))).map fun H => (t, H)

variable {O}

/-- Elements listed by `elementsList` lie in the group. -/
theorem mem_closureList_of_mem_elementsList {T : List (Perm (Fin p))} {fuel : ℕ} {g : Perm (Fin p)}
    (hg : g ∈ elementsList T fuel) : g ∈ closureList T := by
  unfold elementsList orbitPts at hg
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hg
  obtain ⟨ht, y, hy, hey⟩ := (actOrbit_spec (actRel_eqRel (X := Perm (Fin p)) T) [1] fuel).1 e he
  rw [List.mem_singleton] at hy
  subst hy
  rw [hey, smul_eq_mul, mul_one]
  exact ht

/-- Every candidate generates a subgroup of `⟨T⟩`. -/
theorem closure_le_of_mem_searchCands {T : List (Perm (Fin p))} {s : ℕ}
    {H : List (Perm (Fin p))} (hH : H ∈ searchCands O T s) : closureList H ≤ closureList T := by
  unfold searchCands at hH
  rw [closureList, Subgroup.closure_le]
  intro g hg
  split_ifs at hH with h1 h2
  · unfold bruteCands at hH
    obtain ⟨a, ha, hH⟩ := List.mem_flatMap.1 hH
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hH
    rcases List.mem_cons.1 hg with rfl | hg
    · exact mem_closureList_of_mem_elementsList ha
    · rw [List.mem_singleton] at hg
      subst hg
      exact mem_closureList_of_mem_elementsList hb
  · unfold kantorCands at hH
    simp only [List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at hH
    obtain ⟨y₁, y₂, y₃, y₄, y₅, rfl⟩ := hH
    have key : ∀ βs : List (Fin p), ∀ z ∈ (PermGroup.pstab O T βs).map Prod.fst, z ∈ closureList T :=
      fun βs z hz => by
        have : z ∈ Subgroup.closure {x | x ∈ (PermGroup.pstab O T βs).map Prod.fst} :=
          Subgroup.subset_closure hz
        rw [PermGroup.closure_pstab] at this
        exact (Subgroup.mem_inf.1 this).1
    rcases List.mem_append.1 hg with hg | hg
    · exact key _ g hg
    · exact key _ g hg
  · exact absurd hH List.not_mem_nil

/-- A returned candidate passes the test. -/
theorem pickIdx_sound {s t : ℕ} {cands : List (List (Perm (Fin p)))} {H : List (Perm (Fin p))}
    (h : pickIdx O s t cands = some H) : H ∈ cands ∧ s / PermGroup.order O H = t := by
  refine ⟨List.mem_of_find?_eq_some h, ?_⟩
  have := List.find?_some h
  simpa using this

/-- **Index through orders.** For `H ≤ ⟨T⟩`, `|⟨T⟩ : H| = |⟨T⟩| / |H|`. -/
theorem index_eq_card_div (Sb : Subgroup (Perm (Fin p))) (H : Subgroup Sb) :
    H.index = Nat.card Sb / Nat.card (H.map Sb.subtype) := by
  rw [Subgroup.card_map_of_injective Sb.subtype_injective]
  have hpos : 0 < Nat.card H := Nat.card_pos
  rw [← Subgroup.card_mul_index H, Nat.mul_div_cancel_left _ hpos]

/-- **Soundness of the search**: a returned `(t, H)` has `t ≥ 5`, `t!/2 = |⟨T⟩|`, `⟨H⟩ ≤ ⟨T⟩` and
`|⟨T⟩ : ⟨H⟩| = t`. -/
theorem altSub?_sound {T : List (Perm (Fin p))} {t : ℕ} {H : List (Perm (Fin p))}
    (h : altSub? O T = some (t, H)) :
    5 ≤ t ∧ t.factorial / 2 = Nat.card (closureList T) ∧ closureList H ≤ closureList T ∧
      (closureList H).relIndex (closureList T) = t := by
  unfold altSub? at h
  rcases hd : altDeg? (PermGroup.order O T) (p + 3) with _ | t'
  · simp [hd] at h
  · rw [hd] at h
    simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨H', hH', rfl, rfl⟩ := h
    obtain ⟨hmem, hidx⟩ := pickIdx_sound hH'
    obtain ⟨h5, hfac⟩ := altDeg?_sound hd
    have hle := closure_le_of_mem_searchCands hmem
    refine ⟨h5, by rw [hfac, order_eq_card_closureList], hle, ?_⟩
    rw [← hidx, order_eq_card_closureList, order_eq_card_closureList, Subgroup.relIndex,
      index_eq_card_div, Subgroup.subgroupOf_map_subtype, inf_of_le_left hle]

/-- `|⟨T⟩| ≤ p!`. -/
theorem card_closure_le_factorial (T : List (Perm (Fin p))) :
    Nat.card (closureList T) ≤ p.factorial := by
  have := Subgroup.card_le_card_group (closureList T)
  rwa [Nat.card_eq_fintype_card (α := Perm (Fin p)), Fintype.card_perm, Fintype.card_fin] at this

/-- The image of a three-point stabilizer of `⟨T⟩` in `Sym(p)`. -/
theorem map_subtype_stabilizer_inf (T : List (Perm (Fin p))) (x y z : Fin p) :
    (MulAction.stabilizer (closureList T) x ⊓ MulAction.stabilizer (closureList T) y ⊓
        MulAction.stabilizer (closureList T) z).map (closureList T).subtype =
      closureList ((PermGroup.pstab O T [x, y, z]).map Prod.fst) := by
  rw [closureList_pstab]
  ext g
  rw [Subgroup.mem_inf, PermGroup.mem_iInf_stabilizer, Subgroup.mem_map]
  constructor
  · rintro ⟨a, ha, rfl⟩
    simp only [Subgroup.mem_inf, MulAction.mem_stabilizer_iff] at ha
    obtain ⟨⟨hx, hy⟩, hz⟩ := ha
    refine ⟨a.2, fun β hβ => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hβ
    rcases hβ with rfl | rfl | rfl
    · exact hx
    · exact hy
    · exact hz
  · rintro ⟨hg, hfix⟩
    refine ⟨⟨g, hg⟩, ?_, rfl⟩
    simp only [Subgroup.mem_inf, MulAction.mem_stabilizer_iff]
    exact ⟨⟨hfix x (by simp), hfix y (by simp)⟩, hfix z (by simp)⟩

/-- **Completeness of the search.** If `⟨T⟩ ≅ Alt(t)` with `t ≥ 5` and `⟨T⟩` acts preprimitively
on `Fin p`, the search returns `t` and some subgroup. -/
theorem altSub?_complete {T : List (Perm (Fin p))} {t : ℕ} (ht : 5 ≤ t)
    (ψ : closureList T →* Perm (Fin t)) (hψ : Function.Injective ψ)
    (hrange : ψ.range = alternatingGroup (Fin t))
    [MulAction.IsPreprimitive (closureList T) (Fin p)] :
    ∃ H, altSub? O T = some (t, H) := by
  have hcard : Nat.card (closureList T) = t.factorial / 2 := by
    rw [Nat.card_congr (MonoidHom.ofInjective hψ).toEquiv, hrange]
    have : Nontrivial (Fin t) := Fin.nontrivial_iff_two_le.2 (by omega)
    rw [nat_card_alternatingGroup, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hord : PermGroup.order O T = t.factorial / 2 := by
    rw [order_eq_card_closureList]
    exact hcard
  have hle := card_closure_le_factorial T
  have hd : altDeg? (PermGroup.order O T) (p + 3) = some t :=
    altDeg?_eq_some ht hord.symm (lt_add_three_of_factorial_div_two_le (hcard ▸ hle))
  have hidx : ∃ H ∈ searchCands O T (PermGroup.order O T),
      PermGroup.order O T / PermGroup.order O H = t := by
    unfold searchCands
    split_ifs with hsmall hp
    · obtain ⟨a, b, hab⟩ := AltRecognition.exists_index_closure_pair_eq_card ψ hψ hrange
        (by rw [Fintype.card_fin]; omega)
      have hfuel : Nat.card (closureList T) ≤ 80 * p ^ 3 := by
        rw [← order_eq_card_closureList O]
        exact hsmall
      have hmem := (mem_elementsList_iff T hfuel).2
      refine ⟨[a.1, b.1], ?_, ?_⟩
      · unfold bruteCands
        exact List.mem_flatMap.2 ⟨a.1, (hmem a.1).2 a.2, List.mem_map.2 ⟨b.1, (hmem b.1).2 b.2, rfl⟩⟩
      · have hcl : closureList [a.1, b.1] =
            (Subgroup.closure {a, b}).map (closureList T).subtype := by
          rw [MonoidHom.map_closure, Set.image_pair]
          show Subgroup.closure {x | x ∈ [a.1, b.1]} = _
          refine congrArg Subgroup.closure ?_
          ext g
          simp
        rw [order_eq_card_closureList, order_eq_card_closureList, hcl, ← index_eq_card_div, hab,
          Fintype.card_fin]
    · obtain ⟨y₁, y₂, y₃, y₄, y₅, hy⟩ := AltRecognition.kantor_alt_search ψ hψ hrange
        (by rw [Nat.card_eq_fintype_card (α := Fin p), Fintype.card_fin,
          ← order_eq_card_closureList O T]; omega)
        (⟨0, hp⟩ : Fin p)
      refine ⟨(PermGroup.pstab O T [⟨0, hp⟩, y₁, y₂]).map Prod.fst ++
        (PermGroup.pstab O T [y₃, y₄, y₅]).map Prod.fst, ?_, ?_⟩
      · unfold kantorCands
        simp only [List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
        exact ⟨y₁, y₂, y₃, y₄, y₅, rfl⟩
      · rw [order_eq_card_closureList, order_eq_card_closureList, closureList_append_sup,
          ← map_subtype_stabilizer_inf (O := O), ← map_subtype_stabilizer_inf (O := O),
          ← Subgroup.map_sup, ← index_eq_card_div, hy, Fintype.card_fin]
    · exfalso
      have hp0 : p = 0 := by omega
      subst hp0
      have h5 : 5 ≤ t := ht
      have h1 : t.factorial / 2 ≤ Nat.factorial 0 := hcard ▸ hle
      rw [Nat.factorial_zero] at h1
      have h120 : Nat.factorial 5 ≤ t.factorial := Nat.factorial_le h5
      have : Nat.factorial 5 = 120 := by norm_num [Nat.factorial]
      omega
  obtain ⟨H, hH, hHt⟩ := hidx
  have hsome : (pickIdx O (PermGroup.order O T) t (searchCands O T (PermGroup.order O T))).isSome := by
    unfold pickIdx
    rw [List.find?_isSome]
    exact ⟨H, hH, by simp [hHt]⟩
  obtain ⟨H', hH'⟩ := Option.isSome_iff_exists.1 hsome
  refine ⟨H', ?_⟩
  unfold altSub?
  rw [hd]
  simp only [hH', Option.map_some]

end Search

end ShortestVectorLIP.Algorithm.KL90
