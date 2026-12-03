import ShortestVectorLIP.Algorithm.KL90.Action
import ShortestVectorLIP.Algorithm.CitedOracles

/-!
# [LST26, Thm. 2.11] at Level F (stage F6): the coset trick and a maximal subgroup

First part of the implementation of `SimpleQuotientRepOracle` (`Algorithm/CitedOracles.lean`):
for `K ⊴ G ≤ Sym(N)` with `G/K` simple, a subgroup `M` with `K ≤ M < G`, maximal in `G`, whose
left cosets are enumerated within fuel `N`. The action of `G` on `G/M` is then a primitive action
of degree at most `N` with kernel `K` (`Algorithm/KL90/RepSearch.lean`).

* **Coset trick** (E. M. Luks, *Computing the composition factors of a permutation group in
  polynomial time*, Combinatorica 7 (1987), 87–99, §6, p. 98): "Denote by `G_(i)` the subgroup of
  `G` that fixes each of the first `i` points of `X` (with `G_(0) = G`). Let `j` be the smallest
  integer such that `G_(j+1) M ≠ G_(j) M`. Then `G` acts on `Y = G/G_(j+1)M = G_(j)M/G_(j+1)M`, and
  `|Y| ≤ [G_(j) : G_(j+1)] ≤ |X| − j`." Here `M = K`: `ctSub O gG gK` lists generators of
  `G_(j+1) K`. The index bound is proved through an injection (`length_le_of_ctSub`): `G = G_(j) K`,
  and `x = a k ↦ a(j)` separates `G_(j+1) K`-inequivalent elements of `G`.
* **Climb** (`climb`): one pass over the coset representatives `y` of `H₀ = G_(j+1) K`, adding `y`
  to the current generators whenever the result is still proper. The result `maxSub O gG gK`
  is maximal: `G ⊓ L ≤ M` for every subgroup `L ≥ M` not containing `G` (`maxSub_spec`).
* **Cores** (`coreIn G H`, the elements of `G` all of whose `G`-conjugates lie in `H`): the kernel
  of the action on the cosets of `H` (`inducedPerm_eq_one_iff`); for `K ≤ H`, `G ⊄ H` and `G/K`
  simple it is `K` (`coreIn_eq_of_isSimpleMod`).

All definitions are computable and run on explicit fuel (`N` rounds of coset enumeration, `N`
candidate indices, at most `N` climbing steps). On invalid inputs they still return a value.
-/

namespace ShortestVectorLIP.Algorithm.KL90

open Equiv

/-! ### Normal cores -/

section Core

variable {α : Type*} [Group α]

/-- The normal core of `H` in `G`: the elements of `G` all of whose `G`-conjugates lie in `H`. -/
def coreIn (G H : Subgroup α) : Subgroup α where
  carrier := {g | g ∈ G ∧ ∀ x ∈ G, x⁻¹ * g * x ∈ H}
  mul_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    refine ⟨G.mul_mem ha hb, fun x hx => ?_⟩
    have e : x⁻¹ * (a * b) * x = (x⁻¹ * a * x) * (x⁻¹ * b * x) := by group
    rw [e]
    exact H.mul_mem (ha' x hx) (hb' x hx)
  one_mem' := ⟨G.one_mem, fun x _ => by rw [mul_one, inv_mul_cancel]; exact H.one_mem⟩
  inv_mem' := by
    rintro a ⟨ha, ha'⟩
    refine ⟨G.inv_mem ha, fun x hx => ?_⟩
    have e : x⁻¹ * a⁻¹ * x = (x⁻¹ * a * x)⁻¹ := by group
    rw [e]
    exact H.inv_mem (ha' x hx)

variable {G H K A : Subgroup α}

/-- Membership in the core. -/
theorem mem_coreIn {g : α} : g ∈ coreIn G H ↔ g ∈ G ∧ ∀ x ∈ G, x⁻¹ * g * x ∈ H :=
  Iff.rfl

/-- The core is normal in `G`. -/
theorem normalIn_coreIn : NormalIn (coreIn G H) G := by
  refine ⟨fun g hg => hg.1, fun a ha b hb => ⟨G.mul_mem (G.mul_mem ha hb.1) (G.inv_mem ha),
    fun x hx => ?_⟩⟩
  have e : x⁻¹ * (a * b * a⁻¹) * x = (a⁻¹ * x)⁻¹ * b * (a⁻¹ * x) := by group
  rw [e]
  exact hb.2 _ (G.mul_mem (G.inv_mem ha) hx)

/-- The core lies in `H`. -/
theorem coreIn_le : coreIn G H ≤ H := fun g hg => by
  have := hg.2 1 G.one_mem
  rwa [inv_one, one_mul, mul_one] at this

/-- A normal subgroup of `G` inside `H` lies in the core. -/
theorem le_coreIn (hK : NormalIn K G) (hKH : K ≤ H) : K ≤ coreIn G H := fun k hk =>
  ⟨hK.1 hk, fun x hx => hKH (by
    have := hK.2 x⁻¹ (G.inv_mem hx) k hk
    rwa [inv_inv] at this)⟩

/-- **The core is `K`** when `G/K` is simple, `K ≤ H` and `G ⊄ H`. -/
theorem coreIn_eq_of_isSimpleMod (hK : NormalIn K G) (hS : IsSimpleMod K G) (hKH : K ≤ H)
    (hGH : ¬G ≤ H) : coreIn G H = K := by
  have h1 : K ≤ coreIn G H := le_coreIn hK hKH
  by_contra hne
  have hlt : K < coreIn G H := lt_of_le_of_ne h1 (Ne.symm hne)
  refine hS.2 _ normalIn_coreIn hlt (lt_of_le_of_ne (fun g hg => hg.1) fun heq => hGH ?_)
  rw [← heq]
  exact coreIn_le

/-- **Products in a join with a normalized subgroup**: if `A ≤ G` and `G` normalizes `K`, every
element of `A ⊔ K` is a product `a k`. -/
theorem exists_mul_of_mem_sup (hA : A ≤ G) (hK : Normalizes G K) {x : α} (hx : x ∈ A ⊔ K) :
    ∃ a ∈ A, ∃ k ∈ K, x = a * k := by
  rw [← Subgroup.closure_eq A, ← Subgroup.closure_eq K, ← Subgroup.closure_union] at hx
  induction hx using Subgroup.closure_induction with
  | mem y hy =>
    rcases hy with hy | hy
    · exact ⟨y, hy, 1, K.one_mem, (mul_one y).symm⟩
    · exact ⟨1, A.one_mem, y, hy, (one_mul y).symm⟩
  | one => exact ⟨1, A.one_mem, 1, K.one_mem, (mul_one 1).symm⟩
  | mul x y _ _ ihx ihy =>
    obtain ⟨a, ha, k, hk, rfl⟩ := ihx
    obtain ⟨a', ha', k', hk', rfl⟩ := ihy
    have hc : a'⁻¹ * k * a' ∈ K := by
      have := hK a'⁻¹ (G.inv_mem (hA ha')) k hk
      rwa [inv_inv] at this
    refine ⟨a * a', A.mul_mem ha ha', a'⁻¹ * k * a' * k', K.mul_mem hc hk', by group⟩
  | inv x _ ih =>
    obtain ⟨a, ha, k, hk, rfl⟩ := ih
    refine ⟨a⁻¹, A.inv_mem ha, a * k⁻¹ * a⁻¹, hK a (hA ha) k⁻¹ (K.inv_mem hk), by group⟩

end Core

/-- The subgroup generated by a concatenation is the join. -/
theorem closureList_append_sup {α : Type*} [Group α] (S T : List α) :
    closureList (S ++ T) = closureList S ⊔ closureList T := by
  rw [closureList, closureList, closureList, ← Subgroup.closure_union]
  congr 1
  ext x
  simp

/-! ### Closed coset enumerations -/

section CosetEnum

variable (O : MembershipOracle) {n : ℕ}

/-- `cosetRel` tests `a⁻¹ b ∈ ⟨H⟩`. -/
theorem cosetRel_eq_true_iff (H : List (Perm (Fin n))) (a b : Perm (Fin n)) :
    cosetRel O H a b = true ↔ a⁻¹ * b ∈ closureList H :=
  memB_iff O H _

/-- `subB`, stated with `closureList`. -/
theorem subB_iff_closureList (S T : List (Perm (Fin n))) :
    subB O S T = true ↔ closureList S ≤ closureList T :=
  subB_iff O S T

/-- Coset representatives lie in `⟨S⟩`. -/
theorem mem_of_mem_cosetPts {S H : List (Perm (Fin n))} {fuel : ℕ} {z : Perm (Fin n)}
    (hz : z ∈ cosetPts O S H fuel) : z ∈ closureList S := by
  unfold cosetPts orbitPts at hz
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hz
  obtain ⟨ht, y, hy, hey⟩ := (actOrbit_spec (actRel_cosetRel O S H) [1] fuel).1 e he
  rw [List.mem_singleton] at hy
  subst hy
  rw [hey, smul_eq_mul, mul_one]
  exact ht

/-- Coset representatives are pairwise inequivalent. -/
theorem pairwise_cosetPts (S H : List (Perm (Fin n))) (fuel : ℕ) :
    (cosetPts O S H fuel).Pairwise fun a b => a⁻¹ * b ∉ closureList H :=
  (ptsIneq_orbitPts (actRel_cosetRel O S H) [1] fuel).imp fun {a b} h =>
    (memB_eq_false_iff O H (a⁻¹ * b)).1 h

/-- Some representative lies in `⟨H⟩` (it represents the coset of `1`). -/
theorem exists_cosetPts_mem (S H : List (Perm (Fin n))) (fuel : ℕ) :
    ∃ i : Fin (cosetPts O S H fuel).length, (cosetPts O S H fuel)[i] ∈ closureList H := by
  obtain ⟨e, he, hre⟩ := (actOrbit_spec (actRel_cosetRel O S H) [1] fuel).2.2 1 List.mem_cons_self
  obtain ⟨k, hk, hke⟩ := List.mem_iff_getElem.1 he
  have hk' : k < (cosetPts O S H fuel).length := by
    unfold cosetPts
    rw [length_orbitPts]
    exact hk
  refine ⟨⟨k, hk'⟩, ?_⟩
  rw [cosetRel_eq_true_iff, inv_one, one_mul] at hre
  have hx : (cosetPts O S H fuel)[k]'hk' = e.1 := by
    have h : cosetPts O S H fuel = (actOrbit (cosetRel O H) S [1] fuel).map Prod.fst := rfl
    simp only [h, List.getElem_map, hke]
  rw [Fin.getElem_fin, hx]
  exact hre

/-- Coset representatives are pairwise inequivalent modulo `cosetRel`. -/
theorem ptsIneq_cosetPts (S H : List (Perm (Fin n))) (fuel : ℕ) :
    PtsIneq (cosetRel O H) (cosetPts O S H fuel) :=
  ptsIneq_orbitPts (actRel_cosetRel O S H) [1] fuel

variable {O}

/-- Closedness of the enumeration when its length is at most the fuel. -/
theorem ptsClosed_cosetPts {S H : List (Perm (Fin n))} {fuel : ℕ}
    (hfuel : (actOrbit (cosetRel O H) S [1] fuel).length ≤ fuel) :
    PtsClosed (cosetRel O H) S (cosetPts O S H fuel) :=
  ptsClosed_orbitPts (closed_actOrbit (actRel_cosetRel O S H) [1] hfuel)

/-- **Covering.** Every element of `⟨S⟩` lies in the coset of some representative. -/
theorem exists_cosetPts_of_mem {S H : List (Perm (Fin n))} {fuel : ℕ}
    (hfuel : (actOrbit (cosetRel O H) S [1] fuel).length ≤ fuel) {x : Perm (Fin n)}
    (hx : x ∈ closureList S) :
    ∃ j : Fin (cosetPts O S H fuel).length, x⁻¹ * (cosetPts O S H fuel)[j] ∈ closureList H := by
  obtain ⟨i, hi⟩ := exists_cosetPts_mem O S H fuel
  obtain ⟨j, hj⟩ := exists_rel_of_closed (actRel_cosetRel O S H) (ptsClosed_cosetPts hfuel) x hx i
  refine ⟨j, ?_⟩
  rw [cosetRel_eq_true_iff, smul_eq_mul] at hj
  have e : x⁻¹ * (cosetPts O S H fuel)[j] = (cosetPts O S H fuel)[i] *
      ((x * (cosetPts O S H fuel)[i])⁻¹ * (cosetPts O S H fuel)[j]) := by group
  rw [e]
  exact Subgroup.mul_mem _ hi hj

/-- The induced action on a closed enumeration is a homomorphism on `⟨S⟩`. -/
theorem isHomOn_cosetPts {S H : List (Perm (Fin n))} {fuel : ℕ}
    (hfuel : (actOrbit (cosetRel O H) S [1] fuel).length ≤ fuel) :
    IsHomOn (closureList S) (inducedPerm (cosetRel O H) (cosetPts O S H fuel)) :=
  isHomOn_inducedPerm (actRel_cosetRel O S H) (ptsIneq_cosetPts O S H fuel)
    (ptsClosed_cosetPts hfuel)

/-- **Kernel of the coset action**: the core of `⟨H⟩` in `⟨S⟩`. -/
theorem inducedPerm_eq_one_iff {S H : List (Perm (Fin n))} {fuel : ℕ}
    (hfuel : (actOrbit (cosetRel O H) S [1] fuel).length ≤ fuel) {g : Perm (Fin n)}
    (hg : g ∈ closureList S) :
    inducedPerm (cosetRel O H) (cosetPts O S H fuel) g = 1 ↔
      g ∈ coreIn (closureList S) (closureList H) := by
  have hr := actRel_cosetRel O S H
  have hp := ptsIneq_cosetPts O S H fuel
  have hc := ptsClosed_cosetPts hfuel
  constructor
  · intro h1
    refine ⟨hg, fun x hx => ?_⟩
    obtain ⟨j, hj⟩ := exists_cosetPts_of_mem hfuel hx
    have hfix := (rel_inducedPerm_iff hr hp hc hg j j).2 (by rw [h1]; rfl)
    rw [cosetRel_eq_true_iff, smul_eq_mul] at hfix
    set z := (cosetPts O S H fuel)[j]
    have e : x⁻¹ * g * x = (x⁻¹ * z) * ((g * z)⁻¹ * z)⁻¹ * (x⁻¹ * z)⁻¹ := by group
    rw [e]
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _ hj (Subgroup.inv_mem _ hfix))
      (Subgroup.inv_mem _ hj)
  · intro h1
    refine Equiv.ext fun i => ?_
    refine (rel_inducedPerm_iff hr hp hc hg i i).1 ?_
    rw [cosetRel_eq_true_iff, smul_eq_mul]
    have hz : (cosetPts O S H fuel)[i] ∈ closureList S :=
      mem_of_mem_cosetPts O (List.getElem_mem _)
    have := Subgroup.inv_mem _ (h1.2 _ hz)
    have e : ((cosetPts O S H fuel)[i]⁻¹ * g * (cosetPts O S H fuel)[i])⁻¹ =
        (g * (cosetPts O S H fuel)[i])⁻¹ * (cosetPts O S H fuel)[i] := by group
    rwa [e] at this

/-- **Stabilizer of the representative of `⟨H⟩`**: `⟨H⟩ ⊓ ⟨S⟩`. -/
theorem inducedPerm_apply_eq_self_iff {S H : List (Perm (Fin n))} {fuel : ℕ}
    (hfuel : (actOrbit (cosetRel O H) S [1] fuel).length ≤ fuel) {g : Perm (Fin n)}
    (hg : g ∈ closureList S) {i : Fin (cosetPts O S H fuel).length}
    (hi : (cosetPts O S H fuel)[i] ∈ closureList H) :
    inducedPerm (cosetRel O H) (cosetPts O S H fuel) g i = i ↔ g ∈ closureList H := by
  rw [← rel_inducedPerm_iff (actRel_cosetRel O S H) (ptsIneq_cosetPts O S H fuel)
    (ptsClosed_cosetPts hfuel) hg, cosetRel_eq_true_iff, smul_eq_mul]
  set z := (cosetPts O S H fuel)[i]
  constructor
  · intro h
    have e : g = z * ((g * z)⁻¹ * z)⁻¹ * z⁻¹ := by group
    rw [e]
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _ hi (Subgroup.inv_mem _ h)) (Subgroup.inv_mem _ hi)
  · intro h
    have e : (g * z)⁻¹ * z = z⁻¹ * g⁻¹ * z := by group
    rw [e]
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.inv_mem _ hi) (Subgroup.inv_mem _ h)) hi

/-- A proper subgroup has at least two cosets. -/
theorem two_le_length_cosetPts {S H : List (Perm (Fin n))} {fuel : ℕ}
    (hfuel : (actOrbit (cosetRel O H) S [1] fuel).length ≤ fuel)
    (hSH : ¬closureList S ≤ closureList H) : 2 ≤ (cosetPts O S H fuel).length := by
  obtain ⟨i, hi⟩ := exists_cosetPts_mem O S H fuel
  obtain ⟨g, hgS, hgH⟩ := Set.not_subset.1 hSH
  obtain ⟨j, hj⟩ := exists_cosetPts_of_mem hfuel hgS
  have hne : i.val ≠ j.val := by
    intro hij
    have hij' : i = j := Fin.ext hij
    subst hij'
    apply hgH
    have e : g = (cosetPts O S H fuel)[i] * (g⁻¹ * (cosetPts O S H fuel)[i])⁻¹ := by group
    rw [e]
    exact Subgroup.mul_mem _ hi (Subgroup.inv_mem _ hj)
  have := i.2
  have := j.2
  omega

/-- The number of representatives is at most the relative index. -/
theorem length_cosetPts_le_relIndex (S H : List (Perm (Fin n))) (fuel : ℕ) :
    (cosetPts O S H fuel).length ≤ (closureList H).relIndex (closureList S) := by
  unfold cosetPts
  rw [length_orbitPts]
  exact length_cosetPts_le O S H fuel

end CosetEnum

/-! ### Injective counting -/

/-- **Counting by an injection into `Fin N`**: a list whose entries are pairwise unrelated, mapped
by `f` so that equal images force relatedness, has at most `N` entries. -/
theorem length_le_of_pairwise {β : Type*} {N : ℕ} {L : List β} {R : β → β → Prop} (f : β → Fin N)
    (hf : ∀ x ∈ L, ∀ y ∈ L, f x = f y → R x y) (hL : L.Pairwise fun x y => ¬R x y) :
    L.length ≤ N := by
  have hnd : (L.map f).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    exact hL.imp_of_mem fun hx hy hxy hfe => hxy (hf _ hx _ hy hfe)
  have := hnd.length_le_card
  rwa [List.length_map, Fintype.card_fin] at this

/-! ### The coset trick -/

section CosetTrick

variable (O : MembershipOracle) {N : ℕ}

/-- The first `j` points `0, …, j - 1` of `Fin N`. -/
def firstPts (N j : ℕ) : List (Fin N) :=
  (List.finRange N).filter fun β => decide (β.val < j)

/-- Membership in `firstPts`. -/
theorem mem_firstPts {j : ℕ} {β : Fin N} : β ∈ firstPts N j ↔ β.val < j := by
  simp [firstPts]

/-- Generators of `G_(j+1) K`: the pointwise stabilizer of `0, …, j` in `G = ⟨gG⟩`, and `gK`. -/
def ctGens (gG gK : List (Perm (Fin N))) (j : ℕ) : List (Perm (Fin N)) :=
  (PermGroup.pstab O gG (firstPts N (j + 1))).map Prod.fst ++ gK

/-- The least `j < N` with `G ⊄ G_(j+1) K` (Luk87 §6), by `N` inclusion tests. -/
def ctIdx? (gG gK : List (Perm (Fin N))) : Option ℕ :=
  (List.range N).find? fun j => !subB O gG (ctGens O gG gK j)

/-- **The subgroup of the coset trick**, `G_(j+1) K` for the least such `j` (`gK` if there is none,
which happens only on invalid inputs). -/
def ctSub (gG gK : List (Perm (Fin N))) : List (Perm (Fin N)) :=
  match ctIdx? O gG gK with
  | some j => ctGens O gG gK j
  | none => gK

/-- The subgroup generated by `ctGens`. -/
theorem closure_ctGens (gG gK : List (Perm (Fin N))) (j : ℕ) :
    closureList (ctGens O gG gK j) = (closureList gG ⊓
      ⨅ β ∈ firstPts N (j + 1), MulAction.stabilizer (Perm (Fin N)) β) ⊔ closureList gK := by
  rw [ctGens, closureList_append_sup, closureList, PermGroup.closure_pstab]

variable {O}

/-- On valid inputs the least index exists. -/
theorem exists_ctIdx?_eq_some {gG gK : List (Perm (Fin N))} (hlt : closureList gK < closureList gG) :
    ∃ j, ctIdx? O gG gK = some j := by
  obtain ⟨g, hgG, hgK⟩ := Set.not_subset.1 (not_le_of_gt hlt)
  have hN : N ≠ 0 := by
    rintro rfl
    exact hgK (by rw [Subsingleton.elim g 1]; exact Subgroup.one_mem _)
  have hsome : (ctIdx? O gG gK).isSome := by
    unfold ctIdx?
    rw [List.find?_isSome]
    refine ⟨N - 1, List.mem_range.2 (by omega), ?_⟩
    rw [Bool.not_eq_true', ← Bool.not_eq_true, subB_iff_closureList, closure_ctGens]
    intro hle
    apply hgK
    have hbot : closureList gG ⊓ ⨅ β ∈ firstPts N (N - 1 + 1),
        MulAction.stabilizer (Perm (Fin N)) β = ⊥ := by
      rw [eq_bot_iff]
      intro x hx
      rw [Subgroup.mem_inf, PermGroup.mem_iInf_stabilizer] at hx
      rw [Subgroup.mem_bot]
      ext δ
      rw [hx.2 δ (mem_firstPts.2 (by omega)), Perm.one_apply]
    have := hle hgG
    rwa [hbot, bot_sup_eq] at this
  exact Option.isSome_iff_exists.1 hsome

/-- **Specification of the coset trick.** For `K ⊴ G` with `K < G`: `K ≤ H₀ ≤ G`, `G ⊄ H₀`, and
every list of pairwise `H₀`-inequivalent elements of `G` has at most `N` entries
(Luk87's `|Y| ≤ [G_(j) : G_(j+1)] ≤ |X|`). -/
theorem ctSub_spec {gG gK : List (Perm (Fin N))} (hK : NormalIn (closureList gK) (closureList gG))
    (hlt : closureList gK < closureList gG) :
    closureList gK ≤ closureList (ctSub O gG gK) ∧ closureList (ctSub O gG gK) ≤ closureList gG ∧
      ¬closureList gG ≤ closureList (ctSub O gG gK) ∧
      ∀ L : List (Perm (Fin N)), (∀ x ∈ L, x ∈ closureList gG) →
        L.Pairwise (fun x y => x⁻¹ * y ∉ closureList (ctSub O gG gK)) → L.length ≤ N := by
  obtain ⟨j, hj⟩ := exists_ctIdx?_eq_some (O := O) hlt
  have hsub : ctSub O gG gK = ctGens O gG gK j := by rw [ctSub, hj]
  have hj' := hj
  unfold ctIdx? at hj'
  rw [List.find?_range_eq_some] at hj'
  obtain ⟨hpj, hjN, hmin⟩ := hj'
  have hjN' : j < N := List.mem_range.1 hjN
  rw [hsub, closure_ctGens]
  refine ⟨le_sup_right, sup_le (inf_le_left.trans le_rfl) hK.1, ?_, ?_⟩
  · rw [Bool.not_eq_true', ← Bool.not_eq_true, subB_iff_closureList, closure_ctGens] at hpj
    exact hpj
  · intro L hLG hL
    set A := closureList gG ⊓ ⨅ β ∈ firstPts N j, MulAction.stabilizer (Perm (Fin N)) β with hA
    have hGA : closureList gG ≤ A ⊔ closureList gK := by
      rcases j with _ | j'
      · have h0 : firstPts N 0 = [] := by simp [firstPts]
        rw [hA, h0, PermGroup.inf_iInf_stabilizer_nil]
        exact le_sup_left
      · have := hmin j' (Nat.lt_succ_self j')
        rw [Bool.not_eq_true', Bool.not_eq_false', subB_iff_closureList, closure_ctGens] at this
        exact this
    have hdec : ∀ x ∈ L, ∃ a ∈ A, ∃ k ∈ closureList gK, x = a * k := fun x hx =>
      exists_mul_of_mem_sup (G := closureList gG) inf_le_left hK.2 (hGA (hLG x hx))
    classical
    let f : Perm (Fin N) → Fin N := fun x =>
      if hx : x ∈ L then (hdec x hx).choose ⟨j, hjN'⟩ else ⟨j, hjN'⟩
    refine length_le_of_pairwise f (fun x hx y hy hxy => ?_) hL
    obtain ⟨ha, k, hk, hxe⟩ := (hdec x hx).choose_spec
    obtain ⟨ha', k', hk', hye⟩ := (hdec y hy).choose_spec
    set a := (hdec x hx).choose
    set a' := (hdec y hy).choose
    have hfx : f x = a ⟨j, hjN'⟩ := by simp only [f, dite_eq_left hx]; rfl
    have hfy : f y = a' ⟨j, hjN'⟩ := by simp only [f, dite_eq_left hy]; rfl
    rw [hfx, hfy] at hxy
    have hb : a⁻¹ * a' ∈ closureList gG ⊓
        ⨅ β ∈ firstPts N (j + 1), MulAction.stabilizer (Perm (Fin N)) β := by
      have hA' := A.mul_mem (A.inv_mem ha) ha'
      rw [hA, Subgroup.mem_inf, PermGroup.mem_iInf_stabilizer] at hA'
      rw [Subgroup.mem_inf, PermGroup.mem_iInf_stabilizer]
      refine ⟨hA'.1, fun β hβ => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 (mem_firstPts.1 hβ) with hβj | hβj
      · exact hA'.2 β (mem_firstPts.2 hβj)
      · have hβ' : β = ⟨j, hjN'⟩ := Fin.ext hβj
        subst hβ'
        rw [Perm.mul_apply, ← hxy, ← Perm.mul_apply, inv_mul_cancel, Perm.one_apply]
    rw [hxe, hye]
    have e : (a * k)⁻¹ * (a' * k') = k⁻¹ * (a⁻¹ * a') * k' := by group
    rw [e]
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mem_sup_right (Subgroup.inv_mem _ hk))
      (Subgroup.mem_sup_left hb)) (Subgroup.mem_sup_right hk')

end CosetTrick

/-! ### Climbing to a maximal subgroup -/

section Climb

variable (O : MembershipOracle) {N : ℕ}

/-- One climbing step: add `y` unless the result contains `G = ⟨gG⟩`. -/
def climbStep (gG M : List (Perm (Fin N))) (y : Perm (Fin N)) : List (Perm (Fin N)) :=
  if subB O gG (y :: M) then M else y :: M

/-- **Climb**: one pass of `climbStep` over `ys`, starting from `H`. -/
def climb (gG H ys : List (Perm (Fin N))) : List (Perm (Fin N)) :=
  ys.foldl (climbStep O gG) H

variable {O}

theorem le_closure_climbStep (gG M : List (Perm (Fin N))) (y : Perm (Fin N)) :
    closureList M ≤ closureList (climbStep O gG M y) := by
  unfold climbStep
  split_ifs
  · exact le_rfl
  · exact PermGroup.closure_list_mono fun z hz => List.mem_cons_of_mem _ hz

/-- The climb only grows. -/
theorem le_closure_climb (gG : List (Perm (Fin N))) :
    ∀ (ys H : List (Perm (Fin N))), closureList H ≤ closureList (climb O gG H ys)
  | [], _ => le_rfl
  | y :: ys, H => (le_closure_climbStep gG H y).trans (le_closure_climb gG ys _)

/-- The climb stays proper. -/
theorem not_le_closure_climb (gG : List (Perm (Fin N))) :
    ∀ (ys H : List (Perm (Fin N))), ¬closureList gG ≤ closureList H →
      ¬closureList gG ≤ closureList (climb O gG H ys)
  | [], _, h => h
  | y :: ys, H, h => by
    refine not_le_closure_climb gG ys _ ?_
    unfold climbStep
    split_ifs with hs
    · exact h
    · exact fun hle => hs ((subB_iff O gG _).2 hle)

/-- The climb stays inside `G`. -/
theorem closure_climb_le (gG : List (Perm (Fin N))) :
    ∀ (ys H : List (Perm (Fin N))), (∀ y ∈ ys, y ∈ closureList gG) →
      closureList H ≤ closureList gG → closureList (climb O gG H ys) ≤ closureList gG
  | [], _, _, h => h
  | y :: ys, H, hys, h => by
    refine closure_climb_le gG ys _ (fun z hz => hys z (List.mem_cons_of_mem _ hz)) ?_
    unfold climbStep
    split_ifs
    · exact h
    · rw [closureList, Subgroup.closure_le]
      intro z hz
      rcases List.mem_cons.1 hz with rfl | hz
      · exact hys z List.mem_cons_self
      · exact h (Subgroup.subset_closure hz)

/-- **Every reached element was added**: if `L` contains the result and not `G`, every `y ∈ ys`
lying in `L` lies in the result. -/
theorem mem_closure_climb (gG : List (Perm (Fin N))) :
    ∀ (ys H : List (Perm (Fin N))) (L : Subgroup (Perm (Fin N))),
      closureList (climb O gG H ys) ≤ L → ¬closureList gG ≤ L →
      ∀ y ∈ ys, y ∈ L → y ∈ closureList (climb O gG H ys)
  | [], _, _, _, _, _, hy, _ => absurd hy List.not_mem_nil
  | y :: ys, H, L, hle, hGL, z, hz, hzL => by
    have hstep := le_closure_climb (O := O) gG ys (climbStep O gG H y)
    change closureList (climb O gG (climbStep O gG H y) ys) ≤ L at hle
    rcases List.mem_cons.1 hz with rfl | hz
    · change z ∈ closureList (climb O gG (climbStep O gG H z) ys)
      by_cases hs : subB O gG (z :: H) = true
      · exfalso
        apply hGL
        refine ((subB_iff O gG _).1 hs).trans ?_
        rw [Subgroup.closure_le]
        intro w hw
        rcases List.mem_cons.1 hw with rfl | hw
        · exact hzL
        · refine hle (hstep ?_)
          unfold climbStep
          rw [ite_eq_left hs]
          exact Subgroup.subset_closure hw
      · refine hstep ?_
        unfold climbStep
        rw [ite_eq_right hs]
        exact Subgroup.subset_closure List.mem_cons_self
    · exact mem_closure_climb gG ys _ L hle hGL z hz hzL

end Climb

/-! ### A maximal subgroup containing `K` -/

section MaxSub

variable (O : MembershipOracle) {N : ℕ}

/-- **The maximal subgroup**: the climb from `H₀ = ctSub O gG gK` over its coset representatives
(fuel `N`). -/
def maxSub (gG gK : List (Perm (Fin N))) : List (Perm (Fin N)) :=
  climb O gG (ctSub O gG gK) (cosetPts O gG (ctSub O gG gK) N)

/-- **The primitive action's points**: coset representatives of `maxSub O gG gK` (fuel `N`). -/
def maxPts (gG gK : List (Perm (Fin N))) : List (Perm (Fin N)) :=
  cosetPts O gG (maxSub O gG gK) N

variable {O}

/-- Coset enumerations of subgroups containing `H₀` within `G` are closed with fuel `N`. -/
theorem length_actOrbit_le_of_ctSub {gG gK H : List (Perm (Fin N))}
    (hK : NormalIn (closureList gK) (closureList gG)) (hlt : closureList gK < closureList gG)
    (hH : closureList (ctSub O gG gK) ≤ closureList H) :
    (actOrbit (cosetRel O H) gG [1] N).length ≤ N := by
  have hlen := (ctSub_spec (O := O) hK hlt).2.2.2 (cosetPts O gG H N)
    (fun x hx => mem_of_mem_cosetPts O hx)
    ((pairwise_cosetPts O gG H N).imp fun h h' => h (hH h'))
  unfold cosetPts at hlen
  rwa [length_orbitPts] at hlen

/-- **Specification of `maxSub`.** For `K ⊴ G` with `K < G`, `M = ⟨maxSub O gG gK⟩` satisfies
`K ≤ M ≤ G`, `G ⊄ M`, `G ⊓ L ≤ M` for every `L ≥ M` with `G ⊄ L` (maximality), and its coset
enumeration with fuel `N` is closed. -/
theorem maxSub_spec {gG gK : List (Perm (Fin N))} (hK : NormalIn (closureList gK) (closureList gG))
    (hlt : closureList gK < closureList gG) :
    closureList gK ≤ closureList (maxSub O gG gK) ∧ closureList (maxSub O gG gK) ≤ closureList gG ∧
      ¬closureList gG ≤ closureList (maxSub O gG gK) ∧
      (∀ L : Subgroup (Perm (Fin N)), closureList (maxSub O gG gK) ≤ L →
        ¬closureList gG ≤ L → closureList gG ⊓ L ≤ closureList (maxSub O gG gK)) ∧
      (actOrbit (cosetRel O (maxSub O gG gK)) gG [1] N).length ≤ N := by
  obtain ⟨h1, h2, h3, -⟩ := ctSub_spec (O := O) hK hlt
  have hH₀ := le_closure_climb (O := O) gG (cosetPts O gG (ctSub O gG gK) N) (ctSub O gG gK)
  have hfuel₀ := length_actOrbit_le_of_ctSub (O := O) hK hlt (le_refl _)
  refine ⟨h1.trans hH₀, closure_climb_le gG _ _ (fun y hy => mem_of_mem_cosetPts O hy) h2,
    not_le_closure_climb gG _ _ h3, fun L hle hGL x hx => ?_,
    length_actOrbit_le_of_ctSub hK hlt hH₀⟩
  rw [Subgroup.mem_inf] at hx
  obtain ⟨j, hj⟩ := exists_cosetPts_of_mem hfuel₀ hx.1
  set y := (cosetPts O gG (ctSub O gG gK) N)[j]
  have hyM : x⁻¹ * y ∈ closureList (maxSub O gG gK) := hH₀ hj
  have hyL : y ∈ L := by
    have e : y = x * (x⁻¹ * y) := by group
    rw [e]
    exact L.mul_mem hx.2 (hle hyM)
  have hy := mem_closure_climb (O := O) gG _ _ L hle hGL y (List.getElem_mem _) hyL
  have e : x = y * (x⁻¹ * y)⁻¹ := by group
  rw [e]
  exact Subgroup.mul_mem _ hy (Subgroup.inv_mem _ hyM)

end MaxSub

end ShortestVectorLIP.Algorithm.KL90
