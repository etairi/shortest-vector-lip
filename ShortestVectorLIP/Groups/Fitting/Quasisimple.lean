import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.GroupTheory.IsPerfect
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.Group
import ShortestVectorLIP.Groups.Fitting.Defs

/-!
# Perfect and quasisimple groups

Classification-free facts on perfect and quasisimple groups for milestone M10 (work package A of
`docs/notes/M10-study.md`, §§5–6). `IsQuasisimple` is defined in
`ShortestVectorLIP.Groups.Fitting.Defs`: `L` is perfect and `L ⧸ Z(L)` is simple.

## Main results

* `commutator_sup_left_of_le_center`, `commutator_sup_right_of_le_center`: adjoining central
  elements does not change a commutator subgroup, `⁅H ⊔ Z, K⁆ = ⁅H, K⁆` for `Z ≤ Z(G)`.
* `eq_of_inv_mul_mem_center`: two homomorphisms from a perfect group that agree modulo the center
  of the target are equal.
* `mulAutQuotientCenter`: the homomorphism `Aut(L) → Aut(L ⧸ Z(L))`, and
  `mulAutQuotientCenter_injective`: **it is injective when `L` is perfect** (item 3 of work
  package A); `mulAut_eq_one_of_mk_eq` is the underlying statement and `natCard_mulAut_le` the
  cardinality bound `|Aut L| ≤ |Aut (L ⧸ Z(L))|`.
* Nonabelian simple groups: `isPerfect_of_isSimpleGroup`, `center_eq_bot_of_isSimpleGroup`,
  `isQuasisimple_of_isSimpleGroup`.
* Quasisimple groups: `IsQuasisimple.nontrivial`, `IsQuasisimple.not_commute_quotient` (the
  central quotient is nonabelian), `isQuasisimple_iff` (the form of `CFSG.IsQuasisimple`),
  `IsQuasisimple.of_mulEquiv`, `IsQuasisimple.center_quotient_eq_bot` (Grün's lemma), and
  `IsQuasisimple.le_center_or_eq_top` (a normal subgroup is central or everything).
-/

namespace ShortestVectorLIP

open Subgroup

open scoped commutatorElement

section Commutators

variable {G : Type*} [Group G]

/-- A central element does not change commutators: `⁅h z, b⁆ = ⁅h, b⁆` for `z ∈ Z(G)`. -/
theorem commutatorElement_mul_central {h z b : G} (hz : z ∈ center G) : ⁅h * z, b⁆ = ⁅h, b⁆ := by
  have hzc : b * z = z * b := mem_center_iff.1 hz b
  rw [commutatorElement_def, commutatorElement_def]
  calc h * z * b * (h * z)⁻¹ * b⁻¹ = h * (z * b) * z⁻¹ * h⁻¹ * b⁻¹ := by group
    _ = h * (b * z) * z⁻¹ * h⁻¹ * b⁻¹ := by rw [hzc]
    _ = h * b * h⁻¹ * b⁻¹ := by group

/-- **Adjoining central elements does not change a commutator subgroup**: `⁅H ⊔ Z, K⁆ = ⁅H, K⁆`
for `Z ≤ Z(G)`. -/
theorem commutator_sup_left_of_le_center {Z : Subgroup G} (hZ : Z ≤ center G)
    (H K : Subgroup G) : ⁅H ⊔ Z, K⁆ = ⁅H, K⁆ := by
  refine le_antisymm ?_ (commutator_mono le_sup_left le_rfl)
  have : Z.Normal := normal_of_le_center hZ
  rw [commutator_le]
  intro a ha b hb
  obtain ⟨h, hh, z, hz, rfl⟩ := mem_sup_of_normal_right.1 ha
  rw [commutatorElement_mul_central (hZ hz)]
  exact commutator_mem_commutator hh hb

/-- **Adjoining central elements does not change a commutator subgroup**: `⁅H, K ⊔ Z⁆ = ⁅H, K⁆`
for `Z ≤ Z(G)`. -/
theorem commutator_sup_right_of_le_center {Z : Subgroup G} (hZ : Z ≤ center G)
    (H K : Subgroup G) : ⁅H, K ⊔ Z⁆ = ⁅H, K⁆ := by
  rw [commutator_comm, commutator_sup_left_of_le_center hZ, commutator_comm]

/-- A subgroup contained in the center commutes with every subgroup: `⁅C, K⁆ = ⊥`. -/
theorem commutator_eq_bot_of_le_center {C : Subgroup G} (hC : C ≤ center G) (K : Subgroup G) :
    ⁅C, K⁆ = ⊥ :=
  commutator_eq_bot_iff_le_centralizer.2 (hC.trans (center_le_centralizer _))

end Commutators

section Perfect

variable {L H : Type*} [Group L] [Group H]

/-- **Homomorphisms from a perfect group that agree modulo the center are equal.** If
`φ(x)⁻¹ ψ(x)` is central for every `x`, then `x ↦ φ(x)⁻¹ ψ(x)` is a homomorphism into the abelian
group `Z(H)`, so it is trivial on `⁅L, L⁆ = L`. -/
theorem eq_of_inv_mul_mem_center [Group.IsPerfect L] {φ ψ : L →* H}
    (h : ∀ x, (φ x)⁻¹ * ψ x ∈ center H) : φ = ψ := by
  let δ : L →* center H :=
    { toFun := fun x => ⟨(φ x)⁻¹ * ψ x, h x⟩
      map_one' := by
        apply Subtype.ext
        simp
      map_mul' := fun x y => by
        apply Subtype.ext
        change (φ (x * y))⁻¹ * ψ (x * y) = (φ x)⁻¹ * ψ x * ((φ y)⁻¹ * ψ y)
        have hc : (φ y)⁻¹ * ((φ x)⁻¹ * ψ x) = (φ x)⁻¹ * ψ x * (φ y)⁻¹ :=
          mem_center_iff.1 (h x) _
        calc (φ (x * y))⁻¹ * ψ (x * y) = (φ y)⁻¹ * ((φ x)⁻¹ * ψ x) * ψ y := by
              rw [map_mul, map_mul, mul_inv_rev]
              simp only [mul_assoc]
          _ = (φ x)⁻¹ * ψ x * ((φ y)⁻¹ * ψ y) := by
              rw [hc]
              simp only [mul_assoc] }
  have hker : commutator L ≤ δ.ker := Group.Abelianization.commutator_le_ker δ
  rw [Group.IsPerfect.commutator_eq_top] at hker
  ext x
  have hx : δ x = 1 := hker (mem_top x)
  have hx' : (φ x)⁻¹ * ψ x = 1 := congrArg Subtype.val hx
  exact inv_mul_eq_one.1 hx'

/-- **An automorphism of a perfect group that induces the identity on `L ⧸ Z(L)` is the
identity.** -/
theorem mulAut_eq_one_of_mk_eq [Group.IsPerfect L] (α : MulAut L)
    (h : ∀ x : L, ((α x : L) : L ⧸ center L) = (x : L ⧸ center L)) : α = 1 := by
  have hφ : MonoidHom.id L = α.toMonoidHom :=
    eq_of_inv_mul_mem_center fun x => QuotientGroup.eq.1 (h x).symm
  ext x
  rw [MulAut.one_apply]
  exact (DFunLike.congr_fun hφ x).symm

/-- The automorphism of `L ⧸ Z(L)` induced by an automorphism of `L` (the center is
characteristic), as a homomorphism `Aut(L) → Aut(L ⧸ Z(L))`. -/
def mulAutQuotientCenter (L : Type*) [Group L] : MulAut L →* MulAut (L ⧸ center L) where
  toFun α := QuotientGroup.congr (center L) (center L) α (map_center_eq α)
  map_one' := by
    ext x
    induction x using QuotientGroup.induction_on with
    | H x => rfl
  map_mul' α β := by
    ext x
    induction x using QuotientGroup.induction_on with
    | H x => rfl

/-- The automorphism induced on `L ⧸ Z(L)` maps the class of `x` to the class of `α x`. -/
theorem mulAutQuotientCenter_mk (α : MulAut L) (x : L) :
    mulAutQuotientCenter L α (x : L ⧸ center L) = ((α x : L) : L ⧸ center L) :=
  rfl

/-- **`Aut(L) → Aut(L ⧸ Z(L))` is injective for a perfect group `L`.** -/
theorem mulAutQuotientCenter_injective [Group.IsPerfect L] :
    Function.Injective (mulAutQuotientCenter L) := by
  rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
  intro α hα
  rw [MonoidHom.mem_ker] at hα
  rw [mem_bot]
  refine mulAut_eq_one_of_mk_eq α fun x => ?_
  rw [← mulAutQuotientCenter_mk, hα, MulAut.one_apply]

/-- For a finite perfect group, `|Aut L| ≤ |Aut (L ⧸ Z(L))|`. -/
theorem natCard_mulAut_le [Finite L] [Group.IsPerfect L] :
    Nat.card (MulAut L) ≤ Nat.card (MulAut (L ⧸ center L)) :=
  Nat.card_le_card_of_injective _ mulAutQuotientCenter_injective

end Perfect

section Simple

variable {X : Type*} [Group X]

/-- **A nonabelian simple group is perfect.** -/
theorem isPerfect_of_isSimpleGroup [IsSimpleGroup X] (hX : ∃ a b : X, a * b ≠ b * a) :
    Group.IsPerfect X := by
  rw [Group.isPerfect_def]
  have : (commutator X).Normal := by
    rw [_root_.commutator_def]
    infer_instance
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (commutator X) with h | h
  · exfalso
    obtain ⟨a, b, hab⟩ := hX
    apply hab
    have hmem : ⁅a, b⁆ ∈ commutator X := by
      rw [_root_.commutator_def]
      exact commutator_mem_commutator (mem_top a) (mem_top b)
    rw [h, mem_bot, commutatorElement_eq_one_iff_mul_comm] at hmem
    exact hmem
  · exact h

/-- **The center of a nonabelian simple group is trivial.** -/
theorem center_eq_bot_of_isSimpleGroup [IsSimpleGroup X] (hX : ∃ a b : X, a * b ≠ b * a) :
    center X = ⊥ := by
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (center X) with h | h
  · exact h
  · exfalso
    obtain ⟨a, b, hab⟩ := hX
    have hb : b ∈ center X := h ▸ mem_top b
    exact hab (mem_center_iff.1 hb a)

/-- **A nonabelian simple group is quasisimple.** -/
theorem isQuasisimple_of_isSimpleGroup [IsSimpleGroup X] (hX : ∃ a b : X, a * b ≠ b * a) :
    IsQuasisimple X := by
  refine ⟨isPerfect_of_isSimpleGroup hX, ?_⟩
  exact ((QuotientGroup.quotientMulEquivOfEq (center_eq_bot_of_isSimpleGroup hX)).trans
    QuotientGroup.quotientBot).isSimpleGroup

end Simple

section Quasisimple

variable {L : Type*} [Group L]

/-- A quasisimple group is nontrivial. -/
theorem IsQuasisimple.nontrivial (h : IsQuasisimple L) : Nontrivial L := by
  obtain ⟨a, b, hab⟩ := h.isSimpleGroup.toNontrivial.exists_pair_ne
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective a
  obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective b
  exact ⟨⟨x, y, fun hxy => hab (by rw [hxy])⟩⟩

/-- **The central quotient of a quasisimple group is nonabelian.** -/
theorem IsQuasisimple.not_commute_quotient (h : IsQuasisimple L) :
    ∃ a b : L ⧸ center L, a * b ≠ b * a := by
  have := h.isPerfect
  have := h.isSimpleGroup
  by_contra hc
  have hcomm : ∀ a b : L ⧸ center L, a * b = b * a := fun a b => by
    by_contra hab
    exact hc ⟨a, b, hab⟩
  have : IsMulCommutative (L ⧸ center L) := isMulCommutative_iff.2 hcomm
  exact Group.IsPerfect.not_isMulCommutative (L ⧸ center L) this

/-- **The CFSG library's form of the definition** (`CFSG.IsQuasisimple`: perfect, simple modulo
the center, and nonabelian modulo the center). -/
theorem isQuasisimple_iff :
    IsQuasisimple L ↔ Group.IsPerfect L ∧ IsSimpleGroup (L ⧸ center L) ∧
      ∃ a b : L ⧸ center L, a * b ≠ b * a :=
  ⟨fun h => ⟨h.isPerfect, h.isSimpleGroup, h.not_commute_quotient⟩, fun h => ⟨h.1, h.2.1⟩⟩

/-- An isomorphism of groups induces an isomorphism of their central quotients. -/
def quotientCenterCongr {L' : Type*} [Group L'] (e : L ≃* L') :
    L ⧸ center L ≃* L' ⧸ center L' :=
  QuotientGroup.congr (center L) (center L') e (map_center_eq e)

/-- **Quasisimplicity is invariant under isomorphism.** -/
theorem IsQuasisimple.of_mulEquiv {L' : Type*} [Group L'] (e : L ≃* L') (h : IsQuasisimple L) :
    IsQuasisimple L' := by
  have := h.isPerfect
  have := h.isSimpleGroup
  exact ⟨Group.IsPerfect.ofSurjective (f := (e : L →* L')) e.surjective,
    (quotientCenterCongr e).symm.isSimpleGroup⟩

/-- **Grün's lemma** for quasisimple groups: `Z(L ⧸ Z(L)) = 1`. -/
theorem IsQuasisimple.center_quotient_eq_bot (h : IsQuasisimple L) :
    center (L ⧸ center L) = ⊥ := by
  have := h.isPerfect
  exact Group.IsPerfect.center_quotient_center_eq_bot L

/-- **A normal subgroup of a quasisimple group is central or the whole group.** If `N ≰ Z(L)`,
then `N Z(L) = L` by simplicity of `L ⧸ Z(L)`, so `L = ⁅L, L⁆ = ⁅N Z(L), N Z(L)⁆ = ⁅N, N⁆ ≤ N`. -/
theorem IsQuasisimple.le_center_or_eq_top (h : IsQuasisimple L) (N : Subgroup L) [N.Normal] :
    N ≤ center L ∨ N = ⊤ := by
  have := h.isPerfect
  have := h.isSimpleGroup
  have : (N.map (QuotientGroup.mk' (center L))).Normal :=
    Subgroup.Normal.map inferInstance _ (QuotientGroup.mk'_surjective _)
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (N.map (QuotientGroup.mk' (center L)))
    with h1 | h1
  · left
    rw [Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk'] at h1
    exact h1
  · right
    have hsup : N ⊔ center L = ⊤ := by
      have := comap_map_eq (QuotientGroup.mk' (center L)) N
      rw [h1, comap_top, QuotientGroup.ker_mk'] at this
      exact this.symm
    have htop : (⊤ : Subgroup L) = ⁅(⊤ : Subgroup L), ⊤⁆ := by
      rw [← _root_.commutator_def, Group.IsPerfect.commutator_eq_top]
    apply eq_top_iff.2
    calc (⊤ : Subgroup L) = ⁅(⊤ : Subgroup L), ⊤⁆ := htop
      _ = ⁅N ⊔ center L, N ⊔ center L⁆ := by rw [hsup]
      _ = ⁅N, N⁆ := by
          rw [commutator_sup_left_of_le_center le_rfl,
            commutator_sup_right_of_le_center le_rfl]
      _ ≤ N := commutator_le_self N

end Quasisimple

end ShortestVectorLIP
