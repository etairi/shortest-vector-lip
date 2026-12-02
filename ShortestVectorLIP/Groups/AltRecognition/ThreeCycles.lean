import Mathlib.Data.Set.Card
import Mathlib.GroupTheory.GroupAction.Jordan
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.SpecificGroups.Alternating

/-!
# Sets on which a permutation group contains every 3-cycle

This module provides the Jordan step of the alternating-group recognition used to implement
[LST26, Thm. 2.11] for alternating quotients (Kantor, *Polynomial-time algorithms for finding
elements of prime order and Sylow subgroups*, J. Algorithms 6 (1985), §§6–7, [Kan85b]).

For `G ≤ Sym(β)` and `T ⊆ β`, `ThreeCycleClosed G T` says that `G` contains every 3-cycle
supported in `T`.

## Main results

* `ThreeCycleClosed.union`: if `G` contains all 3-cycles supported in `A` and all supported in
  `B`, where `|A|, |B| ≥ 3` and `A ∩ B ≠ ∅`, then `G` contains all 3-cycles supported in `A ∪ B`.
* `ThreeCycleClosed.mem_of_fix`: then `G` contains every even permutation supported in `T`
  (in particular `ThreeCycleClosed.mem_of_apply_eq`: if `T = β ∖ {i}`, the stabilizer of `i` in
  `Alt(β)` lies in `G`).

## Proof of `ThreeCycleClosed.union`

On the subtype `U = A ∪ B` let `G' ≤ Sym(U)` be the preimage of `G` under `ofSubtype`. Moving
points by 3-cycles inside `A` or `B` shows that `G'` is transitive
(`isPreprimitive_of_threeCycleClosed_cover`); a block `Δ` containing two points `a ≠ b` with
`a ∈ A` contains `A` (`ThreeCycleClosed.subset_of_isBlock`: the 3-cycle `(a b c)` maps `a` into
`Δ`, so it fixes `Δ` and maps `b` to `c ∈ Δ`; if `b ∉ A` a 3-cycle `(a c d)` in `A` fixes `b`),
then contains `B` (through a point of `A ∩ B` and another point of `A`), so `Δ = U`. Hence `G'`
is primitive and contains a 3-cycle, and Jordan's theorem
(`Equiv.Perm.alternatingGroup_le_of_isPreprimitive_of_isThreeCycle_mem`) gives `Alt(U) ≤ G'`.
-/

namespace ShortestVectorLIP

namespace AltRecognition

open Equiv Equiv.Perm MulAction

open scoped Pointwise

section Cyc3

variable {β : Type*} [DecidableEq β]

/-- The 3-cycle `a ↦ b ↦ c ↦ a` (for distinct `a, b, c`). -/
def cyc3 (a b c : β) : Perm β := swap a c * swap a b

theorem cyc3_apply_left {a b c : β} (hab : a ≠ b) (hbc : b ≠ c) : cyc3 a b c a = b := by
  rw [cyc3, Perm.mul_apply, swap_apply_left, swap_apply_of_ne_of_ne (Ne.symm hab) hbc]

theorem cyc3_apply_mid (a b c : β) : cyc3 a b c b = c := by
  rw [cyc3, Perm.mul_apply, swap_apply_right, swap_apply_left]

theorem cyc3_apply_of_ne {a b c x : β} (hxa : x ≠ a) (hxb : x ≠ b) (hxc : x ≠ c) :
    cyc3 a b c x = x := by
  rw [cyc3, Perm.mul_apply, swap_apply_of_ne_of_ne hxa hxb, swap_apply_of_ne_of_ne hxa hxc]

theorem isThreeCycle_cyc3 [Fintype β] {a b c : β} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (cyc3 a b c).IsThreeCycle :=
  isThreeCycle_swap_mul_swap_same hac hab (Ne.symm hbc)

end Cyc3

/-- A set with at least three elements has an element different from two given points. -/
theorem exists_mem_ne_ne_of_three_le_ncard {β : Type*} [Finite β] {T : Set β}
    (hT : 3 ≤ T.ncard) (a c : β) : ∃ d ∈ T, d ≠ a ∧ d ≠ c := by
  have h2 : ({a, c} : Set β).ncard < T.ncard := by
    have := Set.ncard_insert_le a ({c} : Set β)
    rw [Set.ncard_singleton] at this
    omega
  obtain ⟨d, hd, hdn⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard h2
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hdn
  exact ⟨d, hd, hdn.1, hdn.2⟩

variable {β : Type*} [Fintype β] [DecidableEq β]

/-- `G` contains every 3-cycle that fixes all points outside `T`. -/
def ThreeCycleClosed (G : Subgroup (Perm β)) (T : Set β) : Prop :=
  ∀ c : Perm β, c.IsThreeCycle → (∀ x, x ∉ T → c x = x) → c ∈ G

namespace ThreeCycleClosed

variable {G : Subgroup (Perm β)} {T : Set β}

/-- 3-cycle closedness is inherited by overgroups. -/
theorem mono (h : ThreeCycleClosed G T) {G' : Subgroup (Perm β)} (hle : G ≤ G') :
    ThreeCycleClosed G' T :=
  fun c hc hfix => hle (h c hc hfix)

/-- The 3-cycle `(a b c)` on points of a 3-cycle closed set lies in the group. -/
theorem cyc3_mem (h : ThreeCycleClosed G T) {a b c : β} (ha : a ∈ T) (hb : b ∈ T) (hc : c ∈ T)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : cyc3 a b c ∈ G :=
  h _ (isThreeCycle_cyc3 hab hac hbc) fun x hx =>
    cyc3_apply_of_ne (by rintro rfl; exact hx ha) (by rintro rfl; exact hx hb)
      (by rintro rfl; exact hx hc)

/-- Inside a 3-cycle closed set with at least three points, any point can be moved to any other
by an element supported in the set. -/
theorem exists_apply_eq (h : ThreeCycleClosed G T) (hT : 3 ≤ T.ncard) {a c : β} (ha : a ∈ T)
    (hc : c ∈ T) : ∃ g ∈ G, g a = c ∧ ∀ x, x ∉ T → g x = x := by
  by_cases hac : a = c
  · exact ⟨1, G.one_mem, by rw [hac, Perm.one_apply], fun _ _ => rfl⟩
  obtain ⟨d, hd, hda, hdc⟩ := exists_mem_ne_ne_of_three_le_ncard hT a c
  refine ⟨cyc3 a c d, h.cyc3_mem ha hc hd hac (Ne.symm hda) (Ne.symm hdc),
    cyc3_apply_left hac (Ne.symm hdc), fun x hx => ?_⟩
  exact cyc3_apply_of_ne (by rintro rfl; exact hx ha) (by rintro rfl; exact hx hc)
    (by rintro rfl; exact hx hd)

/-- A block containing two distinct points, one of them in a 3-cycle closed set `T` with
`|T| ≥ 3`, contains `T`. -/
theorem subset_of_isBlock (h : ThreeCycleClosed G T) (hT : 3 ≤ T.ncard) {Δ : Set β}
    (hΔ : IsBlock G Δ) {a b : β} (ha : a ∈ Δ) (haT : a ∈ T) (hb : b ∈ Δ) (hab : a ≠ b) :
    T ⊆ Δ := by
  intro c hc
  by_cases hca : c = a
  · rwa [hca]
  by_cases hbT : b ∈ T
  · by_cases hcb : c = b
    · rwa [hcb]
    let g : G := ⟨cyc3 a b c, h.cyc3_mem haT hbT hc hab (Ne.symm hca) (Ne.symm hcb)⟩
    have hga : g • a = b := cyc3_apply_left hab (Ne.symm hcb)
    have hgΔ : g • Δ = Δ := hΔ.smul_eq_of_mem ha (by rw [hga]; exact hb)
    have hgb : g • b = c := cyc3_apply_mid a b c
    rw [← hgb, ← hgΔ]
    exact Set.smul_mem_smul_set hb
  · obtain ⟨d, hd, hda, hdc⟩ := exists_mem_ne_ne_of_three_le_ncard hT a c
    let g : G := ⟨cyc3 a c d, h.cyc3_mem haT hc hd (Ne.symm hca) (Ne.symm hda) (Ne.symm hdc)⟩
    have hgb : g • b = b :=
      cyc3_apply_of_ne (by rintro rfl; exact hbT haT) (by rintro rfl; exact hbT hc)
        (by rintro rfl; exact hbT hd)
    have hgΔ : g • Δ = Δ := hΔ.smul_eq_of_mem hb (by rw [hgb]; exact hb)
    have hga : g • a = c := cyc3_apply_left (Ne.symm hca) (Ne.symm hdc)
    rw [← hga, ← hgΔ]
    exact Set.smul_mem_smul_set ha

end ThreeCycleClosed

/-- If `β = A ∪ B` with `A ∩ B ≠ ∅`, `|A|, |B| ≥ 3`, and `G` contains all 3-cycles supported in
`A` and all supported in `B`, then `G` is primitive on `β`. -/
theorem isPreprimitive_of_threeCycleClosed_cover {G : Subgroup (Perm β)} {A B : Set β}
    (hA : ThreeCycleClosed G A) (hB : ThreeCycleClosed G B) (hA3 : 3 ≤ A.ncard)
    (hB3 : 3 ≤ B.ncard) (hAB : (A ∩ B).Nonempty) (hcov : ∀ x, x ∈ A ∨ x ∈ B) :
    IsPreprimitive G β := by
  obtain ⟨p, hpA, hpB⟩ := hAB
  have hto : ∀ x, ∃ g ∈ G, g x = p := by
    intro x
    rcases hcov x with hx | hx
    · obtain ⟨g, hg, hgx, -⟩ := hA.exists_apply_eq hA3 hx hpA
      exact ⟨g, hg, hgx⟩
    · obtain ⟨g, hg, hgx, -⟩ := hB.exists_apply_eq hB3 hx hpB
      exact ⟨g, hg, hgx⟩
  have htrans : IsPretransitive G β := by
    refine ⟨fun x y => ?_⟩
    obtain ⟨g₁, hg₁, hx⟩ := hto x
    obtain ⟨g₂, hg₂, hy⟩ := hto y
    refine ⟨⟨g₂⁻¹ * g₁, G.mul_mem (G.inv_mem hg₂) hg₁⟩, ?_⟩
    change (g₂⁻¹ * g₁) x = y
    rw [Perm.mul_apply, hx, Perm.inv_eq_iff_eq, hy]
  refine { toIsPretransitive := htrans, isTrivialBlock_of_isBlock := ?_ }
  intro Δ hΔ
  by_cases hs : Δ.Subsingleton
  · exact Or.inl hs
  right
  obtain ⟨a, ha, b, hb, hab⟩ := Set.not_subsingleton_iff.mp hs
  have hAB' : A ⊆ Δ → B ⊆ Δ := by
    intro hAΔ
    obtain ⟨q, hq, hqp, -⟩ := exists_mem_ne_ne_of_three_le_ncard hA3 p p
    exact hB.subset_of_isBlock hB3 hΔ (hAΔ hpA) hpB (hAΔ hq) (Ne.symm hqp)
  have hBA' : B ⊆ Δ → A ⊆ Δ := by
    intro hBΔ
    obtain ⟨q, hq, hqp, -⟩ := exists_mem_ne_ne_of_three_le_ncard hB3 p p
    exact hA.subset_of_isBlock hA3 hΔ (hBΔ hpB) hpA (hBΔ hq) (Ne.symm hqp)
  have hboth : A ⊆ Δ ∧ B ⊆ Δ := by
    rcases hcov a with haA | haB
    · have hAΔ := hA.subset_of_isBlock hA3 hΔ ha haA hb hab
      exact ⟨hAΔ, hAB' hAΔ⟩
    · have hBΔ := hB.subset_of_isBlock hB3 hΔ ha haB hb hab
      exact ⟨hBA' hBΔ, hBΔ⟩
  exact Set.eq_univ_of_forall fun x => (hcov x).elim (fun h => hboth.1 h) (fun h => hboth.2 h)

section Subtype

variable (p : β → Prop) [DecidablePred p]

/-- 3-cycle closedness passes to the preimage of `G` in `Sym({x // p x})`. -/
theorem ThreeCycleClosed.comap_ofSubtype {G : Subgroup (Perm β)} {T : Set β}
    (h : ThreeCycleClosed G T) :
    ThreeCycleClosed (G.comap (ofSubtype : Perm (Subtype p) →* Perm β))
      (Subtype.val ⁻¹' T) := by
  intro c hc hfix
  rw [Subgroup.mem_comap]
  refine h _ ?_ fun x hx => ?_
  · unfold IsThreeCycle at hc ⊢
    rw [cycleType_ofSubtype]
    exact hc
  · by_cases hpx : p x
    · rw [ofSubtype_apply_of_mem c hpx, hfix ⟨x, hpx⟩ hx]
    · exact ofSubtype_apply_of_not_mem c hpx

/-- If the preimage of `G` in `Sym({x // p x})` contains `Alt({x // p x})`, then `G` contains
every even permutation fixing all points outside `{x | p x}`. -/
theorem mem_of_alternatingGroup_le_comap {G : Subgroup (Perm β)}
    (hG : alternatingGroup (Subtype p) ≤ G.comap (ofSubtype : Perm (Subtype p) →* Perm β))
    {g : Perm β} (hg : g ∈ alternatingGroup β) (hfix : ∀ x, ¬ p x → g x = x) : g ∈ G := by
  have h₁ : ∀ x, p (g x) ↔ p x := by
    intro x
    by_cases hx : p x
    · refine iff_of_true ?_ hx
      by_contra hgx
      exact hgx (by rw [g.injective (hfix _ hgx)]; exact hx)
    · rw [hfix x hx]
  have h₂ : ∀ x, g x ≠ x → p x := fun x hx => by_contra fun hpx => hx (hfix x hpx)
  rw [← ofSubtype_subtypePerm h₁ h₂]
  refine hG ?_
  rw [mem_alternatingGroup, ← sign_ofSubtype, ofSubtype_subtypePerm h₁ h₂]
  exact hg

end Subtype

namespace ThreeCycleClosed

variable {G : Subgroup (Perm β)}

private theorem mem_of_fix_aux {T : Set β} (h : ThreeCycleClosed G T) (p : β → Prop)
    [DecidablePred p] (hp : ∀ x, p x ↔ x ∈ T) {g : Perm β} (hg : g ∈ alternatingGroup β)
    (hfix : ∀ x, x ∉ T → g x = x) : g ∈ G := by
  refine mem_of_alternatingGroup_le_comap p ?_ hg fun x hx => hfix x ((hp x).not.mp hx)
  rw [← closure_three_cycles_eq_alternating, Subgroup.closure_le]
  intro c hc
  exact h.comap_ofSubtype p c hc fun u hu => absurd ((hp u).mp u.2) hu

/-- If `G` contains every 3-cycle supported in `T`, it contains every even permutation supported
in `T`. -/
theorem mem_of_fix {T : Set β} (h : ThreeCycleClosed G T) {g : Perm β}
    (hg : g ∈ alternatingGroup β) (hfix : ∀ x, x ∉ T → g x = x) : g ∈ G := by
  classical
  exact h.mem_of_fix_aux (fun x => x ∈ T) (fun _ => Iff.rfl) hg hfix

/-- If `G` contains every 3-cycle fixing `i`, it contains the stabilizer of `i` in `Alt(β)`. -/
theorem mem_of_apply_eq {i : β} (h : ThreeCycleClosed G {i}ᶜ) {g : Perm β}
    (hg : g ∈ alternatingGroup β) (hgi : g i = i) : g ∈ G :=
  h.mem_of_fix hg fun x hx => by
    rw [Set.mem_compl_iff, not_not, Set.mem_singleton_iff] at hx
    rw [hx, hgi]

/-- If `G` contains every 3-cycle fixing all points outside `univ`, it contains `Alt(β)`. -/
theorem alternatingGroup_le (h : ThreeCycleClosed G Set.univ) : alternatingGroup β ≤ G :=
  fun _ hg => h.mem_of_fix hg fun x hx => absurd (Set.mem_univ x) hx

private theorem union_aux {A B : Set β} (hA : ThreeCycleClosed G A)
    (hB : ThreeCycleClosed G B) (hA3 : 3 ≤ A.ncard) (hB3 : 3 ≤ B.ncard) (hAB : (A ∩ B).Nonempty)
    (p : β → Prop) [DecidablePred p] (hp : ∀ x, p x ↔ x ∈ A ∪ B) :
    ThreeCycleClosed G (A ∪ B) := by
  intro c hc hfix
  have hA' := hA.comap_ofSubtype p
  have hB' := hB.comap_ofSubtype p
  have hncA : (Subtype.val ⁻¹' A : Set (Subtype p)).ncard = A.ncard :=
    Set.ncard_preimage_of_injective_subset_range Subtype.val_injective
      fun x hx => ⟨⟨x, (hp x).mpr (Or.inl hx)⟩, rfl⟩
  have hncB : (Subtype.val ⁻¹' B : Set (Subtype p)).ncard = B.ncard :=
    Set.ncard_preimage_of_injective_subset_range Subtype.val_injective
      fun x hx => ⟨⟨x, (hp x).mpr (Or.inr hx)⟩, rfl⟩
  obtain ⟨q, hqA, hqB⟩ := hAB
  have hprim : IsPreprimitive (G.comap (ofSubtype : Perm (Subtype p) →* Perm β)) (Subtype p) :=
    isPreprimitive_of_threeCycleClosed_cover hA' hB' (by omega) (by omega)
      ⟨⟨q, (hp q).mpr (Or.inl hqA)⟩, hqA, hqB⟩ fun u => (hp u).mp u.2
  obtain ⟨a, b, d, ha, hb, hd, hab, had, hbd⟩ :=
    (Set.two_lt_ncard_iff (s := (Subtype.val ⁻¹' A : Set (Subtype p)))).mp (by omega)
  have hle := alternatingGroup_le_of_isPreprimitive_of_isThreeCycle_mem hprim
    (isThreeCycle_cyc3 hab had hbd) (hA'.cyc3_mem ha hb hd hab had hbd)
  exact mem_of_alternatingGroup_le_comap p hle hc.mem_alternatingGroup
    fun x hx => hfix x ((hp x).not.mp hx)

/-- **Union of 3-cycle closed sets.** If `G` contains all 3-cycles supported in `A` and all
supported in `B`, where `|A|, |B| ≥ 3` and `A ∩ B ≠ ∅`, then `G` contains all 3-cycles supported
in `A ∪ B`. -/
theorem union {A B : Set β} (hA : ThreeCycleClosed G A) (hB : ThreeCycleClosed G B)
    (hA3 : 3 ≤ A.ncard) (hB3 : 3 ≤ B.ncard) (hAB : (A ∩ B).Nonempty) :
    ThreeCycleClosed G (A ∪ B) := by
  classical
  exact hA.union_aux hB hA3 hB3 hAB (fun x => x ∈ A ∪ B) fun _ => Iff.rfl

end ThreeCycleClosed

end AltRecognition

end ShortestVectorLIP
