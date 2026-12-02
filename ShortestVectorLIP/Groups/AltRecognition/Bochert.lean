/-
Copyright (c) 2026 Yawara Ishida. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yawara Ishida
-/
import Mathlib.Algebra.Group.Commutator
import Mathlib.GroupTheory.GroupAction.Jordan
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# Bochert's theorem (vendored)

This file is **vendored** (copied and adapted) from

* repository: `AxiomMath/CFSG` (https://github.com/AxiomMath/CFSG),
  commit `b74053fde8c09f763d5537cedc5270ef8a8676b0` (2026-12-01),
* paths: `CFSG/ThirdParty/OddOrder/Isaacs/PermutationGroups/CycleCommutators.lean` and
  `CFSG/ThirdParty/OddOrder/Isaacs/PermutationGroups/Bochert.lean`,
* which are themselves ported copies of `yawara/odd-order`
  (https://github.com/yawara/odd-order), commit `7a412eae81e9510a684fd8c180cf1fbd47b8d00d`,
  by Yawara Ishida,
* license: Apache License 2.0 (the upstream `LICENSE`, also the license of this repository; see
  the file `LICENSE` at the repository root). The copyright notice above is the upstream one.

**Modifications** (2026-12-02, for the Lean v4.36.0 / Mathlib `fc4f59e` build of this repository):

1. The two upstream files are merged into this single file; the `module` header, `public import`
   and `public section` are replaced by plain `import`s (this package does not use the module
   system).
2. The namespace `CFSG.FiveTransitive.OddOrder.Isaacs.Ch08` is replaced by
   `ShortestVectorLIP.AltRecognition`.
3. Isaacs Lemma 8.24 (`centralizer_eq_zpowers_of_isCycle_of_support_eq_univ`) and the two private
   helper lemmas used only by it are omitted; Bochert's theorem does not use them.
4. Module docstrings are rewritten and merged. No statement or proof is changed.

## Content

* **Isaacs, *Finite Group Theory*, Lemma 8.25** (`isThreeCycle_commutator_of_unique_common_moved`):
  if exactly one point is moved by both permutations `x` and `y`, then the commutator `⁅x, y⁆` is
  a `3`-cycle.
* **Isaacs Theorem 8.26 (Bochert)** (`factorial_le_index_of_isPreprimitive`): a primitive subgroup
  `G ≤ Sym(Ω)` with `|Ω| = n` that does not contain the alternating group has index at least
  `⌊(n+1)/2⌋!` in the symmetric group.

Proof of Bochert's theorem: choose `Δ ⊆ Ω` of minimal size `m` with `S_Δ ∩ G = 1` (where `S_Δ` is
the pointwise stabilizer of `Δ` in `Sym(Ω)`, of order `(n-m)!`); distinct elements of `S_Δ`
represent distinct cosets of `G`, so `|S : G| ≥ (n-m)!`. If `m > n/2` then minimality applied to
`Ω - Δ` and to `Δ - {α}` produces nonidentity `x, y ∈ G` moving exactly one common point, so
`⁅x, y⁆ ∈ G` is a `3`-cycle (Lemma 8.25) and the `3`-cycle Jordan theorem forces `Alt(Ω) ≤ G`, a
contradiction; hence `m ≤ n/2` and `(n-m)! ≥ ⌊(n+1)/2⌋!`.

This file is used by Kantor's Lemma 6.1, alternating case (`AltRecognition/Lemma61.lean`), in the
implementation of [LST26, Thm. 2.11] for alternating quotients.
-/

namespace ShortestVectorLIP

namespace AltRecognition

open Equiv Equiv.Perm MulAction

open scoped commutatorElement

variable {α : Type*} [DecidableEq α] [Fintype α]

omit [DecidableEq α] [Fintype α] in
/-- `f (f⁻¹ b) = b` for a permutation, stated for `⁻¹` rather than `symm`. -/
private lemma perm_apply_inv_self (f : Perm α) (b : α) : f (f⁻¹ b) = b :=
  f.apply_symm_apply b

omit [DecidableEq α] [Fintype α] in
/-- `f⁻¹ (f b) = b` for a permutation, stated for `⁻¹` rather than `symm`. -/
private lemma perm_inv_apply_self (f : Perm α) (b : α) : f⁻¹ (f b) = b :=
  f.symm_apply_apply b

/-! ### Isaacs Lem 8.25 -/

section Commutator

variable {x y : Perm α} {a : α}

omit [DecidableEq α] [Fintype α] in
/-- **Isaacs Lem 8.25**, support computation — if exactly one point `a` is
moved by both `x` and `y`, the commutator `⁅x, y⁆` carries
`a ↦ x a ↦ y a ↦ a` and fixes every other point. -/
private lemma commutator_apply_of_unique_common_moved
    (hxa : x a ≠ a) (hya : y a ≠ a)
    (huniq : ∀ b : α, b ≠ a → x b = b ∨ y b = b) :
    ⁅x, y⁆ a = x a ∧ ⁅x, y⁆ (x a) = y a ∧ ⁅x, y⁆ (y a) = a ∧
      ∀ b : α, b ≠ a → b ≠ x a → b ≠ y a → ⁅x, y⁆ b = b := by
  have hinv_ne : ∀ (f : Perm α) (b : α), f b ≠ b → f⁻¹ b ≠ b := fun f b h h2 =>
    h ((congrArg f h2).symm.trans (perm_apply_inv_self f b))
  have hfix_inv : ∀ (f : Perm α) (b : α), f b = b → f⁻¹ b = b := fun f b h =>
    f.symm_apply_eq.mpr h.symm
  have happly : ∀ b : α, ⁅x, y⁆ b = x (y (x⁻¹ (y⁻¹ b))) := fun b => by
    rw [commutatorElement_def]
    simp only [Perm.mul_apply]
  -- `x` moves `x a` and `y` moves `y a`, so the cross-images are fixed
  have hyxa : y (x a) = x a :=
    (huniq (x a) hxa).resolve_left fun h => hxa (x.injective h)
  have hxya : x (y a) = y a :=
    (huniq (y a) hya).resolve_right fun h => hya (y.injective h)
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- `⁅x,y⁆ a = x a`
    rw [happly]
    have h1 : y⁻¹ a ≠ a := hinv_ne y a hya
    have h2 : y (y⁻¹ a) ≠ y⁻¹ a := by
      rw [perm_apply_inv_self y]
      exact Ne.symm h1
    have h3 : x (y⁻¹ a) = y⁻¹ a := (huniq _ h1).resolve_right h2
    rw [hfix_inv x _ h3, perm_apply_inv_self y]
  · -- `⁅x,y⁆ (x a) = y a`
    rw [happly, hfix_inv y _ hyxa, perm_inv_apply_self x, hxya]
  · -- `⁅x,y⁆ (y a) = a`
    rw [happly, perm_inv_apply_self y]
    have h1 : x⁻¹ a ≠ a := hinv_ne x a hxa
    have h2 : x (x⁻¹ a) ≠ x⁻¹ a := by
      rw [perm_apply_inv_self x]
      exact Ne.symm h1
    have h3 : y (x⁻¹ a) = x⁻¹ a := (huniq _ h1).resolve_left h2
    rw [h3, perm_apply_inv_self x]
  · -- all other points are fixed
    intro b hba hbxa hbya
    rw [happly]
    by_cases hxb : x b = b
    · by_cases hyb : y b = b
      · rw [hfix_inv y _ hyb, hfix_inv x _ hxb, hyb, hxb]
      · -- `y` moves `b`, `x` fixes `b` and `y⁻¹ b`
        have h1 : y⁻¹ b ≠ b := hinv_ne y b hyb
        have h1a : y⁻¹ b ≠ a := fun h => hbya (by rw [← h, perm_apply_inv_self y])
        have h2 : y (y⁻¹ b) ≠ y⁻¹ b := by
          rw [perm_apply_inv_self y]
          exact Ne.symm h1
        have h3 : x (y⁻¹ b) = y⁻¹ b := (huniq _ h1a).resolve_right h2
        rw [hfix_inv x _ h3, perm_apply_inv_self y, hxb]
    · -- `x` moves `b`, so `y` fixes `b` and `x⁻¹ b`
      have hyb : y b = b := (huniq b hba).resolve_left hxb
      have h1 : x⁻¹ b ≠ b := hinv_ne x b hxb
      have h1a : x⁻¹ b ≠ a := fun h => hbxa (by rw [← h, perm_apply_inv_self x])
      have h2 : x (x⁻¹ b) ≠ x⁻¹ b := by
        rw [perm_apply_inv_self x]
        exact Ne.symm h1
      have h3 : y (x⁻¹ b) = x⁻¹ b := (huniq _ h1a).resolve_left h2
      rw [hfix_inv y _ hyb, h3, perm_apply_inv_self x]

/-- **Isaacs Lem 8.25** — if exactly one point is moved by both permutations
`x` and `y`, then their commutator is a `3`-cycle. -/
theorem isThreeCycle_commutator_of_unique_common_moved
    (hxa : x a ≠ a) (hya : y a ≠ a)
    (huniq : ∀ b : α, b ≠ a → x b = b ∨ y b = b) :
    (⁅x, y⁆ : Perm α).IsThreeCycle := by
  obtain ⟨h1, h2, h3, h4⟩ :=
    commutator_apply_of_unique_common_moved hxa hya huniq
  have hxya : x a ≠ y a := by
    intro h
    have hyxa : y (x a) = x a :=
      (huniq (x a) hxa).resolve_left fun h2 => hxa (x.injective h2)
    rw [h] at hyxa
    exact hya (y.injective hyxa)
  have hsupp : (⁅x, y⁆ : Perm α).support = {a, x a, y a} := by
    ext b
    simp only [mem_support, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hb
      by_contra hnot
      simp only [not_or] at hnot
      exact hb (h4 b hnot.1 hnot.2.1 hnot.2.2)
    · rintro (rfl | rfl | rfl)
      · rw [h1]; exact hxa
      · rw [h2]; exact Ne.symm hxya
      · rw [h3]; exact Ne.symm hya
  have hcard : (⁅x, y⁆ : Perm α).support.card = 3 := by
    rw [hsupp, Finset.card_insert_of_notMem (by simp [Ne.symm hxa, Ne.symm hya]),
      Finset.card_insert_of_notMem (by simp [hxya]), Finset.card_singleton]
  exact card_support_eq_three_iff.mp hcard

end Commutator

/-- A permutation fixing `Δ` pointwise preserves `Δᶜ`. -/
private lemma mem_compl_iff_of_fixes {Δ : Finset α} {σ : Perm α}
    (hσ : ∀ b ∈ Δ, σ b = b) (b : α) : b ∈ Δᶜ ↔ σ b ∈ Δᶜ := by
  simp only [Finset.mem_compl]
  constructor
  · intro hb hc
    have h2 : σ b = b := σ.injective (hσ _ hc)
    rw [h2] at hc
    exact hb hc
  · intro hb hc
    exact hb ((hσ b hc).symm ▸ hc)

/-- The pointwise stabilizer of `Δ` in `Perm α` has order `|Δᶜ|!`. -/
private lemma card_fixingSubgroup_eq_factorial (Δ : Finset α) :
    Nat.card ↥(fixingSubgroup (Perm α) (↑Δ : Set α)) =
      Nat.factorial Δᶜ.card := by
  classical
  have hfix : ∀ σ : ↥(fixingSubgroup (Perm α) (↑Δ : Set α)), ∀ b ∈ Δ,
      (σ : Perm α) b = b := by
    intro σ b hb
    have h2 := σ.2
    rw [mem_fixingSubgroup_iff] at h2
    exact h2 b (by simpa using hb)
  set Φ : ↥(fixingSubgroup (Perm α) (↑Δ : Set α)) →* Perm {b // b ∈ Δᶜ} :=
    MonoidHom.mk'
      (fun σ => (σ : Perm α).subtypePerm fun b =>
        (mem_compl_iff_of_fixes (hfix σ) b).symm)
      (fun σ₁ σ₂ => by ext b; rfl) with hΦdef
  have hinj : Function.Injective Φ := by
    intro σ₁ σ₂ h
    ext b
    by_cases hb : b ∈ Δᶜ
    · exact congrArg (fun π : Perm {b // b ∈ Δᶜ} => (π ⟨b, hb⟩ : α)) h
    · rw [hfix σ₁ b (by simpa using hb), hfix σ₂ b (by simpa using hb)]
  have hsurj : Function.Surjective Φ := by
    intro π
    have hπ : ofSubtype π ∈ fixingSubgroup (Perm α) (↑Δ : Set α) := by
      rw [mem_fixingSubgroup_iff]
      intro y hy
      have hy' : ¬ y ∈ Δᶜ := by simpa using hy
      exact ofSubtype_apply_of_not_mem π hy'
    refine ⟨⟨ofSubtype π, hπ⟩, ?_⟩
    refine Equiv.ext fun b => Subtype.ext ?_
    change (ofSubtype π) ↑b = ↑(π b)
    rw [ofSubtype_apply_of_mem π b.2]
  rw [Nat.card_congr (MulEquiv.ofBijective Φ ⟨hinj, hsurj⟩).toEquiv,
    Nat.card_perm, Nat.card_eq_fintype_card, Fintype.card_coe]

/-- **Isaacs Thm 8.26** (Bochert) — a primitive subgroup of `Perm α` on `n`
points that does not contain the alternating group has index at least
`⌊(n+1)/2⌋!` in the symmetric group. -/
theorem factorial_le_index_of_isPreprimitive {G : Subgroup (Perm α)}
    (hG : IsPreprimitive G α) (halt : ¬ alternatingGroup α ≤ G) :
    Nat.factorial ((Nat.card α + 1) / 2) ≤ G.index := by
  classical
  -- a minimal `Δ` whose pointwise stabilizer meets `G` trivially
  have hne : (Finset.univ.filter fun Δ : Finset α =>
      fixingSubgroup (Perm α) (↑Δ : Set α) ⊓ G = ⊥).Nonempty := by
    refine ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    rw [eq_bot_iff]
    intro σ hσ
    have h1 := (Subgroup.mem_inf.mp hσ).1
    rw [mem_fixingSubgroup_iff] at h1
    have : σ = 1 := by
      ext b
      exact h1 b (by simp)
    simp [this]
  obtain ⟨Δ, hΔmem, hΔmin⟩ := Finset.exists_min_image _ Finset.card hne
  have hΔ : fixingSubgroup (Perm α) (↑Δ : Set α) ⊓ G = ⊥ :=
    (Finset.mem_filter.mp hΔmem).2
  have hmin : ∀ Δ' : Finset α, Δ'.card < Δ.card →
      ∃ x : Perm α, x ∈ G ∧ x ≠ 1 ∧ ∀ b ∈ Δ', x b = b := by
    intro Δ' hlt
    by_contra hc
    have hbot : fixingSubgroup (Perm α) (↑Δ' : Set α) ⊓ G = ⊥ := by
      rw [eq_bot_iff]
      intro σ hσ
      obtain ⟨h1, h2⟩ := Subgroup.mem_inf.mp hσ
      rw [mem_fixingSubgroup_iff] at h1
      rw [Subgroup.mem_bot]
      by_contra hσ1
      exact hc ⟨σ, h2, hσ1, fun b hb => h1 b (by simpa using hb)⟩
    have := hΔmin Δ' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbot⟩)
    omega
  -- the index bound `|Δᶜ|! ≤ |S : G|`
  have hindex : Nat.factorial Δᶜ.card ≤ G.index := by
    rw [← card_fixingSubgroup_eq_factorial Δ]
    have hinj : Function.Injective
        (fun σ : ↥(fixingSubgroup (Perm α) (↑Δ : Set α)) =>
          (QuotientGroup.mk (σ : Perm α) : Perm α ⧸ G)) := by
      intro σ₁ σ₂ h
      have h2 : (σ₁ : Perm α)⁻¹ * σ₂ ∈ G := (QuotientGroup.eq.mp h)
      have h3 : (σ₁ : Perm α)⁻¹ * σ₂ ∈
          fixingSubgroup (Perm α) (↑Δ : Set α) ⊓ G :=
        ⟨Subgroup.mul_mem _ (Subgroup.inv_mem _ σ₁.2) σ₂.2, h2⟩
      rw [hΔ, Subgroup.mem_bot, inv_mul_eq_one] at h3
      exact Subtype.ext h3
    exact Nat.card_le_card_of_injective _ hinj
  -- `|Δ| ≤ n / 2`: otherwise `G` contains a 3-cycle
  have hhalf : Δ.card ≤ Nat.card α / 2 := by
    by_contra hgt
    rw [not_le] at hgt
    -- `|Δᶜ| < |Δ|`, so some nonidentity `x ∈ G` fixes `Δᶜ` pointwise
    have hcompl : Δᶜ.card < Δ.card := by
      have := Finset.card_compl (α := α) Δ
      have hle := Finset.card_le_univ Δ
      rw [← Nat.card_eq_fintype_card] at *
      omega
    obtain ⟨x, hxG, hx1, hxfix⟩ := hmin Δᶜ hcompl
    -- a point moved by `x` lies in `Δ`
    obtain ⟨a, ha⟩ : ∃ a, x a ≠ a := by
      by_contra hc
      exact hx1 (Equiv.ext fun b => not_exists_not.mp hc b)
    have haΔ : a ∈ Δ := by
      by_contra hc
      exact ha (hxfix a (Finset.mem_compl.mpr hc))
    -- some nonidentity `y ∈ G` fixes `Δ - {a}` pointwise, and moves `a`
    obtain ⟨y, hyG, hy1, hyfix⟩ := hmin (Δ.erase a)
      (Finset.card_erase_lt_of_mem haΔ)
    have hya : y a ≠ a := by
      intro hya
      have hyΔ : y ∈ fixingSubgroup (Perm α) (↑Δ : Set α) ⊓ G := by
        rw [Subgroup.mem_inf]
        refine ⟨?_, hyG⟩
        rw [mem_fixingSubgroup_iff]
        intro b hb
        have hb' : b ∈ Δ := by simpa using hb
        rcases eq_or_ne b a with rfl | hba
        · exact hya
        · exact hyfix b (Finset.mem_erase.mpr ⟨hba, hb'⟩)
      rw [hΔ, Subgroup.mem_bot] at hyΔ
      exact hy1 hyΔ
    -- `x` and `y` move exactly one common point, so `⁅x,y⁆` is a 3-cycle
    have huniq : ∀ b : α, b ≠ a → x b = b ∨ y b = b := by
      intro b hba
      by_cases hb : b ∈ Δ
      · exact Or.inr (hyfix b (Finset.mem_erase.mpr ⟨hba, hb⟩))
      · exact Or.inl (hxfix b (Finset.mem_compl.mpr hb))
    have hthree : (⁅x, y⁆ : Perm α).IsThreeCycle :=
      isThreeCycle_commutator_of_unique_common_moved ha hya huniq
    have hcomm : ⁅x, y⁆ ∈ G := by
      rw [commutatorElement_def]
      exact G.mul_mem (G.mul_mem (G.mul_mem hxG hyG) (G.inv_mem hxG))
        (G.inv_mem hyG)
    exact halt
      (Equiv.Perm.alternatingGroup_le_of_isPreprimitive_of_isThreeCycle_mem hG
        hthree hcomm)
  -- conclude by monotonicity of the factorial
  refine le_trans (Nat.factorial_le ?_) hindex
  have h1 := Finset.card_compl (α := α) Δ
  rw [← Nat.card_eq_fintype_card] at h1
  omega

end AltRecognition

end ShortestVectorLIP
