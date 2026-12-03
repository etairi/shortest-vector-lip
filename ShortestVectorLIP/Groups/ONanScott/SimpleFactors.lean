/-
Upstream: AxiomMath/LeanEval-solutions (https://github.com/AxiomMath/LeanEval-solutions),
released under the Apache License 2.0. The upstream file carries no per-file copyright notice.
-/
import Mathlib.GroupTheory.Subgroup.Simple
import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.Tactic.Group
import Mathlib.GroupTheory.NoncommPiCoprod
import Mathlib.Order.SupIndep
import Mathlib.Data.Fintype.Card
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Nonabelian minimal normal subgroups are products of conjugate simple groups (vendored)

This file is **vendored** (copied and adapted) from

* repository: `AxiomMath/LeanEval-solutions` (https://github.com/AxiomMath/LeanEval-solutions),
  commit `0d9be0a3aaad5d3c5479e7ea883224f9e040e07c` (2026-12-01),
* path: `cfsg/LeanEval/NikolovSegal/Inputs/RelComm/Gens/Structure.lean`,
* license: Apache License 2.0 (the upstream `LICENSE`).

**Modifications** (2026-12-02, for the Lean v4.36.0 / Mathlib `fc4f59e` build of this repository):

1. The `module` header, `public import` and `@[expose] public section` are replaced by plain
   `import`s (this package does not use the module system). The unused import
   `LeanEval.NikolovSegal.Defs` is dropped.
2. The namespace `NikolovSegal.RelComm` is replaced by `ShortestVectorLIP.ONanScott`.
3. One `haveI` is replaced by `have` (style linter of this toolchain).
4. The module docstring is rewritten. No statement is changed.

## Content

`exists_simple_factors`: a nonabelian minimal normal subgroup `N` of a finite group `G` is the
internal direct product of the `G`-conjugates `T₁, …, T_n` of a nonabelian simple subgroup, and `G`
permutes them transitively by conjugation (Dixon–Mortimer, *Permutation Groups*, Thm. 4.3A(iii)).
It is used for Luks's Prop. 2.1 (`Groups/ONanScott/Prop21.lean`).
-/

namespace ShortestVectorLIP.ONanScott

universe u

variable {G : Type u} [Group G]

/-- Normalizer of a subgroup. -/
abbrev nz (H : Subgroup G) : Subgroup G := Subgroup.normalizer (H : Set G)

/-- Conjugate of a subgroup. -/
def cjSub (g : G) (T : Subgroup G) : Subgroup G := T.map (MulAut.conj g).toMonoidHom

theorem mem_cj {g : G} {T : Subgroup G} {x : G} : x ∈ cjSub g T ↔ g⁻¹ * x * g ∈ T := by
  unfold cjSub
  rw [Subgroup.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    have e : g⁻¹ * (g * y * g⁻¹) * g = y := by group
    have e2 : (MulAut.conj g).toMonoidHom y = g * y * g⁻¹ := rfl
    rw [e2, e]
    exact hy
  · intro h
    exact ⟨_, h, by simp [MulAut.conj_apply, mul_assoc]⟩

theorem cj_cj (g h : G) (T : Subgroup G) : cjSub g (cjSub h T) = cjSub (g * h) T := by
  ext x
  have e : h⁻¹ * (g⁻¹ * x * g) * h = (g * h)⁻¹ * x * (g * h) := by group
  simp only [mem_cj, e]

theorem cj_one (T : Subgroup G) : cjSub 1 T = T := by
  ext x
  simp [mem_cj]

theorem cj_bot (g : G) : cjSub g (⊥ : Subgroup G) = ⊥ := Subgroup.map_bot _

theorem cj_mono (g : G) {S T : Subgroup G} (h : S ≤ T) : cjSub g S ≤ cjSub g T :=
  Subgroup.map_mono h

theorem cj_comm (g : G) (T : Subgroup G) (h : IsMulCommutative T) : IsMulCommutative (cjSub g T) := by
  show IsMulCommutative (T.map _)
  infer_instance

/-- `T` is a minimal nontrivial subgroup of `N` among those normalised by `N`. -/
structure NMin (N T : Subgroup G) : Prop where
  ne_bot : T ≠ ⊥
  le : T ≤ N
  norm : N ≤ nz T
  min : ∀ M : Subgroup G, M ≤ T → N ≤ nz M → M = ⊥ ∨ M = T

theorem mem_normalizer_of_conj {S K : Subgroup G} (hS : ∀ a ∈ S, ∀ h ∈ K, a * h * a⁻¹ ∈ K)
    {a : G} (ha : a ∈ S) : a ∈ nz K := by
  rw [Subgroup.mem_normalizer_iff]
  intro h
  refine ⟨hS a ha h, fun hh => ?_⟩
  have := hS a⁻¹ (inv_mem ha) _ hh
  simpa [mul_assoc] using this

theorem normalizer_cj {N M : Subgroup G} (hN : N.Normal) (h : N ≤ nz M) (g : G) :
    N ≤ nz (cjSub g M) := by
  intro n hn
  rw [Subgroup.mem_normalizer_iff]
  intro x
  rw [mem_cj, mem_cj]
  have hm : g⁻¹ * n * g ∈ N := by simpa using hN.conj_mem n hn g⁻¹
  have h1 := Subgroup.mem_normalizer_iff.1 (h hm) (g⁻¹ * x * g)
  have e : g⁻¹ * (n * x * n⁻¹) * g = (g⁻¹ * n * g) * (g⁻¹ * x * g) * (g⁻¹ * n * g)⁻¹ := by group
  rw [e]
  exact h1

theorem normalizer_inf {N A B : Subgroup G} (hA : N ≤ nz A) (hB : N ≤ nz B) :
    N ≤ nz (A ⊓ B) := by
  intro n hn
  rw [Subgroup.mem_normalizer_iff]
  intro x
  have h1 := Subgroup.mem_normalizer_iff.1 (hA hn) x
  have h2 := Subgroup.mem_normalizer_iff.1 (hB hn) x
  rw [Subgroup.mem_inf, Subgroup.mem_inf, h1, h2]

instance instFiniteSubgroup [Finite G] : Finite (Subgroup G) :=
  Finite.of_injective (fun H : Subgroup G => (H : Set G)) SetLike.coe_injective

theorem exists_NMin [Finite G] (N : Subgroup G) (hN : N ≠ ⊥) : ∃ T, NMin N T := by
  obtain ⟨T, ⟨h1, h2, h3⟩, hm⟩ := (wellFounded_lt (α := Subgroup G)).has_min
    {T | T ≠ ⊥ ∧ T ≤ N ∧ N ≤ nz T} ⟨N, hN, le_rfl, Subgroup.le_normalizer⟩
  refine ⟨T, h1, h2, h3, fun M hM hMn => ?_⟩
  by_cases hb : M = ⊥
  · exact Or.inl hb
  · right
    by_contra hne
    exact hm M ⟨hb, hM.trans h2, hMn⟩ (lt_of_le_of_ne hM hne)

theorem NMin.inf_eq_bot {N A B : Subgroup G} (hA : NMin N A) (hB : NMin N B) (hne : A ≠ B) :
    A ⊓ B = ⊥ := by
  rcases hA.min (A ⊓ B) inf_le_left (normalizer_inf hA.norm hB.norm) with h | h
  · exact h
  · have hAB : A ≤ B := h ▸ inf_le_right
    rcases hB.min A hAB hA.norm with h' | h'
    · exact absurd h' hA.ne_bot
    · exact absurd h' hne

theorem NMin.comm {N A B : Subgroup G} (hA : NMin N A) (hB : NMin N B) (hne : A ≠ B) :
    ∀ a ∈ A, ∀ b ∈ B, a * b = b * a := by
  have hdis := hA.inf_eq_bot hB hne
  intro a ha b hb
  have h1 : a * b * a⁻¹ * b⁻¹ ∈ A := by
    have := (Subgroup.mem_normalizer_iff.1 (hA.norm (hB.le hb)) a⁻¹).1 (inv_mem ha)
    have h2 := mul_mem ha this
    simpa [mul_assoc] using h2
  have h2 : a * b * a⁻¹ * b⁻¹ ∈ B := by
    have := (Subgroup.mem_normalizer_iff.1 (hB.norm (hA.le ha)) b).1 hb
    exact mul_mem this (inv_mem hb)
  have h3 : a * b * a⁻¹ * b⁻¹ = 1 := by
    rw [← Subgroup.mem_bot, ← hdis]
    exact ⟨h1, h2⟩
  calc a * b = a * b * a⁻¹ * b⁻¹ * (b * a) := by group
    _ = b * a := by rw [h3, one_mul]

theorem comm_iSup_right {ι : Sort*} (t : ι → Subgroup G) (a : G)
    (h : ∀ j, ∀ b ∈ t j, a * b = b * a) : ∀ b ∈ ⨆ j, t j, a * b = b * a := by
  intro b hb
  refine Subgroup.iSup_induction t (C := fun b => a * b = b * a) hb h ?_ ?_
  · simp
  · intro x y hx hy
    rw [← mul_assoc, hx, mul_assoc, hy, mul_assoc]

theorem comm_iSup {ι : Type*} (t : ι → Subgroup G)
    (h : ∀ i j, ∀ a ∈ t i, ∀ b ∈ t j, a * b = b * a) :
    ∀ a ∈ ⨆ j, t j, ∀ b ∈ ⨆ j, t j, a * b = b * a := by
  intro a ha
  refine Subgroup.iSup_induction t (C := fun a => ∀ b ∈ ⨆ j, t j, a * b = b * a) ha
    (fun i x hx => comm_iSup_right t x (fun j y hy => h i j x hx y hy)) ?_ ?_
  · intro b hb; simp
  · intro x y hx hy b hb
    rw [mul_assoc, hy b hb, ← mul_assoc, hx b hb, mul_assoc]

theorem le_normalizer_iSup {ι : Sort*} (t : ι → Subgroup G) (N : Subgroup G)
    (h : ∀ i, N ≤ nz (t i)) : N ≤ nz (⨆ i, t i) := by
  have key : ∀ n ∈ N, ∀ x ∈ ⨆ i, t i, n * x * n⁻¹ ∈ ⨆ i, t i := by
    intro n hn x hx
    refine Subgroup.iSup_induction t (C := fun x => n * x * n⁻¹ ∈ ⨆ i, t i) hx ?_ ?_ ?_
    · intro i y hy
      exact Subgroup.mem_iSup_of_mem i ((Subgroup.mem_normalizer_iff.1 (h i hn) y).1 hy)
    · simp
    · intro x y hx hy
      have := mul_mem hx hy
      convert this using 1
      group
  intro n hn
  rw [Subgroup.mem_normalizer_iff]
  intro x
  exact ⟨key n hn x, fun hx => by simpa [mul_assoc] using key n⁻¹ (inv_mem hn) _ hx⟩

theorem NMin.conj {N T : Subgroup G} (hN : N.Normal) (hT : NMin N T) (g : G) :
    NMin N (cjSub g T) where
  ne_bot := by
    intro h
    apply hT.ne_bot
    have : cjSub g⁻¹ (cjSub g T) = T := by rw [cj_cj, inv_mul_cancel, cj_one]
    rw [← this, h, cj_bot]
  le := by
    intro x hx
    rw [mem_cj] at hx
    have := hN.conj_mem _ (hT.le hx) g
    have e : g * (g⁻¹ * x * g) * g⁻¹ = x := by group
    rwa [e] at this
  norm := normalizer_cj hN hT.norm g
  min := by
    intro M hM hMn
    have hc : cjSub g⁻¹ (cjSub g T) = T := by rw [cj_cj, inv_mul_cancel, cj_one]
    have hM' : cjSub g⁻¹ M ≤ T := by
      rw [← hc]; exact cj_mono _ hM
    have e : cjSub g (cjSub g⁻¹ M) = M := by rw [cj_cj, mul_inv_cancel, cj_one]
    rcases hT.min _ hM' (normalizer_cj hN hMn g⁻¹) with h | h
    · left; rw [← e, h, cj_bot]
    · right; rw [← e, h]

theorem family_indep {N : Subgroup G} {ι : Type*} (t : ι → Subgroup G)
    (ht : ∀ i, NMin N (t i)) (hinj : Function.Injective t)
    (hnab : ∀ i, ¬ IsMulCommutative (t i)) : iSupIndep t := by
  intro i
  rw [disjoint_iff]
  have hRj : ∀ j, N ≤ nz (⨆ (_ : j ≠ i), t j) := by
    intro j
    have := le_normalizer_iSup (ι := j ≠ i) (fun _ => t j) N (fun _ => (ht j).norm)
    exact this
  have hRn : N ≤ nz (⨆ (j) (_ : j ≠ i), t j) :=
    le_normalizer_iSup (fun j => ⨆ (_ : j ≠ i), t j) N hRj
  have hcomm : ∀ a ∈ t i, ∀ b ∈ (⨆ (j) (_ : j ≠ i), t j), a * b = b * a := by
    intro a ha
    refine comm_iSup_right (fun j => ⨆ (_ : j ≠ i), t j) a (fun j => ?_)
    exact comm_iSup_right (fun _ : j ≠ i => t j) a
      (fun hji b hb => (ht i).comm (ht j) (fun h => hji (hinj h).symm) a ha b hb)
  rcases (ht i).min _ inf_le_left (normalizer_inf (ht i).norm hRn) with h | h
  · exact h
  · exfalso
    apply hnab i
    have hle : t i ≤ ⨆ (j) (_ : j ≠ i), t j := h ▸ inf_le_right
    exact isMulCommutative_iff.2 fun a b => Subtype.ext (hcomm b.1 (b.2) a.1 (hle a.2) |>.symm)

theorem family_simple {N : Subgroup G} {ι : Type*} (t : ι → Subgroup G)
    (ht : ∀ i, NMin N (t i)) (hinj : Function.Injective t) (hsup : ⨆ i, t i = N) (i : ι) :
    IsSimpleGroup (t i) := by
  have : Nontrivial (t i) := (Subgroup.nontrivial_iff_ne_bot _).2 (ht i).ne_bot
  refine { eq_bot_or_eq_top_of_normal := fun K hK => ?_ }
  have claim : ∀ j, ∀ a ∈ t j, ∀ h ∈ K.map (t i).subtype, a * h * a⁻¹ ∈ K.map (t i).subtype := by
    intro j a ha h hh
    by_cases hji : j = i
    · subst hji
      obtain ⟨k, hk, rfl⟩ := hh
      exact ⟨⟨a, ha⟩ * k * ⟨a, ha⟩⁻¹, hK.conj_mem k hk ⟨a, ha⟩, rfl⟩
    · obtain ⟨k, hk, rfl⟩ := hh
      have hc := (ht j).comm (ht i) (fun h => hji (hinj h)) a ha k.1 k.2
      show a * k.1 * a⁻¹ ∈ _
      rw [hc, mul_inv_cancel_right]
      exact ⟨k, hk, rfl⟩
  have hn : N ≤ nz (K.map (t i).subtype) := by
    rw [← hsup]
    refine iSup_le fun j a ha => ?_
    exact mem_normalizer_of_conj (S := t j) (claim j) ha
  rcases (ht i).min _ (Subgroup.map_subtype_le K) hn with h | h
  · left
    rw [eq_bot_iff]
    intro x hx
    have : x.1 ∈ K.map (t i).subtype := ⟨x, hx, rfl⟩
    rw [h] at this
    exact Subgroup.mem_bot.2 (Subtype.ext (Subgroup.mem_bot.1 this))
  · right
    rw [eq_top_iff]
    intro x _
    have : x.1 ∈ K.map (t i).subtype := by rw [h]; exact x.2
    obtain ⟨y, hy, hyx⟩ := this
    have : y = x := Subtype.ext hyx
    rwa [← this]

theorem family_card {N : Subgroup G} {ι : Type*} [Fintype ι] (t : ι → Subgroup G)
    (ht : ∀ i, NMin N (t i)) (hinj : Function.Injective t)
    (hnab : ∀ i, ¬ IsMulCommutative (t i)) (hsup : ⨆ i, t i = N) :
    Nat.card N = ∏ i, Nat.card (t i) := by
  have hcomm : Pairwise fun i j : ι => ∀ x y : G, x ∈ t i → y ∈ t j → Commute x y :=
    fun i j hij x y hx hy => (ht i).comm (ht j) (fun h => hij (hinj h)) x hx y hy
  have hind := family_indep t ht hinj hnab
  have hinjc := Subgroup.injective_noncommPiCoprod_of_iSupIndep (hcomm := hcomm) hind
  have hr := Subgroup.noncommPiCoprod_range (hcomm := hcomm)
  rw [← hsup, ← hr]
  rw [← Nat.card_congr (MonoidHom.ofInjective hinjc).toEquiv, Nat.card_pi]


theorem exists_simple_factors [Finite G] (N : Subgroup G) [N.Normal] (hN : N ≠ ⊥)
    (hmin : ∀ M : Subgroup G, M.Normal → M ≤ N → M = ⊥ ∨ M = N)
    (hnab : ¬ IsMulCommutative N) :
    ∃ (n : ℕ) (T : Fin n → Subgroup G),
      (∀ i, T i ≤ N) ∧ (∀ i, IsSimpleGroup (T i)) ∧ (∀ i, ¬ IsMulCommutative (T i)) ∧
      (∀ i j, i ≠ j → ∀ a ∈ T i, ∀ b ∈ T j, a * b = b * a) ∧
      (⨆ i, T i) = N ∧ Nat.card N = ∏ i, Nat.card (T i) ∧
      (∀ (g : G) (i : Fin n), ∃ j, (T i).map (MulAut.conj g).toMonoidHom = T j) ∧
      (∀ i j, ∃ g : G, (T i).map (MulAut.conj g).toMonoidHom = T j) := by
  classical
  have hNn : N.Normal := inferInstance
  obtain ⟨T0, hT0⟩ := exists_NMin N hN
  let C : Set (Subgroup G) := Set.range fun g : G => cjSub g T0
  have hCmin : ∀ A ∈ C, NMin N A := by
    rintro A ⟨g, rfl⟩
    exact hT0.conj hNn g
  have hCcj : ∀ (A : C) (g : G), cjSub g A.1 ∈ C := by
    rintro ⟨A, h, rfl⟩ g
    exact ⟨g * h, (cj_cj _ _ _).symm⟩
  have hsupC : (⨆ A : C, A.1) = N := by
    have hKN : (⨆ A : C, A.1) ≤ N := iSup_le fun A => (hCmin A.1 A.2).le
    have hKnormal : (⨆ A : C, A.1).Normal := by
      refine ⟨fun x hx g => ?_⟩
      refine Subgroup.iSup_induction (fun A : C => A.1)
        (C := fun x => g * x * g⁻¹ ∈ ⨆ A : C, A.1) hx ?_ ?_ ?_
      · intro A y hy
        exact Subgroup.mem_iSup_of_mem (⟨cjSub g A.1, hCcj A g⟩ : C)
          (by rw [mem_cj]; simpa [mul_assoc] using hy)
      · simp
      · intro x y hx hy
        have := mul_mem hx hy
        convert this using 1
        group
    have hT0le : T0 ≤ ⨆ A : C, A.1 :=
      le_iSup_of_le (⟨T0, 1, cj_one T0⟩ : C) le_rfl
    rcases hmin _ hKnormal hKN with h | h
    · exact absurd (le_bot_iff.1 (h ▸ hT0le)) hT0.ne_bot
    · exact h
  have hCcomm : ∀ A B : C, A ≠ B → ∀ a ∈ A.1, ∀ b ∈ B.1, a * b = b * a := fun A B hne =>
    (hCmin A.1 A.2).comm (hCmin B.1 B.2) (fun h => hne (Subtype.ext h))
  have hall : (∀ A : C, IsMulCommutative A.1) ∨ ∀ A : C, ¬ IsMulCommutative A.1 := by
    by_cases h : ∃ A : C, IsMulCommutative A.1
    · left
      obtain ⟨A, hA⟩ := h
      intro B
      obtain ⟨g, hg⟩ := A.2
      obtain ⟨h, hh⟩ := B.2
      have : B.1 = cjSub (h * g⁻¹) A.1 := by
        rw [← hh, ← hg, cj_cj]; congr 1; group
      rw [this]
      exact cj_comm _ _ hA
    · right
      intro A hA
      exact h ⟨A, hA⟩
  have hnabC : ∀ A : C, ¬ IsMulCommutative A.1 := by
    rcases hall with h | h
    · exfalso
      apply hnab
      refine isMulCommutative_iff.2 fun a b => Subtype.ext ?_
      have ha : a.1 ∈ ⨆ A : C, A.1 := hsupC ▸ a.2
      have hb : b.1 ∈ ⨆ A : C, A.1 := hsupC ▸ b.2
      refine comm_iSup (fun A : C => A.1) (fun A B x hx y hy => ?_) _ ha _ hb
      by_cases hAB : A = B
      · subst hAB
        exact setLike_mul_comm hx hy
      · exact hCcomm A B hAB x hx y hy
    · exact h
  let e : C ≃ Fin (Nat.card C) := Finite.equivFin C
  let t : Fin (Nat.card C) → Subgroup G := fun i => (e.symm i).1
  have ht : ∀ i, NMin N (t i) := fun i => hCmin _ (e.symm i).2
  have hinj : Function.Injective t := fun i j h =>
    e.symm.injective (Subtype.ext h)
  have htnab : ∀ i, ¬ IsMulCommutative (t i) := fun i => hnabC _
  have htsup : (⨆ i, t i) = N :=
    (Equiv.iSup_comp (g := fun A : C => A.1) e.symm).trans hsupC
  have hconj : ∀ i j, ∃ g : G, cjSub g (t i) = t j := by
    intro i j
    obtain ⟨h1, h1'⟩ := (e.symm i).2
    obtain ⟨h2, h2'⟩ := (e.symm j).2
    refine ⟨h2 * h1⁻¹, ?_⟩
    show cjSub _ (e.symm i).1 = (e.symm j).1
    rw [← h1', ← h2', cj_cj]; congr 1; group
  refine ⟨Nat.card C, t, fun i => (ht i).le, fun i => family_simple t ht hinj htsup i, htnab,
    fun i j hij a ha b hb => (ht i).comm (ht j) (fun h => hij (hinj h)) a ha b hb,
    htsup, family_card t ht hinj htnab htsup, ?_, hconj⟩
  intro g i
  refine ⟨e ⟨cjSub g (t i), hCcj (e.symm i) g⟩, ?_⟩
  show cjSub g (e.symm i).1 = (e.symm (e _)).1
  rw [Equiv.symm_apply_apply]

end ShortestVectorLIP.ONanScott
