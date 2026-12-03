import ShortestVectorLIP.Groups.ONanScott.Prop21
import ShortestVectorLIP.Cited.GroupFacts
import Mathlib.Algebra.Group.Commutator
import Mathlib.Data.Finite.Perm
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.Solvable

/-!
# The group theory of Luks's simplicity test: Claims 1 and 2 and Step 7

E. M. Luks, *Computing the composition factors of a permutation group in polynomial time*,
Combinatorica 7 (1987) 87–99, §5, proof of Prop. 5.3 (pp. 96–98). Luks's test (Problem 5.2) runs on
a group `G` acting faithfully and primitively on `X`, `n = |X|`. Once Steps 1–4 have passed, `G`
has no regular normal subgroup (Lemma 4.3) and no proper normal subgroup of index `≤ n` (Step 3),
so by Prop. 2.1 (`Prop21.lean`) the action is in Case 2 or Case 3. This file proves the group
theory of the remaining steps:

* **Claim 1** (`claim1_core`): in Case 2 with `r > 1`, or Case 3 with `l > 1`, there are points
  `y, z, w` such that `H := ⟨G_xy, G_zw⟩ ≠ G`, and every block stabilizer `M ≥ H` of a faithful
  action of `G` in which every nontrivial normal subgroup is transitive has `2 |G : M| ≤ n`
  (Step 5 halts in `TEST_ACTION(G/H)`).
* **Claim 2** (`claim2_core`): in Case 3 with `l = 1`, an involution `σ` of a socle factor (it
  exists by the **Feit–Thompson theorem**, taken as the hypothesis `FeitThompson`) gives `y = σ x`
  with the same property for every `M ∋ σ`, unless some proper normal subgroup has index `≤ n`
  (Step 6 halts in `TEST_ACTION(Z_y)`).
* **Step 7** (`step7_core`): if the socle `N` is simple, `C_G(N) = 1` and no proper normal subgroup
  has index `≤ n`, then `G = N` by **Schreier's conjecture** (hypothesis `SchreierConjecture`).
* `pns_core`: the three combined, the case split that Luks's Steps 5–7 rest on.

The proof of Claim 1 follows Luks's argument, with one change of route proposed by the helper
kl-f4b and checked here: instead of applying Prop. 2.1 to the block action, it counts directly.
With `N = N_1 × ⋯ × N_m` (`N_c = T_c` in Case 2, the cell products in Case 3), `N ⊓ G_x =
∏ (N_c ⊓ G_x)`, it shows `|N_c ⊓ M| ≥ 2 |N_c ⊓ G_x|` for all `c` and concludes
`2^m |G : M| ≤ |X|` from `|G : M| = |N : N ⊓ M|` and `|X| = |N : N ⊓ G_x|`. It needs neither the
maximality of `M` nor its trivial core, only that `N ⊔ M = G`.
-/

namespace ShortestVectorLIP.ONanScott

open MulAction Pointwise

open scoped commutatorElement

section Family

variable {G : Type*} [Group G] {N : Subgroup G} {m : ℕ} {A : Fin m → Subgroup G}

/-- The coordinates of an element of `⨆ c, Q c`, where `Q c ≤ A c`, lie in the `Q c`. -/
theorem ProdSetup.crd_mem_of_mem_iSup [Finite G] (S : ProdSetup N A) (Q : Fin m → Subgroup G)
    (hQ : ∀ c, Q c ≤ A c) {g : G} (hg : g ∈ ⨆ c, Q c) (hgN : g ∈ N) (c : Fin m) :
    ((S.equiv.symm ⟨g, hgN⟩ c : A c) : G) ∈ Q c := by
  have hQN : (⨆ c, Q c) ≤ N := (iSup_mono hQ).trans S.sup.le
  revert hgN
  refine Subgroup.iSup_induction' Q (C := fun g _ => ∀ hgN : g ∈ N,
    ((S.equiv.symm ⟨g, hgN⟩ c : A c) : G) ∈ Q c) ?_ ?_ ?_ hg
  · intro c' t ht hgN
    have hA : t ∈ A c' := hQ c' ht
    have e : S.equiv.symm ⟨t, hgN⟩ = Pi.mulSingle c' ⟨t, hA⟩ := S.symm_single c' t hA
    rw [e]
    by_cases hcc : c = c'
    · subst hcc
      simpa using ht
    · rw [Pi.mulSingle_eq_of_ne hcc]
      exact Subgroup.one_mem _
  · intro hgN
    have e : (⟨1, hgN⟩ : N) = 1 := rfl
    rw [e, map_one]
    exact Subgroup.one_mem _
  · intro x y hx hy ihx ihy hxy
    have hxN : x ∈ N := hQN hx
    have hyN : y ∈ N := hQN hy
    have e : (⟨x * y, hxy⟩ : N) = ⟨x, hxN⟩ * ⟨y, hyN⟩ := rfl
    rw [e, map_mul]
    exact (Q c).mul_mem (ihx hxN) (ihy hyN)

/-- The factors of an internal direct product are independent. -/
theorem ProdSetup.iSupIndep' [Finite G] (S : ProdSetup N A) : iSupIndep A := by
  intro c
  rw [Subgroup.disjoint_def]
  intro g hg hg'
  have h1 := S.crd_eq_one c ⟨g, S.le c hg⟩ hg'
  rw [S.symm_single c g hg] at h1
  simpa using h1

/-- `|G : M| = |N : N ⊓ M|` for `N` normal with `N ⊔ M = G`. -/
theorem index_mul_card_inf_of_sup [Finite G] {M : Subgroup G} (hN : N.Normal) (hsup : N ⊔ M = ⊤) :
    M.index * Nat.card ↥(N ⊓ M) = Nat.card N := by
  have := hN
  have h1 : N.relIndex (N ⊔ M) = N.relIndex M := Subgroup.relIndex_sup_left M N
  rw [hsup, Subgroup.relIndex_top_right] at h1
  have h3 := Subgroup.card_mul_index N
  have h4 := Subgroup.card_mul_index M
  have h5 : N.relIndex M * Nat.card ↥(N ⊓ M) = Nat.card M := Subgroup.relIndex_mul_card N M
  rw [← h1] at h5
  have hne : N.index ≠ 0 := Subgroup.index_ne_zero_of_finite
  have key : N.index * Nat.card N = N.index * (M.index * Nat.card ↥(N ⊓ M)) := by
    rw [mul_comm N.index (Nat.card N), h3, ← h4, ← h5]; ring
  exact (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hne) key).symm

/-- If `G` permutes the factors transitively and `N ⊔ M = G`, then `M` permutes them
transitively. -/
theorem ProdSetup.exists_mem_map_eq (S : ProdSetup N A)
    (htr : ∀ c c', ∃ g : G, (A c).map (MulAut.conj g).toMonoidHom = A c') (hN : N.Normal)
    {M : Subgroup G} (hsup : N ⊔ M = ⊤) (c c' : Fin m) :
    ∃ h ∈ M, (A c).map (MulAut.conj h).toMonoidHom = A c' := by
  obtain ⟨g, hg⟩ := htr c c'
  obtain ⟨h, hh, n, hn, rfl⟩ := exists_eq_mul_of_sup_eq_top hN hsup g
  exact ⟨h, hh, by rw [← hg, ← map_conj_map, S.map_conj_of_mem hn]⟩

/-- All `A c ⊓ M` have the same order (they are conjugate under `M`). -/
theorem ProdSetup.card_inf_eq' (S : ProdSetup N A)
    (htr : ∀ c c', ∃ g : G, (A c).map (MulAut.conj g).toMonoidHom = A c') (hN : N.Normal)
    {M : Subgroup G} (hsup : N ⊔ M = ⊤) (c c' : Fin m) :
    Nat.card ↥(A c ⊓ M) = Nat.card ↥(A c' ⊓ M) := by
  obtain ⟨h, hh, hij⟩ := S.exists_mem_map_eq htr hN hsup c c'
  have heq : (A c ⊓ M).map (MulAut.conj h).toMonoidHom = A c' ⊓ M := by
    refine le_antisymm ?_ fun y hy => ?_
    · rintro _ ⟨a, ha, rfl⟩
      exact conj_mem_inf_of_map_eq hh hij ha
    · refine ⟨h⁻¹ * y * h, ⟨?_, ?_⟩, ?_⟩
      · have hy1 : y ∈ (A c).map (MulAut.conj h).toMonoidHom := by rw [hij]; exact hy.1
        exact (mem_cj (g := h) (T := A c)).1 hy1
      · exact M.mul_mem (M.mul_mem (M.inv_mem hh) hy.2) hh
      · simp [MulAut.conj_apply, mul_assoc]
  rw [← heq, Subgroup.card_map_of_injective (MulAut.conj h).injective]

/-- A proper subgroup has at most half the order. -/
theorem two_mul_card_le_of_lt [Finite G] {K L : Subgroup G} (h : K < L) :
    2 * Nat.card K ≤ Nat.card L := by
  obtain ⟨j, hj⟩ := Subgroup.card_dvd_of_le h.le
  have hL : 0 < Nat.card L := Nat.card_pos
  have hne : Nat.card L ≠ Nat.card K := fun e => h.ne (Subgroup.eq_of_le_of_card_ge h.le e.le)
  rcases Nat.lt_or_ge j 2 with hj2 | hj2
  · interval_cases j
    · rw [mul_zero] at hj; omega
    · rw [mul_one] at hj; exact absurd hj hne
  · calc 2 * Nat.card K ≤ j * Nat.card K := Nat.mul_le_mul_right _ hj2
      _ = Nat.card L := by rw [hj, mul_comm]

/-- An element mapping `B` onto itself by conjugation normalizes it. -/
theorem mem_normalizer_of_map_eq {B : Subgroup G} {g : G}
    (h : B.map (MulAut.conj g).toMonoidHom = B) : g ∈ Subgroup.normalizer (B : Set G) := by
  rw [Subgroup.mem_normalizer_iff]
  intro t
  constructor
  · intro ht
    rw [← h]
    exact ⟨t, ht, by simp [MulAut.conj_apply]⟩
  · intro ht
    have ht' : g * t * g⁻¹ ∈ B.map (MulAut.conj g).toMonoidHom := by rw [h]; exact ht
    have := (mem_cj (g := g) (T := B)).1 ht'
    simpa [mul_assoc] using this

end Family

section Engine

variable {G : Type*} [Group G] [Finite G] {X : Type*} [MulAction G X]
  [FaithfulSMul G X] [IsPretransitive G X] {N : Subgroup G} {m : ℕ} {A : Fin m → Subgroup G}

/-- **The counting core of Luk87's Claim 1.** Let `N = A 0 × ⋯ × A (m-1)` (`m ≥ 2`) be a
normal subgroup whose factors are permuted transitively by `G`, transitive on `X`, with
`N ⊓ G_x = ∏ (A c ⊓ G_x)` and `1 < A c ⊓ G_x < A c`. Then there are `y, z, w` with
`H := (G_x ⊓ G_y) ⊔ (G_z ⊓ G_w) ≠ G`, and every `M ≥ H` with `K ⊔ M = G` for all nontrivial normal
`K` has `2^m |G : M| ≤ |X|`. -/
theorem claim1_engine (hN : N.Normal) (hm : 2 ≤ m) (S : ProdSetup N A)
    (hconj : ∀ (g : G) (c : Fin m), ∃ c', (A c).map (MulAut.conj g).toMonoidHom = A c')
    (htr : ∀ c c', ∃ g : G, (A c).map (MulAut.conj g).toMonoidHom = A c')
    (x : X) (hsupx : N ⊔ stabilizer G x = ⊤)
    (hdec : N ⊓ stabilizer G x = ⨆ c, A c ⊓ stabilizer G x)
    (hlt : ∀ c, A c ⊓ stabilizer G x < A c) (hne : ∀ c, A c ⊓ stabilizer G x ≠ ⊥) :
    ∃ y z w : X, (stabilizer G x ⊓ stabilizer G y) ⊔ (stabilizer G z ⊓ stabilizer G w) ≠ ⊤ ∧
      ∀ M : Subgroup G,
        (stabilizer G x ⊓ stabilizer G y) ⊔ (stabilizer G z ⊓ stabilizer G w) ≤ M →
        (∀ K : Subgroup G, K.Normal → K ≠ ⊥ → K ⊔ M = ⊤) → 2 ^ m * M.index ≤ Nat.card X := by
  classical
  let c₁ : Fin m := ⟨0, by omega⟩
  let c₂ : Fin m := ⟨1, by omega⟩
  have hc12 : c₁ ≠ c₂ := by simp [c₁, c₂, Fin.ext_iff]
  have hind := S.iSupIndep'
  have hN0 : N ≠ ⊥ := fun h => hne c₁ (le_bot_iff.1 ((inf_le_left.trans (S.le c₁)).trans h.le))
  -- the point `y = v • x`, with `v ∈ A c₂` not fixing `x`
  obtain ⟨v, hvA, hvx⟩ := IsConcreteLE.exists_of_lt (hlt c₂)
  have hvx' : v • x ≠ x := fun h => hvx ⟨hvA, mem_stabilizer_iff.2 h⟩
  -- (a) `G_x ⊓ G_y` normalizes `A c₂`
  have key : ∀ τ ∈ stabilizer G x ⊓ stabilizer G (v • x),
      (A c₂).map (MulAut.conj τ).toMonoidHom = A c₂ := by
    intro τ hτ
    obtain ⟨c', hc'⟩ := hconj τ c₂
    suffices hcc : c' = c₂ by rw [hc', hcc]
    by_contra hcc
    have hτx : τ • x = x := mem_stabilizer_iff.1 hτ.1
    have hτy : τ • v • x = v • x := mem_stabilizer_iff.1 hτ.2
    have ha : τ * v⁻¹ * τ⁻¹ ∈ A c' := conj_mem_of_map_eq hc' ((A c₂).inv_mem hvA)
    have hwx : (τ * v⁻¹ * τ⁻¹ * v) • x = x := by
      have h1 : τ⁻¹ • v • x = v • x := by rw [inv_smul_eq_iff]; exact hτy.symm
      rw [mul_smul, mul_smul, mul_smul, h1, inv_smul_smul, hτx]
    have haN : τ * v⁻¹ * τ⁻¹ ∈ N := S.le c' ha
    have hvN : v ∈ N := S.le c₂ hvA
    have hwN : τ * v⁻¹ * τ⁻¹ * v ∈ N := N.mul_mem haN hvN
    have hwD : τ * v⁻¹ * τ⁻¹ * v ∈ ⨆ c, A c ⊓ stabilizer G x := by
      rw [← hdec]; exact ⟨hwN, mem_stabilizer_iff.2 hwx⟩
    have hcrd := S.crd_mem_of_mem_iSup (fun c => A c ⊓ stabilizer G x) (fun _ => inf_le_left)
      hwD hwN c₂
    have e1 : (⟨τ * v⁻¹ * τ⁻¹ * v, hwN⟩ : N) = ⟨τ * v⁻¹ * τ⁻¹, haN⟩ * ⟨v, hvN⟩ := rfl
    have e2 : ((S.equiv.symm ⟨τ * v⁻¹ * τ⁻¹, haN⟩ c₂ : A c₂) : G) = 1 :=
      S.crd_eq_one c₂ _ (Subgroup.mem_iSup_of_mem c' (Subgroup.mem_iSup_of_mem hcc ha))
    have e3 : S.equiv.symm ⟨v, hvN⟩ = Pi.mulSingle c₂ ⟨v, hvA⟩ := S.symm_single c₂ v hvA
    rw [e1, map_mul, Pi.mul_apply, Subgroup.coe_mul, e2, one_mul, e3, Pi.mulSingle_eq_same]
      at hcrd
    exact hvx' (mem_stabilizer_iff.1 hcrd.2)
  -- a nontrivial `u' ∈ A c₁ ⊓ G_x` and a point `p` it moves
  obtain ⟨⟨u', hu'A, hu'x⟩, hu'1⟩ := Subgroup.ne_bot_iff_exists_ne_one.1 (hne c₁)
  have hu'1' : u' ≠ 1 := fun h => hu'1 (Subtype.ext h)
  obtain ⟨p, hp⟩ : ∃ p : X, u' • p ≠ p := by
    by_contra hall
    apply hu'1'
    apply eq_of_smul_eq_smul (α := X)
    intro q
    rw [one_smul]
    by_contra hq
    exact hall ⟨q, hq⟩
  -- `s ∈ N` with `s⁻¹ • x = p`
  obtain ⟨g, hg⟩ := exists_smul_eq G x p
  obtain ⟨h, hh, s, hs, hgi⟩ := exists_eq_mul_of_sup_eq_top hN hsupx g⁻¹
  have hsx : s⁻¹ • x = p := by
    have e : g = s⁻¹ * h⁻¹ := by rw [← inv_inj, hgi]; group
    rw [← hg, e, mul_smul, mem_stabilizer_iff.1 (inv_mem hh)]
  -- the points `z = s • x`, `w = s • v • x` and the element `u = s u' s⁻¹`
  have huA : s * u' * s⁻¹ ∈ A c₁ := S.conj_T_of_mem hs c₁ u' hu'A
  have huz : (s * u' * s⁻¹) • s • x = s • x := by
    rw [mul_smul, mul_smul, inv_smul_smul, mem_stabilizer_iff.1 hu'x]
  have hux : (s * u' * s⁻¹) • x ≠ x := by
    intro h
    apply hp
    have hxp : x = s • p := by rw [← hsx, smul_inv_smul]
    rw [mul_smul, mul_smul, hsx] at h
    exact (smul_left_cancel_iff s).1 (h.trans hxp)
  have huw : (s * u' * s⁻¹) • s • v • x = s • v • x := by
    rw [mul_smul, mul_smul, inv_smul_smul, ← mul_smul u' v, S.comm c₁ c₂ hc12 u' hu'A v hvA,
      mul_smul, mem_stabilizer_iff.1 hu'x]
  -- `H ≤ N_G(A c₂) < G`
  let Nz := Subgroup.normalizer (A c₂ : Set G)
  have hxy_le : stabilizer G x ⊓ stabilizer G (v • x) ≤ Nz := fun τ hτ =>
    mem_normalizer_of_map_eq (key τ hτ)
  have hsNz : s ∈ Nz := mem_normalizer_of_map_eq (S.map_conj_of_mem hs c₂)
  have hzw_le : stabilizer G (s • x) ⊓ stabilizer G (s • v • x) ≤ Nz := by
    intro τ hτ
    have h1 : s⁻¹ * τ * s ∈ stabilizer G x ⊓ stabilizer G (v • x) := by
      refine ⟨mem_stabilizer_iff.2 ?_, mem_stabilizer_iff.2 ?_⟩
      · rw [mul_smul, mul_smul, mem_stabilizer_iff.1 hτ.1, inv_smul_smul]
      · rw [mul_smul, mul_smul, mem_stabilizer_iff.1 hτ.2, inv_smul_smul]
    have e : τ = s * (s⁻¹ * τ * s) * s⁻¹ := by group
    rw [e]
    exact Nz.mul_mem (Nz.mul_mem hsNz (hxy_le h1)) (Nz.inv_mem hsNz)
  have hNz : Nz ≠ ⊤ := by
    intro htop
    obtain ⟨g', hg'⟩ := htr c₂ c₁
    have hgN : g' ∈ Nz := by rw [htop]; exact Subgroup.mem_top g'
    have hle : A c₁ ≤ A c₂ := by
      rw [← hg']
      rintro _ ⟨t, ht, rfl⟩
      have := (Subgroup.mem_normalizer_iff.1 hgN t).1 ht
      simpa [MulAut.conj_apply] using this
    have hdis : Disjoint (A c₁) (A c₂) := hind.pairwiseDisjoint hc12
    have hA1 : A c₁ = ⊥ := hdis.eq_bot_of_le hle
    exact hne c₁ (by rw [hA1, bot_inf_eq])
  refine ⟨v • x, s • x, s • v • x, fun h => hNz (eq_top_iff.2 (h.ge.trans (sup_le hxy_le hzw_le))),
    fun M hM hK => ?_⟩
  have hsupM : N ⊔ M = ⊤ := hK N hN hN0
  -- `A c₁ ⊓ G_x < A c₁ ⊓ M`
  have hle1 : A c₁ ⊓ stabilizer G x ≤ A c₁ ⊓ M := by
    intro u0 hu0
    refine ⟨hu0.1, hM (Subgroup.mem_sup_left ⟨hu0.2, mem_stabilizer_iff.2 ?_⟩)⟩
    rw [← mul_smul, S.comm c₁ c₂ hc12 u0 hu0.1 v hvA, mul_smul,
      mem_stabilizer_iff.1 hu0.2]
  have huM : s * u' * s⁻¹ ∈ A c₁ ⊓ M :=
    ⟨huA, hM (Subgroup.mem_sup_right ⟨mem_stabilizer_iff.2 huz, mem_stabilizer_iff.2 huw⟩)⟩
  have hlt1 : A c₁ ⊓ stabilizer G x < A c₁ ⊓ M :=
    lt_of_le_of_ne hle1 fun h => hux (mem_stabilizer_iff.1 (h.ge huM).2)
  -- counting
  have hall_x : ∀ c, Nat.card ↥(A c ⊓ stabilizer G x) = Nat.card ↥(A c₁ ⊓ stabilizer G x) :=
    fun c => S.card_inf_eq' htr hN hsupx c c₁
  have hall_M : ∀ c, Nat.card ↥(A c ⊓ M) = Nat.card ↥(A c₁ ⊓ M) :=
    fun c => S.card_inf_eq' htr hN hsupM c c₁
  have h2 : 2 * Nat.card ↥(A c₁ ⊓ stabilizer G x) ≤ Nat.card ↥(A c₁ ⊓ M) :=
    two_mul_card_le_of_lt hlt1
  have hcardM : Nat.card ↥(⨆ c, A c ⊓ M) = Nat.card ↥(A c₁ ⊓ M) ^ m := by
    rw [card_iSup_of_iSupIndep (fun c => A c ⊓ M)
      (fun c c' h a ha b hb => S.comm c c' h a ha.1 b hb.1)
      (hind.mono fun _ => inf_le_left), Finset.prod_congr rfl fun c _ => hall_M c,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hcardx : Nat.card ↥(N ⊓ stabilizer G x) = Nat.card ↥(A c₁ ⊓ stabilizer G x) ^ m := by
    rw [hdec, card_iSup_of_iSupIndep (fun c => A c ⊓ stabilizer G x)
      (fun c c' h a ha b hb => S.comm c c' h a ha.1 b hb.1)
      (hind.mono fun _ => inf_le_left), Finset.prod_congr rfl fun c _ => hall_x c,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hleNM : Nat.card ↥(⨆ c, A c ⊓ M) ≤ Nat.card ↥(N ⊓ M) :=
    Subgroup.card_le_of_le (iSup_le fun c => inf_le_inf_right M (S.le c))
  have hiM := index_mul_card_inf_of_sup hN hsupM
  have hix := index_mul_card_inf_of_sup hN hsupx
  rw [index_stabilizer_of_transitive G x] at hix
  have hpow : 2 ^ m * Nat.card ↥(A c₁ ⊓ stabilizer G x) ^ m ≤ Nat.card ↥(A c₁ ⊓ M) ^ m := by
    rw [← mul_pow]; exact Nat.pow_le_pow_left h2 m
  have hpos : 0 < Nat.card ↥(N ⊓ stabilizer G x) := Nat.card_pos
  have hfin : 2 ^ m * M.index * Nat.card ↥(N ⊓ stabilizer G x) ≤
      Nat.card X * Nat.card ↥(N ⊓ stabilizer G x) := by
    calc 2 ^ m * M.index * Nat.card ↥(N ⊓ stabilizer G x)
        = M.index * (2 ^ m * Nat.card ↥(A c₁ ⊓ stabilizer G x) ^ m) := by rw [hcardx]; ring
      _ ≤ M.index * Nat.card ↥(A c₁ ⊓ M) ^ m := Nat.mul_le_mul_left _ hpow
      _ = M.index * Nat.card ↥(⨆ c, A c ⊓ M) := by rw [hcardM]
      _ ≤ M.index * Nat.card ↥(N ⊓ M) := Nat.mul_le_mul_left _ hleNM
      _ = Nat.card N := hiM
      _ = Nat.card X * Nat.card ↥(N ⊓ stabilizer G x) := hix.symm
  exact Nat.le_of_mul_le_mul_right hfin hpos

end Engine

section Cells

variable {G : Type*} [Group G] {N : Subgroup G} {r : ℕ} {T : Fin r → Subgroup G}

theorem cellGrp_le (hT : IsSimpleProduct N T) {l : ℕ} (β : Fin r → Fin l) (c : Fin l) :
    cellGrp T β c ≤ N :=
  iSup₂_le fun i _ => hT.le i

theorem le_cellGrp {l : ℕ} (β : Fin r → Fin l) (i : Fin r) : T i ≤ cellGrp T β (β i) :=
  le_iSup₂_of_le i rfl le_rfl

theorem iSup_cellGrp (hT : IsSimpleProduct N T) {l : ℕ} (β : Fin r → Fin l) :
    ⨆ c, cellGrp T β c = N := by
  refine le_antisymm (iSup_le (cellGrp_le hT β)) ?_
  rw [← hT.iSup_eq]
  exact iSup_le fun i => (le_cellGrp β i).trans (le_iSup (cellGrp T β) (β i))

/-- The cell products form an internal direct product decomposition of `N`. -/
theorem cell_prodSetup [Finite G] (hT : IsSimpleProduct N T) {l : ℕ} (β : Fin r → Fin l) :
    ProdSetup N (cellGrp T β) where
  le := cellGrp_le hT β
  comm c c' h a ha b hb := cellGrp_commute hT β h ha hb
  sup := iSup_cellGrp hT β
  card := by
    rw [← card_iSup_of_iSupIndep _ (fun c c' h a ha b hb => cellGrp_commute hT β h ha hb)
      (cellGrp_iSupIndep hT β), iSup_cellGrp hT β]

/-- Conjugation maps cells to cells (they are blocks). -/
theorem cellGrp_map_conj {H : Subgroup G} {k l : ℕ}
    {β : Fin r → Fin l} (h3 : IsCase3Data N T H k l β) (g : G) {σ : Equiv.Perm (Fin r)}
    (hσ : ∀ i, (T i).map (MulAut.conj g).toMonoidHom = T (σ i)) (i : Fin r) :
    (cellGrp T β (β i)).map (MulAut.conj g).toMonoidHom = cellGrp T β (β (σ i)) := by
  have hiff : ∀ j, β j = β i ↔ β (σ j) = β (σ i) := fun j =>
    ⟨fun h => h3.block g j i (σ j) (σ i) h (hσ j) (hσ i), fun h => h3.block g⁻¹ (σ j) (σ i) j i h
      (by rw [← hσ j, map_conj_map, inv_mul_cancel, map_conj_one])
      (by rw [← hσ i, map_conj_map, inv_mul_cancel, map_conj_one])⟩
  refine le_antisymm (Subgroup.map_le_iff_le_comap.2 (iSup₂_le fun j hj =>
    Subgroup.map_le_iff_le_comap.1 ?_)) (iSup₂_le fun j hj => ?_)
  · rw [hσ j]
    exact le_iSup₂_of_le (σ j) ((hiff j).1 hj) le_rfl
  · have hj' : β (σ.symm j) = β i := (hiff _).2 (by rw [Equiv.apply_symm_apply]; exact hj)
    have e := hσ (σ.symm j)
    rw [Equiv.apply_symm_apply] at e
    rw [← e]
    exact Subgroup.map_mono (le_iSup₂_of_le (σ.symm j) hj' le_rfl)

/-- Every cell is nonempty. -/
theorem IsCase3Data.exists_mem_cell {H : Subgroup G} {k l : ℕ} {β : Fin r → Fin l}
    (h3 : IsCase3Data N T H k l β) (c : Fin l) : ∃ i, β i = c := by
  have hpos : 0 < Nat.card {i // β i = c} := by rw [h3.card_cell c]; have := h3.one_lt; omega
  obtain ⟨⟨i, hi⟩⟩ := (Nat.card_pos_iff.1 hpos).1
  exact ⟨i, hi⟩

end Cells

section ClaimOne

/-- **Luk87, Claim 1** (group-theoretic core; p. 96). Suppose the action is in Case 2 of Prop. 2.1
with `r > 1`, or in Case 3 with `l > 1`. Then there are points `y, z, w` such that
`H = (G_x ⊓ G_y) ⊔ (G_z ⊓ G_w) ≠ G` and every subgroup `M ≥ H` with trivial normal core in which
every nontrivial normal subgroup `K` satisfies `K ⊔ M = G` has `2 |G : M| ≤ |X|`. -/
theorem claim1_core {G X : Type*} [Group G] [Finite G] [MulAction G X] [Finite X]
    [FaithfulSMul G X] [IsPreprimitive G X] (x : X) {N : Subgroup G} (hN : IsMinimalNormal N) {r : ℕ}
    {T : Fin r → Subgroup G} (hT : IsSimpleProduct N T)
    (hcase : (IsCase2 N T (stabilizer G x) ∧ 2 ≤ r) ∨
      ∃ k l β, IsCase3Data N T (stabilizer G x) k l β ∧ 2 ≤ l) :
    ∃ y z w : X, (stabilizer G x ⊓ stabilizer G y) ⊔ (stabilizer G z ⊓ stabilizer G w) ≠ ⊤ ∧
      ∀ M : Subgroup G,
        (stabilizer G x ⊓ stabilizer G y) ⊔ (stabilizer G z ⊓ stabilizer G w) ≤ M →
        M.normalCore = ⊥ → (∀ K : Subgroup G, K.Normal → K ≠ ⊥ → K ⊔ M = ⊤) →
        2 * M.index ≤ Nat.card X := by
  -- `X` has two points
  have hntX : Nontrivial X := by
    rcases hcase with ⟨h2, -⟩ | ⟨k, l, β, h3, hl⟩
    · obtain ⟨n, hnN, hnx⟩ := IsConcreteLE.exists_of_lt h2.2.1
      exact ⟨⟨n • x, x, fun h => hnx ⟨hnN, mem_stabilizer_iff.2 h⟩⟩⟩
    · have hr : 0 < r := by rw [h3.r_eq]; have := h3.one_lt; exact Nat.mul_pos (by omega) (by omega)
      have := hT.simple ⟨0, hr⟩
      obtain ⟨⟨t, htT⟩, ht1⟩ := exists_ne (1 : T ⟨0, hr⟩)
      refine ⟨⟨t • x, x, fun h => ht1 (Subtype.ext ?_)⟩⟩
      have hmem : t ∈ T ⟨0, hr⟩ ⊓ stabilizer G x := ⟨htT, mem_stabilizer_iff.2 h⟩
      rw [h3.inf_eq_bot hT] at hmem
      exact Subgroup.mem_bot.1 hmem
  have hH := isCoatom_stabilizer (G := G) x
  have hcore := normalCore_stabilizer_eq_bot (G := G) x
  have hsupx := sup_eq_top hH hcore hN.1 hN.2.1
  rcases hcase with ⟨h2, hr⟩ | ⟨k, l, β, h3, hl⟩
  · obtain ⟨y, z, w, hne, hM⟩ := claim1_engine hN.1 hr hT.prodSetup hT.conj hT.transitive x hsupx
      h2.2.2 (IsCase2.inf_lt hH hcore hN hT h2) (IsCase2.inf_ne_bot hH hcore hN hT h2)
    refine ⟨y, z, w, hne, fun M hHM _ hK => ?_⟩
    have := hM M hHM hK
    have h2r : 2 ≤ 2 ^ r := by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact (Nat.mul_le_mul_right _ h2r).trans this
  · have hcellconj : ∀ (g : G) (c : Fin l), ∃ c',
        (cellGrp T β c).map (MulAut.conj g).toMonoidHom = cellGrp T β c' := by
      intro g c
      obtain ⟨i, rfl⟩ := h3.exists_mem_cell c
      obtain ⟨σ, hσ⟩ := hT.exists_perm g
      exact ⟨_, cellGrp_map_conj h3 g hσ i⟩
    have hcelltr : ∀ c c', ∃ g : G,
        (cellGrp T β c).map (MulAut.conj g).toMonoidHom = cellGrp T β c' := by
      intro c c'
      obtain ⟨i, rfl⟩ := h3.exists_mem_cell c
      obtain ⟨j, rfl⟩ := h3.exists_mem_cell c'
      obtain ⟨g, hg⟩ := hT.transitive i j
      obtain ⟨σ, hσ⟩ := hT.exists_perm g
      have hσi : σ i = j := hT.injective ((hσ i).symm.trans hg)
      exact ⟨g, by rw [cellGrp_map_conj h3 g hσ i, hσi]⟩
    have hcellinf : ∀ c, N ⊓ stabilizer G x ⊓ cellGrp T β c = cellGrp T β c ⊓ stabilizer G x :=
      fun c => by rw [inf_right_comm, inf_eq_right.2 (cellGrp_le hT β c)]
    have hdec : N ⊓ stabilizer G x = ⨆ c, cellGrp T β c ⊓ stabilizer G x := by
      rw [h3.eq_iSup]
      exact iSup_congr hcellinf
    have hlt : ∀ c, cellGrp T β c ⊓ stabilizer G x < cellGrp T β c := by
      intro c
      obtain ⟨i, rfl⟩ := h3.exists_mem_cell c
      refine lt_of_le_of_ne inf_le_left fun h => ?_
      have := hT.simple i
      obtain ⟨⟨t, htT⟩, ht1⟩ := exists_ne (1 : T i)
      have ht : t ∈ cellGrp T β (β i) ⊓ stabilizer G x := h.ge (le_cellGrp β i htT)
      have hmem : t ∈ T i ⊓ stabilizer G x := ⟨htT, ht.2⟩
      rw [h3.inf_eq_bot hT] at hmem
      exact ht1 (Subtype.ext (Subgroup.mem_bot.1 hmem))
    have hne : ∀ c, cellGrp T β c ⊓ stabilizer G x ≠ ⊥ := by
      intro c h0
      obtain ⟨i, hi⟩ := h3.exists_mem_cell c
      have hc := h3.diag_card c i hi
      rw [hcellinf c, h0, Subgroup.card_bot] at hc
      have := hT.simple i
      have h1 : 1 < Nat.card (T i) := Finite.one_lt_card
      omega
    obtain ⟨y, z, w, hne', hM⟩ := claim1_engine hN.1 hl (cell_prodSetup hT β) hcellconj hcelltr
      x hsupx hdec hlt hne
    refine ⟨y, z, w, hne', fun M hHM _ hK => ?_⟩
    have := hM M hHM hK
    have h2l : 2 ≤ 2 ^ l := by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ l := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact (Nat.mul_le_mul_right _ h2l).trans this

end ClaimOne

section Arith

/-- `(q + 1)! ≤ (q + 1)^q`. -/
theorem factorial_succ_le_pow (q : ℕ) : (q + 1).factorial ≤ (q + 1) ^ q := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.factorial_succ, pow_succ, mul_comm ((q + 1 + 1) ^ q)]
    exact Nat.mul_le_mul_left _ (ih.trans (Nat.pow_le_pow_left (by omega) q))

end Arith

section PermHom

variable {G : Type*} [Group G] {N : Subgroup G} {r : ℕ} {T : Fin r → Subgroup G}

/-- The action of `G` on the factors of a simple product, as a homomorphism to `Sym(r)`. -/
noncomputable def IsSimpleProduct.permHom (hT : IsSimpleProduct N T) : G →* Equiv.Perm (Fin r) where
  toFun g := Classical.choose (hT.exists_perm g)
  map_one' := by
    refine Equiv.ext fun i => ?_
    have h := Classical.choose_spec (hT.exists_perm 1) i
    rw [map_conj_one] at h
    exact (hT.injective h).symm
  map_mul' g₁ g₂ := by
    refine Equiv.ext fun i => ?_
    have h1 := Classical.choose_spec (hT.exists_perm (g₁ * g₂)) i
    have h2 := Classical.choose_spec (hT.exists_perm g₂) i
    have h3 := Classical.choose_spec (hT.exists_perm g₁) (Classical.choose (hT.exists_perm g₂) i)
    rw [← map_conj_map, h2, h3] at h1
    exact (hT.injective h1).symm

theorem IsSimpleProduct.map_permHom (hT : IsSimpleProduct N T) (g : G) (i : Fin r) :
    (T i).map (MulAut.conj g).toMonoidHom = T (hT.permHom g i) :=
  Classical.choose_spec (hT.exists_perm g) i

/-- The kernel of the action on the factors has index at most `r!`. -/
theorem IsSimpleProduct.index_ker_permHom_le [Finite G] (hT : IsSimpleProduct N T) :
    hT.permHom.ker.index ≤ r.factorial := by
  rw [Subgroup.index_ker]
  calc Nat.card (Set.range hT.permHom) ≤ Nat.card (Equiv.Perm (Fin r)) :=
        Finite.card_subtype_le _
    _ = r.factorial := by rw [Nat.card_perm, Nat.card_eq_fintype_card, Fintype.card_fin]

end PermHom

section ClaimTwo

/-- **Luk87, Claim 2** (group-theoretic core; p. 97). Suppose the action is in Case 3 of Prop. 2.1
with `l = 1` (so `|X| = |T|^{r-1}`), and no proper normal subgroup has index `≤ |X|` (Step 3 has
passed). By the Feit–Thompson theorem a socle factor contains an involution `σ`; it moves `x`, and
every subgroup `M ∋ σ` in which every nontrivial normal subgroup `K` satisfies `K ⊔ M = G` has
`2 |G : M| ≤ |X|`. -/
theorem claim2_core (hFT : FeitThompson) {G X : Type} [Group G] [Finite G] [MulAction G X]
    [Finite X] [FaithfulSMul G X] [IsPreprimitive G X] (x : X) {N : Subgroup G}
    (hN : IsMinimalNormal N) {r : ℕ} {T : Fin r → Subgroup G} (hT : IsSimpleProduct N T)
    (hcase : ∃ k β, IsCase3Data N T (stabilizer G x) k 1 β)
    (h3 : ∀ K : Subgroup G, K.Normal → K.index ≤ Nat.card X → K = ⊤) :
    ∃ σ : G, σ • x ≠ x ∧ σ • σ • x = x ∧ ∀ M : Subgroup G, σ ∈ M → M.normalCore = ⊥ →
      (∀ K : Subgroup G, K.Normal → K ≠ ⊥ → K ⊔ M = ⊤) → 2 * M.index ≤ Nat.card X := by
  obtain ⟨k, β, hc3⟩ := hcase
  have hrk : r = k := by rw [hc3.r_eq, mul_one]
  have hr2 : 2 ≤ r := by have := hc3.one_lt; omega
  let i0 : Fin r := ⟨0, by omega⟩
  let i1 : Fin r := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  -- an involution in `T i0` (Feit–Thompson and Cauchy)
  have hsimp := hT.simple i0
  have heven : 2 ∣ Nat.card (T i0) := by
    by_contra hodd
    have hodd' : Odd (Nat.card (T i0)) := Nat.odd_iff.2 (Nat.two_dvd_ne_zero.1 hodd)
    have hsol := hFT (T i0) hodd'
    exact hT.nonabelian i0 (isMulCommutative_iff.2 ((IsSimpleGroup.comm_iff_isSolvable).2 hsol))
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨⟨σ, hσT⟩, hσ2⟩ := exists_prime_orderOf_dvd_card' 2 heven
  have hσsq : σ * σ = 1 := by
    have h := pow_orderOf_eq_one (⟨σ, hσT⟩ : T i0)
    rw [hσ2, pow_two] at h
    exact congrArg Subtype.val h
  have hσ1 : σ ≠ 1 := by
    intro h
    have h' : (⟨σ, hσT⟩ : T i0) = 1 := Subtype.ext h
    rw [h', orderOf_one] at hσ2
    omega
  have hσx : σ • x ≠ x := by
    intro h
    have hmem : σ ∈ T i0 ⊓ stabilizer G x := ⟨hσT, mem_stabilizer_iff.2 h⟩
    rw [hc3.inf_eq_bot hT] at hmem
    exact hσ1 (Subgroup.mem_bot.1 hmem)
  have hntX : Nontrivial X := ⟨⟨σ • x, x, hσx⟩⟩
  refine ⟨σ, hσx, by rw [← mul_smul, hσsq, one_smul], fun M hσM _ hK => ?_⟩
  have hsupM : N ⊔ M = ⊤ := hK N hN.1 hN.2.1
  -- every factor meets `M` nontrivially, so `|N ⊓ M| ≥ 2^r`
  have hTM : ∀ i, T i ⊓ M ≠ ⊥ := by
    intro i hbot
    obtain ⟨g, hg, hgi⟩ := hT.exists_mem_map_eq hN.1 hsupM i0 i
    have hmem : g * σ * g⁻¹ ∈ T i ⊓ M := conj_mem_inf_of_map_eq hg hgi ⟨hσT, hσM⟩
    rw [hbot, Subgroup.mem_bot, conj_eq_one_iff] at hmem
    exact hσ1 hmem
  have hprod : 2 ^ r ≤ Nat.card ↥(N ⊓ M) := by
    calc 2 ^ r = ∏ _i : Fin r, 2 := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ ∏ i, Nat.card ↥(T i ⊓ M) :=
          Finset.prod_le_prod fun i _ => (Subgroup.one_lt_card_iff_ne_bot _).2 (hTM i)
      _ = Nat.card ↥(⨆ i, T i ⊓ M) :=
          (card_iSup_of_iSupIndep (fun i => T i ⊓ M)
            (fun i j h a ha b hb => hT.commute i j h a ha.1 b hb.1)
            (hT.iSupIndep.mono fun _ => inf_le_left)).symm
      _ ≤ Nat.card ↥(N ⊓ M) := Subgroup.card_le_of_le (iSup_le fun i => inf_le_inf_right M (hT.le i))
  -- the order formulas
  have hiM := index_mul_card_inf_of_sup hN.1 hsupM
  have hNc := hT.card_eq_pow i0
  have hX : Nat.card X * Nat.card (T i0) = Nat.card (T i0) ^ r := by
    have := hc3.index_mul (isCoatom_stabilizer x) (normalCore_stabilizer_eq_bot x) hN hT i0
    rwa [index_stabilizer_of_transitive G x, pow_one] at this
  set t := Nat.card (T i0) with ht
  have htpos : 0 < t := Nat.card_pos
  have hXpos : 0 < Nat.card X := Nat.card_pos
  by_contra hbig
  have hbig' : Nat.card X < 2 * M.index := not_le.1 hbig
  obtain ⟨q, hq⟩ : ∃ q, r = q + 1 := ⟨r - 1, by omega⟩
  -- `2^q < t`
  have h2M : 2 ^ r * M.index ≤ Nat.card X * t := by
    calc 2 ^ r * M.index ≤ Nat.card ↥(N ⊓ M) * M.index := Nat.mul_le_mul_right _ hprod
      _ = Nat.card N := by rw [mul_comm]; exact hiM
      _ = t ^ r := hNc
      _ = Nat.card X * t := hX.symm
  have hqt : 2 ^ q < t := by
    have h1 : 2 ^ q * Nat.card X < t * Nat.card X := by
      calc 2 ^ q * Nat.card X < 2 ^ q * (2 * M.index) := Nat.mul_lt_mul_of_pos_left hbig'
            (by positivity)
        _ = 2 ^ r * M.index := by rw [hq, pow_succ]; ring
        _ ≤ Nat.card X * t := h2M
        _ = t * Nat.card X := mul_comm _ _
    exact Nat.lt_of_mul_lt_mul_right h1
  -- `|X| = t^q ≥ r!`
  have hXq : Nat.card X = t ^ q := by
    have h1 : Nat.card X * t = t ^ q * t := by rw [hX, hq, pow_succ]
    exact Nat.eq_of_mul_eq_mul_right htpos h1
  have hfac : r.factorial ≤ Nat.card X := by
    rw [hXq, hq]
    refine (factorial_succ_le_pow q).trans (Nat.pow_le_pow_left ?_ q)
    have := Nat.lt_two_pow_self (n := q)
    omega
  -- the kernel of the action on the factors contradicts Step 3
  have hK := h3 hT.permHom.ker hT.permHom.normal_ker (hT.index_ker_permHom_le.trans hfac)
  obtain ⟨g, hg⟩ := hT.transitive i0 i1
  have hgK : g ∈ hT.permHom.ker := by rw [hK]; exact Subgroup.mem_top g
  have hfix : hT.permHom g i0 = i0 := by
    rw [MonoidHom.mem_ker] at hgK
    rw [hgK]
    rfl
  have e := hT.map_permHom g i0
  rw [hfix, hg] at e
  exact hi01 (hT.injective e).symm

end ClaimTwo

section StepSeven

variable {G : Type*} [Group G]

/-- A finite group that is not perfect has a normal subgroup of prime index. -/
theorem exists_normal_prime_index [Finite G] (h : commutator G ≠ ⊤) :
    ∃ K : Subgroup G, K.Normal ∧ K.index.Prime := by
  classical
  obtain ⟨K, ⟨hKn, hKc, hKt⟩, hmax⟩ := (wellFounded_gt (α := Subgroup G)).has_min
    {L : Subgroup G | L.Normal ∧ commutator G ≤ L ∧ L ≠ ⊤}
    ⟨commutator G, inferInstance, le_rfl, h⟩
  have := hKn
  have hcomm : ∀ g₁ g₂ : G, (g₁ * g₂)⁻¹ * (g₂ * g₁) ∈ K := by
    intro g₁ g₂
    have hc : ⁅g₂⁻¹, g₁⁻¹⁆ ∈ commutator G :=
      Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
    have e : (g₁ * g₂)⁻¹ * (g₂ * g₁) = ⁅g₂⁻¹, g₁⁻¹⁆ := by rw [commutatorElement_def]; group
    rw [e]
    exact hKc hc
  have hQ : 1 < Nat.card (G ⧸ K) := by
    rw [← Subgroup.index_eq_card]
    have h0 : K.index ≠ 0 := Subgroup.index_ne_zero_of_finite
    have h1 : K.index ≠ 1 := fun e => hKt (Subgroup.index_eq_one.1 e)
    omega
  have hp : (Nat.card (G ⧸ K)).minFac.Prime := Nat.minFac_prime (by omega)
  have : Fact (Nat.card (G ⧸ K)).minFac.Prime := ⟨hp⟩
  obtain ⟨a, ha⟩ := exists_prime_orderOf_dvd_card' (G := G ⧸ K) _ (Nat.minFac_dvd _)
  let L := (Subgroup.zpowers a).comap (QuotientGroup.mk' K)
  have hLn : L.Normal := by
    refine ⟨fun l hl g => ?_⟩
    show QuotientGroup.mk' K (g * l * g⁻¹) ∈ Subgroup.zpowers a
    have e : QuotientGroup.mk' K (g * l * g⁻¹) = QuotientGroup.mk' K l := by
      rw [QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq]
      have := hcomm (g * l) g⁻¹
      have e' : (g * l * g⁻¹)⁻¹ * (g⁻¹ * (g * l)) = (g * l * g⁻¹)⁻¹ * l := by group
      rwa [e'] at this
    rw [e]
    exact hl
  have hKL : K ≤ L := fun k hk => by
    show QuotientGroup.mk' K k ∈ Subgroup.zpowers a
    rw [QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff k).2 hk]
    exact Subgroup.one_mem _
  have hLtop : L = ⊤ := by
    by_contra hLt
    have hLK : ¬ K < L := hmax L ⟨hLn, hKc.trans hKL, hLt⟩
    have hLeq : L = K := (eq_of_le_of_not_lt hKL hLK).symm
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective K a
    have hgL : g ∈ L := Subgroup.mem_zpowers _
    rw [hLeq] at hgL
    rw [QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff g).2 hgL, orderOf_one] at ha
    exact hp.one_lt.ne ha
  have hza : Subgroup.zpowers a = ⊤ := by
    rw [eq_top_iff]
    intro q _
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective K q
    have hgL : g ∈ L := by rw [hLtop]; exact Subgroup.mem_top g
    exact hgL
  refine ⟨K, hKn, ?_⟩
  rw [Subgroup.index_eq_card, ← Subgroup.card_top (G := G ⧸ K), ← hza, Nat.card_zpowers, ha]
  exact hp

/-- A prime dividing the order of a group acting faithfully on `X` is at most `|X|`. -/
theorem prime_le_card_of_dvd [Finite G] {X : Type*} [MulAction G X] [Finite X] [FaithfulSMul G X]
    {p : ℕ} (hp : p.Prime) (hdvd : p ∣ Nat.card G) : p ≤ Nat.card X := by
  have hinj : Function.Injective (MulAction.toPermHom G X) := fun g₁ g₂ h =>
    eq_of_smul_eq_smul fun y => by
      have := congrArg (fun σ : Equiv.Perm X => σ y) h
      simpa using this
  have h1 : Nat.card G ∣ (Nat.card X).factorial := by
    rw [← Nat.card_perm]
    have := Subgroup.card_subgroup_dvd_card (MulAction.toPermHom G X).range
    rwa [← Nat.card_congr (MonoidHom.ofInjective hinj).toEquiv] at this
  exact (Nat.Prime.dvd_factorial hp).1 (hdvd.trans h1)

/-- Under "no proper normal subgroup of index `≤ |X|`" (Luk87 Step 3), a group acting faithfully on
`X` is perfect (Luk87 p. 97: a maximal normal subgroup containing `G′` would have prime index
`≤ n`). -/
theorem commutator_eq_top [Finite G] {X : Type*} [MulAction G X] [Finite X] [FaithfulSMul G X]
    (hidx : ∀ K : Subgroup G, K.Normal → K ≠ ⊤ → Nat.card X < K.index) : commutator G = ⊤ := by
  by_contra h
  obtain ⟨K, hKn, hKp⟩ := exists_normal_prime_index h
  have hKt : K ≠ ⊤ := fun e => by rw [e, Subgroup.index_top] at hKp; exact Nat.not_prime_one hKp
  have := hidx K hKn hKt
  have := prime_le_card_of_dvd (X := X) hKp (Subgroup.index_dvd_card K)
  omega

/-- **Luk87, Step 7** (p. 97–98). If `G` acts faithfully on `X`, has no proper normal subgroup of
index `≤ |X|`, and has a simple normal subgroup `N` with `C_G(N) = 1`, then `G = N`, by Schreier's
conjecture: `G` embeds in `Aut(N)` with `G/N ↪ Out(N)` solvable, and `G` is perfect. -/
theorem step7_core (hS : SchreierConjecture) {G X : Type} [Group G] [Finite G] [MulAction G X]
    [Finite X] [FaithfulSMul G X] (hidx : ∀ K : Subgroup G, K.Normal → K ≠ ⊤ → Nat.card X < K.index)
    {N : Subgroup G} (hN : N.Normal) (hsimp : IsSimpleGroup N)
    (hC : Subgroup.centralizer (N : Set G) = ⊥) : N = ⊤ := by
  have hperf := commutator_eq_top (X := X) hidx
  have hds : ∀ n, Subgroup.derivedSeries G n = ⊤ := by
    intro n
    induction n with
    | zero => exact Subgroup.derivedSeries_zero G
    | succ n ih => rw [Subgroup.derivedSeries_succ, ih]; exact hperf
  obtain ⟨n, hn⟩ := (Group.isSolvable_def _).1 (hS N)
  have hψ : ∀ g, (QuotientGroup.mk' (MulAut.conj : N →* MulAut N).range)
      (MulAut.conjNormal (H := N) g) = 1 := by
    intro g
    have h1 := Subgroup.map_derivedSeries_le_derivedSeries
      ((QuotientGroup.mk' (MulAut.conj : N →* MulAut N).range).comp (MulAut.conjNormal (H := N))) n
    rw [hds n, hn] at h1
    exact Subgroup.mem_bot.1 (h1 ⟨g, Subgroup.mem_top g, rfl⟩)
  rw [eq_top_iff]
  intro g _
  have hg : MulAut.conjNormal (H := N) g ∈ (MulAut.conj : N →* MulAut N).range := by
    have := hψ g
    rwa [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at this
  obtain ⟨n₀, hn₀⟩ := hg
  have hc : (n₀ : G)⁻¹ * g ∈ Subgroup.centralizer (N : Set G) := by
    rw [Subgroup.mem_centralizer_iff]
    intro h hh
    have e := congrArg (fun φ : MulAut N => ((φ ⟨h, hh⟩ : N) : G)) hn₀
    simp only [MulAut.conj_apply, Subgroup.coe_mul, Subgroup.coe_inv,
      MulAut.conjNormal_apply] at e
    calc h * ((n₀ : G)⁻¹ * g) = (n₀ : G)⁻¹ * ((n₀ : G) * h * (n₀ : G)⁻¹) * g := by group
      _ = (n₀ : G)⁻¹ * (g * h * g⁻¹) * g := by rw [e]
      _ = (n₀ : G)⁻¹ * g * h := by group
  rw [hC, Subgroup.mem_bot, inv_mul_eq_one] at hc
  rw [← hc]
  exact n₀.2

end StepSeven

section PNS

/-- **The case split of Luk87's Steps 5–7** (`pns_core`). Let `G` act faithfully and primitively
on `X` (`|X| ≥ 2`), with no regular nontrivial normal subgroup (Step 4 and Lemma 4.3) and no proper
normal subgroup of index `≤ |X|` (Step 3). Then for every point `x`: `G` is simple (Step 7), or
Step 5 halts on some `(y, z, w)` (Claim 1), or Step 6 halts on some `y ≠ x` (Claim 2). -/
theorem pns_core (hFT : FeitThompson) (hS : SchreierConjecture) {G : Type} [Group G] [Finite G]
    {X : Type} [MulAction G X] [Finite X] [Nontrivial X] [FaithfulSMul G X] [IsPreprimitive G X]
    (hreg : ∀ N : Subgroup G, N.Normal → N ≠ ⊥ → ∃ x : X, N ⊓ stabilizer G x ≠ ⊥)
    (hidx : ∀ K : Subgroup G, K.Normal → K ≠ ⊤ → Nat.card X < K.index) (x : X) :
    IsSimpleGroup G ∨
    (∃ y z w : X, (stabilizer G x ⊓ stabilizer G y) ⊔ (stabilizer G z ⊓ stabilizer G w) ≠ ⊤ ∧
      ∀ M : Subgroup G,
        (stabilizer G x ⊓ stabilizer G y) ⊔ (stabilizer G z ⊓ stabilizer G w) ≤ M →
        M.normalCore = ⊥ → (∀ K : Subgroup G, K.Normal → K ≠ ⊥ → K ⊔ M = ⊤) →
        2 * M.index ≤ Nat.card X) ∨
    (∃ y : X, y ≠ x ∧ ∀ M : Subgroup G, stabilizer G ({x, y} : Set X) ≤ M →
      M.normalCore = ⊥ → (∀ K : Subgroup G, K.Normal → K ≠ ⊥ → K ⊔ M = ⊤) →
      2 * M.index ≤ Nat.card X) := by
  rcases prop21_action (G := G) (X := X) with ⟨N, hN, hN0, hreg1⟩ | ⟨N, r, T, hN, -, hT, hc⟩
  · obtain ⟨x', hx'⟩ := hreg N hN hN0
    exact absurd (hreg1 x') hx'
  have hr0 : r ≠ 0 := by
    rintro rfl
    apply hN.2.1
    rw [← hT.iSup_eq]
    exact iSup_of_empty _
  have h3' : ∀ K : Subgroup G, K.Normal → K.index ≤ Nat.card X → K = ⊤ := fun K hK hle => by
    by_contra hne
    exact absurd (hidx K hK hne) (not_lt.2 hle)
  rcases hc with h2 | h3
  · rcases Nat.lt_or_ge r 2 with hr | hr
    · -- Step 7: the socle is simple
      left
      have hr1 : r = 1 := by omega
      subst hr1
      have hT0 : T 0 = N := by
        have := hT.iSup_eq
        rwa [iSup_unique] at this
      have := hT.simple 0
      have hsimpN : IsSimpleGroup N := (MulEquiv.subgroupCongr hT0).symm.isSimpleGroup
      have h0 : N ⊓ stabilizer G x ≠ ⊥ := bot_lt_iff_ne_bot.1 (h2 x).1
      have hC := centralizer_eq_bot (isCoatom_stabilizer x) (normalCore_stabilizer_eq_bot x) hN h0
      have hNtop := step7_core (X := X) hS hidx hN.1 hsimpN hC
      exact (Subgroup.topEquiv.symm.trans (MulEquiv.subgroupCongr hNtop.symm)).isSimpleGroup
    · right; left
      exact claim1_core x hN hT (Or.inl ⟨h2 x, hr⟩)
  · obtain ⟨k, l, β, hd⟩ := h3 x
    rcases Nat.lt_or_ge l 2 with hl | hl
    · have hl0 : l ≠ 0 := by
        rintro rfl
        exact hr0 (by rw [hd.r_eq, mul_zero])
      obtain rfl : l = 1 := by omega
      right; right
      obtain ⟨σ, hσx, hσσ, hσM⟩ := claim2_core hFT x hN hT ⟨k, β, hd⟩ h3'
      refine ⟨σ • x, hσx, fun M hM hcore hK => hσM M (hM ?_) hcore hK⟩
      rw [mem_stabilizer_iff, Set.smul_set_insert, Set.smul_set_singleton, hσσ, Set.pair_comm]
    · right; left
      exact claim1_core x hN hT (Or.inr ⟨k, l, β, hd, hl⟩)

end PNS

end ShortestVectorLIP.ONanScott
