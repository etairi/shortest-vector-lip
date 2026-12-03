/-
Upstream: AxiomMath/LeanEval-solutions (https://github.com/AxiomMath/LeanEval-solutions),
released under the Apache License 2.0. The upstream file carries no per-file copyright notice.
-/
import ShortestVectorLIP.Groups.ONanScott.ProdSetup
import ShortestVectorLIP.Groups.ONanScott.Scott

/-!
# O'Nan–Scott core: the point stabilizer of a minimal normal subgroup (vendored)

This file is **vendored** (copied and adapted) from

* repository: `AxiomMath/LeanEval-solutions` (https://github.com/AxiomMath/LeanEval-solutions),
  commit `0d9be0a3aaad5d3c5479e7ea883224f9e040e07c` (2026-12-01),
* path: `cfsg/LeanEval/NikolovSegal/Inputs/RelComm/Gens/fpp/OnanScott.lean`,
* license: Apache License 2.0 (the upstream `LICENSE`).

**Modifications** (2026-12-02, for the Lean v4.36.0 / Mathlib `fc4f59e` build of this repository):

1. The `module` header, `public import` and `@[expose] public section` are replaced by plain
   `import`s (this package does not use the module system); the upstream imports `…Gens.fpp.Proj`
   and `…Gens.Scott` become the vendored `ShortestVectorLIP.Groups.ONanScott.ProdSetup` and
   `ShortestVectorLIP.Groups.ONanScott.Scott`.
2. The namespace `NikolovSegal.RelComm` is replaced by `ShortestVectorLIP.ONanScott`.
3. For this toolchain, where `Subgroup.Normal` is a class: in `conj_mem_N`,
   `Subgroup.Normal.conj_mem inferInstance` is written `(inferInstance : N.Normal).conj_mem`.
4. Linter fixes for this toolchain (no statement changed): `omit [Finite G] in` before ten
   lemmas that do not use finiteness; `haveI` → `have` (two places); five `change` steps that do
   not change the goal are removed; the deprecated `if_pos`/`if_neg` are written
   `ite_eq_left`/`ite_eq_right`; unused binder names are prefixed with `_` (`le_projP`, and the
   hypothesis `hNK` of `projP_cases`, now `_hNK`).
5. The module docstring is rewritten. No statement is changed.

## Content

Setting: `K` a maximal subgroup of a finite group `G`, `N = T₁ × ⋯ × T_m` a minimal normal subgroup
(nonabelian simple factors permuted by conjugation) with `N ⊄ K` and `H := N ⊓ K ≠ ⊥` (the point
stabilizer of `N` in the action on `G/K`). This is the argument of Dixon–Mortimer, *Permutation
Groups*, proof of Thm. 4.6A, with `G` in place of the normalizer of `N` in `Sym(Ω)`.

* `eq_or_eq_of_kinv`: a `K`-invariant subgroup between `H` and `N` is `H` or `N`.
* `not_T_le_inf`: no factor `T i` lies in `H`.
* `projP_cases`: `P := ∏ πᵢ(H)` is `H` (`H = ∏ (H ∩ T i)`, product type) or `N` (`H` subdirect).
* `RelD`, `blockInv_of_rel`, `case_sub`, `case_diag`: in the subdirect case the relation
  "coordinates vanish together" gives `K`-invariant (hence `G`-invariant) blocks of factors, and
  `H` is the product of its intersections with the block products (Scott's lemma).
* `onanScott_group`: the assembled dichotomy (full diagonal, or product over `≥ 2` blocks).
Used for Luks's Prop. 2.1 (`Groups/ONanScott/Prop21.lean`).
-/

namespace ShortestVectorLIP.ONanScott

universe u

/-- The subgroup `∏_{i ∈ B⁻¹ c} T i` for a block `c`. -/
def blockGrp {G : Type u} [Group G] {n b : ℕ} (T : Fin n → Subgroup G) (β : Fin n → Fin b)
    (c : Fin b) : Subgroup G :=
  ⨆ (i : Fin n) (_ : β i = c), T i

section Abstract

variable {G : Type u} [Group G] {K N : Subgroup G}

theorem le_normalizer_of_inv {B A : Subgroup G} (hA : ∀ g ∈ B, ∀ a ∈ A, g * a * g⁻¹ ∈ A) :
    B ≤ Subgroup.normalizer (A : Set G) := Subgroup.le_normalizer_iff.2 hA

theorem le_or_normal_of_isCoatom (hK : IsCoatom K) {A : Subgroup G}
    (hA : ∀ k ∈ K, ∀ a ∈ A, k * a * k⁻¹ ∈ A) : A ≤ K ∨ A.Normal := by
  rcases (le_normalizer_of_inv hA).eq_or_lt with h | h
  · left; exact fun a ha => h ▸ Subgroup.le_normalizer ha
  · right; exact Subgroup.normalizer_eq_top_iff.1 (hK.2 _ h)

theorem normal_of_inv (hK : IsCoatom K) (hNK : ¬ N ≤ K) {A : Subgroup G}
    (hAK : ∀ k ∈ K, ∀ a ∈ A, k * a * k⁻¹ ∈ A) (hAN : ∀ n ∈ N, ∀ a ∈ A, n * a * n⁻¹ ∈ A) :
    A.Normal := by
  have h1 : K ⊔ N ≤ Subgroup.normalizer (A : Set G) :=
    sup_le (le_normalizer_of_inv hAK) (le_normalizer_of_inv hAN)
  have h2 : K < K ⊔ N := lt_of_le_of_ne le_sup_left fun h => hNK (h ▸ le_sup_right)
  have h3 : K ⊔ N = ⊤ := hK.2 _ h2
  rw [h3, top_le_iff] at h1
  exact Subgroup.normalizer_eq_top_iff.1 h1

theorem kinv_of_map_le {A : Subgroup G} {k : G} (h : A.map (MulAut.conj k).toMonoidHom ≤ A) :
    ∀ a ∈ A, k * a * k⁻¹ ∈ A := fun a ha => h ⟨a, ha, by simp⟩

theorem map_le_of_kinv {A : Subgroup G} {k : G} (h : ∀ a ∈ A, k * a * k⁻¹ ∈ A) :
    A.map (MulAut.conj k).toMonoidHom ≤ A := by
  rintro _ ⟨a, ha, rfl⟩; simpa using h a ha

/-- Maximality of `H = N ∩ K` among `K`-invariant subgroups of `N`. -/
theorem eq_or_eq_of_kinv [N.Normal] (hK : IsCoatom K)
    (hmin : ∀ M : Subgroup G, M.Normal → M ≤ N → M = ⊥ ∨ M = N) (hH : N ⊓ K ≠ ⊥)
    {A : Subgroup G} (hHA : N ⊓ K ≤ A) (hAN : A ≤ N)
    (hA : ∀ k ∈ K, ∀ a ∈ A, k * a * k⁻¹ ∈ A) : A = N ⊓ K ∨ A = N := by
  rcases le_or_normal_of_isCoatom hK hA with h | h
  · left; exact le_antisymm (le_inf hAN h) hHA
  · right
    rcases hmin A h hAN with h0 | h0
    · exact absurd (le_bot_iff.1 (h0 ▸ hHA)) hH
    · exact h0

theorem inf_kinv (hN : ∀ g ∈ K, ∀ a ∈ N, g * a * g⁻¹ ∈ N) :
    ∀ k ∈ K, ∀ a ∈ N ⊓ K, k * a * k⁻¹ ∈ N ⊓ K := fun k hk a ha =>
  ⟨hN k hk a ha.1, K.mul_mem (K.mul_mem hk ha.2) (K.inv_mem hk)⟩

end Abstract

section Prod

variable {G : Type u} [Group G] [Finite G] {m : ℕ} {K N : Subgroup G} {T : Fin m → Subgroup G}

omit [Finite G] in
theorem ProdSetup.conj_T_of_mem (S : ProdSetup N T) {n : G} (hn : n ∈ N) (i : Fin m) :
    ∀ t ∈ T i, n * t * n⁻¹ ∈ T i := by
  have hn0 : n ∈ ⨆ l, T l := S.sup ▸ hn
  refine Subgroup.iSup_induction T (C := fun n => ∀ t ∈ T i, n * t * n⁻¹ ∈ T i) hn0 ?_ ?_ ?_
  · intro l x hx t ht
    by_cases hli : l = i
    · subst hli
      exact (T l).mul_mem ((T l).mul_mem hx ht) ((T l).inv_mem hx)
    · have := S.comm l i hli x hx t ht
      rw [this, mul_assoc, mul_inv_cancel, mul_one]; exact ht
  · intro t ht; simpa using ht
  · intro x y hx hy t ht
    have := hx _ (hy t ht)
    simpa [mul_assoc] using this

omit [Finite G] in
theorem ProdSetup.map_conj_of_mem (S : ProdSetup N T) {n : G} (hn : n ∈ N) (i : Fin m) :
    (T i).map (MulAut.conj n).toMonoidHom = T i := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨t, ht, rfl⟩
    simpa using S.conj_T_of_mem hn i t ht
  · intro t ht
    refine ⟨n⁻¹ * t * n, ?_, by simp [MulAut.conj_apply, mul_assoc]⟩
    simpa using S.conj_T_of_mem (N.inv_mem hn) i t ht

omit [Finite G] in
theorem exists_map_eq (hT : Function.Injective T) {k : G}
    (hconj : ∀ l, ∃ l', (T l).map (MulAut.conj k).toMonoidHom = T l') (j : Fin m) :
    ∃ i, (T i).map (MulAut.conj k).toMonoidHom = T j := by
  choose f hf using hconj
  have hinj : Function.Injective f := fun a b hab =>
    (idx_iff hT (hf a) (hf b)).2 hab
  obtain ⟨i, hi⟩ := Finite.injective_iff_surjective.1 hinj j
  exact ⟨i, hi ▸ hf i⟩

/-- The subgroup `H ≤ N` seen inside `∏ T i`. -/
noncomputable def Dsub (S : ProdSetup N T) (H : Subgroup G) : Subgroup (∀ i, T i) :=
  (H.subgroupOf N).comap S.equiv.toMonoidHom

theorem mem_Dsub (S : ProdSetup N T) (H : Subgroup G) (x : ∀ i, T i) :
    x ∈ Dsub S H ↔ ((S.equiv x : N) : G) ∈ H := Iff.rfl

theorem ProdSetup.crd_conj2 [N.Normal] (S : ProdSetup N T) (hT : Function.Injective T) {k : G}
    (hconj : ∀ l, ∃ l', (T l).map (MulAut.conj k).toMonoidHom = T l') {i j : Fin m}
    (hk : (T i).map (MulAut.conj k).toMonoidHom = T j) (n n' : N) (h : (n' : G) = k * n * k⁻¹) :
    (S.equiv.symm n' j : G) = k * (S.equiv.symm n i : G) * k⁻¹ := by
  rcases n' with ⟨a, ha⟩
  simp only at h
  subst h
  exact S.crd_conj hT hconj hk n n.2 _

end Prod

section Main

variable {G : Type u} [Group G] [Finite G] {m : ℕ} {K N : Subgroup G} {T : Fin m → Subgroup G}

omit [Finite G] in
theorem ne_bot_of_nonab {A : Subgroup G} (h : ¬ IsMulCommutative A) : A ≠ ⊥ := by
  rintro rfl
  exact h ⟨⟨fun a b => Subtype.ext (by
    have ha := Subgroup.mem_bot.1 a.2
    simp [ha])⟩⟩

omit [Finite G] in
theorem conj_mem_N [N.Normal] : ∀ g ∈ K, ∀ a ∈ N, g * a * g⁻¹ ∈ N :=
  fun g _ a ha => (inferInstance : N.Normal).conj_mem a ha g

omit [Finite G] in
/-- No simple factor lies in the point stabilizer `N ∩ K`. -/
theorem not_T_le_inf [N.Normal] (S : ProdSetup N T) (hK : IsCoatom K) (hNK : ¬ N ≤ K)
    (hmin : ∀ M : Subgroup G, M.Normal → M ≤ N → M = ⊥ ∨ M = N)
    (hnab : ∀ i, ¬ IsMulCommutative (T i))
    (hconj : ∀ (x : G) (i : Fin m), ∃ j, (T i).map (MulAut.conj x).toMonoidHom = T j)
    (i : Fin m) : ¬ T i ≤ N ⊓ K := by
  intro hi
  let A : Subgroup G := ⨆ j : {j // T j ≤ N ⊓ K}, T j.1
  have hAH : A ≤ N ⊓ K := iSup_le fun j => j.2
  have hAK : ∀ k ∈ K, ∀ a ∈ A, k * a * k⁻¹ ∈ A := by
    intro k hk
    refine kinv_of_map_le ?_
    rw [Subgroup.map_iSup]
    refine iSup_le fun j => ?_
    obtain ⟨j', hj'⟩ := hconj k j.1
    have hle : (T j.1).map (MulAut.conj k).toMonoidHom ≤ N ⊓ K := by
      rintro _ ⟨t, ht, rfl⟩
      simpa using inf_kinv conj_mem_N k hk t (j.2 ht)
    rw [hj'] at hle ⊢
    exact le_iSup_of_le (⟨j', hle⟩ : {j // T j ≤ N ⊓ K}) le_rfl
  have hAN : ∀ n ∈ N, ∀ a ∈ A, n * a * n⁻¹ ∈ A := by
    intro n hn
    refine kinv_of_map_le ?_
    rw [Subgroup.map_iSup]
    refine iSup_le fun j => ?_
    rw [S.map_conj_of_mem hn]
    exact le_iSup_of_le j le_rfl
  have : A.Normal := normal_of_inv hK hNK hAK hAN
  rcases hmin A inferInstance (hAH.trans inf_le_left) with h | h
  · exact ne_bot_of_nonab (hnab i) (le_bot_iff.1 (h ▸ le_iSup_of_le
      (⟨i, hi⟩ : {j // T j ≤ N ⊓ K}) (le_refl (T i)) : T i ≤ ⊥))
  · exact hNK ((h ▸ hAH : N ≤ N ⊓ K).trans inf_le_right)

end Main

section Dich

variable {G : Type u} [Group G] [Finite G] {m : ℕ} {K N : Subgroup G} {T : Fin m → Subgroup G}

/-- `∏ πᵢ(D)` inside `∏ T i`. -/
def projP (D : Subgroup (∀ i, T i)) : Subgroup (∀ i, T i) :=
  Subgroup.pi Set.univ fun i => D.map (Pi.evalMonoidHom (fun i => T i) i)

omit [Finite G] in
theorem le_projP (D : Subgroup (∀ i, T i)) : D ≤ projP D := fun x hx _ _ => ⟨x, hx, rfl⟩

/-- The dichotomy for `P = ∏ πᵢ(H)`: it is `H` (product type) or everything (subdirect). -/
theorem projP_cases [N.Normal] (S : ProdSetup N T) (hT : Function.Injective T)
    (hK : IsCoatom K) (_hNK : ¬ N ≤ K)
    (hmin : ∀ M : Subgroup G, M.Normal → M ≤ N → M = ⊥ ∨ M = N) (hH : N ⊓ K ≠ ⊥)
    (hconj : ∀ (x : G) (i : Fin m), ∃ j, (T i).map (MulAut.conj x).toMonoidHom = T j) :
    (∀ x, x ∈ projP (Dsub S (N ⊓ K)) → x ∈ Dsub S (N ⊓ K)) ∨
      (∀ i (t : T i), ∃ z ∈ Dsub S (N ⊓ K), z i = t) := by
  set D := Dsub S (N ⊓ K) with hD
  let A : Subgroup G := ((projP D).map S.equiv.toMonoidHom).map N.subtype
  have memA : ∀ g, g ∈ A ↔ ∃ x ∈ projP D, ((S.equiv x : N) : G) = g := by
    intro g
    simp only [A, Subgroup.mem_map]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩; exact ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  have hHA : N ⊓ K ≤ A := by
    intro g hg
    refine (memA g).2 ⟨S.equiv.symm ⟨g, hg.1⟩, le_projP D ?_, by simp⟩
    rw [hD, mem_Dsub]; simpa using hg
  have hAN : A ≤ N := fun g hg => by
    obtain ⟨x, _, rfl⟩ := (memA g).1 hg
    exact (S.equiv x).2
  have hAK : ∀ k ∈ K, ∀ a ∈ A, k * a * k⁻¹ ∈ A := by
    intro k hk a ha
    obtain ⟨x, hx, rfl⟩ := (memA a).1 ha
    have hkN : k * ((S.equiv x : N) : G) * k⁻¹ ∈ N := conj_mem_N k hk _ (S.equiv x).2
    have hconjk : ∀ l, ∃ l', (T l).map (MulAut.conj k).toMonoidHom = T l' := fun l => hconj k l
    refine (memA _).2 ⟨S.equiv.symm ⟨_, hkN⟩, ?_, by simp⟩
    intro j _
    obtain ⟨i, hi⟩ := exists_map_eq hT hconjk j
    obtain ⟨z, hz, hzi⟩ := (Subgroup.mem_pi Set.univ).1 hx i (Set.mem_univ i)
    have hzH : ((S.equiv z : N) : G) ∈ N ⊓ K := hz
    have hzk : k * ((S.equiv z : N) : G) * k⁻¹ ∈ N ⊓ K := inf_kinv conj_mem_N k hk _ hzH
    refine ⟨S.equiv.symm ⟨_, hzk.1⟩, ?_, ?_⟩
    · change _ ∈ Dsub S (N ⊓ K)
      rw [mem_Dsub, MulEquiv.apply_symm_apply]; exact hzk
    · apply Subtype.ext
      have e1 := S.crd_conj2 hT hconjk hi (S.equiv z) ⟨_, hzk.1⟩ rfl
      have e2 := S.crd_conj2 hT hconjk hi (S.equiv x) ⟨_, hkN⟩ rfl
      simp only [Pi.evalMonoidHom_apply, MulEquiv.symm_apply_apply] at e1 e2 ⊢
      rw [e1, e2]
      have hzi' : z i = x i := hzi
      rw [hzi']
  rcases eq_or_eq_of_kinv hK hmin hH hHA hAN hAK with h | h
  · left
    intro x hx
    have : ((S.equiv x : N) : G) ∈ A := (memA _).2 ⟨x, hx, rfl⟩
    rw [h] at this
    exact this
  · right
    intro i t
    have : (t : G) ∈ A := h ▸ S.le i t.2
    obtain ⟨x, hx, hxt⟩ := (memA _).1 this
    have : x = Pi.mulSingle i t := by
      apply S.equiv.injective
      rw [S.equiv_single]; exact Subtype.ext hxt
    obtain ⟨z, hz, hzi⟩ := (Subgroup.mem_pi Set.univ).1 hx i (Set.mem_univ i)
    have hzi' : z i = x i := hzi
    exact ⟨z, hz, by rw [hzi']; subst this; simp⟩

end Dich

section CaseProd

variable {G : Type u} [Group G] [Finite G] {m : ℕ} {K N : Subgroup G} {T : Fin m → Subgroup G}

omit [Finite G] in
theorem le_blockGrp {b : ℕ} (β : Fin m → Fin b) (i : Fin m) : T i ≤ blockGrp T β (β i) :=
  by
  show T i ≤ ⨆ (j : Fin m) (_ : β j = β i), T j
  exact le_iSup₂_of_le i rfl le_rfl

/-- Product type: `H = ∏ (H ∩ T i)`. -/
theorem case_prod [N.Normal] (S : ProdSetup N T) (hT : Function.Injective T)
    (hK : IsCoatom K) (hNK : ¬ N ≤ K)
    (hmin : ∀ M : Subgroup G, M.Normal → M ≤ N → M = ⊥ ∨ M = N)
    (hnab : ∀ i, ¬ IsMulCommutative (T i))
    (hconj : ∀ (x : G) (i : Fin m), ∃ j, (T i).map (MulAut.conj x).toMonoidHom = T j)
    (hm : 2 ≤ m)
    (hprod : ∀ x, x ∈ projP (Dsub S (N ⊓ K)) → x ∈ Dsub S (N ⊓ K)) :
    ∃ (d : ℕ) (β : Fin m → Fin d), 2 ≤ d ∧ Function.Surjective β ∧ BlockInvariant T β ∧
      N ⊓ K = ⨆ c, (N ⊓ K) ⊓ blockGrp T β c ∧
      ∀ c, (N ⊓ K) ⊓ blockGrp T β c < blockGrp T β c := by
  refine ⟨m, id, hm, Function.surjective_id, ?_, ?_, ?_⟩
  · intro x i i' j j' hii' hj hj'
    have : i = i' := hii'
    subst this
    exact congrArg id (hT (hj.symm.trans hj'))
  · refine le_antisymm ?_ (iSup_le fun c => inf_le_left)
    intro h hh
    set x := S.equiv.symm ⟨h, hh.1⟩ with hx
    have hxD : x ∈ Dsub S (N ⊓ K) := by
      rw [mem_Dsub, hx, MulEquiv.apply_symm_apply]; exact hh
    have hmem : ∀ i, (x i : G) ∈ (N ⊓ K) ⊓ blockGrp T (id : Fin m → Fin m) i := by
      intro i
      have h1 : (Pi.mulSingle i (x i) : ∀ i, T i) ∈ projP (Dsub S (N ⊓ K)) := by
        intro j _
        by_cases hji : j = i
        · subst hji
          exact ⟨x, hxD, by simp⟩
        · rw [Pi.mulSingle_eq_of_ne hji]; exact Subgroup.one_mem _
      have h2 := hprod _ h1
      rw [mem_Dsub, S.equiv_single] at h2
      exact ⟨h2, le_blockGrp id i (x i).2⟩
    have := S.mem_iSup (fun c => (N ⊓ K) ⊓ blockGrp T (id : Fin m → Fin m) c) x hmem
    simpa [hx] using this
  · intro c
    refine lt_of_le_of_ne inf_le_right fun heq => ?_
    have : blockGrp T (id : Fin m → Fin m) c ≤ N ⊓ K := by
      exact heq.ge.trans inf_le_left
    exact not_T_le_inf S hK hNK hmin hnab hconj c ((le_blockGrp id c).trans this)

end CaseProd

section Canon

universe v

/-- Scott's lemma with the canonical equivalence relation `x i = 1 ↔ x j = 1` on `D`. -/
theorem subdirect_simple_eq_diag_canon {ι : Type u} [Finite ι] {S : ι → Type v}
    [∀ i, Group (S i)] [∀ i, IsSimpleGroup (S i)] (hS : ∀ i, ¬ IsMulCommutative (S i))
    (D : Subgroup (∀ i, S i)) (hD : ∀ i, Function.Surjective fun x : D => (x : ∀ i, S i) i) :
    ∃ φ : ∀ i j, (∀ x ∈ D, x i = 1 ↔ x j = 1) → (S i ≃* S j),
      ∀ x : ∀ i, S i, x ∈ D ↔ ∀ i j (h : ∀ x ∈ D, x i = 1 ↔ x j = 1), x j = φ i j h (x i) := by
  classical
  obtain ⟨r, φ, hφ⟩ := subdirect_simple_eq_diag hS D hD
  have key : ∀ i j, r i j ↔ ∀ x ∈ D, x i = 1 ↔ x j = 1 := by
    intro i j
    constructor
    · intro h x hx
      rw [(hφ x).1 hx i j h, MulEquiv.map_eq_one_iff]
    · intro h
      by_contra hn
      obtain ⟨t, ht⟩ := exists_ne (1 : S j)
      obtain ⟨⟨y, hy⟩, hyj⟩ := hD j t
      let y' : ∀ i, S i := fun l => if r j l then y l else 1
      have hy' : y' ∈ D := by
        rw [hφ]
        intro a b hab
        by_cases hja : r j a
        · have hjb : r j b := r.trans hja hab
          simp only [y', ite_eq_left hja, ite_eq_left hjb]
          exact (hφ y).1 hy a b hab
        · have hjb : ¬ r j b := fun hjb => hja (r.trans hjb (r.symm hab))
          simp [y', ite_eq_right hja, ite_eq_right hjb]
      have h1 : y' i = 1 := by
        simp only [y', ite_eq_right (fun h => hn (r.symm h))]
      have h2 := (h y' hy').1 h1
      have h3 : y' j = t := by
        simp only [y', ite_eq_left (r.refl j)]; exact hyj
      exact ht (h3 ▸ h2)
  refine ⟨fun i j h => φ i j ((key i j).2 h), fun x => ?_⟩
  rw [hφ]
  exact ⟨fun H i j h => H i j ((key i j).2 h), fun H i j h => H i j ((key i j).1 h)⟩

end Canon

section CaseDiag

variable {G : Type u} [Group G] [Finite G] {m : ℕ} {K N : Subgroup G} {T : Fin m → Subgroup G}

/-- `i ~ j` iff the coordinates `i`, `j` of elements of `H` vanish simultaneously. -/
def RelD (S : ProdSetup N T) (H : Subgroup G) (i j : Fin m) : Prop :=
  ∀ x ∈ Dsub S H, x i = 1 ↔ x j = 1

theorem RelD.refl (S : ProdSetup N T) (H : Subgroup G) (i : Fin m) : RelD S H i i :=
  fun _ _ => Iff.rfl

theorem RelD.symm {S : ProdSetup N T} {H : Subgroup G} {i j : Fin m} (h : RelD S H i j) :
    RelD S H j i := fun x hx => (h x hx).symm

theorem RelD.trans {S : ProdSetup N T} {H : Subgroup G} {i j l : Fin m} (h : RelD S H i j)
    (h' : RelD S H j l) : RelD S H i l := fun x hx => (h x hx).trans (h' x hx)

/-- Diagonal case: all coordinates are related. -/
theorem case_diag [N.Normal] (S : ProdSetup N T)
    (hsd : ∀ i (t : T i), ∃ z ∈ Dsub S (N ⊓ K), z i = t)
    (hR : ∀ i j, RelD S (N ⊓ K) i j) (i : Fin m) :
    (N ⊓ K) ⊓ (⨆ (j : Fin m) (_ : j ≠ i), T j) = ⊥ ∧
      Nat.card ↥(N ⊓ K) = Nat.card (T i) := by
  have hinj : ∀ x ∈ Dsub S (N ⊓ K), x i = 1 → x = 1 := fun x hx h => by
    funext j
    exact (hR i j x hx).1 h
  constructor
  · rw [eq_bot_iff]
    intro g hg
    have hgN : g ∈ N := hg.1.1
    have h1 := S.crd_eq_one i ⟨g, hgN⟩ hg.2
    have hx : S.equiv.symm ⟨g, hgN⟩ ∈ Dsub S (N ⊓ K) := by
      rw [mem_Dsub, MulEquiv.apply_symm_apply]; exact hg.1
    have := hinj _ hx (Subtype.ext h1)
    have h2 : (⟨g, hgN⟩ : N) = 1 := by
      rw [← S.equiv.apply_symm_apply ⟨g, hgN⟩, this, map_one]
    exact Subgroup.mem_bot.2 (congrArg Subtype.val h2)
  · let f : ↥(N ⊓ K) → T i := fun h => S.equiv.symm ⟨h.1, h.2.1⟩ i
    have hfD : ∀ h : ↥(N ⊓ K), S.equiv.symm ⟨h.1, h.2.1⟩ ∈ Dsub S (N ⊓ K) := fun h => by
      rw [mem_Dsub, MulEquiv.apply_symm_apply]; exact h.2
    have hb : Function.Bijective f := by
      constructor
      · intro a b hab
        have hd : S.equiv.symm ⟨a.1, a.2.1⟩ * (S.equiv.symm ⟨b.1, b.2.1⟩)⁻¹ = 1 :=
          hinj _ (Subgroup.mul_mem _ (hfD a) (Subgroup.inv_mem _ (hfD b)))
            (by simp only [Pi.mul_apply, Pi.inv_apply]; change f a * (f b)⁻¹ = 1
                rw [hab, mul_inv_cancel])
        have := mul_inv_eq_one.1 hd
        have := S.equiv.symm.injective this
        exact Subtype.ext (Subtype.mk.inj this)
      · intro t
        obtain ⟨z, hz, hzt⟩ := hsd i t
        have hzH : ((S.equiv z : N) : G) ∈ N ⊓ K := hz
        refine ⟨⟨_, hzH⟩, ?_⟩
        simp only [f]
        rw [show (⟨((S.equiv z : N) : G), hzH.1⟩ : N) = S.equiv z from rfl, MulEquiv.symm_apply_apply]
        exact hzt
    exact Nat.card_congr (Equiv.ofBijective f hb)

end CaseDiag

section CaseSub

variable {G : Type u} [Group G] [Finite G] {m : ℕ} {K N : Subgroup G} {T : Fin m → Subgroup G}

omit [Finite G] in
theorem map_conj_map (A : Subgroup G) (x y : G) :
    (A.map (MulAut.conj y).toMonoidHom).map (MulAut.conj x).toMonoidHom =
      A.map (MulAut.conj (x * y)).toMonoidHom := by
  rw [Subgroup.map_map]
  congr 1
  ext a
  simp [MulAut.conj_apply, mul_assoc]

omit [Finite G] in
theorem map_conj_one (A : Subgroup G) : A.map (MulAut.conj (1 : G)).toMonoidHom = A := by
  have : (MulAut.conj (1 : G)).toMonoidHom = MonoidHom.id G := by ext; simp
  rw [this, Subgroup.map_id]

theorem RelD.conj [N.Normal] (S : ProdSetup N T) (hT : Function.Injective T) {k : G} (hk : k ∈ K)
    (hconjk : ∀ l, ∃ l', (T l).map (MulAut.conj k).toMonoidHom = T l') {i i' j j' : Fin m}
    (hij : (T i).map (MulAut.conj k).toMonoidHom = T j)
    (hij' : (T i').map (MulAut.conj k).toMonoidHom = T j') (h : RelD S (N ⊓ K) i i') :
    RelD S (N ⊓ K) j j' := by
  intro z hz
  have hzH : ((S.equiv z : N) : G) ∈ N ⊓ K := hz
  have hn : k⁻¹ * ((S.equiv z : N) : G) * k ∈ N ⊓ K := by
    simpa using inf_kinv conj_mem_N k⁻¹ (K.inv_mem hk) _ hzH
  have hw : S.equiv.symm ⟨_, hn.1⟩ ∈ Dsub S (N ⊓ K) := by
    rw [mem_Dsub, MulEquiv.apply_symm_apply]; exact hn
  have hcalc : ((S.equiv z : N) : G) = k * (k⁻¹ * ((S.equiv z : N) : G) * k) * k⁻¹ := by group
  have e1 := S.crd_conj2 hT hconjk hij ⟨_, hn.1⟩ (S.equiv z) hcalc
  have e2 := S.crd_conj2 hT hconjk hij' ⟨_, hn.1⟩ (S.equiv z) hcalc
  rw [MulEquiv.symm_apply_apply] at e1 e2
  have hc : ∀ a : G, k * a * k⁻¹ = 1 ↔ a = 1 := fun a => by
    constructor
    · intro h
      have := congrArg (fun y => k⁻¹ * y * k) h
      simpa [mul_assoc] using this
    · rintro rfl; simp
  have f1 : z j = 1 ↔ S.equiv.symm ⟨_, hn.1⟩ i = 1 := by
    rw [← Subtype.coe_inj, e1, Subgroup.coe_one, hc]; simp
  have f2 : z j' = 1 ↔ S.equiv.symm ⟨_, hn.1⟩ i' = 1 := by
    rw [← Subtype.coe_inj, e2, Subgroup.coe_one, hc]; simp
  rw [f1, f2]
  exact h _ hw

theorem blockInv_of_rel [N.Normal] (S : ProdSetup N T) (hT : Function.Injective T)
    (hK : IsCoatom K) (hNK : ¬ N ≤ K)
    (hconj : ∀ (x : G) (i : Fin m), ∃ j, (T i).map (MulAut.conj x).toMonoidHom = T j)
    {b : ℕ} (β : Fin m → Fin b) (hβ : ∀ i i', β i = β i' ↔ RelD S (N ⊓ K) i i') :
    BlockInvariant T β := by
  let Sx : Subgroup G :=
    { carrier := {x | ∀ i i' j j', (T i).map (MulAut.conj x).toMonoidHom = T j →
        (T i').map (MulAut.conj x).toMonoidHom = T j' →
        (RelD S (N ⊓ K) i i' ↔ RelD S (N ⊓ K) j j')}
      one_mem' := by
        intro i i' j j' h1 h2
        rw [map_conj_one] at h1 h2
        rw [← hT h1, ← hT h2]
      mul_mem' := by
        intro x y hx hy i i' j j' h1 h2
        obtain ⟨l, hl⟩ := hconj y i
        obtain ⟨l', hl'⟩ := hconj y i'
        have e1 : (T l).map (MulAut.conj x).toMonoidHom = T j := by
          rw [← hl, map_conj_map]; exact h1
        have e2 : (T l').map (MulAut.conj x).toMonoidHom = T j' := by
          rw [← hl', map_conj_map]; exact h2
        exact (hy i i' l l' hl hl').trans (hx l l' j j' e1 e2)
      inv_mem' := by
        intro x hx i i' j j' h1 h2
        have e1 : (T j).map (MulAut.conj x).toMonoidHom = T i := by
          rw [← h1, map_conj_map, mul_inv_cancel, map_conj_one]
        have e2 : (T j').map (MulAut.conj x).toMonoidHom = T i' := by
          rw [← h2, map_conj_map, mul_inv_cancel, map_conj_one]
        exact (hx j j' i i' e1 e2).symm }
  have hNS : N ≤ Sx := by
    intro n hn i i' j j' h1 h2
    rw [S.map_conj_of_mem hn] at h1 h2
    rw [← hT h1, ← hT h2]
  have hKS : K ≤ Sx := by
    intro k hk i i' j j' h1 h2
    exact ⟨RelD.conj S hT hk (hconj k) h1 h2, RelD.conj S hT (K.inv_mem hk) (hconj k⁻¹)
      (by rw [← h1, map_conj_map, inv_mul_cancel, map_conj_one])
      (by rw [← h2, map_conj_map, inv_mul_cancel, map_conj_one])⟩
  have hSx : Sx = ⊤ := by
    have h2 : K < K ⊔ N := lt_of_le_of_ne le_sup_left fun h => hNK (h ▸ le_sup_right)
    have h3 : K ⊔ N = ⊤ := hK.2 _ h2
    rw [eq_top_iff, ← h3]
    exact sup_le hKS hNS
  intro x i i' j j' hii' h1 h2
  have hx : x ∈ Sx := hSx ▸ Subgroup.mem_top x
  exact (hβ j j').2 ((hx i i' j j' h1 h2).1 ((hβ i i').1 hii'))

end CaseSub

section CaseSub2

variable {G : Type u} [Group G] [Finite G] {m : ℕ} {K N : Subgroup G} {T : Fin m → Subgroup G}

/-- Subdirect case: `H` is a product of its intersections with the blocks given by the
equivalence classes of `RelD`. -/
theorem case_sub [N.Normal] (S : ProdSetup N T)
    (hK : IsCoatom K) (hNK : ¬ N ≤ K)
    (hmin : ∀ M : Subgroup G, M.Normal → M ≤ N → M = ⊥ ∨ M = N)
    (hnab : ∀ i, ¬ IsMulCommutative (T i)) (hsimp : ∀ i, IsSimpleGroup (T i))
    (hconj : ∀ (x : G) (i : Fin m), ∃ j, (T i).map (MulAut.conj x).toMonoidHom = T j)
    (hsd : ∀ i (t : T i), ∃ z ∈ Dsub S (N ⊓ K), z i = t)
    {d : ℕ} (β : Fin m → Fin d) (hβ : ∀ i i', β i = β i' ↔ RelD S (N ⊓ K) i i')
    (hβs : Function.Surjective β) :
    N ⊓ K = ⨆ c, (N ⊓ K) ⊓ blockGrp T β c ∧
      ∀ c, (N ⊓ K) ⊓ blockGrp T β c < blockGrp T β c := by
  classical
  have := hsimp
  constructor
  swap
  · intro c
    refine lt_of_le_of_ne inf_le_right fun heq => ?_
    obtain ⟨i, rfl⟩ := hβs c
    have : blockGrp T β (β i) ≤ N ⊓ K := heq.ge.trans inf_le_left
    exact not_T_le_inf S hK hNK hmin hnab hconj i ((le_blockGrp β i).trans this)
  obtain ⟨φ, hφ⟩ := subdirect_simple_eq_diag_canon (S := fun i => T i) hnab (Dsub S (N ⊓ K))
    (fun i t => by
      obtain ⟨z, hz, hzt⟩ := hsd i t
      exact ⟨⟨z, hz⟩, hzt⟩)
  refine le_antisymm ?_ (iSup_le fun c => inf_le_left)
  intro h hh
  set x := S.equiv.symm ⟨h, hh.1⟩ with hx
  have hxD : x ∈ Dsub S (N ⊓ K) := by
    rw [mem_Dsub, hx, MulEquiv.apply_symm_apply]; exact hh
  let xs : Finset (Fin d) → ∀ i, T i := fun s i => if β i ∈ s then x i else 1
  have hxs : ∀ s, xs s ∈ Dsub S (N ⊓ K) := by
    intro s
    rw [hφ]
    intro i j hR
    have hb : β i = β j := (hβ i j).2 hR
    have hxij := (hφ x).1 hxD i j hR
    by_cases hs : β i ∈ s
    · have hs' : β j ∈ s := hb ▸ hs
      simp only [xs, ite_eq_left hs, ite_eq_left hs']
      exact hxij
    · have hs' : β j ∉ s := hb ▸ hs
      simp only [xs, ite_eq_right hs, ite_eq_right hs', map_one]
  have hxQ : ∀ c, ((S.equiv (xs {c}) : N) : G) ∈ (N ⊓ K) ⊓ blockGrp T β c := by
    intro c
    refine ⟨hxs {c}, ?_⟩
    have := S.mem_iSup (fun i => ⨆ (_ : β i = c), T i) (xs {c}) (fun i => by
      by_cases hc : β i = c
      · simp only [xs, Finset.mem_singleton, ite_eq_left hc]
        exact Subgroup.mem_iSup_of_mem hc (x i).2
      · simp only [xs, Finset.mem_singleton, ite_eq_right hc]
        exact Subgroup.one_mem _)
    exact this
  have hall : ∀ s, ((S.equiv (xs s) : N) : G) ∈ ⨆ c, (N ⊓ K) ⊓ blockGrp T β c := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have : xs ∅ = 1 := by funext i; simp [xs]
      rw [this, map_one]; exact Subgroup.one_mem _
    | insert c s hc ih =>
      have : xs (insert c s) = xs s * xs {c} := by
        funext i
        by_cases h1 : β i = c
        · simp [xs, h1, hc]
        · by_cases h2 : β i ∈ s
          · simp [xs, h1, h2]
          · simp [xs, h1, h2]
      rw [this, map_mul]
      exact Subgroup.mul_mem _ ih (Subgroup.mem_iSup_of_mem c (hxQ c))
  have hfin : xs Finset.univ = x := by
    funext i; simp [xs]
  have := hall Finset.univ
  rw [hfin, hx, MulEquiv.apply_symm_apply] at this
  exact this

end CaseSub2

section Assemble

variable {G : Type u} [Group G] [Finite G] {m : ℕ} {K N : Subgroup G} {T : Fin m → Subgroup G}

/-- The group-theoretic core of `onanScott_lite`: `K` maximal, `N = ∏ T i` minimal normal,
`N ⊄ K`, `N ∩ K ≠ 1`. -/
theorem onanScott_group [N.Normal] (S : ProdSetup N T)
    (hK : IsCoatom K) (hNK : ¬ N ≤ K)
    (hmin : ∀ M : Subgroup G, M.Normal → M ≤ N → M = ⊥ ∨ M = N)
    (hnab : ∀ i, ¬ IsMulCommutative (T i)) (hsimp : ∀ i, IsSimpleGroup (T i))
    (hconj : ∀ (x : G) (i : Fin m), ∃ j, (T i).map (MulAut.conj x).toMonoidHom = T j)
    (hm : 2 ≤ m) (hH : N ⊓ K ≠ ⊥) :
    (∀ i, (N ⊓ K) ⊓ (⨆ (j : Fin m) (_ : j ≠ i), T j) = ⊥ ∧
        Nat.card ↥(N ⊓ K) = Nat.card (T i)) ∨
    ∃ (d : ℕ) (β : Fin m → Fin d), 2 ≤ d ∧ Function.Surjective β ∧ BlockInvariant T β ∧
      N ⊓ K = ⨆ c, (N ⊓ K) ⊓ blockGrp T β c ∧
      ∀ c, (N ⊓ K) ⊓ blockGrp T β c < blockGrp T β c := by
  classical
  have hT := injective_of_nonab hnab S.comm
  rcases projP_cases S hT hK hNK hmin hH hconj with hprod | hsd
  · right; exact case_prod S hT hK hNK hmin hnab hconj hm hprod
  · by_cases hall : ∀ i j, RelD S (N ⊓ K) i j
    · left; exact fun i => case_diag S hsd hall i
    · right
      let r : Setoid (Fin m) := ⟨RelD S (N ⊓ K), ⟨RelD.refl S _, RelD.symm, RelD.trans⟩⟩
      let e := Fintype.equivFin (Quotient r)
      let β : Fin m → Fin (Fintype.card (Quotient r)) := fun i => e (Quotient.mk r i)
      have hβ : ∀ i i', β i = β i' ↔ RelD S (N ⊓ K) i i' := fun i i' =>
        e.injective.eq_iff.trans (Quotient.eq (r := r))
      have hβs : Function.Surjective β := by
        intro c
        obtain ⟨i, hi⟩ := Quotient.exists_rep (e.symm c)
        exact ⟨i, by simp [β, hi]⟩
      refine ⟨_, β, ?_, hβs, blockInv_of_rel S hT hK hNK hconj β hβ,
        case_sub S hK hNK hmin hnab hsimp hconj hsd β hβ hβs⟩
      push Not at hall
      obtain ⟨i, j, hij⟩ := hall
      have hne : β i ≠ β j := fun h => hij ((hβ i j).1 h)
      by_contra hlt
      apply hne
      apply Fin.ext
      have h1 := (β i).2
      have h2 := (β j).2
      omega

end Assemble

end ShortestVectorLIP.ONanScott
