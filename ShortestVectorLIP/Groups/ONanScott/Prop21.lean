import ShortestVectorLIP.Groups.ONanScott.Core
import ShortestVectorLIP.Groups.ONanScott.SimpleFactors
import Mathlib.GroupTheory.GroupAction.Primitive
import Mathlib.GroupTheory.Index

/-!
# Luks's Prop. 2.1: a part of the O'Nan–Scott theorem

E. M. Luks, *Computing the composition factors of a permutation group in polynomial time*,
Combinatorica 7 (1987) 87–99, Prop. 2.1 (p. 90), cited there to Cameron 1981, §4, without proof.
Luks's simplicity test (Luk87 §5, Steps 1–7) rests on it. We prove it from J. D. Dixon and
B. Mortimer, *Permutation Groups*, GTM 163 (1996): Thm. 4.2A(i), Thm. 4.3A, Lemma 4.3A, Thm. 4.3B
and the proof of Thm. 4.6A (Cases 1, 2′, 2″). No classification result is used.

**Prop. 2.1** (Luk87). Let `G ≤ Sym(X)` be primitive. Exactly one of the following holds.
* Case 1. `Soc(G)` is regular or the direct product of two regular normal subgroups.
* Case 2. `Soc(G) = T₁ × ⋯ × T_r` is nonabelian and the unique minimal normal subgroup of `G`; for
  `x ∈ X`, `1 < Soc(G)_x < Soc(G)` and `Soc(G)_x = T_{1x} × ⋯ × T_{rx}`; thus
  `|X| = (|T|/|T_{1x}|)^r`.
* Case 3. `Soc(G)` is nonabelian and the unique minimal normal subgroup; `r = kl` with `k > 1`, the
  factors fall into `l` cells of size `k` that are blocks for the conjugation action of `G`, and
  `Soc(G)_x = D₁ × ⋯ × D_l` with `D_c` a diagonal subgroup of the product of the factors in cell `c`;
  thus `|X| = |T|^{r-l}`.

## Formal shape

Everything is stated for a maximal subgroup `H` of a finite group `G` with trivial normal core:
this is exactly the point stabilizer of a faithful primitive action (`|X| = H.index`), and it lets
Luks's Claim 1 apply the result to a second action of the same group with the same socle factors.
The action form is `prop21_action`.

* Case 1 is stated as "some nontrivial normal subgroup `N` acts regularly", that is `N ⊓ H = ⊥`
  (`N` is then transitive, `sup_eq_top`). It is equivalent to Luks's wording by DM96 Thm. 4.3B: a
  minimal normal subgroup inside a regular normal subgroup is regular, and conversely Luks's Case 1
  gives a regular normal subgroup. The simplicity test uses exactly this form (Luk87 Lemma 4.3).
* `IsMinimalNormal N`, `IsSimpleProduct N T` (`N = T 0 × ⋯ × T (r-1)` internally, nonabelian simple
  factors permuted transitively by conjugation), `IsCase2 N T H`, `IsCase3Data N T H k l β` (cells
  `β : Fin r → Fin l` of size `k`; `D_c := N ⊓ H ⊓ cellGrp T β c` is a full diagonal of
  `cellGrp T β c`: it meets the kernel of each projection trivially and has the order of a factor),
  `IsCase3 N T H`.

## Main results

* `trichotomy`: for a fixed minimal normal `N = ∏ T i`: `N ⊓ H = ⊥ ∨ IsCase2 N T H ∨ IsCase3 N T H`.
* `prop21`: Luks's Prop. 2.1 (existential form); `prop21_exclusive`: at most one case holds.
* `centralizer_eq_bot`, `eq_of_inf_ne_bot`, `nonabelian_of_inf_ne_bot`: a nonregular minimal normal
  subgroup is nonabelian, self-centralizing and the unique minimal normal subgroup (DM96 4.3B).
* `index_mul_card_inf`, `IsCase2.index_mul`, `IsCase3Data.index_mul`: the order formulas.
* `IsCase2.inf_ne_bot`, `IsCase2.inf_lt`, `IsCase3Data.inf_eq_bot`, `isCase2_iff`: discrimination of
  the cases by `T i ⊓ H`.
* `prop21_action`: the statement for a faithful primitive action on a set `X`.

The vendored files `SimpleFactors.lean`, `Scott.lean`, `ProdSetup.lean` and `Core.lean` (from
AxiomMath/LeanEval-solutions) provide the product decomposition of `N`, Scott's lemma and the
dichotomy of DM96's proof of Thm. 4.6A.
-/

namespace ShortestVectorLIP.ONanScott

open MulAction

section Defs

variable {G : Type*} [Group G]

/-- `N` is a minimal normal subgroup of `G`: normal, nontrivial, and no nontrivial normal subgroup
of `G` lies strictly below it. -/
def IsMinimalNormal (N : Subgroup G) : Prop :=
  N.Normal ∧ N ≠ ⊥ ∧ ∀ M : Subgroup G, M.Normal → M ≤ N → M = ⊥ ∨ M = N

/-- `N` is the internal direct product `T 0 × ⋯ × T (r-1)` of nonabelian simple subgroups, which are
permuted transitively by conjugation in `G` (DM96 Thm. 4.3A(iii) for a nonabelian minimal normal
subgroup). -/
structure IsSimpleProduct (N : Subgroup G) {r : ℕ} (T : Fin r → Subgroup G) : Prop where
  le : ∀ i, T i ≤ N
  simple : ∀ i, IsSimpleGroup (T i)
  nonabelian : ∀ i, ¬ IsMulCommutative (T i)
  commute : ∀ i j, i ≠ j → ∀ a ∈ T i, ∀ b ∈ T j, a * b = b * a
  iSup_eq : ⨆ i, T i = N
  card_eq : Nat.card N = ∏ i, Nat.card (T i)
  conj : ∀ (g : G) (i : Fin r), ∃ j, (T i).map (MulAut.conj g).toMonoidHom = T j
  transitive : ∀ i j, ∃ g : G, (T i).map (MulAut.conj g).toMonoidHom = T j

/-- The product of the factors in the cell `c` of `β`. -/
def cellGrp {r l : ℕ} (T : Fin r → Subgroup G) (β : Fin r → Fin l) (c : Fin l) : Subgroup G :=
  ⨆ (i : Fin r) (_ : β i = c), T i

/-- Luk87 Prop. 2.1, Case 2, at the point stabilizer `H`: `1 < N_H < N` and
`N_H = T_{0H} × ⋯ × T_{(r-1)H}` (where `N_H = N ⊓ H` and `T_{iH} = T i ⊓ H`). -/
def IsCase2 (N : Subgroup G) {r : ℕ} (T : Fin r → Subgroup G) (H : Subgroup G) : Prop :=
  ⊥ < N ⊓ H ∧ N ⊓ H < N ∧ N ⊓ H = ⨆ i, T i ⊓ H

/-- Luk87 Prop. 2.1, Case 3, at the point stabilizer `H`, with its data: the factors fall into the
`l` cells of `β`, each of size `k > 1` (so `r = k l`), which are blocks for the conjugation action
of `G`; `N ⊓ H` is the product of the subgroups `D_c := N ⊓ H ⊓ cellGrp T β c`, and each `D_c` is a
diagonal subgroup of `cellGrp T β c`: it meets the kernel `∏_{j ∈ c, j ≠ i} T j` of the projection
to every factor `T i` of its cell trivially, and has the order of a factor. -/
structure IsCase3Data (N : Subgroup G) {r : ℕ} (T : Fin r → Subgroup G) (H : Subgroup G)
    (k l : ℕ) (β : Fin r → Fin l) : Prop where
  one_lt : 1 < k
  r_eq : r = k * l
  card_cell : ∀ c, Nat.card {i // β i = c} = k
  block : ∀ (g : G) (i i' j j' : Fin r), β i = β i' →
    (T i).map (MulAut.conj g).toMonoidHom = T j →
    (T i').map (MulAut.conj g).toMonoidHom = T j' → β j = β j'
  eq_iSup : N ⊓ H = ⨆ c, N ⊓ H ⊓ cellGrp T β c
  diag_inf : ∀ c i, β i = c →
    N ⊓ H ⊓ cellGrp T β c ⊓ (⨆ (j : Fin r) (_ : β j = c) (_ : j ≠ i), T j) = ⊥
  diag_card : ∀ c i, β i = c → Nat.card ↥(N ⊓ H ⊓ cellGrp T β c) = Nat.card (T i)

/-- Luk87 Prop. 2.1, Case 3, at the point stabilizer `H`. -/
def IsCase3 (N : Subgroup G) {r : ℕ} (T : Fin r → Subgroup G) (H : Subgroup G) : Prop :=
  ∃ (k l : ℕ) (β : Fin r → Fin l), IsCase3Data N T H k l β

end Defs

section General

variable {G : Type*} [Group G]

theorem cellGrp_eq_blockGrp {r l : ℕ} (T : Fin r → Subgroup G) (β : Fin r → Fin l) (c : Fin l) :
    cellGrp T β c = blockGrp T β c := rfl

/-- Every nontrivial normal subgroup of a finite group contains a minimal normal subgroup. -/
theorem exists_isMinimalNormal_le [Finite G] {C : Subgroup G} (hC : C.Normal) (hC0 : C ≠ ⊥) :
    ∃ M, IsMinimalNormal M ∧ M ≤ C := by
  obtain ⟨M, ⟨h1, h2, h3⟩, hm⟩ := (wellFounded_lt (α := Subgroup G)).has_min
    {M | M.Normal ∧ M ≠ ⊥ ∧ M ≤ C} ⟨C, hC, hC0, le_rfl⟩
  refine ⟨M, ⟨h1, h2, fun L hL hLM => ?_⟩, h3⟩
  by_cases hb : L = ⊥
  · exact Or.inl hb
  · right
    by_contra hne
    exact hm L ⟨hL, hb, hLM.trans h3⟩ (lt_of_le_of_ne hLM hne)

/-- A nontrivial finite group has a minimal normal subgroup. -/
theorem exists_isMinimalNormal [Finite G] (h : (⊥ : Subgroup G) ≠ ⊤) : ∃ N : Subgroup G,
    IsMinimalNormal N := by
  obtain ⟨N, hN, -⟩ := exists_isMinimalNormal_le (C := ⊤) inferInstance h.symm
  exact ⟨N, hN⟩

/-- A nonabelian minimal normal subgroup is a product of simple groups (DM96 Thm. 4.3A(iii);
vendored `exists_simple_factors`). -/
theorem exists_isSimpleProduct [Finite G] {N : Subgroup G} (hN : IsMinimalNormal N)
    (hnab : ¬ IsMulCommutative N) : ∃ (r : ℕ) (T : Fin r → Subgroup G), IsSimpleProduct N T := by
  have := hN.1
  obtain ⟨r, T, h1, h2, h3, h4, h5, h6, h7, h8⟩ := exists_simple_factors N hN.2.1 hN.2.2 hnab
  exact ⟨r, T, ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩⟩

/-- A subgroup `A` of a simple subgroup `T`, normalized by `T`, is `⊥` or `T`. -/
theorem eq_bot_or_eq_of_normalizes {A T : Subgroup G} (hT : IsSimpleGroup T) (hA : A ≤ T)
    (hn : ∀ t ∈ T, ∀ a ∈ A, t * a * t⁻¹ ∈ A) : A = ⊥ ∨ A = T := by
  have hN : (A.subgroupOf T).Normal :=
    ⟨fun a ha t => Subgroup.mem_subgroupOf.2 (by
      simpa using hn t t.2 a (Subgroup.mem_subgroupOf.1 ha))⟩
  rcases @IsSimpleGroup.eq_bot_or_eq_top_of_normal _ _ hT (A.subgroupOf T) hN with h | h
  · left
    rw [Subgroup.subgroupOf_eq_bot] at h
    exact (Subgroup.eq_bot_iff_forall A).2 fun a ha => Subgroup.disjoint_def.1 h ha (hA ha)
  · exact Or.inr (le_antisymm hA (Subgroup.subgroupOf_eq_top.1 h))

/-- The order of an internal direct product of an independent family of pairwise commuting
subgroups. -/
theorem card_iSup_of_iSupIndep [Finite G] {ι : Type*} [Fintype ι] (A : ι → Subgroup G)
    (hc : ∀ i j, i ≠ j → ∀ a ∈ A i, ∀ b ∈ A j, a * b = b * a) (hind : iSupIndep A) :
    Nat.card ↥(⨆ i, A i) = ∏ i, Nat.card (A i) := by
  have hcomm : Pairwise fun i j : ι => ∀ x y : G, x ∈ A i → y ∈ A j → Commute x y :=
    fun i j hij x y hx hy => hc i j hij x hx y hy
  have hinjc := Subgroup.injective_noncommPiCoprod_of_iSupIndep (hcomm := hcomm) hind
  have hr := Subgroup.noncommPiCoprod_range (hcomm := hcomm)
  rw [← hr, ← Nat.card_congr (MonoidHom.ofInjective hinjc).toEquiv, Nat.card_pi]

/-- If `g` conjugates `A` into `B` and `A` meets a point stabilizer nontrivially, then `B` meets
the stabilizer of the image point nontrivially. -/
theorem conj_inf_stabilizer_ne_bot {X : Type*} [MulAction G X] {A B : Subgroup G} {g : G}
    (hAB : ∀ a ∈ A, g * a * g⁻¹ ∈ B) {x : X} (h : A ⊓ stabilizer G x ≠ ⊥) :
    B ⊓ stabilizer G (g • x) ≠ ⊥ := by
  obtain ⟨⟨a, haA, hax⟩, ha1⟩ := Subgroup.ne_bot_iff_exists_ne_one.1 h
  intro hB
  have hax' : a • x = x := mem_stabilizer_iff.1 hax
  have hmem : g * a * g⁻¹ ∈ B ⊓ stabilizer G (g • x) := by
    refine ⟨hAB a haA, mem_stabilizer_iff.2 ?_⟩
    rw [mul_smul, mul_smul, inv_smul_smul, hax']
  rw [hB, Subgroup.mem_bot, conj_eq_one_iff] at hmem
  exact ha1 (Subtype.ext hmem)

end General

section SimpleProduct

variable {G : Type*} [Group G] {N : Subgroup G} {r : ℕ} {T : Fin r → Subgroup G}

namespace IsSimpleProduct

/-- The vendored `ProdSetup` structure of a simple product. -/
theorem prodSetup (hT : IsSimpleProduct N T) : ProdSetup N T :=
  ⟨hT.le, hT.commute, hT.iSup_eq, hT.card_eq⟩

theorem injective (hT : IsSimpleProduct N T) : Function.Injective T :=
  injective_of_nonab hT.nonabelian hT.commute

/-- Conjugation by `g` permutes the factors. -/
theorem exists_perm (hT : IsSimpleProduct N T) (g : G) :
    ∃ σ : Equiv.Perm (Fin r), ∀ i, (T i).map (MulAut.conj g).toMonoidHom = T (σ i) := by
  choose f hf using hT.conj g
  have hinj : Function.Injective f := fun a b hab => (idx_iff hT.injective (hf a) (hf b)).2 hab
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 hinj), hf⟩

/-- All factors have the same order. -/
theorem card_eq_card (hT : IsSimpleProduct N T) (i j : Fin r) :
    Nat.card (T i) = Nat.card (T j) := by
  obtain ⟨g, hg⟩ := hT.transitive i j
  rw [← hg, Subgroup.card_map_of_injective (MulAut.conj g).injective]

/-- `N` normalizes each factor. -/
theorem conj_mem (hT : IsSimpleProduct N T) {n : G} (hn : n ∈ N) (i : Fin r) {t : G}
    (ht : t ∈ T i) : n * t * n⁻¹ ∈ T i :=
  hT.prodSetup.conj_T_of_mem hn i t ht

/-- The factors are independent. -/
theorem iSupIndep [Finite G] (hT : IsSimpleProduct N T) : iSupIndep T := by
  intro i
  rw [Subgroup.disjoint_def]
  intro g hg hg'
  have h1 := hT.prodSetup.crd_eq_one i ⟨g, hT.le i hg⟩ hg'
  rw [hT.prodSetup.symm_single i g hg] at h1
  simpa using h1

/-- `|N| = |T i|^r`. -/
theorem card_eq_pow (hT : IsSimpleProduct N T) (i : Fin r) : Nat.card N = Nat.card (T i) ^ r := by
  rw [hT.card_eq, Finset.prod_congr rfl fun j _ => hT.card_eq_card j i, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]

/-- The factors of a simple product are unique: every factor of one decomposition of `N` is a
factor of any other (DM96 Thm. 4.3A(iv)). -/
theorem exists_eq [Finite G] (hT : IsSimpleProduct N T) {r' : ℕ} {T' : Fin r' → Subgroup G}
    (hT' : IsSimpleProduct N T') (i : Fin r) : ∃ j, T i = T' j := by
  by_contra hne
  have hne' : ∀ j, T i ≠ T' j := fun j h => hne ⟨j, h⟩
  have hbot : ∀ j, T i ⊓ T' j = ⊥ := by
    intro j
    have h1 : ∀ t ∈ T i, ∀ a ∈ T i ⊓ T' j, t * a * t⁻¹ ∈ T i ⊓ T' j := fun t ht a ha =>
      ⟨(T i).mul_mem ((T i).mul_mem ht ha.1) ((T i).inv_mem ht), hT'.conj_mem (hT.le i ht) j ha.2⟩
    rcases eq_bot_or_eq_of_normalizes (hT.simple i) inf_le_left h1 with h | h
    · exact h
    · have h2 : ∀ t ∈ T' j, ∀ a ∈ T i ⊓ T' j, t * a * t⁻¹ ∈ T i ⊓ T' j := fun t ht a ha =>
        ⟨hT.conj_mem (hT'.le j ht) i ha.1, (T' j).mul_mem ((T' j).mul_mem ht ha.2) ((T' j).inv_mem ht)⟩
      rcases eq_bot_or_eq_of_normalizes (hT'.simple j) inf_le_right h2 with h' | h'
      · exact h'
      · exact absurd (h.symm.trans h') (hne' j)
  have hcomm : ∀ a ∈ T i, ∀ j, ∀ b ∈ T' j, a * b = b * a := by
    intro a ha j b hb
    have hm1 : a * b * a⁻¹ * b⁻¹ ∈ T i := by
      rw [mul_assoc, mul_assoc]
      refine (T i).mul_mem ha ?_
      rw [← mul_assoc]
      exact hT.conj_mem (hT'.le j hb) i ((T i).inv_mem ha)
    have hm2 : a * b * a⁻¹ * b⁻¹ ∈ T' j :=
      (T' j).mul_mem (hT'.conj_mem (hT.le i ha) j hb) ((T' j).inv_mem hb)
    have h3 : a * b * a⁻¹ * b⁻¹ = 1 := by
      have : a * b * a⁻¹ * b⁻¹ ∈ T i ⊓ T' j := ⟨hm1, hm2⟩
      rwa [hbot j, Subgroup.mem_bot] at this
    calc a * b = a * b * a⁻¹ * b⁻¹ * (b * a) := by group
      _ = b * a := by rw [h3, one_mul]
  apply hT.nonabelian i
  refine isMulCommutative_iff.2 fun a b => Subtype.ext ?_
  have hb : (b : G) ∈ ⨆ j, T' j := by rw [hT'.iSup_eq]; exact hT.le i b.2
  exact comm_iSup_right T' a (fun j c hc => hcomm a a.2 j c hc) b hb

end IsSimpleProduct

end SimpleProduct

section Primitive

variable {G : Type*} [Group G] {H N : Subgroup G}

/-- A nontrivial normal subgroup is not contained in a subgroup with trivial normal core. -/
theorem not_le_of_normalCore_eq_bot (hcore : H.normalCore = ⊥) (hN : N.Normal) (hN0 : N ≠ ⊥) :
    ¬ N ≤ H := by
  intro h
  have := hN
  exact hN0 (le_bot_iff.1 (hcore ▸ Subgroup.normal_le_normalCore.2 h))

/-- A nontrivial normal subgroup is transitive: `N ⊔ H = ⊤` (DM96 Thm. 1.6A). -/
theorem sup_eq_top (hH : IsCoatom H) (hcore : H.normalCore = ⊥) (hN : N.Normal) (hN0 : N ≠ ⊥) :
    N ⊔ H = ⊤ :=
  hH.2 _ (lt_of_le_of_ne le_sup_right fun h =>
    not_le_of_normalCore_eq_bot hcore hN hN0 (le_sup_left.trans h.ge))

/-- With `N` normal and `N ⊔ H = ⊤`, every element is `h * n` with `h ∈ H`, `n ∈ N`. -/
theorem exists_eq_mul_of_sup_eq_top (hN : N.Normal) (hsup : N ⊔ H = ⊤) (g : G) :
    ∃ h ∈ H, ∃ n ∈ N, g = h * n := by
  have := hN
  have hg : g ∈ ((H ⊔ N : Subgroup G) : Set G) := by
    rw [sup_comm, hsup]; exact Subgroup.mem_top g
  rw [Subgroup.mul_normal] at hg
  obtain ⟨h, hh, n, hn, hg⟩ := hg
  exact ⟨h, hh, n, hn, hg.symm⟩

/-- **DM96 Thm. 4.2A(i)** (centralizers of transitive groups are semiregular), in subgroup form: the
centralizer of a nontrivial normal subgroup meets `H` trivially. -/
theorem centralizer_inf_eq_bot (hH : IsCoatom H) (hcore : H.normalCore = ⊥) (hN : N.Normal)
    (hN0 : N ≠ ⊥) : Subgroup.centralizer (N : Set G) ⊓ H = ⊥ := by
  have hsup := sup_eq_top hH hcore hN hN0
  rw [eq_bot_iff, ← hcore]
  rintro c ⟨hc, hcH⟩
  show ∀ b : G, b * c * b⁻¹ ∈ H
  intro b
  obtain ⟨h, hh, n, hn, rfl⟩ := exists_eq_mul_of_sup_eq_top hN hsup b
  have hnc : n * c = c * n := Subgroup.mem_centralizer_iff.1 hc n hn
  have e : h * n * c * (h * n)⁻¹ = h * c * h⁻¹ := by
    calc h * n * c * (h * n)⁻¹ = h * (n * c) * n⁻¹ * h⁻¹ := by group
      _ = h * (c * n) * n⁻¹ * h⁻¹ := by rw [hnc]
      _ = h * c * h⁻¹ := by group
  rw [e]
  exact H.mul_mem (H.mul_mem hh hcH) (H.inv_mem hh)

/-- `|X| = |N : N_x|` for a nontrivial normal subgroup `N` (it is transitive):
`H.index * |N ⊓ H| = |N|`. -/
theorem index_mul_card_inf [Finite G] (hH : IsCoatom H) (hcore : H.normalCore = ⊥)
    (hN : N.Normal) (hN0 : N ≠ ⊥) : H.index * Nat.card ↥(N ⊓ H) = Nat.card N := by
  have := hN
  have hsup := sup_eq_top hH hcore hN hN0
  have h1 : N.relIndex (N ⊔ H) = N.relIndex H := Subgroup.relIndex_sup_left H N
  rw [hsup, Subgroup.relIndex_top_right] at h1
  have h3 := Subgroup.card_mul_index N
  have h4 := Subgroup.card_mul_index H
  have h5 : N.relIndex H * Nat.card ↥(N ⊓ H) = Nat.card H := Subgroup.relIndex_mul_card N H
  rw [← h1] at h5
  have hne : N.index ≠ 0 := Subgroup.index_ne_zero_of_finite
  have key : N.index * Nat.card N = N.index * (H.index * Nat.card ↥(N ⊓ H)) := by
    rw [mul_comm N.index (Nat.card N), h3, ← h4, ← h5]; ring
  exact (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hne) key).symm

/-- A minimal normal subgroup that is not regular (`N ⊓ H ≠ ⊥`) is nonabelian (DM96 Thm. 4.3B). -/
theorem nonabelian_of_inf_ne_bot (hH : IsCoatom H) (hcore : H.normalCore = ⊥)
    (hN : IsMinimalNormal N) (h : N ⊓ H ≠ ⊥) : ¬ IsMulCommutative N := by
  intro hc
  have hsup := sup_eq_top hH hcore hN.1 hN.2.1
  have hnorm : (N ⊓ H).Normal := by
    refine ⟨fun a ha g => ?_⟩
    obtain ⟨h', hh, n, hn, rfl⟩ := exists_eq_mul_of_sup_eq_top hN.1 hsup g
    have hna : n * a = a * n := congrArg Subtype.val (hc.is_comm.comm ⟨n, hn⟩ ⟨a, ha.1⟩)
    have e : h' * n * a * (h' * n)⁻¹ = h' * a * h'⁻¹ := by
      calc h' * n * a * (h' * n)⁻¹ = h' * (n * a) * n⁻¹ * h'⁻¹ := by group
        _ = h' * (a * n) * n⁻¹ * h'⁻¹ := by rw [hna]
        _ = h' * a * h'⁻¹ := by group
    rw [e]
    exact ⟨hN.1.conj_mem a ha.1 h', H.mul_mem (H.mul_mem hh ha.2) (H.inv_mem hh)⟩
  apply h
  rw [eq_bot_iff, ← hcore]
  exact Subgroup.normal_le_normalCore.2 inf_le_right

/-- A nonregular minimal normal subgroup is the unique minimal normal subgroup (DM96 Thm. 4.3B). -/
theorem eq_of_inf_ne_bot (hH : IsCoatom H) (hcore : H.normalCore = ⊥) (hN : IsMinimalNormal N)
    (h : N ⊓ H ≠ ⊥) {M : Subgroup G} (hM : IsMinimalNormal M) : M = N := by
  by_contra hne
  have hdis : M ⊓ N = ⊥ := by
    have := hM.1
    have := hN.1
    rcases hN.2.2 (M ⊓ N) inferInstance inf_le_right with h' | h'
    · exact h'
    · exfalso
      rcases hM.2.2 N hN.1 (h'.ge.trans inf_le_left) with h'' | h''
      · exact hN.2.1 h''
      · exact hne h''.symm
  have hle : N ≤ Subgroup.centralizer (M : Set G) := by
    intro n hn
    rw [Subgroup.mem_centralizer_iff]
    intro m hm
    exact (Subgroup.commute_of_normal_of_disjoint M N hM.1 hN.1 (disjoint_iff.2 hdis) m n hm hn).eq
  apply h
  rw [eq_bot_iff]
  calc N ⊓ H ≤ Subgroup.centralizer (M : Set G) ⊓ H := inf_le_inf_right H hle
    _ = ⊥ := centralizer_inf_eq_bot hH hcore hM.1 hM.2.1

/-- A nonregular minimal normal subgroup `N` is self-centralizing: `C_G(N) = 1`
(DM96 Thm. 4.3B(iii)); so `G` embeds in `Aut(N)` by conjugation (Luk87 Step 7). -/
theorem centralizer_eq_bot [Finite G] (hH : IsCoatom H) (hcore : H.normalCore = ⊥)
    (hN : IsMinimalNormal N) (h : N ⊓ H ≠ ⊥) : Subgroup.centralizer (N : Set G) = ⊥ := by
  by_contra hC
  have := hN.1
  obtain ⟨M, hM, hMC⟩ := exists_isMinimalNormal_le (Subgroup.normal_centralizer (H := N)) hC
  rw [eq_of_inf_ne_bot hH hcore hN h hM] at hMC
  apply nonabelian_of_inf_ne_bot hH hcore hN h
  exact ⟨⟨fun a b => Subtype.ext (Subgroup.mem_centralizer_iff.1 (hMC b.2) a a.2)⟩⟩

/-- `H` permutes the factors of `N` transitively (as `G = H N` and `N` normalizes each factor). -/
theorem IsSimpleProduct.exists_mem_map_eq {r : ℕ} {T : Fin r → Subgroup G}
    (hT : IsSimpleProduct N T) (hN : N.Normal) (hsup : N ⊔ H = ⊤) (i j : Fin r) :
    ∃ h ∈ H, (T i).map (MulAut.conj h).toMonoidHom = T j := by
  obtain ⟨g, hg⟩ := hT.transitive i j
  obtain ⟨h, hh, n, hn, rfl⟩ := exists_eq_mul_of_sup_eq_top hN hsup g
  refine ⟨h, hh, ?_⟩
  rw [← hg, ← map_conj_map, hT.prodSetup.map_conj_of_mem hn]

/-- Conjugation by `h ∈ H` mapping `T i` onto `T j` maps `T i ⊓ H` into `T j ⊓ H`. -/
theorem conj_mem_inf_of_map_eq {r : ℕ} {T : Fin r → Subgroup G} {h : G} (hh : h ∈ H) {i j : Fin r}
    (hij : (T i).map (MulAut.conj h).toMonoidHom = T j) {a : G} (ha : a ∈ T i ⊓ H) :
    h * a * h⁻¹ ∈ T j ⊓ H :=
  ⟨conj_mem_of_map_eq hij ha.1, H.mul_mem (H.mul_mem hh ha.2) (H.inv_mem hh)⟩

/-- All `T i ⊓ H` have the same order. -/
theorem IsSimpleProduct.card_inf_eq {r : ℕ} {T : Fin r → Subgroup G} (hT : IsSimpleProduct N T)
    (hN : N.Normal) (hsup : N ⊔ H = ⊤) (i j : Fin r) :
    Nat.card ↥(T i ⊓ H) = Nat.card ↥(T j ⊓ H) := by
  obtain ⟨h, hh, hij⟩ := hT.exists_mem_map_eq hN hsup i j
  have heq : (T i ⊓ H).map (MulAut.conj h).toMonoidHom = T j ⊓ H := by
    refine le_antisymm ?_ fun y hy => ?_
    · rintro _ ⟨a, ha, rfl⟩
      exact conj_mem_inf_of_map_eq hh hij ha
    · refine ⟨h⁻¹ * y * h, ⟨?_, ?_⟩, ?_⟩
      · have hy1 : y ∈ (T i).map (MulAut.conj h).toMonoidHom := by rw [hij]; exact hy.1
        exact (mem_cj (g := h) (T := T i)).1 hy1
      · exact H.mul_mem (H.mul_mem (H.inv_mem hh) hy.2) hh
      · simp [MulAut.conj_apply, mul_assoc]
  rw [← heq, Subgroup.card_map_of_injective (MulAut.conj h).injective]

end Primitive

section Cases

variable {G : Type*} [Group G] {H N : Subgroup G} {r : ℕ} {T : Fin r → Subgroup G}

/-- In Case 2 some factor meets `H` nontrivially. -/
theorem IsCase2.exists_inf_ne_bot (h : IsCase2 N T H) : ∃ i, T i ⊓ H ≠ ⊥ := by
  by_contra hne
  have hne' : ∀ i, T i ⊓ H = ⊥ := fun i => not_not.1 fun h' => hne ⟨i, h'⟩
  apply (bot_lt_iff_ne_bot.1 h.1)
  rw [h.2.2]
  simp [hne']

/-- In Case 2 every factor meets `H` nontrivially (`1 < T_{ix}`). -/
theorem IsCase2.inf_ne_bot (hH : IsCoatom H) (hcore : H.normalCore = ⊥) (hN : IsMinimalNormal N)
    (hT : IsSimpleProduct N T) (h : IsCase2 N T H) (j : Fin r) : T j ⊓ H ≠ ⊥ := by
  obtain ⟨i, hi⟩ := h.exists_inf_ne_bot
  obtain ⟨g, hg, hgij⟩ := hT.exists_mem_map_eq hN.1 (sup_eq_top hH hcore hN.1 hN.2.1) i j
  obtain ⟨a, ha1⟩ := Subgroup.ne_bot_iff_exists_ne_one.1 hi
  intro hj
  have hmem := conj_mem_inf_of_map_eq hg hgij a.2
  rw [hj, Subgroup.mem_bot, conj_eq_one_iff] at hmem
  exact ha1 (Subtype.ext hmem)

/-- In Case 2 no factor lies in `H` (`T_{ix} < T_i`). -/
theorem IsCase2.inf_lt (hH : IsCoatom H) (hcore : H.normalCore = ⊥) (hN : IsMinimalNormal N)
    (hT : IsSimpleProduct N T) (h : IsCase2 N T H) (j : Fin r) : T j ⊓ H < T j := by
  refine lt_of_le_of_ne inf_le_left fun hj => ?_
  have hsup := sup_eq_top hH hcore hN.1 hN.2.1
  have hjH : T j ≤ H := inf_eq_left.1 hj
  have hle : ∀ i, T i ≤ H := by
    intro i t ht
    obtain ⟨g, hg, hgji⟩ := hT.exists_mem_map_eq hN.1 hsup j i
    have ht1 : t ∈ (T j).map (MulAut.conj g).toMonoidHom := by rw [hgji]; exact ht
    have hs : g⁻¹ * t * g ∈ T j := (mem_cj (g := g) (T := T j)).1 ht1
    have e : t = g * (g⁻¹ * t * g) * g⁻¹ := by group
    rw [e]
    exact H.mul_mem (H.mul_mem hg (hjH hs)) (H.inv_mem hg)
  have hNH : N ≤ H := hT.iSup_eq ▸ iSup_le hle
  exact h.2.1.ne (inf_eq_left.2 hNH)

/-- Luk87 Case 2 order formula: `|X| · |T_{ix}|^r = |T_i|^r`. -/
theorem IsCase2.index_mul [Finite G] (hH : IsCoatom H) (hcore : H.normalCore = ⊥)
    (hN : IsMinimalNormal N) (hT : IsSimpleProduct N T) (h : IsCase2 N T H) (i : Fin r) :
    H.index * Nat.card ↥(T i ⊓ H) ^ r = Nat.card (T i) ^ r := by
  have hsup := sup_eq_top hH hcore hN.1 hN.2.1
  have hcard : Nat.card ↥(N ⊓ H) = Nat.card ↥(T i ⊓ H) ^ r := by
    rw [h.2.2, card_iSup_of_iSupIndep (fun j => T j ⊓ H)
      (fun j j' hjj' a ha b hb => hT.commute j j' hjj' a ha.1 b hb.1)
      (hT.iSupIndep.mono fun j => inf_le_left),
      Finset.prod_congr rfl fun j _ => hT.card_inf_eq hN.1 hsup j i, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
  rw [← hcard, index_mul_card_inf hH hcore hN.1 hN.2.1, hT.card_eq_pow i]

/-- In Case 3 every factor meets `H` trivially (`T_{ix} = 1`). -/
theorem IsCase3Data.inf_eq_bot {k l : ℕ} {β : Fin r → Fin l} (h : IsCase3Data N T H k l β)
    (hT : IsSimpleProduct N T) (i : Fin r) : T i ⊓ H = ⊥ := by
  classical
  obtain ⟨⟨j, hj⟩, hji⟩ : ∃ b : {j // β j = β i}, b ≠ ⟨i, rfl⟩ := by
    apply Fintype.exists_ne_of_one_lt_card
    rw [← Nat.card_eq_fintype_card, h.card_cell]
    exact h.one_lt
  have hij : i ≠ j := fun e => hji (Subtype.ext e.symm)
  have hD := h.diag_inf (β i) j hj
  rw [eq_bot_iff] at hD ⊢
  intro t ht
  refine hD ⟨⟨⟨hT.le i ht.1, ht.2⟩, ?_⟩, ?_⟩
  · exact Subgroup.mem_iSup_of_mem i (Subgroup.mem_iSup_of_mem rfl ht.1)
  · exact Subgroup.mem_iSup_of_mem i (Subgroup.mem_iSup_of_mem rfl
      (Subgroup.mem_iSup_of_mem hij ht.1))

/-- In Case 3 the point stabilizer of `N` is nontrivial. -/
theorem IsCase3Data.inf_ne_bot [Finite G] {k l : ℕ} {β : Fin r → Fin l}
    (h : IsCase3Data N T H k l β)
    (hT : IsSimpleProduct N T) (hN0 : N ≠ ⊥) : N ⊓ H ≠ ⊥ := by
  obtain ⟨i⟩ : Nonempty (Fin r) := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    apply hN0
    rw [← hT.iSup_eq]
    exact iSup_of_empty _
  intro h0
  have hle : N ⊓ H ⊓ cellGrp T β (β i) = ⊥ := le_bot_iff.1 (h0 ▸ inf_le_left)
  have hc := h.diag_card (β i) i rfl
  rw [hle, Subgroup.card_bot] at hc
  have := hT.simple i
  have h1 : 1 < Nat.card (T i) := Finite.one_lt_card
  omega

/-- Elements of different cells commute. -/
theorem cellGrp_commute (hT : IsSimpleProduct N T) {l : ℕ} (β : Fin r → Fin l) {c c' : Fin l}
    (hcc' : c ≠ c') {a b : G} (ha : a ∈ cellGrp T β c) (hb : b ∈ cellGrp T β c') :
    a * b = b * a := by
  have h1 : cellGrp T β c ≤ Subgroup.centralizer (cellGrp T β c' : Set G) := by
    refine iSup₂_le fun i hi => ?_
    intro a' ha'
    rw [Subgroup.mem_centralizer_iff]
    intro b' hb'
    have h2 : cellGrp T β c' ≤ Subgroup.centralizer ({a'} : Set G) := by
      refine iSup₂_le fun j hj => ?_
      intro b'' hb''
      rw [Subgroup.mem_centralizer_iff]
      intro x hx
      rw [Set.mem_singleton_iff] at hx
      subst hx
      exact hT.commute i j (fun e => hcc' (by rw [← hi, ← hj, e])) x ha' b'' hb''
    exact ((Subgroup.mem_centralizer_iff.1 (h2 hb')) a' rfl).symm
  exact (Subgroup.mem_centralizer_iff.1 (h1 ha) b hb).symm

/-- A coordinate of an element of a cell product vanishes outside the cell. -/
theorem crd_eq_one_of_mem_cellGrp [Finite G] (hT : IsSimpleProduct N T) {l : ℕ}
    (β : Fin r → Fin l) {c : Fin l} {g : G} (hgN : g ∈ N) (hg : g ∈ cellGrp T β c) {i : Fin r}
    (hi : β i ≠ c) : (hT.prodSetup.equiv.symm ⟨g, hgN⟩ i : G) = 1 := by
  refine hT.prodSetup.crd_eq_one i ⟨g, hgN⟩ ?_
  refine (iSup₂_le fun j hj => ?_ : cellGrp T β c ≤ ⨆ (j : Fin r) (_ : j ≠ i), T j) hg
  exact le_iSup₂_of_le j (fun e => hi (e ▸ hj)) le_rfl

/-- The cell products are independent. -/
theorem cellGrp_iSupIndep [Finite G] (hT : IsSimpleProduct N T) {l : ℕ} (β : Fin r → Fin l) :
    iSupIndep (cellGrp T β) := by
  intro c
  rw [Subgroup.disjoint_def]
  intro g hg hg'
  have hgN : g ∈ N := (iSup₂_le fun i _ => hT.le i : cellGrp T β c ≤ N) hg
  set S := hT.prodSetup
  have hx : S.equiv.symm ⟨g, hgN⟩ = 1 := by
    funext i
    apply Subtype.ext
    by_cases hi : β i = c
    · refine S.crd_eq_one i ⟨g, hgN⟩ ?_
      refine (iSup₂_le fun c' hc' => iSup₂_le fun j hj => ?_ :
        (⨆ (c' : Fin l) (_ : c' ≠ c), cellGrp T β c') ≤ ⨆ (j : Fin r) (_ : j ≠ i), T j) hg'
      exact le_iSup₂_of_le j (fun e => hc' (by rw [← hj, e, hi])) le_rfl
    · exact crd_eq_one_of_mem_cellGrp hT β hgN hg hi
  have : (⟨g, hgN⟩ : N) = 1 := by rw [← S.equiv.apply_symm_apply ⟨g, hgN⟩, hx, map_one]
  exact congrArg Subtype.val this

/-- Luk87 Case 3 order formula: `|X| · |T|^l = |T|^r`. -/
theorem IsCase3Data.index_mul [Finite G] (hH : IsCoatom H) (hcore : H.normalCore = ⊥)
    (hN : IsMinimalNormal N) (hT : IsSimpleProduct N T) {k l : ℕ} {β : Fin r → Fin l}
    (h : IsCase3Data N T H k l β) (i : Fin r) :
    H.index * Nat.card (T i) ^ l = Nat.card (T i) ^ r := by
  have hcellne : ∀ c, ∃ j, β j = c := by
    intro c
    have hpos : 0 < Nat.card {j // β j = c} := by rw [h.card_cell]; exact by have := h.one_lt; omega
    obtain ⟨⟨j, hj⟩⟩ := Nat.card_pos_iff.1 hpos |>.1
    exact ⟨j, hj⟩
  have hcard : Nat.card ↥(N ⊓ H) = Nat.card (T i) ^ l := by
    rw [h.eq_iSup, card_iSup_of_iSupIndep (fun c => N ⊓ H ⊓ cellGrp T β c)
      (fun c c' hcc' a ha b hb => cellGrp_commute hT β hcc' ha.2 hb.2)
      ((cellGrp_iSupIndep hT β).mono fun c => inf_le_right)]
    rw [Finset.prod_congr rfl fun c _ => by
      obtain ⟨j, hj⟩ := hcellne c
      rw [h.diag_card c j hj, hT.card_eq_card j i], Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
  rw [← hcard, index_mul_card_inf hH hcore hN.1 hN.2.1, hT.card_eq_pow i]

/-- Case 2 and Case 3 exclude each other. -/
theorem not_isCase2_and_isCase3 (hT : IsSimpleProduct N T) :
    ¬ (IsCase2 N T H ∧ IsCase3 N T H) := by
  rintro ⟨h2, ⟨k, l, β, h3⟩⟩
  obtain ⟨i, hi⟩ := h2.exists_inf_ne_bot
  exact hi (h3.inf_eq_bot hT i)

end Cases

section Main

variable {G : Type*} [Group G] [Finite G] {H N : Subgroup G} {r : ℕ} {T : Fin r → Subgroup G}

/-- Product type (DM96 Thm. 4.6A, Case 1): if `∏ πᵢ(N ⊓ K) = N ⊓ K` then
`N ⊓ K = ⨆ i, T i ⊓ K`. Adapted from the vendored `case_prod`. -/
theorem eq_iSup_inf_of_prod {K : Subgroup G} (S : ProdSetup N T)
    (hprod : ∀ x, x ∈ projP (Dsub S (N ⊓ K)) → x ∈ Dsub S (N ⊓ K)) :
    N ⊓ K = ⨆ i, T i ⊓ K := by
  refine le_antisymm ?_ (iSup_le fun i => le_inf (inf_le_left.trans (S.le i)) inf_le_right)
  intro h hh
  set x := S.equiv.symm ⟨h, hh.1⟩ with hx
  have hxD : x ∈ Dsub S (N ⊓ K) := by
    rw [mem_Dsub, hx, MulEquiv.apply_symm_apply]; exact hh
  have hmem : ∀ i, (x i : G) ∈ T i ⊓ K := by
    intro i
    have h1 : (Pi.mulSingle i (x i) : ∀ i, T i) ∈ projP (Dsub S (N ⊓ K)) := by
      intro j _
      by_cases hji : j = i
      · subst hji
        exact ⟨x, hxD, by simp⟩
      · rw [Pi.mulSingle_eq_of_ne hji]; exact Subgroup.one_mem _
    have h2 := hprod _ h1
    rw [mem_Dsub, S.equiv_single] at h2
    exact ⟨(x i).2, h2.2⟩
  have := S.mem_iSup (fun i => T i ⊓ K) x hmem
  simpa [hx] using this

/-- Diagonal type (DM96 Thm. 4.6A, Subcases 2′ and 2″), for a given labelling `β` of the classes of
the relation "coordinates vanish together" (`RelD`): if `N ⊓ H` is a subdirect product of the
factors, then Case 3 holds with cells the fibres of `β`. -/
theorem isCase3_of_rel (hH : IsCoatom H) (hN : IsMinimalNormal N) (hT : IsSimpleProduct N T)
    (hNK : ¬ N ≤ H) (hsd : ∀ i (t : T i), ∃ z ∈ Dsub hT.prodSetup (N ⊓ H), z i = t) {l : ℕ}
    (β : Fin r → Fin l) (hβ : ∀ i i', β i = β i' ↔ RelD hT.prodSetup (N ⊓ H) i i')
    (hβs : Function.Surjective β) : IsCase3 N T H := by
  classical
  have := hN.1
  have := hT.simple
  have hTi := hT.injective
  have hblock : BlockInvariant T β := blockInv_of_rel hT.prodSetup hTi hH hNK hT.conj β hβ
  obtain ⟨heq, hlt⟩ :=
    case_sub hT.prodSetup hH hNK hN.2.2 hT.nonabelian hT.simple hT.conj hsd β hβ hβs
  obtain ⟨φ, hφ⟩ := subdirect_simple_eq_diag_canon (S := fun i => T i) hT.nonabelian
    (Dsub hT.prodSetup (N ⊓ H)) (fun i t => by
      obtain ⟨z, hz, hzt⟩ := hsd i t
      exact ⟨⟨z, hz⟩, hzt⟩)
  have hDmem : ∀ {g : G} (hg : g ∈ N ⊓ H),
      hT.prodSetup.equiv.symm ⟨g, hg.1⟩ ∈ Dsub hT.prodSetup (N ⊓ H) := by
    intro g hg
    rw [mem_Dsub, MulEquiv.apply_symm_apply]; exact hg
  -- restricting the coordinates of an element of `N ⊓ H` to a cell stays in `N ⊓ H`
  have hcellD : ∀ (c : Fin l) (z : ∀ i, T i), z ∈ Dsub hT.prodSetup (N ⊓ H) →
      (fun j => if β j = c then z j else 1) ∈ Dsub hT.prodSetup (N ⊓ H) := by
    intro c z hz
    rw [hφ]
    intro i j hR
    have hb : β i = β j := (hβ i j).2 hR
    by_cases hs : β i = c
    · have hs' : β j = c := hb.symm.trans hs
      rw [ite_eq_left hs, ite_eq_left hs']
      exact (hφ z).1 hz i j hR
    · have hs' : ¬ β j = c := fun h' => hs (hb.trans h')
      rw [ite_eq_right hs, ite_eq_right hs', map_one]
  have hcellmem : ∀ (c : Fin l) (z : ∀ i, T i),
      ((hT.prodSetup.equiv (fun j => if β j = c then z j else 1) : N) : G) ∈ cellGrp T β c := by
    intro c z
    refine hT.prodSetup.mem_iSup (fun i => ⨆ (_ : β i = c), T i) _ fun i => ?_
    by_cases hc : β i = c
    · rw [ite_eq_left hc]
      exact Subgroup.mem_iSup_of_mem hc (z i).2
    · rw [ite_eq_right hc]
      exact Subgroup.one_mem _
  -- the diagonal property of each `D_c`
  have hdiag_inf : ∀ c i, β i = c →
      N ⊓ H ⊓ cellGrp T β c ⊓ (⨆ (j : Fin r) (_ : β j = c) (_ : j ≠ i), T j) = ⊥ := by
    intro c i hic
    rw [eq_bot_iff]
    rintro g ⟨⟨hgNH, hgc⟩, hgi⟩
    have hgN : g ∈ N := hgNH.1
    have hxD := hDmem hgNH
    have hxi : hT.prodSetup.equiv.symm ⟨g, hgN⟩ i = 1 := by
      apply Subtype.ext
      refine hT.prodSetup.crd_eq_one i ⟨g, hgN⟩ ?_
      refine (iSup_le fun j => iSup_le fun _ => iSup_le fun hji => ?_ :
        (⨆ (j : Fin r) (_ : β j = c) (_ : j ≠ i), T j) ≤ ⨆ (j : Fin r) (_ : j ≠ i), T j) hgi
      exact le_iSup₂_of_le j hji le_rfl
    have hx1 : hT.prodSetup.equiv.symm ⟨g, hgN⟩ = 1 := by
      funext j
      by_cases hj : β j = c
      · exact ((hβ i j).1 (hic.trans hj.symm) _ hxD).1 hxi
      · exact Subtype.ext (crd_eq_one_of_mem_cellGrp hT β hgN hgc hj)
    have : (⟨g, hgN⟩ : N) = 1 := by
      rw [← hT.prodSetup.equiv.apply_symm_apply ⟨g, hgN⟩, hx1, map_one]
    exact Subgroup.mem_bot.2 (congrArg Subtype.val this)
  have hdiag_card : ∀ c i, β i = c → Nat.card ↥(N ⊓ H ⊓ cellGrp T β c) = Nat.card (T i) := by
    intro c i hic
    let f : ↥(N ⊓ H ⊓ cellGrp T β c) → T i := fun g => hT.prodSetup.equiv.symm ⟨g.1, g.2.1.1⟩ i
    have hinj : Function.Injective f := by
      intro a b hab
      have hxa := hDmem a.2.1
      have hxb := hDmem b.2.1
      have hab' : hT.prodSetup.equiv.symm ⟨a.1, a.2.1.1⟩ =
          hT.prodSetup.equiv.symm ⟨b.1, b.2.1.1⟩ := by
        funext j
        by_cases hj : β j = c
        · have hR : RelD hT.prodSetup (N ⊓ H) i j := (hβ i j).1 (hic.trans hj.symm)
          rw [(hφ _).1 hxa i j hR, (hφ _).1 hxb i j hR]
          exact congrArg _ hab
        · apply Subtype.ext
          rw [crd_eq_one_of_mem_cellGrp hT β a.2.1.1 a.2.2 hj,
            crd_eq_one_of_mem_cellGrp hT β b.2.1.1 b.2.2 hj]
      have hab'' := hT.prodSetup.equiv.symm.injective hab'
      exact Subtype.ext (Subtype.mk.inj hab'')
    have hsurj : Function.Surjective f := by
      intro t
      obtain ⟨z, hz, hzt⟩ := hsd i t
      have hgNH : ((hT.prodSetup.equiv (fun j => if β j = c then z j else 1) : N) : G) ∈
          N ⊓ H := hcellD c z hz
      refine ⟨⟨_, hgNH, hcellmem c z⟩, ?_⟩
      change hT.prodSetup.equiv.symm (hT.prodSetup.equiv (fun j => if β j = c then z j else 1)) i
        = t
      rw [MulEquiv.symm_apply_apply, ite_eq_left hic]
      exact hzt
    exact Nat.card_congr (Equiv.ofBijective f ⟨hinj, hsurj⟩)
  -- the cells have equal sizes
  obtain ⟨i0⟩ : Nonempty (Fin r) := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    apply hN.2.1
    rw [← hT.iSup_eq]
    exact iSup_of_empty _
  have hcellmap : ∀ (g : G) (σ : Equiv.Perm (Fin r)),
      (∀ i, (T i).map (MulAut.conj g).toMonoidHom = T (σ i)) →
      ∀ i i', β i = β i' ↔ β (σ i) = β (σ i') := by
    intro g σ hσ i i'
    refine ⟨fun h => hblock g i i' (σ i) (σ i') h (hσ i) (hσ i'), fun h => ?_⟩
    refine hblock g⁻¹ (σ i) (σ i') i i' h ?_ ?_
    · rw [← hσ i, map_conj_map, inv_mul_cancel, map_conj_one]
    · rw [← hσ i', map_conj_map, inv_mul_cancel, map_conj_one]
  have hcard : ∀ c, Nat.card {i // β i = c} = Nat.card {i // β i = β i0} := by
    intro c
    obtain ⟨j, rfl⟩ := hβs c
    obtain ⟨g, hg⟩ := hT.transitive i0 j
    obtain ⟨σ, hσ⟩ := hT.exists_perm g
    have hσ0 : σ i0 = j := hTi ((hσ i0).symm.trans hg)
    exact (Nat.card_congr (σ.subtypeEquiv fun i => by rw [hcellmap g σ hσ i i0, hσ0])).symm
  -- the cell size is at least two
  have hk : 1 < Nat.card {i // β i = β i0} := by
    by_contra hk
    have hsub : Subsingleton {i // β i = β i0} := Finite.card_le_one_iff_subsingleton.1 (by omega)
    have hone : ∀ i, β i = β i0 → i = i0 := fun i h =>
      congrArg Subtype.val (Subsingleton.elim (⟨i, h⟩ : {i // β i = β i0}) ⟨i0, rfl⟩)
    have hcell : cellGrp T β (β i0) = T i0 :=
      le_antisymm (iSup₂_le fun i hi => by rw [hone i hi]) (le_iSup₂_of_le i0 rfl le_rfl)
    have hlt0 := hlt (β i0)
    rw [← cellGrp_eq_blockGrp, hcell] at hlt0
    have hc := hdiag_card (β i0) i0 rfl
    rw [hcell] at hc
    exact hlt0.ne (Subgroup.eq_of_le_of_card_ge hlt0.le hc.ge)
  -- `r = k l`
  have hr : r = Nat.card {i // β i = β i0} * l := by
    have h1 := Nat.card_congr (Equiv.sigmaFiberEquiv β)
    rw [Nat.card_sigma, Nat.card_eq_fintype_card (α := Fin r), Fintype.card_fin] at h1
    have h2 : ∑ a, Nat.card {x // β x = a} = Nat.card {i // β i = β i0} * l := by
      rw [Finset.sum_congr rfl fun c _ => hcard c, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul, mul_comm]
    exact h1.symm.trans h2
  exact ⟨_, _, β, ⟨hk, hr, hcard, hblock, heq, hdiag_inf, hdiag_card⟩⟩

/-- Diagonal type (DM96 Thm. 4.6A, Subcases 2′ and 2″): if `N ⊓ H` is a subdirect product of the
factors, then Case 3 holds, with cells the classes of "coordinates vanish together". -/
theorem isCase3_of_subdirect (hH : IsCoatom H) (hN : IsMinimalNormal N) (hT : IsSimpleProduct N T)
    (hNK : ¬ N ≤ H) (hsd : ∀ i (t : T i), ∃ z ∈ Dsub hT.prodSetup (N ⊓ H), z i = t) :
    IsCase3 N T H := by
  classical
  obtain ⟨l, β, hβ, hβs⟩ : ∃ (l : ℕ) (β : Fin r → Fin l),
      (∀ i i', β i = β i' ↔ RelD hT.prodSetup (N ⊓ H) i i') ∧ Function.Surjective β := by
    let rr : Setoid (Fin r) :=
      ⟨RelD hT.prodSetup (N ⊓ H), ⟨RelD.refl hT.prodSetup _, RelD.symm, RelD.trans⟩⟩
    let e := Fintype.equivFin (Quotient rr)
    refine ⟨_, fun i => e (Quotient.mk rr i), fun i i' =>
      e.injective.eq_iff.trans (Quotient.eq (r := rr)), fun c => ?_⟩
    obtain ⟨i, hi⟩ := Quotient.exists_rep (e.symm c)
    exact ⟨i, by simp [hi]⟩
  exact isCase3_of_rel hH hN hT hNK hsd β hβ hβs

/-- **Luks's Prop. 2.1, for a fixed minimal normal subgroup.** Let `H` be a maximal subgroup of the
finite group `G` with trivial normal core (a point stabilizer of a faithful primitive action), and
`N = T 0 × ⋯ × T (r-1)` a minimal normal subgroup with nonabelian simple factors. Then `N` acts
regularly (`N ⊓ H = ⊥`), or Case 2 holds, or Case 3 holds. -/
theorem trichotomy (hH : IsCoatom H) (hcore : H.normalCore = ⊥) (hN : IsMinimalNormal N)
    (hT : IsSimpleProduct N T) : N ⊓ H = ⊥ ∨ IsCase2 N T H ∨ IsCase3 N T H := by
  by_cases h0 : N ⊓ H = ⊥
  · exact Or.inl h0
  right
  have := hN.1
  have hNK : ¬ N ≤ H := not_le_of_normalCore_eq_bot hcore hN.1 hN.2.1
  rcases projP_cases hT.prodSetup hT.injective hH hNK hN.2.2 h0 hT.conj with hprod | hsd
  · exact Or.inl ⟨bot_lt_iff_ne_bot.2 h0, lt_of_le_of_ne inf_le_left fun h => hNK (h.ge.trans
      inf_le_right), eq_iSup_inf_of_prod hT.prodSetup hprod⟩
  · exact Or.inr (isCase3_of_subdirect hH hN hT hNK hsd)

/-- **Luks's Prop. 2.1** (Luk87, p. 90). Let `H` be a maximal subgroup of the finite group `G` with
trivial normal core (equivalently, the point stabilizer of a faithful primitive action). Then
* Case 1: some nontrivial normal subgroup acts regularly (`N ⊓ H = ⊥`); or
* the socle `N = T 0 × ⋯ × T (r-1)` is nonabelian and the unique minimal normal subgroup, and
  Case 2 or Case 3 holds at `H`.
The cases exclude each other (`prop21_exclusive`). -/
theorem prop21 (hH : IsCoatom H) (hcore : H.normalCore = ⊥) :
    (∃ N : Subgroup G, N.Normal ∧ N ≠ ⊥ ∧ N ⊓ H = ⊥) ∨
    ∃ (N : Subgroup G) (r : ℕ) (T : Fin r → Subgroup G), IsMinimalNormal N ∧
      (∀ M, IsMinimalNormal M → M = N) ∧ IsSimpleProduct N T ∧
      (IsCase2 N T H ∨ IsCase3 N T H) := by
  have htop : (⊥ : Subgroup G) ≠ ⊤ := fun h => hH.1 (eq_top_iff.2 (by rw [← h]; exact bot_le))
  obtain ⟨N, hN⟩ := exists_isMinimalNormal htop
  by_cases h0 : N ⊓ H = ⊥
  · exact Or.inl ⟨N, hN.1, hN.2.1, h0⟩
  right
  obtain ⟨r, T, hT⟩ := exists_isSimpleProduct hN (nonabelian_of_inf_ne_bot hH hcore hN h0)
  refine ⟨N, r, T, hN, fun M hM => eq_of_inf_ne_bot hH hcore hN h0 hM, hT, ?_⟩
  rcases trichotomy hH hcore hN hT with h | h
  · exact absurd h h0
  · exact h

/-- **Exactly one case** of Luks's Prop. 2.1 holds: Case 1 excludes Cases 2 and 3, and Case 2
excludes Case 3 (for any choice of the socle factors). -/
theorem prop21_exclusive :
    ¬ ((∃ N : Subgroup G, N.Normal ∧ N ≠ ⊥ ∧ N ⊓ H = ⊥) ∧
      ∃ (N : Subgroup G) (r : ℕ) (T : Fin r → Subgroup G), IsMinimalNormal N ∧
        (∀ M, IsMinimalNormal M → M = N) ∧ IsSimpleProduct N T ∧
        (IsCase2 N T H ∨ IsCase3 N T H)) ∧
    ¬ ((∃ (N : Subgroup G) (r : ℕ) (T : Fin r → Subgroup G), IsMinimalNormal N ∧
        (∀ M, IsMinimalNormal M → M = N) ∧ IsSimpleProduct N T ∧ IsCase2 N T H) ∧
      ∃ (N : Subgroup G) (r : ℕ) (T : Fin r → Subgroup G), IsMinimalNormal N ∧
        (∀ M, IsMinimalNormal M → M = N) ∧ IsSimpleProduct N T ∧ IsCase3 N T H) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨N₁, hN₁, hN₁0, h₁⟩, ⟨N, r, T, hN, hu, hT, hc⟩⟩
    obtain ⟨M, hM, hMN₁⟩ := exists_isMinimalNormal_le hN₁ hN₁0
    rw [hu M hM] at hMN₁
    have h0 : N ⊓ H = ⊥ := le_bot_iff.1 (h₁ ▸ inf_le_inf_right H hMN₁)
    rcases hc with h2 | ⟨k, l, β, h3⟩
    · exact (bot_lt_iff_ne_bot.1 h2.1) h0
    · exact h3.inf_ne_bot hT hN.2.1 h0
  · rintro ⟨⟨N, r, T, hN, hu, hT, h2⟩, ⟨N', r', T', hN', _, hT', ⟨k, l, β, h3⟩⟩⟩
    rw [hu N' hN'] at hT' h3
    obtain ⟨i, hi⟩ := h2.exists_inf_ne_bot
    obtain ⟨j, hj⟩ := hT.exists_eq hT' i
    exact hi (hj ▸ h3.inf_eq_bot hT' j)

/-- Discrimination of the cases (used in Luk87, Claims 1 and 2): for nonregular `N`, Case 2 holds
iff some factor meets `H` nontrivially. -/
theorem isCase2_iff (hH : IsCoatom H) (hcore : H.normalCore = ⊥) (hN : IsMinimalNormal N)
    (hT : IsSimpleProduct N T) (h0 : N ⊓ H ≠ ⊥) : IsCase2 N T H ↔ ∃ i, T i ⊓ H ≠ ⊥ := by
  refine ⟨fun h => h.exists_inf_ne_bot, fun ⟨i, hi⟩ => ?_⟩
  rcases trichotomy hH hcore hN hT with h | h | ⟨k, l, β, h3⟩
  · exact absurd h h0
  · exact h
  · exact absurd (h3.inf_eq_bot hT i) hi

end Main

section Action

variable {G : Type*} [Group G] {X : Type*} [MulAction G X]

/-- In a primitive action on a nontrivial set, point stabilizers are maximal subgroups. -/
theorem isCoatom_stabilizer [Nontrivial X] [IsPreprimitive G X] (x : X) :
    IsCoatom (stabilizer G x) :=
  IsPreprimitive.isCoatom_stabilizer_of_isPreprimitive (G := G) (X := X) x

/-- In a faithful transitive action, point stabilizers have trivial normal core. -/
theorem normalCore_stabilizer_eq_bot [FaithfulSMul G X] [IsPretransitive G X] (x : X) :
    (stabilizer G x).normalCore = ⊥ := by
  rw [eq_bot_iff]
  intro g hg
  rw [Subgroup.mem_bot]
  apply eq_of_smul_eq_smul (α := X)
  intro y
  obtain ⟨b, rfl⟩ := exists_smul_eq G x y
  have h1 : b⁻¹ * g * b⁻¹⁻¹ ∈ stabilizer G x := hg b⁻¹
  rw [inv_inv, mem_stabilizer_iff] at h1
  calc g • b • x = b • (b⁻¹ * g * b) • x := by
        rw [smul_smul, smul_smul, show b * (b⁻¹ * g * b) = g * b by group]
    _ = b • x := by rw [h1]
    _ = (1 : G) • b • x := (one_smul G _).symm

/-- **Luks's Prop. 2.1, action form.** Let the finite group `G` act faithfully and primitively on a
set `X` with at least two points. Then either some nontrivial normal subgroup acts regularly
(Case 1), or the socle `N = T 0 × ⋯ × T (r-1)` is nonabelian and the unique minimal normal
subgroup, and Case 2 holds at every point stabilizer, or Case 3 holds at every point stabilizer. -/
theorem prop21_action [Finite G] [Nontrivial X] [FaithfulSMul G X] [IsPreprimitive G X] :
    (∃ N : Subgroup G, N.Normal ∧ N ≠ ⊥ ∧ ∀ x : X, N ⊓ stabilizer G x = ⊥) ∨
    ∃ (N : Subgroup G) (r : ℕ) (T : Fin r → Subgroup G), IsMinimalNormal N ∧
      (∀ M, IsMinimalNormal M → M = N) ∧ IsSimpleProduct N T ∧
      ((∀ x : X, IsCase2 N T (stabilizer G x)) ∨ ∀ x : X, IsCase3 N T (stabilizer G x)) := by
  obtain ⟨x0⟩ := (inferInstance : Nonempty X)
  rcases prop21 (isCoatom_stabilizer (G := G) x0) (normalCore_stabilizer_eq_bot (G := G) x0) with
    ⟨N, hN, hN0, h0⟩ | ⟨N, r, T, hN, hu, hT, hc⟩
  · left
    refine ⟨N, hN, hN0, fun x => ?_⟩
    obtain ⟨g, rfl⟩ := exists_smul_eq G x0 x
    by_contra hne
    have := conj_inf_stabilizer_ne_bot (A := N) (B := N) (g := g⁻¹)
      (fun a ha => hN.conj_mem a ha g⁻¹) hne
    rw [inv_smul_smul] at this
    exact this h0
  · right
    refine ⟨N, r, T, hN, hu, hT, ?_⟩
    have hne0 : N ⊓ stabilizer G x0 ≠ ⊥ := by
      rcases hc with h2 | ⟨k, l, β, h3⟩
      · exact bot_lt_iff_ne_bot.1 h2.1
      · exact h3.inf_ne_bot hT hN.2.1
    have hne : ∀ x : X, N ⊓ stabilizer G x ≠ ⊥ := by
      intro x
      obtain ⟨g, rfl⟩ := exists_smul_eq G x0 x
      exact conj_inf_stabilizer_ne_bot (fun a ha => hN.1.conj_mem a ha g) hne0
    have htr : ∀ x : X, (∃ i, T i ⊓ stabilizer G x ≠ ⊥) → ∀ y : X,
        ∃ i, T i ⊓ stabilizer G y ≠ ⊥ := by
      rintro x ⟨i, hi⟩ y
      obtain ⟨g, rfl⟩ := exists_smul_eq G x y
      obtain ⟨σ, hσ⟩ := hT.exists_perm g
      exact ⟨σ i, conj_inf_stabilizer_ne_bot (fun a ha => conj_mem_of_map_eq (hσ i) ha) hi⟩
    have hcx : ∀ x : X, IsCoatom (stabilizer G x) := isCoatom_stabilizer
    have hcc : ∀ x : X, (stabilizer G x).normalCore = ⊥ := normalCore_stabilizer_eq_bot
    rcases hc with h2 | ⟨k, l, β, h3⟩
    · left
      intro x
      rw [isCase2_iff (hcx x) (hcc x) hN hT (hne x)]
      exact htr x0 h2.exists_inf_ne_bot x
    · right
      intro x
      rcases trichotomy (hcx x) (hcc x) hN hT with h | h | h
      · exact absurd h (hne x)
      · obtain ⟨i, hi⟩ := htr x h.exists_inf_ne_bot x0
        exact absurd (h3.inf_eq_bot hT i) hi
      · exact h

/-- In a transitive action, `|X|` is the index of a point stabilizer. -/
theorem index_stabilizer_eq [IsPretransitive G X] (x : X) :
    (stabilizer G x).index = Nat.card X :=
  index_stabilizer_of_transitive G x

end Action

end ShortestVectorLIP.ONanScott
