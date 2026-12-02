import ShortestVectorLIP.Algorithm.SW19.CLHyperMeasure

/-!
# [SW19, Lemma 12]: CL_Hyper is a canonical labeling (M9, F5)

`clHyper_spec`: the step function `clHyper` of `Algorithm/SW19/CLHyper.lean` satisfies the frozen
step specification `HyperStepSpec` with the potential `hyperMeasure` of
`Algorithm/SW19/CLHyperMeasure.lean`, for all toolkit functions satisfying their frozen
specifications (`MergeSpec`, `BranchesSpec`, `HalfSpec`, `MinOrbitSpec`, `LiftLabelSpec`,
`SerSpec`).

## Proof outline ([SW19, Lemma 12], pp. 15–17)

The step is a case distinction whose cases are isomorphism invariant (`CLHyper.isCL_ite`); each case
is a canonical labeling on its part of the domain:

* `K = ∅` (E2): `isCL_hyper_nil` (F3).
* `|A| ≤ 1` (`isCL_hyperBase`): by Condition (A) each of the two classes "`Sᵢ ∩ A = ∅`" and
  "`Sᵢ ∩ A = A`" has at most one hyperedge, so the list of cosets of the iterated instance is
  ordered isomorphism invariantly; the automorphisms of the tuple
  `(Δ₁ρ₁, Label(S₁)↑V, Δ₂ρ₂, Label(S₂)↑V, Δρ)` stabilize the hyperedges (`Label(S)↑V` has group
  `Stab(S)`), hence `K` ("`Aut((K, Δρ)) = Δ₁ ∩ Stab(S₁) ∩ Δ₂ ∩ Stab(S₂) ∩ Δ`").
* Transitive (`isCL_hyperTrans`): the branch lemma `isCL_branch` (F3) with the canonical half; the
  recursive calls are valid and of smaller potential: the group `Ψ` of a branch stabilizes the
  pulled-back half, so its orbits within `A` have at most `⌈|A|/2⌉ < |A|` elements
  (`hyperMeasure_branch_lt`).
* Intransitive (`isCL_hyperIntrans`), with `A₁ = minOrbit D A`, `A₂ = A ∖ A₁`:
  - `s = t`, `s = 1`: the same hypergraph with the smaller focus `A₁`, resp. `A₂`, satisfies (A)
    (`isCL_hyperIntrans_eq`, `isCL_hyperIntrans_one`);
  - `1 < s < t` (`isCL_hyperMixed`): (CL1) from the invariance of bundles (`isoBy_bundles`),
    of (CL1) of the recursive calls, of the keys `Rᵢ` and of the ordered partition
    (`isoBy_ordClasses`); (CL2) from relative object replacement (E5,
    `IsCL.isoBy_iff_isoBy_coset`): an automorphism of the tuple `(K₁^Hyper, …, K_r^Hyper, Δρ)` maps
    each entry `(Θᵢτᵢ, Rᵢ)` to an entry of the same class, i.e. of the same canonical form, hence
    maps the bundle `Kᵢ` to a bundle (SW19: "Because of the object replacement lemma …"); bundles
    partition `K` (`isoBy_of_isoBy_bundles`).

All recursive calls are on valid instances of strictly smaller potential (plan D7 with E4).

## Notes on [SW19]

No gap beyond plan §6 was found. E2 (`K = ∅`) is handled by returning `Δρ`. In the case `|A| ≤ 1`
with `|K| = 2`, SW19's renaming "`S₁ ∩ A = ∅` and `S₂ ∩ A = A`" is exactly what makes the iterated
instance isomorphism invariant (`forall₂_base_filter`). `Label(S)↑V` determines `S` only up to
`S ∈ {∅, V}` (both give all labelings), but only `φ(S) ↦ Label(φ(S))↑V` and
`Aut(Label(S)↑V) ≤ Stab(S)` are used (`isoBy_liftLabel`, `map_eq_of_mem_liftLabel_group`).
Lemma 9 is used relative to `Δρ` and to the parameter `A₂` (E5).
-/

namespace ShortestVectorLIP.Algorithm.SW19

open Equiv

namespace CLHyper

/-! ### Generic helpers -/

section Generic

variable {N : ℕ}

/-- **Gluing along an isomorphism invariant case distinction**: if related valid pairs fall into the
same case, canonical labelings on the two cases form a canonical labeling. -/
theorem isCL_ite {I : Type*} {emb : I → HFObj N} {Dom : I → LCoset N → Prop}
    (P : I → LCoset N → Prop) [∀ x D, Decidable (P x D)] {f g : I → LCoset N → LCoset N}
    (hP : ∀ (φ : Perm (Fin N)) (x y : I) (D D' : LCoset N), Dom x D → Dom y D' →
      HFObj.IsoBy φ (HFObj.pair (emb x) D.1 D.2) (HFObj.pair (emb y) D'.1 D'.2) →
      (P x D ↔ P y D'))
    (hf : IsCL emb (fun x D => Dom x D ∧ P x D) f)
    (hg : IsCL emb (fun x D => Dom x D ∧ ¬P x D) g) :
    IsCL emb Dom fun x D => if P x D then f x D else g x D := by
  refine ⟨fun φ x y D D' hx hy h ℓ => ?_, fun x D hx => ?_⟩
  · by_cases hp : P x D
    · have hp' : P y D' := (hP φ x y D D' hx hy h).1 hp
      rw [ite_eq_left hp, ite_eq_left hp']
      exact hf.iso_invariant φ x y D D' ⟨hx, hp⟩ ⟨hy, hp'⟩ h ℓ
    · have hp' : ¬P y D' := fun h' => hp ((hP φ x y D D' hx hy h).2 h')
      rw [ite_eq_right hp, ite_eq_right hp']
      exact hg.iso_invariant φ x y D D' ⟨hx, hp⟩ ⟨hy, hp'⟩ h ℓ
  · by_cases hp : P x D
    · rw [ite_eq_left hp]
      exact hf.aut_coset x D ⟨hx, hp⟩
    · rw [ite_eq_right hp]
      exact hg.aut_coset x D ⟨hx, hp⟩

/-- Relabeling a pair (a `2`-tuple): componentwise. -/
theorem isoBy_tuple_two_iff {φ : Perm (Fin N)} {a b a' b' : HFObj N} :
    HFObj.IsoBy φ (.tuple [a, b]) (.tuple [a', b']) ↔ HFObj.IsoBy φ a a' ∧ HFObj.IsoBy φ b b' := by
  rw [isoBy_tuple_cons_iff, isoBy_tuple_cons_iff]
  exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, isoBy_tuple_nil φ⟩⟩

/-- Corresponding sets of objects give corresponding sets of derived objects. -/
theorem isoBy_set_map_of_imp {α β : Type*} {e q : α → HFObj N} {e' q' : β → HFObj N}
    {l : List α} {l' : List β} {φ : Perm (Fin N)}
    (hq : ∀ a ∈ l, ∀ b ∈ l', HFObj.IsoBy φ (e a) (e' b) → HFObj.IsoBy φ (q a) (q' b))
    (h : HFObj.IsoBy φ (.set (l.map e)) (.set (l'.map e'))) :
    HFObj.IsoBy φ (.set (l.map q)) (.set (l'.map q')) := by
  obtain ⟨h₁, h₂⟩ := isoBy_set_map_iff.1 h
  refine isoBy_set_map_iff.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
  · obtain ⟨b, hb, hab⟩ := h₁ a ha
    exact ⟨b, hb, hq a ha b hb hab⟩
  · obtain ⟨a, ha, hab⟩ := h₂ b hb
    exact ⟨a, ha, hq a ha b hb hab⟩

/-- Injectivity of keys transfers along an implication between keys. -/
theorem nodup_map_of_imp {α β γ : Type*} {l : List α} {f : α → β} {g : α → γ}
    (h : (l.map f).Nodup) (hfg : ∀ a ∈ l, ∀ b ∈ l, g a = g b → f a = f b) : (l.map g).Nodup := by
  have hl : l.Nodup := List.Nodup.of_map f h
  exact List.Nodup.map_on (fun a ha b hb hab =>
    (List.nodup_map_iff_inj_on hl).1 h a ha b hb (hfg a ha b hb hab)) hl

/-- A list with injective but constant keys has at most one entry. -/
theorem length_le_one_of_nodup_map_const {α β : Type*} {l : List α} {f : α → β} {c : β}
    (h : (l.map f).Nodup) (hc : ∀ a ∈ l, f a = c) : l.length ≤ 1 := by
  rcases l with _ | ⟨a, _ | ⟨b, t⟩⟩
  · simp
  · simp
  · exfalso
    rw [List.map_cons, List.map_cons, List.nodup_cons] at h
    exact h.1 (List.mem_cons.2 (Or.inl (by
      rw [hc a List.mem_cons_self, hc b (List.mem_cons_of_mem _ List.mem_cons_self)])))

/-- Corresponding lists of length at most one are related entrywise. -/
theorem forall₂_of_corr_of_length_le_one {α β : Type*} {R : α → β → Prop} {l : List α}
    {l' : List β} (h₁ : ∀ a ∈ l, ∃ b ∈ l', R a b) (h₂ : ∀ b ∈ l', ∃ a ∈ l, R a b)
    (hl : l.length ≤ 1) (hl' : l'.length ≤ 1) : List.Forall₂ R l l' := by
  rcases l with _ | ⟨a, _ | ⟨a₂, t⟩⟩
  · rcases l' with _ | ⟨b, t'⟩
    · exact List.Forall₂.nil
    · obtain ⟨a, ha, -⟩ := h₂ b List.mem_cons_self
      exact absurd ha List.not_mem_nil
  · rcases l' with _ | ⟨b, _ | ⟨b₂, t'⟩⟩
    · obtain ⟨b, hb, -⟩ := h₁ a List.mem_cons_self
      exact absurd hb List.not_mem_nil
    · obtain ⟨b', hb', hab⟩ := h₁ a List.mem_cons_self
      rw [List.mem_singleton] at hb'
      subst hb'
      exact List.Forall₂.cons hab List.Forall₂.nil
    · simp at hl'
  · simp at hl

/-- Entrywise related lists give entrywise related `flatMap`s. -/
theorem forall₂_flatMap {α β γ δ : Type*} {R : α → β → Prop} {S : γ → δ → Prop}
    {f : α → List γ} {g : β → List δ} (hfg : ∀ a b, R a b → List.Forall₂ S (f a) (g b)) :
    ∀ {l : List α} {l' : List β}, List.Forall₂ R l l' →
      List.Forall₂ S (l.flatMap f) (l'.flatMap g)
  | _, _, List.Forall₂.nil => List.Forall₂.nil
  | _, _, List.Forall₂.cons hab hl => by
    rw [List.flatMap_cons, List.flatMap_cons]
    exact List.rel_append (hfg _ _ hab) (forall₂_flatMap hfg hl)

/-- A group stabilizing `A` and `B` stabilizes `A ∖ B`. -/
theorem stabilizes_sdiff {G : Subgroup (Perm (Fin N))} {A B : Finset (Fin N)}
    (hA : Stabilizes G A) (hB : Stabilizes G B) : Stabilizes G (A \ B) := by
  intro τ hτ v hv
  obtain ⟨hvA, hvB⟩ := Finset.mem_sdiff.1 hv
  refine Finset.mem_sdiff.2 ⟨hA τ hτ v hvA, fun h => hvB ?_⟩
  have := hB τ⁻¹ (G.inv_mem hτ) _ h
  rwa [perm_inv_apply_apply] at this

/-- Agreement on `A₁` and on `A ∖ A₁` is agreement on `A`. -/
theorem inter_eq_of_inter_eq {A A₁ S T : Finset (Fin N)} (hA : A₁ ⊆ A) (h₁ : S ∩ A₁ = T ∩ A₁)
    (h₂ : S ∩ (A \ A₁) = T ∩ (A \ A₁)) : S ∩ A = T ∩ A := by
  rw [← Finset.union_sdiff_of_subset hA, Finset.inter_union_distrib_left,
    Finset.inter_union_distrib_left, h₁, h₂]

end Generic

/-! ### The canonical orbit -/

section MinOrbit

variable {N : ℕ} {minOrbit : ∀ {N : ℕ}, LCoset N → Finset (Fin N) → Finset (Fin N)}

/-- `MinOrbitSpec`, restated without the beta-redex of the frozen statement. -/
theorem minOrbit_spec (hmo : MinOrbitSpec minOrbit) {D : LCoset N} {A : Finset (Fin N)}
    (hA : A.Nonempty) (hstab : Stabilizes D.group A) :
    (∃ a ∈ A, ∀ v, v ∈ minOrbit D A ↔ ∃ σ ∈ D.group, σ a = v) ∧
      ∀ (φ : Perm (Fin N)) (D' : LCoset N), HFObj.IsoBy φ D.obj D'.obj →
        minOrbit D' (A.map φ.toEmbedding) = (minOrbit D A).map φ.toEmbedding :=
  hmo N D A hA hstab

theorem minOrbit_subset (hmo : MinOrbitSpec minOrbit) {D : LCoset N} {A : Finset (Fin N)}
    (hA : A.Nonempty) (hstab : Stabilizes D.group A) : minOrbit D A ⊆ A := by
  obtain ⟨⟨a, ha, hmem⟩, -⟩ := minOrbit_spec hmo hA hstab
  intro v hv
  obtain ⟨σ, hσ, rfl⟩ := (hmem v).1 hv
  exact hstab σ hσ a ha

theorem minOrbit_nonempty (hmo : MinOrbitSpec minOrbit) {D : LCoset N} {A : Finset (Fin N)}
    (hA : A.Nonempty) (hstab : Stabilizes D.group A) : (minOrbit D A).Nonempty := by
  obtain ⟨⟨a, _, hmem⟩, -⟩ := minOrbit_spec hmo hA hstab
  exact ⟨a, (hmem a).2 ⟨1, D.group.one_mem, rfl⟩⟩

theorem stabilizes_minOrbit (hmo : MinOrbitSpec minOrbit) {D : LCoset N} {A : Finset (Fin N)}
    (hA : A.Nonempty) (hstab : Stabilizes D.group A) : Stabilizes D.group (minOrbit D A) := by
  obtain ⟨⟨a, _, hmem⟩, -⟩ := minOrbit_spec hmo hA hstab
  intro τ hτ v hv
  obtain ⟨σ, hσ, rfl⟩ := (hmem v).1 hv
  exact (hmem _).2 ⟨τ * σ, D.group.mul_mem hτ hσ, rfl⟩

/-- The canonical orbit is relabeled with the instance. -/
theorem map_minOrbit_eq (hmo : MinOrbitSpec minOrbit) {D D' : LCoset N} {A A' : Finset (Fin N)}
    (hA0 : A.Nonempty) (hstab : Stabilizes D.group A) {φ : Perm (Fin N)}
    (hA : A.map φ.toEmbedding = A') (hD : HFObj.IsoBy φ D.obj D'.obj) :
    (minOrbit D A).map φ.toEmbedding = minOrbit D' A' := by
  rw [← hA]
  exact ((minOrbit_spec hmo hA0 hstab).2 φ D' hD).symm

/-- The transitivity test: if the canonical orbit is `A`, then `Δ` is transitive on `A`. -/
theorem transitive_of_minOrbit_eq (hmo : MinOrbitSpec minOrbit) {D : LCoset N}
    {A : Finset (Fin N)} (hA : A.Nonempty) (hstab : Stabilizes D.group A) (h : minOrbit D A = A) :
    ∃ a ∈ A, ∀ v ∈ A, ∃ σ ∈ D.group, σ a = v := by
  obtain ⟨⟨a, ha, hmem⟩, -⟩ := minOrbit_spec hmo hA hstab
  exact ⟨a, ha, fun v hv => (hmem v).1 (by rw [h]; exact hv)⟩

/-- **The facts of the intransitive case** at `(x, D)`, for `A₁ = minOrbit D A` and
`A₂ = A ∖ A₁`. -/
structure IntransCtx (minOrbit : ∀ {N : ℕ}, LCoset N → Finset (Fin N) → Finset (Fin N))
    (x : HyperInst N) (D : LCoset N) : Prop where
  stab : Stabilizes D.group x.A
  nodup : (x.K.map fun p => p.2 ∩ x.A).Nodup
  ne : x.A.Nonempty
  sub₁ : minOrbit D x.A ⊆ x.A
  ne₁ : (minOrbit D x.A).Nonempty
  stab₁ : Stabilizes D.group (minOrbit D x.A)
  stab₂ : Stabilizes D.group (x.A \ minOrbit D x.A)
  lt₁ : (minOrbit D x.A).card < x.A.card
  lt₂ : (x.A \ minOrbit D x.A).card < x.A.card

theorem IntransCtx.mk' (hmo : MinOrbitSpec minOrbit) {x : HyperInst N} {D : LCoset N}
    (hx : hyperValid x D) (h2 : 2 ≤ x.A.card) (hne : minOrbit D x.A ≠ x.A) :
    IntransCtx minOrbit x D := by
  obtain ⟨hstab, hnd⟩ := hyperValid_iff.1 hx
  have hA : x.A.Nonempty := Finset.card_pos.1 (by omega)
  have hsub := minOrbit_subset hmo hA hstab
  have hne₁ := minOrbit_nonempty hmo hA hstab
  have hstab₁ := stabilizes_minOrbit hmo hA hstab
  have hlt₁ : (minOrbit D x.A).card < x.A.card :=
    Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hsub, hne⟩)
  have hlt₂ : (x.A \ minOrbit D x.A).card < x.A.card := by
    have h₁ := Finset.card_sdiff_add_card_eq_card hsub
    have h₂ := Finset.card_pos.2 hne₁
    omega
  exact ⟨hstab, hnd, hA, hsub, hne₁, hstab₁, stabilizes_sdiff hstab hstab₁, hlt₁, hlt₂⟩

end MinOrbit

/-! ### Bundles -/

section Bundles

variable {N : ℕ}

theorem sublist_of_mem_hyperBundles {A₁ : Finset (Fin N)} {K : List (LCoset N × Finset (Fin N))}
    {b : List (LCoset N × Finset (Fin N))} (hb : b ∈ hyperBundles A₁ K) : b.Sublist K := by
  obtain ⟨x₀, -, rfl⟩ := mem_bundles_iff.1 hb
  exact List.filter_sublist

theorem hyperBundleKey_eq_of_forall {A₁ : Finset (Fin N)} {l : List (LCoset N × Finset (Fin N))}
    {k : Finset (Fin N)} (hl : l ≠ []) (h : ∀ p ∈ l, p.2 ∩ A₁ = k) : hyperBundleKey A₁ l = k := by
  cases l with
  | nil => exact absurd rfl hl
  | cons q l => exact h q List.mem_cons_self

/-- The key `Rᵢ` of a bundle is `Sⱼ ∩ A₁` for every hyperedge of the bundle. -/
theorem hyperBundleKey_eq {A₁ : Finset (Fin N)} {K : List (LCoset N × Finset (Fin N))}
    {b : List (LCoset N × Finset (Fin N))} (hb : b ∈ hyperBundles A₁ K)
    {p : LCoset N × Finset (Fin N)} (hp : p ∈ b) : hyperBundleKey A₁ b = p.2 ∩ A₁ :=
  hyperBundleKey_eq_of_forall (ne_nil_of_mem_bundles hb) fun _ hq => key_eq_of_mem_bundles hb hq hp

theorem hyperBundleKey_subset (A₁ : Finset (Fin N)) (b : List (LCoset N × Finset (Fin N))) :
    hyperBundleKey A₁ b ⊆ A₁ := by
  cases b with
  | nil => exact Finset.empty_subset _
  | cons q b => exact Finset.inter_subset_right

/-- The keys of the bundles are the distinct keys `Sᵢ ∩ A₁`. -/
theorem map_hyperBundleKey_hyperBundles (A₁ : Finset (Fin N))
    (K : List (LCoset N × Finset (Fin N))) :
    (hyperBundles A₁ K).map (hyperBundleKey A₁) = (K.map fun p => p.2 ∩ A₁).dedup := by
  rw [hyperBundles, bundles, List.map_map]
  conv_rhs => rw [← List.map_id (K.map fun p => p.2 ∩ A₁).dedup]
  refine List.map_congr_left fun k hk => ?_
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 (List.mem_dedup.1 hk)
  simp only [Function.comp_apply, id]
  exact hyperBundleKey_eq_of_forall
    (List.ne_nil_of_mem (List.mem_filter.2 ⟨hp, decide_eq_true rfl⟩))
    fun q hq => of_decide_eq_true (List.mem_filter.1 hq).2

/-- Distinct bundles have distinct keys. -/
theorem nodup_map_hyperBundleKey (A₁ : Finset (Fin N)) (K : List (LCoset N × Finset (Fin N))) :
    ((hyperBundles A₁ K).map (hyperBundleKey A₁)).Nodup := by
  rw [map_hyperBundleKey_hyperBundles]
  exact List.nodup_dedup _

theorem length_hyperBundles_le (A₁ : Finset (Fin N)) (K : List (LCoset N × Finset (Fin N))) :
    (hyperBundles A₁ K).length ≤ K.length :=
  length_bundles_le _ _

/-- `s = t`: the keys `Sᵢ ∩ A₁` are pairwise distinct. -/
theorem nodup_of_length_hyperBundles_eq {A₁ : Finset (Fin N)}
    {K : List (LCoset N × Finset (Fin N))} (h : (hyperBundles A₁ K).length = K.length) :
    (K.map fun p => p.2 ∩ A₁).Nodup := by
  rw [hyperBundles, bundles, List.length_map] at h
  have e : (K.map fun p => p.2 ∩ A₁).dedup = K.map fun p => p.2 ∩ A₁ :=
    (List.dedup_sublist _).eq_of_length (by rw [h, List.length_map])
  rw [← e]
  exact List.nodup_dedup _

/-- `s = 1`: all keys `Sᵢ ∩ A₁` agree. -/
theorem key_eq_of_length_hyperBundles_eq_one {A₁ : Finset (Fin N)}
    {K : List (LCoset N × Finset (Fin N))} (h : (hyperBundles A₁ K).length = 1)
    {p q : LCoset N × Finset (Fin N)} (hp : p ∈ K) (hq : q ∈ K) : p.2 ∩ A₁ = q.2 ∩ A₁ := by
  rw [hyperBundles, bundles, List.length_map, List.length_eq_one_iff] at h
  obtain ⟨k, hk⟩ := h
  have hp' : p.2 ∩ A₁ ∈ (K.map fun p => p.2 ∩ A₁).dedup :=
    List.mem_dedup.2 (List.mem_map_of_mem (f := fun p => p.2 ∩ A₁) hp)
  have hq' : q.2 ∩ A₁ ∈ (K.map fun p => p.2 ∩ A₁).dedup :=
    List.mem_dedup.2 (List.mem_map_of_mem (f := fun p => p.2 ∩ A₁) hq)
  rw [hk, List.mem_singleton] at hp' hq'
  rw [hp', hq']

/-- **Bundles are isomorphism invariant**: relabeling the hypergraph and `A₁` relabels the set of
bundles. -/
theorem isoBy_hyperBundles {φ : Perm (Fin N)} {K K' : List (LCoset N × Finset (Fin N))}
    {A₁ A₁' : Finset (Fin N)}
    (hK : HFObj.IsoBy φ (.set (K.map hyperEdge)) (.set (K'.map hyperEdge)))
    (hA₁ : A₁.map φ.toEmbedding = A₁') :
    HFObj.IsoBy φ (.set ((hyperBundles A₁ K).map fun b => .set (b.map hyperEdge)))
      (.set ((hyperBundles A₁' K').map fun b => .set (b.map hyperEdge))) := by
  obtain ⟨h₁, h₂⟩ := isoBy_hyperEdgeSet_iff.1 hK
  refine isoBy_bundles h₁ h₂ fun p₁ _ p₂ _ q₁ _ q₂ _ h₁' h₂' => ?_
  rw [← (isoBy_hyperEdge_iff.1 h₁').2, ← (isoBy_hyperEdge_iff.1 h₂').2, ← hA₁,
    ← Finset.map_inter, ← Finset.map_inter, Finset.map_inj]

end Bundles

/-! ### The base case `|A| ≤ 1` -/

section Base

variable {N : ℕ} {liftLabel : ∀ {N : ℕ}, Finset (Fin N) → LCoset N}

/-- `LiftLabelSpec`, restated without the beta-redex of the frozen statement. -/
theorem liftLabel_spec (hll : LiftLabelSpec liftLabel) (S : Finset (Fin N)) (γ : Perm (Fin N)) :
    γ ∈ (liftLabel S).carrier ↔ ∀ v, v ∈ S ↔ (γ v : ℕ) < S.card :=
  hll N S γ

/-- Relabeling `Label(S)↑V`: `(Label(S)↑V)^φ = Label(φ(S))↑V`. -/
theorem isoBy_liftLabel (hll : LiftLabelSpec liftLabel) (S : Finset (Fin N)) (φ : Perm (Fin N)) :
    HFObj.IsoBy φ (liftLabel S).obj (liftLabel (S.map φ.toEmbedding)).obj := by
  rw [LCoset.isoBy_obj_iff]
  intro ℓ
  rw [liftLabel_spec hll, liftLabel_spec hll, Finset.card_map]
  constructor
  · intro h v
    have := h (φ v)
    rw [Perm.mul_apply]
    rwa [mem_map_perm, perm_inv_apply_apply] at this
  · intro h v
    have := h (φ⁻¹ v)
    rwa [Perm.mul_apply, perm_apply_inv_apply, ← mem_map_perm] at this

/-- The automorphisms of `Label(S)↑V` stabilize `S`. -/
theorem map_eq_of_mem_liftLabel_group (hll : LiftLabelSpec liftLabel) {S : Finset (Fin N)}
    {σ : Perm (Fin N)} (hσ : σ ∈ (liftLabel S).group) : S.map σ.toEmbedding = S := by
  have h₁ := (liftLabel_spec hll S _).1 (LCoset.rep_mem (liftLabel S))
  have h₂ := (liftLabel_spec hll S _).1 (LCoset.mul_mem_carrier (LCoset.rep_mem (liftLabel S)) hσ)
  ext w
  rw [mem_map_perm, h₂ (σ⁻¹ w), h₁ w, Perm.mul_apply, perm_apply_inv_apply]

/-- The coset and the lifted labeling coset of every hyperedge occur in the base list. -/
theorem mem_hyperBaseList {x : HyperInst N} {p : LCoset N × Finset (Fin N)} (hp : p ∈ x.K) :
    p.1 ∈ hyperBaseList liftLabel x ∧ liftLabel p.2 ∈ hyperBaseList liftLabel x := by
  have hp' : p ∈ (x.K.filter fun p => decide (p.2 ∩ x.A = ∅)) ++
      x.K.filter fun p => !decide (p.2 ∩ x.A = ∅) := by
    rw [List.mem_append, List.mem_filter, List.mem_filter]
    by_cases h : p.2 ∩ x.A = ∅
    · exact Or.inl ⟨hp, by simp [h]⟩
    · exact Or.inr ⟨hp, by simp [h]⟩
  unfold hyperBaseList
  rw [List.mem_flatMap, List.mem_flatMap]
  exact ⟨⟨p, hp', List.mem_cons_self⟩, ⟨p, hp', List.mem_cons_of_mem _ List.mem_cons_self⟩⟩

/-- **The ordering of the base case is canonical**: for a key test `q` invariant under relabeling,
the hyperedges passing the test correspond entrywise, if there is at most one on each side. -/
theorem forall₂_base_filter {φ : Perm (Fin N)} {x y : HyperInst N} {q : Finset (Fin N) → Bool}
    (hq : ∀ T : Finset (Fin N), q (T.map φ.toEmbedding) = q T)
    (hK : HFObj.IsoBy φ (.set (x.K.map hyperEdge)) (.set (y.K.map hyperEdge)))
    (hA : x.A.map φ.toEmbedding = y.A) (hlx : (x.K.filter fun p => q (p.2 ∩ x.A)).length ≤ 1)
    (hly : (y.K.filter fun p => q (p.2 ∩ y.A)).length ≤ 1) :
    List.Forall₂ (fun p p' => HFObj.IsoBy φ (hyperEdge p) (hyperEdge p'))
      (x.K.filter fun p => q (p.2 ∩ x.A)) (y.K.filter fun p => q (p.2 ∩ y.A)) := by
  obtain ⟨h₁, h₂⟩ := isoBy_hyperEdgeSet_iff.1 hK
  have hkey : ∀ p p' : LCoset N × Finset (Fin N), HFObj.IsoBy φ (hyperEdge p) (hyperEdge p') →
      p'.2 ∩ y.A = (p.2 ∩ x.A).map φ.toEmbedding := fun p p' h => by
    rw [← (isoBy_hyperEdge_iff.1 h).2, ← hA, Finset.map_inter]
  refine forall₂_of_corr_of_length_le_one (fun p hp => ?_) (fun p' hp' => ?_) hlx hly
  · obtain ⟨hpK, hpq⟩ := List.mem_filter.1 hp
    obtain ⟨p', hp'K, hpp'⟩ := h₁ p hpK
    exact ⟨p', List.mem_filter.2 ⟨hp'K, by rw [hkey p p' hpp', hq]; exact hpq⟩, hpp'⟩
  · obtain ⟨hp'K, hp'q⟩ := List.mem_filter.1 hp'
    obtain ⟨p, hpK, hpp'⟩ := h₂ p' hp'K
    exact ⟨p, List.mem_filter.2 ⟨hpK, by rw [← hq, ← hkey p p' hpp']; exact hp'q⟩, hpp'⟩

/-- By Condition (A), at most one hyperedge misses the focus. -/
theorem length_filter_empty_le_one {x : HyperInst N} (hnd : (x.K.map fun p => p.2 ∩ x.A).Nodup) :
    (x.K.filter fun p => decide (p.2 ∩ x.A = ∅)).length ≤ 1 :=
  length_le_one_of_nodup_map_const (f := fun p => p.2 ∩ x.A) (c := ∅)
    (hnd.sublist (List.filter_sublist.map _)) fun _ hp => of_decide_eq_true (List.mem_filter.1 hp).2

/-- By Condition (A) and `|A| ≤ 1`, at most one hyperedge meets the focus. -/
theorem length_filter_nonempty_le_one {x : HyperInst N}
    (hnd : (x.K.map fun p => p.2 ∩ x.A).Nodup) (hA : x.A.card ≤ 1) :
    (x.K.filter fun p => !decide (p.2 ∩ x.A = ∅)).length ≤ 1 := by
  refine length_le_one_of_nodup_map_const (f := fun p => p.2 ∩ x.A) (c := x.A)
    (hnd.sublist (List.filter_sublist.map _)) fun p hp => ?_
  have hne : p.2 ∩ x.A ≠ ∅ := by simpa using (List.mem_filter.1 hp).2
  refine Finset.eq_of_subset_of_card_le Finset.inter_subset_right ?_
  have := Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 hne)
  omega

/-- **The base case** `|A| ≤ 1` (including `K = ∅`): the iterated instance
`CL_Int(Δ₁ρ₁, Label(S₁)↑V, Δ₂ρ₂, Label(S₂)↑V; Δρ)` canonizes `((K, A), Δρ)`. -/
theorem isCL_hyperBase (hll : LiftLabelSpec liftLabel) {intF : IntFn N}
    (hint : IsCL intEmb intValid intF) :
    IsCL hyperEmb (fun x D => hyperValid x D ∧ x.A.card ≤ 1)
      fun x D => iterCL intF (hyperBaseList liftLabel x) D := by
  have hit := isCL_iterCL hint fun _ _ _ _ _ => trivial
  refine hit.transfer (fun x _ => hyperBaseList liftLabel x) (fun _ _ _ _ _ => trivial)
    (fun φ x y D D' hx hy h => ?_) (fun x D hx σ hσ => ?_)
  · obtain ⟨hK, hA, hD⟩ := isoBy_hyperPair_iff.1 h
    have hnx := (hyperValid_iff.1 hx.1).2
    have hny := (hyperValid_iff.1 hy.1).2
    have hAy : y.A.card ≤ 1 := by rw [← hA, Finset.card_map]; exact hx.2
    have h₀ := forall₂_base_filter (q := fun T => decide (T = ∅)) (fun T => by
      simp only [Finset.map_eq_empty]) hK hA (length_filter_empty_le_one hnx)
      (length_filter_empty_le_one hny)
    have h₁ := forall₂_base_filter (q := fun T => !decide (T = ∅)) (fun T => by
      simp only [Finset.map_eq_empty]) hK hA (length_filter_nonempty_le_one hnx hx.2)
      (length_filter_nonempty_le_one hny hAy)
    refine isoBy_pair_iff.2 ⟨CanonTransporter.isoBy_tuple_iff.2 ?_, hD⟩
    rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    unfold hyperBaseList
    refine forall₂_flatMap (fun p p' hpp' => ?_) (List.rel_append h₀ h₁)
    obtain ⟨hc, hS⟩ := isoBy_hyperEdge_iff.1 hpp'
    refine List.Forall₂.cons hc (List.Forall₂.cons ?_ List.Forall₂.nil)
    rw [← hS]
    exact isoBy_liftLabel hll p.2 φ
  · rw [mem_aut_pair_iff] at hσ ⊢
    obtain ⟨hσ₁, hσ₂⟩ := hσ
    rw [CanonTransporter.isoBy_tuple_iff, List.forall₂_same] at hσ₁
    have hc : ∀ c ∈ hyperBaseList liftLabel x, σ ∈ c.group := fun c hc =>
      LCoset.isoBy_obj_self_iff.1 (hσ₁ _ (List.mem_map_of_mem hc))
    have hedge : ∀ p ∈ x.K, HFObj.IsoBy σ (hyperEdge p) (hyperEdge p) := fun p hp =>
      isoBy_hyperEdge_iff.2 ⟨LCoset.isoBy_obj_self_iff.2 (hc _ (mem_hyperBaseList hp).1),
        map_eq_of_mem_liftLabel_group hll (hc _ (mem_hyperBaseList hp).2)⟩
    exact ⟨isoBy_hyperEmb_iff.2 ⟨isoBy_hyperEdgeSet_iff.2 ⟨fun p hp => ⟨p, hp, hedge p hp⟩,
      fun p hp => ⟨p, hp, hedge p hp⟩⟩, (hyperValid_iff.1 hx.1).1.map_eq hσ₂⟩, hσ₂⟩

end Base

/-! ### The transitive case -/

section Trans

variable {N : ℕ} {merge : ∀ {N : ℕ}, List (LCoset N) → LCoset N}
  {branches : ∀ {N : ℕ}, LCoset N → Finset (Fin N) → List (LCoset N)}
  {half : ∀ {N : ℕ}, LCoset N → Finset (Fin N) → Finset (Fin N)}
  {minOrbit : ∀ {N : ℕ}, LCoset N → Finset (Fin N) → Finset (Fin N)}
  {ser : ∀ {N : ℕ}, HFObj N → List ℕ}

/-- `HalfSpec`, restated without the beta-redex of the frozen statement. -/
theorem half_spec (hhalf : HalfSpec half) {D : LCoset N} {A : Finset (Fin N)}
    (hstab : Stabilizes D.group A) :
    half D A ⊆ A.map D.1.toEmbedding ∧ (half D A).card = A.card / 2 ∧
      ∀ (φ : Perm (Fin N)) (D' : LCoset N), HFObj.IsoBy φ D.obj D'.obj →
        half D' (A.map φ.toEmbedding) = half D A :=
  hhalf N D A hstab

/-- `BranchesSpec`, restated without the beta-redex of the frozen statement. -/
theorem branches_spec (hbr : BranchesSpec branches) (D : LCoset N) (B : Finset (Fin N)) :
    (∀ c ∈ branches D B, c.1 ∈ D.carrier ∧ ∀ ℓ, ℓ ∈ c.carrier ↔
      ℓ ∈ D.carrier ∧ B.map ℓ⁻¹.toEmbedding = B.map c.1⁻¹.toEmbedding) ∧
    (∀ ℓ ∈ D.carrier, ∃ c ∈ branches D B, ℓ ∈ c.carrier) ∧
    (branches D B).Pairwise fun c c' => B.map c.1⁻¹.toEmbedding ≠ B.map c'.1⁻¹.toEmbedding :=
  hbr N D B

theorem group_le_of_mem_branches (hbr : BranchesSpec branches) {D : LCoset N}
    {B : Finset (Fin N)} {c : LCoset N} (hc : c ∈ branches D B) : c.group ≤ D.group :=
  LCoset.group_le_of_carrier_subset (carrier_subset_of_mem_branches hbr hc)

/-- The group `Ψ` of a branch stabilizes the pulled-back half `c.1⁻¹(B)`. -/
theorem stabilizes_branch_preimage (hbr : BranchesSpec branches) {D : LCoset N}
    {B : Finset (Fin N)} {c : LCoset N} (hc : c ∈ branches D B) :
    Stabilizes c.group (B.map c.1⁻¹.toEmbedding) := by
  refine stabilizes_iff_map_eq.2 fun σ hσ => ?_
  have hmem := LCoset.mul_mem_carrier (LCoset.rep_mem c) hσ
  have h := ((((branches_spec hbr D B).1 c hc).2 _).1 hmem).2
  rw [mul_inv_rev, map_perm_mul] at h
  have := map_perm_inv_of_map_eq h
  rwa [inv_inv] at this

/-- The pulled-back half lies in the focus. -/
theorem branch_preimage_subset (hbr : BranchesSpec branches) (hhalf : HalfSpec half)
    {D : LCoset N} {A : Finset (Fin N)} (hstab : Stabilizes D.group A) {c : LCoset N}
    (hc : c ∈ branches D (half D A)) : (half D A).map c.1⁻¹.toEmbedding ⊆ A := by
  intro v hv
  rw [mem_map_perm, inv_inv] at hv
  have h₁ := (half_spec hhalf hstab).1 hv
  rw [mem_map_perm] at h₁
  have hδ : D.1⁻¹ * c.1 ∈ D.group := ((branches_spec hbr D _).1 c hc).1
  have := hstab _ (D.group.inv_mem hδ) _ h₁
  rwa [mul_inv_rev, inv_inv, Perm.mul_apply, perm_apply_inv_apply, perm_inv_apply_apply] at this

/-- **The orbits of a branch are halved**: within `A`, the group of a branch has orbits of at most
`|A| - ⌊|A|/2⌋` elements. -/
theorem hyperMaxOrb_branch_le (hbr : BranchesSpec branches) (hhalf : HalfSpec half)
    {D : LCoset N} {A : Finset (Fin N)} (hstab : Stabilizes D.group A) {c : LCoset N}
    (hc : c ∈ branches D (half D A)) : hyperMaxOrb c A ≤ A.card - A.card / 2 := by
  have hY := stabilizes_branch_preimage hbr hc
  have hsub := branch_preimage_subset hbr hhalf hstab hc
  have hcard : ((half D A).map c.1⁻¹.toEmbedding).card = A.card / 2 := by
    rw [Finset.card_map, (half_spec hhalf hstab).2.1]
  refine (hyperMaxOrb_le_of_stabilizes hY).trans (max_le ?_ ?_)
  · rw [Finset.inter_eq_right.2 hsub, hcard]
    omega
  · rw [Finset.card_sdiff_of_subset hsub, hcard]

/-- **The potential decreases on every branch** of the transitive case (`|A| ≥ 2`). -/
theorem hyperMeasure_branch_lt (hbr : BranchesSpec branches) (hhalf : HalfSpec half)
    (hmo : MinOrbitSpec minOrbit) {x : HyperInst N} {D : LCoset N} (hx : hyperValid x D)
    (h2 : 2 ≤ x.A.card) (htr : minOrbit D x.A = x.A) {c : LCoset N}
    (hc : c ∈ branches D (half D x.A)) : hyperMeasure N x c < hyperMeasure N x D := by
  have hstab := (hyperValid_iff.1 hx).1
  have hA : x.A.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨a, ha, htr'⟩ := transitive_of_minOrbit_eq hmo hA hstab htr
  have he := hyperMaxOrb_eq_card ha htr'
  have hle := hyperMaxOrb_branch_le hbr hhalf hstab hc
  refine hyperMeasure_lt_of_maxOrb_lt ?_ le_rfl le_rfl
  rw [he]
  omega

/-- **The transitive case** (the branch lemma `isCL_branch` of F3). -/
theorem isCL_hyperTrans (hmerge : MergeSpec merge) (hser : SerSpec ser)
    (hbr : BranchesSpec branches) (hhalf : HalfSpec half) (hmo : MinOrbitSpec minOrbit)
    {hyperF : HyperFn N} {m : ℕ}
    (hhyp : IsCL hyperEmb (fun x D => hyperValid x D ∧ hyperMeasure N x D < m) hyperF) :
    IsCL hyperEmb
      (fun x D => (hyperValid x D ∧ hyperMeasure N x D ≤ m) ∧ 2 ≤ x.A.card ∧ minOrbit D x.A = x.A)
      (hyperTrans merge branches half ser hyperF) := by
  refine isCL_branch hmerge hser hbr hhyp (fun x D => half D x.A)
    (fun φ x y D D' hx hy h => ?_) (fun x D hx c hc => ?_)
  · obtain ⟨-, hA, hD⟩ := isoBy_hyperPair_iff.1 h
    show half D' y.A = half D x.A
    rw [← hA]
    exact (half_spec hhalf (hyperValid_iff.1 hx.1.1).1).2.2 φ D' hD
  · exact ⟨hyperValid_of_le hx.1.1 (group_le_of_mem_branches hbr hc),
      lt_of_lt_of_le (hyperMeasure_branch_lt hbr hhalf hmo hx.1.1 hx.2.1 hx.2.2 hc) hx.1.2⟩

end Trans

/-! ### The intransitive cases -/

section Intrans

variable {N : ℕ} {minOrbit : ∀ {N : ℕ}, LCoset N → Finset (Fin N) → Finset (Fin N)}
  {ser : ∀ {N : ℕ}, HFObj N → List ℕ}

/-- **Case `s = t`**: recurse on `(K, A₁)`. -/
theorem isCL_hyperIntrans_eq (hmo : MinOrbitSpec minOrbit) {hyperF : HyperFn N} {m : ℕ}
    (hhyp : IsCL hyperEmb (fun x D => hyperValid x D ∧ hyperMeasure N x D < m) hyperF) :
    IsCL hyperEmb (fun x D => ((hyperValid x D ∧ hyperMeasure N x D ≤ m) ∧ 2 ≤ x.A.card ∧
        minOrbit D x.A ≠ x.A) ∧ (hyperBundles (minOrbit D x.A) x.K).length = x.K.length)
      fun x D => hyperF ⟨x.K, minOrbit D x.A⟩ D := by
  refine hhyp.transfer
    (fun (x : HyperInst N) (D : LCoset N) => (⟨x.K, minOrbit D x.A⟩ : HyperInst N))
    (fun x D hx => ?_)
    (fun φ x y D D' hx hy h => ?_) (fun x D hx σ hσ => ?_)
  · have ctx := IntransCtx.mk' hmo hx.1.1.1 hx.1.2.1 hx.1.2.2
    refine ⟨hyperValid_iff.2 ⟨ctx.stab₁, nodup_of_length_hyperBundles_eq hx.2⟩,
      lt_of_lt_of_le ?_ hx.1.1.2⟩
    exact hyperMeasure_lt_of_card_lt (hyperMaxOrb_mono_set D ctx.sub₁) ctx.lt₁ le_rfl
  · obtain ⟨hK, hA, hD⟩ := isoBy_hyperPair_iff.1 h
    have ctx := IntransCtx.mk' hmo hx.1.1.1 hx.1.2.1 hx.1.2.2
    exact isoBy_hyperPair_iff.2 ⟨hK, map_minOrbit_eq hmo ctx.ne ctx.stab hA hD, hD⟩
  · have ctx := IntransCtx.mk' hmo hx.1.1.1 hx.1.2.1 hx.1.2.2
    rw [mem_aut_pair_iff, isoBy_hyperEmb_iff] at hσ ⊢
    exact ⟨⟨hσ.1.1, ctx.stab.map_eq hσ.2⟩, hσ.2⟩

/-- **Case `s = 1`**: recurse on `(K, A₂)`. -/
theorem isCL_hyperIntrans_one (hmo : MinOrbitSpec minOrbit) {hyperF : HyperFn N} {m : ℕ}
    (hhyp : IsCL hyperEmb (fun x D => hyperValid x D ∧ hyperMeasure N x D < m) hyperF) :
    IsCL hyperEmb (fun x D => (((hyperValid x D ∧ hyperMeasure N x D ≤ m) ∧ 2 ≤ x.A.card ∧
        minOrbit D x.A ≠ x.A) ∧ ¬(hyperBundles (minOrbit D x.A) x.K).length = x.K.length) ∧
        (hyperBundles (minOrbit D x.A) x.K).length = 1)
      fun x D => hyperF ⟨x.K, x.A \ minOrbit D x.A⟩ D := by
  refine hhyp.transfer
    (fun (x : HyperInst N) (D : LCoset N) => (⟨x.K, x.A \ minOrbit D x.A⟩ : HyperInst N))
    (fun x D hx => ?_)
    (fun φ x y D D' hx hy h => ?_) (fun x D hx σ hσ => ?_)
  · have ctx := IntransCtx.mk' hmo hx.1.1.1.1 hx.1.1.2.1 hx.1.1.2.2
    refine ⟨hyperValid_iff.2 ⟨ctx.stab₂, ?_⟩, lt_of_lt_of_le ?_ hx.1.1.1.2⟩
    · exact nodup_map_of_imp ctx.nodup fun p hp q hq h =>
        inter_eq_of_inter_eq ctx.sub₁ (key_eq_of_length_hyperBundles_eq_one hx.2 hp hq) h
    · exact hyperMeasure_lt_of_card_lt (hyperMaxOrb_mono_set D Finset.sdiff_subset) ctx.lt₂ le_rfl
  · obtain ⟨hK, hA, hD⟩ := isoBy_hyperPair_iff.1 h
    have ctx := IntransCtx.mk' hmo hx.1.1.1.1 hx.1.1.2.1 hx.1.1.2.2
    have hA₁ := map_minOrbit_eq hmo ctx.ne ctx.stab hA hD
    exact isoBy_hyperPair_iff.2 ⟨hK, by rw [Finset.map_sdiff, hA, hA₁], hD⟩
  · have ctx := IntransCtx.mk' hmo hx.1.1.1.1 hx.1.1.2.1 hx.1.1.2.2
    rw [mem_aut_pair_iff, isoBy_hyperEmb_iff] at hσ ⊢
    exact ⟨⟨hσ.1.1, ctx.stab.map_eq hσ.2⟩, hσ.2⟩

/-- A bundle with the focus `A₂` is a valid instance. -/
theorem bundle_valid {x : HyperInst N} {D : LCoset N} (ctx : IntransCtx minOrbit x D)
    {b : List (LCoset N × Finset (Fin N))} (hb : b ∈ hyperBundles (minOrbit D x.A) x.K) :
    hyperValid ⟨b, x.A \ minOrbit D x.A⟩ D := by
  refine hyperValid_iff.2 ⟨ctx.stab₂, ?_⟩
  have hsub := sublist_of_mem_hyperBundles hb
  refine nodup_map_of_imp (ctx.nodup.sublist (hsub.map _)) fun p hp q hq h => ?_
  exact inter_eq_of_inter_eq ctx.sub₁ (by rw [← hyperBundleKey_eq hb hp, hyperBundleKey_eq hb hq]) h

/-- A bundle with the focus `A₂` has a smaller potential. -/
theorem bundle_measure_lt {x : HyperInst N} {D : LCoset N} (ctx : IntransCtx minOrbit x D)
    {b : List (LCoset N × Finset (Fin N))} (hb : b ∈ hyperBundles (minOrbit D x.A) x.K) :
    hyperMeasure N ⟨b, x.A \ minOrbit D x.A⟩ D < hyperMeasure N x D :=
  hyperMeasure_lt_of_card_lt (hyperMaxOrb_mono_set D Finset.sdiff_subset) ctx.lt₂
    (sublist_of_mem_hyperBundles hb).length_le

/-- The instances `(K_j^Hyper, A₁)` are valid. -/
theorem mixedInst_valid {x : HyperInst N} {D : LCoset N} (ctx : IntransCtx minOrbit x D)
    {hyperF : HyperFn N} {y : HyperInst N}
    (hy : y ∈ hyperMixedInsts ser hyperF (minOrbit D x.A) (x.A \ minOrbit D x.A)
      (hyperBundles (minOrbit D x.A) x.K) D) : hyperValid y D := by
  obtain ⟨cl, hcl, rfl⟩ := List.mem_map.1 hy
  refine hyperValid_iff.2 ⟨ctx.stab₁, ?_⟩
  dsimp only
  rw [List.map_map]
  have e : ((fun p : LCoset N × Finset (Fin N) => p.2 ∩ minOrbit D x.A) ∘
      hyperBundleEntry hyperF (minOrbit D x.A) (x.A \ minOrbit D x.A) D) =
      hyperBundleKey (minOrbit D x.A) := by
    funext b
    simp only [Function.comp_apply, hyperBundleEntry]
    exact Finset.inter_eq_left.2 (hyperBundleKey_subset _ _)
  rw [e]
  obtain ⟨k, -, rfl⟩ := mem_ordClasses_iff.1 hcl
  exact (nodup_map_hyperBundleKey _ _).sublist (List.filter_sublist.map _)

/-- The instances `(K_j^Hyper, A₁)` have a smaller potential. -/
theorem mixedInst_measure_lt {x : HyperInst N} {D : LCoset N} (ctx : IntransCtx minOrbit x D)
    {hyperF : HyperFn N} {y : HyperInst N}
    (hy : y ∈ hyperMixedInsts ser hyperF (minOrbit D x.A) (x.A \ minOrbit D x.A)
      (hyperBundles (minOrbit D x.A) x.K) D) : hyperMeasure N y D < hyperMeasure N x D := by
  obtain ⟨cl, hcl, rfl⟩ := List.mem_map.1 hy
  refine hyperMeasure_lt_of_card_lt (hyperMaxOrb_mono_set D ctx.sub₁) ctx.lt₁ ?_
  dsimp only
  rw [List.length_map]
  obtain ⟨k, -, rfl⟩ := mem_ordClasses_iff.1 hcl
  exact (List.length_filter_le _ _).trans (length_hyperBundles_le _ _)

variable {hyperF : HyperFn N} {m : ℕ}

/-- **Corresponding bundles** have corresponding entries `(Θᵢτᵢ, Rᵢ)` and equal canonical forms. -/
theorem bundle_rel (hser : SerSpec ser)
    (hhyp : IsCL hyperEmb (fun x D => hyperValid x D ∧ hyperMeasure N x D < m) hyperF)
    {φ : Perm (Fin N)} {x y : HyperInst N} {D D' : LCoset N} (ctxx : IntransCtx minOrbit x D)
    (ctxy : IntransCtx minOrbit y D') (hmx : hyperMeasure N x D ≤ m)
    (hmy : hyperMeasure N y D' ≤ m)
    (hA₁ : (minOrbit D x.A).map φ.toEmbedding = minOrbit D' y.A)
    (hA₂ : (x.A \ minOrbit D x.A).map φ.toEmbedding = y.A \ minOrbit D' y.A)
    (hD : HFObj.IsoBy φ D.obj D'.obj) {b b' : List (LCoset N × Finset (Fin N))}
    (hb : b ∈ hyperBundles (minOrbit D x.A) x.K) (hb' : b' ∈ hyperBundles (minOrbit D' y.A) y.K)
    (hbb' : HFObj.IsoBy φ (.set (b.map hyperEdge)) (.set (b'.map hyperEdge))) :
    HFObj.IsoBy φ
        (hyperEdge (hyperBundleEntry hyperF (minOrbit D x.A) (x.A \ minOrbit D x.A) D b))
        (hyperEdge (hyperBundleEntry hyperF (minOrbit D' y.A) (y.A \ minOrbit D' y.A) D' b')) ∧
      hyperBundleForm ser hyperF (x.A \ minOrbit D x.A) D b =
        hyperBundleForm ser hyperF (y.A \ minOrbit D' y.A) D' b' := by
  have hvb : hyperValid ⟨b, x.A \ minOrbit D x.A⟩ D ∧
      hyperMeasure N ⟨b, x.A \ minOrbit D x.A⟩ D < m :=
    ⟨bundle_valid ctxx hb, lt_of_lt_of_le (bundle_measure_lt ctxx hb) hmx⟩
  have hvb' : hyperValid ⟨b', y.A \ minOrbit D' y.A⟩ D' ∧
      hyperMeasure N ⟨b', y.A \ minOrbit D' y.A⟩ D' < m :=
    ⟨bundle_valid ctxy hb', lt_of_lt_of_le (bundle_measure_lt ctxy hb') hmy⟩
  have hpair : HFObj.IsoBy φ
      (HFObj.pair (hyperEmb ⟨b, x.A \ minOrbit D x.A⟩) D.1 D.2)
      (HFObj.pair (hyperEmb ⟨b', y.A \ minOrbit D' y.A⟩) D'.1 D'.2) :=
    isoBy_hyperPair_iff.2 ⟨hbb', hA₂, hD⟩
  refine ⟨isoBy_hyperEdge_iff.2
    ⟨hhyp.isoBy_coset_of_isoBy hvb hvb' (isoBy_pair_iff.1 hpair).1 hD, ?_⟩,
    hhyp.cform_eq_of_isoBy hser hvb hvb' hpair⟩
  obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil b (ne_nil_of_mem_bundles hb)
  obtain ⟨p', hp', hpp'⟩ := (isoBy_set_map_iff.1 hbb').1 p hp
  show (hyperBundleKey (minOrbit D x.A) b).map φ.toEmbedding = hyperBundleKey (minOrbit D' y.A) b'
  rw [hyperBundleKey_eq hb hp, hyperBundleKey_eq hb' hp', Finset.map_inter,
    (isoBy_hyperEdge_iff.1 hpp').2, hA₁]

/-- **(CL1) of the case `1 < s < t`**: relabeling the instance relabels the tuple of the instances
`(K_j^Hyper, A₁)`. -/
theorem isoBy_mixedInsts (hser : SerSpec ser) (hmo : MinOrbitSpec minOrbit)
    (hhyp : IsCL hyperEmb (fun x D => hyperValid x D ∧ hyperMeasure N x D < m) hyperF)
    {φ : Perm (Fin N)} {x y : HyperInst N} {D D' : LCoset N} (ctxx : IntransCtx minOrbit x D)
    (ctxy : IntransCtx minOrbit y D') (hmx : hyperMeasure N x D ≤ m)
    (hmy : hyperMeasure N y D' ≤ m)
    (h : HFObj.IsoBy φ (HFObj.pair (hyperEmb x) D.1 D.2) (HFObj.pair (hyperEmb y) D'.1 D'.2)) :
    HFObj.IsoBy φ
      (.tuple ((hyperMixedInsts ser hyperF (minOrbit D x.A) (x.A \ minOrbit D x.A)
        (hyperBundles (minOrbit D x.A) x.K) D).map hyperEmb))
      (.tuple ((hyperMixedInsts ser hyperF (minOrbit D' y.A) (y.A \ minOrbit D' y.A)
        (hyperBundles (minOrbit D' y.A) y.K) D').map hyperEmb)) := by
  obtain ⟨hK, hA, hD⟩ := isoBy_hyperPair_iff.1 h
  have hA₁ := map_minOrbit_eq hmo ctxx.ne ctxx.stab hA hD
  have hA₂ : (x.A \ minOrbit D x.A).map φ.toEmbedding = y.A \ minOrbit D' y.A := by
    rw [Finset.map_sdiff, hA, hA₁]
  obtain ⟨hb₁, hb₂⟩ := isoBy_set_map_iff.1 (isoBy_hyperBundles hK hA₁)
  have hrel := fun {b b'} => bundle_rel (hyperF := hyperF) hser hhyp ctxx ctxy hmx hmy hA₁ hA₂ hD
    (b := b) (b' := b')
  have hcls := isoBy_ordClasses
    (e := fun b => HFObj.tuple [.set (b.map hyperEdge),
      hyperEdge (hyperBundleEntry hyperF (minOrbit D x.A) (x.A \ minOrbit D x.A) D b)])
    (e' := fun b => HFObj.tuple [.set (b.map hyperEdge),
      hyperEdge (hyperBundleEntry hyperF (minOrbit D' y.A) (y.A \ minOrbit D' y.A) D' b)])
    (key := hyperBundleForm ser hyperF (x.A \ minOrbit D x.A) D)
    (key' := hyperBundleForm ser hyperF (y.A \ minOrbit D' y.A) D')
    (l := hyperBundles (minOrbit D x.A) x.K) (l' := hyperBundles (minOrbit D' y.A) y.K)
    (φ := φ)
    (fun b hb => by
      obtain ⟨b', hb', hbb'⟩ := hb₁ b hb
      exact ⟨b', hb', isoBy_tuple_two_iff.2 ⟨hbb', (hrel hb hb' hbb').1⟩⟩)
    (fun b' hb' => by
      obtain ⟨b, hb, hbb'⟩ := hb₂ b' hb'
      exact ⟨b, hb, isoBy_tuple_two_iff.2 ⟨hbb', (hrel hb hb' hbb').1⟩⟩)
    (fun b hb b' hb' he => (hrel hb hb' (isoBy_tuple_two_iff.1 he).1).2)
  rw [CanonTransporter.isoBy_tuple_iff] at hcls ⊢
  unfold hyperMixedInsts
  rw [List.map_map, List.map_map]
  rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff] at hcls ⊢
  refine hcls.imp fun cl cl' hcl => ?_
  simp only [Function.comp_apply]
  refine isoBy_hyperEmb_iff.2 ⟨?_, hA₁⟩
  dsimp only
  rw [List.map_map, List.map_map]
  exact isoBy_set_map_of_imp (fun b _ b' _ hbb' => (isoBy_tuple_two_iff.1 hbb').2) hcl

/-- **(CL2) of the case `1 < s < t`**: the automorphisms of the tuple of the instances
`(K_j^Hyper, A₁)` with `Δρ` are automorphisms of `((K, A), Δρ)` (relative object replacement,
E5). -/
theorem mem_aut_of_mem_aut_mixedInsts (hser : SerSpec ser)
    (hhyp : IsCL hyperEmb (fun x D => hyperValid x D ∧ hyperMeasure N x D < m) hyperF)
    {x : HyperInst N} {D : LCoset N} (ctx : IntransCtx minOrbit x D)
    (hm : hyperMeasure N x D ≤ m) {σ : Perm (Fin N)}
    (hσ : σ ∈ HFObj.aut (HFObj.pair (.tuple ((hyperMixedInsts ser hyperF (minOrbit D x.A)
      (x.A \ minOrbit D x.A) (hyperBundles (minOrbit D x.A) x.K) D).map hyperEmb)) D.1 D.2)) :
    σ ∈ HFObj.aut (HFObj.pair (hyperEmb x) D.1 D.2) := by
  rw [mem_aut_pair_iff] at hσ ⊢
  obtain ⟨hσ₁, hσ₂⟩ := hσ
  rw [CanonTransporter.isoBy_tuple_iff, List.forall₂_same] at hσ₁
  have hv : ∀ b ∈ hyperBundles (minOrbit D x.A) x.K,
      hyperValid ⟨b, x.A \ minOrbit D x.A⟩ D ∧ hyperMeasure N ⟨b, x.A \ minOrbit D x.A⟩ D < m :=
    fun b hb => ⟨bundle_valid ctx hb, lt_of_lt_of_le (bundle_measure_lt ctx hb) hm⟩
  -- an automorphism relating the entries of two bundles of equal form relates the bundles
  have hbund : ∀ b ∈ hyperBundles (minOrbit D x.A) x.K, ∀ b' ∈ hyperBundles (minOrbit D x.A) x.K,
      hyperBundleForm ser hyperF (x.A \ minOrbit D x.A) D b =
        hyperBundleForm ser hyperF (x.A \ minOrbit D x.A) D b' →
      HFObj.IsoBy σ
        (hyperEdge (hyperBundleEntry hyperF (minOrbit D x.A) (x.A \ minOrbit D x.A) D b))
        (hyperEdge (hyperBundleEntry hyperF (minOrbit D x.A) (x.A \ minOrbit D x.A) D b')) →
      HFObj.IsoBy σ (.set (b.map hyperEdge)) (.set (b'.map hyperEdge)) := by
    intro b hb b' hb' hk he
    have hs := (hhyp.sameForm_iff_cform_eq hser (hv b hb) (hv b' hb')).2 hk
    have h₁ := (hhyp.isoBy_iff_isoBy_coset (hv b hb) (hv b' hb') hs hσ₂).2
      (isoBy_hyperEdge_iff.1 he).1
    exact (isoBy_hyperEmb_iff.1 h₁).1
  -- the automorphism preserves each class of entries
  have hcl : ∀ cl ∈ ordClasses (hyperBundleForm ser hyperF (x.A \ minOrbit D x.A) D)
      (hyperBundles (minOrbit D x.A) x.K),
      (∀ b ∈ cl, ∃ b' ∈ cl, HFObj.IsoBy σ
        (hyperEdge (hyperBundleEntry hyperF (minOrbit D x.A) (x.A \ minOrbit D x.A) D b))
        (hyperEdge (hyperBundleEntry hyperF (minOrbit D x.A) (x.A \ minOrbit D x.A) D b'))) ∧
      ∀ b' ∈ cl, ∃ b ∈ cl, HFObj.IsoBy σ
        (hyperEdge (hyperBundleEntry hyperF (minOrbit D x.A) (x.A \ minOrbit D x.A) D b))
        (hyperEdge (hyperBundleEntry hyperF (minOrbit D x.A) (x.A \ minOrbit D x.A) D b')) := by
    intro cl hcl
    have h := hσ₁ _ (List.mem_map_of_mem (List.mem_map_of_mem hcl))
    have h' := (isoBy_hyperEmb_iff.1 h).1
    dsimp only at h'
    rw [List.map_map] at h'
    exact isoBy_set_map_iff.1 h'
  have hset : HFObj.IsoBy σ
      (.set ((hyperBundles (minOrbit D x.A) x.K).map fun b => .set (b.map hyperEdge)))
      (.set ((hyperBundles (minOrbit D x.A) x.K).map fun b => .set (b.map hyperEdge))) := by
    refine isoBy_set_map_iff.2 ⟨fun b hb => ?_, fun b' hb' => ?_⟩
    · obtain ⟨cl, hcl', hbcl⟩ :=
        exists_mem_ordClasses (key := hyperBundleForm ser hyperF (x.A \ minOrbit D x.A) D) hb
      obtain ⟨b', hb'cl, he⟩ := (hcl cl hcl').1 b hbcl
      exact ⟨b', mem_of_mem_ordClasses hcl' hb'cl, hbund b hb b' (mem_of_mem_ordClasses hcl' hb'cl)
        (key_eq_of_mem_ordClasses hcl' hbcl hb'cl) he⟩
    · obtain ⟨cl, hcl', hb'cl⟩ :=
        exists_mem_ordClasses (key := hyperBundleForm ser hyperF (x.A \ minOrbit D x.A) D) hb'
      obtain ⟨b, hbcl, he⟩ := (hcl cl hcl').2 b' hb'cl
      exact ⟨b, mem_of_mem_ordClasses hcl' hbcl, hbund b (mem_of_mem_ordClasses hcl' hbcl) b' hb'
        (key_eq_of_mem_ordClasses hcl' hbcl hb'cl) he⟩
  obtain ⟨h₁, h₂⟩ := isoBy_of_isoBy_bundles hset
  exact ⟨isoBy_hyperEmb_iff.2 ⟨isoBy_set_map_iff.2 ⟨h₁, h₂⟩, ctx.stab.map_eq hσ₂⟩, hσ₂⟩

/-- **Case `1 < s < t`**: canonize the bundles with the focus `A₂`, order their entries
`(Θᵢτᵢ, Rᵢ)` by canonical form, and canonize the classes with the focus `A₁` (an iterated
instance). -/
theorem isCL_hyperMixed (hser : SerSpec ser) (hmo : MinOrbitSpec minOrbit)
    (hhyp : IsCL hyperEmb (fun x D => hyperValid x D ∧ hyperMeasure N x D < m) hyperF) :
    IsCL hyperEmb (fun x D => (((hyperValid x D ∧ hyperMeasure N x D ≤ m) ∧ 2 ≤ x.A.card ∧
        minOrbit D x.A ≠ x.A) ∧ ¬(hyperBundles (minOrbit D x.A) x.K).length = x.K.length) ∧
        ¬(hyperBundles (minOrbit D x.A) x.K).length = 1)
      fun x D => iterCL hyperF (hyperMixedInsts ser hyperF (minOrbit D x.A) (x.A \ minOrbit D x.A)
        (hyperBundles (minOrbit D x.A) x.K) D) D := by
  have hV : ∀ (y : HyperInst N) (D D' : LCoset N),
      (hyperValid y D ∧ hyperMeasure N y D < m) → D'.group ≤ D.group →
        (hyperValid y D' ∧ hyperMeasure N y D' < m) :=
    fun y D D' h hle =>
      ⟨hyperValid_of_le h.1 hle, lt_of_le_of_lt (hyperMeasure_mono_group y hle) h.2⟩
  have hit := isCL_iterCL hhyp hV
  refine hit.transfer (fun (x : HyperInst N) (D : LCoset N) => hyperMixedInsts ser hyperF
    (minOrbit D x.A) (x.A \ minOrbit D x.A) (hyperBundles (minOrbit D x.A) x.K) D)
    (fun x D hx y hy => ?_) (fun φ x y D D' hx hy h => ?_) (fun x D hx σ hσ => ?_)
  · have ctx := IntransCtx.mk' hmo hx.1.1.1.1 hx.1.1.2.1 hx.1.1.2.2
    exact ⟨mixedInst_valid ctx hy, lt_of_lt_of_le (mixedInst_measure_lt ctx hy) hx.1.1.1.2⟩
  · have ctxx := IntransCtx.mk' hmo hx.1.1.1.1 hx.1.1.2.1 hx.1.1.2.2
    have ctxy := IntransCtx.mk' hmo hy.1.1.1.1 hy.1.1.2.1 hy.1.1.2.2
    obtain ⟨-, -, hD⟩ := isoBy_hyperPair_iff.1 h
    exact isoBy_pair_iff.2 ⟨isoBy_mixedInsts hser hmo hhyp ctxx ctxy hx.1.1.1.2 hy.1.1.1.2 h, hD⟩
  · have ctx := IntransCtx.mk' hmo hx.1.1.1.1 hx.1.1.2.1 hx.1.1.2.2
    exact mem_aut_of_mem_aut_mixedInsts hser hhyp ctx hx.1.1.1.2 hσ

/-- **The intransitive case**. -/
theorem isCL_hyperIntrans (hser : SerSpec ser) (hmo : MinOrbitSpec minOrbit)
    (hhyp : IsCL hyperEmb (fun x D => hyperValid x D ∧ hyperMeasure N x D < m) hyperF) :
    IsCL hyperEmb (fun x D => (hyperValid x D ∧ hyperMeasure N x D ≤ m) ∧ 2 ≤ x.A.card ∧
        minOrbit D x.A ≠ x.A)
      fun x D => hyperIntrans ser hyperF (minOrbit D x.A) (x.A \ minOrbit D x.A) x D := by
  unfold hyperIntrans
  refine isCL_ite (fun (x : HyperInst N) (D : LCoset N) =>
    (hyperBundles (minOrbit D x.A) x.K).length = x.K.length) ?_ ?_ ?_
  · intro φ x y D D' hx hy h
    obtain ⟨hK, hA, hD⟩ := isoBy_hyperPair_iff.1 h
    have ctxx := IntransCtx.mk' hmo hx.1.1 hx.2.1 hx.2.2
    rw [length_hyperBundles_eq hK (map_minOrbit_eq hmo ctxx.ne ctxx.stab hA hD),
      length_hyperK_eq_of_isoBy hx.1.1 hy.1.1 h]
  · exact isCL_hyperIntrans_eq hmo hhyp
  · refine isCL_ite (fun (x : HyperInst N) (D : LCoset N) =>
      (hyperBundles (minOrbit D x.A) x.K).length = 1) ?_ ?_ ?_
    · intro φ x y D D' hx hy h
      obtain ⟨hK, hA, hD⟩ := isoBy_hyperPair_iff.1 h
      have ctxx := IntransCtx.mk' hmo hx.1.1.1 hx.1.2.1 hx.1.2.2
      rw [length_hyperBundles_eq hK (map_minOrbit_eq hmo ctxx.ne ctxx.stab hA hD)]
    · exact isCL_hyperIntrans_one hmo hhyp
    · exact isCL_hyperMixed hser hmo hhyp

end Intrans

end CLHyper

open CLHyper

/-! ### The step specification -/

section Spec

variable {merge : ∀ {N : ℕ}, List (LCoset N) → LCoset N}
  {branches : ∀ {N : ℕ}, LCoset N → Finset (Fin N) → List (LCoset N)}
  {half : ∀ {N : ℕ}, LCoset N → Finset (Fin N) → Finset (Fin N)}
  {minOrbit : ∀ {N : ℕ}, LCoset N → Finset (Fin N) → Finset (Fin N)}
  {liftLabel : ∀ {N : ℕ}, Finset (Fin N) → LCoset N} {ser : ∀ {N : ℕ}, HFObj N → List ℕ}

/-- **One level of CL_Hyper is correct**: from CL_Int and a canonical labeling of the valid
instances of potential `< m`, `clHyper` canonizes the valid instances of potential `≤ m`. -/
theorem isCL_clHyper (hmerge : MergeSpec merge) (hbr : BranchesSpec branches)
    (hhalf : HalfSpec half) (hmo : MinOrbitSpec minOrbit) (hll : LiftLabelSpec liftLabel)
    (hser : SerSpec ser) {N : ℕ} {intF : IntFn N} {hyperF : HyperFn N} {m : ℕ}
    (hint : IsCL intEmb intValid intF)
    (hhyp : IsCL hyperEmb (fun x D => hyperValid x D ∧ hyperMeasure N x D < m) hyperF) :
    IsCL hyperEmb (fun x D => hyperValid x D ∧ hyperMeasure N x D ≤ m)
      (clHyper merge branches half minOrbit liftLabel ser N intF hyperF) := by
  unfold clHyper
  refine isCL_ite (fun (x : HyperInst N) (_ : LCoset N) => x.K.isEmpty = true) ?_ ?_ ?_
  · intro φ x y D D' hx hy h
    rw [List.isEmpty_iff, List.isEmpty_iff, ← List.length_eq_zero_iff,
      ← List.length_eq_zero_iff, length_hyperK_eq_of_isoBy hx.1 hy.1 h]
  · exact isCL_hyper_nil.mono fun x D h => ⟨h.1.1, List.isEmpty_iff.1 h.2⟩
  refine isCL_ite (fun (x : HyperInst N) (_ : LCoset N) => x.A.card ≤ 1) ?_ ?_ ?_
  · intro φ x y D D' hx hy h
    obtain ⟨-, hA, -⟩ := isoBy_hyperPair_iff.1 h
    rw [← hA, Finset.card_map]
  · exact (isCL_hyperBase hll hint).mono fun x D h => ⟨h.1.1.1, h.2⟩
  refine isCL_ite (fun (x : HyperInst N) (D : LCoset N) => minOrbit D x.A = x.A) ?_ ?_ ?_
  · intro φ x y D D' hx hy h
    obtain ⟨-, hA, hD⟩ := isoBy_hyperPair_iff.1 h
    have hstab := (hyperValid_iff.1 hx.1.1.1).1
    have hAx : x.A.Nonempty := Finset.card_pos.1 (by have := hx.2; omega)
    rw [← map_minOrbit_eq hmo hAx hstab hA hD, ← hA, Finset.map_inj]
  · exact (isCL_hyperTrans hmerge hser hbr hhalf hmo hhyp).mono fun x D h =>
      ⟨h.1.1.1, by have := h.1.2; omega, h.2⟩
  · exact (isCL_hyperIntrans hser hmo hhyp).mono fun x D h =>
      ⟨h.1.1.1, by have := h.1.2; omega, h.2⟩

/-- **[SW19, Lemma 12] (CL_Hyper)**: the step function `clHyper` satisfies the frozen step
specification with the potential `hyperMeasure` (plan D7), for all toolkit and key functions
satisfying their frozen specifications. -/
theorem clHyper_spec (hmerge : MergeSpec merge) (hbr : BranchesSpec branches)
    (hhalf : HalfSpec half) (hmo : MinOrbitSpec minOrbit) (hll : LiftLabelSpec liftLabel)
    (hser : SerSpec ser) :
    HyperStepSpec (clHyper merge branches half minOrbit liftLabel ser) hyperMeasure :=
  ⟨hyperMeasure_inv, fun _ _ _ _ hint hhyp => isCL_clHyper hmerge hbr hhalf hmo hll hser hint hhyp⟩

end Spec

end ShortestVectorLIP.Algorithm.SW19
