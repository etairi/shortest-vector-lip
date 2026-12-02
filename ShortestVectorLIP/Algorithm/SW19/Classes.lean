import ShortestVectorLIP.Algorithm.SW19.Framework

/-!
# [SW19]: ordered partitions and bundles (M9, F3)

The "general strategy" of [SW19] (arXiv:1806.07466v2, p. 13) partitions a set `X = {x₁, …, x_t}`
isomorphism invariantly, in two ways:

* an **ordered partition** `(X₁, …, X_s)` by an *invariant* key (canonical forms, canonical triples):
  the classes of equal key, in increasing order of the key (`ordClasses`); a set and the tuple of its
  classes have the same automorphisms among the relabelings that preserve the keys;
* an **unordered partition into bundles** `{X₁, …, X_s}` by an *equivariant* key (the restriction
  `Sᵢ ∩ A₁`, the restriction `Θᵢτᵢ|_{A₁∪C}`, the orbit `A_{i,1}`): the classes of equal key
  (`bundles`); a set and the set of its bundles have the same automorphisms among the relabelings
  that preserve the relation "equal key".

Entries are given by lists `l : List α` with an embedding `e : α → HFObj N`; keys are computed on
the entries. The statements are relational (between `l` and `l'` under `φ`), so they give both the
equivariance and, for `l = l'` and `φ = σ`, the equality of automorphism groups.

## Main results

* `keyList` (the distinct keys, sorted), `keyList_eq` (lists with the same keys have the same key
  list), `ordClasses`, and the class facts `exists_mem_ordClasses`, `mem_of_mem_ordClasses`,
  `key_eq_of_mem_ordClasses`, `ne_nil_of_mem_ordClasses`, `length_ordClasses_le`,
  `length_lt_of_mem_ordClasses` (with at least two classes, each class is a proper part).
* `isoBy_ordClasses`: entries corresponding under `φ` with equal keys give tuples of classes
  corresponding under `φ`; `isoBy_of_isoBy_ordClasses`: the converse correspondence of entries.
* `bundles`, the class facts `exists_mem_bundles`, `mem_of_mem_bundles`, `key_eq_of_mem_bundles`,
  `ne_nil_of_mem_bundles`, `length_lt_of_mem_bundles`, `isoBy_bundles` (entries corresponding under
  `φ`, preserving equality of keys, give sets of bundles corresponding under `φ`) and
  `isoBy_of_isoBy_bundles`.
-/

namespace ShortestVectorLIP.Algorithm.SW19

open Equiv

section Lists

variable {α β : Type*}

theorem forall₂_exists_left {R : α → β → Prop} {l₁ : List α} {l₂ : List β}
    (h : List.Forall₂ R l₁ l₂) : ∀ a ∈ l₁, ∃ b ∈ l₂, R a b := by
  induction h with
  | nil => exact fun a ha => absurd ha List.not_mem_nil
  | cons hab _ ih =>
    intro a ha
    rcases List.mem_cons.1 ha with rfl | ha
    · exact ⟨_, List.mem_cons_self, hab⟩
    · obtain ⟨b, hb, h⟩ := ih a ha
      exact ⟨b, List.mem_cons_of_mem _ hb, h⟩

theorem forall₂_exists_right {R : α → β → Prop} {l₁ : List α} {l₂ : List β}
    (h : List.Forall₂ R l₁ l₂) : ∀ b ∈ l₂, ∃ a ∈ l₁, R a b := by
  induction h with
  | nil => exact fun b hb => absurd hb List.not_mem_nil
  | cons hab _ ih =>
    intro b hb
    rcases List.mem_cons.1 hb with rfl | hb
    · exact ⟨_, List.mem_cons_self, hab⟩
    · obtain ⟨a, ha, h⟩ := ih b hb
      exact ⟨a, List.mem_cons_of_mem _ ha, h⟩

/-- A filter that drops an entry of the list is shorter. -/
theorem length_filter_lt_of_mem {p : α → Bool} {l : List α} {x : α} (hx : x ∈ l)
    (hp : p x = false) : (l.filter p).length < l.length := by
  induction l with
  | nil => exact absurd hx List.not_mem_nil
  | cons y l ih =>
    rcases List.mem_cons.1 hx with rfl | hx
    · rw [List.filter_cons, hp]
      simp only [Bool.false_eq_true, ite_false, List.length_cons]
      exact Nat.lt_succ_of_le (List.length_filter_le _ _)
    · rw [List.filter_cons]
      split
      · simp only [List.length_cons]
        exact Nat.succ_lt_succ (ih hx)
      · simp only [List.length_cons]
        exact Nat.lt_succ_of_lt (ih hx)

end Lists

/-! ### Ordered partitions -/

section Ordered

variable {N : ℕ} {α β : Type*}

/-- The distinct keys of the entries of `l`, in increasing order. -/
def keyList (key : α → List ℕ) (l : List α) : List (List ℕ) :=
  (l.map key).dedup.mergeSort fun a b => decide (a ≤ b)

/-- **Ordered partition** of `l` by a key: the classes of entries of equal key, in increasing order
of the key. -/
def ordClasses (key : α → List ℕ) (l : List α) : List (List α) :=
  (keyList key l).map fun k => l.filter fun x => decide (key x = k)

theorem mem_keyList {key : α → List ℕ} {l : List α} {k : List ℕ} :
    k ∈ keyList key l ↔ ∃ x ∈ l, key x = k := by
  rw [keyList, (List.mergeSort_perm _ _).mem_iff, List.mem_dedup, List.mem_map]

theorem pairwise_keyList (key : α → List ℕ) (l : List α) :
    (keyList key l).Pairwise (· ≤ ·) := by
  have h := List.pairwise_mergeSort (le := fun a b : List ℕ => decide (a ≤ b))
    (fun a b c hab hbc => by
      simp only [decide_eq_true_eq] at hab hbc ⊢
      exact hab.trans hbc)
    (fun a b => by simpa using le_total a b) (l.map key).dedup
  exact h.imp fun h => by simpa using h

theorem nodup_keyList (key : α → List ℕ) (l : List α) : (keyList key l).Nodup :=
  (List.mergeSort_perm _ _).nodup_iff.2 (List.nodup_dedup _)

/-- Lists with the same set of keys have the same key list. -/
theorem keyList_eq {key : α → List ℕ} {key' : β → List ℕ} {l : List α} {l' : List β}
    (h : ∀ k, (∃ x ∈ l, key x = k) ↔ ∃ y ∈ l', key' y = k) :
    keyList key l = keyList key' l' := by
  refine List.Perm.eq_of_pairwise' (pairwise_keyList key l) (pairwise_keyList key' l') ?_
  rw [List.perm_ext_iff_of_nodup (nodup_keyList key l) (nodup_keyList key' l')]
  intro k
  rw [mem_keyList, mem_keyList, h]

theorem mem_ordClasses_iff {key : α → List ℕ} {l : List α} {c : List α} :
    c ∈ ordClasses key l ↔ ∃ k ∈ keyList key l, c = l.filter fun x => decide (key x = k) := by
  rw [ordClasses, List.mem_map]
  exact ⟨fun ⟨k, hk, h⟩ => ⟨k, hk, h.symm⟩, fun ⟨k, hk, h⟩ => ⟨k, hk, h.symm⟩⟩

/-- Every entry lies in its class. -/
theorem exists_mem_ordClasses {key : α → List ℕ} {l : List α} {x : α} (hx : x ∈ l) :
    ∃ c ∈ ordClasses key l, x ∈ c :=
  ⟨_, mem_ordClasses_iff.2 ⟨key x, mem_keyList.2 ⟨x, hx, rfl⟩, rfl⟩,
    List.mem_filter.2 ⟨hx, decide_eq_true rfl⟩⟩

theorem mem_of_mem_ordClasses {key : α → List ℕ} {l : List α} {c : List α} {x : α}
    (hc : c ∈ ordClasses key l) (hx : x ∈ c) : x ∈ l := by
  obtain ⟨k, -, rfl⟩ := mem_ordClasses_iff.1 hc
  exact (List.mem_filter.1 hx).1

/-- The entries of a class have equal keys. -/
theorem key_eq_of_mem_ordClasses {key : α → List ℕ} {l : List α} {c : List α} {x y : α}
    (hc : c ∈ ordClasses key l) (hx : x ∈ c) (hy : y ∈ c) : key x = key y := by
  obtain ⟨k, -, rfl⟩ := mem_ordClasses_iff.1 hc
  rw [of_decide_eq_true (List.mem_filter.1 hx).2, of_decide_eq_true (List.mem_filter.1 hy).2]

theorem ne_nil_of_mem_ordClasses {key : α → List ℕ} {l : List α} {c : List α}
    (hc : c ∈ ordClasses key l) : c ≠ [] := by
  obtain ⟨k, hk, rfl⟩ := mem_ordClasses_iff.1 hc
  obtain ⟨x, hx, rfl⟩ := mem_keyList.1 hk
  exact List.ne_nil_of_mem (List.mem_filter.2 ⟨hx, decide_eq_true rfl⟩)

/-- There are at most as many classes as entries. -/
theorem length_ordClasses_le (key : α → List ℕ) (l : List α) :
    (ordClasses key l).length ≤ l.length := by
  rw [ordClasses, List.length_map, keyList, List.length_mergeSort]
  exact (List.dedup_sublist _).length_le.trans (List.length_map _).le

/-- With at least two classes, every class is a proper part of the list. -/
theorem length_lt_of_mem_ordClasses {key : α → List ℕ} {l : List α} {c : List α}
    (h : 2 ≤ (ordClasses key l).length) (hc : c ∈ ordClasses key l) : c.length < l.length := by
  obtain ⟨k, hk, rfl⟩ := mem_ordClasses_iff.1 hc
  have hlen : 2 ≤ (keyList key l).length := by rwa [ordClasses, List.length_map] at h
  have hk' : ∃ k' ∈ keyList key l, k' ≠ k := by
    by_contra hne
    push Not at hne
    have hsub : keyList key l ⊆ [k] := fun k' hk' => List.mem_singleton.2 (hne k' hk')
    have := (nodup_keyList key l).length_le_of_subset hsub
    simp at this
    omega
  obtain ⟨k', hk', hne⟩ := hk'
  obtain ⟨x, hx, rfl⟩ := mem_keyList.1 hk'
  exact length_filter_lt_of_mem hx (decide_eq_false hne)

/-- **Ordered partitions are isomorphism invariant**: if the entries of `l` and `l'` correspond
under `φ` and corresponding entries have equal keys, the tuples of classes correspond under `φ`. -/
theorem isoBy_ordClasses {e : α → HFObj N} {e' : β → HFObj N} {key : α → List ℕ}
    {key' : β → List ℕ} {l : List α} {l' : List β} {φ : Perm (Fin N)}
    (h₁ : ∀ x ∈ l, ∃ y ∈ l', HFObj.IsoBy φ (e x) (e' y))
    (h₂ : ∀ y ∈ l', ∃ x ∈ l, HFObj.IsoBy φ (e x) (e' y))
    (hkey : ∀ x ∈ l, ∀ y ∈ l', HFObj.IsoBy φ (e x) (e' y) → key x = key' y) :
    HFObj.IsoBy φ (.tuple ((ordClasses key l).map fun c => .set (c.map e)))
      (.tuple ((ordClasses key' l').map fun c => .set (c.map e'))) := by
  have hks : keyList key l = keyList key' l' := by
    refine keyList_eq fun k => ⟨fun ⟨x, hx, hk⟩ => ?_, fun ⟨y, hy, hk⟩ => ?_⟩
    · obtain ⟨y, hy, hxy⟩ := h₁ x hx
      exact ⟨y, hy, (hkey x hx y hy hxy).symm.trans hk⟩
    · obtain ⟨x, hx, hxy⟩ := h₂ y hy
      exact ⟨x, hx, (hkey x hx y hy hxy).trans hk⟩
  rw [ordClasses, ordClasses, hks, List.map_map, List.map_map, CanonTransporter.isoBy_tuple_iff,
    List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
  intro k _
  simp only [Function.comp_apply]
  rw [isoBy_set_map_iff]
  refine ⟨fun x hx => ?_, fun y hy => ?_⟩
  · obtain ⟨hxl, hxk⟩ := List.mem_filter.1 hx
    obtain ⟨y, hy, hxy⟩ := h₁ x hxl
    refine ⟨y, List.mem_filter.2 ⟨hy, decide_eq_true ?_⟩, hxy⟩
    rw [← hkey x hxl y hy hxy]
    exact of_decide_eq_true hxk
  · obtain ⟨hyl, hyk⟩ := List.mem_filter.1 hy
    obtain ⟨x, hx, hxy⟩ := h₂ y hyl
    refine ⟨x, List.mem_filter.2 ⟨hx, decide_eq_true ?_⟩, hxy⟩
    rw [hkey x hx y hyl hxy]
    exact of_decide_eq_true hyk

/-- **From the tuple of classes back to the entries**: corresponding tuples of classes give
corresponding entries (no hypothesis on the keys). -/
theorem isoBy_of_isoBy_ordClasses {e : α → HFObj N} {e' : β → HFObj N} {key : α → List ℕ}
    {key' : β → List ℕ} {l : List α} {l' : List β} {φ : Perm (Fin N)}
    (h : HFObj.IsoBy φ (.tuple ((ordClasses key l).map fun c => .set (c.map e)))
      (.tuple ((ordClasses key' l').map fun c => .set (c.map e')))) :
    (∀ x ∈ l, ∃ y ∈ l', HFObj.IsoBy φ (e x) (e' y)) ∧
      ∀ y ∈ l', ∃ x ∈ l, HFObj.IsoBy φ (e x) (e' y) := by
  have hF := CanonTransporter.isoBy_tuple_iff.1 h
  refine ⟨fun x hx => ?_, fun y hy => ?_⟩
  · obtain ⟨c, hc, hxc⟩ := exists_mem_ordClasses (key := key) hx
    obtain ⟨b, hb, hcb⟩ := forall₂_exists_left hF _ (List.mem_map.2 ⟨c, hc, rfl⟩)
    obtain ⟨c', hc', rfl⟩ := List.mem_map.1 hb
    obtain ⟨y, hy, hxy⟩ := (isoBy_set_map_iff.1 hcb).1 x hxc
    exact ⟨y, mem_of_mem_ordClasses hc' hy, hxy⟩
  · obtain ⟨c', hc', hyc'⟩ := exists_mem_ordClasses (key := key') hy
    obtain ⟨a, ha, hac'⟩ := forall₂_exists_right hF _ (List.mem_map.2 ⟨c', hc', rfl⟩)
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 ha
    obtain ⟨x, hx, hxy⟩ := (isoBy_set_map_iff.1 hac').2 y hyc'
    exact ⟨x, mem_of_mem_ordClasses hc hx, hxy⟩

end Ordered

/-! ### Bundles -/

section Bundles

variable {N : ℕ} {α β γ : Type*} [DecidableEq γ]

/-- **Bundles** of `l` by a key: the classes of entries of equal key (an unordered partition when
the key is only equivariant). -/
def bundles (key : α → γ) (l : List α) : List (List α) :=
  (l.map key).dedup.map fun k => l.filter fun x => decide (key x = k)

theorem mem_bundles_iff {key : α → γ} {l : List α} {c : List α} :
    c ∈ bundles key l ↔ ∃ x ∈ l, c = l.filter fun y => decide (key y = key x) := by
  rw [bundles, List.mem_map]
  constructor
  · rintro ⟨k, hk, rfl⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (List.mem_dedup.1 hk)
    exact ⟨x, hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨key x, List.mem_dedup.2 (List.mem_map.2 ⟨x, hx, rfl⟩), rfl⟩

theorem exists_mem_bundles {key : α → γ} {l : List α} {x : α} (hx : x ∈ l) :
    ∃ c ∈ bundles key l, x ∈ c :=
  ⟨_, mem_bundles_iff.2 ⟨x, hx, rfl⟩, List.mem_filter.2 ⟨hx, decide_eq_true rfl⟩⟩

theorem mem_of_mem_bundles {key : α → γ} {l : List α} {c : List α} {x : α}
    (hc : c ∈ bundles key l) (hx : x ∈ c) : x ∈ l := by
  obtain ⟨y, -, rfl⟩ := mem_bundles_iff.1 hc
  exact (List.mem_filter.1 hx).1

/-- The entries of a bundle have equal keys. -/
theorem key_eq_of_mem_bundles {key : α → γ} {l : List α} {c : List α} {x y : α}
    (hc : c ∈ bundles key l) (hx : x ∈ c) (hy : y ∈ c) : key x = key y := by
  obtain ⟨z, -, rfl⟩ := mem_bundles_iff.1 hc
  rw [of_decide_eq_true (List.mem_filter.1 hx).2, of_decide_eq_true (List.mem_filter.1 hy).2]

theorem ne_nil_of_mem_bundles {key : α → γ} {l : List α} {c : List α}
    (hc : c ∈ bundles key l) : c ≠ [] := by
  obtain ⟨x, hx, rfl⟩ := mem_bundles_iff.1 hc
  exact List.ne_nil_of_mem (List.mem_filter.2 ⟨hx, decide_eq_true rfl⟩)

/-- There are at most as many bundles as entries. -/
theorem length_bundles_le (key : α → γ) (l : List α) : (bundles key l).length ≤ l.length := by
  rw [bundles, List.length_map]
  exact (List.dedup_sublist _).length_le.trans (List.length_map _).le

/-- With at least two bundles, every bundle is a proper part of the list. -/
theorem length_lt_of_mem_bundles {key : α → γ} {l : List α} {c : List α}
    (h : 2 ≤ (bundles key l).length) (hc : c ∈ bundles key l) : c.length < l.length := by
  obtain ⟨x₀, hx₀, rfl⟩ := mem_bundles_iff.1 hc
  have hlen : 2 ≤ (l.map key).dedup.length := by rwa [bundles, List.length_map] at h
  have hk' : ∃ k' ∈ (l.map key).dedup, k' ≠ key x₀ := by
    by_contra hne
    push Not at hne
    have hsub : (l.map key).dedup ⊆ [key x₀] := fun k' hk' => List.mem_singleton.2 (hne k' hk')
    have := (List.nodup_dedup (l.map key)).length_le_of_subset hsub
    simp at this
    omega
  obtain ⟨k', hk', hne⟩ := hk'
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (List.mem_dedup.1 hk')
  exact length_filter_lt_of_mem hx (decide_eq_false hne)

/-- Corresponding entries with corresponding keys give corresponding bundles. -/
theorem isoBy_bundle_of_isoBy {e : α → HFObj N} {e' : β → HFObj N} {key : α → γ}
    {key' : β → γ} {l : List α} {l' : List β} {φ : Perm (Fin N)}
    (h₁ : ∀ x ∈ l, ∃ y ∈ l', HFObj.IsoBy φ (e x) (e' y))
    (h₂ : ∀ y ∈ l', ∃ x ∈ l, HFObj.IsoBy φ (e x) (e' y))
    (hrel : ∀ x₁ ∈ l, ∀ x₂ ∈ l, ∀ y₁ ∈ l', ∀ y₂ ∈ l', HFObj.IsoBy φ (e x₁) (e' y₁) →
      HFObj.IsoBy φ (e x₂) (e' y₂) → (key x₁ = key x₂ ↔ key' y₁ = key' y₂))
    {x₀ : α} (hx₀ : x₀ ∈ l) {y₀ : β} (hy₀ : y₀ ∈ l') (h₀ : HFObj.IsoBy φ (e x₀) (e' y₀)) :
    HFObj.IsoBy φ (.set ((l.filter fun x => decide (key x = key x₀)).map e))
      (.set ((l'.filter fun y => decide (key' y = key' y₀)).map e')) := by
  rw [isoBy_set_map_iff]
  refine ⟨fun x hx => ?_, fun y hy => ?_⟩
  · obtain ⟨hxl, hxk⟩ := List.mem_filter.1 hx
    obtain ⟨y, hy, hxy⟩ := h₁ x hxl
    exact ⟨y, List.mem_filter.2 ⟨hy, decide_eq_true ((hrel x hxl x₀ hx₀ y hy y₀ hy₀ hxy h₀).1
      (of_decide_eq_true hxk))⟩, hxy⟩
  · obtain ⟨hyl, hyk⟩ := List.mem_filter.1 hy
    obtain ⟨x, hx, hxy⟩ := h₂ y hyl
    exact ⟨x, List.mem_filter.2 ⟨hx, decide_eq_true ((hrel x hx x₀ hx₀ y hyl y₀ hy₀ hxy h₀).2
      (of_decide_eq_true hyk))⟩, hxy⟩

/-- **Bundles are isomorphism invariant**: if the entries of `l` and `l'` correspond under `φ` and
the correspondence preserves equality of keys, the sets of bundles correspond under `φ`. -/
theorem isoBy_bundles {e : α → HFObj N} {e' : β → HFObj N} {key : α → γ} {key' : β → γ}
    {l : List α} {l' : List β} {φ : Perm (Fin N)}
    (h₁ : ∀ x ∈ l, ∃ y ∈ l', HFObj.IsoBy φ (e x) (e' y))
    (h₂ : ∀ y ∈ l', ∃ x ∈ l, HFObj.IsoBy φ (e x) (e' y))
    (hrel : ∀ x₁ ∈ l, ∀ x₂ ∈ l, ∀ y₁ ∈ l', ∀ y₂ ∈ l', HFObj.IsoBy φ (e x₁) (e' y₁) →
      HFObj.IsoBy φ (e x₂) (e' y₂) → (key x₁ = key x₂ ↔ key' y₁ = key' y₂)) :
    HFObj.IsoBy φ (.set ((bundles key l).map fun c => .set (c.map e)))
      (.set ((bundles key' l').map fun c => .set (c.map e'))) := by
  rw [isoBy_set_map_iff]
  refine ⟨fun c hc => ?_, fun c' hc' => ?_⟩
  · obtain ⟨x₀, hx₀, rfl⟩ := mem_bundles_iff.1 hc
    obtain ⟨y₀, hy₀, h₀⟩ := h₁ x₀ hx₀
    exact ⟨_, mem_bundles_iff.2 ⟨y₀, hy₀, rfl⟩,
      isoBy_bundle_of_isoBy h₁ h₂ hrel hx₀ hy₀ h₀⟩
  · obtain ⟨y₀, hy₀, rfl⟩ := mem_bundles_iff.1 hc'
    obtain ⟨x₀, hx₀, h₀⟩ := h₂ y₀ hy₀
    exact ⟨_, mem_bundles_iff.2 ⟨x₀, hx₀, rfl⟩,
      isoBy_bundle_of_isoBy h₁ h₂ hrel hx₀ hy₀ h₀⟩

/-- **From the set of bundles back to the entries**: corresponding sets of bundles give
corresponding entries. -/
theorem isoBy_of_isoBy_bundles {e : α → HFObj N} {e' : β → HFObj N} {key : α → γ}
    {key' : β → γ} {l : List α} {l' : List β} {φ : Perm (Fin N)}
    (h : HFObj.IsoBy φ (.set ((bundles key l).map fun c => .set (c.map e)))
      (.set ((bundles key' l').map fun c => .set (c.map e')))) :
    (∀ x ∈ l, ∃ y ∈ l', HFObj.IsoBy φ (e x) (e' y)) ∧
      ∀ y ∈ l', ∃ x ∈ l, HFObj.IsoBy φ (e x) (e' y) := by
  obtain ⟨hb₁, hb₂⟩ := isoBy_set_map_iff.1 h
  refine ⟨fun x hx => ?_, fun y hy => ?_⟩
  · obtain ⟨c, hc, hxc⟩ := exists_mem_bundles (key := key) hx
    obtain ⟨c', hc', hcc'⟩ := hb₁ c hc
    obtain ⟨y, hy, hxy⟩ := (isoBy_set_map_iff.1 hcc').1 x hxc
    exact ⟨y, mem_of_mem_bundles hc' hy, hxy⟩
  · obtain ⟨c', hc', hyc'⟩ := exists_mem_bundles (key := key') hy
    obtain ⟨c, hc, hcc'⟩ := hb₂ c' hc'
    obtain ⟨x, hx, hxy⟩ := (isoBy_set_map_iff.1 hcc').2 y hyc'
    exact ⟨x, mem_of_mem_bundles hc hx, hxy⟩

end Bundles

end ShortestVectorLIP.Algorithm.SW19
