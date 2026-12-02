import ShortestVectorLIP.WordRAM.SW19.CoObj

/-!
# [SW19, Theorem 17] on the word RAM: the instances of CL_Set by indices (M9, W6)

Level-F facts for the set case of CL_Object after its entries (`objSetInstsL`,
`WordRAM/SW19/CoObj.lean`). The word RAM computes the instances of CL_Set from the indices of the
entries: an ordered partition of the indices by the keys `cform ser`, and per class an ordered
partition by the keys `ser (Δρ)` of the cosets, of which it keeps the last index of each block.
This file proves that this is `objSetInstsL`, in particular that the deduplication `objDedup`
(insertion by key, `Keys.sortDedupBy`, which keeps the **last** entry of each key) is the last
entry of each class of the ordered partition (`objSet_sortDedupBy_eq`). It proves no numbered
statement of [SW19] or of the paper.

## Main results

* `objSet_ordClasses_congr`: the ordered partition depends only on the keys of the entries;
* `objSet_sortDedupBy_eq`: `sortDedupBy key l = (ordClasses key l).map (getLastD · d)`;
* `objSet_ordClasses_zip_map`: the classes of the word pairs `(e j)` with keys `(k j)`, over the
  indices `I`, are the images of the classes of `I` by `k`;
* **`objSetInstsL_eq_index`**: `objSetInstsL ser l Λs` from the index classes.
-/

namespace ShortestVectorLIP.WordRAM.SW19W

open Algorithm Algorithm.SW19 Algorithm.SW19.CLObj

section ObjSetF

variable {α β : Type}

/-- **The ordered partition depends only on the keys of the entries.** -/
theorem objSet_ordClasses_congr {key key' : α → List ℕ} {l : List α}
    (h : ∀ x ∈ l, key x = key' x) : ordClasses key l = ordClasses key' l := by
  have hk : keyList key l = keyList key' l := by
    unfold keyList
    rw [List.map_congr_left h]
  unfold ordClasses
  rw [hk]
  refine List.map_congr_left fun k _ => List.filter_congr fun x hx => ?_
  rw [h x hx]

/-- Every class of an ordered partition is nonempty. -/
theorem objSet_ne_nil_of_mem_ordClasses {key : α → List ℕ} {l c : List α}
    (hc : c ∈ ordClasses key l) : c ≠ [] := by
  obtain ⟨k, hk, rfl⟩ := mem_ordClasses_iff.1 hc
  obtain ⟨x, hx, rfl⟩ := mem_keyList.1 hk
  exact List.ne_nil_of_mem (List.mem_filter.2 ⟨hx, decide_eq_true rfl⟩)

/-- Inserting an entry whose key is already present leaves a strictly sorted list unchanged. -/
theorem objSet_insertByKey_of_mem {key : α → List ℕ} {a : α} :
    ∀ {L : List α}, L.Pairwise (fun x y => key x < key y) → (∃ y ∈ L, key y = key a) →
      Keys.insertByKey key a L = L
  | [], _, ⟨y, hy, _⟩ => absurd hy List.not_mem_nil
  | b :: L, hL, ⟨y, hy, hya⟩ => by
    rw [List.pairwise_cons] at hL
    rw [Keys.insertByKey]
    by_cases h₁ : key a < key b
    · exfalso
      rcases List.mem_cons.1 hy with rfl | hy
      · rw [hya] at h₁; exact lt_irrefl _ h₁
      · have := hL.1 y hy
        rw [hya] at this
        exact lt_asymm h₁ this
    · rw [ite_eq_right h₁]
      by_cases h₂ : key a = key b
      · rw [ite_eq_left h₂]
      · rw [ite_eq_right h₂]
        rcases List.mem_cons.1 hy with rfl | hy
        · exact absurd hya.symm h₂
        · rw [objSet_insertByKey_of_mem hL.2 ⟨y, hy, hya⟩]

/-- The last entry of `l` with key `k`. -/
def objSetLastOf (key : α → List ℕ) (l : List α) (d : α) (k : List ℕ) : α :=
  (l.filter fun x => decide (key x = k)).getLastD d

/-- The members of `sortDedupBy`: for each key of the list, the last entry with that key. -/
theorem objSet_mem_sortDedupBy_iff (key : α → List ℕ) (d : α) :
    ∀ (l : List α) (y : α),
      y ∈ Keys.sortDedupBy key l ↔ ∃ x ∈ l, y = objSetLastOf key l d (key x)
  | [], y => by simp [Keys.sortDedupBy_nil]
  | a :: l, y => by
    rw [Keys.sortDedupBy_cons]
    have ih := objSet_mem_sortDedupBy_iff key d l
    by_cases hmem : ∃ x ∈ l, key x = key a
    · -- the key of `a` is present: the insertion keeps the list
      have hex : ∃ y ∈ Keys.sortDedupBy key l, key y = key a := by
        obtain ⟨x, hx, e⟩ := hmem
        obtain ⟨y, hy, e'⟩ := Keys.exists_mem_sortDedupBy key hx
        exact ⟨y, hy, e'.trans e⟩
      rw [objSet_insertByKey_of_mem (Keys.pairwise_sortDedupBy key l) hex, ih]
      have hlast : ∀ k, (∃ x ∈ l, key x = k) →
          objSetLastOf key (a :: l) d k = objSetLastOf key l d k := by
        intro k ⟨x, hx, hxk⟩
        unfold objSetLastOf
        rw [List.filter_cons]
        split_ifs with h
        · rw [List.getLastD_cons]
          have hne : (l.filter fun x => decide (key x = k)) ≠ [] :=
            List.ne_nil_of_mem (List.mem_filter.2 ⟨hx, decide_eq_true hxk⟩)
          rw [List.getLastD_eq_getLast? , List.getLastD_eq_getLast?]
          obtain ⟨z, hz⟩ := Option.ne_none_iff_exists'.1 (List.getLast?_eq_none_iff.not.2 hne)
          rw [hz]
          rfl
        · rfl
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x, List.mem_cons_of_mem a hx, (hlast _ ⟨x, hx, rfl⟩).symm⟩
      · rintro ⟨x, hx, rfl⟩
        rcases List.mem_cons.1 hx with rfl | hx
        · obtain ⟨x', hx', e⟩ := hmem
          exact ⟨x', hx', by rw [← e, hlast _ ⟨x', hx', rfl⟩]⟩
        · exact ⟨x, hx, hlast _ ⟨x, hx, rfl⟩⟩
    · -- a new key: the insertion adds `a`, the last entry of its key
      simp only [not_exists, not_and] at hmem
      have hnex : ∀ y ∈ Keys.sortDedupBy key l, key y ≠ key a :=
        fun y hy => hmem y (Keys.mem_of_mem_sortDedupBy hy)
      have hmemI : ∀ z, z ∈ Keys.insertByKey key a (Keys.sortDedupBy key l) ↔
          z = a ∨ z ∈ Keys.sortDedupBy key l := by
        intro z
        constructor
        · exact Keys.mem_of_mem_insertByKey
        · rintro (rfl | hz)
          · obtain ⟨⟨y, hy, e⟩, -⟩ := Keys.exists_mem_insertByKey key z (Keys.sortDedupBy key l)
            rcases Keys.mem_of_mem_insertByKey hy with rfl | hy'
            · exact hy
            · exact absurd e (hnex y hy')
          · -- old entries are kept, since the new key is not among them
            have : ∀ (L : List α), (∀ y ∈ L, key y ≠ key a) →
                ∀ z ∈ L, z ∈ Keys.insertByKey key a L := by
              intro L hL z hz
              induction L with
              | nil => exact absurd hz List.not_mem_nil
              | cons b L ihL =>
                rw [Keys.insertByKey]
                have hb : key a ≠ key b := fun e => hL b List.mem_cons_self e.symm
                split_ifs with h₁
                · exact List.mem_cons_of_mem a hz
                · rcases List.mem_cons.1 hz with rfl | hz
                  · exact List.mem_cons_self
                  · exact List.mem_cons_of_mem _
                      (ihL (fun y hy => hL y (List.mem_cons_of_mem b hy)) hz)
            exact this _ hnex z hz
      rw [hmemI, ih]
      have hlast_a : objSetLastOf key (a :: l) d (key a) = a := by
        unfold objSetLastOf
        rw [List.filter_cons, ite_eq_left (by simp)]
        have h0 : (l.filter fun x => decide (key x = key a)) = [] :=
          List.filter_eq_nil_iff.2 fun x hx => by simpa using hmem x hx
        rw [h0]
        rfl
      have hlast : ∀ x ∈ l, objSetLastOf key (a :: l) d (key x) = objSetLastOf key l d (key x) := by
        intro x hx
        unfold objSetLastOf
        rw [List.filter_cons, ite_eq_right (by simpa using fun e => hmem x hx e.symm)]
      constructor
      · rintro (rfl | ⟨x, hx, rfl⟩)
        · exact ⟨y, List.mem_cons_self, hlast_a.symm⟩
        · exact ⟨x, List.mem_cons_of_mem a hx, (hlast x hx).symm⟩
      · rintro ⟨x, hx, rfl⟩
        rcases List.mem_cons.1 hx with rfl | hx
        · exact Or.inl hlast_a
        · exact Or.inr ⟨x, hx, hlast x hx⟩

/-- The key of the last entry of a present key is that key. -/
theorem objSet_key_lastOf {key : α → List ℕ} {l : List α} {d : α} {x : α} (hx : x ∈ l) :
    key (objSetLastOf key l d (key x)) = key x := by
  unfold objSetLastOf
  have hne : (l.filter fun y => decide (key y = key x)) ≠ [] :=
    List.ne_nil_of_mem (List.mem_filter.2 ⟨hx, decide_eq_true rfl⟩)
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hne, Option.getD_some]
  have := List.mem_filter.1 (List.getLast_mem hne)
  simpa using this.2

/-- **Deduplication by insertion keeps the last entry of each class**:
`sortDedupBy key l` is the list of the last entries of the classes of the ordered partition. -/
theorem objSet_sortDedupBy_eq (key : α → List ℕ) (l : List α) (d : α) :
    Keys.sortDedupBy key l = (ordClasses key l).map fun c => c.getLastD d := by
  have hR : ((ordClasses key l).map fun c => c.getLastD d) =
      (keyList key l).map (objSetLastOf key l d) := by
    unfold ordClasses
    rw [List.map_map]
    rfl
  rw [hR]
  refine List.Perm.eq_of_pairwise ?_
    (Keys.pairwise_sortDedupBy key l) ?_ ?_
  · intro a b _ _ h h'
    exact absurd (lt_trans h h') (lt_irrefl _)
  · -- the last entries of the sorted distinct keys are sorted strictly
    have hp := (pairwise_keyList key l).and (nodup_keyList key l)
    rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ hp
    intro k k' hk hk' ⟨hle, hne⟩
    obtain ⟨x, hx, rfl⟩ := mem_keyList.1 hk
    obtain ⟨x', hx', rfl⟩ := mem_keyList.1 hk'
    rw [objSet_key_lastOf (key := key) (d := d) hx, objSet_key_lastOf (key := key) (d := d) hx']
    exact lt_of_le_of_ne hle hne
  · -- the same members
    have hnd₁ : (Keys.sortDedupBy key l).Nodup :=
      (Keys.pairwise_ne_sortDedupBy key l).imp fun h e => h (congrArg key e)
    have hnd₂ : ((keyList key l).map (objSetLastOf key l d)).Nodup := by
      refine (List.nodup_map_iff_inj_on (nodup_keyList key l)).2 fun k hk k' hk' e => ?_
      obtain ⟨x, hx, rfl⟩ := mem_keyList.1 hk
      obtain ⟨x', hx', rfl⟩ := mem_keyList.1 hk'
      have := congrArg key e
      rwa [objSet_key_lastOf (key := key) (d := d) hx,
        objSet_key_lastOf (key := key) (d := d) hx'] at this
    rw [List.perm_ext_iff_of_nodup hnd₁ hnd₂]
    intro y
    rw [objSet_mem_sortDedupBy_iff key d l y, List.mem_map]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨key x, mem_keyList.2 ⟨x, hx, rfl⟩, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      obtain ⟨x, hx, rfl⟩ := mem_keyList.1 hk
      exact ⟨x, hx, rfl⟩

/-- **The classes of word pairs over indices.** For indices `I`, entries `e j` and keys `k j`, the
ordered partition of the zipped lists, mapped to the entries, is the image of the ordered partition
of `I` by `k`. -/
theorem objSet_ordClasses_zip_map (e : ℕ → ℕ × ℕ) (k : ℕ → List ℕ) (I : List ℕ) :
    (ordClasses Prod.snd ((I.map e).zip (I.map k))).map (List.map Prod.fst) =
      (ordClasses k I).map (List.map e) := by
  have hz : (I.map e).zip (I.map k) = I.map fun j => (e j, k j) := by
    induction I with
    | nil => rfl
    | cons j I ih => rw [List.map_cons, List.map_cons, List.zip_cons_cons, ih, List.map_cons]
  rw [hz, objOrdClasses_map, List.map_map]
  refine List.map_congr_left fun c _ => ?_
  rw [Function.comp_apply, List.map_map]
  rfl

/-- The last entry of a mapped list. -/
theorem objSet_getLastD_map (g : α → β) (c : List α) (d : α) :
    (c.map g).getLastD (g d) = g (c.getLastD d) := by
  induction c generalizing d with
  | nil => rfl
  | cons a c ih =>
    rw [List.map_cons, List.getLastD_cons, List.getLastD_cons, ih]

/-- **The instances of CL_Set from the index classes.** With `t = |l| = |Λs|`, keys `kf j` equal
to `cform ser l[j] Λs[j]` and `k2 j` equal to `ser Λs[j]` for `j < t`, the instances of the set case
are, for each class `I` of the ordered partition of the indices `0, …, t - 1` by `kf`, the instance
whose list holds `(Λs[i], Λs[i])` for the last index `i` of each class of `I` by `k2`. -/
theorem objSetInstsL_eq_index (ser : ∀ {N : ℕ}, HFObj N → List ℕ) {N : ℕ} (l : List (HFObj N))
    (Λs : List (LCoset N)) (hlen : Λs.length = l.length) (kf k2 : ℕ → List ℕ)
    (hkf : ∀ j (hj : j < l.length), kf j = cform ser l[j] (Λs[j]'(by omega)))
    (hk2 : ∀ j (hj : j < l.length), k2 j = ser (Λs[j]'(by omega)).obj) :
    objSetInstsL ser l Λs = (ordClasses kf (List.range l.length)).map fun I =>
      ⟨((ordClasses k2 I).map fun I' => Λs.getD (I'.getLastD 0) (1, [])).map fun c => (c, c),
        Finset.univ, ∅⟩ := by
  have hzip : l.zip Λs = (List.range l.length).map fun j =>
      (l.getD j (.tuple []), Λs.getD j (1, [])) := by
    refine List.ext_getElem (by simp [hlen]) fun j h₁ h₂ => ?_
    simp only [List.getElem_zip, List.getElem_map, List.getElem_range]
    rw [List.length_zip] at h₁
    rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
  rw [objSetInstsL, hzip, objOrdClasses_map, List.map_map]
  have hcl : ordClasses ((fun p : HFObj N × LCoset N => cform ser p.1 p.2) ∘
      fun j => (l.getD j (.tuple []), Λs.getD j (1, []))) (List.range l.length) =
      ordClasses kf (List.range l.length) := by
    refine objSet_ordClasses_congr fun j hj => ?_
    have hj' : j < l.length := List.mem_range.1 hj
    rw [hkf j hj', Function.comp_apply, List.getD_eq_getElem _ _ hj',
      List.getD_eq_getElem _ _ (by omega)]
  rw [hcl]
  refine List.map_congr_left fun I hI => ?_
  have hIr : ∀ j ∈ I, j < l.length := fun j hj =>
    List.mem_range.1 (mem_of_mem_ordClasses hI hj)
  rw [Function.comp_apply, List.map_map]
  have hsnd : (Prod.snd ∘ fun j => (l.getD j (.tuple []), Λs.getD j ((1 : Equiv.Perm (Fin N)), [])))
      = fun j => Λs.getD j (1, []) := rfl
  rw [hsnd]
  unfold objClassInst objDedup
  congr 1
  rw [objSet_sortDedupBy_eq _ _ (Λs.getD 0 (1, [])), objOrdClasses_map, List.map_map]
  have hcl2 : ordClasses ((fun c : LCoset N => ser c.obj) ∘ fun j => Λs.getD j (1, [])) I =
      ordClasses k2 I := by
    refine objSet_ordClasses_congr fun j hj => ?_
    have hj' := hIr j hj
    rw [hk2 j hj', Function.comp_apply, List.getD_eq_getElem _ _ (by omega)]
  rw [hcl2]
  simp only [List.map_map]
  refine List.map_congr_left fun I' _ => ?_
  simp only [Function.comp_apply]
  rw [objSet_getLastD_map]

end ObjSetF

end ShortestVectorLIP.WordRAM.SW19W
