import ShortestVectorLIP.Algorithm.SW19.Keys

/-!
# [SW19]: canonical serialization of objects (M9, stage F2)

The canonical serialization `ser O : HFObj N → List ℕ` of encoded objects (plan, D4), with
`SerSpec (ser O)`: two serializations are equal exactly when the encoded objects are equal
(`HFObj.IsoBy 1`). With Mathlib's lexicographic order on `List ℕ` (`List.instLinearOrder`), it
orders the objects linearly up to equality; [SW19] uses its order `≺` only through this property
(plan §6, E9).

## The format

Every serialization is a framed block `tag :: length :: body` (`Keys.frame`), with `length` the
length of `body`:

* a vertex `v`: tag `0`, body `[v]`;
* a labeling coset `ρ⟨S⟩`: tag `1`, body its key `cosetKey O (ρ, S)` (`Algorithm/SW19/Keys.lean`);
* a tuple: tag `2`, body the serializations of the entries, in order, concatenated;
* a set: tag `3`, body the serializations of the entries, sorted increasingly in Mathlib's order on
  `List ℕ` and without repetitions (`Keys.sortDedup`), concatenated.

Framed blocks are self-delimiting, so a concatenation of serializations determines its parts
(`Keys.flatten_inj_of_isFrame`, `flatten_map_ser_inj`) and the serialization is prefix-free
(`ser_eq_of_prefix`). Sorting and removing duplicates make it insensitive to the order and to the
repetitions of set entries (plan §7.4, risks 3 and 4).

## Main results

In namespace `Keys` (helpers):

* sorting with removal of duplicates by a key (insertion sort, keys compared in Mathlib's order on
  `List ℕ`): `Keys.sortDedupBy`, `Keys.sortDedup`, `Keys.pairwise_sortDedupBy`,
  `Keys.mem_of_mem_sortDedupBy`, `Keys.exists_mem_sortDedupBy`, `Keys.map_sortDedupBy`,
  `Keys.mem_sortDedup`, `Keys.sortDedup_eq_iff`, and the characterization `Keys.eq_sortDedup_of`
  (any strictly increasing list with the same entries is `sortDedup`, so a refinement may sort by
  any method);
* framed blocks: `Keys.frame`, `Keys.flatten_inj_of_isFrame`;
* the tree size `Keys.objSize` (the recursion of `WordRAM.hfObjSize`), `Keys.objSize_relabelObj`.

In namespace `SW19`:

* `ser_eq_iff` and **`serSpec_ser`**: `SerSpec (ser O)` for every membership oracle `O`;
  `ser_oracle_indep` (the serialization does not depend on `O`);
* prefix-freeness and unique decoding: `ser_eq_of_prefix`, `ser_append_inj`,
  `flatten_map_ser_inj`;
* the induced order: `ser_lt_trichotomy`, `cosetKey_lt_trichotomy`;
* removing duplicates by key (plan §7.4, risk 4): `dedupCosets` (one labeling coset per set of
  labelings, `pairwise_carrier_ne_dedupCosets`) and `dedupObjs` (one entry per encoded object,
  `isoBy_set_dedupObjs`);
* sizes: `length_ser_le` (`|ser O X| ≤ (N³ + N + 3) · objSize X`, independently of the numbers of
  generators), `ser_entry_le` (entries at most `|ser O X| + N² + 3`).
-/

namespace ShortestVectorLIP.Algorithm.SW19

open Equiv

namespace Keys

/-! ### Sorting with removal of duplicates -/

section SortDedup

variable {α : Type*}

/-- Insert `a` into a list sorted strictly by `key`, unless an entry with the same key is present
(that entry is kept). Keys are compared in Mathlib's lexicographic order on `List ℕ`. -/
def insertByKey (key : α → List ℕ) (a : α) : List α → List α
  | [] => [a]
  | b :: l =>
    if key a < key b then a :: b :: l
    else if key a = key b then b :: l
    else b :: insertByKey key a l

/-- **Sorting by a key, one entry per key** (insertion sort). -/
def sortDedupBy (key : α → List ℕ) (l : List α) : List α :=
  l.foldr (insertByKey key) []

/-- Sorting the empty list. -/
theorem sortDedupBy_nil (key : α → List ℕ) : sortDedupBy key [] = [] :=
  rfl

/-- Sorting inserts the entries one by one, from the last. -/
theorem sortDedupBy_cons (key : α → List ℕ) (a : α) (l : List α) :
    sortDedupBy key (a :: l) = insertByKey key a (sortDedupBy key l) :=
  rfl

/-- The entries after an insertion are the inserted entry and the old entries. -/
theorem mem_of_mem_insertByKey {key : α → List ℕ} {a y : α} {l : List α}
    (h : y ∈ insertByKey key a l) : y = a ∨ y ∈ l := by
  induction l with
  | nil =>
    rw [insertByKey, List.mem_singleton] at h
    exact Or.inl h
  | cons b l ih =>
    rw [insertByKey] at h
    split_ifs at h with h₁ h₂
    · rcases List.mem_cons.1 h with h | h
      · exact Or.inl h
      · exact Or.inr h
    · exact Or.inr h
    · rcases List.mem_cons.1 h with rfl | h
      · exact Or.inr List.mem_cons_self
      · rcases ih h with h | h
        · exact Or.inl h
        · exact Or.inr (List.mem_cons_of_mem b h)

/-- After an insertion, the key of the inserted entry and every old key are keys of entries. -/
theorem exists_mem_insertByKey (key : α → List ℕ) (a : α) (l : List α) :
    (∃ y ∈ insertByKey key a l, key y = key a) ∧
      ∀ x ∈ l, ∃ y ∈ insertByKey key a l, key y = key x := by
  induction l with
  | nil =>
    rw [insertByKey]
    exact ⟨⟨a, List.mem_singleton_self a, rfl⟩, fun x hx => absurd hx List.not_mem_nil⟩
  | cons b l ih =>
    rw [insertByKey]
    split_ifs with h₁ h₂
    · exact ⟨⟨a, List.mem_cons_self, rfl⟩, fun x hx => ⟨x, List.mem_cons_of_mem a hx, rfl⟩⟩
    · exact ⟨⟨b, List.mem_cons_self, h₂.symm⟩, fun x hx => ⟨x, hx, rfl⟩⟩
    · obtain ⟨⟨y, hy, hya⟩, hl⟩ := ih
      refine ⟨⟨y, List.mem_cons_of_mem b hy, hya⟩, fun x hx => ?_⟩
      rcases List.mem_cons.1 hx with rfl | hx
      · exact ⟨x, List.mem_cons_self, rfl⟩
      · obtain ⟨y', hy', e⟩ := hl x hx
        exact ⟨y', List.mem_cons_of_mem _ hy', e⟩

/-- An insertion keeps the keys strictly increasing. -/
theorem pairwise_insertByKey (key : α → List ℕ) (a : α) {l : List α}
    (h : l.Pairwise fun x y => key x < key y) :
    (insertByKey key a l).Pairwise fun x y => key x < key y := by
  induction l with
  | nil => exact List.pairwise_singleton _ a
  | cons b l ih =>
    rw [List.pairwise_cons] at h
    rw [insertByKey]
    split_ifs with h₁ h₂
    · refine List.Pairwise.cons (fun y hy => ?_) (List.Pairwise.cons h.1 h.2)
      rcases List.mem_cons.1 hy with rfl | hy
      · exact h₁
      · exact lt_trans h₁ (h.1 y hy)
    · exact List.Pairwise.cons h.1 h.2
    · have hba : key b < key a := lt_of_le_of_ne (not_lt.1 h₁) (Ne.symm h₂)
      refine List.Pairwise.cons (fun y hy => ?_) (ih h.2)
      rcases mem_of_mem_insertByKey hy with rfl | hy
      · exact hba
      · exact h.1 y hy

/-- The entries of the sorted list are entries of the input. -/
theorem mem_of_mem_sortDedupBy {key : α → List ℕ} {l : List α} {y : α}
    (h : y ∈ sortDedupBy key l) : y ∈ l := by
  induction l with
  | nil => exact absurd h List.not_mem_nil
  | cons a l ih =>
    rw [sortDedupBy_cons] at h
    rcases mem_of_mem_insertByKey h with rfl | h
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem a (ih h)

/-- Every key of the input is the key of an entry of the sorted list. -/
theorem exists_mem_sortDedupBy (key : α → List ℕ) {l : List α} {x : α} (hx : x ∈ l) :
    ∃ y ∈ sortDedupBy key l, key y = key x := by
  induction l with
  | nil => exact absurd hx List.not_mem_nil
  | cons a l ih =>
    rw [sortDedupBy_cons]
    obtain ⟨h₁, h₂⟩ := exists_mem_insertByKey key a (sortDedupBy key l)
    rcases List.mem_cons.1 hx with rfl | hx
    · exact h₁
    · obtain ⟨y, hy, e⟩ := ih hx
      obtain ⟨z, hz, e'⟩ := h₂ y hy
      exact ⟨z, hz, e'.trans e⟩

/-- The keys of the sorted list increase strictly. -/
theorem pairwise_sortDedupBy (key : α → List ℕ) (l : List α) :
    (sortDedupBy key l).Pairwise fun x y => key x < key y := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons a l ih => exact pairwise_insertByKey key a ih

/-- The entries of the sorted list have pairwise distinct keys. -/
theorem pairwise_ne_sortDedupBy (key : α → List ℕ) (l : List α) :
    (sortDedupBy key l).Pairwise fun x y => key x ≠ key y :=
  (pairwise_sortDedupBy key l).imp ne_of_lt

/-- Sorting with removal of duplicates does not lengthen the list. -/
theorem length_sortDedupBy_le (key : α → List ℕ) (l : List α) :
    (sortDedupBy key l).length ≤ l.length := by
  have hnd : (sortDedupBy key l).Nodup :=
    (pairwise_ne_sortDedupBy key l).imp fun h e => h (congrArg key e)
  exact (hnd.subperm fun _ hy => mem_of_mem_sortDedupBy hy).length_le

end SortDedup

/-- **Sorting with removal of duplicates** of a list of lists, in Mathlib's lexicographic order on
`List ℕ`. -/
def sortDedup (l : List (List ℕ)) : List (List ℕ) :=
  sortDedupBy id l

/-- `sortDedup` keeps exactly the entries. -/
theorem mem_sortDedup {l : List (List ℕ)} {s : List ℕ} : s ∈ sortDedup l ↔ s ∈ l :=
  ⟨mem_of_mem_sortDedupBy, fun h => by
    obtain ⟨y, hy, e⟩ := exists_mem_sortDedupBy id h
    exact (show y = s from e) ▸ hy⟩

/-- `sortDedup` is strictly increasing. -/
theorem pairwise_sortDedup (l : List (List ℕ)) : (sortDedup l).Pairwise (· < ·) :=
  pairwise_sortDedupBy id l

/-- `sortDedup` has no repetitions. -/
theorem nodup_sortDedup (l : List (List ℕ)) : (sortDedup l).Nodup :=
  (pairwise_sortDedup l).imp ne_of_lt

/-- **Characterization of `sortDedup`**: the strictly increasing list with the same entries. -/
theorem eq_sortDedup_of {l l' : List (List ℕ)} (h₁ : l'.Pairwise (· < ·))
    (h₂ : ∀ s, s ∈ l' ↔ s ∈ l) : sortDedup l = l' :=
  List.Pairwise.eq_of_mem_iff (pairwise_sortDedup l) h₁ fun s => mem_sortDedup.trans (h₂ s).symm

/-- `sortDedup` depends exactly on the set of entries. -/
theorem sortDedup_eq_iff {l l' : List (List ℕ)} :
    sortDedup l = sortDedup l' ↔ ∀ s, s ∈ l ↔ s ∈ l' := by
  constructor
  · intro h s
    rw [← mem_sortDedup, h, mem_sortDedup]
  · intro h
    exact eq_sortDedup_of (pairwise_sortDedup l') fun s => mem_sortDedup.trans (h s).symm

/-- The keys of `sortDedupBy key l` are `sortDedup` of the keys of `l`. -/
theorem map_sortDedupBy {α : Type*} (key : α → List ℕ) (l : List α) :
    (sortDedupBy key l).map key = sortDedup (l.map key) := by
  refine (eq_sortDedup_of ?_ fun s => ?_).symm
  · rw [List.pairwise_map]
    exact pairwise_sortDedupBy key l
  · simp only [List.mem_map]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y, mem_of_mem_sortDedupBy hy, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact exists_mem_sortDedupBy key hx

/-- Removing duplicates shortens the concatenation. -/
theorem sum_length_sortDedup_le (l : List (List ℕ)) :
    ((sortDedup l).map List.length).sum ≤ (l.map List.length).sum := by
  obtain ⟨l', hp, hs⟩ := (nodup_sortDedup l).subperm fun _ hy => mem_sortDedup.1 hy
  rw [← (hp.map List.length).sum_eq]
  exact (hs.map List.length).sum_le_sum fun _ _ => Nat.zero_le _

/-! ### Framed blocks -/

/-- A framed block `t :: |body| :: body`. -/
def frame (t : ℕ) (body : List ℕ) : List ℕ :=
  t :: body.length :: body

/-- A framed block has two more entries than its body. -/
theorem length_frame (t : ℕ) (body : List ℕ) : (frame t body).length = body.length + 2 :=
  rfl

/-- A framed block determines its tag and its body. -/
theorem frame_inj {t t' : ℕ} {b b' : List ℕ} : frame t b = frame t' b' ↔ t = t' ∧ b = b' := by
  constructor
  · intro h
    simp only [frame, List.cons.injEq] at h
    exact ⟨h.1, h.2.2⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- A framed block followed by a rest determines both. -/
theorem frame_append_inj {t t' : ℕ} {b b' r r' : List ℕ}
    (h : frame t b ++ r = frame t' b' ++ r') : frame t b = frame t' b' ∧ r = r' := by
  simp only [frame, List.cons_append, List.cons.injEq] at h
  obtain ⟨rfl, hlen, h⟩ := h
  obtain ⟨rfl, rfl⟩ := List.append_inj h hlen
  exact ⟨rfl, rfl⟩

/-- `s` is a framed block. -/
def IsFrame (s : List ℕ) : Prop :=
  ∃ t b, s = frame t b

/-- **Framed blocks are self-delimiting**: a concatenation of framed blocks determines them. -/
theorem flatten_inj_of_isFrame :
    ∀ {l l' : List (List ℕ)}, (∀ s ∈ l, IsFrame s) → (∀ s ∈ l', IsFrame s) →
      l.flatten = l'.flatten → l = l'
  | [], [], _, _, _ => rfl
  | [], s :: l', _, h', e => by
    obtain ⟨t, b, rfl⟩ := h' s List.mem_cons_self
    simp [frame] at e
  | s :: l, [], h, _, e => by
    obtain ⟨t, b, rfl⟩ := h s List.mem_cons_self
    simp [frame] at e
  | s :: l, s' :: l', h, h', e => by
    obtain ⟨t, b, rfl⟩ := h s List.mem_cons_self
    obtain ⟨t', b', rfl⟩ := h' s' List.mem_cons_self
    rw [List.flatten_cons, List.flatten_cons] at e
    obtain ⟨e₁, e₂⟩ := frame_append_inj e
    rw [e₁, flatten_inj_of_isFrame (fun x hx => h x (List.mem_cons_of_mem _ hx))
      (fun x hx => h' x (List.mem_cons_of_mem _ hx)) e₂]

/-- A list member is at most as long as the concatenation. -/
theorem length_le_of_mem_flatten {L : List (List ℕ)} {s : List ℕ} (hs : s ∈ L) :
    s.length ≤ L.flatten.length := by
  rw [List.length_flatten]
  exact List.le_sum_of_mem (List.mem_map_of_mem hs)

end Keys

/-! ### The serialization -/

section Ser

open Keys

mutual

/-- **The canonical serialization of an encoded object** (plan, D4): the framed block with tag
`0` and body `[v]` for a vertex `v`, tag `1` and body `cosetKey O (ρ, S)` for a labeling coset,
tag `2` and the concatenated serializations of the entries for a tuple, and tag `3` and the
concatenated serializations of the entries, sorted and without repetitions, for a set. -/
def ser (O : MembershipOracle) {N : ℕ} : HFObj N → List ℕ
  | .vertex v => frame 0 [(v : ℕ)]
  | .coset ρ S => frame 1 (cosetKey O (ρ, S))
  | .tuple l => frame 2 (serList O l).flatten
  | .set l => frame 3 (sortDedup (serList O l)).flatten

/-- The serializations of the entries of a list (mutual with `ser`). -/
def serList (O : MembershipOracle) {N : ℕ} : List (HFObj N) → List (List ℕ)
  | [] => []
  | x :: l => ser O x :: serList O l

end

end Ser

section SerLemmas

open Keys

variable {N : ℕ}

/-- `serList` maps `ser` over the list. -/
theorem serList_eq_map (O : MembershipOracle) (l : List (HFObj N)) :
    serList O l = l.map (ser O) := by
  induction l with
  | nil => rw [serList, List.map_nil]
  | cons x l ih => rw [serList, ih, List.map_cons]

/-- The serialization of a vertex. -/
theorem ser_vertex (O : MembershipOracle) (v : Fin N) :
    ser O (.vertex v) = frame 0 [(v : ℕ)] := by
  rw [ser]

/-- The serialization of a labeling coset: its key. -/
theorem ser_coset (O : MembershipOracle) (ρ : Perm (Fin N)) (S : List (Perm (Fin N))) :
    ser O (.coset ρ S) = frame 1 (cosetKey O (ρ, S)) := by
  rw [ser]

/-- The serialization of a tuple: the serializations of the entries, in order. -/
theorem ser_tuple (O : MembershipOracle) (l : List (HFObj N)) :
    ser O (.tuple l) = frame 2 (l.map (ser O)).flatten := by
  rw [ser, serList_eq_map]

/-- The serialization of a set: the serializations of the entries, sorted and without
repetitions. -/
theorem ser_set (O : MembershipOracle) (l : List (HFObj N)) :
    ser O (.set l) = frame 3 (sortDedup (l.map (ser O))).flatten := by
  rw [ser, serList_eq_map]

/-- Every serialization is a framed block. -/
theorem isFrame_ser (O : MembershipOracle) (X : HFObj N) : IsFrame (ser O X) := by
  cases X with
  | vertex v => exact ⟨_, _, ser_vertex O v⟩
  | coset ρ S => exact ⟨_, _, ser_coset O ρ S⟩
  | tuple l => exact ⟨_, _, ser_tuple O l⟩
  | set l => exact ⟨_, _, ser_set O l⟩

/-- The serializations of the entries of a list are framed blocks. -/
theorem isFrame_of_mem_map_ser (O : MembershipOracle) {l : List (HFObj N)} :
    ∀ s ∈ l.map (ser O), IsFrame s := by
  intro s hs
  obtain ⟨x, -, rfl⟩ := List.mem_map.1 hs
  exact isFrame_ser O x

/-- The sorted serializations of the entries of a list are framed blocks. -/
theorem isFrame_of_mem_sortDedup_map_ser (O : MembershipOracle) {l : List (HFObj N)} :
    ∀ s ∈ sortDedup (l.map (ser O)), IsFrame s :=
  fun s hs => isFrame_of_mem_map_ser O s (mem_sortDedup.1 hs)

/-- Equal serializations of the entries, for lists whose entries satisfy the induction
hypothesis. -/
theorem map_ser_eq_iff (O : MembershipOracle) {l : List (HFObj N)}
    (ih : ∀ x ∈ l, ∀ Y, ser O x = ser O Y ↔ HFObj.IsoBy 1 x Y) (l' : List (HFObj N)) :
    l.map (ser O) = l'.map (ser O) ↔ List.Forall₂ (HFObj.IsoBy 1) l l' := by
  induction l generalizing l' with
  | nil =>
    cases l' with
    | nil => simp
    | cons y l' => simp
  | cons x l ihl =>
    cases l' with
    | nil => simp
    | cons y l' =>
      rw [List.map_cons, List.map_cons, List.cons.injEq, List.forall₂_cons,
        ih x List.mem_cons_self y, ihl (fun z hz => ih z (List.mem_cons_of_mem x hz))]

/-- **Serializations are equal exactly for equal encoded objects.** -/
theorem ser_eq_iff (O : MembershipOracle) (X Y : HFObj N) :
    ser O X = ser O Y ↔ HFObj.IsoBy 1 X Y := by
  induction X using CanonTransporter.hfObj_induction generalizing Y with
  | vertex v =>
    cases Y with
    | vertex w =>
      rw [ser_vertex, ser_vertex, frame_inj, CanonTransporter.isoBy_vertex_iff, Perm.one_apply]
      simp [Fin.ext_iff]
    | coset ρ S =>
      rw [ser_vertex, ser_coset, frame_inj]
      exact ⟨fun h => absurd h.1 (by decide), fun h => by cases h⟩
    | tuple l =>
      rw [ser_vertex, ser_tuple, frame_inj]
      exact ⟨fun h => absurd h.1 (by decide), fun h => by cases h⟩
    | set l =>
      rw [ser_vertex, ser_set, frame_inj]
      exact ⟨fun h => absurd h.1 (by decide), fun h => by cases h⟩
  | coset ρ S =>
    cases Y with
    | coset ρ' S' =>
      rw [ser_coset, ser_coset, frame_inj, cosetKey_eq_iff, CanonTransporter.isoBy_coset_iff,
        Set.ext_iff]
      simp only [true_and, mul_one]
      exact ⟨fun h ℓ => (h ℓ).symm, fun h ℓ => (h ℓ).symm⟩
    | vertex w =>
      rw [ser_coset, ser_vertex, frame_inj]
      exact ⟨fun h => absurd h.1 (by decide), fun h => by cases h⟩
    | tuple l =>
      rw [ser_coset, ser_tuple, frame_inj]
      exact ⟨fun h => absurd h.1 (by decide), fun h => by cases h⟩
    | set l =>
      rw [ser_coset, ser_set, frame_inj]
      exact ⟨fun h => absurd h.1 (by decide), fun h => by cases h⟩
  | tuple l ih =>
    cases Y with
    | tuple l' =>
      rw [ser_tuple, ser_tuple, frame_inj, CanonTransporter.isoBy_tuple_iff, ← map_ser_eq_iff O ih]
      simp only [true_and]
      exact ⟨flatten_inj_of_isFrame (isFrame_of_mem_map_ser O) (isFrame_of_mem_map_ser O),
        fun h => by rw [h]⟩
    | vertex w =>
      rw [ser_tuple, ser_vertex, frame_inj]
      exact ⟨fun h => absurd h.1 (by decide), fun h => by cases h⟩
    | coset ρ S =>
      rw [ser_tuple, ser_coset, frame_inj]
      exact ⟨fun h => absurd h.1 (by decide), fun h => by cases h⟩
    | set l' =>
      rw [ser_tuple, ser_set, frame_inj]
      exact ⟨fun h => absurd h.1 (by decide), fun h => by cases h⟩
  | set l ih =>
    cases Y with
    | set l' =>
      rw [ser_set, ser_set, frame_inj, CanonTransporter.isoBy_set_iff]
      simp only [true_and]
      have hflat : (sortDedup (l.map (ser O))).flatten = (sortDedup (l'.map (ser O))).flatten ↔
          sortDedup (l.map (ser O)) = sortDedup (l'.map (ser O)) :=
        ⟨flatten_inj_of_isFrame (isFrame_of_mem_sortDedup_map_ser O)
          (isFrame_of_mem_sortDedup_map_ser O), fun h => by rw [h]⟩
      rw [hflat, sortDedup_eq_iff]
      constructor
      · intro h
        refine ⟨fun x hx => ?_, fun y hy => ?_⟩
        · obtain ⟨y, hy, e⟩ := List.mem_map.1 ((h (ser O x)).1 (List.mem_map_of_mem hx))
          exact ⟨y, hy, (ih x hx y).1 e.symm⟩
        · obtain ⟨x, hx, e⟩ := List.mem_map.1 ((h (ser O y)).2 (List.mem_map_of_mem hy))
          exact ⟨x, hx, (ih x hx y).1 e⟩
      · rintro ⟨h₁, h₂⟩ s
        simp only [List.mem_map]
        constructor
        · rintro ⟨x, hx, rfl⟩
          obtain ⟨y, hy, hxy⟩ := h₁ x hx
          exact ⟨y, hy, ((ih x hx y).2 hxy).symm⟩
        · rintro ⟨y, hy, rfl⟩
          obtain ⟨x, hx, hxy⟩ := h₂ y hy
          exact ⟨x, hx, (ih x hx y).2 hxy⟩
    | vertex w =>
      rw [ser_set, ser_vertex, frame_inj]
      exact ⟨fun h => absurd h.1 (by decide), fun h => by cases h⟩
    | coset ρ S =>
      rw [ser_set, ser_coset, frame_inj]
      exact ⟨fun h => absurd h.1 (by decide), fun h => by cases h⟩
    | tuple l' =>
      rw [ser_set, ser_tuple, frame_inj]
      exact ⟨fun h => absurd h.1 (by decide), fun h => by cases h⟩

/-- **`SerSpec`** holds for the serialization computed with any membership oracle. -/
theorem serSpec_ser (O : MembershipOracle) : SerSpec (ser O) :=
  fun _ X Y => ser_eq_iff O X Y

/-- The serialization does not depend on the membership oracle. -/
theorem ser_oracle_indep (O O' : MembershipOracle) (X : HFObj N) : ser O X = ser O' X := by
  induction X using CanonTransporter.hfObj_induction with
  | vertex v => rw [ser_vertex, ser_vertex]
  | coset ρ S => rw [ser_coset, ser_coset, cosetKey_oracle_indep O O']
  | tuple l ih => rw [ser_tuple, ser_tuple, List.map_congr_left ih]
  | set l ih => rw [ser_set, ser_set, List.map_congr_left ih]

/-! ### Prefix-freeness and the induced order -/

/-- **Unique decoding**: a serialization followed by a rest determines both. -/
theorem ser_append_inj (O : MembershipOracle) {X Y : HFObj N} {r r' : List ℕ}
    (h : ser O X ++ r = ser O Y ++ r') : ser O X = ser O Y ∧ r = r' := by
  obtain ⟨t, b, hX⟩ := isFrame_ser O X
  obtain ⟨t', b', hY⟩ := isFrame_ser O Y
  rw [hX, hY] at h ⊢
  exact frame_append_inj h

/-- **Prefix-freeness**: a serialization that is a prefix of another is equal to it. -/
theorem ser_eq_of_prefix (O : MembershipOracle) {X Y : HFObj N} (h : ser O X <+: ser O Y) :
    ser O X = ser O Y := by
  obtain ⟨r, hr⟩ := h
  exact (ser_append_inj O (hr.trans (List.append_nil (ser O Y)).symm)).1

/-- A concatenation of serializations determines them. -/
theorem flatten_map_ser_inj (O : MembershipOracle) {l l' : List (HFObj N)}
    (h : (l.map (ser O)).flatten = (l'.map (ser O)).flatten) : l.map (ser O) = l'.map (ser O) :=
  flatten_inj_of_isFrame (isFrame_of_mem_map_ser O) (isFrame_of_mem_map_ser O) h

/-- **The induced order is linear** up to equality of encoded objects. -/
theorem ser_lt_trichotomy (O : MembershipOracle) (X Y : HFObj N) :
    ser O X < ser O Y ∨ HFObj.IsoBy 1 X Y ∨ ser O Y < ser O X := by
  rcases lt_trichotomy (ser O X) (ser O Y) with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl ((ser_eq_iff O X Y).1 h))
  · exact Or.inr (Or.inr h)

/-- **The induced order on labeling cosets is linear** up to equality of the sets of labelings. -/
theorem cosetKey_lt_trichotomy (O : MembershipOracle) (C C' : LCoset N) :
    cosetKey O C < cosetKey O C' ∨ C.carrier = C'.carrier ∨ cosetKey O C' < cosetKey O C := by
  rcases lt_trichotomy (cosetKey O C) (cosetKey O C') with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl ((cosetKey_eq_iff O C C').1 h))
  · exact Or.inr (Or.inr h)

end SerLemmas

/-! ### Removing duplicates by key (plan §7.4, risk 4) -/

section Dedup

open Keys

variable {N : ℕ}

/-- **Labeling cosets without duplicates**: sorted by key, one coset per set of labelings. -/
def dedupCosets (O : MembershipOracle) {N : ℕ} (l : List (LCoset N)) : List (LCoset N) :=
  sortDedupBy (cosetKey O) l

/-- The cosets kept are cosets of the input. -/
theorem mem_of_mem_dedupCosets {O : MembershipOracle} {l : List (LCoset N)} {c : LCoset N}
    (h : c ∈ dedupCosets O l) : c ∈ l :=
  mem_of_mem_sortDedupBy h

/-- Every coset of the input has the set of labelings of a coset kept. -/
theorem exists_mem_dedupCosets (O : MembershipOracle) {l : List (LCoset N)} {c : LCoset N}
    (h : c ∈ l) : ∃ d ∈ dedupCosets O l, d.carrier = c.carrier := by
  obtain ⟨d, hd, e⟩ := exists_mem_sortDedupBy (cosetKey O) h
  exact ⟨d, hd, (cosetKey_eq_iff O d c).1 e⟩

/-- The cosets kept have pairwise distinct sets of labelings. -/
theorem pairwise_carrier_ne_dedupCosets (O : MembershipOracle) (l : List (LCoset N)) :
    (dedupCosets O l).Pairwise fun c d => c.carrier ≠ d.carrier :=
  (pairwise_ne_sortDedupBy (cosetKey O) l).imp fun h e => h ((cosetKey_eq_iff O _ _).2 e)

/-- **Objects without duplicates**: sorted by serialization, one entry per encoded object. -/
def dedupObjs (O : MembershipOracle) {N : ℕ} (l : List (HFObj N)) : List (HFObj N) :=
  sortDedupBy (ser O) l

/-- The entries kept are entries of the input. -/
theorem mem_of_mem_dedupObjs {O : MembershipOracle} {l : List (HFObj N)} {x : HFObj N}
    (h : x ∈ dedupObjs O l) : x ∈ l :=
  mem_of_mem_sortDedupBy h

/-- Every entry of the input encodes the same object as an entry kept. -/
theorem exists_mem_dedupObjs (O : MembershipOracle) {l : List (HFObj N)} {x : HFObj N}
    (h : x ∈ l) : ∃ y ∈ dedupObjs O l, HFObj.IsoBy 1 x y := by
  obtain ⟨y, hy, e⟩ := exists_mem_sortDedupBy (ser O) h
  exact ⟨y, hy, (ser_eq_iff O x y).1 e.symm⟩

/-- The entries kept encode pairwise distinct objects. -/
theorem pairwise_not_isoBy_dedupObjs (O : MembershipOracle) (l : List (HFObj N)) :
    (dedupObjs O l).Pairwise fun x y => ¬HFObj.IsoBy 1 x y :=
  (pairwise_ne_sortDedupBy (ser O) l).imp fun h e => h ((ser_eq_iff O _ _).2 e)

/-- Removing duplicate entries does not change the encoded set. -/
theorem isoBy_set_dedupObjs (O : MembershipOracle) (l : List (HFObj N)) :
    HFObj.IsoBy 1 (.set l) (.set (dedupObjs O l)) := by
  rw [CanonTransporter.isoBy_set_iff]
  exact ⟨fun x hx => exists_mem_dedupObjs O hx,
    fun y hy => ⟨y, mem_of_mem_dedupObjs hy, HFObj.isoBy_one y⟩⟩

end Dedup

/-! ### Sizes -/

namespace Keys

variable {N : ℕ}

mutual

/-- The tree size of an encoded object: `1` for a vertex, the number of generators plus `2` for a
labeling coset, and `1` plus the sizes of the entries for a tuple or a set (the recursion of
`WordRAM.hfObjSize`). -/
def objSize : HFObj N → ℕ
  | .vertex _ => 1
  | .coset _ S => S.length + 2
  | .tuple l => objListSize l + 1
  | .set l => objListSize l + 1

/-- The total tree size of a list of encoded objects (mutual with `objSize`). -/
def objListSize : List (HFObj N) → ℕ
  | [] => 0
  | X :: l => objSize X + objListSize l

end

/-- The size of a list is the sum of the sizes of its entries. -/
theorem objListSize_eq_sum (l : List (HFObj N)) : objListSize l = (l.map objSize).sum := by
  induction l with
  | nil => rw [objListSize, List.map_nil, List.sum_nil]
  | cons X l ih => rw [objListSize, ih, List.map_cons, List.sum_cons]

/-- Every object has size at least `1`. -/
theorem one_le_objSize (X : HFObj N) : 1 ≤ objSize X := by
  cases X <;> simp [objSize]

/-- Relabeling preserves the tree size. -/
theorem objSize_relabelObj (φ : Perm (Fin N)) (X : HFObj N) :
    objSize (CanonTransporter.relabelObj φ X) = objSize X := by
  induction X using CanonTransporter.hfObj_induction with
  | vertex v => rw [CanonTransporter.relabelObj, objSize, objSize]
  | coset ρ S => rw [CanonTransporter.relabelObj, objSize, objSize, List.length_map]
  | tuple l ih =>
    rw [CanonTransporter.relabelObj, CanonTransporter.relabelList_eq_map, objSize, objSize,
      objListSize_eq_sum, objListSize_eq_sum, List.map_map]
    congr 2
    exact List.map_congr_left ih
  | set l ih =>
    rw [CanonTransporter.relabelObj, CanonTransporter.relabelList_eq_map, objSize, objSize,
      objListSize_eq_sum, objListSize_eq_sum, List.map_map]
    congr 2
    exact List.map_congr_left ih

end Keys

section SerSizes

open Keys

variable {N : ℕ}

/-- The length bound for any factor `c ≥ N³ + N + 3`. -/
theorem length_ser_le_mul (O : MembershipOracle) {c : ℕ} (hc : N * N * N + N + 3 ≤ c)
    (X : HFObj N) : (ser O X).length ≤ c * objSize X := by
  induction X using CanonTransporter.hfObj_induction with
  | vertex v =>
    rw [ser_vertex, length_frame, objSize]
    simp only [List.length_singleton, Nat.mul_one]
    omega
  | coset ρ S =>
    rw [ser_coset, length_frame, objSize]
    have h := length_cosetKey_le O (ρ, S)
    have h2 : c ≤ c * (S.length + 2) := Nat.le_mul_of_pos_right c (by omega)
    omega
  | tuple l ih =>
    rw [ser_tuple, length_frame, objSize, objListSize_eq_sum, List.length_flatten, List.map_map]
    have h1 : (l.map (List.length ∘ ser O)).sum ≤ (l.map fun x => c * objSize x).sum :=
      List.sum_le_sum fun x hx => ih x hx
    rw [List.sum_map_mul_left] at h1
    rw [Nat.mul_add, Nat.mul_one]
    generalize (l.map (List.length ∘ ser O)).sum = A at h1 ⊢
    generalize c * (l.map objSize).sum = B at h1 ⊢
    omega
  | set l ih =>
    rw [ser_set, length_frame, objSize, objListSize_eq_sum, List.length_flatten]
    have h0 := sum_length_sortDedup_le (l.map (ser O))
    rw [List.map_map] at h0
    have h1 : (l.map (List.length ∘ ser O)).sum ≤ (l.map fun x => c * objSize x).sum :=
      List.sum_le_sum fun x hx => ih x hx
    rw [List.sum_map_mul_left] at h1
    rw [Nat.mul_add, Nat.mul_one]
    generalize ((sortDedup (l.map (ser O))).map List.length).sum = A₀ at h0 ⊢
    generalize (l.map (List.length ∘ ser O)).sum = A at h0 h1 ⊢
    generalize c * (l.map objSize).sum = B at h1 ⊢
    omega

/-- **Size of a serialization**: at most `(N³ + N + 3) · objSize X` entries, independently of the
numbers of generators of the labeling cosets. -/
theorem length_ser_le (O : MembershipOracle) (X : HFObj N) :
    (ser O X).length ≤ (N * N * N + N + 3) * objSize X :=
  length_ser_le_mul O le_rfl X

/-- **Entries of a serialization**: tags, labels, lengths and generator counts, all at most
`|ser O X| + N² + 3`. -/
theorem ser_entry_le (O : MembershipOracle) (X : HFObj N) :
    ∀ a ∈ ser O X, a ≤ (ser O X).length + N * N + 3 := by
  induction X using CanonTransporter.hfObj_induction with
  | vertex v =>
    intro a ha
    rw [ser_vertex] at ha ⊢
    simp only [frame, List.mem_cons, List.length_singleton, List.not_mem_nil, or_false] at ha
    have hv : (v : ℕ) ≤ N * N := by
      have := v.2
      rcases Nat.eq_zero_or_pos N with h0 | hpos
      · omega
      · exact le_trans this.le (Nat.le_mul_of_pos_left N hpos)
    rcases ha with rfl | rfl | rfl <;> omega
  | coset ρ S =>
    intro a ha
    rw [ser_coset] at ha ⊢
    rw [length_frame]
    simp only [frame, List.mem_cons] at ha
    rcases ha with rfl | rfl | ha
    · omega
    · omega
    · have := cosetKey_entry_le O (ρ, S) ha
      omega
  | tuple l ih =>
    intro a ha
    rw [ser_tuple] at ha ⊢
    rw [length_frame]
    simp only [frame, List.mem_cons] at ha
    rcases ha with rfl | rfl | ha
    · omega
    · omega
    · obtain ⟨s, hs, has⟩ := List.mem_flatten.1 ha
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hs
      have h1 := ih x hx a has
      have h2 := length_le_of_mem_flatten hs
      omega
  | set l ih =>
    intro a ha
    rw [ser_set] at ha ⊢
    rw [length_frame]
    simp only [frame, List.mem_cons] at ha
    rcases ha with rfl | rfl | ha
    · omega
    · omega
    · obtain ⟨s, hs, has⟩ := List.mem_flatten.1 ha
      have h2 := length_le_of_mem_flatten hs
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (mem_sortDedup.1 hs)
      have h1 := ih x hx a has
      omega

end SerSizes

end ShortestVectorLIP.Algorithm.SW19
