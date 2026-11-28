import SingleExponentialLIP.WordRAM.Machine.Step5Triples
import SingleExponentialLIP.WordRAM.Shell.Glue

/-!
# Step 5 of `Shell_D`: the tuple phase on the word RAM (Level F, tuples and decoding)

Step 5 of the finite comparison `Shell_D(X, X')` of *Lattice Isomorphism in Single-Exponential
Time via the Geometry of Shortest Vectors* (§3.3, "Spanning stars", in the proof of Proposition 2)
visits, after the level comparisons, every ordered tuple `w` of distinct eligible target pivots
(`injTuplesF k Z'`, `Algorithm/Step5F.lean`) in order. At Level F the coroutine `step5Co`
(`Algorithm/Step5Co.lean`) stores the remaining tuples in its state `star … rest`. This file gives
the Level-F facts that let the word RAM enumerate the tuples without storing them:

* **Canonical indices** `canonF Z` (the first index of each entry of `Z`): `Z` is the image of
  `canonF Z` under `fun j => Z.getD j 0`, which is injective on the entries of `canonF Z`
  (`map_canonF`, `injOn_canonF`); hence the tuples of `Z` are the images of the tuples of the
  natural numbers `canonF Z` (`injTuplesF_map`, `step5CoCandidates_eq`), on which `List.erase` is a
  word comparison.
* **Counting and decoding**: `injTuplesF k L` has `|L|.descFactorial k` elements
  (`length_injTuplesF`), and its entry `t` is `decodeF k L t` (`getElem?_injTuplesF`): the first
  element is `L[t / D]` with `D = (|L| - 1).descFactorial (k - 1)`, the rest the entry `t % D` of the
  tuples of `L.erase L[t / D]` (`getElem?_flatMap_uniform`).

The file also gives the small programs of the tuple phase on the word RAM, each with its exact
contract (`exec`, `exec_rename`):

* `EraseW` (`List.erase` on a word array), `CanonW` (the canonical indices `canonF Z` of a list of
  vectors), `RadixW` (the radices `radF N k m`, `m ≤ k`, of the tuple indices), `DecodeW` (the
  tuple of index `t`, `decodeF k L t`);
* `StarsW` (the stars `starF G X ρ s z` of a list of pivots, and their concatenation), and
  `PivRecsW` (the records `S ++ markRecordsF 1 zs` of the point filter of Eq. (12)).

No numbered statement of the paper is proved here; the definitions of Level F are unchanged.
-/

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword

namespace Step5TuplesW

open Algorithm

variable {n n' : ℕ}

/-! ### Tuples of the image of a list -/

section TuplesF

/-- `List.erase` commutes with a map that is injective on the list and the erased element. -/
theorem map_erase_of_injOn {α β : Type*} [DecidableEq α] [DecidableEq β] (g : α → β) :
    ∀ (L : List α) (a : α), (∀ x ∈ L, g x = g a → x = a) →
      (L.map g).erase (g a) = (L.erase a).map g
  | [], _, _ => rfl
  | x :: L, a, h => by
    by_cases hxa : x = a
    · subst hxa
      rw [List.map_cons, List.erase_cons_head, List.erase_cons_head]
    · have hg : g x ≠ g a := fun e => hxa (h x List.mem_cons_self e)
      rw [List.map_cons, List.erase_cons_tail (by simpa using hg),
        List.erase_cons_tail (by simpa using hxa), List.map_cons,
        map_erase_of_injOn g L a fun y hy => h y (List.mem_cons_of_mem _ hy)]

/-- **The tuples of an image**: for `g` injective on the entries of `L`, the ordered `k`-tuples of
distinct entries of `L.map g` are the images of those of `L`, in the same order. -/
theorem injTuplesF_map {α β : Type*} [DecidableEq α] [DecidableEq β] (g : α → β) :
    ∀ (k : ℕ) (L : List α), (∀ x ∈ L, ∀ y ∈ L, g x = g y → x = y) →
      injTuplesF k (L.map g) = (injTuplesF k L).map (List.map g)
  | 0, L, _ => by simp [injTuplesF]
  | k + 1, L, h => by
    rw [injTuplesF, injTuplesF, List.flatMap_map, List.map_flatMap]
    refine List.flatMap_congr fun a ha => ?_
    have hsub : ∀ x ∈ L.erase a, x ∈ L := fun x hx => List.mem_of_mem_erase hx
    rw [map_erase_of_injOn g L a fun x hx e => h x hx a ha e,
      injTuplesF_map g k (L.erase a) fun x hx y hy e => h x (hsub x hx) y (hsub y hy) e,
      List.map_map, List.map_map]
    rfl

/-- The number of ordered `k`-tuples of distinct entries of `L` is `|L|.descFactorial k`. -/
theorem length_injTuplesF {α : Type*} [DecidableEq α] :
    ∀ (k : ℕ) (L : List α), (injTuplesF k L).length = L.length.descFactorial k
  | 0, L => by simp [injTuplesF]
  | k + 1, L => by
    rw [injTuplesF, List.length_flatMap]
    have hc : ∀ a ∈ L, (fun a => ((injTuplesF k (L.erase a)).map (a :: ·)).length) a =
        (fun _ => (L.length - 1).descFactorial k) a := by
      intro a ha
      simp only [List.length_map]
      rw [length_injTuplesF k, List.length_erase_of_mem ha]
    rw [List.map_congr_left hc, List.map_const', List.sum_replicate, smul_eq_mul]
    rcases L.length with _ | m
    · simp
    · rw [Nat.succ_descFactorial_succ, Nat.add_sub_cancel]

/-- Every tuple of `injTuplesF k L` has `k` entries, all entries of `L`. -/
theorem mem_injTuplesF_spec {α : Type*} [DecidableEq α] :
    ∀ {k : ℕ} {L : List α} {t : List α}, t ∈ injTuplesF k L → t.length = k ∧ ∀ x ∈ t, x ∈ L
  | 0, L, t, h => by
    simp only [injTuplesF, List.mem_singleton] at h
    subst h
    exact ⟨rfl, fun x hx => absurd hx List.not_mem_nil⟩
  | k + 1, L, t, h => by
    simp only [injTuplesF, List.mem_flatMap, List.mem_map] at h
    obtain ⟨a, ha, t', ht', rfl⟩ := h
    obtain ⟨hl, hs⟩ := mem_injTuplesF_spec ht'
    refine ⟨by rw [List.length_cons, hl], fun x hx => ?_⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ha
    · exact List.mem_of_mem_erase (hs x hx)

/-- **Indexing a concatenation of blocks of equal length** `D > 0`: the entry `t` is the entry
`t % D` of the block of `L[t / D]`. -/
theorem getElem?_flatMap_uniform {α β : Type*} (f : α → List β) {D : ℕ} (hD0 : 0 < D) :
    ∀ (L : List α), (∀ a ∈ L, (f a).length = D) → ∀ t : ℕ,
      (L.flatMap f)[t]? = L[t / D]?.bind fun a => (f a)[t % D]?
  | [], _, t => by simp
  | a :: L, hD, t => by
    rw [List.flatMap_cons]
    have ha := hD a List.mem_cons_self
    by_cases htD : t < D
    · rw [List.getElem?_append_left (by rw [ha]; exact htD), Nat.div_eq_of_lt htD,
        Nat.mod_eq_of_lt htD]
      simp
    · obtain ⟨t', rfl⟩ : ∃ t', t = t' + D := ⟨t - D, by omega⟩
      rw [List.getElem?_append_right (by rw [ha]; omega), ha, Nat.add_sub_cancel,
        Nat.add_div_right _ hD0, Nat.add_mod_right, List.getElem?_cons_succ]
      exact getElem?_flatMap_uniform f hD0 L (fun b hb => hD b (List.mem_cons_of_mem _ hb)) t'

/-- **Decoding the index of a tuple**: the entry `t` of `injTuplesF k L` (for `L` of natural
numbers), built digit by digit: the first entry is `L[t / D]` with `D = (|L| - 1).descFactorial
(k - 1)` (the number of tuples per first entry), the rest the entry `t % D` of the tuples of
`L.erase L[t / D]`. -/
def decodeF : ℕ → List ℕ → ℕ → List ℕ
  | 0, _, _ => []
  | k + 1, L, t =>
    L.getD (t / (L.length - 1).descFactorial k) 0 ::
      decodeF k (L.erase (L.getD (t / (L.length - 1).descFactorial k) 0))
        (t % (L.length - 1).descFactorial k)

/-- **The entry `t` of the tuples is `decodeF k L t`.** -/
theorem getElem?_injTuplesF :
    ∀ (k : ℕ) (L : List ℕ) (t : ℕ), t < (injTuplesF k L).length →
      (injTuplesF k L)[t]? = some (decodeF k L t)
  | 0, L, t, ht => by
    simp only [injTuplesF, List.length_singleton, Nat.lt_one_iff] at ht
    subst ht
    simp [injTuplesF, decodeF]
  | k + 1, L, t, ht => by
    rw [length_injTuplesF] at ht
    have hkL : k + 1 ≤ L.length := by
      by_contra hc
      rw [Nat.descFactorial_eq_zero_iff_lt.2 (by omega)] at ht
      omega
    have hD0 : 0 < (L.length - 1).descFactorial k := Nat.descFactorial_pos.2 (by omega)
    have hLD : L.length.descFactorial (k + 1) = L.length * (L.length - 1).descFactorial k := by
      obtain ⟨m, hm⟩ : ∃ m, L.length = m + 1 := ⟨L.length - 1, by omega⟩
      rw [hm, Nat.succ_descFactorial_succ, Nat.add_sub_cancel]
    have hq : t / (L.length - 1).descFactorial k < L.length := by
      rw [hLD] at ht
      exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact ht)
    rw [injTuplesF, getElem?_flatMap_uniform _ hD0 L (fun a ha => by
        rw [List.length_map, length_injTuplesF, List.length_erase_of_mem ha]),
      List.getElem?_eq_getElem hq, Option.bind_some, List.getElem?_map,
      getElem?_injTuplesF k _ _ (by
        rw [length_injTuplesF, List.length_erase_of_mem (List.getElem_mem hq)]
        exact Nat.mod_lt _ hD0)]
    simp only [Option.map_some, decodeF, List.getD_eq_getElem _ _ hq]

end TuplesF

/-! ### Canonical indices -/

section Canon

variable {α : Type*} [DecidableEq α]

/-- **The canonical indices** of a list: for each entry, the index of its first occurrence. -/
def canonF (Z : List α) : List ℕ := Z.map fun v => Z.idxOf v

/-- The first occurrence of `v`, characterized: an index `c` with `Z[c] = v` and no earlier
occurrence. -/
theorem idxOf_eq_of_first :
    ∀ {Z : List α} {v : α} {c : ℕ} (hc : c < Z.length), Z[c] = v → (∀ i (hi : i < c),
      Z[i]'(by omega) ≠ v) → Z.idxOf v = c
  | [], _, _, hc, _, _ => absurd hc (by simp)
  | x :: Z, v, c, hc, he, hne => by
    rw [List.idxOf_cons]
    rcases c with _ | c
    · simp only [List.getElem_cons_zero] at he
      simp [he]
    · have hx : ¬(x == v) = true := by
        have := hne 0 (Nat.succ_pos c)
        simpa using this
      rw [ite_eq_right hx]
      have hc' : c < Z.length := by simp at hc; omega
      congr 1
      exact idxOf_eq_of_first hc' (by simpa using he) fun i hi => by
        simpa using hne (i + 1) (by omega)

/-- The canonical indices are indices of the list. -/
theorem lt_of_mem_canonF {Z : List α} {c : ℕ} (hc : c ∈ canonF Z) : c < Z.length := by
  obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hc
  exact List.idxOf_lt_length_of_mem hv

/-- The entry of `Z` at a canonical index. -/
theorem getD_idxOf [Inhabited α] {Z : List α} {v : α} (hv : v ∈ Z) (d : α) :
    Z.getD (Z.idxOf v) d = v := by
  rw [List.getD_eq_getElem _ _ (List.idxOf_lt_length_of_mem hv)]
  exact List.getElem_idxOf _

/-- **`Z` is the image of its canonical indices.** -/
theorem map_canonF [Inhabited α] (Z : List α) (d : α) : (canonF Z).map (fun i => Z.getD i d) = Z := by
  rw [canonF, List.map_map]
  conv_rhs => rw [← List.map_id Z]
  exact List.map_congr_left fun v hv => getD_idxOf hv d

/-- **The canonical indices are injective under the entries**: two canonical indices with the
same entry are equal. -/
theorem injOn_canonF [Inhabited α] (Z : List α) (d : α) :
    ∀ x ∈ canonF Z, ∀ y ∈ canonF Z, Z.getD x d = Z.getD y d → x = y := by
  intro x hx y hy e
  obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hx
  obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hy
  rw [getD_idxOf hu, getD_idxOf hv] at e
  rw [e]

/-- The canonical index of the entry `j`. -/
theorem getD_canonF {Z : List α} {j : ℕ} (hj : j < Z.length) :
    (canonF Z).getD j 0 = Z.idxOf Z[j] := by
  rw [canonF, List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map]

/-- The number of canonical indices. -/
@[simp]
theorem length_canonF (Z : List α) : (canonF Z).length = Z.length := List.length_map _

/-- **The tuples of a list through its canonical indices.** -/
theorem injTuplesF_eq_canonF [Inhabited α] (k : ℕ) (Z : List α) (d : α) :
    injTuplesF k Z = (injTuplesF k (canonF Z)).map (List.map fun i => Z.getD i d) := by
  conv_lhs => rw [← map_canonF Z d]
  exact injTuplesF_map _ k _ (injOn_canonF Z d)

end Canon

/-! ### The candidate tuples of a frame -/

section Candidates

/- The eligible target pivots `Z'` of a frame: `Step5TriplesW.tgtF`, exported here as an alias,
so that `Step5TuplesW.tgtF` and `Step5TriplesW.tgtF` are one constant (one atom for `omega`). -/
export Step5TriplesW (tgtF)

/-- The canonical indices of the eligible target pivots. -/
abbrev clF (G' : Matrix (Fin n') (Fin n') ℚ) (fr : Step5CoFrame n n') : List ℕ :=
  canonF (tgtF G' fr)

/-- The tuples of canonical indices of a frame: `injTuplesF k (clF G' fr)` for `k = |zs|`. -/
abbrev jsF (G' : Matrix (Fin n') (Fin n') ℚ) (fr : Step5CoFrame n n') : List (List ℕ) :=
  injTuplesF fr.zs.length (clF G' fr)

/-- The target pivot of a canonical index. -/
abbrev tgtAt (G' : Matrix (Fin n') (Fin n') ℚ) (fr : Step5CoFrame n n') (j : ℕ) : Vec n' :=
  (tgtF G' fr).getD j 0

/-- The tuple of target pivots of a tuple of canonical indices. -/
abbrev wsOf (G' : Matrix (Fin n') (Fin n') ℚ) (fr : Step5CoFrame n n') (js : List ℕ) :
    List (Vec n') :=
  js.map (tgtAt G' fr)

/-- **The candidate tuples of a frame** are the images of the tuples of canonical indices. -/
theorem step5CoCandidates_eq (G' : Matrix (Fin n') (Fin n') ℚ) (fr : Step5CoFrame n n') :
    step5CoCandidates G' fr = (jsF G' fr).map (wsOf G' fr) :=
  injTuplesF_eq_canonF _ _ 0

/-- The number of candidate tuples: `|Z'|.descFactorial |zs|`. -/
theorem length_jsF (G' : Matrix (Fin n') (Fin n') ℚ) (fr : Step5CoFrame n n') :
    (jsF G' fr).length = (tgtF G' fr).length.descFactorial fr.zs.length := by
  rw [length_injTuplesF, length_canonF]

/-- The candidate tuples from the index `t` on: the tuple `t`, then those after it. -/
theorem drop_jsF_eq (G' : Matrix (Fin n') (Fin n') ℚ) (fr : Step5CoFrame n n') {t : ℕ}
    (ht : t < (jsF G' fr).length) :
    ((jsF G' fr).drop t).map (wsOf G' fr) =
      wsOf G' fr (decodeF fr.zs.length (clF G' fr) t) ::
        ((jsF G' fr).drop (t + 1)).map (wsOf G' fr) := by
  rw [List.drop_eq_getElem_cons ht, List.map_cons]
  have h := getElem?_injTuplesF fr.zs.length (clF G' fr) t ht
  rw [List.getElem?_eq_getElem ht, Option.some.injEq] at h
  rw [h]

/-- The candidate tuples from `|jsF|` on: none. -/
theorem drop_jsF_length (G' : Matrix (Fin n') (Fin n') ℚ) (fr : Step5CoFrame n n') :
    ((jsF G' fr).drop (jsF G' fr).length).map (wsOf G' fr) = [] := by
  rw [List.drop_length, List.map_nil]

/-- The decoded tuple `t` is a tuple of the frame: `k` canonical indices. -/
theorem decodeF_mem (G' : Matrix (Fin n') (Fin n') ℚ) (fr : Step5CoFrame n n') {t : ℕ}
    (ht : t < (jsF G' fr).length) :
    decodeF fr.zs.length (clF G' fr) t ∈ jsF G' fr := by
  have h := getElem?_injTuplesF fr.zs.length (clF G' fr) t ht
  rw [List.getElem?_eq_getElem ht, Option.some.injEq] at h
  rw [← h]
  exact List.getElem_mem ht

/-- The decoded tuple `t` has `k = |zs|` entries, each an index of `Z'`. -/
theorem decodeF_spec (G' : Matrix (Fin n') (Fin n') ℚ) (fr : Step5CoFrame n n') {t : ℕ}
    (ht : t < (jsF G' fr).length) :
    (decodeF fr.zs.length (clF G' fr) t).length = fr.zs.length ∧
      ∀ j ∈ decodeF fr.zs.length (clF G' fr) t, j < (tgtF G' fr).length := by
  obtain ⟨hl, hs⟩ := mem_injTuplesF_spec (decodeF_mem G' fr ht)
  exact ⟨hl, fun j hj => lt_of_mem_canonF (hs j hj)⟩

end Candidates

/-! ### Erasing the first occurrence of a word: `EraseW` -/

namespace EraseW

/-- Input: the word array `L` (`WordsAt`; preserved). -/
abbrev pl : Fin 13 := 0
/-- Input: the length `|L|` (preserved). -/
abbrev len : Fin 13 := 1
/-- Input: the word `a` to erase (preserved). -/
abbrev a : Fin 13 := 2
/-- The frontier. -/
abbrev frontier : Fin 13 := 3
/-- Output: the address of `L.erase a`, the initial frontier. -/
abbrev res : Fin 13 := 4
/-- Constant one. -/
abbrev one : Fin 13 := 5
/-- The index into `L`. -/
abbrev i : Fin 13 := 6
/-- `1` once `a` was met. -/
abbrev fnd : Fin 13 := 7
/-- The entry `L[i]`. -/
abbrev e : Fin 13 := 8
/-- Scratch address. -/
abbrev s : Fin 13 := 9
/-- Output: the number of words written, `|L.erase a|`. -/
abbrev o : Fin 13 := 10
/-- Scratch. -/
abbrev t : Fin 13 := 11
/-- Constant zero. -/
abbrev zero : Fin 13 := 12

/-- One entry: skip the first occurrence of `a`, copy every other entry. -/
def body : Code .standard 13 := ram[
  s ← pl + i; e ← *s;
  if e = a then [ if fnd = zero then [ fnd ← one ] else [ s ← res + o; *s ← e; o ← o + one ] ]
  else [ s ← res + o; *s ← e; o ← o + one ];
  i ← i + one ]

/-- **`L.erase a` at the frontier**: the entries of `L` in order, without the first occurrence of
`a`. -/
def program : Code .standard 13 := ram[
  one ← #1; zero ← #0; res ← frontier; i ← #0; fnd ← #0; o ← #0;
  while i < len do [ ⟪body⟫ ];
  frontier ← res + o ]

/-- The instruction bound for a list of length `l`. -/
def time (l : ℕ) : ℕ := l * 14 + 10

/-- The invariant after the entries `L[0], …, L[I - 1]`. -/
def Inv (x₀ : Data 13) (L : List ℕ) (A f I : ℕ) (y : Data 13) : Prop :=
  (∀ q : Fin 13, q ≠ s → q ≠ e → q ≠ fnd → q ≠ o → q ≠ i → y.regs q = x₀.regs q) ∧
    y.regs o = ((L.take I).erase A).length ∧
    y.regs fnd = (if A ∈ L.take I then 1 else 0) ∧
    WordsAt y.mem f ((L.take I).erase A) (f + L.length) ∧
    (∀ c, ¬(f ≤ c ∧ c < f + L.length) → y.mem c = x₀.mem c)

/-- One more entry of the erasure (Level F). -/
theorem erase_take_succ {L : List ℕ} {A I : ℕ} (hI : I < L.length) :
    (L.take (I + 1)).erase A =
      if A ∈ L.take I then (L.take I).erase A ++ [L[I]]
      else if L[I] = A then L.take I else L.take I ++ [L[I]] := by
  rw [List.take_succ_eq_append_getElem hI]
  by_cases hA : A ∈ L.take I
  · rw [ite_eq_left hA, List.erase_append_left _ hA]
  · rw [ite_eq_right hA, List.erase_append_right _ hA]
    by_cases hE : L[I] = A
    · rw [ite_eq_left hE, hE, List.erase_cons_head, List.append_nil]
    · rw [ite_eq_right hE, List.erase_cons_tail (by simpa using hE), List.erase_nil]

set_option maxHeartbeats 1600000 in
/-- **One entry of `EraseW`.** -/
theorem body_exec {w : ℕ} (x₀ : Data 13) {L : List ℕ} {P A f : ℕ} (hpl : x₀.regs pl = P)
    (ha : x₀.regs a = A) (hres : x₀.regs res = f) (hone : x₀.regs one = 1)
    (hzero : x₀.regs zero = 0) (hL : WordsAt x₀.mem P L f) (hfit : Fits w (f + L.length))
    (y : Data 13) (hy : Inv x₀ L A f (y.regs i) y) (hlt : y.regs i < L.length) :
    ∃ z, ExecWithin w body y z 12 ∧ Inv x₀ L A f (y.regs i + 1) z ∧
      z.regs i = y.regs i + 1 := by
  obtain ⟨I, hI⟩ : ∃ I, y.regs i = I := ⟨_, rfl⟩
  rw [hI] at hy hlt ⊢
  obtain ⟨hregs, ho, hfnd, hW, hrest⟩ := hy
  have r_pl : y.regs pl = P := by
    rw [hregs pl (by decide) (by decide) (by decide) (by decide) (by decide), hpl]
  have r_a : y.regs a = A := by
    rw [hregs a (by decide) (by decide) (by decide) (by decide) (by decide), ha]
  have r_res : y.regs res = f := by
    rw [hregs res (by decide) (by decide) (by decide) (by decide) (by decide), hres]
  have r_one : y.regs one = 1 := by
    rw [hregs one (by decide) (by decide) (by decide) (by decide) (by decide), hone]
  have r_zero : y.regs zero = 0 := by
    rw [hregs zero (by decide) (by decide) (by decide) (by decide) (by decide), hzero]
  have hPf : P + L.length ≤ f := hL.1
  have hE : y.mem (P + I) = L[I] := by
    rw [hrest _ (by omega), hL.2 I hlt, List.getD_eq_getElem _ _ hlt]
  obtain ⟨O, hO⟩ : ∃ O, ((L.take I).erase A).length = O := ⟨_, rfl⟩
  rw [hO] at ho
  have hOI : O ≤ I := by
    rw [← hO]
    exact List.length_erase_le.trans (by simp)
  have fP : Fits w (P + I) := hfit.of_le (by omega)
  have fI : Fits w (I + 1) := hfit.of_le (by omega)
  have fO : Fits w (f + O) := hfit.of_le (by omega)
  have fO1 : Fits w (O + 1) := hfit.of_le (by omega)
  have hstep := erase_take_succ (A := A) hlt
  -- writing `L[I]` at `f + O`
  have hwrite : ∀ m : ℕ → ℕ, (∀ c, c ≠ f + O → m c = y.mem c) →
      m (f + O) = L[I] → WordsAt m f ((L.take I).erase A ++ [L[I]]) (f + L.length) := by
    intro m hm hmO
    refine WordsAt.append ⟨by rw [hO]; omega, fun c hc => ?_⟩ ⟨?_, fun c hc => ?_⟩
    · rw [hO] at hc
      rw [hm (f + c) (by omega), hW.2 c (by rw [hO]; exact hc)]
    · simp only [List.length_singleton, hO]; omega
    · simp only [List.length_singleton, Nat.lt_one_iff] at hc
      subst hc
      rw [hO, Nat.add_zero, hmO]
      rfl
  unfold body
  by_cases hEA : L[I] = A
  · by_cases hF : A ∈ L.take I
    · have hf1 : y.regs fnd = 1 := by rw [hfnd, ite_eq_left hF]
      wram_exec [r_pl, hI, hE, r_a, hEA, hf1, r_zero, r_res, ho, r_one]
      refine ⟨⟨fun q h₁ h₂ h₃ h₄ h₅ => by wram_simp; exact hregs q h₁ h₂ h₃ h₄ h₅, ?_, ?_, ?_,
        fun c hc => ?_⟩, by wram_simp⟩
      · wram_simp; rw [hstep, ite_eq_left hF, List.length_append, hO]; rfl
      · wram_simp
        rw [ite_eq_left (by
          rw [List.take_succ_eq_append_getElem hlt]; exact List.mem_append_left _ hF)]
        exact hf1
      · wram_simp
        rw [hstep, ite_eq_left hF]
        exact hwrite _ (fun c hc => by rw [Function.update_of_ne hc]) (by
          rw [Function.update_self, hEA])
      · have hc' : c ≠ f + O := by omega
        wram_simp
        exact hrest c hc
    · have hf0 : y.regs fnd = 0 := by rw [hfnd, ite_eq_right hF]
      wram_exec [r_pl, hI, hE, r_a, hEA, hf0, r_zero, r_one]
      refine ⟨⟨fun q h₁ h₂ h₃ h₄ h₅ => by wram_simp; exact hregs q h₁ h₂ h₃ h₄ h₅, ?_, ?_, ?_,
        fun c hc => ?_⟩, by wram_simp⟩
      · wram_simp; rw [hstep, ite_eq_right hF, ite_eq_left hEA, ho, ← hO, List.erase_of_not_mem hF]
      · wram_simp
        rw [ite_eq_left (List.mem_take_iff_getElem.2 ⟨I, by simp; omega, hEA⟩)]
      · wram_simp
        rw [hstep, ite_eq_right hF, ite_eq_left hEA]
        rw [List.erase_of_not_mem hF] at hW
        exact hW
      · wram_simp
        exact hrest c hc
  · have hnew : (L.take (I + 1)).erase A = (L.take I).erase A ++ [L[I]] := by
      rw [hstep]
      by_cases hF : A ∈ L.take I
      · rw [ite_eq_left hF]
      · rw [ite_eq_right hF, ite_eq_right hEA, List.erase_of_not_mem hF]
    have hmem : A ∈ L.take (I + 1) ↔ A ∈ L.take I := by
      rw [List.take_succ_eq_append_getElem hlt, List.mem_append, List.mem_singleton]
      exact ⟨fun h => h.resolve_right fun e => hEA e.symm, Or.inl⟩
    wram_exec [r_pl, hI, hE, r_a, hEA, r_res, ho, r_one]
    refine ⟨⟨fun q h₁ h₂ h₃ h₄ h₅ => by wram_simp; exact hregs q h₁ h₂ h₃ h₄ h₅, ?_, ?_, ?_,
      fun c hc => ?_⟩, by wram_simp⟩
    · wram_simp; rw [hnew, List.length_append, hO]; rfl
    · wram_simp
      rw [hfnd]
      by_cases hF : A ∈ L.take I
      · rw [ite_eq_left hF, ite_eq_left (hmem.2 hF)]
      · rw [ite_eq_right hF, ite_eq_right fun h => hF (hmem.1 h)]
    · wram_simp
      rw [hnew]
      exact hwrite _ (fun c hc => by rw [Function.update_of_ne hc]) (by
        rw [Function.update_self])
    · have hc' : c ≠ f + O := by omega
      wram_simp
      exact hrest c hc

set_option maxHeartbeats 1600000 in
/-- **Erasing the first occurrence of a word on the word RAM.** For a word array `L` at `pl`
(`WordsAt`) below the frontier `f`, with `|L|` in `len` and a word `A` in `a`, the program writes
`L.erase A` at `f`, leaves `f` in `res`, `|L.erase A|` in `o` and the frontier at
`f + |L.erase A|`, within `time |L|` instructions. Memory below `f` and the inputs are unchanged. -/
theorem exec {w : ℕ} (x : Data 13) {L : List ℕ} {A f : ℕ} (hf : x.regs frontier = f)
    (hlen : x.regs len = L.length) (ha : x.regs a = A) (hL : WordsAt x.mem (x.regs pl) L f)
    (hfit : Fits w (f + L.length + 1)) :
    ∃ y, ExecWithin w program x y (time L.length) ∧ y.regs res = f ∧
      y.regs frontier = f + (L.erase A).length ∧ y.regs o = (L.erase A).length ∧
      WordsAt y.mem f (L.erase A) (f + (L.erase A).length) ∧ (∀ c < f, y.mem c = x.mem c) ∧
      y.regs pl = x.regs pl ∧ y.regs len = x.regs len ∧ y.regs a = x.regs a := by
  have h1 : Fits w 1 := hfit.of_le (by omega)
  have h0 : Fits w 0 := hfit.of_le (by omega)
  obtain ⟨P, hP⟩ : ∃ P, x.regs pl = P := ⟨_, rfl⟩
  rw [hP] at hL
  unfold program
  wram_exec [hf]
  refine WP.name fun x₀ hx₀ => ?_
  have e_pl : x₀.regs pl = P := by subst hx₀; wram_simp [hP]
  have e_len : x₀.regs len = L.length := by subst hx₀; wram_simp [hlen]
  have e_a : x₀.regs a = A := by subst hx₀; wram_simp [ha]
  have e_res : x₀.regs res = f := by subst hx₀; wram_simp [hf]
  have e_one : x₀.regs one = 1 := by subst hx₀; wram_simp
  have e_zero : x₀.regs zero = 0 := by subst hx₀; wram_simp
  have e_i : x₀.regs i = 0 := by subst hx₀; wram_simp
  have e_mem : x₀.mem = x.mem := by subst hx₀; rfl
  have e_fr : x₀.regs frontier = f := by subst hx₀; wram_simp [hf]
  have hI₀ : Inv x₀ L A f (x₀.regs i) x₀ := by
    rw [e_i]
    refine ⟨fun _ _ _ _ _ _ => rfl, by subst hx₀; wram_simp; simp, by subst hx₀; wram_simp; simp,
      ⟨by simp, fun c hc => by simp at hc⟩, fun c _ => rfl⟩
  obtain ⟨y, hrun, hInv, -⟩ := ExecWithin.loop_count (index := i) (limit := len) (N := L.length)
    (T := 12) (body := body) (x := x₀) (Inv x₀ L A f)
    (fun y hy => by
      rw [hy.1 len (by decide) (by decide) (by decide) (by decide) (by decide), e_len])
    (body_exec x₀ e_pl e_a e_res e_one e_zero (by rw [e_mem]; exact hL) (hfit.of_le (by omega)))
    (by rw [e_i]; omega) hI₀
  rw [e_i, Nat.sub_zero] at hrun
  refine WP.of_execWithin hrun ?_
  obtain ⟨hregs, ho, -, hW, hrest⟩ := hInv
  rw [List.take_length] at ho hW
  have hlenE : (L.erase A).length ≤ L.length := List.length_erase_le
  have y_res : y.regs res = f := by
    rw [hregs res (by decide) (by decide) (by decide) (by decide) (by decide), e_res]
  have fE : Fits w (f + (L.erase A).length) := hfit.of_le (by omega)
  wram_exec [y_res, ho]
  refine ⟨by unfold time; omega, by wram_simp; exact y_res, by wram_simp, by wram_simp; exact ho,
    by wram_simp; exact ⟨by omega, hW.2⟩, fun c hc => by wram_simp; rw [hrest c (by omega),
      e_mem], ?_, ?_, ?_⟩
  · wram_simp
    rw [hregs pl (by decide) (by decide) (by decide) (by decide) (by decide), e_pl, hP]
  · wram_simp
    rw [hregs len (by decide) (by decide) (by decide) (by decide) (by decide), e_len, hlen]
  · wram_simp
    rw [hregs a (by decide) (by decide) (by decide) (by decide) (by decide), e_a, ha]

/-- **Erasing on renamed registers.** -/
theorem exec_rename {r w : ℕ} (g : Fin 13 → Fin r) (hg : g.Injective) (x : Data r) {L : List ℕ}
    {A f : ℕ} (hf : x.regs (g frontier) = f) (hlen : x.regs (g len) = L.length)
    (ha : x.regs (g a) = A) (hL : WordsAt x.mem (x.regs (g pl)) L f)
    (hfit : Fits w (f + L.length + 1)) :
    ∃ y, ExecWithin w (program.rename g) x y (time L.length) ∧ y.regs (g res) = f ∧
      y.regs (g frontier) = f + (L.erase A).length ∧ y.regs (g o) = (L.erase A).length ∧
      WordsAt y.mem f (L.erase A) (f + (L.erase A).length) ∧ (∀ c < f, y.mem c = x.mem c) ∧
      y.regs (g pl) = x.regs (g pl) ∧ y.regs (g len) = x.regs (g len) ∧
      y.regs (g a) = x.regs (g a) ∧ ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec (x.comap g) hf hlen ha hL hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, hframe⟩

end EraseW

/-! ### The canonical indices of a list of vectors: `CanonW` -/

namespace CanonW

open ShellW

/-- Bank register `VecEqW.pa`. -/
abbrev qPa : Fin 100 := 77
/-- Bank register `VecEqW.pb`. -/
abbrev qPb : Fin 100 := 78
/-- Bank register `VecEqW.beta`. -/
abbrev qBeta : Fin 100 := 79
/-- Bank register `VecEqW.frontier`. -/
abbrev qFrontier : Fin 100 := 80
/-- Bank register `VecEqW.flag`. -/
abbrev qFlag : Fin 100 := 81
/-- Input: the list `Z` (`VecListAt`; preserved). -/
abbrev pz : Fin 100 := 87
/-- The radix (preserved). -/
abbrev beta : Fin 100 := 88
/-- The frontier. -/
abbrev frontier : Fin 100 := 89
/-- Output: the address of the array `canonF Z`, the initial frontier. -/
abbrev res : Fin 100 := 90
/-- Constant one. -/
abbrev one : Fin 100 := 91
/-- `|Z|`. -/
abbrev nz : Fin 100 := 92
/-- The outer index. -/
abbrev j : Fin 100 := 93
/-- The inner index. -/
abbrev ii : Fin 100 := 94
/-- The first index found (`|Z|` while none). -/
abbrev c : Fin 100 := 95
/-- Scratch. -/
abbrev s : Fin 100 := 96
/-- The pointer of `Z[j]`. -/
abbrev vj : Fin 100 := 97
/-- `pz + 2`. -/
abbrev bz : Fin 100 := 98
/-- Scratch. -/
abbrev t : Fin 100 := 99

/-- One step of the search: compare `Z[ii]` with `Z[j]` (`VecEqW`) and record `ii` at the first
match. -/
def inner : Code .standard 100 := ram[
  s ← bz + ii; s ← *s; qPa ← s; qPb ← vj; qBeta ← beta; qFrontier ← frontier;
  ⟪VecEqW.program.rename (natBank (by norm_num))⟫;
  t ← qFlag;
  if t = one then [ if c = nz then [ c ← ii ] else [ t ← t ] ] else [ t ← t ];
  ii ← ii + one ]

/-- The canonical index of `Z[j]`: the first `ii` with `Z[ii] = Z[j]`, written at `res + j`. -/
def outer : Code .standard 100 := ram[
  s ← bz + j; vj ← *s; c ← nz; ii ← #0;
  while ii < nz do [ ⟪inner⟫ ];
  s ← res + j; *s ← c; j ← j + one ]

/-- **The canonical indices of `Z`** at the frontier (a word array of length `|Z|`). -/
def program : Code .standard 100 := ram[
  one ← #1; res ← frontier; nz ← *pz; t ← #2; bz ← pz + t; s ← res + nz; frontier ← s; j ← #0;
  while j < nz do [ ⟪outer⟫ ] ]

/-- The instruction bound of one comparison, for vectors of length `k` with entries of at most `ℓ`
digits. -/
def innerTime (k ℓ : ℕ) : ℕ := VecEqW.time k ℓ + 16

/-- The instruction bound, for `N` vectors of length `k` with entries of at most `ℓ` digits. -/
def time (k N ℓ : ℕ) : ℕ := N * (N * (innerTime k ℓ + 2) + 12) + 12

/-- The invariant of the search for the first occurrence of `V` after the indices `i' < I`. -/
def SInv (y₀ : Data 100) {k : ℕ} (Z : List (Fin k → ℚ)) (V : Fin k → ℚ) (F I : ℕ)
    (y : Data 100) : Prop :=
  (∀ q : Fin 100, 87 ≤ q.val → q ≠ s → q ≠ t → q ≠ c → q ≠ ii → y.regs q = y₀.regs q) ∧
    (∀ a < F, y.mem a = y₀.mem a) ∧
    ((y.regs c < I ∧ Z.getD (y.regs c) 0 = V ∧ ∀ i' < y.regs c, Z.getD i' 0 ≠ V) ∨
      (y.regs c = Z.length ∧ ∀ i' < I, Z.getD i' 0 ≠ V))

set_option maxHeartbeats 1600000 in
/-- **One step of the search.** -/
theorem inner_exec {w : ℕ} (hw : 2 ≤ w) (y₀ : Data 100) {k : ℕ} {Z : List (Fin k → ℚ)}
    {V : Fin k → ℚ} {PZ F ℓ : ℕ} (hbz : y₀.regs bz = PZ + 2)
    (hvj : VecAt w y₀.mem (y₀.regs vj) V F) (hZ : VecListAt w y₀.mem PZ Z.get F)
    (hbeta : y₀.regs beta = radix w) (hfr : y₀.regs frontier = F) (hone : y₀.regs one = 1)
    (hnz : y₀.regs nz = Z.length) (hZd : ∀ v ∈ Z, ∀ i, ratDigits w (v i) ≤ ℓ)
    (hVd : ∀ i, ratDigits w (V i) ≤ ℓ) (hfit : Fits w (F + VecEqW.alloc ℓ)) (y : Data 100)
    (hy : SInv y₀ Z V F (y.regs ii) y) (hlt : y.regs ii < Z.length) :
    ∃ z, ExecWithin w inner y z (innerTime k ℓ) ∧ SInv y₀ Z V F (y.regs ii + 1) z ∧
      z.regs ii = y.regs ii + 1 := by
  obtain ⟨I, hI⟩ : ∃ I, y.regs ii = I := ⟨_, rfl⟩
  rw [hI] at hy hlt ⊢
  obtain ⟨hregs, hmem, hS⟩ := hy
  have r_bz : y.regs bz = PZ + 2 := by
    rw [hregs bz (by decide) (by decide) (by decide) (by decide) (by decide), hbz]
  have r_vj : y.regs vj = y₀.regs vj :=
    hregs vj (by decide) (by decide) (by decide) (by decide) (by decide)
  have r_beta : y.regs beta = radix w := by
    rw [hregs beta (by decide) (by decide) (by decide) (by decide) (by decide), hbeta]
  have r_fr : y.regs frontier = F := by
    rw [hregs frontier (by decide) (by decide) (by decide) (by decide) (by decide), hfr]
  have r_one : y.regs one = 1 := by
    rw [hregs one (by decide) (by decide) (by decide) (by decide) (by decide), hone]
  have r_nz : y.regs nz = Z.length := by
    rw [hregs nz (by decide) (by decide) (by decide) (by decide) (by decide), hnz]
  have hZ' := hZ
  obtain ⟨hZf, -, -, hZV⟩ := hZ'
  have hZI : VecAt w y.mem (y.mem (PZ + 2 + I)) Z[I] F := by
    have := hZV ⟨I, hlt⟩
    simp only [List.get_eq_getElem] at this
    rw [hmem _ (by omega)]
    exact this.mono_mem fun a ha => hmem a ha
  have hvj' : VecAt w y.mem (y.regs vj) V F := by
    rw [r_vj]
    exact hvj.mono_mem fun a ha => hmem a ha
  have fZ : Fits w (PZ + 2 + I) := hfit.of_le (by omega)
  have fI : Fits w (I + 1) := hfit.of_le (by omega)
  unfold inner
  wram_exec [r_bz, hI, r_beta, r_fr]
  refine WP.name fun x₁ hx₁ => ?_
  obtain ⟨e₁, e₂, e₃, e₄, em₁, k₁⟩ : x₁.regs qPa = y.mem (PZ + 2 + I) ∧
      x₁.regs qPb = y.regs vj ∧ x₁.regs qBeta = radix w ∧ x₁.regs qFrontier = F ∧
      x₁.mem = y.mem ∧ (∀ q : Fin 100, 87 ≤ q.val → q ≠ s → x₁.regs q = y.regs q) := by
    subst hx₁
    exact ⟨by wram_simp, by wram_simp, by wram_simp [r_beta], by wram_simp [r_fr], rfl,
      fun q hq h₁ => by
        have n₁ : q ≠ qPa := RatVec.fin_ne_of_lt hq (by decide)
        have n₂ : q ≠ qPb := RatVec.fin_ne_of_lt hq (by decide)
        have n₃ : q ≠ qBeta := RatVec.fin_ne_of_lt hq (by decide)
        have n₄ : q ≠ qFrontier := RatVec.fin_ne_of_lt hq (by decide)
        wram_simp⟩
  clear hx₁
  wram_call (VecEqW.exec hw (x₁.comap (natBank (k := 87) (n := 100) (by norm_num)))
      (u := Z[I]) (v := V) (f := F) (ℓ := ℓ)
      (by show x₁.regs qBeta = radix w; exact e₃) (by show x₁.regs qFrontier = F; exact e₄)
      (by show VecAt w x₁.mem (x₁.regs qPa) Z[I] F; rw [e₁, em₁]; exact hZI)
      (by show VecAt w x₁.mem (x₁.regs qPb) V F; rw [e₂, em₁]; exact hvj')
      (hZd _ (List.getElem_mem hlt)) hVd hfit)
    renamed (natBank_injective _) with y₁ ⟨⟨hflag, -, hmem₁, -, -, -⟩, hout₁⟩
  have hflag' : y₁.regs qFlag = if Z[I] = V then 1 else 0 := hflag
  have o₁ : ∀ q : Fin 100, 87 ≤ q.val → y₁.regs q = x₁.regs q := fun q hq =>
    hout₁ q (natBank_ne _ hq)
  have y₁one : y₁.regs one = 1 := by rw [o₁ one (by decide), k₁ one (by decide) (by decide), r_one]
  have y₁nz : y₁.regs nz = Z.length := by
    rw [o₁ nz (by decide), k₁ nz (by decide) (by decide), r_nz]
  have y₁ii : y₁.regs ii = I := by rw [o₁ ii (by decide), k₁ ii (by decide) (by decide), hI]
  have y₁c : y₁.regs c = y.regs c := by rw [o₁ c (by decide), k₁ c (by decide) (by decide)]
  have hk : ∀ q : Fin 100, 87 ≤ q.val → q ≠ s → q ≠ t → q ≠ c → q ≠ ii →
      y₁.regs q = y₀.regs q := fun q hq h₁ h₂ h₃ h₄ => by
    rw [o₁ q hq, k₁ q hq h₁, hregs q hq h₁ h₂ h₃ h₄]
  have hm : ∀ a < F, y₁.mem a = y₀.mem a := fun a ha => by rw [hmem₁ a ha, em₁, hmem a ha]
  have hgetI : Z.getD I 0 = Z[I] := List.getD_eq_getElem _ _ hlt
  by_cases hEq : Z[I] = V
  · rw [ite_eq_left hEq] at hflag'
    by_cases hc : y.regs c = Z.length
    · have hS' : ∀ i' < I, Z.getD i' 0 ≠ V := by
        rcases hS with ⟨h₁, -⟩ | ⟨-, h₂⟩
        · omega
        · exact h₂
      wram_exec [hflag', y₁one, y₁c, hc, y₁nz, y₁ii]
      refine ⟨by unfold innerTime; omega, ⟨fun q hq h₁ h₂ h₃ h₄ => by wram_simp; exact hk q hq h₁ h₂ h₃ h₄,
        fun a ha => by wram_simp; exact hm a ha, Or.inl ⟨by wram_simp; omega,
        by wram_simp; rw [hgetI, hEq], fun i' hi' => by wram_simp at hi'; exact hS' i' hi'⟩⟩,
        by wram_simp⟩
    · have hS' : y.regs c < I ∧ Z.getD (y.regs c) 0 = V ∧ ∀ i' < y.regs c, Z.getD i' 0 ≠ V := by
        rcases hS with h₁ | ⟨h₂, -⟩
        · exact h₁
        · exact absurd h₂ hc
      wram_exec [hflag', y₁one, y₁c, hc, y₁nz, y₁ii]
      refine ⟨by unfold innerTime; omega, ⟨fun q hq h₁ h₂ h₃ h₄ => by wram_simp; exact hk q hq h₁ h₂ h₃ h₄,
        fun a ha => by wram_simp; exact hm a ha, Or.inl ⟨by wram_simp; rw [y₁c]; omega,
        by wram_simp; rw [y₁c]; exact hS'.2.1,
        fun i' hi' => by wram_simp at hi'; rw [y₁c] at hi'; exact hS'.2.2 i' hi'⟩⟩, by wram_simp⟩
  · rw [ite_eq_right hEq] at hflag'
    have h01 : (0 : ℕ) ≠ 1 := by omega
    wram_exec [hflag', y₁one, y₁ii, h01]
    refine ⟨by unfold innerTime; omega, ⟨fun q hq h₁ h₂ h₃ h₄ => by wram_simp; exact hk q hq h₁ h₂ h₃ h₄,
      fun a ha => by wram_simp; exact hm a ha, ?_⟩, by wram_simp⟩
    wram_simp
    rw [y₁c]
    rcases hS with ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂⟩
    · exact Or.inl ⟨by omega, h₂, h₃⟩
    · refine Or.inr ⟨h₁, fun i' hi' => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi' with h' | h'
      · exact h₂ i' h'
      · rw [h', hgetI]; exact hEq

/-- The invariant of the outer loop after the entries `j' < J`. -/
def OInv (x₁ : Data 100) {k : ℕ} (Z : List (Fin k → ℚ)) (f J : ℕ) (y : Data 100) : Prop :=
  (∀ q : Fin 100, 87 ≤ q.val → q ≠ s → q ≠ t → q ≠ c → q ≠ ii → q ≠ vj → q ≠ j →
      y.regs q = x₁.regs q) ∧
    (∀ a < f, y.mem a = x₁.mem a) ∧
    ∀ j' < J, y.mem (f + j') = (canonF Z).getD j' 0

set_option maxHeartbeats 1600000 in
/-- **One canonical index.** -/
theorem outer_exec {w : ℕ} (hw : 2 ≤ w) (x₁ : Data 100) {k : ℕ} {Z : List (Fin k → ℚ)}
    {PZ f ℓ : ℕ} (hbz : x₁.regs bz = PZ + 2) (hZ : VecListAt w x₁.mem PZ Z.get f)
    (hbeta : x₁.regs beta = radix w) (hfr : x₁.regs frontier = f + Z.length)
    (hres : x₁.regs res = f) (hone : x₁.regs one = 1) (hnz : x₁.regs nz = Z.length)
    (hZd : ∀ v ∈ Z, ∀ i, ratDigits w (v i) ≤ ℓ) (hfit : Fits w (f + Z.length + VecEqW.alloc ℓ))
    (y : Data 100) (hy : OInv x₁ Z f (y.regs j) y) (hlt : y.regs j < Z.length) :
    ∃ z, ExecWithin w outer y z (Z.length * (innerTime k ℓ + 2) + 9) ∧
      OInv x₁ Z f (y.regs j + 1) z ∧ z.regs j = y.regs j + 1 := by
  obtain ⟨J, hJ⟩ : ∃ J, y.regs j = J := ⟨_, rfl⟩
  rw [hJ] at hy hlt ⊢
  obtain ⟨hregs, hmem, hcells⟩ := hy
  have r_bz : y.regs bz = PZ + 2 := by
    rw [hregs bz (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), hbz]
  have r_beta : y.regs beta = radix w := by
    rw [hregs beta (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), hbeta]
  have r_fr : y.regs frontier = f + Z.length := by
    rw [hregs frontier (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), hfr]
  have r_res : y.regs res = f := by
    rw [hregs res (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), hres]
  have r_one : y.regs one = 1 := by
    rw [hregs one (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), hone]
  have r_nz : y.regs nz = Z.length := by
    rw [hregs nz (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), hnz]
  have hZ' := hZ
  obtain ⟨hZf, -, -, hZV⟩ := hZ'
  have hZJ : VecAt w x₁.mem (x₁.mem (PZ + 2 + J)) Z[J] f := by simpa using hZV ⟨J, hlt⟩
  have hZy : VecListAt w y.mem PZ Z.get (f + Z.length) :=
    Proj.vecListAt_mono (hZ.mono_mem fun a ha => hmem a ha) (by omega)
  have fZ : Fits w (PZ + 2 + J) := hfit.of_le (by omega)
  unfold outer
  wram_exec [r_bz, hJ, r_nz]
  refine WP.name fun y₀ hy₀ => ?_
  have e_vj : y₀.regs vj = y.mem (PZ + 2 + J) := by subst hy₀; wram_simp
  have e_c : y₀.regs c = Z.length := by subst hy₀; wram_simp [r_nz]
  have e_ii : y₀.regs ii = 0 := by subst hy₀; wram_simp
  have e_mem : y₀.mem = y.mem := by subst hy₀; rfl
  have e_regs : ∀ q : Fin 100, q ≠ s → q ≠ vj → q ≠ c → q ≠ ii → y₀.regs q = y.regs q := by
    intro q h₁ h₂ h₃ h₄; subst hy₀; wram_simp
  have hvj : VecAt w y₀.mem (y₀.regs vj) Z[J] (f + Z.length) := by
    rw [e_vj, e_mem, hmem _ (by omega)]
    exact (hZJ.mono_mem fun a ha => (hmem a ha)).mono (by omega)
  obtain ⟨y₁, hrun, ⟨k₁, hm₁, hS₁⟩, -⟩ := ExecWithin.loop_count (index := ii) (limit := nz)
    (N := Z.length) (T := innerTime k ℓ) (body := inner) (x := y₀)
    (SInv y₀ Z Z[J] (f + Z.length))
    (fun z hz => by
      rw [hz.1 nz (by decide) (by decide) (by decide) (by decide) (by decide),
        e_regs nz (by decide) (by decide) (by decide) (by decide), r_nz])
    (inner_exec hw y₀ (PZ := PZ)
      (by rw [e_regs bz (by decide) (by decide) (by decide) (by decide), r_bz]) hvj
      (by rw [e_mem]; exact hZy)
      (by rw [e_regs beta (by decide) (by decide) (by decide) (by decide), r_beta])
      (by rw [e_regs frontier (by decide) (by decide) (by decide) (by decide), r_fr])
      (by rw [e_regs one (by decide) (by decide) (by decide) (by decide), r_one])
      (by rw [e_regs nz (by decide) (by decide) (by decide) (by decide), r_nz])
      hZd (hZd _ (List.getElem_mem hlt)) hfit)
    (by rw [e_ii]; omega)
    (by
      rw [e_ii]
      exact ⟨fun _ _ _ _ _ _ => rfl, fun _ _ => rfl,
        Or.inr ⟨e_c, fun i' hi' => absurd hi' (Nat.not_lt_zero _)⟩⟩)
  rw [e_ii, Nat.sub_zero] at hrun
  refine WP.of_execWithin hrun ?_
  have hcJ : y₁.regs c = (canonF Z).getD J 0 := by
    rw [getD_canonF hlt]
    rcases hS₁ with ⟨hlt₁, hget, hne⟩ | ⟨-, hne⟩
    · have hcl : y₁.regs c < Z.length := by omega
      symm
      refine idxOf_eq_of_first hcl ?_ fun i' hi' => ?_
      · rw [← List.getD_eq_getElem _ 0 hcl]; exact hget
      · rw [← List.getD_eq_getElem _ 0 (by omega)]; exact hne i' hi'
    · exact absurd (List.getD_eq_getElem _ _ hlt) (hne J hlt)
  have y₁res : y₁.regs res = f := by
    rw [k₁ res (by decide) (by decide) (by decide) (by decide) (by decide),
      e_regs res (by decide) (by decide) (by decide) (by decide), r_res]
  have y₁j : y₁.regs j = J := by
    rw [k₁ j (by decide) (by decide) (by decide) (by decide) (by decide),
      e_regs j (by decide) (by decide) (by decide) (by decide), hJ]
  have y₁one : y₁.regs one = 1 := by
    rw [k₁ one (by decide) (by decide) (by decide) (by decide) (by decide),
      e_regs one (by decide) (by decide) (by decide) (by decide), r_one]
  have fJ : Fits w (f + J) := hfit.of_le (by omega)
  have fJ1 : Fits w (J + 1) := hfit.of_le (by omega)
  wram_exec [y₁res, y₁j, hcJ, y₁one]
  refine ⟨⟨fun q hq h₁ h₂ h₃ h₄ h₅ h₆ => ?_, fun a ha => ?_, fun j' hj' => ?_⟩, by wram_simp⟩
  · wram_simp
    rw [k₁ q hq h₁ h₂ h₃ h₄, e_regs q h₁ h₅ h₃ h₄, hregs q hq h₁ h₂ h₃ h₄ h₅ h₆]
  · have : a ≠ f + J := by omega
    wram_simp
    rw [hm₁ a (by omega), e_mem, hmem a ha]
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hj' with h' | h'
    · have : f + j' ≠ f + J := by omega
      wram_simp
      rw [hm₁ _ (by omega), e_mem, hcells j' h']
    · subst h'
      wram_simp

set_option maxHeartbeats 1600000 in
/-- **The canonical indices on the word RAM.** For a list `Z` of vectors at `pz` (`VecListAt`)
below the frontier `f`, with entries of at most `ℓ` digits, the program writes the word array
`canonF Z` (the index of the first occurrence of each entry, by `VecEqW`) at `f`, leaves `f` in
`res` and the frontier at `f + |Z|`, within `time k |Z| ℓ` instructions. Memory below `f`, `pz`
and `beta` are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 100) {k : ℕ} {Z : List (Fin k → ℚ)} {f ℓ : ℕ}
    (hbeta : x.regs beta = radix w) (hf : x.regs frontier = f)
    (hZ : VecListAt w x.mem (x.regs pz) Z.get f) (hZd : ∀ v ∈ Z, ∀ i, ratDigits w (v i) ≤ ℓ)
    (hfit : Fits w (f + Z.length + VecEqW.alloc ℓ)) :
    ∃ y, ExecWithin w program x y (time k Z.length ℓ) ∧ y.regs res = f ∧
      y.regs frontier = f + Z.length ∧ WordsAt y.mem f (canonF Z) (f + Z.length) ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs pz = x.regs pz ∧ y.regs beta = x.regs beta := by
  obtain ⟨PZ, hPZ⟩ : ∃ p, x.regs pz = p := ⟨_, rfl⟩
  rw [hPZ] at hZ
  have hZ' := hZ
  obtain ⟨hZf, hZn, -, -⟩ := hZ'
  have h1 : Fits w 1 := hfit.of_le (by have := hZf; omega)
  have h2 : Fits w 2 := hfit.of_le (by have := hZf; omega)
  have fP : Fits w (PZ + 2) := hfit.of_le (by omega)
  have fN : Fits w (f + Z.length) := hfit.of_le (by omega)
  unfold program
  wram_exec [hf, hPZ, hZn]
  refine WP.name fun x₁ hx₁ => ?_
  have e_regs : ∀ q : Fin 100, q ≠ one → q ≠ res → q ≠ nz → q ≠ t → q ≠ bz → q ≠ s →
      q ≠ frontier → q ≠ j → x₁.regs q = x.regs q := by
    intro q h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈; subst hx₁; wram_simp
  have e_mem : x₁.mem = x.mem := by subst hx₁; rfl
  have e_bz : x₁.regs bz = PZ + 2 := by subst hx₁; wram_simp [hPZ]
  have e_fr : x₁.regs frontier = f + Z.length := by subst hx₁; wram_simp [hf, hZn]
  have e_res : x₁.regs res = f := by subst hx₁; wram_simp [hf]
  have e_one : x₁.regs one = 1 := by subst hx₁; wram_simp
  have e_nz : x₁.regs nz = Z.length := by subst hx₁; wram_simp [hPZ, hZn]
  have e_j : x₁.regs j = 0 := by subst hx₁; wram_simp
  have e_beta : x₁.regs beta = radix w := by
    rw [e_regs beta (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), hbeta]
  obtain ⟨y, hrun, ⟨k₁, hm₁, hcells⟩, -⟩ := ExecWithin.loop_count (index := j) (limit := nz)
    (N := Z.length) (T := Z.length * (innerTime k ℓ + 2) + 9) (body := outer) (x := x₁)
    (OInv x₁ Z f)
    (fun z hz => by
      rw [hz.1 nz (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide), e_nz])
    (outer_exec hw x₁ (PZ := PZ) e_bz (by rw [e_mem]; exact hZ) e_beta e_fr e_res e_one e_nz hZd
      hfit)
    (by rw [e_j]; omega)
    (by rw [e_j]; exact ⟨fun _ _ _ _ _ _ _ _ => rfl, fun _ _ => rfl,
      fun j' hj' => absurd hj' (Nat.not_lt_zero _)⟩)
  rw [e_j, Nat.sub_zero] at hrun
  refine WP.of_execWithin hrun ⟨by unfold time; nlinarith, ?_, ?_, ⟨by simp, fun a ha => ?_⟩,
    fun a ha => by rw [hm₁ a ha, e_mem], ?_, ?_⟩
  · rw [k₁ res (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), e_res]
  · rw [k₁ frontier (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), e_fr]
  · exact hcells a (by simpa using ha)
  · rw [k₁ pz (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), e_regs pz (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide), hPZ]
  · rw [k₁ beta (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), e_beta, hbeta]

/-- **The canonical indices on renamed registers.** -/
theorem exec_rename {r w : ℕ} (g : Fin 100 → Fin r) (hg : g.Injective) (hw : 2 ≤ w)
    (x : Data r) {k : ℕ} {Z : List (Fin k → ℚ)} {f ℓ : ℕ}
    (hbeta : x.regs (g beta) = radix w) (hf : x.regs (g frontier) = f)
    (hZ : VecListAt w x.mem (x.regs (g pz)) Z.get f) (hZd : ∀ v ∈ Z, ∀ i, ratDigits w (v i) ≤ ℓ)
    (hfit : Fits w (f + Z.length + VecEqW.alloc ℓ)) :
    ∃ y, ExecWithin w (program.rename g) x y (time k Z.length ℓ) ∧ y.regs (g res) = f ∧
      y.regs (g frontier) = f + Z.length ∧ WordsAt y.mem f (canonF Z) (f + Z.length) ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs (g pz) = x.regs (g pz) ∧
      y.regs (g beta) = x.regs (g beta) ∧ ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hbeta hf hZ hZd hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, hframe⟩

end CanonW

/-! ### The radices of the tuple indices: `RadixW` -/

/-- The number of tuples of `k - m` distinct entries of a list of `N - m` entries:
`(N - m).descFactorial (k - m)`. For `m < k`, it is the radix of the digit `m` of a tuple
index (`decodeF`) times `N - m`. -/
def radF (N k m : ℕ) : ℕ := (N - m).descFactorial (k - m)

/-- The recursion of the radices. -/
theorem radF_succ {N k m : ℕ} (hm : m < k) : radF N k m = (N - m) * radF N k (m + 1) := by
  unfold radF
  obtain ⟨j, hj⟩ : ∃ j, k - m = j + 1 := ⟨k - m - 1, by omega⟩
  have hj' : k - (m + 1) = j := by omega
  rw [hj, hj']
  rcases Nat.eq_zero_or_pos (N - m) with h0 | hpos
  · rw [h0, Nat.zero_descFactorial_succ, Nat.zero_mul]
  · obtain ⟨M, hM⟩ : ∃ M, N - m = M + 1 := ⟨N - m - 1, by omega⟩
    have hM' : N - (m + 1) = M := by omega
    rw [hM, hM', Nat.succ_descFactorial_succ]

/-- The last radix. -/
theorem radF_self (N k : ℕ) : radF N k k = 1 := by simp [radF]

/-- The first radix is the number of tuples. -/
theorem radF_zero (N k : ℕ) : radF N k 0 = N.descFactorial k := by simp [radF]

/-- Every radix is at most `max (N.descFactorial k) 1`. -/
theorem radF_le (N k m : ℕ) : radF N k m ≤ max (N.descFactorial k) 1 := by
  unfold radF
  by_cases hkN : k ≤ N
  · by_cases hmk : m ≤ k
    · have h := Nat.descFactorial_mul_descFactorial (n := N) hmk
      have hpos : 0 < N.descFactorial m := Nat.descFactorial_pos.2 (by omega)
      have : (N - m).descFactorial (k - m) ≤ N.descFactorial k := by
        rw [← h]; exact Nat.le_mul_of_pos_right _ hpos
      omega
    · rw [show k - m = 0 by omega, Nat.descFactorial_zero]
      exact le_max_right _ _
  · by_cases hmN : m ≤ N
    · rw [Nat.descFactorial_eq_zero_iff_lt.2 (by omega)]
      exact Nat.zero_le _
    · rw [show N - m = 0 by omega]
      rcases Nat.eq_zero_or_pos (k - m) with h0 | hpos
      · rw [h0, Nat.descFactorial_zero]; exact le_max_right _ _
      · obtain ⟨j, hj⟩ : ∃ j, k - m = j + 1 := ⟨k - m - 1, by omega⟩
        rw [hj, Nat.zero_descFactorial_succ]
        exact Nat.zero_le _

namespace RadixW

/-- Input: `N` (preserved). -/
abbrev nn : Fin 10 := 0
/-- Input: `k` (preserved). -/
abbrev kk : Fin 10 := 1
/-- The frontier. -/
abbrev frontier : Fin 10 := 2
/-- Output: the address of the radices, the initial frontier. -/
abbrev res : Fin 10 := 3
/-- Constant one. -/
abbrev one : Fin 10 := 4
/-- The number of radices computed below the last. -/
abbrev idx : Fin 10 := 5
/-- The radix written. -/
abbrev m : Fin 10 := 6
/-- Scratch address. -/
abbrev s : Fin 10 := 7
/-- Scratch. -/
abbrev t : Fin 10 := 8
/-- Scratch. -/
abbrev u : Fin 10 := 9

/-- One radix: `D[m] = (N - m) · D[m + 1]` for `m = k - 1 - idx`. -/
def body : Code .standard 10 := ram[
  m ← kk - idx; m ← m - one; s ← res + m; t ← s + one; t ← *t; u ← nn - m; t ← u * t; *s ← t;
  idx ← idx + one ]

/-- **The radices** `radF N k m`, `m = 0, …, k`, at the frontier (a word array of length `k + 1`),
from the last (`1`) to the first (`N.descFactorial k`). -/
def program : Code .standard 10 := ram[
  one ← #1; res ← frontier; s ← res + kk; *s ← one; t ← s + one; frontier ← t; idx ← #0;
  while idx < kk do [ ⟪body⟫ ] ]

/-- The instruction bound. -/
def time (k : ℕ) : ℕ := k * 11 + 10

/-- The invariant after `I` radices below the last. -/
def Inv (x₀ : Data 10) (N k f I : ℕ) (y : Data 10) : Prop :=
  (∀ q : Fin 10, q ≠ idx → q ≠ m → q ≠ s → q ≠ t → q ≠ u → y.regs q = x₀.regs q) ∧
    (∀ a, ¬(f ≤ a ∧ a ≤ f + k) → y.mem a = x₀.mem a) ∧
    ∀ m', k - I ≤ m' → m' ≤ k → y.mem (f + m') = radF N k m'

set_option maxHeartbeats 800000 in
/-- **One radix.** -/
theorem body_exec {w : ℕ} (x₀ : Data 10) {N k f : ℕ} (hnn : x₀.regs nn = N) (hkk : x₀.regs kk = k)
    (hres : x₀.regs res = f) (hone : x₀.regs one = 1)
    (hfit : Fits w (f + k + max (N.descFactorial k) 1 + N + 1)) (y : Data 10)
    (hy : Inv x₀ N k f (y.regs idx) y) (hlt : y.regs idx < k) :
    ∃ z, ExecWithin w body y z 9 ∧ Inv x₀ N k f (y.regs idx + 1) z ∧
      z.regs idx = y.regs idx + 1 := by
  obtain ⟨I, hI⟩ : ∃ I, y.regs idx = I := ⟨_, rfl⟩
  rw [hI] at hy hlt ⊢
  obtain ⟨hregs, hmem, hcells⟩ := hy
  have r_nn : y.regs nn = N := by
    rw [hregs nn (by decide) (by decide) (by decide) (by decide) (by decide), hnn]
  have r_kk : y.regs kk = k := by
    rw [hregs kk (by decide) (by decide) (by decide) (by decide) (by decide), hkk]
  have r_res : y.regs res = f := by
    rw [hregs res (by decide) (by decide) (by decide) (by decide) (by decide), hres]
  have r_one : y.regs one = 1 := by
    rw [hregs one (by decide) (by decide) (by decide) (by decide) (by decide), hone]
  obtain ⟨M, hM⟩ : ∃ M, k - I - 1 = M := ⟨_, rfl⟩
  have hMk : M < k := by omega
  have hnext : y.mem (f + M + 1) = radF N k (M + 1) := by
    rw [show f + M + 1 = f + (M + 1) by omega]
    exact hcells (M + 1) (by omega) (by omega)
  have hval : (N - M) * radF N k (M + 1) = radF N k M := (radF_succ hMk).symm
  have hle := radF_le N k M
  have f₁ : Fits w (k - I) := hfit.of_le (by omega)
  have f₂ : Fits w M := hfit.of_le (by omega)
  have f₃ : Fits w (f + M) := hfit.of_le (by omega)
  have f₄ : Fits w (f + M + 1) := hfit.of_le (by omega)
  have f₅ : Fits w (N - M) := hfit.of_le (by omega)
  have f₆ : Fits w ((N - M) * radF N k (M + 1)) := hfit.of_le (by rw [hval]; omega)
  have f₇ : Fits w (I + 1) := hfit.of_le (by omega)
  unfold body
  wram_exec [r_kk, hI, r_one, hM, r_res, hnext, r_nn]
  refine ⟨⟨fun q h₁ h₂ h₃ h₄ h₅ => by wram_simp; exact hregs q h₁ h₂ h₃ h₄ h₅, fun a ha => ?_,
    fun m' hm₁ hm₂ => ?_⟩, by wram_simp⟩
  · have : a ≠ f + M := by omega
    wram_simp
    exact hmem a ha
  · by_cases he : m' = M
    · subst he
      wram_simp
      exact hval
    · have : f + m' ≠ f + M := by omega
      wram_simp
      exact hcells m' (by omega) hm₂

set_option maxHeartbeats 800000 in
/-- **The radices on the word RAM.** With `N` in `nn` and `k` in `kk`, the program writes the
word array `[radF N k 0, …, radF N k k]` at the frontier `f`, leaves `f` in `res` and the
frontier at `f + k + 1`, within `time k` instructions. Memory below `f`, `nn` and `kk` are
unchanged. The first radix is the number of tuples `N.descFactorial k` (`radF_zero`). -/
theorem exec {w : ℕ} (x : Data 10) {N k f : ℕ} (hnn : x.regs nn = N) (hkk : x.regs kk = k)
    (hf : x.regs frontier = f) (hfit : Fits w (f + k + max (N.descFactorial k) 1 + N + 1)) :
    ∃ y, ExecWithin w program x y (time k) ∧ y.regs res = f ∧ y.regs frontier = f + k + 1 ∧
      WordsAt y.mem f ((List.range (k + 1)).map (radF N k)) (f + k + 1) ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs nn = N ∧ y.regs kk = k := by
  have h1 : Fits w 1 := hfit.of_le (by omega)
  have fk : Fits w (f + k) := hfit.of_le (by omega)
  have fk1 : Fits w (f + k + 1) := hfit.of_le (by omega)
  unfold program
  wram_exec [hf, hkk]
  refine WP.name fun x₀ hx₀ => ?_
  have e_regs : ∀ q : Fin 10, q ≠ one → q ≠ res → q ≠ s → q ≠ t → q ≠ frontier → q ≠ idx →
      x₀.regs q = x.regs q := by
    intro q h₁ h₂ h₃ h₄ h₅ h₆; subst hx₀; wram_simp
  have e_nn : x₀.regs nn = N := by
    rw [e_regs nn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hnn]
  have e_kk : x₀.regs kk = k := by
    rw [e_regs kk (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hkk]
  have e_res : x₀.regs res = f := by subst hx₀; wram_simp [hf]
  have e_one : x₀.regs one = 1 := by subst hx₀; wram_simp
  have e_idx : x₀.regs idx = 0 := by subst hx₀; wram_simp
  have e_fr : x₀.regs frontier = f + k + 1 := by subst hx₀; wram_simp [hf, hkk]
  have e_top : x₀.mem (f + k) = 1 := by subst hx₀; wram_simp
  have e_mem : ∀ a, a ≠ f + k → x₀.mem a = x.mem a := by
    intro a ha; subst hx₀; wram_simp
  obtain ⟨y, hrun, ⟨k₁, hm₁, hcells⟩, -⟩ := ExecWithin.loop_count (index := idx) (limit := kk)
    (N := k) (T := 9) (body := body) (x := x₀) (Inv x₀ N k f)
    (fun z hz => by
      rw [hz.1 kk (by decide) (by decide) (by decide) (by decide) (by decide), e_kk])
    (body_exec x₀ e_nn e_kk e_res e_one hfit) (by rw [e_idx]; omega)
    (by
      rw [e_idx]
      refine ⟨fun _ _ _ _ _ _ => rfl, fun _ _ => rfl, fun m' hm₁ hm₂ => ?_⟩
      rw [show m' = k by omega, e_top, radF_self])
  rw [e_idx, Nat.sub_zero] at hrun
  refine WP.of_execWithin hrun ⟨by unfold time; omega, ?_, ?_, ⟨by simp; omega, fun a ha => ?_⟩,
    fun a ha => ?_, ?_, ?_⟩
  · rw [k₁ res (by decide) (by decide) (by decide) (by decide) (by decide), e_res]
  · rw [k₁ frontier (by decide) (by decide) (by decide) (by decide) (by decide), e_fr]
  · simp only [List.length_map, List.length_range] at ha
    rw [hcells a (by omega) (by omega), List.getD_eq_getElem _ _ (by simpa using ha),
      List.getElem_map, List.getElem_range]
  · rw [hm₁ a (by omega), e_mem a (by omega)]
  · rw [k₁ nn (by decide) (by decide) (by decide) (by decide) (by decide), e_nn]
  · rw [k₁ kk (by decide) (by decide) (by decide) (by decide) (by decide), e_kk]

/-- **The radices on renamed registers.** -/
theorem exec_rename {r w : ℕ} (g : Fin 10 → Fin r) (hg : g.Injective) (x : Data r) {N k f : ℕ}
    (hnn : x.regs (g nn) = N) (hkk : x.regs (g kk) = k) (hf : x.regs (g frontier) = f)
    (hfit : Fits w (f + k + max (N.descFactorial k) 1 + N + 1)) :
    ∃ y, ExecWithin w (program.rename g) x y (time k) ∧ y.regs (g res) = f ∧
      y.regs (g frontier) = f + k + 1 ∧
      WordsAt y.mem f ((List.range (k + 1)).map (radF N k)) (f + k + 1) ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs (g nn) = N ∧ y.regs (g kk) = k ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec (x.comap g) hnn hkk hf hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, hframe⟩

end RadixW

/-! ### Decoding a tuple index: `DecodeW` -/

/-- `decodeF` has `k` entries. -/
theorem length_decodeF : ∀ (k : ℕ) (L : List ℕ) (t : ℕ), (decodeF k L t).length = k
  | 0, _, _ => rfl
  | k + 1, L, t => by rw [decodeF, List.length_cons, length_decodeF k]

/-- **One digit of a tuple index** (Level F): with `|L| = N - M` and `U` an index of the tuples of
`k - M > 0` entries of `L`, the digit `U / D` (`D = radF N k (M + 1)`) is an index of `L`, and the
decoding continues on `L.erase L[U / D]` with the index `U % D`. -/
theorem decodeF_step {k N M : ℕ} {L : List ℕ} {U : ℕ} (hM : M < k) (hL : L.length + M = N)
    (hU : U < L.length.descFactorial (k - M)) :
    0 < radF N k (M + 1) ∧ U / radF N k (M + 1) < L.length ∧
      decodeF (k - M) L U = L.getD (U / radF N k (M + 1)) 0 ::
        decodeF (k - (M + 1)) (L.erase (L.getD (U / radF N k (M + 1)) 0))
          (U % radF N k (M + 1)) ∧
      (L.erase (L.getD (U / radF N k (M + 1)) 0)).length + (M + 1) = N ∧
      U % radF N k (M + 1) <
        (L.erase (L.getD (U / radF N k (M + 1)) 0)).length.descFactorial (k - (M + 1)) := by
  obtain ⟨j, hj⟩ : ∃ j, k - M = j + 1 := ⟨k - M - 1, by omega⟩
  have hj' : k - (M + 1) = j := by omega
  have hD : radF N k (M + 1) = (L.length - 1).descFactorial j := by
    unfold radF; rw [hj']; congr 1; omega
  rw [hj] at hU
  have hLpos : 0 < L.length := by
    rcases Nat.eq_zero_or_pos L.length with h0 | h0
    · rw [h0, Nat.zero_descFactorial_succ] at hU; omega
    · exact h0
  have hLD : L.length.descFactorial (j + 1) = L.length * (L.length - 1).descFactorial j := by
    obtain ⟨a, ha⟩ : ∃ a, L.length = a + 1 := ⟨L.length - 1, by omega⟩
    rw [ha, Nat.succ_descFactorial_succ, Nat.add_sub_cancel]
  rw [hLD] at hU
  have hDpos : 0 < (L.length - 1).descFactorial j := by
    rcases Nat.eq_zero_or_pos ((L.length - 1).descFactorial j) with h0 | h0
    · rw [h0, Nat.mul_zero] at hU; omega
    · exact h0
  have hq : U / (L.length - 1).descFactorial j < L.length :=
    Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hU)
  have hmem : L.getD (U / (L.length - 1).descFactorial j) 0 ∈ L := by
    rw [List.getD_eq_getElem _ _ hq]; exact List.getElem_mem hq
  have hlen : (L.erase (L.getD (U / (L.length - 1).descFactorial j) 0)).length = L.length - 1 :=
    List.length_erase_of_mem hmem
  rw [hD, hj, hj', hlen]
  exact ⟨hDpos, hq, rfl, by omega, Nat.mod_lt _ hDpos⟩

namespace DecodeW

/-- Bank register `EraseW.pl`. -/
abbrev ePl : Fin 29 := 0
/-- Bank register `EraseW.len`. -/
abbrev eLen : Fin 29 := 1
/-- Bank register `EraseW.a`. -/
abbrev eA : Fin 29 := 2
/-- Bank register `EraseW.frontier`. -/
abbrev eFrontier : Fin 29 := 3
/-- Bank register `EraseW.res`. -/
abbrev eRes : Fin 29 := 4
/-- Bank register `EraseW.o`. -/
abbrev eO : Fin 29 := 10
/-- Input: the list `L₀` (`WordsAt`; preserved). -/
abbrev pcl : Fin 29 := 13
/-- Input: `|L₀|` (preserved). -/
abbrev nn : Fin 29 := 14
/-- Input: `k` (preserved). -/
abbrev kk : Fin 29 := 15
/-- Input: the radices `radF |L₀| k m` (`WordsAt`; preserved). -/
abbrev prad : Fin 29 := 16
/-- Input: the index `t` (preserved). -/
abbrev tt : Fin 29 := 17
/-- The frontier. -/
abbrev frontier : Fin 29 := 18
/-- Output: the address of the decoded tuple, the initial frontier. -/
abbrev res : Fin 29 := 19
/-- Constant one. -/
abbrev one : Fin 29 := 20
/-- The digit index. -/
abbrev m : Fin 29 := 21
/-- The current list `L`. -/
abbrev pL : Fin 29 := 22
/-- `|L|`. -/
abbrev len : Fin 29 := 23
/-- The current index `U`. -/
abbrev u : Fin 29 := 24
/-- The radix `D`. -/
abbrev d : Fin 29 := 25
/-- The digit `U / D`. -/
abbrev q : Fin 29 := 26
/-- The entry `L[U / D]`. -/
abbrev av : Fin 29 := 27
/-- Scratch address. -/
abbrev s : Fin 29 := 28

/-- One digit: `D = radF N k (m + 1)`, the entry `L[U / D]` written at `res + m`, then
`L ← L.erase L[U / D]` (`EraseW`) and `U ← U % D`. -/
def body : Code .standard 29 := ram[
  s ← prad + m; s ← s + one; d ← *s; q ← u / d; u ← u % d; s ← pL + q; av ← *s;
  s ← res + m; *s ← av;
  ePl ← pL; eLen ← len; eA ← av; eFrontier ← frontier;
  ⟪EraseW.program.rename (natBank (by norm_num))⟫;
  pL ← eRes; frontier ← eFrontier; len ← eO; m ← m + one ]

/-- **The tuple of index `t`** (`decodeF k L₀ t`) at the frontier, digit by digit. -/
def program : Code .standard 29 := ram[
  one ← #1; res ← frontier; s ← res + kk; frontier ← s; pL ← pcl; len ← nn; m ← #0; u ← tt;
  while m < kk do [ ⟪body⟫ ] ]

/-- The instruction bound, for `k` digits and a list of `N` entries. -/
def time (k N : ℕ) : ℕ := k * (EraseW.time N + 19) + 10

/-- The invariant after `M` digits. -/
def Inv (x₀ : Data 29) (L₀ : List ℕ) (k t f M : ℕ) (y : Data 29) : Prop :=
  ∃ pre L : List ℕ, ∃ U : ℕ,
    (∀ r : Fin 29, 13 ≤ r.val → r ≠ m → r ≠ pL → r ≠ len → r ≠ u → r ≠ d → r ≠ q → r ≠ av →
      r ≠ s → r ≠ frontier → y.regs r = x₀.regs r) ∧
    WordsAt y.mem (y.regs pL) L (y.regs frontier) ∧
    (y.regs pL + L.length ≤ f ∨ f + k ≤ y.regs pL) ∧ y.regs len = L.length ∧
    L.length + M = L₀.length ∧ y.regs u = U ∧ U ≤ t ∧ U < L.length.descFactorial (k - M) ∧
    pre.length = M ∧ decodeF k L₀ t = pre ++ decodeF (k - M) L U ∧
    (∀ m' < M, y.mem (f + m') = pre.getD m' 0) ∧
    (∀ a < f, y.mem a = x₀.mem a) ∧
    f + k ≤ y.regs frontier ∧ y.regs frontier ≤ f + k + M * L₀.length

set_option maxHeartbeats 3200000 in
/-- **One digit.** -/
theorem body_exec {w : ℕ} (x₀ : Data 29) {L₀ : List ℕ} {k t f PR : ℕ}
    (hkk : x₀.regs kk = k) (hres : x₀.regs res = f) (hone : x₀.regs one = 1)
    (hprad : x₀.regs prad = PR)
    (hrad : WordsAt x₀.mem PR ((List.range (k + 1)).map (radF L₀.length k)) f)
    (hfit : Fits w (f + k + k * L₀.length + L₀.length + t + 2)) (y : Data 29)
    (hy : Inv x₀ L₀ k t f (y.regs m) y) (hlt : y.regs m < k) :
    ∃ z, ExecWithin w body y z (EraseW.time L₀.length + 17) ∧ Inv x₀ L₀ k t f (y.regs m + 1) z ∧
      z.regs m = y.regs m + 1 := by
  obtain ⟨M, hMe⟩ : ∃ M, y.regs m = M := ⟨_, rfl⟩
  rw [hMe] at hy hlt ⊢
  obtain ⟨pre, L, U, hregs, hW, hloc, hlen, hLM, hu, hUt, hU, hpre, hdec, hcells, hmem, hF0,
    hF1⟩ := hy
  obtain ⟨hDpos, hq, hstep, hLM', hU'⟩ := decodeF_step hlt hLM hU
  obtain ⟨D, hDdef⟩ : ∃ D, radF L₀.length k (M + 1) = D := ⟨_, rfl⟩
  rw [hDdef] at hDpos hq hstep hLM' hU'
  obtain ⟨A, hAdef⟩ : ∃ A, L.getD (U / D) 0 = A := ⟨_, rfl⟩
  rw [hAdef] at hstep hLM' hU'
  have r_kk : y.regs kk = k := by
    rw [hregs kk (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide), hkk]
  have r_res : y.regs res = f := by
    rw [hregs res (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide), hres]
  have r_one : y.regs one = 1 := by
    rw [hregs one (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide), hone]
  have r_prad : y.regs prad = PR := by
    rw [hregs prad (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide), hprad]
  obtain ⟨PL, hPL⟩ : ∃ p, y.regs pL = p := ⟨_, rfl⟩
  obtain ⟨F, hFe⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
  rw [hPL, hFe] at hW
  rw [hPL] at hloc
  rw [hFe] at hF0 hF1
  have hPRf : PR + (k + 1) ≤ f := by have := hrad.1; simpa using this
  have hRd : y.mem (PR + M + 1) = D := by
    rw [show PR + M + 1 = PR + (M + 1) by omega, hmem _ (by omega),
      hrad.2 (M + 1) (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega),
      List.getElem_map, List.getElem_range, hDdef]
  have hLq : y.mem (PL + U / D) = A := by rw [hW.2 _ hq, hAdef]
  have hLlen : L.length ≤ L₀.length := by omega
  have hMN : M * L₀.length + L₀.length ≤ k * L₀.length := by
    have := Nat.mul_le_mul_right L₀.length (show M + 1 ≤ k by omega)
    rw [Nat.add_mul, Nat.one_mul] at this
    exact this
  have hdivU : U / D ≤ U := Nat.div_le_self _ _
  have hmodU : U % D ≤ U := Nat.mod_le _ _
  have hPLF : PL + L.length ≤ F := hW.1
  have f₁ : Fits w (PR + M) := hfit.of_le (by omega)
  have f₂ : Fits w (PR + M + 1) := hfit.of_le (by omega)
  have f₃ : Fits w (U / D) := hfit.of_le (by omega)
  have f₄ : Fits w (U % D) := hfit.of_le (by omega)
  have f₅ : Fits w (PL + U / D) := hfit.of_le (by omega)
  have f₆ : Fits w (f + M) := hfit.of_le (by omega)
  have f₇ : Fits w (M + 1) := hfit.of_le (by omega)
  unfold body
  wram_exec [r_prad, hMe, r_one, hRd, hu, hPL, hLq, r_res, hlen, hFe]
  refine WP.name fun x₁ hx₁ => ?_
  obtain ⟨e₁, e₂, e₃, e₄, em₁, k₁⟩ : x₁.regs ePl = PL ∧ x₁.regs eLen = L.length ∧
      x₁.regs eA = A ∧ x₁.regs eFrontier = F ∧ x₁.mem = Function.update y.mem (f + M) A ∧
      (∀ r : Fin 29, 13 ≤ r.val → r ≠ s → r ≠ d → r ≠ q → r ≠ u → r ≠ av →
        x₁.regs r = y.regs r) := by
    subst hx₁
    exact ⟨by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp,
      fun r hr h₁ h₂ h₃ h₄ h₅ => by
        have n₁ : r ≠ ePl := RatVec.fin_ne_of_lt hr (by decide)
        have n₂ : r ≠ eLen := RatVec.fin_ne_of_lt hr (by decide)
        have n₃ : r ≠ eA := RatVec.fin_ne_of_lt hr (by decide)
        have n₄ : r ≠ eFrontier := RatVec.fin_ne_of_lt hr (by decide)
        wram_simp⟩
  have x₁d : x₁.regs d = D := by subst hx₁; wram_simp
  have x₁u : x₁.regs u = U % D := by subst hx₁; wram_simp
  have hmem₁ : ∀ a, a ≠ f + M → x₁.mem a = y.mem a := fun a ha => by
    rw [em₁, Function.update_of_ne ha]
  have hW₁ : WordsAt x₁.mem PL L F :=
    ⟨hW.1, fun c hc => by rw [hmem₁ _ (by rcases hloc with h | h <;> omega), hW.2 c hc]⟩
  clear hx₁
  wram_call (EraseW.exec (x₁.comap (natBank (k := 13) (n := 29) (by norm_num))) (L := L) (A := A)
      (f := F) (w := w) (by show x₁.regs eFrontier = F; exact e₄)
      (by show x₁.regs eLen = L.length; exact e₂) (by show x₁.regs eA = A; exact e₃)
      (by show WordsAt x₁.mem (x₁.regs ePl) L F; rw [e₁]; exact hW₁)
      (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₁ ⟨⟨hres₁, hfr₁, ho₁, hW₂, hm₂, -, -, -⟩, hout₁⟩
  have hres₁' : y₁.regs eRes = F := hres₁
  have hfr₁' : y₁.regs eFrontier = F + (L.erase A).length := hfr₁
  have ho₁' : y₁.regs eO = (L.erase A).length := ho₁
  have o₁ : ∀ r : Fin 29, 13 ≤ r.val → y₁.regs r = x₁.regs r := fun r hr =>
    hout₁ r (natBank_ne _ hr)
  have y₁m : y₁.regs m = M := by
    rw [o₁ m (by decide), k₁ m (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), hMe]
  have y₁one : y₁.regs one = 1 := by
    rw [o₁ one (by decide), k₁ one (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), r_one]
  have hlenE : (L.erase A).length ≤ L₀.length := by omega
  have fE : Fits w (F + (L.erase A).length) := hfit.of_le (by omega)
  wram_exec [hres₁', hfr₁', ho₁', y₁m, y₁one]
  refine ⟨by unfold EraseW.time; omega, ⟨pre ++ [A], L.erase A, U % D, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, fun m' hm' => ?_, fun a ha => ?_, ?_, ?_⟩, by wram_simp⟩
  · intro r hr h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉
    wram_simp
    rw [o₁ r hr, k₁ r hr h₈ h₅ h₆ h₄ h₇, hregs r hr h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉]
  · wram_simp; exact hW₂
  · wram_simp; omega
  · wram_simp
  · exact hLM'
  · wram_simp; rw [o₁ u (by decide), x₁u]
  · omega
  · exact hU'
  · rw [List.length_append, hpre, List.length_singleton]
  · rw [hdec, hstep, List.append_assoc, List.singleton_append]
  · wram_simp
    rcases Nat.lt_succ_iff_lt_or_eq.1 hm' with h' | h'
    · rw [hm₂ _ (by omega), hmem₁ _ (by omega), hcells m' h',
        List.getD_append _ _ _ _ (by omega)]
    · subst h'
      rw [hm₂ _ (by omega), em₁, Function.update_self, List.getD_append_right _ _ _ _ (by omega),
        hpre, Nat.sub_self]
      rfl
  · wram_simp
    rw [hm₂ _ (by omega), hmem₁ _ (by omega), hmem a ha]
  · wram_simp; omega
  · wram_simp
    have := Nat.add_mul M 1 L₀.length
    rw [Nat.one_mul] at this
    omega

set_option maxHeartbeats 1600000 in
/-- **Decoding a tuple index on the word RAM.** For a word array `L₀` at `pcl` with `|L₀|` in
`nn`, `k` in `kk`, the radices `radF |L₀| k m` (`m ≤ k`) at `prad` and an index
`t < |L₀|.descFactorial k` in `tt`, below the frontier `f`, the program writes the tuple
`decodeF k L₀ t` (the entry `t` of `injTuplesF k L₀`, `getElem?_injTuplesF`) at `f`, leaves `f` in
`res` and the frontier in `[f + k, f + k + k |L₀|]`, within `time k |L₀|` instructions. Memory below
`f` and the inputs are unchanged. -/
theorem exec {w : ℕ} (x : Data 29) {L₀ : List ℕ} {k t f : ℕ} (hf : x.regs frontier = f)
    (hnn : x.regs nn = L₀.length) (hkk : x.regs kk = k) (htt : x.regs tt = t)
    (ht : t < L₀.length.descFactorial k) (hcl : WordsAt x.mem (x.regs pcl) L₀ f)
    (hrad : WordsAt x.mem (x.regs prad) ((List.range (k + 1)).map (radF L₀.length k)) f)
    (hfit : Fits w (f + k + k * L₀.length + L₀.length + t + 2)) :
    ∃ y, ExecWithin w program x y (time k L₀.length) ∧ y.regs res = f ∧
      WordsAt y.mem f (decodeF k L₀ t) (y.regs frontier) ∧ f + k ≤ y.regs frontier ∧
      y.regs frontier ≤ f + k + k * L₀.length ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs pcl = x.regs pcl ∧ y.regs nn = x.regs nn ∧ y.regs kk = x.regs kk ∧
      y.regs prad = x.regs prad ∧ y.regs tt = x.regs tt := by
  have h1 : Fits w 1 := hfit.of_le (by omega)
  have fk : Fits w (f + k) := hfit.of_le (by omega)
  obtain ⟨PR, hPR⟩ : ∃ p, x.regs prad = p := ⟨_, rfl⟩
  rw [hPR] at hrad
  unfold program
  wram_exec [hf, hkk]
  refine WP.name fun x₀ hx₀ => ?_
  have e_regs : ∀ r : Fin 29, r ≠ one → r ≠ res → r ≠ s → r ≠ frontier → r ≠ pL → r ≠ len →
      r ≠ m → r ≠ u → x₀.regs r = x.regs r := by
    intro r h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈; subst hx₀; wram_simp
  have e_kk : x₀.regs kk = k := by
    rw [e_regs kk (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), hkk]
  have e_res : x₀.regs res = f := by subst hx₀; wram_simp [hf]
  have e_one : x₀.regs one = 1 := by subst hx₀; wram_simp
  have e_prad : x₀.regs prad = PR := by
    rw [e_regs prad (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), hPR]
  have e_m : x₀.regs m = 0 := by subst hx₀; wram_simp
  have e_mem : x₀.mem = x.mem := by subst hx₀; rfl
  have e_pL : x₀.regs pL = x.regs pcl := by subst hx₀; wram_simp
  have e_len : x₀.regs len = L₀.length := by subst hx₀; wram_simp [hnn]
  have e_u : x₀.regs u = t := by subst hx₀; wram_simp [htt]
  have e_fr : x₀.regs frontier = f + k := by subst hx₀; wram_simp [hf, hkk]
  obtain ⟨y, hrun, hInv, -⟩ := ExecWithin.loop_count (index := m) (limit := kk) (N := k)
    (T := EraseW.time L₀.length + 17) (body := body) (x := x₀) (Inv x₀ L₀ k t f)
    (fun z hz => by
      obtain ⟨-, -, -, hr, -⟩ := hz
      rw [hr kk (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide), e_kk])
    (body_exec x₀ e_kk e_res e_one e_prad (by rw [e_mem]; exact hrad) hfit)
    (by rw [e_m]; omega)
    (by
      rw [e_m]
      refine ⟨[], L₀, t, fun _ _ _ _ _ _ _ _ _ _ _ => rfl, ?_, ?_, e_len, by simp, e_u, le_rfl,
        by rw [Nat.sub_zero]; exact ht, rfl, by rw [Nat.sub_zero, List.nil_append],
        fun m' hm' => absurd hm' (Nat.not_lt_zero _), fun _ _ => rfl, by rw [e_fr],
        by rw [e_fr]; omega⟩
      · rw [e_pL, e_fr, e_mem]
        exact hcl.mono (by omega)
      · left; rw [e_pL]; exact hcl.1)
  rw [e_m, Nat.sub_zero] at hrun
  refine WP.of_execWithin hrun ?_
  obtain ⟨pre, L, U, hregs, -, -, -, -, -, -, -, hpre, hdec, hcells, hmem, hF0, hF1⟩ := hInv
  rw [Nat.sub_self, decodeF, List.append_nil] at hdec
  refine ⟨by unfold time; nlinarith, ?_, ⟨by rw [hdec, hpre]; exact hF0, fun a ha => ?_⟩, hF0,
    hF1, fun a ha => by rw [hmem a ha, e_mem], ?_, ?_, ?_, ?_, ?_⟩
  · rw [hregs res (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide), e_res]
  · rw [hdec] at ha ⊢
    rw [hpre] at ha
    exact hcells a ha
  · rw [hregs pcl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide), e_regs pcl (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  · rw [hregs nn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide), e_regs nn (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  · rw [hregs kk (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide), e_kk, hkk]
  · rw [hregs prad (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide), e_prad, hPR]
  · rw [hregs tt (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide), e_regs tt (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]

/-- **Decoding on renamed registers.** -/
theorem exec_rename {r w : ℕ} (g : Fin 29 → Fin r) (hg : g.Injective) (x : Data r)
    {L₀ : List ℕ} {k t f : ℕ} (hf : x.regs (g frontier) = f) (hnn : x.regs (g nn) = L₀.length)
    (hkk : x.regs (g kk) = k) (htt : x.regs (g tt) = t) (ht : t < L₀.length.descFactorial k)
    (hcl : WordsAt x.mem (x.regs (g pcl)) L₀ f)
    (hrad : WordsAt x.mem (x.regs (g prad)) ((List.range (k + 1)).map (radF L₀.length k)) f)
    (hfit : Fits w (f + k + k * L₀.length + L₀.length + t + 2)) :
    ∃ y, ExecWithin w (program.rename g) x y (time k L₀.length) ∧ y.regs (g res) = f ∧
      WordsAt y.mem f (decodeF k L₀ t) (y.regs (g frontier)) ∧ f + k ≤ y.regs (g frontier) ∧
      y.regs (g frontier) ≤ f + k + k * L₀.length ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs (g pcl) = x.regs (g pcl) ∧ y.regs (g nn) = x.regs (g nn) ∧
      y.regs (g kk) = x.regs (g kk) ∧ y.regs (g prad) = x.regs (g prad) ∧
      y.regs (g tt) = x.regs (g tt) ∧ ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec (x.comap g) hf hnn hkk htt ht hcl hrad hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, hframe⟩

end DecodeW

/-! ### The stars of a list of pivots: `StarsW` -/

/-- A list of lists of vectors stays valid when the bound is raised. -/
theorem vecListListAt_mono {w : ℕ} {m : ℕ → ℕ} {p f f' : ℕ} {Us : List (List (Vec n))}
    (h : DichotomyW.VecListListAt w m p Us f) (hf : f ≤ f') :
    DichotomyW.VecListListAt w m p Us f' :=
  ⟨by have := h.1; omega, h.2.1, fun i hi => Proj.vecListAt_mono (h.2.2 i hi) hf⟩

namespace StarsW

open ShellW

/-- Bank register `FilterW.pv` (`StarW`). -/
abbrev sPv : Fin 120 := 87
/-- Bank register `FilterW.pt` (`StarW`). -/
abbrev sPt : Fin 120 := 88
/-- Bank register `FilterW.pa` (`StarW`). -/
abbrev sPa : Fin 120 := 89
/-- Bank register `FilterW.piv` (`StarW`). -/
abbrev sPiv : Fin 120 := 90
/-- Bank register `FilterW.beta` (`StarW`). -/
abbrev sBeta : Fin 120 := 92
/-- Bank register `FilterW.frontier` (`StarW`). -/
abbrev sFrontier : Fin 120 := 93
/-- Bank register `FilterW.res` (`StarW`). -/
abbrev sRes : Fin 120 := 94
/-- Bank register `ConcatW.pa`. -/
abbrev cPa : Fin 120 := 7
/-- Bank register `ConcatW.pb`. -/
abbrev cPb : Fin 120 := 8
/-- Bank register `ConcatW.frontier`. -/
abbrev cFrontier : Fin 120 := 9
/-- Bank register `ConcatW.res`. -/
abbrev cRes : Fin 120 := 10
/-- Bank register `ChainToArray.hd`. -/
abbrev aHd : Fin 120 := 0
/-- Bank register `ChainToArray.cnt`. -/
abbrev aCnt : Fin 120 := 1
/-- Bank register `ChainToArray.frontier`. -/
abbrev aFrontier : Fin 120 := 2
/-- Input: the points `X` (`VecListAt`; preserved). -/
abbrev pv : Fin 120 := 104
/-- Input: the correlation table of `X` (preserved). -/
abbrev pt : Fin 120 := 105
/-- Input: the threshold `s` (`RatAt`; preserved). -/
abbrev ps : Fin 120 := 106
/-- Input: the indices `I` of the pivots in `X` (`WordsAt`; preserved). -/
abbrev pidx : Fin 120 := 107
/-- Input: `|I|` (preserved). -/
abbrev kk : Fin 120 := 108
/-- The radix (preserved). -/
abbrev beta : Fin 120 := 109
/-- The frontier. -/
abbrev frontier : Fin 120 := 110
/-- Output: the list of the stars (`VecListListAt`). -/
abbrev resL : Fin 120 := 111
/-- Output: the concatenated stars (`VecListAt`). -/
abbrev resC : Fin 120 := 112
/-- Constant one. -/
abbrev one : Fin 120 := 113
/-- The loop index. -/
abbrev i : Fin 120 := 114
/-- Scratch. -/
abbrev t : Fin 120 := 115
/-- Scratch address. -/
abbrev s : Fin 120 := 116
/-- Constant zero. -/
abbrev zero : Fin 120 := 117
/-- The dimension of the points. -/
abbrev nd : Fin 120 := 118
/-- The newest node of the chain of stars. -/
abbrev hd : Fin 120 := 119

/-- One pivot `X[I[i]]`: its star (`StarW`), pushed on the chain of stars, and appended to the
concatenated stars (`ConcatW`). -/
def body : Code .standard 120 := ram[
  t ← pidx + i; t ← *t;
  sPv ← pv; sPt ← pt; sPa ← ps; sPiv ← t; sBeta ← beta; sFrontier ← frontier;
  ⟪StarW.program.rename (natBank (by norm_num))⟫;
  t ← sRes; frontier ← sFrontier;
  *frontier ← t; s ← frontier + one; *s ← hd; hd ← frontier; frontier ← s + one;
  cPa ← resC; cPb ← t; cFrontier ← frontier;
  ⟪Step5CoW.ConcatW.program.rename (natBank (by norm_num))⟫;
  resC ← cRes; frontier ← cFrontier;
  i ← i + one ]

/-- **The stars of the pivots `X[I[0]], X[I[1]], …`**: the empty concatenation, `body` for every
pivot, then the list of the stars from the chain (a header and `ChainToArray`). -/
def program : Code .standard 120 := ram[
  one ← #1; zero ← #0; nd ← pv + one; nd ← *nd;
  resC ← frontier; *resC ← zero; t ← resC + one; *t ← nd; t ← t + one; frontier ← t;
  hd ← #0; i ← #0;
  while i < kk do [ ⟪body⟫ ];
  resL ← frontier; *resL ← kk; t ← resL + one; frontier ← t;
  aHd ← hd; aCnt ← kk; aFrontier ← frontier;
  ⟪DichotomyW.ChainToArray.program.rename (natBank (by norm_num))⟫;
  frontier ← aFrontier ]

/-- The instruction bound of one pivot, for `A` points of dimension `n`, `k` pivots and the digit
bounds `ℓ`, `L` of `StarW`. -/
def bodyTime (n A k ℓ L : ℕ) : ℕ :=
  StarW.time n A ℓ L + Step5CoW.ConcatW.time (k * (A + 1)) (A + 1) + 30

/-- The cells added by one pivot: the star, the chain node and the concatenation. -/
def stepGrow (A k : ℕ) : ℕ := A + 5 + Step5CoW.ConcatW.alloc (k * (A + 1)) (A + 1)

/-- The cells needed at one pivot. -/
def stepAlloc (A k ℓ L : ℕ) : ℕ := StarW.alloc A ℓ L + stepGrow A k

/-- The instruction bound. -/
def time (n A k ℓ L : ℕ) : ℕ := k * (bodyTime n A k ℓ L + 2) + DichotomyW.ChainToArray.time k + 30

/-- The cells allocated. -/
def alloc (A k ℓ L : ℕ) : ℕ := 2 * k + 6 + k * stepAlloc A k ℓ L

/-- The pivots of the indices `I`. -/
abbrev pivs (X : List (Vec n)) (I : List ℕ) : List (Vec n) := I.map fun j => X.getD j 0

/-- The pivots of one more index. -/
theorem pivs_take_succ (X : List (Vec n)) {I : List ℕ} {J : ℕ} (hJ : J < I.length) :
    pivs X (I.take (J + 1)) = pivs X (I.take J) ++ [X.getD (I.getD J 0) 0] := by
  show (I.take (J + 1)).map _ = (I.take J).map _ ++ _
  rw [List.take_succ_eq_append_getElem hJ, List.map_append, List.map_singleton,
    List.getD_eq_getElem _ _ hJ]

/-- The concatenated stars of the pivots of the first `J` indices have at most `J (|X| + 1)`
points. -/
theorem length_starsOfF_pivs_le (G : Matrix (Fin n) (Fin n) ℚ) (X : List (Vec n)) (rho2 s' : ℚ)
    (I : List ℕ) (J : ℕ) :
    (starsOfF G X rho2 s' (pivs X (I.take J))).length ≤ I.length * (X.length + 1) := by
  refine (Step5CoW.length_starsOfF_le _).trans (Nat.mul_le_mul_right _ ?_)
  simp only [List.length_map, List.length_take]
  omega

/-- The invariant after the pivots `I[0], …, I[J - 1]`. -/
def Inv (w : ℕ) (x₀ : Data 120) (G : Matrix (Fin n) (Fin n) ℚ) (X : List (Vec n)) (rho2 s' : ℚ)
    (I : List ℕ) (f J : ℕ) (y : Data 120) : Prop :=
  (∀ q : Fin 120, 104 ≤ q.val → q ≠ t → q ≠ s → q ≠ resC → q ≠ frontier → q ≠ i → q ≠ hd →
      y.regs q = x₀.regs q) ∧
    VecListAt w y.mem (y.regs resC) (starsOfF G X rho2 s' (pivs X (I.take J))).get
      (y.regs frontier) ∧
    (∃ v : ℕ → ℕ, DichotomyW.ChainAt y.mem J (y.regs hd) v (y.regs frontier) ∧
      ∀ e < J, VecListAt w y.mem (v e) (starF G X rho2 s' (X.getD (I.getD e 0) 0)).get
        (y.regs frontier)) ∧
    (∀ a < f, y.mem a = x₀.mem a) ∧ f + 2 ≤ y.regs frontier ∧
    y.regs frontier ≤ f + 2 + J * stepGrow X.length I.length

set_option maxHeartbeats 3200000 in
/-- **One pivot.** -/
theorem body_exec {w : ℕ} (hw : 2 ≤ w) (x₀ : Data 120) {G : Matrix (Fin n) (Fin n) ℚ}
    {X : List (Vec n)} {rho2 s' : ℚ} {I : List ℕ} {f PI PV PT PS ℓ L : ℕ}
    (hpidx : x₀.regs pidx = PI) (hI : WordsAt x₀.mem PI I f) (hIX : ∀ j ∈ I, j < X.length)
    (hbeta : x₀.regs beta = radix w) (hone : x₀.regs one = 1)
    (hpv : x₀.regs pv = PV) (hpt : x₀.regs pt = PT) (hps : x₀.regs ps = PS)
    (hX : VecListAt w x₀.mem PV X.get f) (hT : RatTableAt w x₀.mem PT (corrTable G X rho2) f)
    (hs : RatAt w x₀.mem PS s' f)
    (hXd : ∀ v ∈ X, ∀ k, ratDigits w (v k) ≤ ℓ) (hsd : ratDigits w s' ≤ L)
    (hTd : ∀ z ∈ X, ∀ x' ∈ X, ratDigits w (corrF G rho2 z x') ≤ L)
    (hfit : Fits w (f + alloc X.length I.length ℓ L)) (y : Data 120)
    (hy : Inv w x₀ G X rho2 s' I f (y.regs i) y) (hlt : y.regs i < I.length) :
    ∃ z, ExecWithin w body y z (bodyTime n X.length I.length ℓ L) ∧
      Inv w x₀ G X rho2 s' I f (y.regs i + 1) z ∧ z.regs i = y.regs i + 1 := by
  obtain ⟨J, hJ⟩ : ∃ J, y.regs i = J := ⟨_, rfl⟩
  rw [hJ] at hy hlt ⊢
  obtain ⟨hregs, hcat, ⟨v, hch, hst⟩, hmem, hF0, hF1⟩ := hy
  have rg : ∀ q : Fin 120, 104 ≤ q.val → q ≠ t → q ≠ s → q ≠ resC → q ≠ frontier → q ≠ i →
      q ≠ hd → y.regs q = x₀.regs q := hregs
  have r_pidx : y.regs pidx = PI := by
    rw [rg pidx (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), hpidx]
  have r_pv : y.regs pv = PV := by
    rw [rg pv (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), hpv]
  have r_pt : y.regs pt = PT := by
    rw [rg pt (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), hpt]
  have r_ps : y.regs ps = PS := by
    rw [rg ps (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), hps]
  have r_beta : y.regs beta = radix w := by
    rw [rg beta (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), hbeta]
  have r_one : y.regs one = 1 := by
    rw [rg one (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), hone]
  obtain ⟨F, hFe⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
  obtain ⟨PC, hPC⟩ : ∃ p, y.regs resC = p := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ p, y.regs hd = p := ⟨_, rfl⟩
  rw [hFe, hPC] at hcat
  rw [hFe, hH] at hch
  rw [hFe] at hst hF0 hF1
  have hPI : PI + I.length ≤ f := hI.1
  have hIJ : y.mem (PI + J) = I.getD J 0 := by rw [hmem _ (by omega), hI.2 J hlt]
  obtain ⟨jx, hjx⟩ : ∃ j, I.getD J 0 = j := ⟨_, rfl⟩
  rw [hjx] at hIJ
  have hjxX : jx < X.length := by
    rw [← hjx, List.getD_eq_getElem _ _ hlt]; exact hIX _ (List.getElem_mem hlt)
  have hstepG : F + stepAlloc X.length I.length ℓ L ≤ f + alloc X.length I.length ℓ L := by
    have h₁ : J * stepGrow X.length I.length ≤ J * stepAlloc X.length I.length ℓ L :=
      Nat.mul_le_mul_left _ (by unfold stepAlloc; omega)
    have h₂ : (J + 1) * stepAlloc X.length I.length ℓ L ≤
        I.length * stepAlloc X.length I.length ℓ L := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, Nat.one_mul] at h₂
    unfold alloc
    omega
  have hSA : stepAlloc X.length I.length ℓ L =
      StarW.alloc X.length ℓ L + (X.length + 5 +
        Step5CoW.ConcatW.alloc (I.length * (X.length + 1)) (X.length + 1)) := rfl
  have fPI : Fits w (PI + J) := hfit.of_le (by omega)
  unfold body
  wram_exec [r_pidx, hJ, hIJ, r_pv, r_pt, r_ps, r_beta, hFe]
  refine WP.name fun x₁ hx₁ => ?_
  obtain ⟨e₁, e₂, e₃, e₄, e₅, e₆, em₁, k₁⟩ : x₁.regs sPv = PV ∧ x₁.regs sPt = PT ∧
      x₁.regs sPa = PS ∧ x₁.regs sPiv = jx ∧ x₁.regs sBeta = radix w ∧ x₁.regs sFrontier = F ∧
      x₁.mem = y.mem ∧ (∀ q : Fin 120, 104 ≤ q.val → q ≠ t → x₁.regs q = y.regs q) := by
    subst hx₁
    exact ⟨by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp, rfl,
      fun q hq h₁ => by
        have n₁ : q ≠ sPv := RatVec.fin_ne_of_lt hq (by decide)
        have n₂ : q ≠ sPt := RatVec.fin_ne_of_lt hq (by decide)
        have n₃ : q ≠ sPa := RatVec.fin_ne_of_lt hq (by decide)
        have n₄ : q ≠ sPiv := RatVec.fin_ne_of_lt hq (by decide)
        have n₅ : q ≠ sBeta := RatVec.fin_ne_of_lt hq (by decide)
        have n₆ : q ≠ sFrontier := RatVec.fin_ne_of_lt hq (by decide)
        wram_simp⟩
  clear hx₁
  have hXF : VecListAt w x₁.mem PV X.get F := by
    rw [em₁]; exact Proj.vecListAt_mono (hX.mono_mem fun a ha => hmem a ha) (by omega)
  have hTF : RatTableAt w x₁.mem PT (corrTable G X rho2) F := by
    rw [em₁]; exact (hT.mono_mem fun a ha => hmem a ha).mono (by omega)
  have hsF : RatAt w x₁.mem PS s' F := by
    rw [em₁]; exact (hs.mono_mem fun a ha => hmem a ha).mono (by omega)
  wram_call (StarW.exec hw (x₁.comap (natBank (k := 104) (n := 120) (by norm_num))) (G := G)
      (X := X) (rho2 := rho2) (s := s') (i := jx) (f := F) (ℓ := ℓ) (L := L) hjxX
      (by show x₁.regs sBeta = radix w; exact e₅) (by show x₁.regs sFrontier = F; exact e₆)
      (by show x₁.regs sPiv = jx; exact e₄)
      (by show VecListAt w x₁.mem (x₁.regs sPv) X.get F; rw [e₁]; exact hXF)
      (by show RatTableAt w x₁.mem (x₁.regs sPt) (corrTable G X rho2) F; rw [e₂]; exact hTF)
      (by show RatAt w x₁.mem (x₁.regs sPa) s' F; rw [e₃]; exact hsF)
      hXd hsd (hTd _ (List.getElem_mem hjxX)) (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₁ ⟨⟨hres₁, hS₁, -, hfr₁, hm₁, -, -, -, -, -⟩, hout₁⟩
  have hres₁' : y₁.regs sRes = F := hres₁
  have hfr₁' : y₁.regs sFrontier = F + X.length + 3 := hfr₁
  have hS₁' : VecListAt w y₁.mem F (starF G X rho2 s' X[jx]).get (F + X.length + 3) := by
    have := hS₁; rw [show y₁.regs (natBank _ FilterW.frontier) = y₁.regs sFrontier from rfl,
      hfr₁'] at this; exact this
  have o₁ : ∀ q : Fin 120, 104 ≤ q.val → y₁.regs q = x₁.regs q := fun q hq =>
    hout₁ q (natBank_ne _ hq)
  have y₁r : ∀ q : Fin 120, 104 ≤ q.val → q ≠ t → y₁.regs q = y.regs q := fun q hq h₁ => by
    rw [o₁ q hq, k₁ q hq h₁]
  have y₁one : y₁.regs one = 1 := by rw [y₁r one (by decide) (by decide), r_one]
  have y₁hd : y₁.regs hd = H := by rw [y₁r hd (by decide) (by decide), hH]
  have y₁C : y₁.regs resC = PC := by rw [y₁r resC (by decide) (by decide), hPC]
  have fN : Fits w (F + X.length + 3) := hfit.of_le (by unfold StarW.alloc at hSA; omega)
  have fN1 : Fits w (F + X.length + 3 + 1) := hfit.of_le (by omega)
  have fN2 : Fits w (F + X.length + 3 + 1 + 1) := hfit.of_le (by omega)
  wram_exec [hres₁', hfr₁', y₁one, y₁hd, y₁C]
  refine WP.name fun x₂ hx₂ => ?_
  set G₁ := F + X.length + 3 with hG₁
  obtain ⟨f₁, f₂, f₃, em₂, k₂⟩ : x₂.regs cPa = PC ∧ x₂.regs cPb = F ∧ x₂.regs cFrontier = G₁ + 2 ∧
      x₂.mem = Function.update (Function.update y₁.mem G₁ F) (G₁ + 1) H ∧
      (∀ q : Fin 120, 104 ≤ q.val → q ≠ t → q ≠ s → q ≠ hd → q ≠ frontier →
        x₂.regs q = y₁.regs q) := by
    subst hx₂
    exact ⟨by wram_simp, by wram_simp, by wram_simp, rfl, fun q hq h₁ h₂ h₃ h₄ => by
        have n₁ : q ≠ cPa := RatVec.fin_ne_of_lt hq (by decide)
        have n₂ : q ≠ cPb := RatVec.fin_ne_of_lt hq (by decide)
        have n₃ : q ≠ cFrontier := RatVec.fin_ne_of_lt hq (by decide)
        wram_simp⟩
  have x₂t : x₂.regs t = F := by subst hx₂; wram_simp
  have x₂hd : x₂.regs hd = G₁ := by subst hx₂; wram_simp
  have x₂fr : x₂.regs frontier = G₁ + 2 := by subst hx₂; wram_simp
  have hm₂ : ∀ a < G₁, x₂.mem a = y₁.mem a := fun a ha => by
    rw [em₂, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
  have hm₁₂ : ∀ a < F, x₂.mem a = y.mem a := fun a ha => by
    rw [hm₂ a (by omega), hm₁ a ha, em₁]
  have hcat₂ : VecListAt w x₂.mem PC (starsOfF G X rho2 s' (pivs X (I.take J))).get (G₁ + 2) :=
    Proj.vecListAt_mono (hcat.mono_mem hm₁₂) (by omega)
  have hS₂ : VecListAt w x₂.mem F (starF G X rho2 s' X[jx]).get (G₁ + 2) :=
    Proj.vecListAt_mono (hS₁'.mono_mem hm₂) (by omega)
  clear hx₂
  have hlenA := length_starsOfF_pivs_le G X rho2 s' I J
  have hlenB : (starF G X rho2 s' X[jx]).length ≤ X.length + 1 := Step5CoW.length_starF_le _
  have hCA : Step5CoW.ConcatW.alloc (starsOfF G X rho2 s' (pivs X (I.take J))).length
      (starF G X rho2 s' X[jx]).length ≤
      Step5CoW.ConcatW.alloc (I.length * (X.length + 1)) (X.length + 1) := by
    unfold Step5CoW.ConcatW.alloc; omega
  wram_call (Step5CoW.ConcatW.exec (x₂.comap (natBank (k := 16) (n := 120) (by norm_num)))
      (A := starsOfF G X rho2 s' (pivs X (I.take J))) (B := starF G X rho2 s' X[jx])
      (f := G₁ + 2) (w := w) (by show x₂.regs cFrontier = G₁ + 2; exact f₃)
      (by show VecListAt w x₂.mem (x₂.regs cPa) _ (G₁ + 2); rw [f₁]; exact hcat₂)
      (by show VecListAt w x₂.mem (x₂.regs cPb) _ (G₁ + 2); rw [f₂]; exact hS₂)
      (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₂ ⟨⟨hres₂, hC₂, hfr₂, hm₃, -, -⟩, hout₂⟩
  have hres₂' : y₂.regs cRes = G₁ + 2 := hres₂
  have hfr₂' : y₂.regs cFrontier = G₁ + 2 + Step5CoW.ConcatW.alloc
      (starsOfF G X rho2 s' (pivs X (I.take J))).length (starF G X rho2 s' X[jx]).length := hfr₂
  have o₂ : ∀ q : Fin 120, 104 ≤ q.val → y₂.regs q = x₂.regs q := fun q hq =>
    hout₂ q (natBank_ne _ (by omega))
  have y₂one : y₂.regs one = 1 := by
    rw [o₂ one (by decide), k₂ one (by decide) (by decide) (by decide) (by decide) (by decide),
      y₁one]
  have y₂i : y₂.regs i = J := by
    rw [o₂ i (by decide), k₂ i (by decide) (by decide) (by decide) (by decide) (by decide),
      y₁r i (by decide) (by decide), hJ]
  have fJ1 : Fits w (J + 1) := hfit.of_le (by unfold alloc; omega)
  have hC₂' : VecListAt w y₂.mem (G₁ + 2)
      (starsOfF G X rho2 s' (pivs X (I.take J)) ++ starF G X rho2 s' X[jx]).get
      (G₁ + 2 + Step5CoW.ConcatW.alloc (starsOfF G X rho2 s' (pivs X (I.take J))).length
        (starF G X rho2 s' X[jx]).length) := by
    have := hC₂
    rw [show y₂.regs (natBank _ Step5CoW.ConcatW.frontier) = y₂.regs cFrontier from rfl,
      hfr₂'] at this
    exact this
  have hCT : Step5CoW.ConcatW.time (starsOfF G X rho2 s' (pivs X (I.take J))).length
      (starF G X rho2 s' X[jx]).length ≤
      Step5CoW.ConcatW.time (I.length * (X.length + 1)) (X.length + 1) := by
    unfold Step5CoW.ConcatW.time; omega
  have hSG : X.length + 5 + Step5CoW.ConcatW.alloc (starsOfF G X rho2 s' (pivs X (I.take J))).length
      (starF G X rho2 s' X[jx]).length ≤ stepGrow X.length I.length := by
    unfold stepGrow; omega
  wram_exec [hres₂', hfr₂', y₂one, y₂i]
  have hX' : X[jx] = X.getD (I.getD J 0) 0 := by rw [hjx, List.getD_eq_getElem _ _ hjxX]
  have hmem3 : ∀ a < G₁ + 2, y₂.mem a = x₂.mem a := hm₃
  have hmy : ∀ a < F, y₂.mem a = y.mem a := fun a ha => by rw [hmem3 a (by omega), hm₁₂ a ha]
  refine ⟨by unfold bodyTime; omega, ⟨fun q hq h₁ h₂ h₃ h₄ h₅ h₆ => ?_, ?_, ⟨Function.update v J F,
    ?_, fun e he => ?_⟩, fun a ha => ?_, ?_, ?_⟩, by wram_simp⟩
  · wram_simp
    rw [o₂ q hq, k₂ q hq h₁ h₂ h₆ h₄, y₁r q hq h₁, rg q hq h₁ h₂ h₃ h₄ h₅ h₆]
  · wram_simp
    rw [pivs_take_succ X hlt, starsOfF_append_singleton, ← hX']
    exact hC₂'
  · wram_simp
    rw [show y₂.regs hd = G₁ by rw [o₂ hd (by decide), x₂hd]]
    refine ((hch.push (G := G₁) (F' := G₁ + 2) (by omega) hm₁₂ ?_ ?_ (by omega)).mono_mem
      fun a ha => hmem3 a ha).mono (Nat.le_add_right _ _)
    · rw [em₂, Function.update_of_ne (by omega), Function.update_self]
    · rw [em₂, Function.update_self]
  · wram_simp
    by_cases heJ : e = J
    · subst heJ
      rw [Function.update_self, ← hX']
      exact Proj.vecListAt_mono (hS₂.mono_mem fun a ha => hmem3 a ha) (by omega)
    · rw [Function.update_of_ne heJ]
      exact Proj.vecListAt_mono ((hst e (by omega)).mono_mem hmy) (by omega)
  · wram_simp
    rw [hmy a (by omega), hmem a ha]
  · wram_simp; omega
  · wram_simp
    have := Nat.add_mul J 1 (stepGrow X.length I.length)
    rw [Nat.one_mul] at this
    omega

set_option maxHeartbeats 3200000 in
/-- **The stars of a list of pivots on the word RAM.** For points `X` at `pv` (`VecListAt`), their
correlation table at `pt` and a threshold `s'` at `ps`, and indices `I` of pivots in `X` at `pidx`
(`WordsAt`, `|I|` in `kk`), all below the frontier `f`, the program writes the list of the stars
`starF G X ρ s' X[I[i]]` (`VecListListAt`, address in `resL`) and their concatenation
`starsOfF G X ρ s' (pivs X I)` (`VecListAt`, address in `resC`), within `time` instructions and
`alloc` cells. Memory below `f` and the inputs are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 120) {G : Matrix (Fin n) (Fin n) ℚ}
    {X : List (Vec n)} {rho2 s' : ℚ} {I : List ℕ} {f ℓ L : ℕ}
    (hbeta : x.regs beta = radix w) (hf : x.regs frontier = f)
    (hX : VecListAt w x.mem (x.regs pv) X.get f)
    (hT : RatTableAt w x.mem (x.regs pt) (corrTable G X rho2) f)
    (hs : RatAt w x.mem (x.regs ps) s' f) (hI : WordsAt x.mem (x.regs pidx) I f)
    (hkk : x.regs kk = I.length) (hIX : ∀ j ∈ I, j < X.length)
    (hXd : ∀ v ∈ X, ∀ k, ratDigits w (v k) ≤ ℓ) (hsd : ratDigits w s' ≤ L)
    (hTd : ∀ z ∈ X, ∀ x' ∈ X, ratDigits w (corrF G rho2 z x') ≤ L)
    (hfit : Fits w (f + alloc X.length I.length ℓ L)) :
    ∃ y, ExecWithin w program x y (time n X.length I.length ℓ L) ∧
      DichotomyW.VecListListAt w y.mem (y.regs resL) ((pivs X I).map (starF G X rho2 s'))
        (y.regs frontier) ∧
      VecListAt w y.mem (y.regs resC) (starsOfF G X rho2 s' (pivs X I)).get (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc X.length I.length ℓ L ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs pv = x.regs pv ∧ y.regs pt = x.regs pt ∧
      y.regs ps = x.regs ps ∧ y.regs pidx = x.regs pidx ∧ y.regs kk = x.regs kk ∧
      y.regs beta = x.regs beta := by
  obtain ⟨PV, hPV⟩ : ∃ p, x.regs pv = p := ⟨_, rfl⟩
  obtain ⟨PT, hPT⟩ : ∃ p, x.regs pt = p := ⟨_, rfl⟩
  obtain ⟨PS, hPS⟩ : ∃ p, x.regs ps = p := ⟨_, rfl⟩
  obtain ⟨PI, hPI⟩ : ∃ p, x.regs pidx = p := ⟨_, rfl⟩
  rw [hPV] at hX
  rw [hPT] at hT
  rw [hPS] at hs
  rw [hPI] at hI
  have hX' := hX
  obtain ⟨hXf, -, hXk, -⟩ := hX'
  have hal : alloc X.length I.length ℓ L = 2 * I.length + 6 + I.length *
      stepAlloc X.length I.length ℓ L := rfl
  have h1 : Fits w 1 := hfit.of_le (by omega)
  have h0 : Fits w 0 := hfit.of_le (by omega)
  have fP1 : Fits w (PV + 1) := hfit.of_le (by omega)
  have ff1 : Fits w (f + 1) := hfit.of_le (by omega)
  have ff2 : Fits w (f + 1 + 1) := hfit.of_le (by omega)
  unfold program
  wram_exec [hPV, hXk, hf]
  refine WP.name fun x₀ hx₀ => ?_
  have e_regs : ∀ q : Fin 120, 104 ≤ q.val → q ≠ one → q ≠ zero → q ≠ nd → q ≠ resC → q ≠ t →
      q ≠ frontier → q ≠ hd → q ≠ i → x₀.regs q = x.regs q := by
    intro q _ h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈; subst hx₀; wram_simp
  have e_resC : x₀.regs resC = f := by subst hx₀; wram_simp [hf]
  have e_fr : x₀.regs frontier = f + 2 := by subst hx₀; wram_simp [hf]
  have e_one : x₀.regs one = 1 := by subst hx₀; wram_simp
  have e_i : x₀.regs i = 0 := by subst hx₀; wram_simp
  have e_m0 : x₀.mem f = 0 := by subst hx₀; wram_simp
  have e_m1 : x₀.mem (f + 1) = n := by subst hx₀; wram_simp
  have e_mem : ∀ a < f, x₀.mem a = x.mem a := fun a ha => by
    have : a ≠ f := by omega
    have : a ≠ f + 1 := by omega
    subst hx₀; wram_simp
  have r_kk : x₀.regs kk = I.length := by
    rw [e_regs kk (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide), hkk]
  obtain ⟨y, hrun, hInv, -⟩ := ExecWithin.loop_count (index := i) (limit := kk)
    (N := I.length) (T := bodyTime n X.length I.length ℓ L) (body := body) (x := x₀)
    (Inv w x₀ G X rho2 s' I f)
    (fun z hz => by
      rw [hz.1 kk (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide), r_kk])
    (body_exec hw x₀ (PI := PI)
      (by rw [e_regs pidx (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide), hPI])
      (hI.mono_mem fun a ha => e_mem a ha) hIX
      (by rw [e_regs beta (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide), hbeta]) e_one
      (by rw [e_regs pv (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide), hPV])
      (by rw [e_regs pt (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide), hPT])
      (by rw [e_regs ps (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide), hPS])
      (hX.mono_mem fun a ha => e_mem a ha) (hT.mono_mem fun a ha => e_mem a ha)
      (hs.mono_mem fun a ha => e_mem a ha) hXd hsd hTd hfit)
    (by rw [e_i]; omega)
    (by
      rw [e_i]
      refine ⟨fun _ _ _ _ _ _ _ _ => rfl, ?_, ⟨fun _ => 0, trivial,
        fun e he => absurd he (Nat.not_lt_zero _)⟩, fun _ _ => rfl, by rw [e_fr],
        by rw [e_fr]; omega⟩
      rw [e_resC, e_fr, show starsOfF G X rho2 s' (pivs X (I.take 0)) = [] by
        simp [starsOfF, pivs]]
      exact ⟨by simp, by simpa using e_m0, e_m1, fun j => j.elim0⟩)
  rw [e_i, Nat.sub_zero] at hrun
  refine WP.of_execWithin hrun ?_
  obtain ⟨hregs, hcat, ⟨v, hch, hst⟩, hmem, hF0, hF1⟩ := hInv
  rw [List.take_length] at hcat
  obtain ⟨F, hFe⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ p, y.regs hd = p := ⟨_, rfl⟩
  rw [hFe] at hcat hst hF0 hF1
  rw [hFe, hH] at hch
  have hkF : I.length * stepGrow X.length I.length ≤ I.length * stepAlloc X.length I.length ℓ L :=
    Nat.mul_le_mul_left _ (by unfold stepAlloc; omega)
  have y_kk : y.regs kk = I.length := by
    rw [hregs kk (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), r_kk]
  have y_one : y.regs one = 1 := by
    rw [hregs one (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), e_one]
  have fF1 : Fits w (F + 1) := hfit.of_le (by omega)
  wram_exec [hFe, y_kk, y_one, hH]
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : x₂.mem = Function.update y.mem F I.length := by subst hx₂; rfl
  obtain ⟨g₁, g₂, g₃⟩ : x₂.regs aHd = H ∧ x₂.regs aCnt = I.length ∧ x₂.regs aFrontier = F + 1 := by
    subst hx₂; exact ⟨by wram_simp, by wram_simp, by wram_simp⟩
  have k₂ : ∀ q : Fin 120, 104 ≤ q.val → q ≠ resL → q ≠ t → q ≠ frontier →
      x₂.regs q = y.regs q := by
    intro q hq h₁ h₂ h₃
    have n₁ : q ≠ aHd := RatVec.fin_ne_of_lt hq (by decide)
    have n₂ : q ≠ aCnt := RatVec.fin_ne_of_lt hq (by decide)
    have n₃ : q ≠ aFrontier := RatVec.fin_ne_of_lt hq (by decide)
    subst hx₂; wram_simp
  have x₂resL : x₂.regs resL = F := by subst hx₂; wram_simp
  have hm₂ : ∀ a < F, x₂.mem a = y.mem a := fun a ha => by
    rw [em₂, Function.update_of_ne (by omega)]
  have hch₂ : DichotomyW.ChainAt x₂.mem I.length H v (F + 1) := (hch.mono_mem hm₂).mono (by omega)
  clear hx₂
  wram_call (DichotomyW.ChainToArray.exec (x₂.comap (natBank (k := 10) (n := 120) (by norm_num)))
      (v := v) (h := H) (N := I.length) (f := F + 1) (w := w)
      (by show x₂.regs aHd = H; exact g₁) (by show x₂.regs aCnt = I.length; exact g₂)
      (by show x₂.regs aFrontier = F + 1; exact g₃) hch₂ (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₂ ⟨⟨-, hfr₂, hcells₂, hm₃⟩, hout₂⟩
  have hfr₂' : y₂.regs aFrontier = F + 1 + I.length := hfr₂
  have o₂ : ∀ q : Fin 120, 104 ≤ q.val → y₂.regs q = x₂.regs q := fun q hq =>
    hout₂ q (natBank_ne _ (by omega))
  have y₂resL : y₂.regs resL = F := by rw [o₂ resL (by decide), x₂resL]
  have y₂resC : y₂.regs resC = y.regs resC := by
    rw [o₂ resC (by decide), k₂ resC (by decide) (by decide) (by decide) (by decide)]
  have hmy : ∀ a < F, y₂.mem a = y.mem a := fun a ha => by rw [hm₃ a (by omega), hm₂ a ha]
  wram_exec [hfr₂']
  have hpre : ∀ q : Fin 120, q ≠ one → q ≠ zero → q ≠ nd → q ≠ resC → q ≠ t → q ≠ frontier →
      q ≠ hd → q ≠ i → q ≠ resL → q ≠ s → 104 ≤ q.val → y₂.regs q = x.regs q := by
    intro q h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ hq
    rw [o₂ q hq, k₂ q hq h₉ h₅ h₆, hregs q hq h₅ h₁₀ h₄ h₆ h₈ h₇,
      e_regs q hq h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈]
  refine ⟨by unfold time; omega, ?_, ?_, by wram_simp; omega, by wram_simp; omega,
    fun a ha => by wram_simp; rw [hmy a (by omega), hmem a ha, e_mem a ha], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · wram_simp
    rw [y₂resL]
    refine ⟨by simp, ?_, fun i' hi' => ?_⟩
    · rw [hm₃ F (by omega), em₂, Function.update_self]; simp
    · simp only [List.length_map] at hi'
      rw [hcells₂ i' hi', List.get_eq_getElem, List.getElem_map, List.getElem_map]
      have h₁ := hst i' hi'
      rw [List.getD_eq_getElem _ _ hi'] at h₁
      exact Proj.vecListAt_mono (h₁.mono_mem hmy) (by omega)
  · wram_simp
    rw [y₂resC]
    exact Proj.vecListAt_mono (hcat.mono_mem hmy) (by omega)
  · wram_simp; exact hpre pv (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · wram_simp; exact hpre pt (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · wram_simp; exact hpre ps (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · wram_simp; exact hpre pidx (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · wram_simp; exact hpre kk (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · wram_simp; exact hpre beta (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- **The stars on renamed registers.** -/
theorem exec_rename {r w : ℕ} (g : Fin 120 → Fin r) (hg : g.Injective) (hw : 2 ≤ w) (x : Data r)
    {G : Matrix (Fin n) (Fin n) ℚ} {X : List (Vec n)} {rho2 s' : ℚ} {I : List ℕ} {f ℓ L : ℕ}
    (hbeta : x.regs (g beta) = radix w) (hf : x.regs (g frontier) = f)
    (hX : VecListAt w x.mem (x.regs (g pv)) X.get f)
    (hT : RatTableAt w x.mem (x.regs (g pt)) (corrTable G X rho2) f)
    (hs : RatAt w x.mem (x.regs (g ps)) s' f) (hI : WordsAt x.mem (x.regs (g pidx)) I f)
    (hkk : x.regs (g kk) = I.length) (hIX : ∀ j ∈ I, j < X.length)
    (hXd : ∀ v ∈ X, ∀ k, ratDigits w (v k) ≤ ℓ) (hsd : ratDigits w s' ≤ L)
    (hTd : ∀ z ∈ X, ∀ x' ∈ X, ratDigits w (corrF G rho2 z x') ≤ L)
    (hfit : Fits w (f + alloc X.length I.length ℓ L)) :
    ∃ y, ExecWithin w (program.rename g) x y (time n X.length I.length ℓ L) ∧
      DichotomyW.VecListListAt w y.mem (y.regs (g resL)) ((pivs X I).map (starF G X rho2 s'))
        (y.regs (g frontier)) ∧
      VecListAt w y.mem (y.regs (g resC)) (starsOfF G X rho2 s' (pivs X I)).get
        (y.regs (g frontier)) ∧
      f ≤ y.regs (g frontier) ∧ y.regs (g frontier) ≤ f + alloc X.length I.length ℓ L ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs (g pv) = x.regs (g pv) ∧
      y.regs (g pt) = x.regs (g pt) ∧ y.regs (g ps) = x.regs (g ps) ∧
      y.regs (g pidx) = x.regs (g pidx) ∧ y.regs (g kk) = x.regs (g kk) ∧
      y.regs (g beta) = x.regs (g beta) ∧ ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hbeta hf hX hT hs hI hkk hIX hXd hsd hTd hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, hframe⟩

end StarsW

/-! ### The records of the point filter of a tuple: `PivRecsW` -/

/-- The number of mark records. -/
theorem length_markRecordsF : ∀ (c : ℕ) (zs : List (Vec n)), (markRecordsF c zs).length = zs.length
  | _, [] => rfl
  | c, _ :: zs => by rw [markRecordsF, List.length_cons, List.length_cons, length_markRecordsF]

/-- The mark records: the entry `i` is `(c + i, [zs[i]])`. -/
theorem getElem_markRecordsF :
    ∀ {c : ℕ} {zs : List (Vec n)} {i : ℕ} (hi : i < (markRecordsF c zs).length),
      (markRecordsF c zs)[i] = (c + i, [zs[i]'(by rw [length_markRecordsF] at hi; exact hi)])
  | c, [], i, hi => absurd hi (by simp [markRecordsF])
  | c, z :: zs, 0, _ => by simp [markRecordsF]
  | c, z :: zs, i + 1, hi => by
    simp only [markRecordsF, List.getElem_cons_succ]
    rw [getElem_markRecordsF]
    simp [Nat.add_assoc, Nat.add_comm 1 i]

namespace PivRecsW

/-- Input: the records `S` (`RecordListAt`; preserved). -/
abbrev psr : Fin 20 := 0
/-- Input: the marks `zs` (`VecListAt`; preserved). -/
abbrev pz : Fin 20 := 1
/-- The frontier. -/
abbrev frontier : Fin 20 := 2
/-- Output: the address of the records `S ++ markRecordsF 1 zs`. -/
abbrev res : Fin 20 := 3
/-- Constant one. -/
abbrev one : Fin 20 := 4
/-- `|S|`. -/
abbrev ns : Fin 20 := 5
/-- `|zs|`. -/
abbrev nk : Fin 20 := 6
/-- The dimension of the marks. -/
abbrev nd : Fin 20 := 7
/-- The loop index. -/
abbrev i : Fin 20 := 8
/-- Scratch. -/
abbrev t : Fin 20 := 9
/-- Scratch address. -/
abbrev s : Fin 20 := 10
/-- The base of the mark records. -/
abbrev f0 : Fin 20 := 11
/-- Constant five. -/
abbrev five : Fin 20 := 12
/-- The color. -/
abbrev c : Fin 20 := 13
/-- `|S| + |zs|`. -/
abbrev tot : Fin 20 := 14
/-- Constant two. -/
abbrev two : Fin 20 := 15
/-- Constant three. -/
abbrev three : Fin 20 := 16
/-- The base of the current mark. -/
abbrev b : Fin 20 := 17

/-- One mark `zs[i]`: the one-vector list `[1, n, →zs[i]]` and the record `[1 + i, →list]`. -/
def mark : Code .standard 20 := ram[
  b ← frontier; *b ← one; s ← b + one; *s ← nd; s ← s + one; t ← pz + two; t ← t + i; t ← *t;
  *s ← t; s ← s + one; c ← i + one; *s ← c; s ← s + one; *s ← b; frontier ← s + one;
  i ← i + one ]

/-- One pointer of the output list. -/
def ptr : Code .standard 20 := ram[
  if i < ns then [ t ← psr + one; t ← t + i; t ← *t ]
  else [ t ← i - ns; t ← t * five; t ← f0 + t; t ← t + three ];
  s ← res + one; s ← s + i; *s ← t; i ← i + one ]

/-- **The records `S ++ markRecordsF 1 zs`**: the mark records at the frontier, then the list of
the pointers (those of `S`, then those of the marks). -/
def program : Code .standard 20 := ram[
  one ← #1; two ← #2; three ← #3; five ← #5; ns ← *psr; nk ← *pz; nd ← pz + one; nd ← *nd;
  f0 ← frontier; i ← #0;
  while i < nk do [ ⟪mark⟫ ];
  res ← frontier; tot ← ns + nk; *res ← tot; i ← #0;
  while i < tot do [ ⟪ptr⟫ ];
  s ← res + one; s ← s + tot; frontier ← s ]

/-- The instruction bound. -/
def time (ns nk : ℕ) : ℕ := nk * 18 + (ns + nk) * 12 + 25

/-- The cells allocated. -/
def alloc (ns nk : ℕ) : ℕ := 5 * nk + ns + nk + 1

/-- The invariant after `J` marks. -/
def MInv (x₀ : Data 20) (PZ F0 nd' J : ℕ) (y : Data 20) : Prop :=
  (∀ q : Fin 20, q ≠ b → q ≠ s → q ≠ t → q ≠ c → q ≠ frontier → q ≠ i → y.regs q = x₀.regs q) ∧
    y.regs frontier = F0 + 5 * J ∧ (∀ a < F0, y.mem a = x₀.mem a) ∧
    ∀ j' < J, y.mem (F0 + 5 * j') = 1 ∧ y.mem (F0 + 5 * j' + 1) = nd' ∧
      y.mem (F0 + 5 * j' + 2) = x₀.mem (PZ + 2 + j') ∧ y.mem (F0 + 5 * j' + 3) = 1 + j' ∧
      y.mem (F0 + 5 * j' + 4) = F0 + 5 * j'

set_option maxHeartbeats 1600000 in
/-- **One mark.** -/
theorem mark_exec {w : ℕ} (x₀ : Data 20) {PZ F0 nd' K : ℕ} (hpz : x₀.regs pz = PZ)
    (hone : x₀.regs one = 1) (htwo : x₀.regs two = 2) (hnd : x₀.regs nd = nd')
    (hPZ : PZ + 2 + K ≤ F0) (hfit : Fits w (F0 + 5 * K + 1)) (y : Data 20)
    (hy : MInv x₀ PZ F0 nd' (y.regs i) y) (hlt : y.regs i < K) :
    ∃ z, ExecWithin w mark y z 16 ∧ MInv x₀ PZ F0 nd' (y.regs i + 1) z ∧
      z.regs i = y.regs i + 1 := by
  obtain ⟨J, hJ⟩ : ∃ J, y.regs i = J := ⟨_, rfl⟩
  rw [hJ] at hy hlt ⊢
  obtain ⟨hregs, hfr, hmem, hcells⟩ := hy
  have r_pz : y.regs pz = PZ := by
    rw [hregs pz (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hpz]
  have r_one : y.regs one = 1 := by
    rw [hregs one (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hone]
  have r_two : y.regs two = 2 := by
    rw [hregs two (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), htwo]
  have r_nd : y.regs nd = nd' := by
    rw [hregs nd (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hnd]
  have hZ : y.mem (PZ + 2 + J) = x₀.mem (PZ + 2 + J) := hmem _ (by omega)
  have f₁ : Fits w (F0 + 5 * J + 1) := hfit.of_le (by omega)
  have f₂ : Fits w (F0 + 5 * J + 1 + 1) := hfit.of_le (by omega)
  have f₃ : Fits w (F0 + 5 * J + 1 + 1 + 1) := hfit.of_le (by omega)
  have f₄ : Fits w (F0 + 5 * J + 1 + 1 + 1 + 1) := hfit.of_le (by omega)
  have f₅ : Fits w (F0 + 5 * J + 1 + 1 + 1 + 1 + 1) := hfit.of_le (by omega)
  have f₆ : Fits w (PZ + 2) := hfit.of_le (by omega)
  have f₇ : Fits w (PZ + 2 + J) := hfit.of_le (by omega)
  have f₈ : Fits w (J + 1) := hfit.of_le (by omega)
  unfold mark
  wram_exec [hfr, r_one, r_nd, r_pz, r_two, hJ, hZ]
  refine ⟨⟨fun q h₁ h₂ h₃ h₄ h₅ h₆ => by wram_simp; exact hregs q h₁ h₂ h₃ h₄ h₅ h₆, by wram_simp; omega,
    fun a ha => ?_, fun j' hj' => ?_⟩, by wram_simp⟩
  · have e₀ : a ≠ F0 + 5 * J := by omega
    have e₁ : a ≠ F0 + 5 * J + 1 := by omega
    have e₂ : a ≠ F0 + 5 * J + 1 + 1 := by omega
    have e₃ : a ≠ F0 + 5 * J + 1 + 1 + 1 := by omega
    have e₄ : a ≠ F0 + 5 * J + 1 + 1 + 1 + 1 := by omega
    wram_simp
    exact hmem a ha
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hj' with h' | h'
    · obtain ⟨c₀, c₁, c₂, c₃, c₄⟩ := hcells j' h'
      have ne₀ : ∀ d < 5, F0 + 5 * j' + d ≠ F0 + 5 * J := fun d hd => by omega
      have ne₁ : ∀ d < 5, F0 + 5 * j' + d ≠ F0 + 5 * J + 1 := fun d hd => by omega
      have ne₂ : ∀ d < 5, F0 + 5 * j' + d ≠ F0 + 5 * J + 1 + 1 := fun d hd => by omega
      have ne₃ : ∀ d < 5, F0 + 5 * j' + d ≠ F0 + 5 * J + 1 + 1 + 1 := fun d hd => by omega
      have ne₄ : ∀ d < 5, F0 + 5 * j' + d ≠ F0 + 5 * J + 1 + 1 + 1 + 1 := fun d hd => by omega
      have z₀ := ne₀ 0 (by omega); have z₁ := ne₁ 0 (by omega); have z₂ := ne₂ 0 (by omega)
      have z₃ := ne₃ 0 (by omega); have z₄ := ne₄ 0 (by omega)
      have o₀ := ne₀ 1 (by omega); have o₁ := ne₁ 1 (by omega); have o₂ := ne₂ 1 (by omega)
      have o₃ := ne₃ 1 (by omega); have o₄ := ne₄ 1 (by omega)
      have t₀ := ne₀ 2 (by omega); have t₁ := ne₁ 2 (by omega); have t₂ := ne₂ 2 (by omega)
      have t₃ := ne₃ 2 (by omega); have t₄ := ne₄ 2 (by omega)
      have r₀ := ne₀ 3 (by omega); have r₁ := ne₁ 3 (by omega); have r₂ := ne₂ 3 (by omega)
      have r₃ := ne₃ 3 (by omega); have r₄ := ne₄ 3 (by omega)
      have q₀ := ne₀ 4 (by omega); have q₁ := ne₁ 4 (by omega); have q₂ := ne₂ 4 (by omega)
      have q₃ := ne₃ 4 (by omega); have q₄ := ne₄ 4 (by omega)
      simp only [Nat.add_zero] at z₀ z₁ z₂ z₃ z₄
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> wram_simp <;> assumption
    · rw [h']
      refine ⟨by wram_simp, ?_, ?_, ?_, ?_⟩
      · wram_simp
      · rw [show F0 + 5 * J + 2 = F0 + 5 * J + 1 + 1 by omega]; wram_simp
      · rw [show F0 + 5 * J + 3 = F0 + 5 * J + 1 + 1 + 1 by omega]; wram_simp; omega
      · rw [show F0 + 5 * J + 4 = F0 + 5 * J + 1 + 1 + 1 + 1 by omega]; wram_simp

/-- The invariant after `E` pointers of the output list at `A + 1`. -/
def PInv (x₁ : Data 20) (A PSR F0 NS T E : ℕ) (y : Data 20) : Prop :=
  (∀ q : Fin 20, q ≠ s → q ≠ t → q ≠ i → y.regs q = x₁.regs q) ∧
    (∀ a, ¬(A + 1 ≤ a ∧ a < A + 1 + T) → y.mem a = x₁.mem a) ∧
    ∀ e < E, y.mem (A + 1 + e) = if e < NS then x₁.mem (PSR + 1 + e) else F0 + 5 * (e - NS) + 3

set_option maxHeartbeats 1600000 in
/-- **One pointer of the output list.** -/
theorem ptr_exec {w : ℕ} (x₁ : Data 20) {A PSR F0 NS T : ℕ} (hres : x₁.regs res = A)
    (hpsr : x₁.regs psr = PSR) (hns : x₁.regs ns = NS) (hf0 : x₁.regs f0 = F0)
    (hone : x₁.regs one = 1) (hfive : x₁.regs five = 5) (hthree : x₁.regs three = 3)
    (hPSR : PSR + 1 + NS ≤ A) (hFA : F0 + 5 * (T - NS) ≤ A) (hfit : Fits w (A + 1 + T + 4))
    (y : Data 20)
    (hy : PInv x₁ A PSR F0 NS T (y.regs i) y) (hlt : y.regs i < T) :
    ∃ z, ExecWithin w ptr y z 10 ∧ PInv x₁ A PSR F0 NS T (y.regs i + 1) z ∧
      z.regs i = y.regs i + 1 := by
  obtain ⟨E, hE⟩ : ∃ E, y.regs i = E := ⟨_, rfl⟩
  rw [hE] at hy hlt ⊢
  obtain ⟨hregs, hmem, hcells⟩ := hy
  have r_res : y.regs res = A := by rw [hregs res (by decide) (by decide) (by decide), hres]
  have r_psr : y.regs psr = PSR := by rw [hregs psr (by decide) (by decide) (by decide), hpsr]
  have r_ns : y.regs ns = NS := by rw [hregs ns (by decide) (by decide) (by decide), hns]
  have r_f0 : y.regs f0 = F0 := by rw [hregs f0 (by decide) (by decide) (by decide), hf0]
  have r_one : y.regs one = 1 := by rw [hregs one (by decide) (by decide) (by decide), hone]
  have r_five : y.regs five = 5 := by rw [hregs five (by decide) (by decide) (by decide), hfive]
  have r_three : y.regs three = 3 := by
    rw [hregs three (by decide) (by decide) (by decide), hthree]
  have fA : Fits w (A + 1) := hfit.of_le (by omega)
  have fAE : Fits w (A + 1 + E) := hfit.of_le (by omega)
  have fE1 : Fits w (E + 1) := hfit.of_le (by omega)
  unfold ptr
  by_cases hEN : E < NS
  · have hrd : y.mem (PSR + 1 + E) = x₁.mem (PSR + 1 + E) := hmem _ (by omega)
    have f₁ : Fits w (PSR + 1) := hfit.of_le (by omega)
    have f₂ : Fits w (PSR + 1 + E) := hfit.of_le (by omega)
    wram_exec [hE, r_ns, hEN, r_psr, r_one, hrd, r_res]
    refine ⟨⟨fun q h₁ h₂ h₃ => by wram_simp; exact hregs q h₁ h₂ h₃, fun a ha => ?_,
      fun e he => ?_⟩, by wram_simp⟩
    · have : a ≠ A + 1 + E := by omega
      wram_simp; exact hmem a ha
    · rcases Nat.lt_succ_iff_lt_or_eq.1 he with h' | h'
      · have : A + 1 + e ≠ A + 1 + E := by omega
        wram_simp; exact hcells e h'
      · rw [h', ite_eq_left hEN]; wram_simp
  · have f₁ : Fits w (E - NS) := hfit.of_le (by omega)
    have f₂ : Fits w ((E - NS) * 5) := hfit.of_le (by omega)
    have f₃ : Fits w (F0 + (E - NS) * 5) := hfit.of_le (by omega)
    have f₄ : Fits w (F0 + (E - NS) * 5 + 3) := hfit.of_le (by omega)
    wram_exec [hE, r_ns, hEN, r_five, r_f0, r_three, r_res, r_one]
    refine ⟨⟨fun q h₁ h₂ h₃ => by wram_simp; exact hregs q h₁ h₂ h₃, fun a ha => ?_,
      fun e he => ?_⟩, by wram_simp⟩
    · have : a ≠ A + 1 + E := by omega
      wram_simp; exact hmem a ha
    · rcases Nat.lt_succ_iff_lt_or_eq.1 he with h' | h'
      · have : A + 1 + e ≠ A + 1 + E := by omega
        wram_simp; exact hcells e h'
      · rw [h', ite_eq_right hEN]; wram_simp; ring

set_option maxHeartbeats 3200000 in
/-- **The records of the point filter on the word RAM.** For records `S` at `psr`
(`RecordListAt`) and marks `zs` at `pz` (`VecListAt`) below the frontier `f`, the program writes
the records `S ++ markRecordsF 1 zs` (sharing the records of `S` and the vectors of `zs`),
leaves their address in `res` and the frontier at `f + alloc |S| |zs|`, within `time |S| |zs|`
instructions. Memory below `f`, `psr` and `pz` are unchanged. With `S = singletonRecords X`, the
output is `pivotRecordsF X zs`. -/
theorem exec {w : ℕ} (x : Data 20) {S : List (Record n)} {zs : List (Vec n)} {f : ℕ}
    (hf : x.regs frontier = f) (hS : ShellCoW.RecordListAt w x.mem (x.regs psr) S f)
    (hz : VecListAt w x.mem (x.regs pz) zs.get f)
    (hfit : Fits w (f + 12 * (S.length + zs.length) + 8)) :
    ∃ y, ExecWithin w program x y (time S.length zs.length) ∧
      ShellCoW.RecordListAt w y.mem (y.regs res) (S ++ markRecordsF 1 zs) (y.regs frontier) ∧
      y.regs frontier = f + alloc S.length zs.length ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs psr = x.regs psr ∧ y.regs pz = x.regs pz := by
  obtain ⟨PSR, hPSR⟩ : ∃ p, x.regs psr = p := ⟨_, rfl⟩
  obtain ⟨PZ, hPZ⟩ : ∃ p, x.regs pz = p := ⟨_, rfl⟩
  rw [hPSR] at hS
  rw [hPZ] at hz
  have hS' := hS
  obtain ⟨hSf, hSn, hSR⟩ := hS'
  have hz' := hz
  obtain ⟨hzf, hzn, hzk, hzV⟩ := hz'
  have h1 : Fits w 1 := hfit.of_le (by omega)
  have h2 : Fits w 2 := hfit.of_le (by omega)
  have h3 : Fits w 3 := hfit.of_le (by omega)
  have h5 : Fits w 5 := hfit.of_le (by omega)
  have fz1 : Fits w (PZ + 1) := hfit.of_le (by omega)
  unfold program
  wram_exec [hPSR, hSn, hPZ, hzn, hzk, hf]
  refine WP.name fun x₀ hx₀ => ?_
  have e_regs : ∀ q : Fin 20, q ≠ one → q ≠ two → q ≠ three → q ≠ five → q ≠ ns → q ≠ nk →
      q ≠ nd → q ≠ f0 → q ≠ i → x₀.regs q = x.regs q := by
    intro q h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉; subst hx₀; wram_simp
  have e_mem : x₀.mem = x.mem := by subst hx₀; rfl
  have e_pz : x₀.regs pz = PZ := by subst hx₀; wram_simp [hPZ]
  have e_one : x₀.regs one = 1 := by subst hx₀; wram_simp
  have e_two : x₀.regs two = 2 := by subst hx₀; wram_simp
  have e_nd : x₀.regs nd = n := by subst hx₀; wram_simp [hPZ, hzk]
  have e_nk : x₀.regs nk = zs.length := by subst hx₀; wram_simp [hPZ, hzn]
  have e_i : x₀.regs i = 0 := by subst hx₀; wram_simp
  have e_fr : x₀.regs frontier = f := by subst hx₀; wram_simp [hf]
  obtain ⟨y, hrun, ⟨hregs, hfr, hmem, hcells⟩, -⟩ := ExecWithin.loop_count (index := i)
    (limit := nk) (N := zs.length) (T := 16) (body := mark) (x := x₀) (MInv x₀ PZ f n)
    (fun z hz => by
      rw [hz.1 nk (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), e_nk])
    (mark_exec x₀ e_pz e_one e_two e_nd (by omega) (hfit.of_le (by omega)))
    (by rw [e_i]; omega)
    (by rw [e_i]; exact ⟨fun _ _ _ _ _ _ _ => rfl, by rw [e_fr]; rfl, fun _ _ => rfl,
      fun j' hj' => absurd hj' (Nat.not_lt_zero _)⟩)
  rw [e_i, Nat.sub_zero] at hrun
  refine WP.of_execWithin hrun ?_
  have y_regs : ∀ q : Fin 20, q ≠ b → q ≠ s → q ≠ t → q ≠ c → q ≠ frontier → q ≠ i →
      y.regs q = x₀.regs q := hregs
  have y_ns : y.regs ns = S.length := by
    rw [y_regs ns (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    subst hx₀; wram_simp [hPSR, hSn]
  have y_nk : y.regs nk = zs.length := by
    rw [y_regs nk (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), e_nk]
  have fA : Fits w (f + 5 * zs.length + 1) := hfit.of_le (by omega)
  wram_exec [hfr, y_ns, y_nk]
  refine WP.name fun x₁ hx₁ => ?_
  obtain ⟨g_res, g_tot, g_i, g_mem, g_regs⟩ : x₁.regs res = f + 5 * zs.length ∧
      x₁.regs tot = S.length + zs.length ∧ x₁.regs i = 0 ∧
      x₁.mem = Function.update y.mem (f + 5 * zs.length) (S.length + zs.length) ∧
      (∀ q : Fin 20, q ≠ res → q ≠ tot → q ≠ i → x₁.regs q = y.regs q) := by
    subst hx₁
    exact ⟨by wram_simp, by wram_simp, by wram_simp, rfl, fun q h₁ h₂ h₃ => by wram_simp⟩
  clear hx₁
  have r1 : ∀ q : Fin 20, q ≠ b → q ≠ s → q ≠ t → q ≠ c → q ≠ frontier → q ≠ i → q ≠ res →
      q ≠ tot → x₁.regs q = x₀.regs q := fun q h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ => by
    rw [g_regs q h₇ h₈ h₆, y_regs q h₁ h₂ h₃ h₄ h₅ h₆]
  set A := f + 5 * zs.length with hA
  obtain ⟨z, hrun₂, ⟨zregs, zmem, zcells⟩, -⟩ := ExecWithin.loop_count (index := i)
    (limit := tot) (N := S.length + zs.length) (T := 10) (body := ptr) (x := x₁)
    (PInv x₁ A PSR f S.length (S.length + zs.length))
    (fun z hz => by rw [hz.1 tot (by decide) (by decide) (by decide), g_tot])
    (ptr_exec x₁ g_res
      (by rw [r1 psr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide), e_regs psr (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide), hPSR])
      (by rw [g_regs ns (by decide) (by decide) (by decide), y_ns])
      (by rw [r1 f0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide)]; subst hx₀; wram_simp [hf])
      (by rw [r1 one (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide), e_one])
      (by rw [r1 five (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide)]; subst hx₀; wram_simp)
      (by rw [r1 three (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide)]; subst hx₀; wram_simp)
      (by omega) (by rw [hA]; omega) (hfit.of_le (by rw [hA]; omega)))
    (by rw [g_i]; omega)
    (by rw [g_i]; exact ⟨fun _ _ _ _ => rfl, fun _ _ => rfl,
      fun e he => absurd he (Nat.not_lt_zero _)⟩)
  rw [g_i, Nat.sub_zero] at hrun₂
  refine WP.of_execWithin hrun₂ ?_
  have z_res : z.regs res = A := by rw [zregs res (by decide) (by decide) (by decide), g_res]
  have z_tot : z.regs tot = S.length + zs.length := by
    rw [zregs tot (by decide) (by decide) (by decide), g_tot]
  have z_one : z.regs one = 1 := by
    rw [zregs one (by decide) (by decide) (by decide), r1 one (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide), e_one]
  have fE : Fits w (A + 1 + (S.length + zs.length)) := hfit.of_le (by omega)
  wram_exec [z_res, z_one, z_tot]
  -- memory facts
  have hzmem : ∀ a < A + 1, z.mem a = x₁.mem a := fun a ha => zmem a (by omega)
  have hx₁y : ∀ a < A, x₁.mem a = y.mem a := fun a ha => by
    rw [g_mem, Function.update_of_ne (by omega)]
  have hyx : ∀ a < f, y.mem a = x.mem a := fun a ha => by rw [hmem a ha, e_mem]
  have hzx : ∀ a < f, z.mem a = x.mem a := fun a ha => by
    rw [hzmem a (by omega), hx₁y a (by omega), hyx a ha]
  refine ⟨by unfold time; omega, ?_, by wram_simp; unfold alloc; omega,
    fun a ha => by wram_simp; exact hzx a ha, ?_, ?_⟩
  · wram_simp
    rw [z_res]
    refine ⟨by simp only [List.length_append, length_markRecordsF]; omega, ?_, fun e he => ?_⟩
    · rw [hzmem A (by omega), g_mem, Function.update_self]
      simp [length_markRecordsF]
    · have he' : e < S.length + zs.length := by
        simpa [length_markRecordsF] using he
      rw [zcells e he']
      by_cases heS : e < S.length
      · rw [ite_eq_left heS, List.getElem_append_left heS, hx₁y _ (by omega),
          hyx _ (by omega)]
        exact ((hSR e heS).mono_mem fun a ha => hzx a ha).mono (by omega)
      · obtain ⟨j, rfl⟩ : ∃ j, e = S.length + j := ⟨e - S.length, by omega⟩
        have hjk : j < zs.length := by omega
        rw [ite_eq_right heS, Nat.add_sub_cancel_left]
        rw [List.getElem_append_right (by omega)]
        simp only [Nat.add_sub_cancel_left]
        rw [getElem_markRecordsF]
        obtain ⟨c₀, c₁, c₂, c₃, c₄⟩ := hcells j hjk
        have hzm : ∀ d < 5, z.mem (f + 5 * j + d) = y.mem (f + 5 * j + d) := fun d hd => by
          rw [hzmem _ (by omega), hx₁y _ (by omega)]
        have m₀ : z.mem (f + 5 * j) = 1 := by
          have := hzm 0 (by omega); rw [Nat.add_zero] at this; rw [this, c₀]
        have m₁ : z.mem (f + 5 * j + 1) = n := by rw [hzm 1 (by omega), c₁]
        have m₂ : z.mem (f + 5 * j + 2) = x.mem (PZ + 2 + j) := by rw [hzm 2 (by omega), c₂, e_mem]
        have m₃ : z.mem (f + 5 * j + 3) = 1 + j := by rw [hzm 3 (by omega), c₃]
        have m₄ : z.mem (f + 5 * j + 4) = f + 5 * j := by rw [hzm 4 (by omega), c₄]
        have hv : VecAt w z.mem (x.mem (PZ + 2 + j)) zs[j] (A + 1 + (S.length + zs.length)) := by
          have h₁ := hzV ⟨j, hjk⟩
          simp only [List.get_eq_getElem] at h₁
          exact (h₁.mono_mem fun a ha => hzx a ha).mono (by omega)
        have hjA : f + 5 * j + 4 < A + 1 := by rw [hA]; omega
        refine ⟨by omega, m₃, ?_⟩
        rw [show f + 5 * j + 3 + 1 = f + 5 * j + 4 by omega, m₄]
        refine ⟨by simp; omega, by rw [m₀]; rfl, m₁, fun j' => ?_⟩
        have hj'0 : (j' : ℕ) = 0 := by
          have h := j'.2; simp only [List.length_singleton] at h; omega
        rw [show f + 5 * j + 2 + (j' : ℕ) = f + 5 * j + 2 by omega, m₂]
        have : ([zs[j]].get j') = zs[j] := by
          rw [List.get_eq_getElem]; simp
        rw [this]
        exact hv
  · wram_simp
    rw [zregs psr (by decide) (by decide) (by decide), r1 psr (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide), e_regs psr (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), hPSR]
  · wram_simp
    rw [zregs pz (by decide) (by decide) (by decide), r1 pz (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide), e_pz, hPZ]

/-- **The records of the point filter on renamed registers.** -/
theorem exec_rename {r w : ℕ} (g : Fin 20 → Fin r) (hg : g.Injective) (x : Data r)
    {S : List (Record n)} {zs : List (Vec n)} {f : ℕ} (hf : x.regs (g frontier) = f)
    (hS : ShellCoW.RecordListAt w x.mem (x.regs (g psr)) S f)
    (hz : VecListAt w x.mem (x.regs (g pz)) zs.get f)
    (hfit : Fits w (f + 12 * (S.length + zs.length) + 8)) :
    ∃ y, ExecWithin w (program.rename g) x y (time S.length zs.length) ∧
      ShellCoW.RecordListAt w y.mem (y.regs (g res)) (S ++ markRecordsF 1 zs)
        (y.regs (g frontier)) ∧
      y.regs (g frontier) = f + alloc S.length zs.length ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs (g psr) = x.regs (g psr) ∧ y.regs (g pz) = x.regs (g pz) ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec (x.comap g) hf hS hz hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, hframe⟩

end PivRecsW

end Step5TuplesW

end SingleExponentialLIP.WordRAM
