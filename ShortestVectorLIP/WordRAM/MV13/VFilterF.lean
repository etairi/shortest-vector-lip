import ShortestVectorLIP.MV13.Algorithms

/-!
# [MV13] on the word RAM: `VFilter` in the form of the program

`VFilter` of [MV13, Algorithm 3] (`ShortestVectorLIP.MV13.vFilterZ`) restated in the form that the
word-RAM program `VFilterW` (`WordRAM/MV13/VFilterW.lean`) executes, with the proof that the
outputs coincide. It proves no numbered lemma of the paper.

* **The filter.** An integer vector is zero exactly when its squared norm is
  (`ne_zero_iff_dot_self_ne_zero`), and the squared norm is stored with each vector, so the
  program tests `u ⬝ᵥ u ≠ 0`.
* **The sort.** `vFilterZ` sorts with `List.mergeSort` by `normLe`, a total preorder that is not
  antisymmetric on vectors (distinct vectors may have the same norm), so Mathlib's
  `List.mergeSort_eq_insertionSort` does not apply. The program runs an insertion sort from the
  left, inserting each vector after the entries of at most its squared norm (`insAfter`, at the
  position `insPos`, a count). Both sorts return lists sorted by squared norm that list every level
  set `{v | v ⬝ᵥ v = k}` in the order of the input (`filter_foldl_insAfter`,
  `filter_mergeSort_normLe`, the latter from the stability of `mergeSort`,
  `List.sublist_mergeSort`), and such a list is unique (`eq_of_sorted_of_filter_eq`). Hence the
  sort of the program, `sortF`, is the sorted list of `vFilterZ` (`sortF_eq_mergeSort`).
* **The test.** `‖2v − u‖² − ‖u‖² = 4 (‖v‖² − ⟨v, u⟩)`, so the test `vTest V u` is
  `∀ v ∈ V, ⟨v, u⟩ < ‖v‖²` (`vTest_eq_testF`): one inner product and one comparison per `v`.

The main result is `vFilterZ_eq : vFilterZ U = (sortF U).foldl foldStep []`, together with the
prefix forms of the loops that the program runs (`sortF_take_succ`,
`foldl_foldStep_take_succ`, `countP_take_succ`, `all_take_succ`), the entries of `insAfter`
(`getElem_insAfter_lt`, …) and the size facts used for the cost bounds.
-/

namespace ShortestVectorLIP.WordRAM.MV13W

open ShortestVectorLIP.MV13

namespace VFilterF

variable {m : ℕ}

/-! ### The filter -/

/-- An integer vector is nonzero exactly when its squared norm is. -/
theorem ne_zero_iff_dot_self_ne_zero (u : Fin m → ℤ) : u ≠ 0 ↔ u ⬝ᵥ u ≠ 0 :=
  not_congr dotProduct_self_eq_zero.symm

/-! ### The sort of the program -/

/-- The number of entries of `S` of squared norm at most that of `u`: the position at which
`insAfter` inserts `u`. -/
def insPos (S : List (Fin m → ℤ)) (u : Fin m → ℤ) : ℕ :=
  S.countP fun v => decide (v ⬝ᵥ v ≤ u ⬝ᵥ u)

/-- Insert `u` into `S` at the position `insPos S u`. -/
def insAfter (S : List (Fin m → ℤ)) (u : Fin m → ℤ) : List (Fin m → ℤ) :=
  S.take (insPos S u) ++ u :: S.drop (insPos S u)

/-- One step of the sort of the program: skip `u` if its squared norm is `0`, else insert it. -/
def sortStep (S : List (Fin m → ℤ)) (u : Fin m → ℤ) : List (Fin m → ℤ) :=
  if u ⬝ᵥ u = 0 then S else insAfter S u

/-- **The sort of the program**: the nonzero vectors of `U`, inserted one by one from the left. -/
def sortF (U : List (Fin m → ℤ)) : List (Fin m → ℤ) := U.foldl sortStep []

/-- The test of `VFilter` as the program evaluates it: `⟨v, u⟩ < ‖v‖²` for every `v ∈ V`. -/
def testF (V : List (Fin m → ℤ)) (u : Fin m → ℤ) : Bool :=
  V.all fun v => decide (v ⬝ᵥ u < v ⬝ᵥ v)

/-- One step of `VFilter` with the test `testF`. -/
def foldStep (V : List (Fin m → ℤ)) (u : Fin m → ℤ) : List (Fin m → ℤ) :=
  if testF V u then V ++ [u] else V

/-- Sorted by squared norm. -/
abbrev NormSorted (S : List (Fin m → ℤ)) : Prop :=
  S.Pairwise fun a b => a ⬝ᵥ a ≤ b ⬝ᵥ b

/-- The insertion position is at most the length. -/
theorem insPos_le (S : List (Fin m → ℤ)) (u : Fin m → ℤ) : insPos S u ≤ S.length :=
  List.countP_le_length

/-- `insAfter` adds one entry. -/
@[simp] theorem length_insAfter (S : List (Fin m → ℤ)) (u : Fin m → ℤ) :
    (insAfter S u).length = S.length + 1 := by
  have := insPos_le S u
  simp only [insAfter, List.length_append, List.length_take, List.length_cons, List.length_drop]
  omega

/-- In a sorted list, the entries before `insPos S u` have squared norm at most `‖u‖²` and the
entries from `insPos S u` on a larger one. -/
theorem take_drop_insPos {S : List (Fin m → ℤ)} (hS : NormSorted S) (u : Fin m → ℤ) :
    (∀ v ∈ S.take (insPos S u), v ⬝ᵥ v ≤ u ⬝ᵥ u) ∧
      ∀ v ∈ S.drop (insPos S u), u ⬝ᵥ u < v ⬝ᵥ v := by
  induction S with
  | nil => simp
  | cons a S ih =>
    rw [NormSorted, List.pairwise_cons] at hS
    obtain ⟨ha, hS⟩ := hS
    by_cases hau : a ⬝ᵥ a ≤ u ⬝ᵥ u
    · have hp : insPos (a :: S) u = insPos S u + 1 := by
        unfold insPos
        rw [List.countP_cons]
        simp [hau]
      rw [hp, List.take_succ_cons, List.drop_succ_cons]
      obtain ⟨h1, h2⟩ := ih hS
      refine ⟨fun v hv => ?_, h2⟩
      rcases List.mem_cons.mp hv with rfl | hv
      · exact hau
      · exact h1 v hv
    · have h0 : insPos S u = 0 := by
        unfold insPos
        rw [List.countP_eq_zero]
        intro v hv
        simp only [decide_eq_true_eq, not_le]
        exact lt_of_lt_of_le (not_le.mp hau) (ha v hv)
      have hp : insPos (a :: S) u = 0 := by
        unfold insPos at h0 ⊢
        rw [List.countP_cons, h0]
        simp [hau]
      rw [hp, List.take_zero, List.drop_zero]
      refine ⟨fun v hv => absurd hv List.not_mem_nil, fun v hv => ?_⟩
      rcases List.mem_cons.mp hv with rfl | hv
      · exact not_le.mp hau
      · exact lt_of_lt_of_le (not_le.mp hau) (ha v hv)

/-- `insAfter S u` is a permutation of `u :: S`. -/
theorem insAfter_perm (S : List (Fin m → ℤ)) (u : Fin m → ℤ) :
    (insAfter S u).Perm (u :: S) := by
  unfold insAfter
  have h := List.perm_middle (a := u) (l₁ := S.take (insPos S u)) (l₂ := S.drop (insPos S u))
  rwa [List.take_append_drop] at h

/-- `insAfter` keeps a list sorted by squared norm. -/
theorem insAfter_sorted {S : List (Fin m → ℤ)} (hS : NormSorted S) (u : Fin m → ℤ) :
    NormSorted (insAfter S u) := by
  obtain ⟨h1, h2⟩ := take_drop_insPos hS u
  have hS' : NormSorted (S.take (insPos S u) ++ S.drop (insPos S u)) := by
    rw [List.take_append_drop]; exact hS
  rw [NormSorted, List.pairwise_append] at hS'
  obtain ⟨ht, hd, hcross⟩ := hS'
  unfold insAfter
  rw [NormSorted, List.pairwise_append, List.pairwise_cons]
  refine ⟨ht, ⟨fun b hb => (h2 b hb).le, hd⟩, fun a ha b hb => ?_⟩
  rcases List.mem_cons.mp hb with rfl | hb
  · exact h1 a ha
  · exact hcross a ha b hb

/-- The level sets of `insAfter S u`, for sorted `S`: `u` comes last in its level set. -/
theorem filter_insAfter {S : List (Fin m → ℤ)} (hS : NormSorted S) (u : Fin m → ℤ) (k : ℤ) :
    (insAfter S u).filter (fun v => decide (v ⬝ᵥ v = k)) =
      S.filter (fun v => decide (v ⬝ᵥ v = k)) ++ (if u ⬝ᵥ u = k then [u] else []) := by
  obtain ⟨-, h2⟩ := take_drop_insPos hS u
  unfold insAfter
  conv_rhs => rw [← List.take_append_drop (insPos S u) S]
  rw [List.filter_append, List.filter_append, List.filter_cons]
  by_cases hk : u ⬝ᵥ u = k
  · have hd : (S.drop (insPos S u)).filter (fun v => decide (v ⬝ᵥ v = k)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro v hv
      have := h2 v hv
      simp only [decide_eq_true_eq]
      omega
    simp [hk, hd]
  · simp [hk]

/-- **Insertion sort from the left**: sorted, a permutation, and stable on the level sets. -/
theorem foldl_insAfter (l : List (Fin m → ℤ)) :
    ∀ S : List (Fin m → ℤ), NormSorted S →
      NormSorted (l.foldl insAfter S) ∧ (l.foldl insAfter S).Perm (S ++ l) ∧
        ∀ k : ℤ, (l.foldl insAfter S).filter (fun v => decide (v ⬝ᵥ v = k)) =
          S.filter (fun v => decide (v ⬝ᵥ v = k)) ++ l.filter (fun v => decide (v ⬝ᵥ v = k)) := by
  induction l with
  | nil => intro S hS; simpa using hS
  | cons u l ih =>
    intro S hS
    rw [List.foldl_cons]
    obtain ⟨h1, h2, h3⟩ := ih (insAfter S u) (insAfter_sorted hS u)
    refine ⟨h1, h2.trans (((insAfter_perm S u).append_right l).trans List.perm_middle.symm),
      fun k => ?_⟩
    rw [h3 k, filter_insAfter hS u k, List.filter_cons]
    by_cases hk : u ⬝ᵥ u = k <;> simp [hk]

/-- **Uniqueness of a stable sort.** Two lists sorted by squared norm with the same level sets
(as lists, in order) are equal. -/
theorem eq_of_sorted_of_filter_eq {s t : List (Fin m → ℤ)} (hs : NormSorted s)
    (ht : NormSorted t)
    (h : ∀ k : ℤ, s.filter (fun v => decide (v ⬝ᵥ v = k)) =
      t.filter (fun v => decide (v ⬝ᵥ v = k))) : s = t := by
  induction s generalizing t with
  | nil =>
    cases t with
    | nil => rfl
    | cons b t =>
      have := h (b ⬝ᵥ b)
      simp at this
  | cons a s ih =>
    cases t with
    | nil =>
      have := h (a ⬝ᵥ a)
      simp at this
    | cons b t =>
      rw [NormSorted, List.pairwise_cons] at hs ht
      have hmem : ∀ x, x ∈ a :: s ↔ x ∈ b :: t := by
        intro x
        have hx := h (x ⬝ᵥ x)
        constructor
        · intro hxs
          have hf : x ∈ (a :: s).filter (fun v => decide (v ⬝ᵥ v = x ⬝ᵥ x)) :=
            List.mem_filter.mpr ⟨hxs, by simp⟩
          rw [hx] at hf
          exact (List.mem_filter.mp hf).1
        · intro hxt
          have hf : x ∈ (b :: t).filter (fun v => decide (v ⬝ᵥ v = x ⬝ᵥ x)) :=
            List.mem_filter.mpr ⟨hxt, by simp⟩
          rw [← hx] at hf
          exact (List.mem_filter.mp hf).1
      have hab : a ⬝ᵥ a = b ⬝ᵥ b := by
        have h1 : b ⬝ᵥ b ≤ a ⬝ᵥ a := by
          rcases List.mem_cons.mp ((hmem a).mp List.mem_cons_self) with h' | h'
          · rw [h']
          · exact ht.1 a h'
        have h2 : a ⬝ᵥ a ≤ b ⬝ᵥ b := by
          rcases List.mem_cons.mp ((hmem b).mpr List.mem_cons_self) with h' | h'
          · rw [h']
          · exact hs.1 b h'
        exact le_antisymm h2 h1
      have hk := h (a ⬝ᵥ a)
      rw [List.filter_cons, List.filter_cons] at hk
      simp only [decide_true, ↓reduceIte, hab, decide_true] at hk
      obtain ⟨rfl, hst₀⟩ := List.cons.inj hk
      have hst : ∀ k : ℤ, s.filter (fun v => decide (v ⬝ᵥ v = k)) =
          t.filter (fun v => decide (v ⬝ᵥ v = k)) := by
        intro k
        by_cases hk' : a ⬝ᵥ a = k
        · subst hk'
          simpa [hab] using hst₀
        · have := h k
          rw [List.filter_cons, List.filter_cons] at this
          simpa [hk'] using this
      rw [ih hs.2 ht.2 hst]

/-- **Stability of `mergeSort`** on the level sets of the squared norm. -/
theorem filter_mergeSort_normLe (l : List (Fin m → ℤ)) (k : ℤ) :
    (l.mergeSort normLe).filter (fun v => decide (v ⬝ᵥ v = k)) =
      l.filter (fun v => decide (v ⬝ᵥ v = k)) := by
  have hc : (l.filter (fun v => decide (v ⬝ᵥ v = k))).Pairwise fun a b => normLe a b = true := by
    refine List.pairwise_of_forall_mem_list fun a ha b hb => ?_
    have ha' := (List.mem_filter.mp ha).2
    have hb' := (List.mem_filter.mp hb).2
    simp only [decide_eq_true_eq] at ha' hb'
    simp only [normLe, decide_eq_true_eq]
    omega
  have hsub : List.Sublist (l.filter (fun v => decide (v ⬝ᵥ v = k))) (l.mergeSort normLe) :=
    List.sublist_mergeSort
      (fun a b c hab hbc => by
        simp only [normLe, decide_eq_true_eq] at hab hbc ⊢; exact hab.trans hbc)
      (fun a b => by simp only [normLe, Bool.or_eq_true, decide_eq_true_eq]; exact le_total _ _)
      hc List.filter_sublist
  have h1 : List.Sublist (l.filter (fun v => decide (v ⬝ᵥ v = k)))
      ((l.mergeSort normLe).filter (fun v => decide (v ⬝ᵥ v = k))) := by
    have h := hsub.filter (fun v => decide (v ⬝ᵥ v = k))
    rwa [List.filter_eq_self.mpr fun a ha => (List.mem_filter.mp ha).2] at h
  have h2 := ((List.mergeSort_perm l normLe).filter (fun v => decide (v ⬝ᵥ v = k))).length_eq
  exact (h1.eq_of_length h2.symm).symm

/-- `sortF` drops the vectors of squared norm `0` and inserts the others. -/
theorem foldl_sortStep (U : List (Fin m → ℤ)) :
    ∀ S, U.foldl sortStep S = (U.filter fun u => decide (u ≠ 0)).foldl insAfter S := by
  induction U with
  | nil => intro S; rfl
  | cons u U ih =>
    intro S
    rw [List.foldl_cons, List.filter_cons]
    by_cases hu : u = 0
    · simp [sortStep, hu, ih]
    · have h0 : u ⬝ᵥ u ≠ 0 := (ne_zero_iff_dot_self_ne_zero u).mp hu
      simp [sortStep, h0, hu, ih]

/-- **The sort of the program is the sort of `vFilterZ`.** -/
theorem sortF_eq_mergeSort (U : List (Fin m → ℤ)) :
    sortF U = (U.filter fun u => decide (u ≠ 0)).mergeSort normLe := by
  rw [sortF, foldl_sortStep]
  obtain ⟨h1, -, h3⟩ := foldl_insAfter (U.filter fun u => decide (u ≠ 0)) [] List.Pairwise.nil
  refine eq_of_sorted_of_filter_eq h1 (sorted_normLe _) fun k => ?_
  rw [h3 k, filter_mergeSort_normLe]
  simp

/-! ### The test -/

/-- `‖2v − u‖² = 4 ‖v‖² − 4 ⟨v, u⟩ + ‖u‖²`. -/
theorem dot_two_smul_sub (u v : Fin m → ℤ) :
    ((2 : ℤ) • v - u) ⬝ᵥ ((2 : ℤ) • v - u) = 4 * (v ⬝ᵥ v) - 4 * (v ⬝ᵥ u) + u ⬝ᵥ u := by
  simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    dotProduct_comm u v]
  ring

/-- **The test of `VFilter`**: `‖2v − u‖ > ‖u‖` exactly when `⟨v, u⟩ < ‖v‖²`. -/
theorem vTest_eq_testF (V : List (Fin m → ℤ)) (u : Fin m → ℤ) : vTest V u = testF V u := by
  unfold vTest testF
  congr 1
  funext v
  rw [decide_eq_decide, dot_two_smul_sub]
  constructor <;> intro h <;> linarith

/-- The step of `VFilter` with the test of the program. -/
theorem vFilterStep_eq_foldStep :
    (vFilterStep : List (Fin m → ℤ) → (Fin m → ℤ) → List (Fin m → ℤ)) = foldStep := by
  funext V u
  unfold vFilterStep foldStep
  rw [vTest_eq_testF]

/-- **`VFilter` in the form of the program.** -/
theorem vFilterZ_eq (U : List (Fin m → ℤ)) : vFilterZ U = (sortF U).foldl foldStep [] := by
  rw [vFilterZ, sortF_eq_mergeSort, vFilterStep_eq_foldStep]

/-! ### The loops of the program, one step at a time -/

/-- The sort of the program, one entry at a time. -/
theorem sortF_take_succ (U : List (Fin m → ℤ)) {i : ℕ} (hi : i < U.length) :
    sortF (U.take (i + 1)) = sortStep (sortF (U.take i)) U[i] := by
  rw [sortF, List.take_succ_eq_append_getElem hi, List.foldl_append]
  rfl

/-- The filter of the program, one entry at a time. -/
theorem foldl_foldStep_take_succ (S : List (Fin m → ℤ)) {k : ℕ} (hk : k < S.length) :
    (S.take (k + 1)).foldl foldStep [] = foldStep ((S.take k).foldl foldStep []) S[k] := by
  rw [List.take_succ_eq_append_getElem hk, List.foldl_append]
  rfl

/-- A count over a prefix, one entry at a time (the scan of the program). -/
theorem countP_take_succ (S : List (Fin m → ℤ)) (p : (Fin m → ℤ) → Bool) {j : ℕ}
    (hj : j < S.length) :
    (S.take (j + 1)).countP p = (S.take j).countP p + if p S[j] then 1 else 0 := by
  rw [List.take_succ_eq_append_getElem hj, List.countP_append]
  simp

/-- A test over a prefix, one entry at a time (the test of the program). -/
theorem all_take_succ (V : List (Fin m → ℤ)) (p : (Fin m → ℤ) → Bool) {l : ℕ}
    (hl : l < V.length) : (V.take (l + 1)).all p = ((V.take l).all p && p V[l]) := by
  rw [List.take_succ_eq_append_getElem hl, List.all_append]
  simp

/-! ### The entries of `insAfter` -/

/-- The entries of `insAfter S u` before the insertion position are those of `S`. -/
theorem getElem_insAfter_lt (S : List (Fin m → ℤ)) (u : Fin m → ℤ) {t : ℕ}
    (ht : t < insPos S u) (ht' : t < (insAfter S u).length) :
    (insAfter S u)[t] = S[t]'(lt_of_lt_of_le ht (insPos_le S u)) := by
  have hp := insPos_le S u
  rw [List.getElem_of_eq (insAfter.eq_def S u),
    List.getElem_append_left (by rw [List.length_take]; omega), List.getElem_take]

/-- The entry of `insAfter S u` at the insertion position is `u`. -/
theorem getElem_insAfter_eq (S : List (Fin m → ℤ)) (u : Fin m → ℤ)
    (ht' : insPos S u < (insAfter S u).length) : (insAfter S u)[insPos S u] = u := by
  have hp := insPos_le S u
  rw [List.getElem_of_eq (insAfter.eq_def S u),
    List.getElem_append_right (by rw [List.length_take]; omega)]
  simp only [List.length_take, Nat.min_eq_left hp, Nat.sub_self, List.getElem_cons_zero]

/-- The entries of `insAfter S u` after the insertion position are those of `S`, shifted
by one. -/
theorem getElem_insAfter_gt (S : List (Fin m → ℤ)) (u : Fin m → ℤ) {t : ℕ}
    (ht : insPos S u < t) (ht' : t < (insAfter S u).length) :
    (insAfter S u)[t] = S[t - 1]'(by rw [length_insAfter] at ht'; omega) := by
  have hp := insPos_le S u
  have hlt : t - insPos S u - 1 < (S.drop (insPos S u)).length := by
    rw [length_insAfter] at ht'; rw [List.length_drop]; omega
  rw [List.getElem_of_eq (insAfter.eq_def S u),
    List.getElem_append_right (by rw [List.length_take]; omega)]
  have e : t - (S.take (insPos S u)).length = (t - insPos S u - 1) + 1 := by
    rw [List.length_take, Nat.min_eq_left hp]; omega
  simp only [e, List.getElem_cons_succ, List.getElem_drop]
  congr 1
  omega

/-! ### Sizes -/

/-- The entries of `insAfter S u` are `u` and the entries of `S`. -/
theorem mem_of_mem_insAfter {S : List (Fin m → ℤ)} {u v : Fin m → ℤ} (h : v ∈ insAfter S u) :
    v = u ∨ v ∈ S := by
  have := (insAfter_perm S u).mem_iff.mp h
  simpa using this

/-- The entries of `sortF U` are entries of `U`. -/
theorem mem_sortF {U : List (Fin m → ℤ)} {v : Fin m → ℤ} (h : v ∈ sortF U) : v ∈ U := by
  rw [sortF_eq_mergeSort, List.mem_mergeSort, List.mem_filter] at h
  exact h.1

/-- `sortF U` is at most as long as `U`. -/
theorem length_sortF_le (U : List (Fin m → ℤ)) : (sortF U).length ≤ U.length := by
  rw [sortF_eq_mergeSort, List.length_mergeSort]
  exact List.length_filter_le _ _

/-- The filter keeps only entries of its input. -/
theorem mem_foldl_foldStep (l : List (Fin m → ℤ)) :
    ∀ (V : List (Fin m → ℤ)) (v : Fin m → ℤ), v ∈ l.foldl foldStep V → v ∈ V ∨ v ∈ l := by
  induction l with
  | nil => intro V v h; exact Or.inl h
  | cons u l ih =>
    intro V v h
    rw [List.foldl_cons] at h
    rcases ih _ v h with h' | h'
    · unfold foldStep at h'
      split_ifs at h' with ht
      · rcases List.mem_append.mp h' with h'' | h''
        · exact Or.inl h''
        · exact Or.inr (by rw [List.mem_singleton.mp h'']; exact List.mem_cons_self)
      · exact Or.inl h'
    · exact Or.inr (List.mem_cons_of_mem u h')

/-- The filter adds at most one entry per step. -/
theorem length_foldl_foldStep_le (l : List (Fin m → ℤ)) :
    ∀ V : List (Fin m → ℤ), (l.foldl foldStep V).length ≤ V.length + l.length := by
  induction l with
  | nil => intro V; simp
  | cons u l ih =>
    intro V
    rw [List.foldl_cons]
    refine (ih _).trans ?_
    unfold foldStep
    split_ifs <;> simp only [List.length_append, List.length_cons, List.length_nil] <;> omega

end VFilterF

end ShortestVectorLIP.WordRAM.MV13W
