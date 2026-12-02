import ShortestVectorLIP.WordRAM.SW19.KeysW1

/-!
# [SW19] on the word RAM: sorting word lists and concatenating them (M9, W2, part 2)

The serialization of a set (`Algorithm/SW19/KeysSer.lean`) sorts the serializations of its entries
in Mathlib's lexicographic order on `List ℕ`, removes repetitions (`Keys.sortDedup`) and
concatenates them inside a framed block `tag :: |body| :: body` (`Keys.frame`). This file
implements both steps on the word RAM. It proves no numbered statement of [SW19] or of the paper.

## Level F

* `insertByKey_id_eq`: on a strictly increasing list `C`, the insertion `Keys.insertByKey id a C`
  keeps the entries below `a` (there are `C.countP (· < a)` of them, at the front), then inserts
  `a` unless it is present, then keeps the rest.
* `sortDedupL L = L.foldl (fun C a => insertByKey id a C) []` (insertion from the left), and
  `sortDedupL_eq : sortDedupL L = Keys.sortDedup L` (by `Keys.eq_sortDedup_of`; the Level-F
  `sortDedup` inserts from the right).

## Programs (all oracle-free; every array is written at the frontier, nothing is overwritten)

* `wordCopy_exec`: `ArrayCopy` of cslib-frontier in the bank `0, …, 6`, for disjoint blocks.
* `InsertW` (32 registers; `LexCmpW` in the bank `0, …, 15`, `ArrayCopy` in `0, …, 6`;
  `pc 16, pa 17, frontier 18, res 19`): from a strictly increasing list `C` of word lists
  (`WordListListAt` at `pc`) and a word list `a` (at `pa`), a fresh array at the frontier holding
  `Keys.insertByKey id a C` (the pointers of `C` and `pa`): one comparison per entry (`LexCmpW`),
  then two copies. `time n c = c (22 n + 39) + 7 c + 38` for `|a| ≤ n`, `|C| = c`;
  `alloc c = c + 2`.
* `SortDedupW` (48 registers; `InsertW` in the bank `0, …, 31`; `pq 32, frontier 33, res 34`):
  `Keys.sortDedup L` for a list `L` of word lists (`WordListListAt` at `pq`), as a fresh array of
  pointers to the input lists. `time n ℓ = n (InsertW.time ℓ n + 11) + 10` for `|L| = n` and
  entries of length at most `ℓ`; `alloc n = 1 + n (n + 2)`.
* `ConcatW` (32 registers; `ArrayCopy` in `0, …, 6`; `pq 8, tg 9, frontier 10, res 11`): the word
  list `Keys.frame t L.flatten` for a tag `t` and a list `L` of word lists, at the frontier.
  `time n W = 24 n + 7 W + 16` and `alloc W = W + 3`, for `|L| = n` and `W` words in all.

## Main results

* `InsertW.exec`, `SortDedupW.exec`, `ConcatW.exec`, each with `exec_rename`; monotonicity of the
  time bounds (`InsertW.time_mono`, `SortDedupW.time_mono`, `ConcatW.time_mono`).
-/

namespace ShortestVectorLIP.WordRAM.SW19W

open Cslib.WordRAM Cslib.WordRAM.Multiword ShortestVectorLIP.WordRAM
open Algorithm Algorithm.SW19

/-! ### Level F: insertion into a strictly increasing list -/

section LevelF

/-- The number of entries of `C` below `a`. -/
abbrev belowCount (a : List ℕ) (C : List (List ℕ)) : ℕ := C.countP fun v => decide (v < a)

/-- **Insertion into a strictly increasing list**: `C` itself if `a` is an entry, and otherwise
`a` inserted after the entries below `a` (there are `belowCount a C` of them). -/
theorem insertByKey_id_eq {a : List ℕ} : ∀ {C : List (List ℕ)}, C.Pairwise (· < ·) →
    Keys.insertByKey id a C = if a ∈ C then C else C.insertIdx (belowCount a C) a
  | [], _ => by simp [Keys.insertByKey]
  | b :: C, h => by
    rw [List.pairwise_cons] at h
    obtain ⟨hb, hC⟩ := h
    have ih := insertByKey_id_eq (a := a) hC
    rw [Keys.insertByKey]
    simp only [id]
    by_cases hab : a < b
    · have h0 : belowCount a C = 0 := by
        rw [belowCount, List.countP_eq_zero]
        intro c hc
        have := lt_trans hab (hb c hc)
        simp only [decide_eq_true_eq, not_lt]
        exact this.le
      have hcount : belowCount a (b :: C) = 0 := by
        rw [belowCount, List.countP_cons, ← belowCount, h0]
        simp only [decide_eq_true_eq, zero_add, ite_eq_right_iff, one_ne_zero, imp_false, not_lt]
        exact hab.le
      have hmem : a ∉ b :: C := by
        intro hm
        rcases List.mem_cons.1 hm with rfl | hm
        · exact lt_irrefl _ hab
        · exact lt_irrefl _ (lt_trans hab (hb a hm))
      rw [ite_eq_left hab, hcount, ite_eq_right hmem, List.insertIdx_zero]
    · rw [ite_eq_right hab]
      by_cases heq : a = b
      · subst heq
        rw [ite_eq_left rfl, ite_eq_left List.mem_cons_self]
      · rw [ite_eq_right heq]
        have hba : b < a := lt_of_le_of_ne (not_lt.1 hab) (Ne.symm heq)
        have hcount : belowCount a (b :: C) = belowCount a C + 1 := by
          rw [belowCount, List.countP_cons, ← belowCount]
          simp [hba]
        have hmem : a ∈ b :: C ↔ a ∈ C := by
          rw [List.mem_cons]
          exact ⟨fun h => h.resolve_left heq, Or.inr⟩
        rw [hcount, ih, List.insertIdx_succ_cons]
        by_cases hm : a ∈ C
        · rw [ite_eq_left hm, ite_eq_left (hmem.2 hm)]
        · rw [ite_eq_right hm, ite_eq_right (fun h => hm (hmem.1 h))]

/-- The entries below `a` are at most all entries. -/
theorem belowCount_le (a : List ℕ) (C : List (List ℕ)) : belowCount a C ≤ C.length :=
  List.countP_le_length

/-- **Insertion sort from the left with removal of duplicates.** -/
def sortDedupL (L : List (List ℕ)) : List (List ℕ) :=
  L.foldl (fun C a => Keys.insertByKey id a C) []

/-- Insertions keep a list strictly increasing. -/
theorem pairwise_foldl_insert : ∀ (L : List (List ℕ)) {C : List (List ℕ)},
    C.Pairwise (· < ·) → (L.foldl (fun C a => Keys.insertByKey id a C) C).Pairwise (· < ·)
  | [], _, h => h
  | a :: L, C, h => by
    rw [List.foldl_cons]
    exact pairwise_foldl_insert L (by simpa using Keys.pairwise_insertByKey id a (by simpa using h))

/-- The entries after the insertions are the entries of `C` and of `L`. -/
theorem mem_foldl_insert : ∀ (L : List (List ℕ)) (C : List (List ℕ)) (s : List ℕ),
    s ∈ L.foldl (fun C a => Keys.insertByKey id a C) C ↔ s ∈ C ∨ s ∈ L
  | [], C, s => by simp
  | a :: L, C, s => by
    rw [List.foldl_cons, mem_foldl_insert L, List.mem_cons]
    have hins : s ∈ Keys.insertByKey id a C ↔ s = a ∨ s ∈ C := by
      constructor
      · exact Keys.mem_of_mem_insertByKey
      · rintro (rfl | hs)
        · obtain ⟨⟨y, hy, e⟩, -⟩ := Keys.exists_mem_insertByKey id s C
          exact (show y = s from e) ▸ hy
        · obtain ⟨-, h⟩ := Keys.exists_mem_insertByKey id a C
          obtain ⟨y, hy, e⟩ := h s hs
          exact (show y = s from e) ▸ hy
    rw [hins]
    tauto

/-- One more insertion. -/
theorem sortDedupL_take_succ {L : List (List ℕ)} {i : ℕ} (hi : i < L.length) :
    sortDedupL (L.take (i + 1)) = Keys.insertByKey id L[i] (sortDedupL (L.take i)) := by
  rw [sortDedupL, sortDedupL, List.take_succ_eq_append_getElem hi, List.foldl_append]
  rfl

/-- The sorted list is strictly increasing. -/
theorem pairwise_sortDedupL (L : List (List ℕ)) : (sortDedupL L).Pairwise (· < ·) :=
  pairwise_foldl_insert L List.Pairwise.nil

/-- The entries of the sorted list are the entries of the input. -/
theorem mem_sortDedupL {L : List (List ℕ)} {s : List ℕ} : s ∈ sortDedupL L ↔ s ∈ L := by
  unfold sortDedupL
  rw [mem_foldl_insert]
  simp

/-- **The insertion sort from the left is `sortDedup`.** -/
theorem sortDedupL_eq (L : List (List ℕ)) : sortDedupL L = Keys.sortDedup L :=
  (Keys.eq_sortDedup_of (pairwise_sortDedupL L) fun _ => mem_sortDedupL).symm

/-- The sorted list is no longer than the input. -/
theorem length_sortDedupL_le (L : List (List ℕ)) : (sortDedupL L).length ≤ L.length := by
  rw [sortDedupL_eq]
  exact Keys.length_sortDedupBy_le id L

end LevelF

/-! ### Copying a block of words -/

/-- **Copying `k` words** from `s` to `d` with `ArrayCopy` in the bank `0, …, 6` of a larger
register file, for disjoint blocks; the registers from `7` on are unchanged. -/
theorem wordCopy_exec {r w : ℕ} (h : 7 ≤ r) (x : Data r) {s d k : ℕ}
    (hs : x.regs (natBank h ArrayCopy.src) = s) (hd : x.regs (natBank h ArrayCopy.dst) = d)
    (hk : x.regs (natBank h ArrayCopy.len) = k) (h1 : Fits w 1) (hfs : Fits w (s + k))
    (hfd : Fits w (d + k)) (hdisj : s + k ≤ d ∨ d + k ≤ s) :
    ∃ y, ExecWithin w (ArrayCopy.program.rename (natBank h)) x y (7 * k + 4) ∧
      y.mem = ArrayCopy.copyPrefix x.mem s d k ∧ ∀ q : Fin r, 7 ≤ q.val → y.regs q = x.regs q := by
  have hs' : (x.comap (natBank h)).regs ArrayCopy.src = s := hs
  have hd' : (x.comap (natBank h)).regs ArrayCopy.dst = d := hd
  have hk' : (x.comap (natBank h)).regs ArrayCopy.len = k := hk
  obtain ⟨y, hy, ⟨hm, -, -, -⟩, hout⟩ := ExecWithin.rename_post (natBank_injective h)
    (ArrayCopy.exec_of_separated_or_eq (x.comap (natBank h)) h1
      (by rw [hs', hk']; exact hfs) (by rw [hd', hk']; exact hfd)
      (by rw [hs', hd', hk']; rcases hdisj with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)))
  refine ⟨y, by rw [hk'] at hy; exact hy, ?_, fun q hq => hout q (natBank_ne h hq)⟩
  simp only [Data.comap_mem] at hm
  rw [hs', hd', hk'] at hm
  exact hm

/-- **Copying `k` words** with `ArrayCopy` in an injectively renamed bank, for disjoint blocks; the
registers outside the image of the bank are unchanged. -/
theorem wordCopy_exec_rename {r w : ℕ} (g : Fin 7 → Fin r) (hg : g.Injective) (x : Data r)
    {s d k : ℕ} (hs : x.regs (g ArrayCopy.src) = s) (hd : x.regs (g ArrayCopy.dst) = d)
    (hk : x.regs (g ArrayCopy.len) = k) (h1 : Fits w 1) (hfs : Fits w (s + k))
    (hfd : Fits w (d + k)) (hdisj : s + k ≤ d ∨ d + k ≤ s) :
    ∃ y, ExecWithin w (ArrayCopy.program.rename g) x y (7 * k + 4) ∧
      y.mem = ArrayCopy.copyPrefix x.mem s d k ∧ ∀ q, (∀ j, g j ≠ q) → y.regs q = x.regs q := by
  have hs' : (x.comap g).regs ArrayCopy.src = s := hs
  have hd' : (x.comap g).regs ArrayCopy.dst = d := hd
  have hk' : (x.comap g).regs ArrayCopy.len = k := hk
  obtain ⟨y, hy, ⟨hm, -, -, -⟩, hout⟩ := ExecWithin.rename_post hg
    (ArrayCopy.exec_of_separated_or_eq (x.comap g) h1
      (by rw [hs', hk']; exact hfs) (by rw [hd', hk']; exact hfd)
      (by rw [hs', hd', hk']; rcases hdisj with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)))
  refine ⟨y, by rw [hk'] at hy; exact hy, ?_, fun q hq => hout q hq⟩
  simp only [Data.comap_mem] at hm
  rw [hs', hd', hk'] at hm
  exact hm

/-! ### `InsertW`: insertion into a sorted array of word lists -/

namespace InsertW

/-- Bank register: the first operand of `LexCmpW` (`LexCmpW.pa`). -/
abbrev cPa : Fin 32 := 0
/-- Bank register: the second operand of `LexCmpW` (`LexCmpW.pb`). -/
abbrev cPb : Fin 32 := 1
/-- Bank register: the code of `LexCmpW` (`LexCmpW.res`). -/
abbrev cRes : Fin 32 := 2
/-- Bank register: the source of `ArrayCopy`. -/
abbrev aSrc : Fin 32 := 0
/-- Bank register: the destination of `ArrayCopy`. -/
abbrev aDst : Fin 32 := 1
/-- Bank register: the length of `ArrayCopy`. -/
abbrev aLen : Fin 32 := 2
/-- Input: the address of the sorted list `C` (`WordListListAt`; preserved). -/
abbrev pc : Fin 32 := 16
/-- Input: the address of the word list `a` (preserved). -/
abbrev pa : Fin 32 := 17
/-- The frontier. -/
abbrev frontier : Fin 32 := 18
/-- Output: the address of the new array. -/
abbrev res : Fin 32 := 19
/-- The length of `C`. -/
abbrev cnt : Fin 32 := 20
/-- The index of the scan. -/
abbrev i : Fin 32 := 21
/-- The number of entries of `C` below `a`. -/
abbrev j : Fin 32 := 22
/-- `1` if `a` is an entry of `C`. -/
abbrev dup : Fin 32 := 23
/-- Address scratch. -/
abbrev addr : Fin 32 := 24
/-- Constant one. -/
abbrev one : Fin 32 := 25
/-- Constant two. -/
abbrev two : Fin 32 := 26
/-- The length of the new array. -/
abbrev nc : Fin 32 := 27
/-- The position of the copied suffix. -/
abbrev t : Fin 32 := 28

/-- One entry of the scan: compare `a` with `C[i]`. -/
def scanBody : Code .standard 32 := ram[
  addr ← pc + one; addr ← addr + i; cPb ← *addr; cPa ← pa;
  ⟪LexCmpW.program.rename (natBank (by norm_num))⟫;
  if cRes = two then [ j ← j + one ] else [ t ← t ];
  if cRes = one then [ dup ← one ] else [ t ← t ];
  i ← i + one ]

/-- The scan of `C`. -/
def scan : Code .standard 32 := .loop (.lt i cnt) scanBody

/-- **Insertion** of the word list at `pa` into the sorted array at `pc`, as a fresh array. -/
def program : Code .standard 32 := ram[
  one ← #1; two ← #2; cnt ← *pc; i ← #0; j ← #0; dup ← #0;
  ⟪scan⟫;
  res ← frontier;
  if dup = one then [ nc ← cnt ] else [ nc ← cnt + one ];
  *res ← nc;
  aSrc ← pc + one; aDst ← res + one; aLen ← j;
  ⟪ArrayCopy.program.rename (natBank (by norm_num))⟫;
  if dup = one then [ t ← j ] else [ addr ← res + one; addr ← addr + j; *addr ← pa; t ← j + one ];
  aSrc ← pc + one; aSrc ← aSrc + j; aDst ← res + one; aDst ← aDst + t; aLen ← cnt - j;
  ⟪ArrayCopy.program.rename (natBank (by norm_num))⟫;
  frontier ← res + one; frontier ← frontier + nc ]

/-- The instruction bound, for `|a| ≤ n` and `|C| = c`. -/
def time (n c : ℕ) : ℕ := c * (22 * n + 39) + 7 * c + 38

/-- The cells allocated, for `|C| = c`. -/
def alloc (c : ℕ) : ℕ := c + 2

/-- `time` is monotone. -/
theorem time_mono {n n' c c' : ℕ} (hn : n ≤ n') (hc : c ≤ c') : time n c ≤ time n' c' := by
  unfold time
  have : c * (22 * n + 39) ≤ c' * (22 * n' + 39) := Nat.mul_le_mul hc (by omega)
  omega

/-- A register of the interface is not in the bank of the subroutines. -/
private theorem reg_ne {q : Fin 32} (hq : 16 ≤ q.val) (k : Fin 16) :
    natBank (k := 16) (n := 32) (by norm_num) k ≠ q :=
  natBank_ne _ hq k

/-- The invariant of the scan after the entries before `k`. -/
private def ScanInv (x : Data 32) (C : List (List ℕ)) (a : List ℕ) (k : ℕ) (y : Data 32) :
    Prop :=
  (∀ q : Fin 32, 16 ≤ q.val → q ≠ i → q ≠ j → q ≠ dup → q ≠ addr → q ≠ t →
    y.regs q = x.regs q) ∧ y.mem = x.mem ∧ y.regs j = belowCount a (C.take k) ∧
    y.regs dup = (if a ∈ C.take k then 1 else 0)

private theorem scanBody_step {w : ℕ} (hw : 2 ≤ w) {x : Data 32} {C : List (List ℕ)}
    {a : List ℕ} {Pc Pa F : ℕ} (hpc : x.regs pc = Pc) (hpa : x.regs pa = Pa)
    (hone : x.regs one = 1) (htwo : x.regs two = 2)
    (hC : WordListListAt w x.mem Pc C F) (ha : WordListAt w x.mem Pa a F) (hfit : Fits w F)
    (y : Data 32) (hy : ScanInv x C a (y.regs i) y)
    (hlt : y.regs i < C.length) :
    ∃ z, ExecWithin w scanBody y z (LexCmpW.time a.length + 11) ∧
      ScanInv x C a (y.regs i + 1) z ∧ z.regs i = y.regs i + 1 := by
  obtain ⟨hkeep, hmem, hj, hdup⟩ := hy
  obtain ⟨k, hk⟩ : ∃ k, y.regs i = k := ⟨_, rfl⟩
  rw [hk] at hj hdup hlt ⊢
  have ypc : y.regs pc = Pc := by
    rw [hkeep pc (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hpc]
  have ypa : y.regs pa = Pa := by
    rw [hkeep pa (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hpa]
  have yone : y.regs one = 1 := by
    rw [hkeep one (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hone]
  have ytwo : y.regs two = 2 := by
    rw [hkeep two (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), htwo]
  have hCF := hC.1
  have hPk : WordListAt w y.mem (y.mem (Pc + 1 + k)) C[k] F := by rw [hmem]; exact hC.2.2 k hlt
  obtain ⟨Q, hQ⟩ : ∃ Q, y.mem (Pc + 1 + k) = Q := ⟨_, rfl⟩
  rw [hQ] at hPk
  have f1 : Fits w (Pc + 1) := hfit.of_le (by omega)
  have f2 : Fits w (Pc + 1 + k) := hfit.of_le (by omega)
  have f3 : Fits w (k + 1) := hfit.of_le (by omega)
  have hjle : belowCount a (C.take k) ≤ k :=
    List.countP_le_length.trans (List.length_take_le _ _)
  have f4 : Fits w (belowCount a (C.take k) + 1) := hfit.of_le (by omega)
  unfold scanBody
  wram_exec [ypc, yone, hk, hQ, ypa]
  refine WP.name fun x₁ hx₁ => ?_
  have e₁ : x₁.regs cPa = Pa := by subst hx₁; wram_simp
  have e₂ : x₁.regs cPb = Q := by subst hx₁; wram_simp
  have em₁ : x₁.mem = y.mem := by subst hx₁; rfl
  have g₁ : ∀ q : Fin 32, 16 ≤ q.val → q ≠ addr → x₁.regs q = y.regs q := by
    intro q hq h₁
    have n₁ : q ≠ cPa := fun h => by subst h; simp at hq
    have n₂ : q ≠ cPb := fun h => by subst h; simp at hq
    subst hx₁; wram_simp
  wram_call (LexCmpW.exec_rename hw (natBank (k := 16) (n := 32) (by norm_num))
    (natBank_injective _) x₁ (l₁ := a) (l₂ := C[k]) (f := F)
    (by show WordListAt w x₁.mem (x₁.regs cPa) _ _; rw [e₁, em₁, hmem]; exact ha)
    (by show WordListAt w x₁.mem (x₁.regs cPb) _ _; rw [e₂, em₁]; exact hPk) hfit)
    with y₁ ⟨hres, hmem₁, -, -, hout₁⟩
  have hres' : y₁.regs cRes = cmpCode a C[k] := hres
  have k₁ : ∀ q : Fin 32, 16 ≤ q.val → q ≠ addr → y₁.regs q = y.regs q :=
    fun q hq h₁ => by rw [hout₁ q (reg_ne hq), g₁ q hq h₁]
  have y₁two : y₁.regs two = 2 := by rw [k₁ two (by decide) (by decide), ytwo]
  have y₁one : y₁.regs one = 1 := by rw [k₁ one (by decide) (by decide), yone]
  have y₁i : y₁.regs i = k := by rw [k₁ i (by decide) (by decide), hk]
  have y₁j : y₁.regs j = belowCount a (C.take k) := by rw [k₁ j (by decide) (by decide), hj]
  have y₁dup : y₁.regs dup = (if a ∈ C.take k then 1 else 0) := by
    rw [k₁ dup (by decide) (by decide), hdup]
  have hm₁ : y₁.mem = x.mem := by rw [hmem₁, em₁, hmem]
  have hcountS : belowCount a (C.take (k + 1)) =
      belowCount a (C.take k) + (if C[k] < a then 1 else 0) := by
    rw [List.take_succ_eq_append_getElem hlt, belowCount, List.countP_append, ← belowCount]
    simp
  have hmemS : a ∈ C.take (k + 1) ↔ a ∈ C.take k ∨ C[k] = a := by
    rw [List.take_succ_eq_append_getElem hlt, List.mem_append, List.mem_singleton]
    exact or_congr Iff.rfl eq_comm
  obtain ⟨o, hov⟩ : ∃ o, y₁.regs cRes = o := ⟨_, rfl⟩
  rw [hres'] at hov
  by_cases h2 : C[k] < a
  · have ho : o = 2 := by rw [← hov]; exact cmpCode_eq_two_iff.2 h2
    have hne : C[k] ≠ a := ne_of_lt h2
    wram_exec [hov, ho, y₁two, y₁one, y₁j, y₁i]
    refine ⟨⟨fun q hq h₁ h₂ h₃ h₄ h₅ => ?_, by wram_simp [hm₁], ?_, ?_⟩, by wram_simp [y₁i]⟩
    · wram_simp
      rw [k₁ q hq h₄, hkeep q hq h₁ h₂ h₃ h₄ h₅]
    · wram_simp
      rw [hcountS, ite_eq_left h2]
    · wram_simp [y₁dup]
      by_cases hm : a ∈ C.take k
      · rw [ite_eq_left hm, ite_eq_left (hmemS.2 (Or.inl hm))]
      · rw [ite_eq_right hm, ite_eq_right fun h => (hmemS.1 h).elim hm hne]
  · by_cases h1 : a = C[k]
    · have ho : o = 1 := by rw [← hov]; exact cmpCode_eq_one_iff.2 h1
      wram_exec [hov, ho, y₁two, y₁one, y₁j, y₁i]
      refine ⟨⟨fun q hq h₁ h₂ h₃ h₄ h₅ => ?_, by wram_simp [hm₁], ?_, ?_⟩, by wram_simp [y₁i]⟩
      · wram_simp
        rw [k₁ q hq h₄, hkeep q hq h₁ h₂ h₃ h₄ h₅]
      · wram_simp [y₁j]
        rw [hcountS, ite_eq_right h2, Nat.add_zero]
      · wram_simp
        rw [ite_eq_left (hmemS.2 (Or.inr h1.symm))]
    · have ho : o = 0 := by
        rw [← hov]
        unfold cmpCode
        rw [ite_eq_left (lt_of_le_of_ne (not_lt.1 h2) h1)]
      have hne : C[k] ≠ a := fun h => h1 h.symm
      wram_exec [hov, ho, y₁two, y₁one, y₁j, y₁i]
      refine ⟨⟨fun q hq h₁ h₂ h₃ h₄ h₅ => ?_, by wram_simp [hm₁], ?_, ?_⟩, by wram_simp [y₁i]⟩
      · wram_simp
        rw [k₁ q hq h₄, hkeep q hq h₁ h₂ h₃ h₄ h₅]
      · wram_simp [y₁j]
        rw [hcountS, ite_eq_right h2, Nat.add_zero]
      · wram_simp [y₁dup]
        by_cases hm : a ∈ C.take k
        · rw [ite_eq_left hm, ite_eq_left (hmemS.2 (Or.inl hm))]
        · rw [ite_eq_right hm, ite_eq_right fun h => (hmemS.1 h).elim hm hne]

/-- **The cells of a copied array**: the pointers of `C`, copied to `F`. -/
theorem copy_rep {w : ℕ} {m m' : ℕ → ℕ} {Pc F : ℕ} {C : List (List ℕ)}
    (hC : WordListListAt w m Pc C F) (hlen : m' F = C.length)
    (hcp : ∀ k < C.length, m' (F + 1 + k) = m (Pc + 1 + k)) (hm : ∀ c < F, m' c = m c) :
    WordListListAt w m' F C (F + 1 + C.length) := by
  refine ⟨le_rfl, hlen, fun k hk => ?_⟩
  rw [hcp k hk]
  exact ((hC.2.2 k hk).mono_mem hm).mono (by omega)

/-- **The cells of an array with an insertion**: the first `jj` pointers of `C`, the pointer to
`a`, then the remaining pointers of `C`, at `F`. -/
theorem insertIdx_rep {w : ℕ} {m m' : ℕ → ℕ} {Pc Pa F jj : ℕ} {C : List (List ℕ)}
    {a : List ℕ} (hjj : jj ≤ C.length) (hC : WordListListAt w m Pc C F)
    (ha : WordListAt w m Pa a F) (hlen : m' F = C.length + 1)
    (hpre : ∀ k < jj, m' (F + 1 + k) = m (Pc + 1 + k)) (hmid : m' (F + 1 + jj) = Pa)
    (hsuf : ∀ k < C.length - jj, m' (F + 1 + (jj + 1) + k) = m (Pc + 1 + jj + k))
    (hm : ∀ c < F, m' c = m c) :
    WordListListAt w m' F (C.insertIdx jj a) (F + 1 + (C.length + 1)) := by
  have hlenI : (C.insertIdx jj a).length = C.length + 1 :=
    List.length_insertIdx_of_le_length hjj a
  refine ⟨by rw [hlenI], by rw [hlenI, hlen], fun k hk => ?_⟩
  rw [hlenI] at hk
  rcases lt_trichotomy k jj with hlt | rfl | hgt
  · rw [List.getElem_insertIdx_of_lt hlt, hpre k hlt]
    exact ((hC.2.2 k (by omega)).mono_mem hm).mono (by omega)
  · rw [List.getElem_insertIdx_self, hmid]
    exact (ha.mono_mem hm).mono (by omega)
  · rw [List.getElem_insertIdx_of_gt hgt]
    have e : F + 1 + k = F + 1 + (jj + 1) + (k - 1 - jj) := by omega
    rw [e, hsuf (k - 1 - jj) (by omega),
      show Pc + 1 + jj + (k - 1 - jj) = Pc + 1 + (k - 1) by omega]
    exact ((hC.2.2 (k - 1) (by omega)).mono_mem hm).mono (by omega)

/-- The scan on the word RAM: afterwards `j` holds `belowCount a C` and `dup` the flag of
`a ∈ C`. -/
private theorem scan_exec {w : ℕ} (hw : 2 ≤ w) (y₀ : Data 32) {C : List (List ℕ)}
    {a : List ℕ} {Pc Pa F : ℕ} (hpc : y₀.regs pc = Pc) (hpa : y₀.regs pa = Pa)
    (hcnt : y₀.regs cnt = C.length) (hone : y₀.regs one = 1) (htwo : y₀.regs two = 2)
    (hi0 : y₀.regs i = 0) (hj0 : y₀.regs j = 0) (hd0 : y₀.regs dup = 0)
    (hC : WordListListAt w y₀.mem Pc C F) (ha : WordListAt w y₀.mem Pa a F) (hfit : Fits w F) :
    ∃ z, ExecWithin w scan y₀ z (C.length * (LexCmpW.time a.length + 13) + 2) ∧
      ScanInv y₀ C a C.length z := by
  have hI : ScanInv y₀ C a (y₀.regs i) y₀ := by
    rw [hi0]
    refine ⟨fun q _ _ _ _ _ _ => rfl, rfl, ?_, ?_⟩
    · rw [hj0]; simp
    · rw [hd0]; simp
  obtain ⟨z, hz, hzI, -⟩ := ExecWithin.loop_count (index := i) (limit := cnt) (N := C.length)
    (T := LexCmpW.time a.length + 11) (body := scanBody) (ScanInv y₀ C a)
    (fun y hy => by
      rw [hy.1 cnt (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hcnt])
    (fun y hy hlt => scanBody_step hw hpc hpa hone htwo hC ha hfit y hy hlt)
    (by omega) hI
  rw [hi0, Nat.sub_zero] at hz
  exact ⟨z, hz, hzI⟩

/-- **Insertion on the word RAM.** With a strictly increasing list `C` of word lists at `pc`
(`WordListListAt`) and a word list `a` with `|a| ≤ n` at `pa`, all below the frontier `f`, and
`f + |C| + 2` fitting a word, the program writes the array of `Keys.insertByKey id a C` (pointers to
the given lists) at `f`, leaves `f` in `res` and moves the frontier to at most `f + |C| + 2`, within
`time n |C|` instructions. Memory below `f` and the registers `pc`, `pa` are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 32) {C : List (List ℕ)} {a : List ℕ} {f n : ℕ}
    (hf : x.regs frontier = f) (hC : WordListListAt w x.mem (x.regs pc) C f)
    (ha : WordListAt w x.mem (x.regs pa) a f) (hsort : C.Pairwise (· < ·)) (hn : a.length ≤ n)
    (hfit : Fits w (f + alloc C.length)) :
    ∃ y, ExecWithin w program x y (time n C.length) ∧ y.regs res = f ∧
      WordListListAt w y.mem f (Keys.insertByKey id a C) (y.regs frontier) ∧
      y.regs frontier ≤ f + alloc C.length ∧ (∀ c < f, y.mem c = x.mem c) ∧
      y.regs pc = x.regs pc ∧ y.regs pa = x.regs pa := by
  unfold alloc at hfit ⊢
  obtain ⟨Pc, hPc⟩ : ∃ v, x.regs pc = v := ⟨_, rfl⟩
  obtain ⟨Pa, hPa⟩ : ∃ v, x.regs pa = v := ⟨_, rfl⟩
  rw [hPc] at hC
  rw [hPa] at ha
  have hCf := hC.1
  have hcntv := hC.2.1
  have f1 : Fits w 1 := fits_one (by omega)
  have f2 : Fits w 2 := by
    show 2 < 2 ^ w
    have : 2 ^ 2 ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw
    omega
  have hjj := belowCount_le a C
  set jj := belowCount a C with hjjdef
  have hfitf : Fits w f := hfit.of_le (by omega)
  unfold program
  wram_exec [hPc, hcntv]
  refine WP.name fun y₀ hy₀ => ?_
  have y₀pc : y₀.regs pc = Pc := by subst hy₀; wram_simp [hPc]
  have y₀pa : y₀.regs pa = Pa := by subst hy₀; wram_simp [hPa]
  have y₀cnt : y₀.regs cnt = C.length := by subst hy₀; wram_simp
  have y₀one : y₀.regs one = 1 := by subst hy₀; wram_simp
  have y₀two : y₀.regs two = 2 := by subst hy₀; wram_simp
  have y₀i : y₀.regs i = 0 := by subst hy₀; wram_simp
  have y₀j : y₀.regs j = 0 := by subst hy₀; wram_simp
  have y₀d : y₀.regs dup = 0 := by subst hy₀; wram_simp
  have y₀f : y₀.regs frontier = f := by subst hy₀; wram_simp [hf]
  have em₀ : y₀.mem = x.mem := by subst hy₀; rfl
  obtain ⟨z, hz, hzk, hzm, hzj, hzd⟩ := scan_exec hw y₀ y₀pc y₀pa y₀cnt y₀one y₀two y₀i y₀j y₀d
    (by rw [em₀]; exact hC) (by rw [em₀]; exact ha) hfitf
  refine WP.of_execWithin hz ?_
  rw [List.take_length] at hzj hzd
  rw [← hjjdef] at hzj
  have zpc : z.regs pc = Pc := by
    rw [hzk pc (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), y₀pc]
  have zpa : z.regs pa = Pa := by
    rw [hzk pa (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), y₀pa]
  have zcnt : z.regs cnt = C.length := by
    rw [hzk cnt (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), y₀cnt]
  have zone : z.regs one = 1 := by
    rw [hzk one (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), y₀one]
  have zf : z.regs frontier = f := by
    rw [hzk frontier (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), y₀f]
  have hzm' : z.mem = x.mem := by rw [hzm, em₀]
  have hTl : C.length * (LexCmpW.time a.length + 13) ≤ C.length * (22 * n + 39) :=
    Nat.mul_le_mul_left _ (by unfold LexCmpW.time; omega)
  have f3 : Fits w (f + 1) := hfit.of_le (by omega)
  have f4 : Fits w (Pc + 1) := hfit.of_le (by omega)
  have f5 : Fits w (C.length + 1) := hfit.of_le (by omega)
  have f6 : Fits w (f + 1 + jj) := hfit.of_le (by omega)
  have f7 : Fits w (Pc + 1 + jj) := hfit.of_le (by omega)
  have f8 : Fits w (jj + 1) := hfit.of_le (by omega)
  have f9 : Fits w (f + 1 + (jj + 1)) := hfit.of_le (by omega)
  have f10 : Fits w (f + 1 + jj + 1) := hfit.of_le (by omega)
  by_cases hm : a ∈ C
  · -- `a` is present: copy `C`
    have hzd' : z.regs dup = 1 := by rw [hzd, ite_eq_left hm]
    wram_exec [zf, hzd', zone, zcnt, zpc, hzj]
    refine WP.name fun x₁ hx₁ => ?_
    have em₁ : x₁.mem = Function.update x.mem f C.length := by subst hx₁; wram_simp [hzm']
    have g₁ : ∀ q : Fin 32, 7 ≤ q.val → q ≠ res → q ≠ nc → x₁.regs q = z.regs q := by
      intro q hq h₁ h₂
      have n₁ : q ≠ aSrc := fun h => by subst h; simp at hq
      have n₂ : q ≠ aDst := fun h => by subst h; simp at hq
      have n₃ : q ≠ aLen := fun h => by subst h; simp at hq
      subst hx₁; wram_simp
    have x₁res : x₁.regs res = f := by subst hx₁; wram_simp [zf]
    have x₁nc : x₁.regs nc = C.length := by subst hx₁; wram_simp [zcnt]
    wram_call (wordCopy_exec (r := 32) (by norm_num) x₁ (s := Pc + 1) (d := f + 1) (k := jj)
      (by subst hx₁; wram_simp [zpc, zone]) (by subst hx₁; wram_simp [zf, zone])
      (by subst hx₁; wram_simp [hzj]) f1 (hfit.of_le (by omega)) f6 (Or.inl (by omega)))
      with y₂ ⟨hm₂, hk₂⟩
    have y₂dup : y₂.regs dup = 1 := by rw [hk₂ dup (by decide), g₁ dup (by decide) (by decide)
      (by decide), hzd']
    have y₂one : y₂.regs one = 1 := by rw [hk₂ one (by decide), g₁ one (by decide) (by decide)
      (by decide), zone]
    have y₂j : y₂.regs j = jj := by rw [hk₂ j (by decide), g₁ j (by decide) (by decide)
      (by decide), hzj]
    have y₂pc : y₂.regs pc = Pc := by rw [hk₂ pc (by decide), g₁ pc (by decide) (by decide)
      (by decide), zpc]
    have y₂pa : y₂.regs pa = Pa := by rw [hk₂ pa (by decide), g₁ pa (by decide) (by decide)
      (by decide), zpa]
    have y₂cnt : y₂.regs cnt = C.length := by rw [hk₂ cnt (by decide), g₁ cnt (by decide)
      (by decide) (by decide), zcnt]
    have y₂res : y₂.regs res = f := by rw [hk₂ res (by decide), x₁res]
    have y₂nc : y₂.regs nc = C.length := by rw [hk₂ nc (by decide), x₁nc]
    have f11 : Fits w (Pc + 1 + jj + (C.length - jj)) := hfit.of_le (by omega)
    have f12 : Fits w (f + 1 + jj + (C.length - jj)) := hfit.of_le (by omega)
    wram_exec [y₂dup, y₂one, y₂j, y₂pc, y₂res, y₂cnt]
    refine WP.name fun x₃ hx₃ => ?_
    have g₃ : ∀ q : Fin 32, 7 ≤ q.val → q ≠ t → x₃.regs q = y₂.regs q := by
      intro q hq h₁
      have n₁ : q ≠ aSrc := fun h => by subst h; simp at hq
      have n₂ : q ≠ aDst := fun h => by subst h; simp at hq
      have n₃ : q ≠ aLen := fun h => by subst h; simp at hq
      subst hx₃; wram_simp
    wram_call (wordCopy_exec (r := 32) (by norm_num) x₃ (s := Pc + 1 + jj) (d := f + 1 + jj)
      (k := C.length - jj) (by subst hx₃; wram_simp [y₂pc, y₂one, y₂j])
      (by subst hx₃; wram_simp [y₂res, y₂one, y₂j]) (by subst hx₃; wram_simp [y₂cnt, y₂j])
      f1 f11 f12 (Or.inl (by omega)))
      with y₃ ⟨hm₃, hk₃⟩
    have y₃res : y₃.regs res = f := by rw [hk₃ res (by decide), g₃ res (by decide) (by decide),
      y₂res]
    have y₃nc : y₃.regs nc = C.length := by rw [hk₃ nc (by decide), g₃ nc (by decide)
      (by decide), y₂nc]
    have y₃one : y₃.regs one = 1 := by rw [hk₃ one (by decide), g₃ one (by decide) (by decide),
      y₂one]
    have y₃pc : y₃.regs pc = Pc := by rw [hk₃ pc (by decide), g₃ pc (by decide) (by decide),
      y₂pc]
    have y₃pa : y₃.regs pa = Pa := by rw [hk₃ pa (by decide), g₃ pa (by decide) (by decide),
      y₂pa]
    have em₃ : x₃.mem = y₂.mem := by subst hx₃; rfl
    -- the memory
    have hlow : ∀ c < f, y₃.mem c = x.mem c := by
      intro c hc
      rw [hm₃, em₃, ArrayCopy.copyPrefix_outside (by omega), hm₂,
        ArrayCopy.copyPrefix_outside (by omega), em₁, Function.update_of_ne (by omega)]
    have hcell : y₃.mem f = C.length := by
      rw [hm₃, em₃, ArrayCopy.copyPrefix_outside (by omega), hm₂,
        ArrayCopy.copyPrefix_outside (by omega), em₁, Function.update_self]
    have hcp : ∀ k < C.length, y₃.mem (f + 1 + k) = x.mem (Pc + 1 + k) := by
      intro k hk
      by_cases hkj : k < jj
      · rw [hm₃, em₃, ArrayCopy.copyPrefix_outside (by omega), hm₂,
          ArrayCopy.copyPrefix_read hkj, em₁, Function.update_of_ne (by omega)]
      · have e : f + 1 + k = f + 1 + jj + (k - jj) := by omega
        rw [e, hm₃, em₃, ArrayCopy.copyPrefix_read (by omega), hm₂,
          ArrayCopy.copyPrefix_outside (by omega), em₁, Function.update_of_ne (by omega),
          show Pc + 1 + jj + (k - jj) = Pc + 1 + k by omega]
    have hrep := copy_rep hC hcell hcp hlow
    rw [insertByKey_id_eq hsort, ite_eq_left hm]
    wram_exec [y₃res, y₃one, y₃nc]
    refine ⟨?_, by wram_simp [y₃res], ?_, by wram_simp [y₃res, y₃one, y₃nc]; omega,
      fun c hc => by wram_simp; exact hlow c hc, by wram_simp [y₃pc, hPc],
      by wram_simp [y₃pa, hPa]⟩
    · unfold time
      generalize C.length * (22 * n + 39) = A at hTl ⊢
      generalize C.length * (LexCmpW.time a.length + 13) = B at hTl ⊢
      omega
    · wram_simp [y₃res, y₃one, y₃nc]
      exact hrep
  · -- `a` is new: insert it after the entries below it
    have hzd' : z.regs dup = 0 := by rw [hzd, ite_eq_right hm]
    have hd1 : ¬(0 : ℕ) = 1 := by decide
    wram_exec [zf, hzd', zone, zcnt, zpc, hzj, hd1]
    refine WP.name fun x₁ hx₁ => ?_
    have em₁ : x₁.mem = Function.update x.mem f (C.length + 1) := by
      subst hx₁; wram_simp [hzm']
    have g₁ : ∀ q : Fin 32, 7 ≤ q.val → q ≠ res → q ≠ nc → x₁.regs q = z.regs q := by
      intro q hq h₁ h₂
      have n₁ : q ≠ aSrc := fun h => by subst h; simp at hq
      have n₂ : q ≠ aDst := fun h => by subst h; simp at hq
      have n₃ : q ≠ aLen := fun h => by subst h; simp at hq
      subst hx₁; wram_simp
    have x₁res : x₁.regs res = f := by subst hx₁; wram_simp [zf]
    have x₁nc : x₁.regs nc = C.length + 1 := by subst hx₁; wram_simp [zcnt]
    wram_call (wordCopy_exec (r := 32) (by norm_num) x₁ (s := Pc + 1) (d := f + 1) (k := jj)
      (by subst hx₁; wram_simp [zpc, zone]) (by subst hx₁; wram_simp [zf, zone])
      (by subst hx₁; wram_simp [hzj]) f1 (hfit.of_le (by omega)) f6 (Or.inl (by omega)))
      with y₂ ⟨hm₂, hk₂⟩
    have y₂dup : y₂.regs dup = 0 := by rw [hk₂ dup (by decide), g₁ dup (by decide) (by decide)
      (by decide), hzd']
    have y₂one : y₂.regs one = 1 := by rw [hk₂ one (by decide), g₁ one (by decide) (by decide)
      (by decide), zone]
    have y₂j : y₂.regs j = jj := by rw [hk₂ j (by decide), g₁ j (by decide) (by decide)
      (by decide), hzj]
    have y₂pc : y₂.regs pc = Pc := by rw [hk₂ pc (by decide), g₁ pc (by decide) (by decide)
      (by decide), zpc]
    have y₂pa : y₂.regs pa = Pa := by rw [hk₂ pa (by decide), g₁ pa (by decide) (by decide)
      (by decide), zpa]
    have y₂cnt : y₂.regs cnt = C.length := by rw [hk₂ cnt (by decide), g₁ cnt (by decide)
      (by decide) (by decide), zcnt]
    have y₂res : y₂.regs res = f := by rw [hk₂ res (by decide), x₁res]
    have y₂nc : y₂.regs nc = C.length + 1 := by rw [hk₂ nc (by decide), x₁nc]
    have f11 : Fits w (Pc + 1 + jj + (C.length - jj)) := hfit.of_le (by omega)
    have f12 : Fits w (f + 1 + (jj + 1) + (C.length - jj)) := hfit.of_le (by omega)
    wram_exec [y₂dup, y₂one, y₂j, y₂pc, y₂res, y₂cnt, y₂pa, hd1]
    refine WP.name fun x₃ hx₃ => ?_
    have g₃ : ∀ q : Fin 32, 7 ≤ q.val → q ≠ t → q ≠ addr → x₃.regs q = y₂.regs q := by
      intro q hq h₁ h₂
      have n₁ : q ≠ aSrc := fun h => by subst h; simp at hq
      have n₂ : q ≠ aDst := fun h => by subst h; simp at hq
      have n₃ : q ≠ aLen := fun h => by subst h; simp at hq
      subst hx₃; wram_simp
    have em₃ : x₃.mem = Function.update y₂.mem (f + 1 + jj) Pa := by subst hx₃; wram_simp
    wram_call (wordCopy_exec (r := 32) (by norm_num) x₃ (s := Pc + 1 + jj)
      (d := f + 1 + (jj + 1)) (k := C.length - jj) (by subst hx₃; wram_simp [y₂pc, y₂one, y₂j])
      (by subst hx₃; wram_simp [y₂res, y₂one, y₂j]) (by subst hx₃; wram_simp [y₂cnt, y₂j])
      f1 f11 f12 (Or.inl (by omega)))
      with y₃ ⟨hm₃, hk₃⟩
    have y₃res : y₃.regs res = f := by rw [hk₃ res (by decide), g₃ res (by decide) (by decide)
      (by decide), y₂res]
    have y₃nc : y₃.regs nc = C.length + 1 := by rw [hk₃ nc (by decide), g₃ nc (by decide)
      (by decide) (by decide), y₂nc]
    have y₃one : y₃.regs one = 1 := by rw [hk₃ one (by decide), g₃ one (by decide) (by decide)
      (by decide), y₂one]
    have y₃pc : y₃.regs pc = Pc := by rw [hk₃ pc (by decide), g₃ pc (by decide) (by decide)
      (by decide), y₂pc]
    have y₃pa : y₃.regs pa = Pa := by rw [hk₃ pa (by decide), g₃ pa (by decide) (by decide)
      (by decide), y₂pa]
    -- the memory
    have hlow : ∀ c < f, y₃.mem c = x.mem c := by
      intro c hc
      rw [hm₃, em₃, ArrayCopy.copyPrefix_outside (by omega), Function.update_of_ne (by omega),
        hm₂, ArrayCopy.copyPrefix_outside (by omega), em₁, Function.update_of_ne (by omega)]
    have hcell : y₃.mem f = C.length + 1 := by
      rw [hm₃, em₃, ArrayCopy.copyPrefix_outside (by omega), Function.update_of_ne (by omega),
        hm₂, ArrayCopy.copyPrefix_outside (by omega), em₁, Function.update_self]
    have hpre : ∀ k < jj, y₃.mem (f + 1 + k) = x.mem (Pc + 1 + k) := by
      intro k hk
      rw [hm₃, em₃, ArrayCopy.copyPrefix_outside (by omega), Function.update_of_ne (by omega),
        hm₂, ArrayCopy.copyPrefix_read hk, em₁, Function.update_of_ne (by omega)]
    have hmid : y₃.mem (f + 1 + jj) = Pa := by
      rw [hm₃, em₃, ArrayCopy.copyPrefix_outside (by omega), Function.update_self]
    have hsuf : ∀ k < C.length - jj,
        y₃.mem (f + 1 + (jj + 1) + k) = x.mem (Pc + 1 + jj + k) := by
      intro k hk
      rw [hm₃, em₃, ArrayCopy.copyPrefix_read hk, Function.update_of_ne (by omega), hm₂,
        ArrayCopy.copyPrefix_outside (by omega), em₁, Function.update_of_ne (by omega)]
    have hrep := insertIdx_rep hjj hC ha hcell hpre hmid hsuf hlow
    rw [insertByKey_id_eq hsort, ite_eq_right hm]
    wram_exec [y₃res, y₃one, y₃nc]
    refine ⟨?_, by wram_simp [y₃res], ?_, by wram_simp [y₃res, y₃one, y₃nc]; omega,
      fun c hc => by wram_simp; exact hlow c hc, by wram_simp [y₃pc, hPc],
      by wram_simp [y₃pa, hPa]⟩
    · unfold time
      generalize C.length * (22 * n + 39) = A at hTl ⊢
      generalize C.length * (LexCmpW.time a.length + 13) = B at hTl ⊢
      omega
    · wram_simp [y₃res, y₃one, y₃nc]
      rw [show f + 1 + (C.length + 1) = f + 1 + C.length + 1 by omega] at hrep
      exact hrep

/-- **Insertion on renamed registers.** `InsertW.exec` for the program run on the registers chosen
by an injective `g`; the registers outside the image of `g` keep their contents. -/
theorem exec_rename {r w : ℕ} (hw : 2 ≤ w) (g : Fin 32 → Fin r) (hg : g.Injective) (x : Data r)
    {C : List (List ℕ)} {a : List ℕ} {f n : ℕ} (hf : x.regs (g frontier) = f)
    (hC : WordListListAt w x.mem (x.regs (g pc)) C f) (ha : WordListAt w x.mem (x.regs (g pa)) a f)
    (hsort : C.Pairwise (· < ·)) (hn : a.length ≤ n) (hfit : Fits w (f + alloc C.length)) :
    ∃ y, ExecWithin w (program.rename g) x y (time n C.length) ∧ y.regs (g res) = f ∧
      WordListListAt w y.mem f (Keys.insertByKey id a C) (y.regs (g frontier)) ∧
      y.regs (g frontier) ≤ f + alloc C.length ∧ (∀ c < f, y.mem c = x.mem c) ∧
      y.regs (g pc) = x.regs (g pc) ∧ y.regs (g pa) = x.regs (g pa) ∧
      ∀ j, (∀ i, g i ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hf hC ha hsort hn hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, hframe⟩

end InsertW


/-! ### `SortDedupW`: sorting a list of word lists, without repetitions -/

namespace SortDedupW

/-- Bank register: `InsertW.pc`. -/
abbrev iPc : Fin 48 := 16
/-- Bank register: `InsertW.pa`. -/
abbrev iPa : Fin 48 := 17
/-- Bank register: `InsertW.frontier`. -/
abbrev iFr : Fin 48 := 18
/-- Bank register: `InsertW.res`. -/
abbrev iRes : Fin 48 := 19
/-- Input: the address of the list `L` of word lists (`WordListListAt`; preserved). -/
abbrev pq : Fin 48 := 32
/-- The frontier. -/
abbrev frontier : Fin 48 := 33
/-- Output: the address of the sorted array. -/
abbrev res : Fin 48 := 34
/-- The length of `L`. -/
abbrev n : Fin 48 := 35
/-- The number of entries inserted. -/
abbrev i : Fin 48 := 36
/-- The address of the current sorted array. -/
abbrev cur : Fin 48 := 37
/-- Address scratch. -/
abbrev addr : Fin 48 := 38
/-- Constant one. -/
abbrev one : Fin 48 := 39
/-- Constant zero. -/
abbrev zero : Fin 48 := 40
/-- The pointer to the entry inserted. -/
abbrev t : Fin 48 := 41

/-- Insert the entry `L[i]` (`InsertW`). -/
def body : Code .standard 48 := ram[
  addr ← pq + one; addr ← addr + i; t ← *addr; iPc ← cur; iPa ← t; iFr ← frontier;
  ⟪InsertW.program.rename (natBank (by norm_num))⟫;
  cur ← iRes; frontier ← iFr; i ← i + one ]

/-- All entries. -/
def loop : Code .standard 48 := .loop (.lt i n) body

/-- **Sorting with removal of duplicates**: insert the entries one by one into a sorted array,
starting from the empty array. -/
def program : Code .standard 48 := ram[
  one ← #1; zero ← #0; n ← *pq; cur ← frontier; *cur ← zero; frontier ← cur + one; i ← #0;
  ⟪loop⟫; res ← cur ]

/-- The instruction bound, for `n` entries of length at most `ℓ`. -/
def time (n ℓ : ℕ) : ℕ := n * (InsertW.time ℓ n + 11) + 10

/-- The cells allocated, for `n` entries. -/
def alloc (n : ℕ) : ℕ := 1 + n * (n + 2)

/-- `time` is monotone. -/
theorem time_mono {n n' ℓ ℓ' : ℕ} (hn : n ≤ n') (hℓ : ℓ ≤ ℓ') : time n ℓ ≤ time n' ℓ' := by
  unfold time
  have := InsertW.time_mono hℓ hn
  have : n * (InsertW.time ℓ n + 11) ≤ n' * (InsertW.time ℓ' n' + 11) :=
    Nat.mul_le_mul hn (by omega)
  omega

/-- A register of the interface is not in the bank of `InsertW`. -/
private theorem reg_ne {q : Fin 48} (hq : 32 ≤ q.val) (k : Fin 32) :
    natBank (k := 32) (n := 48) (by norm_num) k ≠ q :=
  natBank_ne _ hq k

/-- The invariant after `k` insertions. -/
private structure Inv (w : ℕ) (x₀ : Data 48) (L : List (List ℕ)) (f k : ℕ) (y : Data 48) :
    Prop where
  keep : ∀ q : Fin 48, 32 ≤ q.val → q ≠ i → q ≠ cur → q ≠ frontier → q ≠ addr → q ≠ t →
    y.regs q = x₀.regs q
  i_eq : y.regs i = k
  cur_lo : f ≤ y.regs cur
  rep : WordListListAt w y.mem (y.regs cur) (sortDedupL (L.take k)) (y.regs frontier)
  hi : y.regs frontier ≤ f + 1 + k * (L.length + 2)
  mem_lt : ∀ c < f, y.mem c = x₀.mem c

private theorem body_step {w : ℕ} (hw : 2 ≤ w) {x₀ : Data 48} {L : List (List ℕ)} {f ℓ Q : ℕ}
    (hpq : x₀.regs pq = Q) (hone : x₀.regs one = 1)
    (hL : WordListListAt w x₀.mem Q L f) (hℓ : ∀ s ∈ L, s.length ≤ ℓ)
    (hfit : Fits w (f + alloc L.length)) (y : Data 48) (hy : Inv w x₀ L f (y.regs i) y)
    (hlt : y.regs i < L.length) :
    ∃ z, ExecWithin w body y z (InsertW.time ℓ L.length + 9) ∧
      Inv w x₀ L f (y.regs i + 1) z ∧ z.regs i = y.regs i + 1 := by
  obtain ⟨k, hk⟩ : ∃ k, y.regs i = k := ⟨_, rfl⟩
  rw [hk] at hy hlt ⊢
  obtain ⟨hkeep, -, hcur, hrep, hhi, hmem⟩ := hy
  have ypq : y.regs pq = Q := by
    rw [hkeep pq (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hpq]
  have yone : y.regs one = 1 := by
    rw [hkeep one (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hone]
  obtain ⟨Cu, hCu⟩ : ∃ v, y.regs cur = v := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ v, y.regs frontier = v := ⟨_, rfl⟩
  rw [hCu, hF] at hrep
  rw [hF] at hhi
  rw [hCu] at hcur
  have hLf := hL.1
  have hFf : f ≤ F := le_trans hcur (by have := hrep.1; omega)
  have hPk : WordListAt w y.mem (y.mem (Q + 1 + k)) L[k] F := by
    rw [hmem _ (by omega)]
    exact ((hL.2.2 k hlt).mono_mem fun c hc => hmem c hc).mono hFf
  obtain ⟨P, hP⟩ : ∃ v, y.mem (Q + 1 + k) = v := ⟨_, rfl⟩
  rw [hP] at hPk
  have hlenC : (sortDedupL (L.take k)).length ≤ k :=
    (length_sortDedupL_le _).trans (by simp)
  have hkA : (k + 1) * (L.length + 2) ≤ L.length * (L.length + 2) :=
    Nat.mul_le_mul_right _ hlt
  have hfF : Fits w (F + InsertW.alloc (sortDedupL (L.take k)).length) := by
    unfold InsertW.alloc
    refine hfit.of_le ?_
    unfold alloc
    rw [Nat.add_mul, Nat.one_mul] at hkA
    omega
  have f1 : Fits w (Q + 1) := hfit.of_le (by unfold alloc; omega)
  have f2 : Fits w (Q + 1 + k) := hfit.of_le (by unfold alloc; omega)
  have f3 : Fits w (k + 1) := hfit.of_le (by unfold alloc; omega)
  unfold body
  wram_exec [ypq, yone, hk, hP, hCu, hF]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = y.mem := by subst hx₁; rfl
  have g₁ : ∀ q : Fin 48, 32 ≤ q.val → q ≠ addr → q ≠ t → x₁.regs q = y.regs q := by
    intro q hq h₁ h₂
    have n₁ : q ≠ iPc := fun h => by subst h; simp at hq
    have n₂ : q ≠ iPa := fun h => by subst h; simp at hq
    have n₃ : q ≠ iFr := fun h => by subst h; simp at hq
    subst hx₁; wram_simp
  wram_call (InsertW.exec_rename hw (natBank (k := 32) (n := 48) (by norm_num))
    (natBank_injective _) x₁ (C := sortDedupL (L.take k)) (a := L[k]) (f := F) (n := ℓ)
    (by subst hx₁; wram_simp [hF])
    (by show WordListListAt w x₁.mem (x₁.regs iPc) _ _; rw [em₁]; subst hx₁; wram_simp [hCu]
        exact hrep)
    (by show WordListAt w x₁.mem (x₁.regs iPa) _ _; rw [em₁]; subst hx₁; wram_simp
        exact hPk)
    (pairwise_sortDedupL _) (hℓ _ (List.getElem_mem hlt)) hfF)
    with y₂ ⟨hres₂, hrep₂, hhi₂, hmem₂, -, -, hout₂⟩
  have hres₂' : y₂.regs iRes = F := hres₂
  have hrep₂' : WordListListAt w y₂.mem F (Keys.insertByKey id L[k] (sortDedupL (L.take k)))
      (y₂.regs iFr) := hrep₂
  have hhi₂' : y₂.regs iFr ≤ F + InsertW.alloc (sortDedupL (L.take k)).length := hhi₂
  have k₂ : ∀ q : Fin 48, 32 ≤ q.val → q ≠ addr → q ≠ t → y₂.regs q = y.regs q :=
    fun q hq h₁ h₂ => by rw [hout₂ q (reg_ne hq), g₁ q hq h₁ h₂]
  have y₂one : y₂.regs one = 1 := by rw [k₂ one (by decide) (by decide) (by decide), yone]
  have y₂i : y₂.regs i = k := by rw [k₂ i (by decide) (by decide) (by decide), hk]
  have hTm : InsertW.time ℓ (sortDedupL (L.take k)).length ≤ InsertW.time ℓ L.length :=
    InsertW.time_mono le_rfl (by omega)
  rw [← sortDedupL_take_succ hlt] at hrep₂'
  wram_exec [hres₂', y₂one, y₂i]
  refine ⟨⟨fun q hq h₁ h₂ h₃ h₄ h₅ => ?_, by wram_simp [y₂i], ?_, ?_, ?_, fun c hc => ?_⟩,
    by wram_simp [y₂i]⟩
  · wram_simp
    rw [k₂ q hq h₄ h₅, hkeep q hq h₁ h₂ h₃ h₄ h₅]
  · wram_simp [hres₂']
    exact hFf
  · wram_simp [hres₂']
    exact hrep₂'
  · wram_simp
    unfold InsertW.alloc at hhi₂'
    rw [Nat.add_mul, Nat.one_mul]
    omega
  · wram_simp
    rw [hmem₂ c (by omega), em₁, hmem c hc]

/-- **Sorting on the word RAM.** With a list `L` of word lists at `pq` (`WordListListAt`, entries of
length at most `ℓ`) below the frontier `f`, `w ≥ 2` and `f + 1 + |L| (|L| + 2)` fitting a word, the
program writes the array of `Keys.sortDedup L` (pointers to the given lists) at the address in
`res`, at or above `f`, and moves the frontier to at most `f + alloc |L|`, within `time |L| ℓ`
instructions. Memory below `f` and the register `pq` are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 48) {L : List (List ℕ)} {f ℓ : ℕ}
    (hf : x.regs frontier = f) (hL : WordListListAt w x.mem (x.regs pq) L f)
    (hℓ : ∀ s ∈ L, s.length ≤ ℓ) (hfit : Fits w (f + alloc L.length)) :
    ∃ y, ExecWithin w program x y (time L.length ℓ) ∧ f ≤ y.regs res ∧
      WordListListAt w y.mem (y.regs res) (Keys.sortDedup L) (y.regs frontier) ∧
      y.regs frontier ≤ f + alloc L.length ∧ (∀ c < f, y.mem c = x.mem c) ∧
      y.regs pq = x.regs pq := by
  obtain ⟨Q, hQ⟩ : ∃ v, x.regs pq = v := ⟨_, rfl⟩
  rw [hQ] at hL
  have hLf := hL.1
  have hnv := hL.2.1
  have f1 : Fits w 1 := fits_one (by omega)
  have f2 : Fits w (f + 1) := hfit.of_le (by unfold alloc; omega)
  unfold program
  wram_exec [hQ, hnv, hf]
  refine WP.name fun y₀ hy₀ => ?_
  have y₀i : y₀.regs i = 0 := by subst hy₀; wram_simp
  have y₀pq : y₀.regs pq = Q := by subst hy₀; wram_simp [hQ]
  have y₀n : y₀.regs n = L.length := by subst hy₀; wram_simp
  have y₀one : y₀.regs one = 1 := by subst hy₀; wram_simp
  have em₀ : ∀ c < f, y₀.mem c = x.mem c := by
    intro c hc; subst hy₀; wram_simp
  have hL₀ : WordListListAt w y₀.mem Q L f := hL.mono_mem em₀
  have hI₀ : Inv w y₀ L f (y₀.regs i) y₀ := by
    rw [y₀i]
    refine ⟨fun q _ _ _ _ _ _ => rfl, y₀i, by subst hy₀; wram_simp; omega, ?_, ?_, fun _ _ => rfl⟩
    · have hnil : sortDedupL (([] : List (List ℕ))) = [] := rfl
      rw [List.take_zero, hnil]
      subst hy₀
      wram_simp
      exact ⟨by simp, by simp, fun k hk => absurd hk (by simp)⟩
    · subst hy₀; wram_simp; omega
  obtain ⟨y, hy, hI, -⟩ := ExecWithin.loop_count (index := i) (limit := n) (N := L.length)
    (T := InsertW.time ℓ L.length + 9) (body := body) (Inv w y₀ L f)
    (fun y hy => by
      rw [hy.keep n (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), y₀n])
    (fun y hy hlt => body_step hw y₀pq y₀one hL₀ hℓ hfit y hy hlt) (by omega) hI₀
  rw [y₀i, Nat.sub_zero] at hy
  refine WP.of_execWithin hy ?_
  have hrep := hI.rep
  rw [List.take_length, sortDedupL_eq] at hrep
  wram_exec
  refine ⟨?_, by wram_simp; exact hI.cur_lo, by wram_simp; exact hrep,
    by wram_simp; unfold alloc; have := hI.hi; omega,
    fun c hc => by wram_simp; rw [hI.mem_lt c hc, em₀ c hc], ?_⟩
  · unfold time
    have e : L.length * (InsertW.time ℓ L.length + 9 + 2) =
        L.length * (InsertW.time ℓ L.length + 11) := rfl
    omega
  · wram_simp
    rw [hI.keep pq (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), y₀pq,
      hQ]

/-- **Sorting on renamed registers.** `SortDedupW.exec` for the program run on the registers chosen
by an injective `g`; the registers outside the image of `g` keep their contents. -/
theorem exec_rename {r w : ℕ} (hw : 2 ≤ w) (g : Fin 48 → Fin r) (hg : g.Injective) (x : Data r)
    {L : List (List ℕ)} {f ℓ : ℕ} (hf : x.regs (g frontier) = f)
    (hL : WordListListAt w x.mem (x.regs (g pq)) L f) (hℓ : ∀ s ∈ L, s.length ≤ ℓ)
    (hfit : Fits w (f + alloc L.length)) :
    ∃ y, ExecWithin w (program.rename g) x y (time L.length ℓ) ∧ f ≤ y.regs (g res) ∧
      WordListListAt w y.mem (y.regs (g res)) (Keys.sortDedup L) (y.regs (g frontier)) ∧
      y.regs (g frontier) ≤ f + alloc L.length ∧ (∀ c < f, y.mem c = x.mem c) ∧
      y.regs (g pq) = x.regs (g pq) ∧ ∀ j, (∀ i, g i ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hf hL hℓ hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, hframe⟩

end SortDedupW

/-! ### `ConcatW`: the framed concatenation of word lists -/

section ConcatF

/-- The total length of the first `k` lists. -/
def prefixSum (L : List (List ℕ)) (k : ℕ) : ℕ := ((L.take k).map List.length).sum

/-- One more list. -/
theorem prefixSum_succ {L : List (List ℕ)} {k : ℕ} (hk : k < L.length) :
    prefixSum L (k + 1) = prefixSum L k + L[k].length := by
  rw [prefixSum, prefixSum, List.take_succ_eq_append_getElem hk, List.map_append, List.sum_append]
  simp

/-- The prefix sums are at most the total length. -/
theorem prefixSum_le (L : List (List ℕ)) (k : ℕ) : prefixSum L k ≤ (L.map List.length).sum := by
  rw [prefixSum]
  conv_rhs => rw [← List.take_append_drop k L]
  rw [List.map_append, List.sum_append]
  omega

/-- All lists. -/
theorem prefixSum_length (L : List (List ℕ)) : prefixSum L L.length = (L.map List.length).sum := by
  rw [prefixSum, List.take_length]

/-- An entry of a concatenation, in the first part. -/
theorem getD_append_left' {l l' : List ℕ} {n : ℕ} (h : n < l.length) :
    (l ++ l').getD n 0 = l.getD n 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

/-- An entry of a concatenation, in the second part. -/
theorem getD_append_right' {l l' : List ℕ} {n : ℕ} (h : l.length ≤ n) :
    (l ++ l').getD n 0 = l'.getD (n - l.length) 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right h]

/-- The concatenation of the first `k + 1` lists. -/
theorem flatten_take_succ {L : List (List ℕ)} {k : ℕ} (hk : k < L.length) :
    (L.take (k + 1)).flatten = (L.take k).flatten ++ L[k] := by
  rw [List.take_succ_eq_append_getElem hk, List.flatten_append, List.flatten_singleton]

/-- The length of the concatenation of the first `k` lists. -/
theorem length_flatten_take (L : List (List ℕ)) (k : ℕ) :
    (L.take k).flatten.length = prefixSum L k := by
  rw [List.length_flatten, prefixSum]

end ConcatF

namespace ConcatW

/-- Bank register: the source of `ArrayCopy`. -/
abbrev aSrc : Fin 32 := 0
/-- Bank register: the destination of `ArrayCopy`. -/
abbrev aDst : Fin 32 := 1
/-- Bank register: the length of `ArrayCopy`. -/
abbrev aLen : Fin 32 := 2
/-- Input: the address of the list `L` of word lists (`WordListListAt`; preserved). -/
abbrev pq : Fin 32 := 8
/-- Input: the tag `t` (preserved). -/
abbrev tg : Fin 32 := 9
/-- The frontier. -/
abbrev frontier : Fin 32 := 10
/-- Output: the address of the framed word list, the initial frontier. -/
abbrev res : Fin 32 := 11
/-- The length of `L`. -/
abbrev n : Fin 32 := 12
/-- Loop index. -/
abbrev i : Fin 32 := 13
/-- The total length. -/
abbrev tot : Fin 32 := 14
/-- The pointer to the current list. -/
abbrev p : Fin 32 := 15
/-- The length of the current list. -/
abbrev len : Fin 32 := 16
/-- The next free cell of the output. -/
abbrev o : Fin 32 := 17
/-- Address scratch. -/
abbrev addr : Fin 32 := 18
/-- Constant one. -/
abbrev one : Fin 32 := 19
/-- Constant two. -/
abbrev two : Fin 32 := 20

/-- Add the length of `L[i]`. -/
def sumBody : Code .standard 32 := ram[
  addr ← pq + one; addr ← addr + i; p ← *addr; len ← *p; tot ← tot + len; i ← i + one ]

/-- The total length. -/
def sumLoop : Code .standard 32 := .loop (.lt i n) sumBody

/-- Copy the words of `L[i]` (`ArrayCopy`). -/
def copyBody : Code .standard 32 := ram[
  addr ← pq + one; addr ← addr + i; p ← *addr; len ← *p; aSrc ← p + one; aDst ← o; aLen ← len;
  ⟪ArrayCopy.program.rename (natBank (by norm_num))⟫;
  o ← o + len; i ← i + one ]

/-- All lists. -/
def copyLoop : Code .standard 32 := .loop (.lt i n) copyBody

/-- **The framed concatenation** `t :: W :: L.flatten` (`W` the total length), at the frontier. -/
def program : Code .standard 32 := ram[
  one ← #1; two ← #2; n ← *pq; tot ← #0; i ← #0; ⟪sumLoop⟫;
  res ← frontier; len ← tot + two; *res ← len; addr ← res + one; *addr ← tg; addr ← addr + one;
  *addr ← tot; o ← addr + one; i ← #0; ⟪copyLoop⟫; frontier ← o ]

/-- The instruction bound, for `n` lists and `W` words in all. -/
def time (n W : ℕ) : ℕ := 24 * n + 7 * W + 20

/-- The cells allocated, for `W` words in all. -/
def alloc (W : ℕ) : ℕ := W + 3

/-- `time` is monotone. -/
theorem time_mono {n n' W W' : ℕ} (hn : n ≤ n') (hW : W ≤ W') : time n W ≤ time n' W' := by
  unfold time; omega

/-- The invariant of the sum after `k` lists. -/
private def SumInv (x₀ : Data 32) (L : List (List ℕ)) (k : ℕ) (y : Data 32) : Prop :=
  (∀ q : Fin 32, 8 ≤ q.val → q ≠ i → q ≠ tot → q ≠ p → q ≠ len → q ≠ addr →
    y.regs q = x₀.regs q) ∧ y.mem = x₀.mem ∧ y.regs tot = prefixSum L k

private theorem sumBody_step {w : ℕ} {x₀ : Data 32} {L : List (List ℕ)} {Q f : ℕ}
    (hpq : x₀.regs pq = Q) (hone : x₀.regs one = 1) (hL : WordListListAt w x₀.mem Q L f)
    (hfit : Fits w (f + alloc (L.map List.length).sum)) (y : Data 32)
    (hy : SumInv x₀ L (y.regs i) y) (hlt : y.regs i < L.length) :
    ∃ z, ExecWithin w sumBody y z 6 ∧ SumInv x₀ L (y.regs i + 1) z ∧
      z.regs i = y.regs i + 1 := by
  obtain ⟨hkeep, hmem, htot⟩ := hy
  obtain ⟨k, hk⟩ : ∃ k, y.regs i = k := ⟨_, rfl⟩
  rw [hk] at htot hlt ⊢
  have ypq : y.regs pq = Q := by
    rw [hkeep pq (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hpq]
  have yone : y.regs one = 1 := by
    rw [hkeep one (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hone]
  have hLf := hL.1
  have hPk := hL.2.2 k hlt
  obtain ⟨P, hP⟩ : ∃ v, x₀.mem (Q + 1 + k) = v := ⟨_, rfl⟩
  rw [hP] at hPk
  have hlen := hPk.2.1
  have hS := prefixSum_succ hlt
  have hSle := prefixSum_le L (k + 1)
  have f1 : Fits w (Q + 1) := hfit.of_le (by unfold alloc; omega)
  have f2 : Fits w (Q + 1 + k) := hfit.of_le (by unfold alloc; omega)
  have f3 : Fits w (k + 1) := hfit.of_le (by unfold alloc; omega)
  have f4 : Fits w (prefixSum L k + L[k].length) := hfit.of_le (by unfold alloc; omega)
  unfold sumBody
  wram_exec [ypq, yone, hk, hmem, hP, hlen, htot]
  refine ⟨⟨fun q hq h₁ h₂ h₃ h₄ h₅ => ?_, by wram_simp [hmem], ?_⟩, by wram_simp [hk]⟩
  · wram_simp
    exact hkeep q hq h₁ h₂ h₃ h₄ h₅
  · wram_simp
    rw [hS]

/-- The invariant of the copy after `k` lists. -/
private def CopyInv (x₀ : Data 32) (L : List (List ℕ)) (f : ℕ) (k : ℕ) (y : Data 32) : Prop :=
  (∀ q : Fin 32, 8 ≤ q.val → q ≠ i → q ≠ p → q ≠ len → q ≠ o → q ≠ addr →
    y.regs q = x₀.regs q) ∧ k ≤ L.length ∧ y.regs i = k ∧ y.regs o = f + 3 + prefixSum L k ∧
    (∀ c < f + 3, y.mem c = x₀.mem c) ∧
    ∀ c < prefixSum L k, y.mem (f + 3 + c) = (L.take k).flatten.getD c 0

/-- The potential of the copy. -/
private def Φ (L : List (List ℕ)) (y : Data 32) : ℕ :=
  16 * (L.length - y.regs i) + 7 * ((L.map List.length).sum - prefixSum L (y.regs i))

private theorem copyBody_step {w : ℕ} {x₀ : Data 32} {L : List (List ℕ)} {Q f : ℕ}
    (hpq : x₀.regs pq = Q) (hone : x₀.regs one = 1) (hn : x₀.regs n = L.length)
    (hL : WordListListAt w x₀.mem Q L f)
    (hfit : Fits w (f + alloc (L.map List.length).sum)) (y : Data 32)
    (hy : CopyInv x₀ L f (y.regs i) y) (hc : (Cond.lt i n).Holds y) :
    ∃ z, ExecWithin w copyBody y z (7 * (L.getD (y.regs i) []).length + 13) ∧
      CopyInv x₀ L f (z.regs i) z ∧
      7 * (L.getD (y.regs i) []).length + 13 + 2 + Φ L z ≤ Φ L y := by
  obtain ⟨hkeep, hkle, hi, ho, hlow, hcells⟩ := hy
  obtain ⟨k, hk⟩ : ∃ k, y.regs i = k := ⟨_, rfl⟩
  rw [hk] at ho hcells hkle
  have yn : y.regs n = L.length := by
    rw [hkeep n (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hn]
  have hlt : k < L.length := by
    simp only [Cond.holds_lt] at hc
    rw [hk, yn] at hc
    exact hc
  have ypq : y.regs pq = Q := by
    rw [hkeep pq (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hpq]
  have yone : y.regs one = 1 := by
    rw [hkeep one (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hone]
  have hLf := hL.1
  have hPk := hL.2.2 k hlt
  obtain ⟨P, hP⟩ : ∃ v, x₀.mem (Q + 1 + k) = v := ⟨_, rfl⟩
  rw [hP] at hPk
  have hPf := hPk.1
  have hlen := hPk.2.1
  have hS := prefixSum_succ hlt
  have hSle := prefixSum_le L (k + 1)
  have ymQ : y.mem (Q + 1 + k) = P := by rw [hlow _ (by omega), hP]
  have ymP : y.mem P = L[k].length := by rw [hlow _ (by omega), hlen]
  have f1 : Fits w 1 := hfit.of_le (by unfold alloc; omega)
  have f2 : Fits w (Q + 1) := hfit.of_le (by unfold alloc; omega)
  have f3 : Fits w (Q + 1 + k) := hfit.of_le (by unfold alloc; omega)
  have f4 : Fits w (k + 1) := hfit.of_le (by unfold alloc; omega)
  have f5 : Fits w (P + 1) := hfit.of_le (by unfold alloc; omega)
  have f6 : Fits w (P + 1 + L[k].length) := hfit.of_le (by unfold alloc; omega)
  have f7 : Fits w (f + 3 + prefixSum L k + L[k].length) := hfit.of_le (by unfold alloc; omega)
  rw [hk, List.getD_eq_getElem _ _ hlt]
  refine WP.exists_execWithin ?_
  unfold copyBody
  wram_exec [ypq, yone, hk, ymQ, ymP, ho]
  refine WP.name fun x₁ hx₁ => ?_
  have g₁ : ∀ q : Fin 32, 8 ≤ q.val → q ≠ addr → q ≠ p → q ≠ len → x₁.regs q = y.regs q := by
    intro q hq h₁ h₂ h₃
    have n₁ : q ≠ aSrc := fun h => by subst h; simp at hq
    have n₂ : q ≠ aDst := fun h => by subst h; simp at hq
    have n₃ : q ≠ aLen := fun h => by subst h; simp at hq
    subst hx₁; wram_simp
  have em₁ : x₁.mem = y.mem := by subst hx₁; rfl
  have x₁len : x₁.regs len = L[k].length := by subst hx₁; wram_simp
  wram_call (wordCopy_exec (r := 32) (by norm_num) x₁ (s := P + 1)
    (d := f + 3 + prefixSum L k) (k := L[k].length)
    (by subst hx₁; wram_simp [yone]) (by subst hx₁; wram_simp [ho])
    (by subst hx₁; wram_simp) f1 f6 f7 (Or.inl (by omega)))
    with y₂ ⟨hm₂, hk₂⟩
  have y₂o : y₂.regs o = f + 3 + prefixSum L k := by
    rw [hk₂ o (by decide), g₁ o (by decide) (by decide) (by decide) (by decide), ho]
  have y₂len : y₂.regs len = L[k].length := by rw [hk₂ len (by decide), x₁len]
  have y₂i : y₂.regs i = k := by
    rw [hk₂ i (by decide), g₁ i (by decide) (by decide) (by decide) (by decide), hk]
  have y₂one : y₂.regs one = 1 := by
    rw [hk₂ one (by decide), g₁ one (by decide) (by decide) (by decide) (by decide), yone]
  wram_exec [y₂o, y₂len, y₂i, y₂one]
  refine ⟨⟨fun q hq h₁ h₂ h₃ h₄ h₅ => ?_, by wram_simp; omega, by wram_simp, ?_,
    fun c hc => ?_, fun c hc => ?_⟩, ?_⟩
  · wram_simp
    rw [hk₂ q (by omega), g₁ q hq h₅ h₂ h₃, hkeep q hq h₁ h₂ h₃ h₄ h₅]
  · wram_simp
    rw [hS]; omega
  · wram_simp
    rw [hm₂, em₁, ArrayCopy.copyPrefix_outside (by omega), hlow c hc]
  · wram_simp at hc ⊢
    rw [hS] at hc
    rw [hm₂, em₁, flatten_take_succ hlt]
    by_cases hcs : c < prefixSum L k
    · rw [ArrayCopy.copyPrefix_outside (by omega), hcells c hcs,
        getD_append_left' (by rw [length_flatten_take]; exact hcs)]
    · have e : f + 3 + c = f + 3 + prefixSum L k + (c - prefixSum L k) := by omega
      rw [e, ArrayCopy.copyPrefix_read (by omega), hlow _ (by omega),
        getD_append_right' (by rw [length_flatten_take]; omega), length_flatten_take,
        hPk.2.2 _ (by omega), List.getD_eq_getElem _ _ (by omega)]
  · unfold Φ
    wram_simp
    rw [hk, hS]
    omega

/-- **The framed concatenation on the word RAM.** With a list `L` of word lists at `pq`
(`WordListListAt`) below the frontier `f`, a tag `t` in `tg` and `f + W + 3` fitting a word (`W`
words in all), the program writes the word list `Keys.frame t L.flatten` at `f`, leaves `f` in `res`
and moves the frontier to `f + W + 3`, within `time |L| W` instructions. Memory below `f` and the
registers `pq`, `tg` are unchanged. -/
theorem exec {w : ℕ} (x : Data 32) {L : List (List ℕ)} {t f : ℕ} (hf : x.regs frontier = f)
    (htg : x.regs tg = t) (hL : WordListListAt w x.mem (x.regs pq) L f)
    (hfit : Fits w (f + alloc (L.map List.length).sum)) :
    ∃ y, ExecWithin w program x y (time L.length (L.map List.length).sum) ∧ y.regs res = f ∧
      WordListAt w y.mem f (Keys.frame t L.flatten) (y.regs frontier) ∧
      y.regs frontier = f + alloc (L.map List.length).sum ∧ (∀ c < f, y.mem c = x.mem c) ∧
      y.regs pq = x.regs pq ∧ y.regs tg = t := by
  obtain ⟨Q, hQ⟩ : ∃ v, x.regs pq = v := ⟨_, rfl⟩
  rw [hQ] at hL
  have hLf := hL.1
  have hnv := hL.2.1
  set W := (L.map List.length).sum with hW
  have f1 : Fits w 1 := hfit.of_le (by unfold alloc; omega)
  have f2 : Fits w 2 := hfit.of_le (by unfold alloc; omega)
  unfold program
  wram_exec [hQ, hnv]
  refine WP.name fun y₀ hy₀ => ?_
  have y₀i : y₀.regs i = 0 := by subst hy₀; wram_simp
  have y₀pq : y₀.regs pq = Q := by subst hy₀; wram_simp [hQ]
  have y₀one : y₀.regs one = 1 := by subst hy₀; wram_simp
  have y₀n : y₀.regs n = L.length := by subst hy₀; wram_simp
  have em₀ : y₀.mem = x.mem := by subst hy₀; rfl
  have hL₀ : WordListListAt w y₀.mem Q L f := by rw [em₀]; exact hL
  have hI₀ : SumInv y₀ L (y₀.regs i) y₀ := by
    rw [y₀i]
    refine ⟨fun q _ _ _ _ _ _ => rfl, rfl, ?_⟩
    rw [prefixSum, List.take_zero]
    subst hy₀; wram_simp; simp
  obtain ⟨y₁, hy₁, ⟨hk₁, hm₁, htot₁⟩, -⟩ := ExecWithin.loop_count (index := i) (limit := n)
    (N := L.length) (T := 6) (body := sumBody) (SumInv y₀ L)
    (fun y hy => by
      rw [hy.1 n (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), y₀n])
    (fun y hy hlt => sumBody_step y₀pq y₀one hL₀ hfit y hy hlt) (by omega) hI₀
  rw [y₀i, Nat.sub_zero] at hy₁
  refine WP.of_execWithin hy₁ ?_
  rw [prefixSum_length] at htot₁
  have y₁fr : y₁.regs frontier = f := by
    rw [hk₁ frontier (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    subst hy₀; wram_simp [hf]
  have y₁tg : y₁.regs tg = t := by
    rw [hk₁ tg (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    subst hy₀; wram_simp [htg]
  have y₁two : y₁.regs two = 2 := by
    rw [hk₁ two (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    subst hy₀; wram_simp
  have y₁one : y₁.regs one = 1 := by
    rw [hk₁ one (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), y₀one]
  have f3 : Fits w (W + 2) := hfit.of_le (by unfold alloc; omega)
  have f4 : Fits w (f + 1) := hfit.of_le (by unfold alloc; omega)
  have f5 : Fits w (f + 1 + 1) := hfit.of_le (by unfold alloc; omega)
  have f6 : Fits w (f + 1 + 1 + 1) := hfit.of_le (by unfold alloc; omega)
  wram_exec [y₁fr, y₁tg, y₁two, y₁one, htot₁]
  refine WP.name fun x₀ hx₀ => ?_
  have x₀pq : x₀.regs pq = Q := by
    subst hx₀; wram_simp
    rw [hk₁ pq (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), y₀pq]
  have x₀one : x₀.regs one = 1 := by subst hx₀; wram_simp [y₁one]
  have x₀n : x₀.regs n = L.length := by
    subst hx₀; wram_simp
    rw [hk₁ n (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), y₀n]
  have x₀i : x₀.regs i = 0 := by subst hx₀; wram_simp
  have x₀o : x₀.regs o = f + 3 := by subst hx₀; wram_simp
  have x₀res : x₀.regs res = f := by subst hx₀; wram_simp
  have x₀tg : x₀.regs tg = t := by subst hx₀; wram_simp [y₁tg]
  have x₀m : ∀ c < f, x₀.mem c = x.mem c := by
    intro c hc
    subst hx₀; wram_simp
    rw [hm₁, em₀]
  have x₀f : x₀.mem f = W + 2 := by subst hx₀; wram_simp; omega
  have x₀f1 : x₀.mem (f + 1) = t := by subst hx₀; wram_simp
  have x₀f2 : x₀.mem (f + 1 + 1) = W := by subst hx₀; wram_simp; omega
  have hLx : WordListListAt w x₀.mem Q L f := hL.mono_mem x₀m
  have hI : CopyInv x₀ L f (x₀.regs i) x₀ ∧ x₀.regs i ≤ L.length := by
    rw [x₀i]
    refine ⟨⟨fun q _ _ _ _ _ _ => rfl, Nat.zero_le _, x₀i, ?_, fun c _ => rfl, fun c hc => ?_⟩,
      Nat.zero_le _⟩
    · rw [x₀o, prefixSum, List.take_zero]; simp
    · simp [prefixSum] at hc
  obtain ⟨y₂, hy₂, ⟨hI₂, -⟩, hexit⟩ := ExecWithin.loop_potential (w := w) (cond := .lt i n)
    (body := copyBody) (fun y => CopyInv x₀ L f (y.regs i) y ∧ y.regs i ≤ L.length) (Φ L)
    (fun y ⟨hy, _⟩ hc => by
      obtain ⟨z, hz, hzI, hΦ⟩ := copyBody_step x₀pq x₀one x₀n hLx hfit y hy hc
      exact ⟨z, _, hz, ⟨hzI, hzI.2.1⟩, hΦ⟩) hI
  have hΦ₀ : Φ L x₀ = 16 * L.length + 7 * W := by
    unfold Φ; rw [x₀i, prefixSum, List.take_zero]; simp [hW]
  rw [hΦ₀] at hy₂
  refine WP.of_execWithin hy₂ ?_
  obtain ⟨hk₂, hkle₂, hi₂, ho₂, hlow₂, hcells₂⟩ := hI₂
  have hn₂ : y₂.regs n = L.length := by
    rw [hk₂ n (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), x₀n]
  have hiN : y₂.regs i = L.length := by
    simp only [Cond.holds_lt, hn₂, not_lt] at hexit
    omega
  rw [hiN, prefixSum_length] at ho₂
  rw [hiN, prefixSum_length, List.take_length] at hcells₂
  wram_exec [ho₂]
  have hflen : L.flatten.length = W := by rw [List.length_flatten]
  refine ⟨?_, by wram_simp; rw [hk₂ res (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), x₀res], ?_, by wram_simp; unfold alloc; omega,
    fun c hc => by wram_simp; rw [hlow₂ c (by omega), x₀m c hc], ?_, ?_⟩
  · unfold time; omega
  · wram_simp
    refine ⟨by simp [Keys.frame, hflen]; omega, ?_, fun k hk => ?_⟩
    · rw [hlow₂ f (by omega), x₀f]
      simp [Keys.frame, hflen]
    · simp only [Keys.frame, List.length_cons, hflen] at hk
      rcases k with _ | _ | k
      · rw [hlow₂ _ (by omega), show f + 1 + 0 = f + 1 by omega, x₀f1]
        simp [Keys.frame]
      · rw [hlow₂ _ (by omega), show f + 1 + (0 + 1) = f + 1 + 1 by omega, x₀f2]
        simp [Keys.frame, hflen]
      · have e : f + 1 + (k + 1 + 1) = f + 3 + k := by omega
        rw [e, hcells₂ k (by omega), List.getD_eq_getElem _ _ (by omega)]
        simp [Keys.frame]
  · wram_simp
    rw [hk₂ pq (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), x₀pq, hQ]
  · wram_simp
    rw [hk₂ tg (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), x₀tg]

/-- **The framed concatenation on renamed registers.** `ConcatW.exec` for the program run on the
registers chosen by an injective `g`; the registers outside the image of `g` keep their
contents. -/
theorem exec_rename {r w : ℕ} (g : Fin 32 → Fin r) (hg : g.Injective) (x : Data r)
    {L : List (List ℕ)} {t f : ℕ} (hf : x.regs (g frontier) = f) (htg : x.regs (g tg) = t)
    (hL : WordListListAt w x.mem (x.regs (g pq)) L f)
    (hfit : Fits w (f + alloc (L.map List.length).sum)) :
    ∃ y, ExecWithin w (program.rename g) x y (time L.length (L.map List.length).sum) ∧
      y.regs (g res) = f ∧ WordListAt w y.mem f (Keys.frame t L.flatten) (y.regs (g frontier)) ∧
      y.regs (g frontier) = f + alloc (L.map List.length).sum ∧ (∀ c < f, y.mem c = x.mem c) ∧
      y.regs (g pq) = x.regs (g pq) ∧ y.regs (g tg) = t ∧
      ∀ j, (∀ i, g i ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec (x.comap g) hf htg hL hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, hframe⟩

end ConcatW

end ShortestVectorLIP.WordRAM.SW19W
