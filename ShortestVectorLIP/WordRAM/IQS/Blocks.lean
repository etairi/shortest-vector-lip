import ShortestVectorLIP.WordRAM.IQS.Data
import ShortestVectorLIP.WordRAM.IQS.FormsFWin

/-!
# [IQS18] on the word RAM, VI: the blocks of a minor

The window procedure of [IQS18] Lemma 4.1 (`iqsWindowLoop`, `Regularity.lean`) inspects the minor `(I, J)` returned
by `iqsSizedMinor` block by block: the first partially covered block column (`(List.finRange n).find? (iqsPartial J)`),
the first partially covered block row, and, when there is none, the window `iqsWindowOf I J` of the blocks met
(`iqsBlocks`). This module computes these data on the word RAM exactly, without assuming that `I` and `J` are
injective. It proves no numbered lemma of the paper.

## Level F

For a word list `l` (the index words `e (I t) = (I t).1 d + (I t).2` of an index map `I : Fin s → Fin k × Fin d`,
`idxWords I`), `blkCount l d b` is the number of positions `c < d` of block `b` that occur, `b d + c ∈ l`.
`iqsPartial_eq_blkCount`: block `b` is partial iff `0 < blkCount < d`; `blkCount_pos_iff`: it is met iff
`0 < blkCount`; `map_val_iqsBlocks`: the blocks met, as words, are `(List.range k).filter (0 < blkCount ·)`.
`blkCount_append_of_mem`, `blkCount_append_of_not_mem`: the counts when one more word is read.

## The program

`BlocksW` (`20` registers): at the frontier `f`, a seen array of `k d` cells and a count array of `k` cells, both
zeroed; one pass over the `s` index words sets the seen cell of every word met for the first time and increments the
count of its block; one pass over the blocks writes the list of the blocks met (at `f + k d + k`) and finds the first
partial block. `BlocksW.exec`: the flag `found` and the index `idx` are `(List.finRange k).find? (iqsPartial I)`, the
list is `(iqsBlocks I).map Fin.val` (`WordsAt`) and `len` its length, within
`time s k d = 8 (k d + k) + 14 s + 16 k + 40` instructions and `alloc k d = k d + 2 k` cells.
-/

namespace ShortestVectorLIP.WordRAM.IqsW

open Cslib.WordRAM ShortestVectorLIP.ShrunkSubspace

/-! ### Level F -/

section BlockLevelF

/-- The number of positions `c < d` of block `b` met by the word list `l`: the words `b d + c` in `l`. -/
def blkCount (l : List ℕ) (d b : ℕ) : ℕ := ((Finset.range d).filter fun c => b * d + c ∈ l).card

/-- A block has at most `d` positions. -/
theorem blkCount_le (l : List ℕ) (d b : ℕ) : blkCount l d b ≤ d := by
  unfold blkCount
  exact (Finset.card_filter_le _ _).trans (Finset.card_range d).le

/-- The index words `e (I t) = (I t).1 d + (I t).2` of an index map into `Fin k × Fin d`. -/
def idxWords {s k d : ℕ} (I : Fin s → Fin k × Fin d) : List ℕ := List.ofFn fun t => (FinEnum.equiv (I t) : ℕ)

/-- `a d + j = b d + c` with `j, c < d` iff `a = b` and `j = c`. -/
theorem blk_mul_add_eq_iff {a b j c d : ℕ} (hj : j < d) (hc : c < d) : a * d + j = b * d + c ↔ a = b ∧ j = c := by
  constructor
  · intro h
    have h1 : (a * d + j) / d = a := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hj, Nat.zero_add]
    have h2 : (b * d + c) / d = b := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hc, Nat.zero_add]
    have hab : a = b := by rw [← h1, h, h2]
    subst hab
    exact ⟨rfl, by omega⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- The word of position `c` of block `b` occurs iff `(b, c)` is a value of `I`. -/
theorem mem_idxWords {s k d : ℕ} (I : Fin s → Fin k × Fin d) (b : Fin k) (c : Fin d) :
    (b : ℕ) * d + c ∈ idxWords I ↔ ∃ t, I t = (b, c) := by
  rw [idxWords, List.mem_ofFn]
  refine exists_congr fun t => ?_
  obtain ⟨a, j⟩ := I t
  rw [finEnum_equiv_fin_prod_val, blk_mul_add_eq_iff j.2 c.2, Prod.mk.injEq, Fin.ext_iff, Fin.ext_iff]

/-- The index words lie below `k d`. -/
theorem lt_of_mem_idxWords {s k d : ℕ} {I : Fin s → Fin k × Fin d} {x : ℕ} (hx : x ∈ idxWords I) : x < k * d := by
  rw [idxWords, List.mem_ofFn] at hx
  obtain ⟨t, rfl⟩ := hx
  exact lt_of_lt_of_eq (FinEnum.equiv (I t)).2 (finEnum_card_fin_prod k d)

/-- **A block is met iff it has a position met.** -/
theorem blkCount_pos_iff {s k d : ℕ} (I : Fin s → Fin k × Fin d) (b : Fin k) :
    0 < blkCount (idxWords I) d b ↔ ∃ t, (I t).1 = b := by
  rw [blkCount, Finset.card_pos]
  constructor
  · rintro ⟨c, hc⟩
    rw [Finset.mem_filter, Finset.mem_range] at hc
    obtain ⟨t, ht⟩ := (mem_idxWords I b ⟨c, hc.1⟩).1 hc.2
    exact ⟨t, by rw [ht]⟩
  · rintro ⟨t, ht⟩
    refine ⟨(I t).2, Finset.mem_filter.2 ⟨Finset.mem_range.2 (I t).2.2, ?_⟩⟩
    exact (mem_idxWords I b (I t).2).2 ⟨t, Prod.ext ht rfl⟩

/-- **A block is not covered completely iff it has fewer than `d` positions met.** -/
theorem blkCount_lt_iff {s k d : ℕ} (I : Fin s → Fin k × Fin d) (b : Fin k) :
    blkCount (idxWords I) d b < d ↔ ¬ ∀ c : Fin d, ∃ t, I t = (b, c) := by
  constructor
  · intro hlt hall
    have hsub : Finset.range d ⊆ (Finset.range d).filter fun c => (b : ℕ) * d + c ∈ idxWords I := by
      intro c hc
      rw [Finset.mem_range] at hc
      exact Finset.mem_filter.2 ⟨Finset.mem_range.2 hc, (mem_idxWords I b ⟨c, hc⟩).2 (hall ⟨c, hc⟩)⟩
    have := Finset.card_le_card hsub
    rw [Finset.card_range] at this
    unfold blkCount at hlt
    omega
  · intro hn
    refine lt_of_le_of_ne (blkCount_le _ _ _) fun he => hn fun c => ?_
    have he' : ((Finset.range d).filter fun c => (b : ℕ) * d + c ∈ idxWords I).card = (Finset.range d).card := by
      rw [Finset.card_range]
      exact he
    exact (mem_idxWords I b c).1 (Finset.filter_card_eq he' c (Finset.mem_range.2 c.2))

/-- **A block is partial iff `0 < blkCount < d`.** -/
theorem iqsPartial_eq_blkCount {s k d : ℕ} (I : Fin s → Fin k × Fin d) (b : Fin k) :
    iqsPartial I b = decide (0 < blkCount (idxWords I) d b ∧ blkCount (idxWords I) d b < d) := by
  unfold iqsPartial
  rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff, blkCount_pos_iff, blkCount_lt_iff]

/-- **The blocks met, as words.** -/
theorem map_val_iqsBlocks {s k d : ℕ} (I : Fin s → Fin k × Fin d) :
    (iqsBlocks I).map Fin.val = (List.range k).filter fun b => decide (0 < blkCount (idxWords I) d b) := by
  have hr : (List.finRange k).map Fin.val = List.range k := by
    refine List.ext_getElem (by simp) fun a h₁ h₂ => ?_
    simp
  rw [← hr, List.filter_map, iqsBlocks]
  congr 1
  refine List.filter_congr fun b _ => ?_
  simp only [Function.comp_apply]
  rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
  exact (blkCount_pos_iff I b).symm

/-- One more word, already met: the counts do not change. -/
theorem blkCount_append_of_mem {l : List ℕ} {x : ℕ} (hx : x ∈ l) (d b : ℕ) :
    blkCount (l ++ [x]) d b = blkCount l d b := by
  unfold blkCount
  congr 1
  refine Finset.filter_congr fun c _ => ?_
  rw [List.mem_append, List.mem_singleton]
  constructor
  · rintro (h | h)
    · exact h
    · rw [h]; exact hx
  · exact Or.inl

/-- One more word `x`, not met before: the count of its block `x / d` increases by one. -/
theorem blkCount_append_of_not_mem {l : List ℕ} {x d : ℕ} (hx : x ∉ l) (hd : 0 < d) (b : ℕ) :
    blkCount (l ++ [x]) d b = if b = x / d then blkCount l d b + 1 else blkCount l d b := by
  unfold blkCount
  split_ifs with hb
  · have hset : ((Finset.range d).filter fun c => b * d + c ∈ l ++ [x]) =
        insert (x % d) ((Finset.range d).filter fun c => b * d + c ∈ l) := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, List.mem_append, List.mem_singleton]
      have hxd : x = b * d + x % d := by rw [hb, Nat.mul_comm]; exact (Nat.div_add_mod x d).symm
      constructor
      · rintro ⟨hc, h | h⟩
        · exact Or.inr ⟨hc, h⟩
        · left
          rw [hxd] at h
          omega
      · rintro (h | ⟨hc, h⟩)
        · subst h
          exact ⟨Nat.mod_lt _ hd, Or.inr hxd.symm⟩
        · exact ⟨hc, Or.inl h⟩
    rw [hset, Finset.card_insert_of_notMem]
    intro hmem
    rw [Finset.mem_filter] at hmem
    have hxd : b * d + x % d = x := by rw [hb, Nat.mul_comm]; exact Nat.div_add_mod x d
    rw [hxd] at hmem
    exact hx hmem.2
  · congr 1
    refine Finset.filter_congr fun c hc => ?_
    rw [Finset.mem_range] at hc
    rw [List.mem_append, List.mem_singleton]
    constructor
    · rintro (h | h)
      · exact h
      · exfalso
        apply hb
        rw [← h, Nat.add_comm, Nat.add_mul_div_right _ _ hd, Nat.div_eq_of_lt hc, Nat.zero_add]
    · exact Or.inl

/-- `List.find?` on `List.finRange k` returns the first index satisfying the test. -/
theorem find?_finRange_eq_some {k : ℕ} {P : Fin k → Bool} {b : Fin k} (hb : P b = true)
    (hlt : ∀ b' : Fin k, b' < b → P b' = false) : (List.finRange k).find? P = some b := by
  rw [List.find?_eq_some_iff_getElem]
  refine ⟨hb, b, by simp, by simp, fun j hj => ?_⟩
  simp only [List.getElem_finRange, Bool.not_eq_true']
  exact hlt _ (by rw [Fin.lt_def]; simp; omega)

end BlockLevelF

/-! ### The program -/

namespace BlocksW

/-- The frontier. -/
abbrev frontier : Fin 20 := 0
/-- Input: the index array (`FIdxAt`; preserved). -/
abbrev pa : Fin 20 := 1
/-- Input: its length `s` (preserved). -/
abbrev ns : Fin 20 := 2
/-- Input: the number of blocks `k` (preserved). -/
abbrev nk : Fin 20 := 3
/-- Input: the block size `d` (preserved). -/
abbrev nd : Fin 20 := 4
/-- Output: `1` if some block is partial, `0` otherwise. -/
abbrev found : Fin 20 := 5
/-- Output: the first partial block (when `found = 1`). -/
abbrev idx : Fin 20 := 6
/-- Output: the address of the list of the blocks met (`WordsAt`). -/
abbrev list : Fin 20 := 7
/-- Output: the number of blocks met. -/
abbrev len : Fin 20 := 8
/-- Constant one. -/
abbrev one : Fin 20 := 9
/-- The seen array (the initial frontier). -/
abbrev base : Fin 20 := 10
/-- The count array. -/
abbrev cbase : Fin 20 := 11
/-- `k d`. -/
abbrev kd : Fin 20 := 12
/-- `k d + k`. -/
abbrev tot : Fin 20 := 13
/-- The loop counter. -/
abbrev ix : Fin 20 := 14
/-- Scratch. -/
abbrev t : Fin 20 := 15
/-- Scratch. -/
abbrev u : Fin 20 := 16
/-- Scratch. -/
abbrev v : Fin 20 := 17

/-- One cell of the zeroing. -/
def initBody : Code .standard 20 := ram[ t ← base + ix; u ← #0; *t ← u; ix ← ix + one ]

/-- One index word: if its seen cell is `0`, set it and increment the count of its block. -/
def countBody : Code .standard 20 := ram[
  t ← pa + ix; t ← *t; u ← base + t; v ← *u;
  if v < one then [ *u ← one; t ← t / nd; u ← cbase + t; v ← *u; v ← v + one; *u ← v ] else [ v ← v ];
  ix ← ix + one ]

/-- One block: if it is met, append it to the list; if it is the first partial block, record it. -/
def scanBody : Code .standard 20 := ram[
  t ← cbase + ix; v ← *t;
  if v < one then [ v ← v ] else [
    u ← list + len; *u ← ix; len ← len + one;
    if v < nd then [ if found < one then [ found ← one; idx ← ix ] else [ v ← v ] ] else [ v ← v ] ];
  ix ← ix + one ]

/-- **The blocks of an index array**: zero `k d + k` cells at the frontier, count, scan. -/
def program : Code .standard 20 := ram[
  one ← #1; kd ← nk * nd; tot ← kd + nk; base ← frontier; cbase ← base + kd; list ← base + tot;
  frontier ← list + nk; ix ← #0;
  while ix < tot do [ ⟪initBody⟫ ];
  ix ← #0;
  while ix < ns do [ ⟪countBody⟫ ];
  found ← #0; idx ← #0; len ← #0; ix ← #0;
  while ix < nk do [ ⟪scanBody⟫ ] ]

/-- The instruction bound. -/
def time (s k d : ℕ) : ℕ := 8 * (k * d + k) + 14 * s + 16 * k + 40

/-- The cells allocated at the frontier: the seen array, the count array and the list. -/
def alloc (k d : ℕ) : ℕ := k * d + 2 * k

/-- `time` is monotone. -/
theorem time_mono {s s' k k' d d' : ℕ} (hs : s ≤ s') (hk : k ≤ k') (hd : d ≤ d') : time s k d ≤ time s' k' d' := by
  unfold time
  have := Nat.mul_le_mul hk hd
  omega

/-- `alloc` is monotone. -/
theorem alloc_mono {k k' d d' : ℕ} (hk : k ≤ k') (hd : d ≤ d') : alloc k d ≤ alloc k' d' := by
  unfold alloc
  have := Nat.mul_le_mul hk hd
  omega

/-! #### The zeroing -/

/-- The invariant of the zeroing after `j` cells. -/
def InvZ (y₀ : Data 20) (B : ℕ) (j : ℕ) (y : Data 20) : Prop :=
  (∀ q : Fin 20, q ≠ t → q ≠ u → q ≠ ix → y.regs q = y₀.regs q) ∧
    (∀ c < j, y.mem (B + c) = 0) ∧ (∀ a, ¬(B ≤ a ∧ a < B + j) → y.mem a = y₀.mem a)

/-- One cell of the zeroing. -/
theorem initBody_exec {w : ℕ} (y₀ : Data 20) {B N : ℕ} (hbase : y₀.regs base = B) (hone : y₀.regs one = 1)
    (hfit : Fits w (B + N)) (y : Data 20) (hy : InvZ y₀ B (y.regs ix) y) (hlt : y.regs ix < N) :
    ∃ z, ExecWithin w initBody y z 4 ∧ InvZ y₀ B (y.regs ix + 1) z ∧ z.regs ix = y.regs ix + 1 := by
  obtain ⟨j, hj⟩ : ∃ j, y.regs ix = j := ⟨_, rfl⟩
  rw [hj] at hy hlt ⊢
  obtain ⟨hregs, hpre, hrest⟩ := hy
  have r_base : y.regs base = B := by rw [hregs base (by decide) (by decide) (by decide), hbase]
  have r_one : y.regs one = 1 := by rw [hregs one (by decide) (by decide) (by decide), hone]
  have hf₁ : Fits w (B + j) := hfit.of_le (by omega)
  have hf₂ : Fits w (j + 1) := hfit.of_le (by omega)
  have hf₀ : Fits w 0 := hfit.of_le (by omega)
  obtain ⟨hc', hr'⟩ := prefix_write_step (e := fun _ => (0 : ℕ)) hpre hrest rfl
  unfold initBody
  wram_exec [r_base, hj, r_one]
  refine ⟨⟨fun q h₁ h₂ h₃ => ?_, hc', hr'⟩, by wram_simp⟩
  wram_simp
  exact hregs q h₁ h₂ h₃

/-! #### The count -/

/-- The invariant of the count after `j` index words of `l`: the registers other than `t, u, v, ix`, the seen cells
`B + a` (`a < K`) of the words of `l.take j`, the count cells `C + b` (`b < k`) of `blkCount (l.take j) d b`, and the
cells outside `[B, B + T)`. -/
def InvC (y₀ : Data 20) (l : List ℕ) (B C K k d T : ℕ) (j : ℕ) (y : Data 20) : Prop :=
  (∀ q : Fin 20, q ≠ t → q ≠ u → q ≠ v → q ≠ ix → y.regs q = y₀.regs q) ∧
    (∀ a < K, y.mem (B + a) = if a ∈ l.take j then 1 else 0) ∧
    (∀ b < k, y.mem (C + b) = blkCount (l.take j) d b) ∧ (∀ a, ¬(B ≤ a ∧ a < B + T) → y.mem a = y₀.mem a)

set_option maxHeartbeats 1000000 in
/-- One index word. -/
theorem countBody_exec {w : ℕ} (y₀ : Data 20) {l : List ℕ} {PA B C k d T : ℕ} (hpa : y₀.regs pa = PA)
    (hbase : y₀.regs base = B) (hcb : y₀.regs cbase = C) (hone : y₀.regs one = 1) (hnd : y₀.regs nd = d)
    (hC : C = B + k * d) (hT : T = k * d + k) (hl : ∀ x ∈ l, x < k * d)
    (hPA : ∀ c < l.length, y₀.mem (PA + c) = l.getD c 0) (hPAB : PA + l.length ≤ B)
    (hfit : Fits w (B + T)) (y : Data 20) (hy : InvC y₀ l B C (k * d) k d T (y.regs ix) y)
    (hlt : y.regs ix < l.length) :
    ∃ z, ExecWithin w countBody y z 12 ∧ InvC y₀ l B C (k * d) k d T (y.regs ix + 1) z ∧
      z.regs ix = y.regs ix + 1 := by
  obtain ⟨j, hj⟩ : ∃ j, y.regs ix = j := ⟨_, rfl⟩
  rw [hj] at hy hlt ⊢
  obtain ⟨hregs, hseen, hcnt, hrest⟩ := hy
  have r_pa : y.regs pa = PA := by rw [hregs pa (by decide) (by decide) (by decide) (by decide), hpa]
  have r_base : y.regs base = B := by rw [hregs base (by decide) (by decide) (by decide) (by decide), hbase]
  have r_cb : y.regs cbase = C := by rw [hregs cbase (by decide) (by decide) (by decide) (by decide), hcb]
  have r_one : y.regs one = 1 := by rw [hregs one (by decide) (by decide) (by decide) (by decide), hone]
  have r_nd : y.regs nd = d := by rw [hregs nd (by decide) (by decide) (by decide) (by decide), hnd]
  -- the word read
  obtain ⟨x, hx⟩ : ∃ x, l[j] = x := ⟨_, rfl⟩
  have hxl : x ∈ l := hx ▸ List.getElem_mem hlt
  have hxk : x < k * d := hl x hxl
  have hd : 0 < d := by
    rcases Nat.eq_zero_or_pos d with h0 | h0
    · rw [h0, Nat.mul_zero] at hxk; omega
    · exact h0
  have hxdiv : x / d < k := (Nat.div_lt_iff_lt_mul hd).2 hxk
  obtain ⟨xq, hxq⟩ : ∃ q, x / d = q := ⟨_, rfl⟩
  rw [hxq] at hxdiv
  have m_pa : y.mem (PA + j) = x := by
    rw [hrest _ (by omega), hPA j hlt, List.getD_eq_getElem _ _ hlt, hx]
  have m_seen : y.mem (B + x) = if x ∈ l.take j then 1 else 0 := hseen x hxk
  have htake : l.take (j + 1) = l.take j ++ [x] := by rw [List.take_succ_eq_append_getElem hlt, hx]
  have hf₁ : Fits w (PA + j) := hfit.of_le (by omega)
  have hf₂ : Fits w (B + x) := hfit.of_le (by omega)
  have hf₃ : Fits w (j + 1) := hfit.of_le (by omega)
  have hf₄ : Fits w xq := hfit.of_le (by subst hC hT; omega)
  have hf₅ : Fits w (C + xq) := hfit.of_le (by subst hC hT; omega)
  by_cases hmem : x ∈ l.take j
  · -- already met: nothing changes
    rw [ite_eq_left hmem] at m_seen
    unfold countBody
    wram_exec [r_pa, hj, m_pa, r_base, m_seen, r_one]
    refine ⟨⟨fun q h₁ h₂ h₃ h₄ => ?_, fun a ha => ?_, fun b hb => ?_, fun a ha => ?_⟩, by wram_simp⟩
    · wram_simp; exact hregs q h₁ h₂ h₃ h₄
    · have hiff : a ∈ l.take j ++ [x] ↔ a ∈ l.take j := ⟨fun h => (List.mem_append.1 h).elim id
        (fun h' => by rw [List.mem_singleton.1 h']; exact hmem), fun h => List.mem_append_left _ h⟩
      wram_simp
      rw [hseen a ha, htake]
      simp only [hiff]
    · wram_simp
      rw [hcnt b hb, htake, blkCount_append_of_mem hmem]
    · wram_simp; exact hrest a ha
  · -- met for the first time: set the seen cell, increment the count of block `x / d`
    rw [ite_eq_right hmem] at m_seen
    have m_cnt : y.mem (C + xq) = blkCount (l.take j) d xq := hcnt _ hxdiv
    have hcle : blkCount (l.take j) d xq + 1 ≤ d := by
      have h1 := blkCount_le (l.take (j + 1)) d xq
      rw [htake, blkCount_append_of_not_mem hmem hd, hxq, ite_eq_left rfl] at h1
      exact h1
    have hf₆ : Fits w (blkCount (l.take j) d xq + 1) := hfit.of_le (by
      have : d ≤ k * d := Nat.le_mul_of_pos_left d (by omega)
      subst hT; omega)
    have hne : C + xq ≠ B + x := by subst hC; omega
    unfold countBody
    wram_exec [r_pa, hj, m_pa, r_base, m_seen, r_one, r_nd, hxq, r_cb, m_cnt, hne]
    refine ⟨⟨fun q h₁ h₂ h₃ h₄ => ?_, fun a ha => ?_, fun b hb => ?_, fun a ha => ?_⟩, by wram_simp⟩
    · wram_simp; exact hregs q h₁ h₂ h₃ h₄
    · have hne' : C + xq ≠ B + a := by subst hC; omega
      wram_simp
      rw [htake]
      by_cases hax : a = x
      · subst hax
        wram_simp
        rw [ite_eq_left (List.mem_append_right _ (List.mem_singleton_self _))]
      · have hne'' : B + x ≠ B + a := by omega
        have hiff : a ∈ l.take j ++ [x] ↔ a ∈ l.take j := ⟨fun h => (List.mem_append.1 h).elim id
          (fun h' => absurd (List.mem_singleton.1 h') hax), fun h => List.mem_append_left _ h⟩
        wram_simp
        rw [hseen a ha]
        simp only [hiff]
    · rw [htake, blkCount_append_of_not_mem hmem hd, hxq]
      by_cases hbx : b = xq
      · subst hbx
        wram_simp
      · have hne' : C + xq ≠ C + b := by omega
        have hne'' : B + x ≠ C + b := by subst hC; omega
        wram_simp
        rw [ite_eq_right hbx, hcnt b hb]
    · have hne' : C + xq ≠ a := fun h => ha ⟨by subst hC hT; omega, by subst hC hT; omega⟩
      have hne'' : B + x ≠ a := fun h => ha ⟨by omega, by subst hT; omega⟩
      wram_simp
      exact hrest a ha

/-! #### The scan -/

/-- The invariant of the scan after `j` blocks, for the counts `cnt`: the registers other than
`t, u, v, ix, found, idx, len`, the list `(List.range j).filter (0 < cnt ·)` at `L` with its length in `len`, the first
partial block among the first `j` (or none) in `found` and `idx`, and the cells outside `[L, L + j)`. -/
def InvS (y₀ : Data 20) (cnt : ℕ → ℕ) (d L : ℕ) (j : ℕ) (y : Data 20) : Prop :=
  (∀ q : Fin 20, q ≠ t → q ≠ u → q ≠ v → q ≠ ix → q ≠ found → q ≠ idx → q ≠ len → y.regs q = y₀.regs q) ∧
    y.regs len = ((List.range j).filter fun b => decide (0 < cnt b)).length ∧
    (∀ c < y.regs len, y.mem (L + c) = ((List.range j).filter fun b => decide (0 < cnt b)).getD c 0) ∧
    ((y.regs found = 0 ∧ ∀ b < j, ¬(0 < cnt b ∧ cnt b < d)) ∨
      (y.regs found = 1 ∧ y.regs idx < j ∧ (0 < cnt (y.regs idx) ∧ cnt (y.regs idx) < d) ∧
        ∀ b < y.regs idx, ¬(0 < cnt b ∧ cnt b < d))) ∧
    (∀ a, ¬(L ≤ a ∧ a < L + j) → y.mem a = y₀.mem a)

/-- The length of the filtered range grows by at most one per block. -/
theorem length_filter_range_le (q : ℕ → Bool) (j : ℕ) : ((List.range j).filter q).length ≤ j := by
  have := List.length_filter_le q (List.range j)
  rwa [List.length_range] at this

set_option maxHeartbeats 1000000 in
/-- One block of the scan. -/
theorem scanBody_exec {w : ℕ} (y₀ : Data 20) {cnt : ℕ → ℕ} {C L d k : ℕ} (hcb : y₀.regs cbase = C)
    (hlist : y₀.regs list = L) (hone : y₀.regs one = 1) (hnd : y₀.regs nd = d) (hCL : C + k ≤ L)
    (hcnt : ∀ b < k, y₀.mem (C + b) = cnt b) (hfit : Fits w (L + k)) (y : Data 20)
    (hy : InvS y₀ cnt d L (y.regs ix) y) (hlt : y.regs ix < k) :
    ∃ z, ExecWithin w scanBody y z 14 ∧ InvS y₀ cnt d L (y.regs ix + 1) z ∧ z.regs ix = y.regs ix + 1 := by
  obtain ⟨j, hj⟩ : ∃ j, y.regs ix = j := ⟨_, rfl⟩
  rw [hj] at hy hlt ⊢
  obtain ⟨hregs, hlen, hpre, hfnd, hrest⟩ := hy
  have r_cb : y.regs cbase = C := by
    rw [hregs cbase (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hcb]
  have r_list : y.regs list = L := by
    rw [hregs list (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlist]
  have r_one : y.regs one = 1 := by
    rw [hregs one (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hone]
  have r_nd : y.regs nd = d := by
    rw [hregs nd (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hnd]
  have m_c : y.mem (C + j) = cnt j := by rw [hrest _ (by omega), hcnt j hlt]
  have hrng : List.range (j + 1) = List.range j ++ [j] := List.range_succ
  set Lj := (List.range j).filter fun b => decide (0 < cnt b) with hLj
  have hLjle : Lj.length ≤ j := length_filter_range_le _ j
  have hf₁ : Fits w (C + j) := hfit.of_le (by omega)
  have hf₂ : Fits w (j + 1) := hfit.of_le (by omega)
  by_cases h0 : cnt j < 1
  · -- not met
    have hc0 : cnt j = 0 := by omega
    have hfilt : (List.range (j + 1)).filter (fun b => decide (0 < cnt b)) = Lj := by
      rw [hrng, List.filter_append, hLj]
      simp [hc0]
    unfold scanBody
    wram_exec [r_cb, hj, m_c, r_one, h0]
    refine ⟨⟨fun q h₁ h₂ h₃ h₄ h₅ h₆ h₇ => ?_, ?_, fun c hc => ?_, ?_, fun a ha => ?_⟩, by wram_simp⟩
    · wram_simp; exact hregs q h₁ h₂ h₃ h₄ h₅ h₆ h₇
    · wram_simp; rw [hfilt]; exact hlen
    · wram_simp at hc ⊢; rw [hfilt]; exact hpre c hc
    · wram_simp
      rcases hfnd with ⟨hf0, hall⟩ | ⟨hf1, hi, hp, hall⟩
      · refine Or.inl ⟨hf0, fun b hb => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hb with hb' | rfl
        · exact hall b hb'
        · omega
      · exact Or.inr ⟨hf1, by omega, hp, hall⟩
    · wram_simp; exact hrest a (fun h => ha ⟨h.1, by omega⟩)
  · -- met: append `j`
    have hc1 : 0 < cnt j := by omega
    have hfilt : (List.range (j + 1)).filter (fun b => decide (0 < cnt b)) = Lj ++ [j] := by
      rw [hrng, List.filter_append, hLj]
      simp [hc1]
    have hf₃ : Fits w (L + Lj.length) := hfit.of_le (by omega)
    have hf₄ : Fits w (Lj.length + 1) := hfit.of_le (by omega)
    have hlenL : y.regs len = Lj.length := hlen
    have hgetD : ∀ c < Lj.length, (Lj ++ [j]).getD c 0 = Lj.getD c 0 := fun c hc => by
      rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ hc, List.getElem_append_left hc]
    have hgetD' : (Lj ++ [j]).getD Lj.length 0 = j := by
      rw [List.getD_eq_getElem _ _ (by simp), List.getElem_append_right (le_refl _)]
      simp
    by_cases hp : cnt j < d
    · rcases hfnd with ⟨hf0, hall⟩ | ⟨hf1, hi, hpi, hall⟩
      · -- the first partial block
        have hf0' : y.regs found < 1 := by omega
        unfold scanBody
        wram_exec [r_cb, hj, m_c, r_one, h0, r_list, hlenL, r_nd, hp, hf0']
        refine ⟨⟨fun q h₁ h₂ h₃ h₄ h₅ h₆ h₇ => ?_, ?_, fun c hc => ?_, ?_, fun a ha => ?_⟩, by wram_simp⟩
        · wram_simp; exact hregs q h₁ h₂ h₃ h₄ h₅ h₆ h₇
        · wram_simp; rw [hfilt, List.length_append, List.length_singleton]
        · wram_simp at hc ⊢
          rw [hfilt]
          rcases Nat.lt_succ_iff_lt_or_eq.mp hc with hc' | rfl
          · have hne : L + Lj.length ≠ L + c := by omega
            wram_simp
            rw [hgetD c hc', ← hpre c (by rw [hlenL]; exact hc')]
          · wram_simp; rw [hgetD']
        · refine Or.inr ⟨?_, ?_, ?_, ?_⟩
          · wram_simp
          · wram_simp
            omega
          · wram_simp
            exact ⟨hc1, hp⟩
          · intro b hb
            wram_simp at hb ⊢
            exact hall b hb
        · have hne : L + Lj.length ≠ a := fun h => ha ⟨by omega, by omega⟩
          wram_simp
          exact hrest a (fun h => ha ⟨h.1, by omega⟩)
      · -- a partial block was found before
        have hf1' : ¬ y.regs found < 1 := by omega
        unfold scanBody
        wram_exec [r_cb, hj, m_c, r_one, h0, r_list, hlenL, r_nd, hp, hf1']
        refine ⟨⟨fun q h₁ h₂ h₃ h₄ h₅ h₆ h₇ => ?_, ?_, fun c hc => ?_, ?_, fun a ha => ?_⟩, by wram_simp⟩
        · wram_simp; exact hregs q h₁ h₂ h₃ h₄ h₅ h₆ h₇
        · wram_simp; rw [hfilt, List.length_append, List.length_singleton]
        · wram_simp at hc ⊢
          rw [hfilt]
          rcases Nat.lt_succ_iff_lt_or_eq.mp hc with hc' | rfl
          · have hne : L + Lj.length ≠ L + c := by omega
            wram_simp
            rw [hgetD c hc', ← hpre c (by rw [hlenL]; exact hc')]
          · wram_simp; rw [hgetD']
        · wram_simp
          exact Or.inr ⟨hf1, by omega, hpi, hall⟩
        · have hne : L + Lj.length ≠ a := fun h => ha ⟨by omega, by omega⟩
          wram_simp
          exact hrest a (fun h => ha ⟨h.1, by omega⟩)
    · -- met and complete
      unfold scanBody
      wram_exec [r_cb, hj, m_c, r_one, h0, r_list, hlenL, r_nd, hp]
      refine ⟨⟨fun q h₁ h₂ h₃ h₄ h₅ h₆ h₇ => ?_, ?_, fun c hc => ?_, ?_, fun a ha => ?_⟩, by wram_simp⟩
      · wram_simp; exact hregs q h₁ h₂ h₃ h₄ h₅ h₆ h₇
      · wram_simp; rw [hfilt, List.length_append, List.length_singleton]
      · wram_simp at hc ⊢
        rw [hfilt]
        rcases Nat.lt_succ_iff_lt_or_eq.mp hc with hc' | rfl
        · have hne : L + Lj.length ≠ L + c := by omega
          wram_simp
          rw [hgetD c hc', ← hpre c (by rw [hlenL]; exact hc')]
        · wram_simp; rw [hgetD']
      · wram_simp
        rcases hfnd with ⟨hf0, hall⟩ | ⟨hf1, hi, hpi, hall⟩
        · refine Or.inl ⟨hf0, fun b hb => ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hb with hb' | rfl
          · exact hall b hb'
          · omega
        · exact Or.inr ⟨hf1, by omega, hpi, hall⟩
      · have hne : L + Lj.length ≠ a := fun h => ha ⟨by omega, by omega⟩
        wram_simp
        exact hrest a (fun h => ha ⟨h.1, by omega⟩)

/-! #### The program -/

set_option maxHeartbeats 2000000 in
/-- **The blocks of an index array on the word RAM.** For an index map `I : Fin s → Fin k × Fin d` at `pa` (`FIdxAt`)
below the frontier `f`, `s`, `k`, `d` in `ns`, `nk`, `nd`, and the largest address `f + alloc k d` fitting a word, the
program leaves in `found` and `idx` the first partial block of `I` (`(List.finRange k).find? (iqsPartial I)`: `1` and
the block, or `0`), and at the address in `list` the list of the blocks met (`(iqsBlocks I).map Fin.val`, `WordsAt`)
with its length in `len`, within `time s k d` instructions; the frontier advances to `f + alloc k d`. Memory below `f`
and the input registers are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 20) {s k d f PA : ℕ} {I : Fin s → Fin k × Fin d}
    (hf : x.regs frontier = f) (hpa : x.regs pa = PA) (hs : x.regs ns = s) (hk : x.regs nk = k)
    (hd : x.regs nd = d) (hI : FIdxAt x.mem PA I f) (hfit : Fits w (f + alloc k d)) :
    ∃ y, ExecWithin w program x y (time s k d) ∧
      ((∃ b, (List.finRange k).find? (iqsPartial I) = some b ∧ y.regs found = 1 ∧ y.regs idx = b) ∨
        ((List.finRange k).find? (iqsPartial I) = none ∧ y.regs found = 0)) ∧
      WordsAt y.mem (y.regs list) ((iqsBlocks I).map Fin.val) (y.regs frontier) ∧
      y.regs len = (iqsBlocks I).length ∧ f ≤ y.regs list ∧ y.regs frontier = f + alloc k d ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs pa = PA ∧ y.regs ns = s ∧ y.regs nk = k ∧ y.regs nd = d := by
  have hal : alloc k d = k * d + 2 * k := rfl
  rw [hal] at hfit ⊢
  -- the index words
  set l := idxWords I with hldef
  have hll : l.length = s := by rw [hldef, idxWords, List.length_ofFn]
  have hIw : WordsAt x.mem PA l f := hI
  obtain ⟨hPAf, hPAv⟩ := hIw
  rw [hll] at hPAf
  have hlk : ∀ y ∈ l, y < k * d := fun y hy => lt_of_mem_idxWords hy
  have h1 : Fits w 1 := fits_one (by omega)
  have hf₁ : Fits w (k * d) := hfit.of_le (by omega)
  have hf₂ : Fits w (k * d + k) := hfit.of_le (by omega)
  have hf₃ : Fits w (f + k * d) := hfit.of_le (by omega)
  have hf₄ : Fits w (f + (k * d + k)) := hfit.of_le (by omega)
  have hf₅ : Fits w (f + (k * d + k) + k) := hfit.of_le (by omega)
  have hf₀ : Fits w 0 := hfit.of_le (by omega)
  unfold program
  wram_exec [hf, hk, hd]
  refine WP.name fun y₀ hy₀ => ?_
  have e_base : y₀.regs base = f := by subst hy₀; wram_simp [hf]
  have e_cb : y₀.regs cbase = f + k * d := by subst hy₀; wram_simp [hf, hk, hd]
  have e_list : y₀.regs list = f + (k * d + k) := by subst hy₀; wram_simp [hf, hk, hd]
  have e_tot : y₀.regs tot = k * d + k := by subst hy₀; wram_simp [hk, hd]
  have e_one : y₀.regs one = 1 := by subst hy₀; wram_simp
  have e_ix : y₀.regs ix = 0 := by subst hy₀; wram_simp
  have e_fr : y₀.regs frontier = f + (k * d + k) + k := by subst hy₀; wram_simp [hf, hk, hd]
  have e_k : ∀ q : Fin 20, q ≠ one → q ≠ kd → q ≠ tot → q ≠ base → q ≠ cbase → q ≠ list → q ≠ frontier →
      q ≠ ix → y₀.regs q = x.regs q := fun q h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ => by subst hy₀; wram_simp
  have e_mem : y₀.mem = x.mem := by subst hy₀; rfl
  -- the zeroing
  obtain ⟨y₁, hrun₁, ⟨hregs₁, hzero₁, hrest₁⟩, hix₁⟩ := ExecWithin.loop_count (index := ix) (limit := tot)
    (N := k * d + k) (T := 4) (body := initBody) (InvZ y₀ f)
    (fun y hy => by rw [hy.1 tot (by decide) (by decide) (by decide), e_tot])
    (initBody_exec y₀ e_base e_one (hfit.of_le (by omega))) (by omega)
    ⟨fun _ _ _ _ => rfl, fun c hc => by rw [e_ix] at hc; omega, fun a _ => rfl⟩
  rw [e_ix, Nat.sub_zero] at hrun₁
  refine WP.of_execWithin hrun₁ ?_
  wram_exec
  refine WP.name fun y₁' hy₁' => ?_
  have k₁ : ∀ q : Fin 20, q ≠ t → q ≠ u → q ≠ ix → y₁'.regs q = y₀.regs q := fun q h₁ h₂ h₃ => by
    subst hy₁'; wram_simp; exact hregs₁ q h₁ h₂ h₃
  have m₁ : y₁'.mem = y₁.mem := by subst hy₁'; rfl
  have ix₁ : y₁'.regs ix = 0 := by subst hy₁'; wram_simp
  -- the count
  obtain ⟨y₂, hrun₂, ⟨hregs₂, hseen₂, hcnt₂, hrest₂⟩, hix₂⟩ := ExecWithin.loop_count (index := ix) (limit := ns)
    (N := s) (T := 12) (body := countBody) (InvC y₁' l f (f + k * d) (k * d) k d (k * d + k))
    (fun y hy => by
      rw [hy.1 ns (by decide) (by decide) (by decide) (by decide), k₁ ns (by decide) (by decide) (by decide),
        e_k ns (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hs])
    (fun y hy hlt => countBody_exec y₁' (PA := PA) (by rw [k₁ pa (by decide) (by decide) (by decide),
        e_k pa (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hpa])
      (by rw [k₁ base (by decide) (by decide) (by decide), e_base])
      (by rw [k₁ cbase (by decide) (by decide) (by decide), e_cb])
      (by rw [k₁ one (by decide) (by decide) (by decide), e_one])
      (by rw [k₁ nd (by decide) (by decide) (by decide),
        e_k nd (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hd])
      rfl rfl hlk (fun c hc => by
        rw [m₁, hrest₁ _ (by omega), e_mem]
        exact hPAv c hc)
      (by rw [hll]; exact hPAf) (hfit.of_le (by omega)) y hy (by rw [hll]; exact hlt))
    (by rw [ix₁]; omega)
    ⟨fun _ _ _ _ _ => rfl, fun a ha => by
      rw [ix₁, List.take_zero, m₁, hzero₁ a (by omega)]
      simp, fun b hb => by
      rw [ix₁, List.take_zero, m₁, show f + k * d + b = f + (k * d + b) by ring, hzero₁ _ (by omega)]
      simp [blkCount], fun a _ => rfl⟩
  rw [ix₁, Nat.sub_zero] at hrun₂
  refine WP.of_execWithin hrun₂ ?_
  wram_exec
  refine WP.name fun y₂' hy₂' => ?_
  have k₂ : ∀ q : Fin 20, q ≠ t → q ≠ u → q ≠ v → q ≠ ix → q ≠ found → q ≠ idx → q ≠ len →
      y₂'.regs q = y₁'.regs q := fun q h₁ h₂ h₃ h₄ h₅ h₆ h₇ => by
    subst hy₂'; wram_simp; exact hregs₂ q h₁ h₂ h₃ h₄
  have m₂ : y₂'.mem = y₂.mem := by subst hy₂'; rfl
  have ix₂ : y₂'.regs ix = 0 := by subst hy₂'; wram_simp
  have fd₂ : y₂'.regs found = 0 := by subst hy₂'; wram_simp
  have ln₂ : y₂'.regs len = 0 := by subst hy₂'; wram_simp
  have htk : l.take s = l := by rw [← hll, List.take_length]
  -- the scan
  obtain ⟨y, hrun₃, ⟨hregs₃, hlen₃, hpre₃, hfnd₃, hrest₃⟩, hix₃⟩ := ExecWithin.loop_count (index := ix) (limit := nk)
    (N := k) (T := 14) (body := scanBody) (InvS y₂' (blkCount l d) d (f + (k * d + k)))
    (fun y hy => by
      rw [hy.1 nk (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        k₂ nk (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        k₁ nk (by decide) (by decide) (by decide),
        e_k nk (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hk])
    (fun y hy hlt => scanBody_exec y₂' (C := f + k * d) (k := k)
      (by rw [k₂ cbase (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        k₁ cbase (by decide) (by decide) (by decide), e_cb])
      (by rw [k₂ list (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        k₁ list (by decide) (by decide) (by decide), e_list])
      (by rw [k₂ one (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        k₁ one (by decide) (by decide) (by decide), e_one])
      (by rw [k₂ nd (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        k₁ nd (by decide) (by decide) (by decide),
        e_k nd (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hd])
      (by omega) (fun b hb => by rw [m₂, hcnt₂ b hb, htk]) (hfit.of_le (by omega)) y hy hlt)
    (by rw [ix₂]; omega)
    ⟨fun _ _ _ _ _ _ _ _ => rfl, by rw [ln₂, ix₂]; rfl, fun c hc => by rw [ln₂] at hc; omega,
      Or.inl ⟨fd₂, fun b hb => by rw [ix₂] at hb; omega⟩, fun a _ => rfl⟩
  rw [ix₂, Nat.sub_zero] at hrun₃
  refine WP.of_execWithin hrun₃ ?_
  -- the outputs
  have kY : ∀ q : Fin 20, q ≠ t → q ≠ u → q ≠ v → q ≠ ix → q ≠ found → q ≠ idx → q ≠ len → q ≠ one →
      q ≠ kd → q ≠ tot → q ≠ base → q ≠ cbase → q ≠ list → q ≠ frontier → y.regs q = x.regs q :=
    fun q h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ h₁₃ h₁₄ => by
      rw [hregs₃ q h₁ h₂ h₃ h₄ h₅ h₆ h₇, k₂ q h₁ h₂ h₃ h₄ h₅ h₆ h₇, k₁ q h₁ h₂ h₄,
        e_k q h₈ h₉ h₁₀ h₁₁ h₁₂ h₁₃ h₁₄ h₄]
  have y_list : y.regs list = f + (k * d + k) := by
    rw [hregs₃ list (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      k₂ list (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      k₁ list (by decide) (by decide) (by decide), e_list]
  have y_fr : y.regs frontier = f + (k * d + k) + k := by
    rw [hregs₃ frontier (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      k₂ frontier (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      k₁ frontier (by decide) (by decide) (by decide), e_fr]
  have hblocks := map_val_iqsBlocks I
  rw [← hldef] at hblocks
  have hlenB : y.regs len = (iqsBlocks I).length := by
    rw [hlen₃, ← hblocks, List.length_map]
  refine ⟨by unfold time; omega, ?_, ?_, hlenB, by omega, by rw [y_fr]; ring, fun a ha => ?_,
    by rw [kY pa (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hpa],
    by rw [kY ns (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hs],
    by rw [kY nk (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hk],
    by rw [kY nd (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hd]⟩
  · -- the first partial block
    have hP : ∀ b : Fin k, iqsPartial I b = decide (0 < blkCount l d b ∧ blkCount l d b < d) :=
      fun b => iqsPartial_eq_blkCount I b
    rcases hfnd₃ with ⟨hf0, hall⟩ | ⟨hf1, hi, hpi, hall⟩
    · right
      refine ⟨List.find?_eq_none.2 fun b _ => ?_, hf0⟩
      rw [hP b, decide_eq_true_iff]
      exact hall b b.2
    · left
      refine ⟨⟨y.regs idx, hi⟩, find?_finRange_eq_some ?_ fun b' hb' => ?_, hf1, rfl⟩
      · rw [hP, decide_eq_true_iff]
        exact hpi
      · rw [hP b', decide_eq_false_iff_not]
        exact hall b' (by rw [Fin.lt_def] at hb'; exact hb')
  · -- the list of the blocks met
    rw [y_list, y_fr]
    refine ⟨by rw [hblocks]; have := length_filter_range_le (fun b => decide (0 < blkCount l d b)) k; omega,
      fun c hc => ?_⟩
    rw [hblocks]
    rw [hblocks, ← hlen₃] at hc
    exact hpre₃ c hc
  · rw [hrest₃ a (by omega), m₂, hrest₂ a (by omega), m₁, hrest₁ a (by omega), e_mem]

/-- `BlocksW.exec` on renamed registers. -/
theorem exec_rename {r w : ℕ} (g : Fin 20 → Fin r) (hg : g.Injective) (hw : 2 ≤ w) (x : Data r)
    {s k d f PA : ℕ} {I : Fin s → Fin k × Fin d} (hf : x.regs (g frontier) = f) (hpa : x.regs (g pa) = PA)
    (hs : x.regs (g ns) = s) (hk : x.regs (g nk) = k) (hd : x.regs (g nd) = d) (hI : FIdxAt x.mem PA I f)
    (hfit : Fits w (f + alloc k d)) :
    ∃ y, ExecWithin w (program.rename g) x y (time s k d) ∧
      ((∃ b, (List.finRange k).find? (iqsPartial I) = some b ∧ y.regs (g found) = 1 ∧ y.regs (g idx) = b) ∨
        ((List.finRange k).find? (iqsPartial I) = none ∧ y.regs (g found) = 0)) ∧
      WordsAt y.mem (y.regs (g list)) ((iqsBlocks I).map Fin.val) (y.regs (g frontier)) ∧
      y.regs (g len) = (iqsBlocks I).length ∧ f ≤ y.regs (g list) ∧ y.regs (g frontier) = f + alloc k d ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs (g pa) = PA ∧ y.regs (g ns) = s ∧ y.regs (g nk) = k ∧
      y.regs (g nd) = d ∧ ∀ j, (∀ i, g i ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hf hpa hs hk hd hI hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, hframe⟩

end BlocksW

end ShortestVectorLIP.WordRAM.IqsW
