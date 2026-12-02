import ShortestVectorLIP.WordRAM.SW19.CoSetClasses

/-!
# [SW19] on the word RAM: classes of entries by word-list keys, part 2 (M9, W5)

All classes of a list of entries, for a given sequence of keys, and the ordered partition. It
proves no numbered statement of [SW19] or of the paper. Shared by CL_Set (W5) and CL_Hyper (W4).

## `CoSet.ClassBlocksW` (64 registers; `BlockW` in the bank `0, …, 39`)

Interface `pe 40` (entries, `PairListAt`), `pk 41` (their keys, `WordListListAt`), `pK 42` (the
sequence of keys `K`, `WordListListAt`), `frontier 43`, `res 44`. For each key of `K`, the block of
its class (`BlockW`) at the frontier; the blocks are contiguous (`blockAddr`). Then the outer array
`[|K|, →block₀, …]`, its pointers computed from the lengths of the blocks. Result:
`PairListListAt` of `K.map (classOf es ks)`.

## `CoSet.OrdClassesW` (80 registers; `SortDedupW` and `ClassBlocksW` in the bank `0, …, 63`)

Interface `pe 64`, `pk 65`, `frontier 66`, `res 67`: `SortDedupW` on the keys, then
`ClassBlocksW`; by `ordClasses_zip_eq` the result is the ordered partition
`(ordClasses Prod.snd (es.zip ks)).map (List.map Prod.fst)`.
-/

namespace ShortestVectorLIP.WordRAM.SW19W

open Cslib.WordRAM Cslib.WordRAM.Multiword ShortestVectorLIP.WordRAM Algorithm Algorithm.SW19

namespace CoSet

/-! ### Level F: contiguous blocks -/

section Blocks

/-- The address of block `j` when the blocks of the classes `cls` are written one after the other
from `base` (block `i` has `1 + 2 |cls[i]|` cells). -/
def blockAddr (base : ℕ) (cls : List (List (ℕ × ℕ))) (j : ℕ) : ℕ :=
  base + ((cls.take j).map fun l => 1 + 2 * l.length).sum

variable {base : ℕ} {cls : List (List (ℕ × ℕ))}

@[simp]
theorem blockAddr_zero : blockAddr base cls 0 = base := by
  simp [blockAddr]

/-- The next block starts after the block `j`. -/
theorem blockAddr_succ {j : ℕ} (hj : j < cls.length) :
    blockAddr base cls (j + 1) = blockAddr base cls j + 1 + 2 * cls[j].length := by
  unfold blockAddr
  rw [List.take_succ_eq_append_getElem hj, List.map_append, List.sum_append, List.map_singleton,
    List.sum_singleton]
  omega

/-- The blocks start in increasing order. -/
theorem blockAddr_mono {i j : ℕ} (h : i ≤ j) : blockAddr base cls i ≤ blockAddr base cls j := by
  induction j with
  | zero => rw [Nat.le_zero.1 h]
  | succ j ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.1 (Nat.lt_succ_of_le h) with h' | rfl
    · have hij : i ≤ j := by omega
      by_cases hj : j < cls.length
      · rw [blockAddr_succ hj]; have := ih hij; omega
      · have e : blockAddr base cls (j + 1) = blockAddr base cls j := by
          unfold blockAddr
          rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
        rw [e]; exact ih hij
    · exact le_rfl

/-- **The blocks fit**: with classes of at most `n` entries, block `j` starts below
`base + j (1 + 2 n)`. -/
theorem blockAddr_le {n : ℕ} (hn : ∀ l ∈ cls, l.length ≤ n) (j : ℕ) :
    blockAddr base cls j ≤ base + j * (1 + 2 * n) := by
  unfold blockAddr
  have h₁ : ((cls.take j).map fun l => 1 + 2 * l.length).sum ≤
      ((cls.take j).map fun l => 1 + 2 * l.length).length • (1 + 2 * n) := by
    refine List.sum_le_length_nsmul _ _ fun a ha => ?_
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 ha
    have := hn l (List.mem_of_mem_take hl)
    omega
  rw [smul_eq_mul, List.length_map, List.length_take] at h₁
  have h₂ : min j cls.length * (1 + 2 * n) ≤ j * (1 + 2 * n) :=
    Nat.mul_le_mul_right _ (min_le_left _ _)
  omega

/-- A class has at most as many entries as the list. -/
theorem length_classOf_le (es : List (ℕ × ℕ)) (ks : List (List ℕ)) (k : List ℕ) :
    (classOf es ks k).length ≤ es.length := by
  unfold classOf
  rw [List.length_map]
  exact (List.length_filter_le _ _).trans (by rw [List.length_zip]; omega)

end Blocks

/-! ### `ClassBlocksW` -/

namespace ClassBlocksW

/-- The bank of `BlockW`. -/
abbrev bb : Fin 40 → Fin 64 := natBank (k := 40) (n := 64) (by norm_num)

/-- Bank register: `BlockW.pe`. -/
abbrev bPe : Fin 64 := bb BlockW.pe
/-- Bank register: `BlockW.pk`. -/
abbrev bPk : Fin 64 := bb BlockW.pk
/-- Bank register: `BlockW.pkey`. -/
abbrev bKey : Fin 64 := bb BlockW.pkey
/-- Bank register: `BlockW.frontier`. -/
abbrev bFr : Fin 64 := bb BlockW.frontier
/-- Input: the entries (kept). -/
abbrev pe : Fin 64 := 40
/-- Input: the keys of the entries (kept). -/
abbrev pk : Fin 64 := 41
/-- Input: the sequence of keys of the classes (kept). -/
abbrev pK : Fin 64 := 42
/-- The frontier. -/
abbrev frontier : Fin 64 := 43
/-- Output: the outer array. -/
abbrev res : Fin 64 := 44
/-- The number of classes. -/
abbrev c : Fin 64 := 45
/-- The index. -/
abbrev jj : Fin 64 := 46
/-- The address of the current block. -/
abbrev cur : Fin 64 := 47
/-- The write cursor of the outer array. -/
abbrev dst : Fin 64 := 48
/-- Value scratch. -/
abbrev u : Fin 64 := 49
/-- Address scratch. -/
abbrev addr : Fin 64 := 50
/-- Constant one. -/
abbrev one : Fin 64 := 51
/-- The address of the first block. -/
abbrev base : Fin 64 := 52

/-- `BlockW` in its bank. -/
def blockCode : Code .standard 64 := BlockW.program.rename bb

/-- The block of class `j`. -/
def blockBody : Code .standard 64 := ram[
  addr ← pK + one; addr ← addr + jj; bKey ← *addr; bPe ← pe; bPk ← pk; bFr ← frontier;
  ⟪blockCode⟫; frontier ← bFr; jj ← jj + one ]

/-- All blocks. -/
def blockLoop : Code .standard 64 := .loop (.lt jj c) blockBody

/-- The pointer to block `j`, and the address of the next block. -/
def outBody : Code .standard 64 := ram[
  *dst ← cur; dst ← dst + one; u ← *cur; u ← u + u; cur ← cur + u; cur ← cur + one;
  jj ← jj + one ]

/-- The outer array. -/
def outLoop : Code .standard 64 := .loop (.lt jj c) outBody

/-- **All classes**: the blocks, then the outer array. -/
def program : Code .standard 64 := ram[
  one ← #1; c ← *pK; base ← frontier; jj ← #0; ⟪blockLoop⟫;
  res ← frontier; *res ← c; dst ← res + one; cur ← base; jj ← #0; ⟪outLoop⟫; frontier ← dst ]

/-- The instruction bound, for `c` classes, `n` entries and keys of length at most `ℓ`. -/
def time (c n ℓ : ℕ) : ℕ := c * (BlockW.time n ℓ + 10 + 2) + 2 + c * (8 + 2) + 2 + 12

/-- The cells used, for `c` classes and `n` entries. -/
def alloc (c n : ℕ) : ℕ := c * (1 + 2 * n) + c + 1

theorem time_mono {c c' n n' ℓ ℓ' : ℕ} (hc : c ≤ c') (hn : n ≤ n') (hℓ : ℓ ≤ ℓ') :
    time c n ℓ ≤ time c' n' ℓ' := by
  unfold time
  have h₁ := BlockW.time_mono hn hℓ
  have h₂ : c * (BlockW.time n ℓ + 10 + 2) ≤ c' * (BlockW.time n' ℓ' + 10 + 2) :=
    Nat.mul_le_mul hc (by omega)
  have h₃ : c * (8 + 2) ≤ c' * (8 + 2) := Nat.mul_le_mul_right _ hc
  omega

theorem alloc_mono {c c' n n' : ℕ} (hc : c ≤ c') (hn : n ≤ n') : alloc c n ≤ alloc c' n' := by
  unfold alloc
  have : c * (1 + 2 * n) ≤ c' * (1 + 2 * n') := Nat.mul_le_mul hc (by omega)
  omega

/-- A register of the interface is not in the bank of `BlockW`. -/
private theorem reg_ne {q : Fin 64} (hq : 40 ≤ q.val) (k : Fin 40) : bb k ≠ q :=
  natBank_ne _ hq k

/-- The invariant of the blocks after `j` classes. -/
private def BInv (w : ℕ) (x₀ : Data 64) (es : List (ℕ × ℕ)) (ks : List (List ℕ))
    (K : List (List ℕ)) (B : ℕ) (j : ℕ) (y : Data 64) : Prop :=
  (∀ q : Fin 64, 40 ≤ q.val → q ≠ jj → q ≠ frontier → q ≠ addr → y.regs q = x₀.regs q) ∧
    y.regs frontier = blockAddr B (K.map (classOf es ks)) j ∧
    (∀ i (hi : i < j) (hiK : i < K.length),
      PairListAt w y.mem (blockAddr B (K.map (classOf es ks)) i) (classOf es ks K[i])
        (blockAddr B (K.map (classOf es ks)) j)) ∧
    ∀ a < B, y.mem a = x₀.mem a

set_option maxHeartbeats 4000000 in
private theorem block_step {w : ℕ} (hw : 2 ≤ w) {x₀ : Data 64} {es : List (ℕ × ℕ)}
    {ks K : List (List ℕ)} {Pe Pk PK B ℓ : ℕ} (hpe : x₀.regs pe = Pe) (hpk : x₀.regs pk = Pk)
    (hpK : x₀.regs pK = PK) (hone : x₀.regs one = 1)
    (he : PairListAt w x₀.mem Pe es B) (hks : WordListListAt w x₀.mem Pk ks B)
    (hK : WordListListAt w x₀.mem PK K B) (hlen : es.length = ks.length)
    (hℓ : ∀ s ∈ ks, s.length ≤ ℓ) (hfit : Fits w (B + alloc K.length ks.length))
    (y : Data 64) (hy : BInv w x₀ es ks K B (y.regs jj) y) (hlt : y.regs jj < K.length) :
    ∃ z, ExecWithin w blockBody y z (BlockW.time ks.length ℓ + 10) ∧
      BInv w x₀ es ks K B (y.regs jj + 1) z ∧ z.regs jj = y.regs jj + 1 := by
  obtain ⟨hkeep, hfr, hblk, hlow⟩ := hy
  obtain ⟨j, hj⟩ : ∃ j, y.regs jj = j := ⟨_, rfl⟩
  rw [hj] at hfr hblk hlt ⊢
  set cls := K.map (classOf es ks) with hcls
  have hclsl : cls.length = K.length := by rw [hcls, List.length_map]
  have hn : ∀ l ∈ cls, l.length ≤ ks.length := fun l hl => by
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 hl
    exact (length_classOf_le es ks k).trans hlen.le
  have hBj := blockAddr_le (base := B) hn j
  have hBj1 := blockAddr_le (base := B) hn (j + 1)
  have hjK : j + 1 ≤ K.length := hlt
  have hmulj : j * (1 + 2 * ks.length) + (1 + 2 * ks.length) ≤ K.length * (1 + 2 * ks.length) := by
    have := Nat.mul_le_mul_right (1 + 2 * ks.length) hjK
    rw [Nat.add_mul, Nat.one_mul] at this
    exact this
  have hal : alloc K.length ks.length = K.length * (1 + 2 * ks.length) + K.length + 1 := rfl
  have ype : y.regs pe = Pe := by
    rw [hkeep pe (by decide) (by decide) (by decide) (by decide), hpe]
  have ypk : y.regs pk = Pk := by
    rw [hkeep pk (by decide) (by decide) (by decide) (by decide), hpk]
  have ypK : y.regs pK = PK := by
    rw [hkeep pK (by decide) (by decide) (by decide) (by decide), hpK]
  have yone : y.regs one = 1 := by
    rw [hkeep one (by decide) (by decide) (by decide) (by decide), hone]
  have hKB := hK.1
  have hBF : B ≤ blockAddr B cls j := by
    have := blockAddr_mono (base := B) (cls := cls) (Nat.zero_le j); rwa [blockAddr_zero] at this
  have ylowB : ∀ a < B, y.mem a = x₀.mem a := hlow
  obtain ⟨Qk, hQk⟩ : ∃ Q, y.mem (PK + 1 + j) = Q := ⟨_, rfl⟩
  have hkey : WordListAt w y.mem Qk K[j] (blockAddr B cls j) := by
    rw [← hQk, ylowB _ (by omega)]
    exact ((hK.2.2 j hlt).mono_mem ylowB).mono hBF
  have f1 : Fits w (PK + 1) := hfit.of_le (by omega)
  have f2 : Fits w (PK + 1 + j) := hfit.of_le (by omega)
  have f3 : Fits w (j + 1) := hfit.of_le (by omega)
  unfold blockBody
  wram_exec [ypK, yone, hj, hQk, ype, ypk, hfr]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = y.mem := by subst hx₁; rfl
  have x₁fr : x₁.regs bFr = blockAddr B cls j := by subst hx₁; wram_simp
  have x₁pe : x₁.regs bPe = Pe := by subst hx₁; wram_simp
  have x₁pk : x₁.regs bPk = Pk := by subst hx₁; wram_simp
  have x₁key : x₁.regs bKey = Qk := by subst hx₁; wram_simp
  have g₁ : ∀ q : Fin 64, 40 ≤ q.val → q ≠ addr → x₁.regs q = y.regs q := by
    intro q hq h₁
    have n₁ : q ≠ bKey := (reg_ne hq _).symm
    have n₂ : q ≠ bPe := (reg_ne hq _).symm
    have n₃ : q ≠ bPk := (reg_ne hq _).symm
    have n₄ : q ≠ bFr := (reg_ne hq _).symm
    subst hx₁; wram_simp
  wram_call (BlockW.exec_rename hw bb (natBank_injective _) x₁ (es := es) (ks := ks) (k := K[j])
    (f := blockAddr B cls j) (ℓ := ℓ) x₁fr
    (by rw [x₁pe, em₁]; exact (he.mono_mem ylowB).mono hBF)
    (by rw [x₁pk, em₁]; exact (hks.mono_mem ylowB).mono hBF)
    (by rw [x₁key, em₁]; exact hkey) hlen hℓ (hfit.of_le (by omega)))
    with y₁ ⟨-, hblk₁, hfr₁, hmem₁, -, -, -, hout₁⟩
  have k₁ : ∀ q : Fin 64, 40 ≤ q.val → q ≠ addr → y₁.regs q = y.regs q :=
    fun q hq h₁ => by rw [hout₁ q (reg_ne hq), g₁ q hq h₁]
  have hgetj : cls[j]'(by omega) = classOf es ks K[j] := by simp [hcls]
  have hfr₁' : y₁.regs bFr = blockAddr B cls (j + 1) := by
    rw [hfr₁, blockAddr_succ (by omega), hgetj]
  have hblk₁' : PairListAt w y₁.mem (blockAddr B cls j) (classOf es ks K[j]) (y₁.regs bFr) :=
    hblk₁
  have y₁one : y₁.regs one = 1 := by rw [k₁ one (by decide) (by decide), yone]
  have y₁j : y₁.regs jj = j := by rw [k₁ jj (by decide) (by decide), hj]
  have y₁low : ∀ a < blockAddr B cls j, y₁.mem a = y.mem a := fun a ha => by
    rw [hmem₁ a ha, em₁]
  wram_exec [hfr₁', y₁one, y₁j]
  refine ⟨⟨fun q hq h₁ h₂ h₃ => ?_, ?_, fun i hi hiK => ?_, fun a ha => ?_⟩, by wram_simp [y₁j]⟩
  · wram_simp
    rw [k₁ q hq h₃, hkeep q hq h₁ h₂ h₃]
  · wram_simp
    rfl
  · wram_simp
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · exact ((hblk i hi hiK).mono_mem fun a ha => y₁low a ha).mono
        (blockAddr_mono (Nat.le_succ j))
    · rw [← hfr₁']
      exact hblk₁'
  · wram_simp
    rw [y₁low a (by omega)]
    exact hlow a ha

/-- The invariant of the outer array after `j` pointers (`m₁`: the memory at its start). -/
private def OInv (x₁ : Data 64) (cls : List (List (ℕ × ℕ))) (B F : ℕ) (j : ℕ)
    (y : Data 64) : Prop :=
  (∀ q : Fin 64, 40 ≤ q.val → q ≠ jj → q ≠ dst → q ≠ u → q ≠ cur → y.regs q = x₁.regs q) ∧
    y.regs dst = F + 1 + j ∧ y.regs cur = blockAddr B cls j ∧
    (∀ i < j, y.mem (F + 1 + i) = blockAddr B cls i) ∧
    ∀ a, (a < F + 1 ∨ F + 1 + j ≤ a) → y.mem a = x₁.mem a

private theorem out_step {w : ℕ} {x₁ : Data 64} {cls : List (List (ℕ × ℕ))} {B F : ℕ}
    (hone : x₁.regs one = 1) (hF : blockAddr B cls cls.length = F)
    (hlen : ∀ i (hi : i < cls.length), x₁.mem (blockAddr B cls i) = cls[i].length)
    (hfit : Fits w (F + 1 + cls.length))
    (y : Data 64) (hy : OInv x₁ cls B F (y.regs jj) y) (hlt : y.regs jj < cls.length) :
    ∃ z, ExecWithin w outBody y z 8 ∧ OInv x₁ cls B F (y.regs jj + 1) z ∧
      z.regs jj = y.regs jj + 1 := by
  obtain ⟨hkeep, hdst, hcur, hwr, hfr⟩ := hy
  obtain ⟨j, hj⟩ : ∃ j, y.regs jj = j := ⟨_, rfl⟩
  rw [hj] at hdst hcur hwr hfr hlt ⊢
  have yone : y.regs one = 1 := by
    rw [hkeep one (by decide) (by decide) (by decide) (by decide) (by decide), hone]
  have hsucc := blockAddr_succ (base := B) hlt
  have hle : blockAddr B cls (j + 1) ≤ F := hF ▸ blockAddr_mono (by omega)
  have hrd : y.mem (blockAddr B cls j) = cls[j].length := by
    rw [hfr _ (Or.inl (by omega)), hlen j hlt]
  have f1 : Fits w (F + 1 + j + 1) := hfit.of_le (by omega)
  have f2 : Fits w (cls[j].length + cls[j].length) := hfit.of_le (by omega)
  have f3 : Fits w (blockAddr B cls j + (cls[j].length + cls[j].length)) := hfit.of_le (by omega)
  have f4 : Fits w (blockAddr B cls j + (cls[j].length + cls[j].length) + 1) :=
    hfit.of_le (by omega)
  have f5 : Fits w (j + 1) := hfit.of_le (by omega)
  have hrd' : Function.update y.mem (F + 1 + j) (blockAddr B cls j) (blockAddr B cls j) =
      cls[j].length := by
    rw [Function.update_of_ne (by omega), hrd]
  unfold outBody
  wram_exec [hdst, hcur, hrd', yone, hj]
  refine ⟨⟨fun q hq h₁ h₂ h₃ h₄ => ?_, ?_, ?_, fun i hi => ?_, fun a ha => ?_⟩, by wram_simp [hj]⟩
  · wram_simp
    exact hkeep q hq h₁ h₂ h₃ h₄
  · wram_simp
    omega
  · wram_simp
    rw [hsucc]
    omega
  · wram_simp
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · rw [Data.write_mem, Function.update_of_ne (by omega)]
      exact hwr i hi
    · simp
  · wram_simp
    exact hfr a (by omega)

set_option maxHeartbeats 8000000 in
/-- **All classes on the word RAM.** With the entries `es` at `pe` (`PairListAt`), their keys `ks`
at `pk` (`|ks| = |es|`, each of length at most `ℓ`) and a sequence of keys `K` at `pK`
(`WordListListAt`), all below the frontier `f`, the program writes the classes `K.map (classOf es ks)`
(`PairListListAt`) at the address left in `res`, within `time |K| |ks| ℓ` instructions and
`alloc |K| |ks|` cells. Memory below `f` and the inputs are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 64) {es : List (ℕ × ℕ)} {ks K : List (List ℕ)}
    {f ℓ : ℕ} (hf : x.regs frontier = f) (he : PairListAt w x.mem (x.regs pe) es f)
    (hks : WordListListAt w x.mem (x.regs pk) ks f) (hK : WordListListAt w x.mem (x.regs pK) K f)
    (hlen : es.length = ks.length) (hℓ : ∀ s ∈ ks, s.length ≤ ℓ)
    (hfit : Fits w (f + alloc K.length ks.length)) :
    ∃ y, ExecWithin w program x y (time K.length ks.length ℓ) ∧ f ≤ y.regs res ∧
      PairListListAt w y.mem (y.regs res) (K.map (classOf es ks)) (y.regs frontier) ∧
      y.regs frontier ≤ f + alloc K.length ks.length ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs pe = x.regs pe ∧ y.regs pk = x.regs pk ∧ y.regs pK = x.regs pK := by
  obtain ⟨Pe, hPe⟩ : ∃ v, x.regs pe = v := ⟨_, rfl⟩
  obtain ⟨Pk, hPk⟩ : ∃ v, x.regs pk = v := ⟨_, rfl⟩
  obtain ⟨PK, hPK⟩ : ∃ v, x.regs pK = v := ⟨_, rfl⟩
  rw [hPe] at he
  rw [hPk] at hks
  rw [hPK] at hK
  have hKf := hK.1
  have hcv := hK.2.1
  set cls := K.map (classOf es ks) with hcls
  have hclsl : cls.length = K.length := by rw [hcls, List.length_map]
  have hn : ∀ l ∈ cls, l.length ≤ ks.length := fun l hl => by
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 hl
    exact (length_classOf_le es ks k).trans hlen.le
  have hBl := blockAddr_le (base := f) hn K.length
  have hget : ∀ i (hi : i < cls.length), cls[i] = classOf es ks (K[i]'(by omega)) := by
    intro i hi
    simp [hcls]
  have hal : alloc K.length ks.length = K.length * (1 + 2 * ks.length) + K.length + 1 := rfl
  have htm : time K.length ks.length ℓ = K.length * (BlockW.time ks.length ℓ + 10 + 2) + 2 +
      K.length * (8 + 2) + 2 + 12 := rfl
  have f1 : Fits w 1 := fits_one (by omega)
  have hfitf : Fits w f := hfit.of_le (by omega)
  unfold program
  wram_exec [hPK, hcv, hf]
  refine WP.name fun y₀ hy₀ => ?_
  have y₀pe : y₀.regs pe = Pe := by subst hy₀; wram_simp [hPe]
  have y₀pk : y₀.regs pk = Pk := by subst hy₀; wram_simp [hPk]
  have y₀pK : y₀.regs pK = PK := by subst hy₀; wram_simp [hPK]
  have y₀one : y₀.regs one = 1 := by subst hy₀; wram_simp
  have y₀c : y₀.regs c = K.length := by subst hy₀; wram_simp
  have y₀j : y₀.regs jj = 0 := by subst hy₀; wram_simp
  have y₀fr : y₀.regs frontier = f := by subst hy₀; wram_simp [hf]
  have y₀base : y₀.regs base = f := by subst hy₀; wram_simp [hf]
  have em₀ : y₀.mem = x.mem := by subst hy₀; rfl
  have hI₀ : BInv w y₀ es ks K f (y₀.regs jj) y₀ := by
    rw [y₀j]
    refine ⟨fun _ _ _ _ _ => rfl, by rw [y₀fr]; unfold blockAddr; simp,
      fun i hi => absurd hi (by omega), fun _ _ => rfl⟩
  obtain ⟨z, hz, ⟨hzk, hzfr, hzblk, hzlow⟩, -⟩ := ExecWithin.loop_count (index := jj) (limit := c)
    (N := K.length) (T := BlockW.time ks.length ℓ + 10) (body := blockBody)
    (BInv w y₀ es ks K f)
    (fun y hy => by rw [hy.1 c (by decide) (by decide) (by decide) (by decide), y₀c])
    (fun y hy hlt => block_step hw y₀pe y₀pk y₀pK y₀one (by rw [em₀]; exact he)
      (by rw [em₀]; exact hks) (by rw [em₀]; exact hK) hlen hℓ hfit y hy hlt)
    (by omega) hI₀
  rw [y₀j, Nat.sub_zero] at hz
  refine WP.of_execWithin hz ?_
  set F := blockAddr f cls K.length with hFdef
  have hFcls : blockAddr f cls cls.length = F := by rw [hclsl]
  have hfF : f ≤ F := by
    have := blockAddr_mono (base := f) (cls := cls) (Nat.zero_le K.length); rwa [blockAddr_zero] at this
  have zone : z.regs one = 1 := by
    rw [hzk one (by decide) (by decide) (by decide) (by decide), y₀one]
  have zc : z.regs c = K.length := by
    rw [hzk c (by decide) (by decide) (by decide) (by decide), y₀c]
  have zbase : z.regs base = f := by
    rw [hzk base (by decide) (by decide) (by decide) (by decide), y₀base]
  have f2 : Fits w (F + 1) := hfit.of_le (by omega)
  wram_exec [hzfr, zone, zc, zbase]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = Function.update z.mem F K.length := by subst hx₁; wram_simp
  have x₁one : x₁.regs one = 1 := by subst hx₁; wram_simp [zone]
  have x₁c : x₁.regs c = K.length := by subst hx₁; wram_simp [zc]
  have x₁j : x₁.regs jj = 0 := by subst hx₁; wram_simp
  have x₁dst : x₁.regs dst = F + 1 + 0 := by subst hx₁; wram_simp
  have x₁cur : x₁.regs cur = blockAddr f cls 0 := by
    subst hx₁; wram_simp [zbase]; unfold blockAddr; simp
  have x₁res : x₁.regs res = F := by subst hx₁; wram_simp
  have hlenB : ∀ i (hi : i < cls.length), x₁.mem (blockAddr f cls i) = cls[i].length := by
    intro i hi
    have hiK : i < K.length := by omega
    have hb := hzblk i hiK hiK
    have hlt : blockAddr f cls i < F := by
      have := blockAddr_succ (base := f) hi
      have := blockAddr_mono (base := f) (cls := cls) (show i + 1 ≤ K.length by omega)
      omega
    rw [em₁, Function.update_of_ne (by omega), hb.2.1, hget i hi]
  have hI₁ : OInv x₁ cls f F (x₁.regs jj) x₁ := by
    rw [x₁j]
    exact ⟨fun _ _ _ _ _ _ => rfl, x₁dst, x₁cur, fun i hi => absurd hi (by omega),
      fun _ _ => rfl⟩
  obtain ⟨z₂, hz₂, ⟨hz₂k, hz₂dst, -, hz₂wr, hz₂fr⟩, -⟩ := ExecWithin.loop_count (index := jj)
    (limit := c) (N := K.length) (T := 8) (body := outBody) (OInv x₁ cls f F)
    (fun y hy => by rw [hy.1 c (by decide) (by decide) (by decide) (by decide) (by decide), x₁c])
    (fun y hy hlt => out_step x₁one hFcls hlenB (hfit.of_le (by omega)) y hy (by omega))
    (by omega) hI₁
  rw [x₁j, Nat.sub_zero] at hz₂
  refine WP.of_execWithin hz₂ ?_
  wram_exec [hz₂dst]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · wram_simp
    rw [hz₂k res (by decide) (by decide) (by decide) (by decide) (by decide), x₁res]
    exact hfF
  · wram_simp
    rw [hz₂k res (by decide) (by decide) (by decide) (by decide) (by decide), x₁res]
    refine ⟨by rw [hclsl], ?_, fun i hi => ?_⟩
    · rw [hz₂fr F (Or.inl (by omega)), em₁, Function.update_self, hclsl]
    · rw [hz₂wr i (by omega)]
      have hiK : i < K.length := by omega
      have hb := hzblk i hiK hiK
      have hlow₂ : ∀ a < F, z₂.mem a = z.mem a := fun a ha => by
        rw [hz₂fr a (Or.inl (by omega)), em₁, Function.update_of_ne (by omega)]
      rw [hget i (by omega)]
      exact (hb.mono_mem hlow₂).mono (by omega)
  · wram_simp
    omega
  · intro a ha
    wram_simp
    rw [hz₂fr a (Or.inl (by omega)), em₁, Function.update_of_ne (by omega), hzlow a ha, em₀]
  · wram_simp
    rw [hz₂k pe (by decide) (by decide) (by decide) (by decide) (by decide)]
    subst hx₁
    wram_simp
    rw [hzk pe (by decide) (by decide) (by decide) (by decide), y₀pe, hPe]
  · wram_simp
    rw [hz₂k pk (by decide) (by decide) (by decide) (by decide) (by decide)]
    subst hx₁
    wram_simp
    rw [hzk pk (by decide) (by decide) (by decide) (by decide), y₀pk, hPk]
  · wram_simp
    rw [hz₂k pK (by decide) (by decide) (by decide) (by decide) (by decide)]
    subst hx₁
    wram_simp
    rw [hzk pK (by decide) (by decide) (by decide) (by decide), y₀pK, hPK]

/-- `ClassBlocksW.exec` for the program run on the registers chosen by an injective `g`. -/
theorem exec_rename {r w : ℕ} (hw : 2 ≤ w) (g : Fin 64 → Fin r) (hg : g.Injective) (x : Data r)
    {es : List (ℕ × ℕ)} {ks K : List (List ℕ)} {f ℓ : ℕ} (hf : x.regs (g frontier) = f)
    (he : PairListAt w x.mem (x.regs (g pe)) es f)
    (hks : WordListListAt w x.mem (x.regs (g pk)) ks f)
    (hK : WordListListAt w x.mem (x.regs (g pK)) K f) (hlen : es.length = ks.length)
    (hℓ : ∀ s ∈ ks, s.length ≤ ℓ) (hfit : Fits w (f + alloc K.length ks.length)) :
    ∃ y, ExecWithin w (program.rename g) x y (time K.length ks.length ℓ) ∧ f ≤ y.regs (g res) ∧
      PairListListAt w y.mem (y.regs (g res)) (K.map (classOf es ks)) (y.regs (g frontier)) ∧
      y.regs (g frontier) ≤ f + alloc K.length ks.length ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs (g pe) = x.regs (g pe) ∧ y.regs (g pk) = x.regs (g pk) ∧
      y.regs (g pK) = x.regs (g pK) ∧ ∀ j, (∀ i, g i ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hf he hks hK hlen hℓ hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, hframe⟩

end ClassBlocksW

/-! ### `OrdClassesW`: the ordered partition -/

namespace OrdClassesW

/-- The shared bank of `SortDedupW` and `ClassBlocksW`. -/
abbrev sb : Fin 48 → Fin 80 := natBank (k := 48) (n := 80) (by norm_num)
/-- The shared bank of `SortDedupW` and `ClassBlocksW`. -/
abbrev cb : Fin 64 → Fin 80 := natBank (k := 64) (n := 80) (by norm_num)

/-- Bank register: `SortDedupW.pq`. -/
abbrev sPq : Fin 80 := sb SortDedupW.pq
/-- Bank register: `SortDedupW.frontier`. -/
abbrev sFr : Fin 80 := sb SortDedupW.frontier
/-- Bank register: `SortDedupW.res`. -/
abbrev sRes : Fin 80 := sb SortDedupW.res
/-- Bank register: `ClassBlocksW.pe`. -/
abbrev cPe : Fin 80 := cb ClassBlocksW.pe
/-- Bank register: `ClassBlocksW.pk`. -/
abbrev cPk : Fin 80 := cb ClassBlocksW.pk
/-- Bank register: `ClassBlocksW.pK`. -/
abbrev cPK : Fin 80 := cb ClassBlocksW.pK
/-- Bank register: `ClassBlocksW.frontier`. -/
abbrev cFr : Fin 80 := cb ClassBlocksW.frontier
/-- Bank register: `ClassBlocksW.res`. -/
abbrev cRes : Fin 80 := cb ClassBlocksW.res
/-- Input: the entries (kept). -/
abbrev pe : Fin 80 := 64
/-- Input: the keys (kept). -/
abbrev pk : Fin 80 := 65
/-- The frontier. -/
abbrev frontier : Fin 80 := 66
/-- Output: the classes. -/
abbrev res : Fin 80 := 67
/-- The sorted distinct keys. -/
abbrev sk : Fin 80 := 68

/-- `SortDedupW` in the bank. -/
def sortCode : Code .standard 80 := SortDedupW.program.rename sb
/-- `ClassBlocksW` in the bank. -/
def classCode : Code .standard 80 := ClassBlocksW.program.rename cb

/-- **The ordered partition**: the sorted distinct keys, then their classes. -/
def program : Code .standard 80 := ram[
  sPq ← pk; sFr ← frontier; ⟪sortCode⟫; sk ← sRes; frontier ← sFr;
  cPe ← pe; cPk ← pk; cPK ← sk; cFr ← frontier; ⟪classCode⟫; res ← cRes; frontier ← cFr ]

/-- The instruction bound, for `n` entries and keys of length at most `ℓ`. -/
def time (n ℓ : ℕ) : ℕ := SortDedupW.time n ℓ + ClassBlocksW.time n n ℓ + 12

/-- The cells used, for `n` entries. -/
def alloc (n : ℕ) : ℕ := SortDedupW.alloc n + ClassBlocksW.alloc n n

theorem time_mono {n n' ℓ ℓ' : ℕ} (hn : n ≤ n') (hℓ : ℓ ≤ ℓ') : time n ℓ ≤ time n' ℓ' := by
  unfold time
  have := SortDedupW.time_mono hn hℓ
  have := ClassBlocksW.time_mono hn hn hℓ
  omega

theorem alloc_mono {n n' : ℕ} (hn : n ≤ n') : alloc n ≤ alloc n' := by
  unfold alloc SortDedupW.alloc
  have := ClassBlocksW.alloc_mono hn hn
  have : n * (n + 2) ≤ n' * (n' + 2) := Nat.mul_le_mul hn (by omega)
  omega

private theorem sreg_ne {q : Fin 80} (hq : 64 ≤ q.val) (k : Fin 48) : sb k ≠ q :=
  natBank_ne _ (by omega) k

private theorem creg_ne {q : Fin 80} (hq : 64 ≤ q.val) (k : Fin 64) : cb k ≠ q :=
  natBank_ne _ hq k

set_option maxHeartbeats 4000000 in
/-- **The ordered partition on the word RAM.** With the entries `es` at `pe` (`PairListAt`) and
their keys `ks` at `pk` (`WordListListAt`, `|ks| = |es|`, each of length at most `ℓ`), all below the
frontier `f`, the program writes the ordered partition `(ordClasses Prod.snd (es.zip ks)).map
(List.map Prod.fst)` (`PairListListAt`) at the address left in `res`, within `time |ks| ℓ`
instructions and `alloc |ks|` cells. Memory below `f` and the inputs are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 80) {es : List (ℕ × ℕ)} {ks : List (List ℕ)}
    {f ℓ : ℕ} (hf : x.regs frontier = f) (he : PairListAt w x.mem (x.regs pe) es f)
    (hks : WordListListAt w x.mem (x.regs pk) ks f) (hlen : es.length = ks.length)
    (hℓ : ∀ s ∈ ks, s.length ≤ ℓ) (hfit : Fits w (f + alloc ks.length)) :
    ∃ y, ExecWithin w program x y (time ks.length ℓ) ∧ f ≤ y.regs res ∧
      PairListListAt w y.mem (y.regs res) ((ordClasses Prod.snd (es.zip ks)).map (List.map Prod.fst))
        (y.regs frontier) ∧
      y.regs frontier ≤ f + alloc ks.length ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs pe = x.regs pe ∧ y.regs pk = x.regs pk := by
  obtain ⟨Pe, hPe⟩ : ∃ v, x.regs pe = v := ⟨_, rfl⟩
  obtain ⟨Pk, hPk⟩ : ∃ v, x.regs pk = v := ⟨_, rfl⟩
  rw [hPe] at he
  rw [hPk] at hks
  have hal : alloc ks.length = SortDedupW.alloc ks.length + ClassBlocksW.alloc ks.length ks.length :=
    rfl
  have hsl : (Keys.sortDedup ks).length ≤ ks.length := Keys.length_sortDedupBy_le id ks
  have hca := ClassBlocksW.alloc_mono hsl (le_refl ks.length)
  have hct := ClassBlocksW.time_mono hsl (le_refl ks.length) (le_refl ℓ)
  have htm : time ks.length ℓ = SortDedupW.time ks.length ℓ +
      ClassBlocksW.time ks.length ks.length ℓ + 12 := rfl
  unfold program
  wram_exec [hPk, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have x₁pq : x₁.regs sPq = Pk := by subst hx₁; wram_simp [hPk]
  have x₁fr : x₁.regs sFr = f := by subst hx₁; wram_simp [hf]
  have g₁ : ∀ q : Fin 80, 64 ≤ q.val → x₁.regs q = x.regs q := by
    intro q hq
    have n₁ : q ≠ sPq := (sreg_ne hq _).symm
    have n₂ : q ≠ sFr := (sreg_ne hq _).symm
    subst hx₁; wram_simp
  wram_call (SortDedupW.exec_rename hw sb (natBank_injective _) x₁ (L := ks) (f := f) (ℓ := ℓ)
    x₁fr (by rw [x₁pq, em₁]; exact hks) hℓ (hfit.of_le (by omega)))
    with y₁ ⟨hlo₁, hsd₁, hhi₁, hmem₁, -, hout₁⟩
  have k₁ : ∀ q : Fin 80, 64 ≤ q.val → y₁.regs q = x.regs q :=
    fun q hq => by rw [hout₁ q (sreg_ne hq), g₁ q hq]
  have hlo₁' : f ≤ y₁.regs sRes := hlo₁
  have hsd₁' : WordListListAt w y₁.mem (y₁.regs sRes) (Keys.sortDedup ks) (y₁.regs sFr) := hsd₁
  have hhi₁' : y₁.regs sFr ≤ f + SortDedupW.alloc ks.length := hhi₁
  have y₁low : ∀ a < f, y₁.mem a = x.mem a := fun a ha => by rw [hmem₁ a ha, em₁]
  have hsdf : y₁.regs sRes ≤ y₁.regs sFr := by have := hsd₁'.1; omega
  have hFf : f ≤ y₁.regs sFr := le_trans hlo₁' hsdf
  have y₁pe : y₁.regs pe = Pe := by rw [k₁ pe (by decide), hPe]
  have y₁pk : y₁.regs pk = Pk := by rw [k₁ pk (by decide), hPk]
  obtain ⟨F₁, hF₁⟩ : ∃ v, y₁.regs sFr = v := ⟨_, rfl⟩
  obtain ⟨S₁, hS₁⟩ : ∃ v, y₁.regs sRes = v := ⟨_, rfl⟩
  rw [hF₁, hS₁] at hsd₁'
  rw [hF₁] at hhi₁' hFf
  rw [hS₁] at hlo₁'
  wram_exec [hS₁, hF₁, y₁pe, y₁pk]
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
  have x₂pe : x₂.regs cPe = Pe := by subst hx₂; wram_simp
  have x₂pk : x₂.regs cPk = Pk := by subst hx₂; wram_simp
  have x₂pK : x₂.regs cPK = S₁ := by subst hx₂; wram_simp
  have x₂fr : x₂.regs cFr = F₁ := by subst hx₂; wram_simp
  have g₂ : ∀ q : Fin 80, 64 ≤ q.val → q ≠ sk → q ≠ frontier → x₂.regs q = x.regs q := by
    intro q hq h₁ h₂
    have n₁ : q ≠ cPe := (creg_ne hq _).symm
    have n₂ : q ≠ cPk := (creg_ne hq _).symm
    have n₃ : q ≠ cPK := (creg_ne hq _).symm
    have n₄ : q ≠ cFr := (creg_ne hq _).symm
    subst hx₂; wram_simp
    exact k₁ q hq
  wram_call (ClassBlocksW.exec_rename hw cb (natBank_injective _) x₂ (es := es) (ks := ks)
    (K := Keys.sortDedup ks) (f := F₁) (ℓ := ℓ) x₂fr
    (by rw [x₂pe, em₂]; exact (he.mono_mem y₁low).mono hFf)
    (by rw [x₂pk, em₂]; exact (hks.mono_mem y₁low).mono hFf)
    (by rw [x₂pK, em₂]; exact hsd₁') hlen hℓ (hfit.of_le (by omega)))
    with y₂ ⟨hlo₂, hcl₂, hhi₂, hmem₂, -, -, -, hout₂⟩
  have k₂ : ∀ q : Fin 80, 64 ≤ q.val → q ≠ sk → q ≠ frontier → y₂.regs q = x.regs q :=
    fun q hq h₁ h₂ => by rw [hout₂ q (creg_ne hq), g₂ q hq h₁ h₂]
  have hlo₂' : F₁ ≤ y₂.regs cRes := hlo₂
  have hcl₂' : PairListListAt w y₂.mem (y₂.regs cRes) ((Keys.sortDedup ks).map (classOf es ks))
      (y₂.regs cFr) := hcl₂
  have hhi₂' : y₂.regs cFr ≤ F₁ + ClassBlocksW.alloc (Keys.sortDedup ks).length ks.length := hhi₂
  rw [← ordClasses_zip_eq hlen] at hcl₂'
  wram_exec
  refine ⟨by wram_simp; omega, by wram_simp; exact hcl₂', by wram_simp; omega,
    fun a ha => by wram_simp; rw [hmem₂ a (by omega), em₂, y₁low a ha], ?_, ?_⟩
  · wram_simp
    rw [k₂ pe (by decide) (by decide) (by decide)]
  · wram_simp
    rw [k₂ pk (by decide) (by decide) (by decide)]

/-- `OrdClassesW.exec` for the program run on the registers chosen by an injective `g`. -/
theorem exec_rename {r w : ℕ} (hw : 2 ≤ w) (g : Fin 80 → Fin r) (hg : g.Injective) (x : Data r)
    {es : List (ℕ × ℕ)} {ks : List (List ℕ)} {f ℓ : ℕ} (hf : x.regs (g frontier) = f)
    (he : PairListAt w x.mem (x.regs (g pe)) es f)
    (hks : WordListListAt w x.mem (x.regs (g pk)) ks f) (hlen : es.length = ks.length)
    (hℓ : ∀ s ∈ ks, s.length ≤ ℓ) (hfit : Fits w (f + alloc ks.length)) :
    ∃ y, ExecWithin w (program.rename g) x y (time ks.length ℓ) ∧ f ≤ y.regs (g res) ∧
      PairListListAt w y.mem (y.regs (g res))
        ((ordClasses Prod.snd (es.zip ks)).map (List.map Prod.fst)) (y.regs (g frontier)) ∧
      y.regs (g frontier) ≤ f + alloc ks.length ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs (g pe) = x.regs (g pe) ∧ y.regs (g pk) = x.regs (g pk) ∧
      ∀ j, (∀ i, g i ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hf he hks hlen hℓ hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, hframe⟩

end OrdClassesW

end CoSet

end ShortestVectorLIP.WordRAM.SW19W
