import SingleExponentialLIP.Statement
import SingleExponentialLIP.WordRAM.Numbers
import SingleExponentialLIP.WordRAM.Bignum.Bits
import SingleExponentialLIP.WordRAM.LinAlg.Bareiss
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call

/-!
# Input and output of the headline statement on the word RAM

The headline statement (`SingleExponentialLIP.CompactLatticeIsomorphismTheorem`, Theorem 1 of
the paper on the word RAM) hands the program the bit string `encInstance a`, one bit per word
(`Cslib.WordRAM.State.init`), and expects the bit string `encAnswer n n' ans` back as a
length-prefixed word array (`Cslib.WordRAM.ExecutesList`). This module converts between these bit
strings and the memory representations of `WordRAM/Numbers.lean` (`MatAt`, `RatAt`) and
`WordRAM/LinAlg/Bareiss.lean` (`IntTableAt`), with the bit-block routines of
`WordRAM/Bignum/Bits.lean` run in banks of low registers (`wram_call … renamed`). It proves no
numbered lemma of the paper: it realizes the input and output conventions of Theorem 1.

## Representations

* `IntMatrixAt w m p M f`: an integer table (`IntTableAt`) at `p` holding the matrix `M`.
* `IntMatrixListAt w m p S f`: the length of the list `S` at `p`, then pointers to integer tables
  holding its matrices.
* `AnswerAt w m flag pu ps ans f`: an answer `ans : Answer n n'`: the flag `0` for `none`; for
  `some (U, S)` the flag `1`, the table of `U` at `pu` and the list of the tables of `S` at `ps`.
* `RecAt w m e q F`: a rational record at `e`: the two pointer cells of `RatAt` at `e` and `e + 1`,
  followed by the contiguous rational block `RatHolds` of `q` (the integer block of `q.num`, then
  the number block of `q.den`). It is a `RatAt` (`RecAt.ratAt`) depending only on the cells in
  `[e, F)` (`RecAt.frame`).

## Routines

* `Extend`: append the bit block at `pb` to the bit block at `acc` in place, when the block at `pb`
  lies at or after the end of the block at `acc` (for instance when the latter is the most recently
  allocated block), by copying the bits down; `6 P.length + 12` instructions. Accumulating with
  `Append` would copy the accumulated block at every step, in time quadratic in the output.
* `WriteMatrix`: the bit block of `encIntMatrix k l M` from an integer table holding `M`: for each
  row an empty block, extended by `frame (encIntBin z)` for each entry `z` (`WriteInt`, `Frame`,
  `Extend`), then framed and appended to the code of the matrix (`Frame`, `Extend`);
  `time L = 50 L + 12` instructions and `alloc L = 2 L + 3` cells for a code of `L` bits.
* `PrintAnswer`: the bit block of `encAnswer n n' ans` at the frontier: the empty block for `none`;
  for `some (U, S)` the block `[true]` extended by the frame of the code of `U` and by the frames of
  the codes of the matrices of `S` (`WriteMatrix`, `Frame`, `Extend`); `time L = 64 L + 80`
  instructions and `alloc L = 2 L + 4` cells for an output of `L` bits.
* `ParseMatrix`: a square rational matrix as `MatAt` at the frontier, from a position of a bit
  block from which the rest of the block is its code `encSquareRat ⟨m, M⟩`. It reserves the header
  and one pointer cell per bit of the code (at least `m²` of them), unframes every row and, in the
  copy of the row, every entry (`Unframe`), reads the entry (`ReadRat`) into a record `RecAt`, and
  stores the address of the record in the next pointer cell; the dimension written in the header is
  the number of rows read. `time L = 26 L + 15` instructions and `alloc L = 3 L + 2` cells for a
  code of `L` bits.
* `ParseInstance`: both matrices of an instance from its code at `pa`: `Unframe` the code of `G`
  and parse it, then parse the code of `G'`, which follows the frame; `time b = 26 b + 61`
  instructions and `alloc b = 3 b + 3` cells for the input length `b = a.bits`.
  `ParseInstance.setup` computes the radix and the frontier from the initial data.

## Main results

* `Extend.exec`, `WriteMatrix.exec`, `PrintAnswer.exec`, `ParseMatrix.exec`,
  `ParseInstance.exec`, each with `exec_rename`.
* `ParseInstance.exec_init`, `ParseInstance.exec_input`: parsing the input of the headline
  statement from the initial data `Data.init (bitWords (encInstance a))`; the cost is linear in
  `b = a.bits`.
* `executesList_of_bitsHolds`: a bit block of `u` at the address in the output register is the
  output list `bitWords u` of `ExecutesList` (`BitsHolds.outputList_eq`).
* `PrintAnswer.executesList`: a program followed by `PrintAnswer` and `halt` on its result
  register satisfies the output clause
  `ExecutesList w p (State.init input) (bitWords (encAnswer n n' ans)) steps` of
  `CompactLatticeIsomorphismTheorem`, with a number of steps linear in the output length.

## Implementation notes

Every routine follows the allocation discipline of `Bignum/Basic.lean`: it never writes below its
initial frontier `f`, writes every cell it reads, and assumes only `2 ≤ w` and one `Fits` bound
on its largest address; costs depend on the word size only through `2 ≤ w`. `Extend` writes at
and after the start of the block it extends and sets the frontier to the new end of that block,
so `WriteMatrix` and `PrintAnswer` leave the result ending exactly at the final frontier, with
their scratch above it. The unframed copies of rows and entries made while parsing remain in
memory as scratch below the final frontier.
-/

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword
open Turing.MultiTapeTM (frame length_frame encIntBin encIntBin_apply encRat encList encList_cons
  encList_nil encList_append)

/-! ### Helpers -/

namespace IOAux

/-- The registers from `lo` on that are not in `S` keep their values from `x₀`. -/
def Frozen {r : ℕ} (lo : ℕ) (S : List (Fin r)) (x₀ y : Data r) : Prop :=
  ∀ q : Fin r, lo ≤ q.val → q ∉ S → y.regs q = x₀.regs q

/-- The code of one more element of a list. -/
theorem encList_take_succ {α : Type*} (e : α ↪ List Bool) (L : List α) {i : ℕ}
    (hi : i < L.length) (d : α) :
    encList e (L.take (i + 1)) = encList e (L.take i) ++ frame (e (L.getD i d)) := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, encList_append,
    encList_cons, encList_nil, List.append_nil, List.getD_eq_getElem _ _ hi]

/-- The code of a prefix of a list is a prefix of the code. -/
theorem length_encList_take_le {α : Type*} (e : α ↪ List Bool) (L : List α) (i : ℕ) :
    (encList e (L.take i)).length ≤ (encList e L).length := by
  conv_rhs => rw [← List.take_append_drop i L]
  rw [encList_append, List.length_append]
  omega

/-- The rows of a matrix. -/
theorem length_matrixRows {m k : ℕ} {α : Type*} (M : Matrix (Fin m) (Fin k) α) :
    (matrixRows M).length = m := by
  simp [matrixRows]

/-- A row of a matrix. -/
theorem getD_matrixRows {m k : ℕ} {α : Type*} (M : Matrix (Fin m) (Fin k) α) {i : ℕ}
    (hi : i < m) : (matrixRows M).getD i [] = List.ofFn (M ⟨i, hi⟩) := by
  rw [List.getD_eq_getElem _ _ (by rw [length_matrixRows]; exact hi)]
  simp [matrixRows]

/-- The length of a row of a matrix. -/
theorem length_getD_matrixRows {m k : ℕ} {α : Type*} (M : Matrix (Fin m) (Fin k) α) {i : ℕ}
    (hi : i < m) : ((matrixRows M).getD i []).length = k := by
  rw [getD_matrixRows M hi, List.length_ofFn]

/-- An entry of a matrix, through its rows. -/
theorem getD_getD_matrixRows {m k : ℕ} {α : Type*} (M : Matrix (Fin m) (Fin k) α) {i j : ℕ}
    (hi : i < m) (hj : j < k) (d : α) :
    ((matrixRows M).getD i []).getD j d = M ⟨i, hi⟩ ⟨j, hj⟩ := by
  rw [getD_matrixRows M hi, List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact hj),
    List.getElem_ofFn]

/-- The sign word of an integer block. -/
theorem toNat_decide_lt_zero (z : ℤ) : (decide (z < 0)).toNat = if z < 0 then 1 else 0 := by
  by_cases h : z < 0 <;> simp [h]

/-- An integer of `Numbers.lean` is an integer block. -/
theorem intHolds_of_intAt {w : ℕ} {m : ℕ → ℕ} {p f : ℕ} {z : ℤ} (h : IntAt w m p z f) :
    IntHolds w m p z ∧ intEnd w p z ≤ f :=
  ⟨⟨by rw [h.1, toNat_decide_lt_zero], h.2.1⟩, h.2.2⟩

/-- A nonempty code. -/
theorem one_le_length_encIntBin (z : ℤ) : 1 ≤ (encIntBin z).length := by
  rw [encIntBin_apply, List.length_cons]
  omega

/-- A list's code is at least as long as the list. -/
theorem length_le_length_encList {α : Type*} (e : α ↪ List Bool) (L : List α) :
    L.length ≤ (encList e L).length := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [encList_cons, List.length_append, length_frame, List.length_cons]
    omega

/-- The code of the elements from position `c` on, after the code of the first `c`. -/
theorem drop_encList_take {α : Type*} (e : α ↪ List Bool) (L : List α) (c : ℕ) :
    (encList e L).drop (encList e (L.take c)).length = encList e (L.drop c) := by
  have h : encList e L = encList e (L.take c) ++ encList e (L.drop c) := by
    rw [← encList_append, List.take_append_drop]
  rw [h]
  exact List.drop_left' rfl

/-- The code of the elements from position `c` on, with the element at `c` framed in front. -/
theorem encList_drop_eq {α : Type*} (e : α ↪ List Bool) (L : List α) {c : ℕ}
    (hc : c < L.length) (d : α) :
    encList e (L.drop c) = frame (e (L.getD c d)) ++ encList e (L.drop (c + 1)) := by
  rw [List.drop_eq_getElem_cons hc, encList_cons, List.getD_eq_getElem _ _ hc]

/-- A strict prefix of a list has a strictly shorter code. -/
theorem length_encList_take_lt {α : Type*} (e : α ↪ List Bool) (L : List α) {c : ℕ}
    (hc : c < L.length) : (encList e (L.take c)).length < (encList e L).length := by
  conv_rhs => rw [← List.take_append_drop c L, encList_append]
  rw [List.length_append, List.drop_eq_getElem_cons hc, encList_cons, List.length_append,
    length_frame]
  omega

/-- Raising the bound keeps a matrix valid. -/
theorem matAt_mono {w : ℕ} {m : ℕ → ℕ} {p k l : ℕ} {A : Matrix (Fin k) (Fin l) ℚ}
    {f f' : ℕ} (h : MatAt w m p A f) (hf : f ≤ f') : MatAt w m p A f' :=
  ⟨by have := h.1; omega, h.2.1, h.2.2.1, fun i j => (h.2.2.2 i j).mono hf⟩

end IOAux

open IOAux

/-! ### Integer matrices in memory -/

/-- An integer table at `p` (`IntTableAt`) holding the matrix `M`: its numbers of rows and columns
are those of `M` and its entries are those of `M`. -/
def IntMatrixAt (w : ℕ) (m : ℕ → ℕ) (p : ℕ) {k l : ℕ} (M : Matrix (Fin k) (Fin l) ℤ)
    (f : ℕ) : Prop :=
  ∃ T : Cslib.LinearAlgebra.IntTable, IntTableAt w m p T f ∧ T.numRows = k ∧ T.numCols = l ∧
    ∀ (i : Fin k) (j : Fin l), T.entry i j = M i j

/-- The cells of an integer table holding a matrix. -/
theorem IntMatrixAt.cells {w : ℕ} {m : ℕ → ℕ} {p : ℕ} {k l : ℕ} {M : Matrix (Fin k) (Fin l) ℤ}
    {f : ℕ} (h : IntMatrixAt w m p M f) :
    p + 2 + k * l ≤ f ∧ m p = k ∧ m (p + 1) = l ∧
      ∀ i < k, ∀ j < l,
        IntAt w m (m (p + 2 + (i * l + j))) (((matrixRows M).getD i []).getD j 0) f := by
  obtain ⟨T, ⟨-, hsz, hr, hc, he⟩, hk, hl, hM⟩ := h
  subst hk hl
  refine ⟨hsz, hr, hc, fun i hi j hj => ?_⟩
  rw [getD_getD_matrixRows M hi hj, ← hM]
  exact he i hi j hj

/-- Raising the bound keeps a table valid. -/
theorem IntMatrixAt.mono {w : ℕ} {m : ℕ → ℕ} {p : ℕ} {k l : ℕ} {M : Matrix (Fin k) (Fin l) ℤ}
    {f f' : ℕ} (h : IntMatrixAt w m p M f) (hf : f ≤ f') : IntMatrixAt w m p M f' := by
  obtain ⟨T, hT, hk, hl, hM⟩ := h
  exact ⟨T, hT.mono hf, hk, hl, hM⟩

/-- **Frame.** A table below `f` stays valid when memory below `f` is unchanged. -/
theorem IntMatrixAt.mono_mem {w : ℕ} {m m' : ℕ → ℕ} {p : ℕ} {k l : ℕ}
    {M : Matrix (Fin k) (Fin l) ℤ} {f : ℕ} (h : IntMatrixAt w m p M f)
    (hm : ∀ a < f, m' a = m a) : IntMatrixAt w m' p M f := by
  obtain ⟨T, hT, hk, hl, hM⟩ := h
  exact ⟨T, hT.mono_mem hm, hk, hl, hM⟩

/-- A list `S` of integer matrices at `p`: the length of `S`, then pointers to integer tables
holding its elements (`IntMatrixAt`), all below `f`. -/
def IntMatrixListAt (w : ℕ) (m : ℕ → ℕ) (p : ℕ) {k l : ℕ}
    (S : List (Matrix (Fin k) (Fin l) ℤ)) (f : ℕ) : Prop :=
  p + S.length < f ∧ m p = S.length ∧
    ∀ (i : ℕ) (hi : i < S.length), IntMatrixAt w m (m (p + 1 + i)) S[i] f

/-- **Frame.** A list of tables below `f` stays valid when memory below `f` is unchanged. -/
theorem IntMatrixListAt.mono_mem {w : ℕ} {m m' : ℕ → ℕ} {p : ℕ} {k l : ℕ}
    {S : List (Matrix (Fin k) (Fin l) ℤ)} {f : ℕ} (h : IntMatrixListAt w m p S f)
    (hm : ∀ a < f, m' a = m a) : IntMatrixListAt w m' p S f := by
  obtain ⟨hp, hlen, hS⟩ := h
  refine ⟨hp, by rw [hm p (by omega), hlen], fun i hi => ?_⟩
  rw [hm (p + 1 + i) (by omega)]
  exact (hS i hi).mono_mem hm

/-! ### Extending the most recently allocated bit block in place -/

namespace Extend

/-- The address of the bit block being extended (preserved). -/
abbrev acc : Fin 10 := 0
/-- The bit block appended (above the end of the extended block). -/
abbrev pb : Fin 10 := 1
/-- On exit, the end of the extended block. -/
abbrev frontier : Fin 10 := 2
/-- Constant one. -/
abbrev one : Fin 10 := 3
/-- The length of the extended block. -/
abbrev len : Fin 10 := 4
/-- The length of the appended block. -/
abbrev plen : Fin 10 := 5
/-- The next address to write. -/
abbrev dst : Fin 10 := 6
/-- The next address to read. -/
abbrev src : Fin 10 := 7
/-- The end of the appended bits. -/
abbrev stop : Fin 10 := 8
/-- The bit copied; scratch. -/
abbrev c : Fin 10 := 9

/-- Copy one bit down. -/
def body : Code .standard 10 := ram[ c ← *src; *dst ← c; dst ← dst + one; src ← src + one ]

/-- Copy the bits of the block at `pb` right after the end of the block at `acc`, then update the
length cell of the block at `acc` and set the frontier to its new end. -/
def program : Code .standard 10 := ram[
  one ← #1; len ← *acc; plen ← *pb; dst ← acc + len; dst ← dst + one; src ← pb + one;
  stop ← src + plen;
  while src < stop do [ ⟪body⟫ ];
  len ← len + plen; *acc ← len; frontier ← dst ]

/-- The instruction bound, for an appended word of `lv` bits. -/
def time (lv : ℕ) : ℕ := 6 * lv + 12

/-- The copy loop moves the `len` words at `[s₀, s₀ + len)` down to `[d₀, d₀ + len)`, for
`d₀ ≤ s₀`, within `6 len + 2` instructions, and changes no other cell. The source may overlap the
destination: each cell is read before it is overwritten. -/
theorem copy_exec {w : ℕ} (y : Data 10) {s₀ d₀ n : ℕ} {e : ℕ → ℕ}
    (hs : y.regs src = s₀) (hstop : y.regs stop = s₀ + n) (hd : y.regs dst = d₀)
    (hone : y.regs one = 1) (hsrc : ∀ j < n, y.mem (s₀ + j) = e j) (hle : d₀ ≤ s₀)
    (hfit : Fits w (s₀ + n)) :
    ∃ z, ExecWithin w (.loop (.lt src stop) body) y z (n * 6 + 2) ∧
      z.regs dst = d₀ + n ∧ (∀ j < n, z.mem (d₀ + j) = e j) ∧
      ∀ a, ¬(d₀ ≤ a ∧ a < d₀ + n) → z.mem a = y.mem a := by
  let P (j : ℕ) (z : Data 10) : Prop :=
    s₀ ≤ j ∧ z.regs stop = s₀ + n ∧ z.regs one = 1 ∧ z.regs dst = d₀ + (j - s₀) ∧
      (∀ i < j - s₀, z.mem (d₀ + i) = e i) ∧
      ∀ a, ¬(d₀ ≤ a ∧ a < d₀ + (j - s₀)) → z.mem a = y.mem a
  have hstep (z : Data 10) (hz : P (z.regs src) z) (hlt : z.regs src < s₀ + n) :
      ∃ z', ExecWithin w body z z' 4 ∧ P (z.regs src + 1) z' ∧ z'.regs src = z.regs src + 1 := by
    obtain ⟨hj, hzs, hzo, hzd, hpre, hout⟩ := hz
    obtain ⟨k, hk⟩ : ∃ k, z.regs src = s₀ + k := ⟨z.regs src - s₀, by omega⟩
    rw [hk] at hzd hpre hout hlt ⊢
    simp only [show s₀ + k - s₀ = k by omega] at hzd hpre hout
    have hread : z.mem (s₀ + k) = e k := by rw [hout _ (by omega), hsrc k (by omega)]
    obtain ⟨hpre₁, hout₁⟩ := Bits.prefix_write (c := e k) hpre hout rfl rfl
    unfold body
    wram_exec [hk, hzd, hzo]
    simp only [P]
    wram_simp [hk, hzd, hzo, hzs, hread]
    simp only [Data.write_mem, Data.set_mem, show s₀ + k + 1 - s₀ = k + 1 by omega]
    exact ⟨by omega, by omega, hpre₁, hout₁⟩
  have hP : P (y.regs src) y := by
    refine ⟨by rw [hs], hstop, hone, by rw [hd, hs, Nat.sub_self, Nat.add_zero], ?_, ?_⟩
    · intro i hi
      rw [hs, Nat.sub_self] at hi
      exact absurd hi (Nat.not_lt_zero _)
    · intro a _
      rfl
  obtain ⟨z, hrun, ⟨-, -, -, hzd, hpre, hout⟩, -⟩ :=
    ExecWithin.loop_count P (fun _ hz => hz.2.1) hstep (by omega) hP
  rw [hs, show s₀ + n - s₀ = n by omega] at hrun
  simp only [show s₀ + n - s₀ = n by omega] at hzd hpre hout
  exact ⟨z, hrun, hzd, hpre, hout⟩

/-- **Extending a block in place.** If the block at `F` holds `A` and the block at `q`, at or after
the end of the block at `F`, holds `P`, the program appends the bits of `P` to the block at `F`,
which then holds `A ++ P`, and sets `frontier` to its end, within `6 P.length + 12`
instructions. Memory below `F` is unchanged. -/
theorem exec {w : ℕ} (x : Data 10) {A P : List Bool} {F q : ℕ}
    (hacc : x.regs acc = F) (hpb : x.regs pb = q)
    (hA : BitsHolds w x.mem F A) (hP : BitsHolds w x.mem q P) (hq : bitsEnd F A ≤ q)
    (hfit : Fits w (bitsEnd q P)) :
    ∃ y, ExecWithin w program x y (time P.length) ∧
      BitsHolds w y.mem F (A ++ P) ∧ y.regs frontier = bitsEnd F (A ++ P) ∧
      (∀ a < F, y.mem a = x.mem a) ∧ y.regs acc = F := by
  obtain ⟨hlA, hbA⟩ := hA
  obtain ⟨hlP, hbP⟩ := hP
  unfold bitsEnd at hq hfit
  have h1 : Fits w 1 := hfit.of_le (by omega)
  unfold program
  wram_exec [hacc, hpb, hlA, hlP]
  refine WP.name fun x₁ hx₁ => ?_
  obtain ⟨y₁, hrun₁, hy₁d, hpre₁, hout₁⟩ := copy_exec (w := w) x₁ (s₀ := q + 1)
    (d₀ := F + A.length + 1) (n := P.length) (e := fun j => (P.getD j false).toNat)
    (by subst hx₁; wram_simp [hpb]) (by subst hx₁; wram_simp [hpb, hlP])
    (by subst hx₁; wram_simp [hacc, hlA]) (by subst hx₁; wram_simp)
    (fun j hj => by subst hx₁; simpa [Nat.add_right_comm] using hbP j hj) (by omega)
    (hfit.of_le (by omega))
  have hy₁ (i : Fin 10) (hi : i = acc ∨ i = pb ∨ i = one ∨ i = len ∨ i = plen) :
      y₁.regs i = x₁.regs i :=
    hrun₁.regs_eq (by rcases hi with rfl | rfl | rfl | rfl | rfl <;> decide)
  have hy₁a : y₁.regs acc = F := by rw [hy₁ acc (by simp)]; subst hx₁; wram_simp [hacc]
  have hy₁l : y₁.regs len = A.length := by rw [hy₁ len (by simp)]; subst hx₁; wram_simp [hlA]
  have hy₁p : y₁.regs plen = P.length := by rw [hy₁ plen (by simp)]; subst hx₁; wram_simp [hlP]
  have hx₁m : x₁.mem = x.mem := by subst hx₁; rfl
  refine WP.of_execWithin hrun₁ ?_
  wram_exec [hy₁a, hy₁l, hy₁p, hy₁d]
  simp only [BitsHolds, bitsEnd, time, List.length_append]
  wram_simp [hy₁a, hy₁l, hy₁p, hy₁d]
  refine ⟨by omega, fun i hi => ?_, by omega, fun a ha => ?_⟩
  · rcases lt_or_ge i A.length with hiA | hiA
    · rw [hout₁ _ (by omega), hx₁m, hbA i hiA, List.getD_append _ _ _ _ hiA]
    · rw [show F + 1 + i = F + A.length + 1 + (i - A.length) by omega,
        hpre₁ _ (by omega), List.getD_append_right _ _ _ _ hiA]
  · simp only [Data.write_mem, Data.set_mem]
    rw [Function.update_of_ne (by omega), hout₁ _ (by omega), hx₁m]

/-- `Extend.exec` on any injectively chosen registers; the registers outside the bank keep their
values. -/
theorem exec_rename {r w : ℕ} (g : Fin 10 → Fin r) (hg : g.Injective) (x : Data r)
    {A P : List Bool} {F q : ℕ} (hacc : x.regs (g acc) = F) (hpb : x.regs (g pb) = q)
    (hA : BitsHolds w x.mem F A) (hP : BitsHolds w x.mem q P) (hq : bitsEnd F A ≤ q)
    (hfit : Fits w (bitsEnd q P)) :
    ∃ y, ExecWithin w (program.rename g) x y (time P.length) ∧
      BitsHolds w y.mem F (A ++ P) ∧ y.regs (g frontier) = bitsEnd F (A ++ P) ∧
      (∀ a < F, y.mem a = x.mem a) ∧ y.regs (g acc) = F ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec (x.comap g) hacc hpb hA hP hq hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, hframe⟩

end Extend

/-! ### Writing an integer matrix -/

namespace WriteMatrix

/-- Bank register `0`: `WriteInt.pa`, `Frame.pa`, `Extend.acc`. -/
abbrev b0 : Fin 31 := 0
/-- Bank register `1`: `WriteInt.frontier`, `Frame.frontier`, `Extend.pb`. -/
abbrev b1 : Fin 31 := 1
/-- Bank register `2`: `WriteInt.res`, `Frame.res`, `Extend.frontier`. -/
abbrev b2 : Fin 31 := 2
/-- Bank register `3`: `WriteInt.beta`. -/
abbrev b3 : Fin 31 := 3
/-- The integer table (preserved). -/
abbrev pt : Fin 31 := 18
/-- The radix `radix w` (preserved). -/
abbrev beta : Fin 31 := 19
/-- The first free address; on exit, the end of the result. -/
abbrev frontier : Fin 31 := 20
/-- The result: the address of the new bit block. -/
abbrev res : Fin 31 := 21
/-- Constant one. -/
abbrev one : Fin 31 := 22
/-- Constant zero. -/
abbrev zero : Fin 31 := 23
/-- The number of rows. -/
abbrev nr : Fin 31 := 24
/-- The number of columns. -/
abbrev nc : Fin 31 := 25
/-- The current row. -/
abbrev ii : Fin 31 := 26
/-- The current column. -/
abbrev jj : Fin 31 := 27
/-- The address of the pointer to the current entry. -/
abbrev slot : Fin 31 := 28
/-- The address of the code of the current row. -/
abbrev racc : Fin 31 := 29
/-- Scratch. -/
abbrev t : Fin 31 := 30

/-- One entry: write its code (`WriteInt`), frame it (`Frame`) and append the frame to the code of
the row (`Extend`). -/
def entryBody : Code .standard 31 := ram[
  t ← *slot; b0 ← t; b1 ← frontier; b3 ← beta;
  ⟪WriteInt.program.rename (natBank (by norm_num))⟫;
  t ← b2; frontier ← b1; b0 ← t; b1 ← frontier;
  ⟪Frame.program.rename (natBank (by norm_num))⟫;
  t ← b2; b0 ← racc; b1 ← t;
  ⟪Extend.program.rename (natBank (by norm_num))⟫;
  frontier ← b2; slot ← slot + one; jj ← jj + one ]

/-- One row: the code of its entries as an empty block extended entry by entry, then framed and
appended to the code of the matrix. -/
def rowBody : Code .standard 31 := ram[
  racc ← frontier; *racc ← zero; frontier ← frontier + one; jj ← #0;
  while jj < nc do [ ⟪entryBody⟫ ];
  b0 ← racc; b1 ← frontier;
  ⟪Frame.program.rename (natBank (by norm_num))⟫;
  t ← b2; b0 ← res; b1 ← t;
  ⟪Extend.program.rename (natBank (by norm_num))⟫;
  frontier ← b2; ii ← ii + one ]

/-- The code of the matrix, as an empty block extended row by row. -/
def program : Code .standard 31 := ram[
  one ← #1; zero ← #0; res ← frontier; *res ← zero; frontier ← frontier + one;
  nr ← *pt; t ← pt + one; nc ← *t; slot ← t + one; ii ← #0;
  while ii < nr do [ ⟪rowBody⟫ ] ]

/-- The instructions of one entry with a code of `le` bits. -/
def entryTime (le : ℕ) : ℕ := 31 * le + 65

/-- The instructions of one row with a code of `lr` bits. -/
def rowTime (lr : ℕ) : ℕ := 60 * lr + 48

/-- The instruction bound, for a code of `L` bits. -/
def time (L : ℕ) : ℕ := 50 * L + 12

/-- The memory used above the frontier, for a code of `L` bits. -/
def alloc (L : ℕ) : ℕ := 2 * L + 3

/-- The code of the first `jv` entries of row `iv`. -/
def rowCode {k l : ℕ} (M : Matrix (Fin k) (Fin l) ℤ) (iv jv : ℕ) : List Bool :=
  encList encIntBin (((matrixRows M).getD iv []).take jv)

/-- The code of the first `iv` rows. -/
def matCode {k l : ℕ} (M : Matrix (Fin k) (Fin l) ℤ) (iv : ℕ) : List Bool :=
  encList (encList encIntBin) ((matrixRows M).take iv)

/-- No entry has been written. -/
theorem rowCode_zero {k l : ℕ} (M : Matrix (Fin k) (Fin l) ℤ) (iv : ℕ) : rowCode M iv 0 = [] := by
  simp [rowCode]

/-- No row has been written. -/
theorem matCode_zero {k l : ℕ} (M : Matrix (Fin k) (Fin l) ℤ) : matCode M 0 = [] := by
  simp [matCode]

/-- One more entry: its framed code. -/
theorem rowCode_succ {k l : ℕ} (M : Matrix (Fin k) (Fin l) ℤ) {iv jv : ℕ} (hiv : iv < k)
    (hjv : jv < l) :
    rowCode M iv (jv + 1) =
      rowCode M iv jv ++ frame (encIntBin (((matrixRows M).getD iv []).getD jv 0)) :=
  encList_take_succ _ _ (by rw [length_getD_matrixRows M hiv]; exact hjv) 0

/-- One more row: the frame of the code of its entries. -/
theorem matCode_succ {k l : ℕ} (M : Matrix (Fin k) (Fin l) ℤ) {iv : ℕ} (hiv : iv < k) :
    matCode M (iv + 1) = matCode M iv ++ frame (rowCode M iv l) := by
  unfold matCode rowCode
  rw [encList_take_succ _ _ (by rw [length_matrixRows]; exact hiv) [],
    List.take_of_length_le (l := (matrixRows M).getD iv []) (by rw [length_getD_matrixRows M hiv])]

/-- All rows: the code of the matrix. -/
theorem matCode_full {k l : ℕ} (M : Matrix (Fin k) (Fin l) ℤ) :
    matCode M k = encIntMatrix k l M := by
  unfold matCode
  rw [List.take_of_length_le (by rw [length_matrixRows])]
  rfl

/-- The code of a prefix of a row is at most the code of the row. -/
theorem length_rowCode_le {k l : ℕ} (M : Matrix (Fin k) (Fin l) ℤ) (iv jv : ℕ) :
    (rowCode M iv jv).length ≤ (rowCode M iv l).length := by
  rcases Nat.lt_or_ge iv k with hiv | hiv
  · unfold rowCode
    rw [List.take_of_length_le (l := (matrixRows M).getD iv []) (i := l)
      (by rw [length_getD_matrixRows M hiv])]
    exact length_encList_take_le _ _ _
  · unfold rowCode
    rw [List.getD_eq_default _ _ (by rw [length_matrixRows]; exact hiv)]
    simp

/-- The code of the first rows is at most the code of the matrix. -/
theorem length_matCode_le {k l : ℕ} (M : Matrix (Fin k) (Fin l) ℤ) (iv : ℕ) :
    (matCode M iv).length ≤ (encIntMatrix k l M).length := by
  rw [← matCode_full]
  unfold matCode
  rw [List.take_of_length_le (l := matrixRows M) (i := k) (by rw [length_matrixRows])]
  exact length_encList_take_le _ _ _

/-- The invariant of the loop over the entries of row `iv`: `jv` entries done, relative to the
state `x₀` at the start of the loop. -/
def EntryInv (w : ℕ) {k l : ℕ} (M : Matrix (Fin k) (Fin l) ℤ) (iv : ℕ) (x₀ y : Data 31)
    (jv : ℕ) : Prop :=
  Frozen 18 [frontier, jj, slot, t] x₀ y ∧ y.regs jj = jv ∧ jv ≤ l ∧
    y.regs slot = x₀.regs slot + jv ∧
    BitsHolds w y.mem (x₀.regs racc) (rowCode M iv jv) ∧
    y.regs frontier = bitsEnd (x₀.regs racc) (rowCode M iv jv) ∧
    ∀ a < x₀.regs racc, y.mem a = x₀.mem a

/-- The bank registers differ from the registers from `18` on. -/
theorem bank_ne {q : Fin 31} (hq : 18 ≤ q.val) : q ≠ b0 ∧ q ≠ b1 ∧ q ≠ b2 ∧ q ≠ b3 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (intro h; rw [h] at hq; exact absurd hq (by decide))

/-- **One entry.** -/
theorem entry_step {w : ℕ} (hw : 2 ≤ w) {k l : ℕ} {M : Matrix (Fin k) (Fin l) ℤ} {F iv : ℕ}
    {x₀ : Data 31} (hiv : iv < k) (hM : IntMatrixAt w x₀.mem (x₀.regs pt) M F)
    (hbeta : x₀.regs beta = radix w) (hone : x₀.regs one = 1)
    (hracc : x₀.regs racc = bitsEnd F (matCode M iv))
    (hslot : x₀.regs slot = x₀.regs pt + 2 + iv * l)
    (hfit : Fits w (F + alloc (encIntMatrix k l M).length))
    (y : Data 31) {jv : ℕ} (hy : EntryInv w M iv x₀ y jv) (hj : jv < l) :
    ∃ z, ExecWithin w entryBody y z
        (entryTime (encIntBin (((matrixRows M).getD iv []).getD jv 0)).length) ∧
      EntryInv w M iv x₀ z (jv + 1) := by
  obtain ⟨hfz, hyj, -, hys, hR, hyF, hylo⟩ := hy
  obtain ⟨hsz, -, -, hcells⟩ := hM.cells
  obtain ⟨p, hp⟩ : ∃ p, x₀.regs pt = p := ⟨_, rfl⟩
  obtain ⟨Ra, hRa⟩ : ∃ a, x₀.regs racc = a := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z, ((matrixRows M).getD iv []).getD jv 0 = z := ⟨_, rfl⟩
  rw [hp] at hsz hcells hslot
  rw [hRa] at hracc hR hyF hylo
  rw [hz]
  have hRs := rowCode_succ M hiv hj
  rw [hz] at hRs
  have hRl := length_rowCode_le M iv (jv + 1)
  have hMs := matCode_succ M hiv
  have hMl := length_matCode_le M (iv + 1)
  have hE1 := one_le_length_encIntBin z
  have hRsl := congrArg List.length hRs
  have hMsl := congrArg List.length hMs
  simp only [List.length_append, length_frame] at hRsl hMsl
  unfold bitsEnd at hracc hyF
  unfold alloc at hfit
  have hidx : iv * l + jv < k * l := by
    have : iv * l + jv < (iv + 1) * l := by rw [Nat.succ_mul]; omega
    exact lt_of_lt_of_le this (Nat.mul_le_mul_right _ hiv)
  have hcell : y.mem (p + 2 + iv * l + jv) = x₀.mem (p + 2 + (iv * l + jv)) := by
    rw [hylo _ (by omega), Nat.add_assoc]
  obtain ⟨P, hP⟩ : ∃ P, x₀.mem (p + 2 + (iv * l + jv)) = P := ⟨_, rfl⟩
  rw [hP] at hcell
  have hzI : IntAt w x₀.mem P z F := by rw [← hP, ← hz]; exact hcells iv hiv jv hj
  simp only [EntryInv, hRa]
  obtain ⟨hzH, hzE⟩ := intHolds_of_intAt hzI
  have hyb : y.regs beta = radix w := (hfz beta (by decide) (by decide)).trans hbeta
  have hyo : y.regs one = 1 := (hfz one (by decide) (by decide)).trans hone
  have hyr : y.regs racc = Ra := (hfz racc (by decide) (by decide)).trans hRa
  have h1 : Fits w 1 := fits_one (by omega)
  unfold entryBody
  wram_exec [hys, hslot, hcell, hyF, hyb]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
  obtain ⟨f₁, hf₁⟩ : ∃ f, Ra + 1 + (rowCode M iv jv).length = f := ⟨_, rfl⟩
  have e₁ : y₁.regs b0 = P := by subst hy₁; wram_simp
  have e₂ : y₁.regs b1 = f₁ := by subst hy₁; wram_simp [hf₁]
  have e₃ : y₁.regs b3 = radix w := by subst hy₁; wram_simp
  have hzH₁ : IntHolds w y₁.mem P z := by
    rw [em₁]
    exact hzH.of_eqOn fun a _ ha => hylo a (by omega)
  wram_call (WriteInt.exec hw (y₁.comap (natBank (k := 18) (n := 31) (by norm_num)))
    (z := z) (f := f₁) e₃ e₂ (by show IntHolds w y₁.mem (y₁.regs b0) z; rw [e₁]; exact hzH₁)
    (by show intEnd w (y₁.regs b0) z ≤ f₁; rw [e₁]; omega)
    (hfit.of_le (by unfold WriteInt.alloc; omega)))
    renamed (natBank_injective _) with y₂ ⟨⟨hres₂, hE₂, hlo₂, hhi₂, hmem₂, -, -⟩, hout₂⟩
  have hres₂' : y₂.regs b2 = f₁ := hres₂
  have hE₂' : BitsHolds w y₂.mem f₁ (encIntBin z) := hE₂
  obtain ⟨F₂, hF₂⟩ : ∃ F, y₂.regs b1 = F := ⟨_, rfl⟩
  have hlo₂' : bitsEnd f₁ (encIntBin z) ≤ F₂ := hF₂ ▸ hlo₂
  have hhi₂' : F₂ ≤ f₁ + WriteInt.alloc (encIntBin z).length := hF₂ ▸ hhi₂
  have hmem₂' : ∀ a < f₁, y₂.mem a = y₁.mem a := hmem₂
  have g₂ : ∀ q : Fin 31, 18 ≤ q.val → y₂.regs q = y₁.regs q := fun q hq =>
    hout₂ q (natBank_ne _ hq)
  unfold bitsEnd at hlo₂'
  unfold WriteInt.alloc at hhi₂'
  wram_exec [hres₂', hF₂]
  refine WP.name fun y₃ hy₃ => ?_
  have e₄ : y₃.regs b0 = f₁ := by subst hy₃; wram_simp
  have e₅ : y₃.regs b1 = F₂ := by subst hy₃; wram_simp
  have em₃ : y₃.mem = y₂.mem := by subst hy₃; rfl
  wram_call (Frame.exec hw (y₃.comap (natBank (k := 9) (n := 31) (by norm_num)))
    (v := encIntBin z) (f := F₂) e₅
    (by show BitsHolds w y₃.mem (y₃.regs b0) _; rw [e₄, em₃]; exact hE₂')
    (by show bitsEnd (y₃.regs b0) _ ≤ F₂; rw [e₄]; unfold bitsEnd; omega)
    (hfit.of_le (by unfold Frame.alloc; omega)))
    renamed (natBank_injective _) with y₄ ⟨⟨hres₄, hFE₄, -, -, hmem₄, -⟩, hout₄⟩
  have hres₄' : y₄.regs b2 = F₂ := hres₄
  have hFE₄' : BitsHolds w y₄.mem F₂ (frame (encIntBin z)) := hFE₄
  have hmem₄' : ∀ a < F₂, y₄.mem a = y₃.mem a := hmem₄
  have g₄ : ∀ q : Fin 31, 18 ≤ q.val → y₄.regs q = y₃.regs q := fun q hq =>
    hout₄ q (natBank_ne _ (le_trans (by norm_num) hq))
  have hy₄r : y₄.regs racc = Ra := by
    rw [g₄ racc (by decide)]; subst hy₃; wram_simp
    rw [g₂ racc (by decide)]; subst hy₁; wram_simp [hyr]
  wram_exec [hres₄', hy₄r]
  refine WP.name fun y₅ hy₅ => ?_
  have e₆ : y₅.regs b0 = Ra := by subst hy₅; wram_simp
  have e₇ : y₅.regs b1 = F₂ := by subst hy₅; wram_simp
  have em₅ : y₅.mem = y₄.mem := by subst hy₅; rfl
  have hR₅ : BitsHolds w y₅.mem Ra (rowCode M iv jv) := by
    rw [em₅]
    refine hR.of_eqOn fun a _ ha => ?_
    unfold bitsEnd at ha
    rw [hmem₄' a (by omega), em₃, hmem₂' a (by omega), em₁]
  wram_call (Extend.exec (y₅.comap (natBank (k := 10) (n := 31) (by norm_num)))
    (A := rowCode M iv jv) (P := frame (encIntBin z)) (F := Ra) (q := F₂) e₆ e₇ hR₅
    (show BitsHolds w y₅.mem F₂ (frame (encIntBin z)) by rw [em₅]; exact hFE₄')
    (by unfold bitsEnd; omega)
    (hfit.of_le (by unfold bitsEnd; rw [length_frame]; omega)))
    renamed (natBank_injective _) with y₆ ⟨⟨hX₆, hfr₆, hmem₆, -⟩, hout₆⟩
  have hfr₆' : y₆.regs b2 = bitsEnd Ra (rowCode M iv jv ++ frame (encIntBin z)) := hfr₆
  have g₆ : ∀ q : Fin 31, 18 ≤ q.val → y₆.regs q = y₅.regs q := fun q hq =>
    hout₆ q (natBank_ne _ (le_trans (by norm_num) hq))
  have hy₆s : y₆.regs slot = p + 2 + iv * l + jv := by
    rw [g₆ slot (by decide)]; subst hy₅; wram_simp
    rw [g₄ slot (by decide)]; subst hy₃; wram_simp
    rw [g₂ slot (by decide)]; subst hy₁; wram_simp [hys, hslot]
  have hy₆j : y₆.regs jj = jv := by
    rw [g₆ jj (by decide)]; subst hy₅; wram_simp
    rw [g₄ jj (by decide)]; subst hy₃; wram_simp
    rw [g₂ jj (by decide)]; subst hy₁; wram_simp [hyj]
  have hy₆o : y₆.regs one = 1 := by
    rw [g₆ one (by decide)]; subst hy₅; wram_simp
    rw [g₄ one (by decide)]; subst hy₃; wram_simp
    rw [g₂ one (by decide)]; subst hy₁; wram_simp [hyo]
  have hf₃ : Fits w (p + 2 + iv * l + jv + 1) := hfit.of_le (by omega)
  have hlk : l ≤ k * l := Nat.le_mul_of_pos_left l (by omega)
  have hf₄ : Fits w (jv + 1) := hfit.of_le (by omega)
  wram_exec [hfr₆', hy₆s, hy₆j, hy₆o]
  refine ⟨?_, ?_, ?_, by omega, ?_, ?_, ?_, ?_⟩
  · simp only [Extend.time, Frame.time, WriteInt.time, entryTime, length_frame]
    omega
  · intro q hq hS
    have hS' := hS
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hS'
    obtain ⟨n₁, n₂, n₃, n₄⟩ := hS'
    obtain ⟨c₀, c₁, c₂, c₃⟩ := bank_ne hq
    wram_simp
    rw [g₆ q hq]; subst hy₅; wram_simp
    rw [g₄ q hq]; subst hy₃; wram_simp
    rw [g₂ q hq]; subst hy₁; wram_simp
    exact hfz q hq hS
  · wram_simp
  · wram_simp
    omega
  · wram_simp
    rw [hRs]
    exact hX₆
  · wram_simp
    rw [hRs]
  · intro a ha
    wram_simp
    rw [hmem₆ a ha, em₅, hmem₄' a (by omega), em₃, hmem₂' a (by omega), em₁, hylo a ha]

/-- **The entries of a row.** From the start of the loop over the entries of row `iv`, the loop
writes the code of the row. -/
theorem entries_exec {w : ℕ} (hw : 2 ≤ w) {k l : ℕ} {M : Matrix (Fin k) (Fin l) ℤ} {F iv : ℕ}
    {x₀ : Data 31} (hiv : iv < k) (hM : IntMatrixAt w x₀.mem (x₀.regs pt) M F)
    (hbeta : x₀.regs beta = radix w) (hone : x₀.regs one = 1) (hnc : x₀.regs nc = l)
    (hracc : x₀.regs racc = bitsEnd F (matCode M iv))
    (hslot : x₀.regs slot = x₀.regs pt + 2 + iv * l)
    (hfit : Fits w (F + alloc (encIntMatrix k l M).length))
    (hx₀ : EntryInv w M iv x₀ x₀ 0) :
    ∃ y, ExecWithin w (.loop (.lt jj nc) entryBody) x₀ y (40 * (rowCode M iv l).length + 2) ∧
      EntryInv w M iv x₀ y l := by
  obtain ⟨y, hrun, ⟨jv, hjv⟩, hc⟩ := ExecWithin.loop_potential (cond := .lt jj nc)
    (body := entryBody) (fun y => ∃ jv, EntryInv w M iv x₀ y jv)
    (fun y => 40 * ((rowCode M iv l).length - (rowCode M iv (y.regs jj)).length))
    (fun y ⟨jv, hy⟩ hc => by
      have hjl : jv < l := by
        rw [Cond.holds_lt, hy.2.1, (hy.1 nc (by decide) (by decide)).trans hnc] at hc
        exact hc
      obtain ⟨z, hz, hzI⟩ := entry_step hw hiv hM hbeta hone hracc hslot hfit y hy hjl
      refine ⟨z, _, hz, ⟨jv + 1, hzI⟩, ?_⟩
      rw [hy.2.1, hzI.2.1]
      have hRs := rowCode_succ M hiv hjl
      have hRl := length_rowCode_le M iv (jv + 1)
      have hRsl := congrArg List.length hRs
      simp only [List.length_append, length_frame] at hRsl
      have hE1 := one_le_length_encIntBin (((matrixRows M).getD iv []).getD jv 0)
      unfold entryTime
      omega)
    ⟨0, hx₀⟩
  have hjv' : jv = l := by
    rw [Cond.holds_lt, hjv.2.1, (hjv.1 nc (by decide) (by decide)).trans hnc] at hc
    have := hjv.2.2.1
    omega
  subst hjv'
  refine ⟨y, hrun.mono ?_, hjv⟩
  rw [hx₀.2.1, rowCode_zero]
  simp

/-- The invariant of the loop over the rows: `iv` rows done, relative to the state `x₀` at the
start of the loop. -/
def RowInv (w : ℕ) {k l : ℕ} (M : Matrix (Fin k) (Fin l) ℤ) (x₀ y : Data 31) (iv : ℕ) : Prop :=
  Frozen 18 [frontier, ii, jj, slot, racc, t] x₀ y ∧ y.regs ii = iv ∧ iv ≤ k ∧
    iv ≤ (matCode M iv).length ∧ y.regs slot = x₀.regs slot + iv * l ∧
    BitsHolds w y.mem (x₀.regs res) (matCode M iv) ∧
    y.regs frontier = bitsEnd (x₀.regs res) (matCode M iv) ∧
    ∀ a < x₀.regs res, y.mem a = x₀.mem a

/-- **One row.** -/
theorem row_step {w : ℕ} (hw : 2 ≤ w) {k l : ℕ} {M : Matrix (Fin k) (Fin l) ℤ} {F : ℕ}
    {x₀ : Data 31} (hM : IntMatrixAt w x₀.mem (x₀.regs pt) M F) (hres : x₀.regs res = F)
    (hbeta : x₀.regs beta = radix w) (hone : x₀.regs one = 1) (hzero : x₀.regs zero = 0)
    (hnc : x₀.regs nc = l) (hslot : x₀.regs slot = x₀.regs pt + 2)
    (hfit : Fits w (F + alloc (encIntMatrix k l M).length))
    (y : Data 31) {iv : ℕ} (hy : RowInv w M x₀ y iv) (hiv : iv < k) :
    ∃ z, ExecWithin w rowBody y z (rowTime (rowCode M iv l).length) ∧
      RowInv w M x₀ z (iv + 1) := by
  obtain ⟨hfz, hyi, -, hivl, hys, hMU, hyF, hylo⟩ := hy
  rw [hres] at hMU hyF hylo
  simp only [RowInv, hres]
  obtain ⟨hsz, -, -, -⟩ := hM.cells
  have hMs := matCode_succ M hiv
  have hMl := length_matCode_le M (iv + 1)
  have hMsl := congrArg List.length hMs
  simp only [List.length_append, length_frame] at hMsl
  unfold bitsEnd at hyF
  unfold alloc at hfit
  obtain ⟨Ra, hRa⟩ : ∃ a, F + 1 + (matCode M iv).length = a := ⟨_, rfl⟩
  rw [hRa] at hyF
  have hyz : y.regs zero = 0 := (hfz zero (by decide) (by decide)).trans hzero
  have hyo : y.regs one = 1 := (hfz one (by decide) (by decide)).trans hone
  have hyr : y.regs res = F := (hfz res (by decide) (by decide)).trans hres
  have h1 : Fits w 1 := fits_one (by omega)
  have hfR : Fits w (Ra + 1) := hfit.of_le (by omega)
  unfold rowBody
  wram_exec [hyF, hyz, hyo]
  refine WP.name fun x₁ hx₁ => ?_
  have hx₁m : x₁.mem = Function.update y.mem Ra 0 := by subst hx₁; rfl
  have hx₁I : EntryInv w M iv x₁ x₁ 0 := by
    refine ⟨fun _ _ _ => rfl, by subst hx₁; wram_simp, Nat.zero_le _, by simp, ?_, ?_,
      fun _ _ => rfl⟩
    · rw [rowCode_zero]
      refine ⟨?_, fun i hi => absurd hi (by simp)⟩
      subst hx₁
      wram_simp
      rfl
    · rw [rowCode_zero]
      subst hx₁
      wram_simp
      rfl
  have hx₁racc : x₁.regs racc = Ra := by subst hx₁; wram_simp
  have hx₁q : ∀ q : Fin 31, 18 ≤ q.val → q ∉ [frontier, ii, jj, slot, racc, t] →
      x₁.regs q = x₀.regs q := by
    intro q hq hS
    have hS' := hS
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hS'
    obtain ⟨n₁, n₂, n₃, n₄, n₅, n₆⟩ := hS'
    rw [← hfz q hq hS]
    subst hx₁
    wram_simp
  have hx₁s : x₁.regs slot = x₀.regs slot + iv * l := by subst hx₁; wram_simp [hys]
  have hx₁lo : ∀ a < F, x₁.mem a = x₀.mem a := fun a ha => by
    rw [hx₁m, Function.update_of_ne (by omega), hylo a ha]
  obtain ⟨y₂, hrun₂, hfz₂, hj₂, -, hs₂, hR₂, hF₂, hlo₂⟩ := entries_exec hw hiv
    (show IntMatrixAt w x₁.mem (x₁.regs pt) M F by
      rw [hx₁q pt (by decide) (by decide)]
      exact hM.mono_mem hx₁lo)
    (by rw [hx₁q beta (by decide) (by decide), hbeta])
    (by rw [hx₁q one (by decide) (by decide), hone])
    (by rw [hx₁q nc (by decide) (by decide), hnc])
    (by rw [hx₁racc]; unfold bitsEnd; omega)
    (by rw [hx₁s, hx₁q pt (by decide) (by decide), hslot])
    (by unfold alloc; exact hfit) hx₁I
  rw [hx₁racc] at hR₂ hF₂ hlo₂
  refine WP.of_execWithin hrun₂ ?_
  have hy₂racc : y₂.regs racc = Ra := (hfz₂ racc (by decide) (by decide)).trans hx₁racc
  obtain ⟨F₂, hF₂'⟩ : ∃ F, Ra + 1 + (rowCode M iv l).length = F := ⟨_, rfl⟩
  unfold bitsEnd at hF₂
  rw [hF₂'] at hF₂
  have hRl : (rowCode M iv l).length ≤ (matCode M (iv + 1)).length := by omega
  wram_exec [hy₂racc, hF₂]
  refine WP.name fun y₃ hy₃ => ?_
  have e₁ : y₃.regs b0 = Ra := by subst hy₃; wram_simp
  have e₂ : y₃.regs b1 = F₂ := by subst hy₃; wram_simp
  have em₃ : y₃.mem = y₂.mem := by subst hy₃; rfl
  wram_call (Frame.exec hw (y₃.comap (natBank (k := 9) (n := 31) (by norm_num)))
    (v := rowCode M iv l) (f := F₂) e₂
    (by show BitsHolds w y₃.mem (y₃.regs b0) _; rw [e₁, em₃]; exact hR₂)
    (by show bitsEnd (y₃.regs b0) _ ≤ F₂; rw [e₁]; unfold bitsEnd; omega)
    (hfit.of_le (by unfold Frame.alloc; omega)))
    renamed (natBank_injective _) with y₄ ⟨⟨hres₄, hFR₄, -, -, hmem₄, -⟩, hout₄⟩
  have hres₄' : y₄.regs b2 = F₂ := hres₄
  have hFR₄' : BitsHolds w y₄.mem F₂ (frame (rowCode M iv l)) := hFR₄
  have hmem₄' : ∀ a < F₂, y₄.mem a = y₃.mem a := hmem₄
  have g₄ : ∀ q : Fin 31, 18 ≤ q.val → y₄.regs q = y₃.regs q := fun q hq =>
    hout₄ q (natBank_ne _ (le_trans (by norm_num) hq))
  have hy₄r : y₄.regs res = F := by
    rw [g₄ res (by decide)]; subst hy₃; wram_simp
    rw [hfz₂ res (by decide) (by decide), hx₁q res (by decide) (by decide), hres]
  wram_exec [hres₄', hy₄r]
  refine WP.name fun y₅ hy₅ => ?_
  have e₃ : y₅.regs b0 = F := by subst hy₅; wram_simp
  have e₄ : y₅.regs b1 = F₂ := by subst hy₅; wram_simp
  have em₅ : y₅.mem = y₄.mem := by subst hy₅; rfl
  have hMU₅ : BitsHolds w y₅.mem F (matCode M iv) := by
    rw [em₅]
    refine hMU.of_eqOn fun a _ ha => ?_
    unfold bitsEnd at ha
    rw [hmem₄' a (by omega), em₃, hlo₂ a (by omega), hx₁m, Function.update_of_ne (by omega)]
  wram_call (Extend.exec (y₅.comap (natBank (k := 10) (n := 31) (by norm_num)))
    (A := matCode M iv) (P := frame (rowCode M iv l)) (F := F) (q := F₂) e₃ e₄ hMU₅
    (show BitsHolds w y₅.mem F₂ (frame (rowCode M iv l)) by rw [em₅]; exact hFR₄')
    (by unfold bitsEnd; omega)
    (hfit.of_le (by unfold bitsEnd; rw [length_frame]; omega)))
    renamed (natBank_injective _) with y₆ ⟨⟨hX₆, hfr₆, hmem₆, -⟩, hout₆⟩
  have hfr₆' : y₆.regs b2 = bitsEnd F (matCode M iv ++ frame (rowCode M iv l)) := hfr₆
  have g₆ : ∀ q : Fin 31, 18 ≤ q.val → y₆.regs q = y₅.regs q := fun q hq =>
    hout₆ q (natBank_ne _ (le_trans (by norm_num) hq))
  have hy₆i : y₆.regs ii = iv := by
    rw [g₆ ii (by decide)]; subst hy₅; wram_simp
    rw [g₄ ii (by decide)]; subst hy₃; wram_simp
    rw [hfz₂ ii (by decide) (by decide)]; subst hx₁; wram_simp [hyi]
  have hy₆o : y₆.regs one = 1 := by
    rw [g₆ one (by decide)]; subst hy₅; wram_simp
    rw [g₄ one (by decide)]; subst hy₃; wram_simp
    rw [hfz₂ one (by decide) (by decide), hx₁q one (by decide) (by decide), hone]
  have hfi : Fits w (iv + 1) := hfit.of_le (by omega)
  wram_exec [hfr₆', hy₆i, hy₆o]
  refine ⟨?_, ?_, by wram_simp, by omega, by omega, ?_, ?_, ?_, ?_⟩
  · simp only [Extend.time, Frame.time, rowTime, length_frame]
    omega
  · intro q hq hS
    have hS' := hS
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hS'
    obtain ⟨n₁, n₂, n₃, n₄, n₅, n₆⟩ := hS'
    obtain ⟨c₀, c₁, c₂, c₃⟩ := bank_ne hq
    wram_simp
    rw [g₆ q hq]; subst hy₅; wram_simp
    rw [g₄ q hq]; subst hy₃; wram_simp
    rw [hfz₂ q hq (by simp [n₁, n₃, n₄, n₆]), hx₁q q hq hS]
  · wram_simp
    rw [g₆ slot (by decide)]; subst hy₅; wram_simp
    rw [g₄ slot (by decide)]; subst hy₃; wram_simp
    rw [hs₂, hx₁s, Nat.succ_mul]
    omega
  · wram_simp
    rw [hMs]
    exact hX₆
  · wram_simp
    rw [hMs]
  · intro a ha
    wram_simp
    rw [hmem₆ a ha, em₅, hmem₄' a (by omega), em₃, hlo₂ a (by omega), hx₁m,
      Function.update_of_ne (by omega), hylo a ha]

/-- **The rows.** From the start of the loop over the rows, the loop writes the code of the
matrix. -/
theorem rows_exec {w : ℕ} (hw : 2 ≤ w) {k l : ℕ} {M : Matrix (Fin k) (Fin l) ℤ} {F : ℕ}
    {x₀ : Data 31} (hM : IntMatrixAt w x₀.mem (x₀.regs pt) M F) (hres : x₀.regs res = F)
    (hbeta : x₀.regs beta = radix w) (hone : x₀.regs one = 1) (hzero : x₀.regs zero = 0)
    (hnr : x₀.regs nr = k) (hnc : x₀.regs nc = l) (hslot : x₀.regs slot = x₀.regs pt + 2)
    (hfit : Fits w (F + alloc (encIntMatrix k l M).length)) (hx₀ : RowInv w M x₀ x₀ 0) :
    ∃ y, ExecWithin w (.loop (.lt ii nr) rowBody) x₀ y
        (50 * (encIntMatrix k l M).length + 2) ∧ RowInv w M x₀ y k := by
  obtain ⟨y, hrun, ⟨iv, hiv⟩, hc⟩ := ExecWithin.loop_potential (cond := .lt ii nr)
    (body := rowBody) (fun y => ∃ iv, RowInv w M x₀ y iv)
    (fun y => 50 * ((encIntMatrix k l M).length - (matCode M (y.regs ii)).length))
    (fun y ⟨iv, hy⟩ hc => by
      have hik : iv < k := by
        rw [Cond.holds_lt, hy.2.1, (hy.1 nr (by decide) (by decide)).trans hnr] at hc
        exact hc
      obtain ⟨z, hz, hzI⟩ := row_step hw hM hres hbeta hone hzero hnc hslot hfit y hy hik
      refine ⟨z, _, hz, ⟨iv + 1, hzI⟩, ?_⟩
      rw [hy.2.1, hzI.2.1]
      have hMs := matCode_succ M hik
      have hMl := length_matCode_le M (iv + 1)
      have hMsl := congrArg List.length hMs
      simp only [List.length_append, length_frame] at hMsl
      unfold rowTime
      omega)
    ⟨0, hx₀⟩
  have hiv' : iv = k := by
    rw [Cond.holds_lt, hiv.2.1, (hiv.1 nr (by decide) (by decide)).trans hnr] at hc
    have := hiv.2.2.1
    omega
  subst hiv'
  refine ⟨y, hrun.mono ?_, hiv⟩
  rw [hx₀.2.1, matCode_zero]
  simp

/-- **Writing an integer matrix.** For `w ≥ 2`, an integer table at `pt` holding the matrix
`M : Matrix (Fin k) (Fin l) ℤ` below the frontier `f` (`IntMatrixAt`), the radix in `beta`, and
`f + alloc L` fitting a word for the length `L` of the code `encIntMatrix k l M`, the program
writes the bit block of `encIntMatrix k l M` at `f`, leaves `f` in `res` and the end of the block
in `frontier`, within `time L = 50 L + 12` instructions. Memory below `f` is unchanged; scratch
lies in `[f, f + alloc L)`. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 31) {k l : ℕ} {M : Matrix (Fin k) (Fin l) ℤ}
    {f : ℕ} (hbeta : x.regs beta = radix w) (hf : x.regs frontier = f)
    (hpt : IntMatrixAt w x.mem (x.regs pt) M f)
    (hfit : Fits w (f + alloc (encIntMatrix k l M).length)) :
    ∃ y, ExecWithin w program x y (time (encIntMatrix k l M).length) ∧
      y.regs res = f ∧ BitsHolds w y.mem f (encIntMatrix k l M) ∧
      y.regs frontier = bitsEnd f (encIntMatrix k l M) ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs beta = radix w ∧ y.regs pt = x.regs pt := by
  obtain ⟨p, hp⟩ : ∃ p, x.regs pt = p := ⟨_, rfl⟩
  have hpt' := hpt
  rw [hp] at hpt'
  obtain ⟨hsz, hk, hl, -⟩ := hpt'.cells
  have hfit' := hfit
  unfold alloc at hfit'
  have h1 : Fits w 1 := fits_one (by omega)
  have hf1 : Fits w (f + 1) := hfit'.of_le (by omega)
  have hp2 : Fits w (p + 2) := hfit'.of_le (by omega)
  unfold program
  wram_exec [hf, hp, hk, hl]
  refine WP.name fun x₀ hx₀ => ?_
  have hx₀m : x₀.mem = Function.update x.mem f 0 := by subst hx₀; rfl
  have hx₀lo : ∀ a < f, x₀.mem a = x.mem a := fun a ha => by
    rw [hx₀m, Function.update_of_ne (by omega)]
  have hx₀res : x₀.regs res = f := by subst hx₀; wram_simp [hf]
  have hx₀pt : x₀.regs pt = p := by subst hx₀; wram_simp [hp]
  have hx₀I : RowInv w M x₀ x₀ 0 := by
    refine ⟨fun _ _ _ => rfl, by subst hx₀; wram_simp, Nat.zero_le _, Nat.zero_le _, by simp, ?_,
      ?_, fun _ _ => rfl⟩
    · rw [matCode_zero, hx₀res]
      refine ⟨?_, fun i hi => absurd hi (by simp)⟩
      rw [hx₀m, Function.update_self]
      rfl
    · rw [matCode_zero, hx₀res]
      subst hx₀
      wram_simp [hf]
      rfl
  obtain ⟨y, hrun, hfzy, hyi, -, -, -, hyB, hyF, hylo⟩ := rows_exec hw
    (show IntMatrixAt w x₀.mem (x₀.regs pt) M f by rw [hx₀pt]; exact hpt'.mono_mem hx₀lo)
    hx₀res (by subst hx₀; wram_simp [hbeta]) (by subst hx₀; wram_simp)
    (by subst hx₀; wram_simp) (by subst hx₀; wram_simp) (by subst hx₀; wram_simp)
    (by subst hx₀; wram_simp [hp]) hfit hx₀I
  rw [hx₀res, matCode_full] at hyB hyF
  rw [hx₀res] at hylo
  refine WP.of_execWithin hrun ?_
  refine ⟨?_, ?_, hyB, hyF, fun a ha => by rw [hylo a ha, hx₀lo a ha], ?_, ?_⟩
  · unfold time
    omega
  · rw [hfzy res (by decide) (by decide), hx₀res]
  · rw [hfzy beta (by decide) (by decide)]
    subst hx₀
    wram_simp [hbeta]
  · rw [hfzy pt (by decide) (by decide), hx₀pt, hp]

/-- `WriteMatrix.exec` on any injectively chosen registers; the registers outside the bank keep
their values. -/
theorem exec_rename {r w : ℕ} (g : Fin 31 → Fin r) (hg : g.Injective) (hw : 2 ≤ w) (x : Data r)
    {k l : ℕ} {M : Matrix (Fin k) (Fin l) ℤ} {f : ℕ} (hbeta : x.regs (g beta) = radix w)
    (hf : x.regs (g frontier) = f) (hpt : IntMatrixAt w x.mem (x.regs (g pt)) M f)
    (hfit : Fits w (f + alloc (encIntMatrix k l M).length)) :
    ∃ y, ExecWithin w (program.rename g) x y (time (encIntMatrix k l M).length) ∧
      y.regs (g res) = f ∧ BitsHolds w y.mem f (encIntMatrix k l M) ∧
      y.regs (g frontier) = bitsEnd f (encIntMatrix k l M) ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs (g beta) = radix w ∧
      y.regs (g pt) = x.regs (g pt) ∧ ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hbeta hf hpt hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, hframe⟩

end WriteMatrix

/-! ### Printing the answer -/

/-- An answer in memory: the flag `0` for `none`; the flag `1`, an integer table at `pu` holding
`U` and a list of integer tables at `ps` holding `S`, all below `f`, for `some (U, S)`. -/
def AnswerAt (w : ℕ) (m : ℕ → ℕ) (flag pu ps : ℕ) {n n' : ℕ} : Answer n n' → ℕ → Prop
  | none, _ => flag = 0
  | some (U, S), f => flag = 1 ∧ IntMatrixAt w m pu U f ∧ IntMatrixListAt w m ps S f

namespace PrintAnswer

/-- Bank register `0`: `Frame.pa`, `Extend.acc`. -/
abbrev b0 : Fin 43 := 0
/-- Bank register `1`: `Frame.frontier`, `Extend.pb`. -/
abbrev b1 : Fin 43 := 1
/-- Bank register `2`: `Frame.res`, `Extend.frontier`. -/
abbrev b2 : Fin 43 := 2
/-- `WriteMatrix.pt` in the bank. -/
abbrev wPt : Fin 43 := 18
/-- `WriteMatrix.beta` in the bank. -/
abbrev wBeta : Fin 43 := 19
/-- `WriteMatrix.frontier` in the bank. -/
abbrev wFrontier : Fin 43 := 20
/-- `WriteMatrix.res` in the bank. -/
abbrev wRes : Fin 43 := 21
/-- The flag: `0` for `none`, `1` for `some` (preserved). -/
abbrev flag : Fin 43 := 31
/-- The integer table of `U` (preserved). -/
abbrev pu : Fin 43 := 32
/-- The list of the tables of `S` (preserved). -/
abbrev ps : Fin 43 := 33
/-- The radix `radix w` (preserved). -/
abbrev beta : Fin 43 := 34
/-- The first free address; on exit, the end of the result. -/
abbrev frontier : Fin 43 := 35
/-- The result: the address of the new bit block. -/
abbrev res : Fin 43 := 36
/-- Constant one. -/
abbrev one : Fin 43 := 37
/-- Constant zero. -/
abbrev zero : Fin 43 := 38
/-- The number of matrices of `S` written. -/
abbrev kk : Fin 43 := 39
/-- The length of `S`. -/
abbrev ns : Fin 43 := 40
/-- The address of the pointer to the next matrix of `S`. -/
abbrev sp : Fin 43 := 41
/-- The table of the matrix to write; scratch. -/
abbrev t : Fin 43 := 42

/-- Write the code of the matrix whose table is in `t` (`WriteMatrix`), frame it (`Frame`) and
append the frame to the output block at `res` (`Extend`). -/
def matBody : Code .standard 43 := ram[
  wPt ← t; wFrontier ← frontier; wBeta ← beta;
  ⟪WriteMatrix.program.rename (natBank (by norm_num))⟫;
  t ← wRes; frontier ← wFrontier; b0 ← t; b1 ← frontier;
  ⟪Frame.program.rename (natBank (by norm_num))⟫;
  t ← b2; b0 ← res; b1 ← t;
  ⟪Extend.program.rename (natBank (by norm_num))⟫;
  frontier ← b2 ]

/-- One matrix of `S`. -/
def sBody : Code .standard 43 := ram[ t ← *sp; ⟪matBody⟫; sp ← sp + one; kk ← kk + one ]

/-- The empty block for `none`; for `some (U, S)`, the block `[true]` extended by the frame of
the code of `U` and by the frames of the codes of the matrices of `S`. -/
def program : Code .standard 43 := ram[
  one ← #1; zero ← #0; res ← frontier;
  if flag = zero then [ *res ← zero; frontier ← frontier + one ]
  else [
    *res ← one; t ← res + one; *t ← one; frontier ← t + one;
    t ← pu; ⟪matBody⟫;
    ns ← *ps; sp ← ps + one; kk ← #0;
    while kk < ns do [ ⟪sBody⟫ ] ] ]

/-- The instructions of `matBody`, for a matrix code of `L` bits. -/
def matTime (L : ℕ) : ℕ := 70 * L + 56

/-- The instruction bound, for an output of `L` bits. -/
def time (L : ℕ) : ℕ := 64 * L + 80

/-- The memory used above the frontier, for an output of `L` bits. -/
def alloc (L : ℕ) : ℕ := 2 * L + 4

/-- The bank registers differ from the registers from `31` on. -/
theorem bank_ne {q : Fin 43} (hq : 31 ≤ q.val) :
    q ≠ b0 ∧ q ≠ b1 ∧ q ≠ b2 ∧ q ≠ wPt ∧ q ≠ wBeta ∧ q ≠ wFrontier ∧ q ≠ wRes := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (intro h; rw [h] at hq; exact absurd hq (by decide))

/-- **One matrix.** From an output block `O` at `F` ending at the frontier, `matBody` extends it
by the frame of the code of the matrix whose table is in `t`. -/
theorem mat_exec {w : ℕ} (hw : 2 ≤ w) {k l : ℕ} {M : Matrix (Fin k) (Fin l) ℤ} {F : ℕ}
    {O : List Bool} (y : Data 43) (ht : IntMatrixAt w y.mem (y.regs t) M F)
    (hres : y.regs res = F) (hO : BitsHolds w y.mem F O)
    (hF : y.regs frontier = bitsEnd F O) (hbeta : y.regs beta = radix w)
    (hfit : Fits w (bitsEnd F O + 3 * (encIntMatrix k l M).length + 3)) :
    ∃ z, ExecWithin w matBody y z (matTime (encIntMatrix k l M).length) ∧
      BitsHolds w z.mem F (O ++ frame (encIntMatrix k l M)) ∧
      z.regs frontier = bitsEnd F (O ++ frame (encIntMatrix k l M)) ∧
      (∀ a < F, z.mem a = y.mem a) ∧
      ∀ q : Fin 43, 31 ≤ q.val → q ≠ t → q ≠ frontier → z.regs q = y.regs q := by
  obtain ⟨F₀, hF₀⟩ : ∃ a, bitsEnd F O = a := ⟨_, rfl⟩
  rw [hF₀] at hF hfit
  have hFF₀ : F < F₀ := by rw [← hF₀]; unfold bitsEnd; omega
  obtain ⟨P, hP⟩ : ∃ P, y.regs t = P := ⟨_, rfl⟩
  rw [hP] at ht
  unfold matBody
  wram_exec [hF, hbeta, hP]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
  have e₁ : y₁.regs wPt = P := by subst hy₁; wram_simp
  have e₂ : y₁.regs wFrontier = F₀ := by subst hy₁; wram_simp
  have e₃ : y₁.regs wBeta = radix w := by subst hy₁; wram_simp
  wram_call (WriteMatrix.exec hw (y₁.comap (natBank (k := 31) (n := 43) (by norm_num)))
    (M := M) (f := F₀) e₃ e₂
    (by show IntMatrixAt w y₁.mem (y₁.regs wPt) M F₀; rw [e₁, em₁]; exact ht.mono hFF₀.le)
    (hfit.of_le (by unfold WriteMatrix.alloc; omega)))
    renamed (natBank_injective _) with y₂ ⟨⟨hres₂, hB₂, hfr₂, hmem₂, -, -⟩, hout₂⟩
  have hres₂' : y₂.regs wRes = F₀ := hres₂
  have hB₂' : BitsHolds w y₂.mem F₀ (encIntMatrix k l M) := hB₂
  have hfr₂' : y₂.regs wFrontier = F₀ + 1 + (encIntMatrix k l M).length := hfr₂
  have hmem₂' : ∀ a < F₀, y₂.mem a = y₁.mem a := hmem₂
  have g₂ : ∀ q : Fin 43, 31 ≤ q.val → y₂.regs q = y₁.regs q := fun q hq =>
    hout₂ q (natBank_ne _ hq)
  wram_exec [hres₂', hfr₂']
  refine WP.name fun y₃ hy₃ => ?_
  have em₃ : y₃.mem = y₂.mem := by subst hy₃; rfl
  have e₄ : y₃.regs b0 = F₀ := by subst hy₃; wram_simp
  have e₅ : y₃.regs b1 = F₀ + 1 + (encIntMatrix k l M).length := by subst hy₃; wram_simp
  wram_call (Frame.exec hw (y₃.comap (natBank (k := 9) (n := 43) (by norm_num)))
    (v := encIntMatrix k l M) (f := F₀ + 1 + (encIntMatrix k l M).length) e₅
    (by show BitsHolds w y₃.mem (y₃.regs b0) _; rw [e₄, em₃]; exact hB₂')
    (by show bitsEnd (y₃.regs b0) _ ≤ _; rw [e₄]; unfold bitsEnd; omega)
    (hfit.of_le (by unfold Frame.alloc; omega)))
    renamed (natBank_injective _) with y₄ ⟨⟨hres₄, hFR₄, -, -, hmem₄, -⟩, hout₄⟩
  have hres₄' : y₄.regs b2 = F₀ + 1 + (encIntMatrix k l M).length := hres₄
  have hFR₄' : BitsHolds w y₄.mem (F₀ + 1 + (encIntMatrix k l M).length)
      (frame (encIntMatrix k l M)) := hFR₄
  have hmem₄' : ∀ a < F₀ + 1 + (encIntMatrix k l M).length, y₄.mem a = y₃.mem a := hmem₄
  have g₄ : ∀ q : Fin 43, 31 ≤ q.val → y₄.regs q = y₃.regs q := fun q hq =>
    hout₄ q (natBank_ne _ (le_trans (by norm_num) hq))
  have hy₄r : y₄.regs res = F := by
    rw [g₄ res (by decide)]; subst hy₃; wram_simp
    rw [g₂ res (by decide)]; subst hy₁; wram_simp [hres]
  wram_exec [hres₄', hy₄r]
  refine WP.name fun y₅ hy₅ => ?_
  have em₅ : y₅.mem = y₄.mem := by subst hy₅; rfl
  have e₆ : y₅.regs b0 = F := by subst hy₅; wram_simp
  have e₇ : y₅.regs b1 = F₀ + 1 + (encIntMatrix k l M).length := by subst hy₅; wram_simp
  have hO₅ : BitsHolds w y₅.mem F O := by
    rw [em₅]
    refine hO.of_eqOn fun a _ ha => ?_
    rw [hF₀] at ha
    rw [hmem₄' a (by omega), em₃, hmem₂' a ha, em₁]
  wram_call (Extend.exec (y₅.comap (natBank (k := 10) (n := 43) (by norm_num)))
    (A := O) (P := frame (encIntMatrix k l M)) (F := F)
    (q := F₀ + 1 + (encIntMatrix k l M).length) e₆ e₇ hO₅
    (show BitsHolds w y₅.mem _ (frame (encIntMatrix k l M)) by rw [em₅]; exact hFR₄')
    (by rw [hF₀]; omega)
    (hfit.of_le (by unfold bitsEnd; rw [length_frame]; omega)))
    renamed (natBank_injective _) with y₆ ⟨⟨hX₆, hfr₆, hmem₆, -⟩, hout₆⟩
  have hfr₆' : y₆.regs b2 = bitsEnd F (O ++ frame (encIntMatrix k l M)) := hfr₆
  have g₆ : ∀ q : Fin 43, 31 ≤ q.val → y₆.regs q = y₅.regs q := fun q hq =>
    hout₆ q (natBank_ne _ (le_trans (by norm_num) hq))
  wram_exec [hfr₆']
  refine ⟨?_, hX₆, by wram_simp, fun a ha => ?_, fun q hq n₁ n₂ => ?_⟩
  · simp only [Extend.time, Frame.time, WriteMatrix.time, matTime, length_frame]
    omega
  · wram_simp
    rw [hmem₆ a ha, em₅, hmem₄' a (by omega), em₃, hmem₂' a (by omega), em₁]
  · obtain ⟨c₀, c₁, c₂, c₃, c₄, c₅, c₆⟩ := bank_ne hq
    wram_simp
    rw [g₆ q hq]; subst hy₅; wram_simp
    rw [g₄ q hq]; subst hy₃; wram_simp
    rw [g₂ q hq]; subst hy₁; wram_simp

/-- The output after the first `kv` matrices of `S`. -/
def outPrefix {n n' : ℕ} (U : Matrix (Fin n') (Fin n) ℤ) (S : List (Matrix (Fin n) (Fin n) ℤ))
    (kv : ℕ) : List Bool :=
  true :: (frame (encIntMatrix n' n U) ++ encList (encIntMatrix n n) (S.take kv))

/-- After all matrices of `S`: the code of the answer. -/
theorem outPrefix_full {n n' : ℕ} (U : Matrix (Fin n') (Fin n) ℤ)
    (S : List (Matrix (Fin n) (Fin n) ℤ)) :
    outPrefix U S S.length = encAnswer n n' (some (U, S)) := by
  simp [outPrefix, encAnswer]

/-- One more matrix of `S`: the frame of its code. -/
theorem outPrefix_succ {n n' : ℕ} (U : Matrix (Fin n') (Fin n) ℤ)
    (S : List (Matrix (Fin n) (Fin n) ℤ)) {kv : ℕ} (hk : kv < S.length) :
    outPrefix U S (kv + 1) = outPrefix U S kv ++ frame (encIntMatrix n n S[kv]) := by
  simp only [outPrefix, encList_take_succ _ _ hk 0, List.getD_eq_getElem _ _ hk,
    List.cons_append, List.append_assoc]

/-- The output so far is at most the code of the answer. -/
theorem length_outPrefix_le {n n' : ℕ} (U : Matrix (Fin n') (Fin n) ℤ)
    (S : List (Matrix (Fin n) (Fin n) ℤ)) (kv : ℕ) :
    (outPrefix U S kv).length ≤ (encAnswer n n' (some (U, S))).length := by
  rw [← outPrefix_full]
  simp only [outPrefix, List.length_cons, List.length_append]
  have := length_encList_take_le (encIntMatrix n n) S kv
  rw [List.take_of_length_le (l := S) (i := S.length) le_rfl]
  omega

/-- The invariant of the loop over `S`: `kv` matrices written, relative to the state `x₀` at the
start of the loop. -/
def SInv (w : ℕ) {n n' : ℕ} (U : Matrix (Fin n') (Fin n) ℤ)
    (S : List (Matrix (Fin n) (Fin n) ℤ)) (x₀ y : Data 43) (kv : ℕ) : Prop :=
  IOAux.Frozen 31 [frontier, kk, sp, t] x₀ y ∧ y.regs kk = kv ∧ kv ≤ S.length ∧
    y.regs sp = x₀.regs sp + kv ∧
    BitsHolds w y.mem (x₀.regs res) (outPrefix U S kv) ∧
    y.regs frontier = bitsEnd (x₀.regs res) (outPrefix U S kv) ∧
    ∀ a < x₀.regs res, y.mem a = x₀.mem a

/-- **One matrix of `S`.** -/
theorem s_step {w : ℕ} (hw : 2 ≤ w) {n n' : ℕ} {U : Matrix (Fin n') (Fin n) ℤ}
    {S : List (Matrix (Fin n) (Fin n) ℤ)} {f : ℕ} {x₀ : Data 43}
    (hS : IntMatrixListAt w x₀.mem (x₀.regs ps) S f) (hres : x₀.regs res = f)
    (hbeta : x₀.regs beta = radix w) (hone : x₀.regs one = 1)
    (hsp : x₀.regs sp = x₀.regs ps + 1)
    (hfit : Fits w (f + alloc (encAnswer n n' (some (U, S))).length))
    (y : Data 43) {kv : ℕ} (hy : SInv w U S x₀ y kv) (hk : kv < S.length) :
    ∃ z, ExecWithin w sBody y z (matTime (encIntMatrix n n S[kv]).length + 3) ∧
      SInv w U S x₀ z (kv + 1) := by
  obtain ⟨hfz, hyk, -, hys, hO, hyF, hylo⟩ := hy
  rw [hres] at hO hyF hylo
  simp only [SInv, hres]
  obtain ⟨hpsf, -, hcells⟩ := hS
  obtain ⟨q₀, hq₀⟩ : ∃ q, x₀.regs ps = q := ⟨_, rfl⟩
  rw [hq₀] at hpsf hcells hsp
  obtain ⟨P, hP⟩ : ∃ P, x₀.mem (q₀ + 1 + kv) = P := ⟨_, rfl⟩
  have hSk := hcells kv hk
  rw [hP] at hSk
  have hcell : y.mem (q₀ + 1 + kv) = P := by rw [hylo _ (by omega), hP]
  have hyb : y.regs beta = radix w := (hfz beta (by decide) (by decide)).trans hbeta
  have hyo : y.regs one = 1 := (hfz one (by decide) (by decide)).trans hone
  have hyr : y.regs res = f := (hfz res (by decide) (by decide)).trans hres
  have hOs := outPrefix_succ U S hk
  have hOl := length_outPrefix_le U S (kv + 1)
  have hOsl := congrArg List.length hOs
  simp only [List.length_append, length_frame] at hOsl
  unfold alloc at hfit
  unfold sBody
  wram_exec [hys, hsp, hcell]
  refine WP.name fun y₁ hy₁ => ?_
  obtain ⟨z₁, hrun₁, hB₁, hF₁, hmem₁, hfz₁⟩ := mat_exec hw (M := S[kv]) (F := f)
    (O := outPrefix U S kv) y₁
    (by subst hy₁; wram_simp; exact (hSk.mono_mem fun a ha => (hylo a ha)).mono le_rfl)
    (by subst hy₁; wram_simp [hyr]) (by subst hy₁; exact hO) (by subst hy₁; wram_simp [hyF])
    (by subst hy₁; wram_simp [hyb]) (hfit.of_le (by unfold bitsEnd; omega))
  refine WP.of_execWithin hrun₁ ?_
  have hz₁s : z₁.regs sp = q₀ + 1 + kv := by
    rw [hfz₁ sp (by decide) (by decide) (by decide)]; subst hy₁; wram_simp [hys, hsp]
  have hz₁k : z₁.regs kk = kv := by
    rw [hfz₁ kk (by decide) (by decide) (by decide)]; subst hy₁; wram_simp [hyk]
  have hz₁o : z₁.regs one = 1 := by
    rw [hfz₁ one (by decide) (by decide) (by decide)]; subst hy₁; wram_simp [hyo]
  have hfs : Fits w (q₀ + 1 + kv + 1) := hfit.of_le (by omega)
  have hfk : Fits w (kv + 1) := hfit.of_le (by omega)
  wram_exec [hz₁s, hz₁k, hz₁o]
  refine ⟨?_, by wram_simp, by omega, ?_, ?_, ?_, ?_⟩
  · intro q hq hS
    have hS' := hS
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hS'
    obtain ⟨n₁, n₂, n₃, n₄⟩ := hS'
    wram_simp
    rw [hfz₁ q hq n₄ n₁]
    subst hy₁
    wram_simp
    exact hfz q hq hS
  · wram_simp
    rw [hsp]
    omega
  · wram_simp
    rw [hOs]
    exact hB₁
  · wram_simp
    rw [hOs, hF₁]
  · intro a ha
    wram_simp
    rw [hmem₁ a ha]
    subst hy₁
    exact hylo a ha

/-- **The matrices of `S`.** -/
theorem s_exec {w : ℕ} (hw : 2 ≤ w) {n n' : ℕ} {U : Matrix (Fin n') (Fin n) ℤ}
    {S : List (Matrix (Fin n) (Fin n) ℤ)} {f : ℕ} {x₀ : Data 43}
    (hS : IntMatrixListAt w x₀.mem (x₀.regs ps) S f) (hres : x₀.regs res = f)
    (hbeta : x₀.regs beta = radix w) (hone : x₀.regs one = 1)
    (hsp : x₀.regs sp = x₀.regs ps + 1) (hns : x₀.regs ns = S.length)
    (hfit : Fits w (f + alloc (encAnswer n n' (some (U, S))).length))
    (hx₀ : SInv w U S x₀ x₀ 0) :
    ∃ y, ExecWithin w (.loop (.lt kk ns) sBody) x₀ y
        (64 * ((encAnswer n n' (some (U, S))).length - (outPrefix U S 0).length) + 2) ∧
      SInv w U S x₀ y S.length := by
  obtain ⟨y, hrun, ⟨kv, hkv⟩, hc⟩ := ExecWithin.loop_potential (cond := .lt kk ns)
    (body := sBody) (fun y => ∃ kv, SInv w U S x₀ y kv)
    (fun y => 64 * ((encAnswer n n' (some (U, S))).length - (outPrefix U S (y.regs kk)).length))
    (fun y ⟨kv, hy⟩ hc => by
      have hk : kv < S.length := by
        rw [Cond.holds_lt, hy.2.1, (hy.1 ns (by decide) (by decide)).trans hns] at hc
        exact hc
      obtain ⟨z, hz, hzI⟩ := s_step hw hS hres hbeta hone hsp hfit y hy hk
      refine ⟨z, _, hz, ⟨kv + 1, hzI⟩, ?_⟩
      rw [hy.2.1, hzI.2.1]
      have hOs := outPrefix_succ U S hk
      have hOl := length_outPrefix_le U S (kv + 1)
      have hOsl := congrArg List.length hOs
      simp only [List.length_append, length_frame] at hOsl
      unfold matTime
      omega)
    ⟨0, hx₀⟩
  have hkv' : kv = S.length := by
    rw [Cond.holds_lt, hkv.2.1, (hkv.1 ns (by decide) (by decide)).trans hns] at hc
    have := hkv.2.2.1
    omega
  subst hkv'
  refine ⟨y, hrun.mono ?_, hkv⟩
  rw [hx₀.2.1]

/-- **Printing the answer.** For `w ≥ 2`, an answer `ans` represented by the flag in `flag` and
the tables at `pu` and `ps` below the frontier `f` (`AnswerAt`), the radix in `beta`, and
`f + alloc L` fitting a word for the length `L` of the code `encAnswer n n' ans`, the program
writes the bit block of `encAnswer n n' ans` at `f`, leaves `f` in `res` and the end of the block
in `frontier`, within `time L = 64 L + 80` instructions. Memory below `f` is unchanged; scratch
lies in `[f, f + alloc L)`. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 43) {n n' : ℕ} {ans : Answer n n'} {f : ℕ}
    (hbeta : x.regs beta = radix w) (hf : x.regs frontier = f)
    (hans : AnswerAt w x.mem (x.regs flag) (x.regs pu) (x.regs ps) ans f)
    (hfit : Fits w (f + alloc (encAnswer n n' ans).length)) :
    ∃ y, ExecWithin w program x y (time (encAnswer n n' ans).length) ∧
      y.regs res = f ∧ BitsHolds w y.mem f (encAnswer n n' ans) ∧
      y.regs frontier = bitsEnd f (encAnswer n n' ans) ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs beta = radix w := by
  have h1 : Fits w 1 := fits_one (by omega)
  cases ans with
  | none =>
    have hfl : x.regs flag = 0 := hans
    have he : encAnswer n n' none = [] := rfl
    rw [he] at hfit ⊢
    unfold alloc at hfit
    have hf1 : Fits w (f + 1) := hfit.of_le (by simp)
    unfold program
    wram_exec [hf, hfl]
    refine ⟨by wram_simp, ⟨by wram_simp; rfl, fun i hi => absurd hi (by simp)⟩,
      by wram_simp; rfl, fun a ha => ?_, by wram_simp [hbeta]⟩
    simp only [Data.set_mem, Data.write_mem]
    rw [Function.update_of_ne (by omega)]
  | some p =>
    obtain ⟨U, S⟩ := p
    obtain ⟨hfl, hU, hS⟩ := hans
    have hO0 : outPrefix U S 0 = [true] ++ frame (encIntMatrix n' n U) := by simp [outPrefix]
    have hO0l := length_outPrefix_le U S 0
    rw [hO0] at hO0l
    simp only [List.length_append, List.length_cons, List.length_nil, length_frame] at hO0l
    have hfit' := hfit
    unfold alloc at hfit'
    have hf2 : Fits w (f + 1 + 1) := hfit'.of_le (by omega)
    obtain ⟨pS, hpS⟩ : ∃ p, x.regs ps = p := ⟨_, rfl⟩
    rw [hpS] at hS
    have hSl := hS
    obtain ⟨hpsf, hlenS, -⟩ := hSl
    have hfps : Fits w (pS + 1) := hfit'.of_le (by omega)
    unfold program
    wram_exec [hf, hfl]
    refine WP.name fun x₀ hx₀ => ?_
    have hx₀m : ∀ a < f, x₀.mem a = x.mem a := fun a ha => by
      subst hx₀
      simp only [Data.set_mem, Data.write_mem]
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    obtain ⟨z₁, hrun₁, hB₁, hF₁, hmem₁, hfz₁⟩ := mat_exec hw (M := U) (F := f) (O := [true]) x₀
      (by
        rw [show x₀.regs t = x.regs pu by subst hx₀; wram_simp]
        exact hU.mono_mem hx₀m)
      (by subst hx₀; wram_simp) (by
        refine ⟨by subst hx₀; wram_simp; rfl, fun i hi => ?_⟩
        rw [show i = 0 by simpa using hi]
        subst hx₀
        wram_simp
        rfl)
      (by subst hx₀; wram_simp; rfl) (by subst hx₀; wram_simp [hbeta])
      (hfit'.of_le (by unfold bitsEnd; simp only [List.length_cons, List.length_nil]; omega))
    refine WP.of_execWithin hrun₁ ?_
    have hz₁r : z₁.regs res = f := by
      rw [hfz₁ res (by decide) (by decide) (by decide)]; subst hx₀; wram_simp
    have hz₁p : z₁.regs ps = pS := by
      rw [hfz₁ ps (by decide) (by decide) (by decide)]; subst hx₀; wram_simp [hpS]
    have hz₁m : z₁.mem pS = S.length := by
      rw [hmem₁ pS (by omega), hx₀m pS (by omega), hlenS]
    have hz₁o : z₁.regs one = 1 := by
      rw [hfz₁ one (by decide) (by decide) (by decide)]; subst hx₀; wram_simp
    wram_exec [hz₁p, hz₁m, hz₁o]
    refine WP.name fun x₁ hx₁ => ?_
    have hx₁m : x₁.mem = z₁.mem := by subst hx₁; rfl
    have hx₁lo : ∀ a < f, x₁.mem a = x.mem a := fun a ha => by
      rw [hx₁m, hmem₁ a ha, hx₀m a ha]
    have hx₁r : x₁.regs res = f := by subst hx₁; wram_simp [hz₁r]
    have hx₁b : x₁.regs beta = radix w := by
      subst hx₁; wram_simp
      rw [hfz₁ beta (by decide) (by decide) (by decide)]; subst hx₀; wram_simp [hbeta]
    have hx₁p : x₁.regs ps = pS := by subst hx₁; wram_simp [hz₁p]
    obtain ⟨y, hrun, hfzy, -, -, -, hyB, hyF, hylo⟩ := s_exec hw (U := U) (S := S) (f := f)
      (x₀ := x₁) (by rw [hx₁p]; exact hS.mono_mem hx₁lo) hx₁r hx₁b
      (by subst hx₁; wram_simp [hz₁o]) (by subst hx₁; wram_simp [hz₁p])
      (by subst hx₁; wram_simp) hfit
      ⟨fun _ _ _ => rfl, by subst hx₁; wram_simp, Nat.zero_le _, by simp,
        by rw [hx₁r, hO0, hx₁m]; exact hB₁, by rw [hx₁r, hO0]; subst hx₁; wram_simp [hF₁],
        fun _ _ => rfl⟩
    rw [hx₁r, outPrefix_full] at hyB hyF
    rw [hx₁r] at hylo
    refine WP.of_execWithin hrun ?_
    refine ⟨?_, ?_, hyB, hyF, fun a ha => by rw [hylo a ha, hx₁lo a ha], ?_⟩
    · rw [hO0]
      simp only [List.length_append, List.length_cons, List.length_nil, length_frame, matTime,
        time]
      omega
    · rw [hfzy res (by decide) (by decide), hx₁r]
    · rw [hfzy beta (by decide) (by decide), hx₁b]

/-- `PrintAnswer.exec` on any injectively chosen registers; the registers outside the bank keep
their values. -/
theorem exec_rename {r w : ℕ} (g : Fin 43 → Fin r) (hg : g.Injective) (hw : 2 ≤ w) (x : Data r)
    {n n' : ℕ} {ans : Answer n n'} {f : ℕ} (hbeta : x.regs (g beta) = radix w)
    (hf : x.regs (g frontier) = f)
    (hans : AnswerAt w x.mem (x.regs (g flag)) (x.regs (g pu)) (x.regs (g ps)) ans f)
    (hfit : Fits w (f + alloc (encAnswer n n' ans).length)) :
    ∃ y, ExecWithin w (program.rename g) x y (time (encAnswer n n' ans).length) ∧
      y.regs (g res) = f ∧ BitsHolds w y.mem f (encAnswer n n' ans) ∧
      y.regs (g frontier) = bitsEnd f (encAnswer n n' ans) ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs (g beta) = radix w ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hbeta hf hans hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, hframe⟩

end PrintAnswer

/-! ### The output convention of the headline statement -/

/-- **Returning a bit block.** If a structured program `c` runs from `x` to `y` within `T`
instructions and `y` holds the bit block of `u` at the address in register `out`, with
`out + u.length` fitting a word, then `c.program out`, which ends with `halt out`, returns the bit
string `u`, one bit per word (`bitWords u`), within `T + 1` instructions (`ExecutesList`, which
counts the final `halt`). -/
theorem executesList_of_bitsHolds {r w T : ℕ} {c : Code .standard r} {x y : Data r} {out : Fin r}
    {u : List Bool} (hc : ExecWithin w c x y T) (hy : BitsHolds w y.mem (y.regs out) u)
    (hfit : Fits w (y.regs out + u.length)) :
    ∃ steps ≤ T + 1, ExecutesList w (c.program out) ⟨0, x⟩ (bitWords u) steps := by
  obtain ⟨n, hn, he⟩ := hc
  have hl : outputList y.mem (y.regs out) = bitWords u := hy.outputList_eq
  have := he.executesList out (by rw [hl]; simpa [bitWords] using hfit)
  rw [hl] at this
  exact ⟨n + 1, by omega, this⟩

/-- **Printing the answer as the last stage.** If a program `pre` runs from the initial data on
`input` to data `x` within `T₀` instructions, and `x` holds an answer `ans` in the registers `g` of
`PrintAnswer` as required by `PrintAnswer.exec`, then `pre` followed by `PrintAnswer.program` (on
the registers `g`) and `halt` on the result register returns `bitWords (encAnswer n n' ans)` in the
sense of `ExecutesList`, within `T₀ + PrintAnswer.time L + 1` instructions for `L` the length of
`encAnswer n n' ans`. This is the output clause of `CompactLatticeIsomorphismTheorem`. -/
theorem PrintAnswer.executesList {r w T₀ : ℕ} (g : Fin 43 → Fin r) (hg : g.Injective)
    (hw : 2 ≤ w) {pre : Code .standard r} {input : List ℕ} {x : Data r} {n n' : ℕ}
    {ans : Answer n n'} {f : ℕ} (hpre : ExecWithin w pre (Data.init input) x T₀)
    (hbeta : x.regs (g PrintAnswer.beta) = radix w) (hf : x.regs (g PrintAnswer.frontier) = f)
    (hans : AnswerAt w x.mem (x.regs (g PrintAnswer.flag)) (x.regs (g PrintAnswer.pu))
      (x.regs (g PrintAnswer.ps)) ans f)
    (hfit : Fits w (f + PrintAnswer.alloc (encAnswer n n' ans).length)) :
    ∃ steps ≤ T₀ + PrintAnswer.time (encAnswer n n' ans).length + 1,
      ExecutesList w ((pre.seq (PrintAnswer.program.rename g)).program (g PrintAnswer.res))
        (State.init input) (bitWords (encAnswer n n' ans)) steps := by
  obtain ⟨y, hy, hres, hB, -, -, -, -⟩ := PrintAnswer.exec_rename g hg hw x hbeta hf hans hfit
  rw [← hres] at hB
  exact executesList_of_bitsHolds (hpre.seq hy) hB
    (hfit.of_le (by rw [hres]; unfold PrintAnswer.alloc; omega))

/-! ### Parsing a square rational matrix -/

/-- A rational record at `e`: the cells `e` and `e + 1` point to the integer block of `q.num` at
`e + 2` and to the number block of `q.den` right after it (the rational block `RatHolds` of `q` at
`e + 2`), all below `F`. It is a `RatAt` (`RecAt.ratAt`) that depends only on the cells in
`[e, F)`. -/
def RecAt (w : ℕ) (mem : ℕ → ℕ) (e : ℕ) (q : ℚ) (F : ℕ) : Prop :=
  mem e = e + 2 ∧ mem (e + 1) = intEnd w (e + 2) q.num ∧ RatHolds w mem (e + 2) q ∧
    ratEnd w (e + 2) q ≤ F

namespace RecAt

variable {w : ℕ} {mem mem' : ℕ → ℕ} {e F : ℕ} {q : ℚ}

/-- **Frame.** A record depends only on the cells in `[e, F)`. -/
theorem frame (h : RecAt w mem e q F) (hm : ∀ a, e ≤ a → a < F → mem' a = mem a) :
    RecAt w mem' e q F := by
  obtain ⟨h₀, h₁, hR, hE⟩ := h
  have hE' := hE
  unfold ratEnd intEnd blockEnd at hE'
  refine ⟨by rw [hm e le_rfl (by omega), h₀], by rw [hm (e + 1) (by omega) (by omega), h₁],
    hR.of_eqOn fun a ha ha' => hm a (by omega) (lt_of_lt_of_le ha' hE), hE⟩

/-- Raising the bound keeps a record valid. -/
theorem mono (h : RecAt w mem e q F) {F' : ℕ} (hF : F ≤ F') : RecAt w mem e q F' :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.trans hF⟩

/-- A record is a rational of `Numbers.lean`. -/
theorem ratAt (h : RecAt w mem e q F) : RatAt w mem e q F := by
  obtain ⟨h₀, h₁, ⟨⟨hs, hN⟩, hD⟩, hE⟩ := h
  have hE' := hE
  unfold ratEnd intEnd blockEnd at hE'
  refine ⟨by omega, ?_, ?_⟩
  · rw [h₀]
    exact ⟨by rw [hs, toNat_decide_lt_zero], hN, by unfold blockEnd; omega⟩
  · rw [h₁]
    exact ⟨hD, hE⟩

end RecAt

namespace ParseMatrix

/-- Bank register `0`: `Unframe.pa`, `ReadRat.pa`. -/
abbrev b0 : Fin 33 := 0
/-- Bank register `1`: `Unframe.pos`, `ReadRat.pos`. -/
abbrev b1 : Fin 33 := 1
/-- Bank register `2`: `Unframe.frontier`, `ReadRat.frontier`. -/
abbrev b2 : Fin 33 := 2
/-- Bank register `3`: `Unframe.res`, `ReadRat.res`. -/
abbrev b3 : Fin 33 := 3
/-- Bank register `4`: `ReadRat.beta`. -/
abbrev b4 : Fin 33 := 4
/-- The bit block holding the code (preserved). -/
abbrev pa : Fin 33 := 18
/-- The position of the next row in the code. -/
abbrev pos : Fin 33 := 19
/-- The radix `radix w` (preserved). -/
abbrev beta : Fin 33 := 20
/-- The first free address. -/
abbrev frontier : Fin 33 := 21
/-- The result: the address of the matrix. -/
abbrev res : Fin 33 := 22
/-- Constant one. -/
abbrev one : Fin 33 := 23
/-- The length of the bit block (preserved). -/
abbrev stop : Fin 33 := 24
/-- The address of the next pointer cell of the matrix. -/
abbrev slot : Fin 33 := 25
/-- The number of rows read. -/
abbrev cnt : Fin 33 := 26
/-- The bit block of the current row. -/
abbrev rp : Fin 33 := 27
/-- The position of the next entry in the row. -/
abbrev rpos : Fin 33 := 28
/-- The length of the row block. -/
abbrev rstop : Fin 33 := 29
/-- The address of the record of the current entry. -/
abbrev e : Fin 33 := 30
/-- Scratch. -/
abbrev t : Fin 33 := 31
/-- Scratch. -/
abbrev t2 : Fin 33 := 32

/-- One entry: unframe its code from the row block (`Unframe`), reserve the two cells of its
record, read the rational after them (`ReadRat`), fill the record and store its address in the
next pointer cell. -/
def entryBody : Code .standard 33 := ram[
  b0 ← rp; b1 ← rpos; b2 ← frontier;
  ⟪Unframe.program.rename (natBank (by norm_num))⟫;
  rpos ← b1; t ← b3; frontier ← b2;
  e ← frontier; frontier ← frontier + one; frontier ← frontier + one;
  b0 ← t; b1 ← #0; b2 ← frontier; b4 ← beta;
  ⟪ReadRat.program.rename (natBank (by norm_num))⟫;
  frontier ← b2; t ← b3;
  *e ← t; t ← t + one; t2 ← *t; t ← t + one; t ← t + t2;
  t2 ← e + one; *t2 ← t; *slot ← e; slot ← slot + one ]

/-- One row: unframe its code (`Unframe`) and read its entries. -/
def rowBody : Code .standard 33 := ram[
  b0 ← pa; b1 ← pos; b2 ← frontier;
  ⟪Unframe.program.rename (natBank (by norm_num))⟫;
  rp ← b3; pos ← b1; frontier ← b2; rpos ← #0; rstop ← *rp;
  while rpos < rstop do [ ⟪entryBody⟫ ];
  cnt ← cnt + one ]

/-- Reserve the header and one pointer cell per bit of the code, read the rows, and write the
number of rows as the numbers of rows and of columns. -/
def program : Code .standard 33 := ram[
  one ← #1; res ← frontier; stop ← *pa; t ← stop - pos; t ← t + one; t ← t + one;
  frontier ← frontier + t; slot ← res + one; slot ← slot + one; cnt ← #0;
  while pos < stop do [ ⟪rowBody⟫ ];
  *res ← cnt; t ← res + one; *t ← cnt ]

/-- The instructions of one entry with a code of `lq` bits. -/
def entryTime (lq : ℕ) : ℕ := 20 * lq + 49

/-- The instructions of one row with a code of `lr` bits. -/
def rowTime (lr : ℕ) : ℕ := 28 * lr + 24

/-- The instruction bound, for a code of `L` bits. -/
def time (L : ℕ) : ℕ := 26 * L + 15

/-- The memory used, for a code of `L` bits. -/
def alloc (L : ℕ) : ℕ := 3 * L + 2

/-- The bank registers differ from the registers from `18` on. -/
theorem bank_ne {q : Fin 33} (hq : 18 ≤ q.val) :
    q ≠ b0 ∧ q ≠ b1 ∧ q ≠ b2 ∧ q ≠ b3 ∧ q ≠ b4 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (intro h; rw [h] at hq; exact absurd hq (by decide))

/-- The entry `(i, j)` of the matrix, through its rows. -/
def ent {m : ℕ} (M : Matrix (Fin m) (Fin m) ℚ) (i j : ℕ) : ℚ :=
  ((matrixRows M).getD i []).getD j 0

/-- The pointer cell `idx` of the matrix at `f₀` points to a record of `q` at or above `lo`,
below `F`. -/
def Done (w : ℕ) (mem : ℕ → ℕ) (f₀ lo idx : ℕ) (q : ℚ) (F : ℕ) : Prop :=
  lo ≤ mem (f₀ + 2 + idx) ∧ RecAt w mem (mem (f₀ + 2 + idx)) q F

/-- The invariant of the loop over the entries of row `r`: `c` entries done, relative to the state
`x₁` at the start of the loop. The pointer cells of the matrix at `f₀` start at `f₀ + 2`, and the
records lie at or above `lo`. -/
def EntryInv (w : ℕ) {m : ℕ} (M : Matrix (Fin m) (Fin m) ℚ) (r f₀ lo : ℕ) (x₁ y : Data 33)
    (c : ℕ) : Prop :=
  IOAux.Frozen 18 [rpos, frontier, e, t, t2, slot] x₁ y ∧
    y.regs rpos = (encList encRat (((matrixRows M).getD r []).take c)).length ∧ c ≤ m ∧
    y.regs slot = x₁.regs slot + c ∧
    x₁.regs frontier ≤ y.regs frontier ∧
    y.regs frontier ≤ x₁.regs frontier + 2 * y.regs rpos ∧
    (∀ a < x₁.regs frontier, ¬(x₁.regs slot ≤ a ∧ a < x₁.regs slot + c) →
      y.mem a = x₁.mem a) ∧
    ∀ j < c, Done w y.mem f₀ lo (r * m + j) (ent M r j) (y.regs frontier)

/-- **One entry.** -/
theorem entry_step {w : ℕ} (hw : 2 ≤ w) {m : ℕ} {M : Matrix (Fin m) (Fin m) ℚ} {r f₀ lo : ℕ}
    {x₁ : Data 33} (hr : r < m) (hslot : x₁.regs slot = f₀ + 2 + r * m)
    (hslo : f₀ + 2 + r * m + m ≤ lo) (hlo : lo ≤ x₁.regs rp)
    (hrp : BitsHolds w x₁.mem (x₁.regs rp) (encList encRat ((matrixRows M).getD r [])))
    (hrpf : bitsEnd (x₁.regs rp) (encList encRat ((matrixRows M).getD r [])) ≤
      x₁.regs frontier)
    (hbeta : x₁.regs beta = radix w) (hone : x₁.regs one = 1)
    (hfit : Fits w (x₁.regs frontier + 2 * (encList encRat ((matrixRows M).getD r [])).length))
    (y : Data 33) {c : ℕ} (hy : EntryInv w M r f₀ lo x₁ y c) (hc : c < m) :
    ∃ z, ExecWithin w entryBody y z (entryTime (encRat (ent M r c)).length) ∧
      EntryInv w M r f₀ lo x₁ z (c + 1) := by
  obtain ⟨hfz, hyp, -, hys, hF₁le, hFle, hmem, hdone⟩ := hy
  obtain ⟨ρ, hρ⟩ : ∃ ρ, (matrixRows M).getD r [] = ρ := ⟨_, rfl⟩
  rw [hρ] at hrp hrpf hfit hyp
  simp only [EntryInv, hρ]
  have hρl : ρ.length = m := by rw [← hρ]; exact length_getD_matrixRows M hr
  obtain ⟨q, hq⟩ : ∃ q, ent M r c = q := ⟨_, rfl⟩
  have hqρ : ρ.getD c 0 = q := by rw [← hq, ent, hρ]
  rw [hq]
  obtain ⟨Rp, hRp⟩ : ∃ a, x₁.regs rp = a := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ a, x₁.regs frontier = a := ⟨_, rfl⟩
  obtain ⟨s₀, hs₀⟩ : ∃ a, x₁.regs slot = a := ⟨_, rfl⟩
  rw [hRp] at hrp hrpf hlo
  rw [hX] at hrpf hfit hF₁le hFle hmem ⊢
  rw [hs₀] at hslot hys hmem ⊢
  obtain ⟨P, hP⟩ : ∃ a, y.regs rpos = a := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ a, y.regs frontier = a := ⟨_, rfl⟩
  rw [hP] at hyp hFle
  rw [hF] at hF₁le hFle hdone
  have hdrop : (encList encRat ρ).drop P = frame (encRat q) ++ encList encRat (ρ.drop (c + 1)) := by
    rw [hyp, drop_encList_take, encList_drop_eq _ _ (by omega) 0, hqρ]
  have hsucc : (encList encRat (ρ.take (c + 1))).length = P + (2 * (encRat q).length + 1) := by
    rw [encList_take_succ _ _ (by omega) 0, hqρ, List.length_append, length_frame, hyp]
  have hle : (encList encRat (ρ.take (c + 1))).length ≤ (encList encRat ρ).length :=
    length_encList_take_le _ _ _
  have hq4 := Turing.MultiTapeTM.four_le_length_encRat q
  unfold bitsEnd at hrpf
  have hyb : y.regs beta = radix w := (hfz beta (by decide) (by decide)).trans hbeta
  have hyo : y.regs one = 1 := (hfz one (by decide) (by decide)).trans hone
  have hyr : y.regs rp = Rp := (hfz rp (by decide) (by decide)).trans hRp
  have h1 : Fits w 1 := fits_one (by omega)
  unfold entryBody
  wram_exec [hyr, hP, hF]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
  have hR₁ : BitsHolds w y₁.mem Rp (encList encRat ρ) := by
    rw [em₁]
    refine hrp.of_eqOn fun a ha ha' => hmem a (by unfold bitsEnd at ha'; omega) (by omega)
  have e₀ : y₁.regs b0 = Rp := by subst hy₁; wram_simp
  have e₁ : y₁.regs b1 = P := by subst hy₁; wram_simp
  have e₂ : y₁.regs b2 = F := by subst hy₁; wram_simp
  wram_call (Unframe.exec hw (y₁.comap (natBank (k := 9) (n := 33) (by norm_num)))
    (u := encList encRat ρ) (v := encRat q) (rest := encList encRat (ρ.drop (c + 1)))
    (i := P) (f := F) e₂ e₁
    (by show BitsHolds w y₁.mem (y₁.regs b0) _; rw [e₀]; exact hR₁)
    (by show bitsEnd (y₁.regs b0) _ ≤ F; rw [e₀]; unfold bitsEnd; omega)
    hdrop (hfit.of_le (by unfold Unframe.alloc; omega)))
    renamed (natBank_injective _) with y₂ ⟨⟨hres₂, hE₂, hlo₂, hhi₂, hpos₂, hmem₂, -⟩, hout₂⟩
  have hres₂' : y₂.regs b3 = F := hres₂
  have hE₂' : BitsHolds w y₂.mem F (encRat q) := hE₂
  obtain ⟨F₁, hF₁⟩ : ∃ a, y₂.regs b2 = a := ⟨_, rfl⟩
  have hlo₂' : bitsEnd F (encRat q) ≤ F₁ := hF₁ ▸ hlo₂
  have hhi₂' : F₁ ≤ F + Unframe.alloc (encRat q).length := hF₁ ▸ hhi₂
  have hpos₂' : y₂.regs b1 = P + 2 * (encRat q).length + 1 := hpos₂
  have hmem₂' : ∀ a < F, y₂.mem a = y₁.mem a := hmem₂
  have g₂ : ∀ q : Fin 33, 18 ≤ q.val → y₂.regs q = y₁.regs q := fun q hq =>
    hout₂ q (natBank_ne _ (le_trans (by norm_num) hq))
  unfold bitsEnd at hlo₂'
  unfold Unframe.alloc at hhi₂'
  have hy₂o : y₂.regs one = 1 := by rw [g₂ one (by decide)]; subst hy₁; wram_simp [hyo]
  have hy₂b : y₂.regs beta = radix w := by rw [g₂ beta (by decide)]; subst hy₁; wram_simp [hyb]
  have hf₂ : Fits w (F₁ + 1 + 1) := hfit.of_le (by omega)
  wram_exec [hpos₂', hres₂', hF₁, hy₂o, hy₂b]
  refine WP.name fun y₃ hy₃ => ?_
  have em₃ : y₃.mem = y₂.mem := by subst hy₃; rfl
  have e₃ : y₃.regs b0 = F := by subst hy₃; wram_simp
  have e₄ : y₃.regs b1 = 0 := by subst hy₃; wram_simp
  have e₅ : y₃.regs b2 = F₁ + 1 + 1 := by subst hy₃; wram_simp
  have e₆ : y₃.regs b4 = radix w := by subst hy₃; wram_simp
  wram_call (ReadRat.exec hw (y₃.comap (natBank (k := 18) (n := 33) (by norm_num)))
    (u := encRat q) (i := 0) (f := F₁ + 1 + 1) (q := q) e₆ e₅ e₄
    (by show BitsHolds w y₃.mem (y₃.regs b0) _; rw [e₃, em₃]; exact hE₂')
    (by show bitsEnd (y₃.regs b0) _ ≤ _; rw [e₃]; unfold bitsEnd; omega)
    List.drop_zero (hfit.of_le (by unfold ReadRat.alloc; omega)))
    renamed (natBank_injective _) with y₄ ⟨⟨hres₄, hQ₄, hlo₄, hhi₄, hmem₄, -, -, -⟩, hout₄⟩
  have hres₄' : y₄.regs b3 = F₁ + 1 + 1 := hres₄
  have hQ₄' : RatHolds w y₄.mem (F₁ + 1 + 1) q := hQ₄
  obtain ⟨F₂, hF₂⟩ : ∃ a, y₄.regs b2 = a := ⟨_, rfl⟩
  have hlo₄' : ratEnd w (F₁ + 1 + 1) q ≤ F₂ := hF₂ ▸ hlo₄
  have hhi₄' : F₂ ≤ F₁ + 1 + 1 + ReadRat.alloc (encRat q).length := hF₂ ▸ hhi₄
  have hmem₄' : ∀ a < F₁ + 1 + 1, y₄.mem a = y₃.mem a := hmem₄
  have g₄ : ∀ q : Fin 33, 18 ≤ q.val → y₄.regs q = y₃.regs q := fun q hq =>
    hout₄ q (natBank_ne _ hq)
  unfold ReadRat.alloc at hhi₄'
  have hdl : y₄.mem (F₁ + 1 + 1 + 1) = digitLen w q.num.natAbs := hQ₄'.1.2.1
  have hiE : intEnd w (F₁ + 1 + 1) q.num = F₁ + 1 + 1 + 1 + 1 + digitLen w q.num.natAbs := rfl
  have hrE : ratEnd w (F₁ + 1 + 1) q =
      intEnd w (F₁ + 1 + 1) q.num + 1 + digitLen w q.den := rfl
  have hy₄e : y₄.regs e = F₁ := by rw [g₄ e (by decide)]; subst hy₃; wram_simp
  have hy₄s : y₄.regs slot = s₀ + c := by
    rw [g₄ slot (by decide)]; subst hy₃; wram_simp
    rw [g₂ slot (by decide)]; subst hy₁; wram_simp [hys]
  have hy₄o : y₄.regs one = 1 := by rw [g₄ one (by decide)]; subst hy₃; wram_simp [hy₂o]
  have hf₃ : Fits w (F₁ + 1 + 1 + 1 + 1 + digitLen w q.num.natAbs) := hfit.of_le (by omega)
  have hf₄ : Fits w (s₀ + c + 1) := hfit.of_le (by omega)
  have hy₄p : y₄.regs rpos = P + 2 * (encRat q).length + 1 := by
    rw [g₄ rpos (by decide)]; subst hy₃; wram_simp
  have hrd : F₁ + 1 + 1 = F₁ + 2 := rfl
  wram_exec [hF₂, hres₄', hy₄e, hdl, hy₄o, hy₄s]
  -- the memory after the three stores
  have hz (a : ℕ) (h₁ : a ≠ s₀ + c) (h₂ : a ≠ F₁ + 1) (h₃ : a ≠ F₁) :
      Function.update (Function.update (Function.update y₄.mem F₁ (F₁ + 1 + 1)) (F₁ + 1)
        (F₁ + 1 + 1 + 1 + 1 + digitLen w q.num.natAbs)) (s₀ + c) F₁ a = y₄.mem a := by
    rw [Function.update_of_ne h₁, Function.update_of_ne h₂, Function.update_of_ne h₃]
  refine ⟨?_, ?_, ?_, by omega, by wram_simp; omega, ?_, ?_, ?_, ?_⟩
  · simp only [ReadRat.time, Unframe.time, entryTime]
    omega
  · intro q' hq hS
    have hS' := hS
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hS'
    obtain ⟨n₁, n₂, n₃, n₄, n₅, n₆⟩ := hS'
    obtain ⟨c₀, c₁, c₂, c₃, c₄⟩ := bank_ne hq
    wram_simp
    rw [g₄ q' hq]; subst hy₃; wram_simp
    rw [g₂ q' hq]; subst hy₁; wram_simp
    exact hfz q' hq hS
  · wram_simp
    rw [hy₄p, hsucc]
    omega
  · wram_simp
    omega
  · wram_simp
    rw [hy₄p]
    omega
  · intro a ha hna
    simp only [Data.set_mem, Data.write_mem]
    rw [hz a (by omega) (by omega) (by omega), hmem₄' a (by omega), em₃, hmem₂' a (by omega), em₁,
      hmem a ha (by omega)]
  · intro j hj
    wram_simp
    unfold Done
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj' | rfl
    · obtain ⟨hlj, hrec⟩ := hdone j hj'
      have hcell : f₀ + 2 + (r * m + j) = s₀ + j := by omega
      rw [hcell] at hlj hrec ⊢
      have hrE := hrec.2.2.2
      unfold ratEnd intEnd blockEnd at hrE
      rw [hz (s₀ + j) (by omega) (by omega) (by omega), hmem₄' _ (by omega), em₃,
        hmem₂' _ (by omega), em₁]
      refine ⟨hlj, (hrec.frame fun a ha ha' => ?_).mono (by omega)⟩
      rw [hz a (by omega) (by omega) (by omega), hmem₄' a (by omega), em₃, hmem₂' a (by omega),
        em₁]
    · have hcell : f₀ + 2 + (r * m + j) = s₀ + j := by omega
      rw [hcell, Function.update_self, hq]
      refine ⟨by omega, ?_, ?_, ?_, ?_⟩
      · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_self]
      · rw [Function.update_of_ne (by omega), Function.update_self, hiE]
      · exact hQ₄'.of_eqOn fun a ha _ => hz a (by omega) (by omega) (by omega)
      · exact hlo₄'

/-- **The entries of a row.** -/
theorem entries_exec {w : ℕ} (hw : 2 ≤ w) {m : ℕ} {M : Matrix (Fin m) (Fin m) ℚ} {r f₀ lo : ℕ}
    {x₁ : Data 33} (hr : r < m) (hslot : x₁.regs slot = f₀ + 2 + r * m)
    (hslo : f₀ + 2 + r * m + m ≤ lo) (hlo : lo ≤ x₁.regs rp)
    (hrp : BitsHolds w x₁.mem (x₁.regs rp) (encList encRat ((matrixRows M).getD r [])))
    (hrpf : bitsEnd (x₁.regs rp) (encList encRat ((matrixRows M).getD r [])) ≤
      x₁.regs frontier)
    (hbeta : x₁.regs beta = radix w) (hone : x₁.regs one = 1)
    (hrstop : x₁.regs rstop = (encList encRat ((matrixRows M).getD r [])).length)
    (hfit : Fits w (x₁.regs frontier + 2 * (encList encRat ((matrixRows M).getD r [])).length))
    (hx₁ : EntryInv w M r f₀ lo x₁ x₁ 0) :
    ∃ y, ExecWithin w (.loop (.lt rpos rstop) entryBody) x₁ y
        (20 * (encList encRat ((matrixRows M).getD r [])).length + 2) ∧
      EntryInv w M r f₀ lo x₁ y m := by
  have hρl := length_getD_matrixRows M hr
  obtain ⟨y, hrun, ⟨c, hc⟩, hcond⟩ := ExecWithin.loop_potential (cond := .lt rpos rstop)
    (body := entryBody) (fun y => ∃ c, EntryInv w M r f₀ lo x₁ y c)
    (fun y => 20 * ((encList encRat ((matrixRows M).getD r [])).length - y.regs rpos))
    (fun y ⟨c, hy⟩ hcy => by
      have hcm : c < m := by
        rw [Cond.holds_lt, hy.2.1, (hy.1 rstop (by decide) (by decide)).trans hrstop] at hcy
        by_contra hcm
        have hcm' : c = m := by have := hy.2.2.1; omega
        rw [hcm', List.take_of_length_le (by omega)] at hcy
        exact lt_irrefl _ hcy
      obtain ⟨z, hz, hzI⟩ := entry_step hw hr hslot hslo hlo hrp hrpf hbeta hone hfit y hy hcm
      refine ⟨z, _, hz, ⟨c + 1, hzI⟩, ?_⟩
      rw [hy.2.1, hzI.2.1]
      have hs := encList_take_succ encRat ((matrixRows M).getD r []) (by omega : c < _) 0
      have hle := length_encList_take_le encRat ((matrixRows M).getD r []) (c + 1)
      have hsl := congrArg List.length hs
      simp only [List.length_append, length_frame] at hsl
      have hq4 := Turing.MultiTapeTM.four_le_length_encRat (ent M r c)
      unfold entryTime
      unfold ent at hq4 ⊢
      omega)
    ⟨0, hx₁⟩
  have hcm : c = m := by
    rw [Cond.holds_lt, hc.2.1, (hc.1 rstop (by decide) (by decide)).trans hrstop] at hcond
    have := hc.2.2.1
    by_contra hcm
    exact hcond (length_encList_take_lt _ _ (by omega))
  subst hcm
  refine ⟨y, hrun.mono ?_, hc⟩
  rw [hx₁.2.1]
  simp

/-- The invariant of the loop over the rows: `r` rows done, relative to the state `x₀` at the
start of the loop. The code starts at position `i₀`, the pointer cells of the matrix at `f₀` start
at `f₀ + 2`, and the records lie at or above `lo`. -/
def RowInv (w : ℕ) {m : ℕ} (M : Matrix (Fin m) (Fin m) ℚ) (f₀ lo i₀ : ℕ) (x₀ y : Data 33)
    (r : ℕ) : Prop :=
  IOAux.Frozen 18 [pos, frontier, slot, cnt, rp, rpos, rstop, e, t, t2] x₀ y ∧
    y.regs pos = i₀ + (encList (encList encRat) ((matrixRows M).take r)).length ∧ r ≤ m ∧
    r * m ≤ (encList (encList encRat) ((matrixRows M).take r)).length ∧
    y.regs slot = f₀ + 2 + r * m ∧ y.regs cnt = r ∧ lo ≤ y.regs frontier ∧
    y.regs frontier ≤ lo + 2 * (encList (encList encRat) ((matrixRows M).take r)).length ∧
    (∀ a < f₀, y.mem a = x₀.mem a) ∧
    ∀ i < r, ∀ j < m, Done w y.mem f₀ lo (i * m + j) (ent M i j) (y.regs frontier)

/-- **One row.** -/
theorem row_step {w : ℕ} (hw : 2 ≤ w) {m : ℕ} {M : Matrix (Fin m) (Fin m) ℚ} {u : List Bool}
    {f₀ i₀ : ℕ} {x₀ : Data 33}
    (hpa : BitsHolds w x₀.mem (x₀.regs pa) u) (hpaf : bitsEnd (x₀.regs pa) u ≤ f₀)
    (hu : u.drop i₀ = encList (encList encRat) (matrixRows M))
    (hbeta : x₀.regs beta = radix w) (hone : x₀.regs one = 1)
    (hfit : Fits w (f₀ + alloc (encList (encList encRat) (matrixRows M)).length))
    (y : Data 33) {r : ℕ}
    (hy : RowInv w M f₀ (f₀ + (encList (encList encRat) (matrixRows M)).length + 2) i₀ x₀ y r)
    (hr : r < m) :
    ∃ z, ExecWithin w rowBody y z
        (rowTime (encList encRat ((matrixRows M).getD r [])).length) ∧
      RowInv w M f₀ (f₀ + (encList (encList encRat) (matrixRows M)).length + 2) i₀ x₀ z
        (r + 1) := by
  obtain ⟨hfz, hyp, -, hrm, hys, hyc, hloF, hFle, hylo, hdone⟩ := hy
  obtain ⟨L, hL⟩ : ∃ a, (encList (encList encRat) (matrixRows M)).length = a := ⟨_, rfl⟩
  rw [hL] at hloF hFle hdone hfit
  simp only [RowInv, hL]
  obtain ⟨ρ, hρ⟩ : ∃ ρ, (matrixRows M).getD r [] = ρ := ⟨_, rfl⟩
  rw [hρ]
  have hρl : ρ.length = m := by rw [← hρ]; exact length_getD_matrixRows M hr
  have hrows : r < (matrixRows M).length := by rw [length_matrixRows]; exact hr
  have hsm : (r + 1) * m = r * m + m := Nat.succ_mul r m
  have hsucc : (encList (encList encRat) ((matrixRows M).take (r + 1))).length =
      (encList (encList encRat) ((matrixRows M).take r)).length +
        (2 * (encList encRat ρ).length + 1) := by
    rw [encList_take_succ _ _ hrows [], hρ, List.length_append, length_frame]
  have hle := length_encList_take_le (encList encRat) (matrixRows M) (r + 1)
  rw [hL] at hle
  have hmR : m ≤ (encList encRat ρ).length := hρl ▸ length_le_length_encList _ _
  obtain ⟨p, hp⟩ : ∃ a, x₀.regs pa = a := ⟨_, rfl⟩
  rw [hp] at hpa hpaf
  have hypa : y.regs pa = p := (hfz pa (by decide) (by decide)).trans hp
  have hyb : y.regs beta = radix w := (hfz beta (by decide) (by decide)).trans hbeta
  have hyo : y.regs one = 1 := (hfz one (by decide) (by decide)).trans hone
  obtain ⟨F, hF⟩ : ∃ a, y.regs frontier = a := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ a, y.regs pos = a := ⟨_, rfl⟩
  have hcode : u.drop P = frame (encList encRat ρ) ++
      encList (encList encRat) ((matrixRows M).drop (r + 1)) := by
    rw [← hP, hyp, ← List.drop_drop, hu, drop_encList_take, encList_drop_eq _ _ hrows [], hρ]
  rw [hP] at hyp
  rw [hF] at hloF hFle hdone
  unfold alloc at hfit
  unfold bitsEnd at hpaf
  have hu₁ : BitsHolds w y.mem p u :=
    hpa.of_eqOn fun a _ ha => hylo a (by unfold bitsEnd at ha; omega)
  unfold rowBody
  wram_exec [hypa, hP, hF]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
  have e₀ : y₁.regs b0 = p := by subst hy₁; wram_simp
  have e₁ : y₁.regs b1 = P := by subst hy₁; wram_simp
  have e₂ : y₁.regs b2 = F := by subst hy₁; wram_simp
  wram_call (Unframe.exec hw (y₁.comap (natBank (k := 9) (n := 33) (by norm_num)))
    (u := u) (v := encList encRat ρ)
    (rest := encList (encList encRat) ((matrixRows M).drop (r + 1))) (i := P) (f := F) e₂ e₁
    (by show BitsHolds w y₁.mem (y₁.regs b0) u; rw [e₀, em₁]; exact hu₁)
    (by show bitsEnd (y₁.regs b0) u ≤ F; rw [e₀]; unfold bitsEnd; omega)
    hcode (hfit.of_le (by unfold Unframe.alloc; omega)))
    renamed (natBank_injective _) with y₂ ⟨⟨hres₂, hR₂, hlo₂, hhi₂, hpos₂, hmem₂, -⟩, hout₂⟩
  have hres₂' : y₂.regs b3 = F := hres₂
  have hR₂' : BitsHolds w y₂.mem F (encList encRat ρ) := hR₂
  obtain ⟨F₁, hF₁⟩ : ∃ a, y₂.regs b2 = a := ⟨_, rfl⟩
  have hlo₂' : bitsEnd F (encList encRat ρ) ≤ F₁ := hF₁ ▸ hlo₂
  have hhi₂' : F₁ ≤ F + Unframe.alloc (encList encRat ρ).length := hF₁ ▸ hhi₂
  have hpos₂' : y₂.regs b1 = P + 2 * (encList encRat ρ).length + 1 := hpos₂
  have hmem₂' : ∀ a < F, y₂.mem a = y₁.mem a := hmem₂
  have g₂ : ∀ q : Fin 33, 18 ≤ q.val → y₂.regs q = y₁.regs q := fun q hq =>
    hout₂ q (natBank_ne _ (le_trans (by norm_num) hq))
  have hRl : y₂.mem F = (encList encRat ρ).length := hR₂'.1
  unfold bitsEnd at hlo₂'
  unfold Unframe.alloc at hhi₂'
  wram_exec [hres₂', hpos₂', hF₁, hRl]
  refine WP.name fun x₁ hx₁ => ?_
  have hx₁m : x₁.mem = y₂.mem := by subst hx₁; rfl
  have hx₁q : ∀ q : Fin 33, 18 ≤ q.val →
      q ∉ [pos, frontier, slot, cnt, rp, rpos, rstop, e, t, t2] → x₁.regs q = x₀.regs q := by
    intro q hq hS
    have hS' := hS
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hS'
    obtain ⟨n₁, n₂, n₃, n₄, n₅, n₆, n₇, n₈, n₉, n₁₀⟩ := hS'
    obtain ⟨c₀, c₁, c₂, c₃, c₄⟩ := bank_ne hq
    subst hx₁
    wram_simp
    rw [g₂ q hq]; subst hy₁; wram_simp
    exact hfz q hq hS
  have hx₁s : x₁.regs slot = f₀ + 2 + r * m := by
    subst hx₁; wram_simp; rw [g₂ slot (by decide)]; subst hy₁; wram_simp [hys]
  have hx₁F : x₁.regs frontier = F₁ := by subst hx₁; wram_simp
  have hx₁rp : x₁.regs rp = F := by subst hx₁; wram_simp
  have hx₁I : EntryInv w M r f₀ (f₀ + L + 2) x₁ x₁ 0 :=
    ⟨fun _ _ _ => rfl, by subst hx₁; wram_simp; simp, Nat.zero_le _, by simp, le_rfl, by omega,
      fun _ _ _ => rfl, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  obtain ⟨y₃, hrun₃, hfz₃, hp₃, -, hs₃, hF₃lo, hF₃hi, hmem₃, hdone₃⟩ := entries_exec hw hr hx₁s
    (by omega) (by rw [hx₁rp]; omega)
    (by rw [hx₁rp, hρ, hx₁m]; exact hR₂') (by rw [hx₁rp, hx₁F, hρ]; unfold bitsEnd; omega)
    (by rw [hx₁q beta (by decide) (by decide), hbeta])
    (by rw [hx₁q one (by decide) (by decide), hone])
    (by subst hx₁; wram_simp [hρ]) (by rw [hx₁F, hρ]; exact hfit.of_le (by omega)) hx₁I
  rw [hρ] at hrun₃ hp₃
  rw [List.take_of_length_le (by omega)] at hp₃
  refine WP.of_execWithin hrun₃ ?_
  have hy₃c : y₃.regs cnt = r := by
    rw [hfz₃ cnt (by decide) (by decide)]; subst hx₁; wram_simp
    rw [g₂ cnt (by decide)]; subst hy₁; wram_simp [hyc]
  have hy₃o : y₃.regs one = 1 := by
    rw [hfz₃ one (by decide) (by decide), hx₁q one (by decide) (by decide), hone]
  have hfr : Fits w (r + 1) := hfit.of_le (by omega)
  wram_exec [hy₃c, hy₃o]
  refine ⟨?_, ?_, ?_, by omega, by omega, ?_, by wram_simp, ?_, ?_, ?_, ?_⟩
  · simp only [Unframe.time, rowTime]
    omega
  · intro q hq hS
    have hS' := hS
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hS'
    obtain ⟨n₁, n₂, n₃, n₄, n₅, n₆, n₇, n₈, n₉, n₁₀⟩ := hS'
    wram_simp
    rw [hfz₃ q hq (by simp [n₂, n₃, n₆, n₈, n₉, n₁₀]), hx₁q q hq hS]
  · wram_simp
    rw [hfz₃ pos (by decide) (by decide)]
    subst hx₁
    wram_simp
    omega
  · wram_simp
    rw [hs₃, hx₁s, Nat.succ_mul]
    omega
  · wram_simp
    omega
  · wram_simp
    rw [hp₃] at hF₃hi
    omega
  · intro a ha
    wram_simp
    rw [hmem₃ a (by omega) (by rw [hx₁s]; omega), hx₁m, hmem₂' a (by omega), em₁, hylo a ha]
  · intro i hi j hj
    wram_simp
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi' | rfl
    · obtain ⟨hlj, hrec⟩ := hdone i hi' j hj
      have hidx : i * m + j < r * m := by
        have : i * m + j < (i + 1) * m := by rw [Nat.succ_mul]; omega
        exact lt_of_lt_of_le this (Nat.mul_le_mul_right _ hi')
      have hcell : y₃.mem (f₀ + 2 + (i * m + j)) = y.mem (f₀ + 2 + (i * m + j)) := by
        rw [hmem₃ _ (by omega) (by rw [hx₁s]; omega), hx₁m, hmem₂' _ (by omega), em₁]
      unfold Done
      rw [hcell]
      have hrE := hrec.2.2.2
      unfold ratEnd intEnd blockEnd at hrE
      refine ⟨hlj, (hrec.frame fun a ha ha' => ?_).mono (by omega)⟩
      rw [hmem₃ a (by omega) (by rw [hx₁s]; omega), hx₁m, hmem₂' a ha', em₁]
    · exact hdone₃ j hj

/-- **The rows.** -/
theorem rows_exec {w : ℕ} (hw : 2 ≤ w) {m : ℕ} {M : Matrix (Fin m) (Fin m) ℚ} {u : List Bool}
    {f₀ i₀ : ℕ} {x₀ : Data 33}
    (hpa : BitsHolds w x₀.mem (x₀.regs pa) u) (hpaf : bitsEnd (x₀.regs pa) u ≤ f₀)
    (hu : u.drop i₀ = encList (encList encRat) (matrixRows M))
    (hbeta : x₀.regs beta = radix w) (hone : x₀.regs one = 1)
    (hstop : x₀.regs stop = i₀ + (encList (encList encRat) (matrixRows M)).length)
    (hfit : Fits w (f₀ + alloc (encList (encList encRat) (matrixRows M)).length))
    (hx₀ : RowInv w M f₀ (f₀ + (encList (encList encRat) (matrixRows M)).length + 2) i₀ x₀ x₀
      0) :
    ∃ y, ExecWithin w (.loop (.lt pos stop) rowBody) x₀ y
        (26 * (encList (encList encRat) (matrixRows M)).length + 2) ∧
      RowInv w M f₀ (f₀ + (encList (encList encRat) (matrixRows M)).length + 2) i₀ x₀ y m := by
  have hrl := length_matrixRows M
  obtain ⟨y, hrun, ⟨r, hr⟩, hcond⟩ := ExecWithin.loop_potential (cond := .lt pos stop)
    (body := rowBody)
    (fun y => ∃ r, RowInv w M f₀ (f₀ + (encList (encList encRat) (matrixRows M)).length + 2) i₀
      x₀ y r)
    (fun y => 26 * (i₀ + (encList (encList encRat) (matrixRows M)).length - y.regs pos))
    (fun y ⟨r, hy⟩ hcy => by
      have hrm : r < m := by
        rw [Cond.holds_lt, hy.2.1, (hy.1 stop (by decide) (by decide)).trans hstop] at hcy
        by_contra hrm
        have hrm' : r = m := by have := hy.2.2.1; omega
        rw [hrm', List.take_of_length_le (by omega)] at hcy
        exact lt_irrefl _ hcy
      obtain ⟨z, hz, hzI⟩ := row_step hw hpa hpaf hu hbeta hone hfit y hy hrm
      refine ⟨z, _, hz, ⟨r + 1, hzI⟩, ?_⟩
      rw [hy.2.1, hzI.2.1]
      have hs := encList_take_succ (encList encRat) (matrixRows M) (by omega : r < _) []
      have hle := length_encList_take_le (encList encRat) (matrixRows M) (r + 1)
      have hsl := congrArg List.length hs
      simp only [List.length_append, length_frame] at hsl
      unfold rowTime
      omega)
    ⟨0, hx₀⟩
  have hrm : r = m := by
    rw [Cond.holds_lt, hr.2.1, (hr.1 stop (by decide) (by decide)).trans hstop] at hcond
    have := hr.2.2.1
    by_contra hrm
    have hlt := length_encList_take_lt (encList encRat) (matrixRows M) (c := r) (by omega)
    exact hcond (by omega)
  subst hrm
  refine ⟨y, hrun.mono ?_, hr⟩
  rw [hx₀.2.1]
  simp

/-- **Parsing a square rational matrix.** For `w ≥ 2`, a bit block `u` at `pa` below the frontier
`f`, a position `i ≤ u.length` in `pos` from which the rest of `u` is the code
`encSquareRat ⟨m, M⟩` of a square rational matrix `M`, the radix in `beta`, and `f + alloc L`
fitting a word for the length `L` of the code, the program writes the matrix `M` at `f` (`MatAt`:
the numbers of rows and columns `m`, then `L` cells reserved for the pointers to the entries,
followed by the entries as rational records `RecAt`, which are `RatAt`), leaves `f` in `res` and
advances the frontier to at most `f + alloc L`, within `time L = 26 L + 15` instructions. The
dimension `m` is the number of rows read. Memory below `f` is unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 33) {u : List Bool} {i f m : ℕ}
    {M : Matrix (Fin m) (Fin m) ℚ}
    (hbeta : x.regs beta = radix w) (hf : x.regs frontier = f) (hi : x.regs pos = i)
    (hpa : BitsHolds w x.mem (x.regs pa) u) (hpaf : bitsEnd (x.regs pa) u ≤ f)
    (hiu : i ≤ u.length) (hu : u.drop i = encSquareRat ⟨m, M⟩)
    (hfit : Fits w (f + alloc (encSquareRat ⟨m, M⟩).length)) :
    ∃ y, ExecWithin w program x y (time (encSquareRat ⟨m, M⟩).length) ∧
      y.regs res = f ∧ MatAt w y.mem f M (y.regs frontier) ∧
      y.regs frontier ≤ f + alloc (encSquareRat ⟨m, M⟩).length ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs beta = radix w ∧ y.regs pa = x.regs pa := by
  have hcode : encSquareRat ⟨m, M⟩ = encList (encList encRat) (matrixRows M) := rfl
  rw [hcode] at hu hfit ⊢
  obtain ⟨L, hL⟩ : ∃ a, (encList (encList encRat) (matrixRows M)).length = a := ⟨_, rfl⟩
  have hul : u.length = i + L := by
    have := congrArg List.length hu
    rw [List.length_drop, hL] at this
    omega
  obtain ⟨p, hp⟩ : ∃ a, x.regs pa = a := ⟨_, rfl⟩
  have hpa' := hpa
  rw [hp] at hpa' hpaf
  have hlen : x.mem p = u.length := hpa'.1
  rw [hul] at hlen
  have hfit' := hfit
  rw [hL] at hfit'
  unfold alloc at hfit'
  unfold bitsEnd at hpaf
  have h1 : Fits w 1 := fits_one (by omega)
  have hf₁ : Fits w (L + 1 + 1) := hfit'.of_le (by omega)
  have hf₂ : Fits w (f + (L + 1 + 1)) := hfit'.of_le (by omega)
  have hf₃ : Fits w (f + 1 + 1) := hfit'.of_le (by omega)
  have hf₄ : Fits w (i + L - i) := hfit'.of_le (by omega)
  unfold program
  wram_exec [hp, hlen, hi, hf]
  refine WP.name fun x₀ hx₀ => ?_
  have hx₀m : x₀.mem = x.mem := by subst hx₀; rfl
  have hx₀I : RowInv w M f (f + L + 2) i x₀ x₀ 0 := by
    refine ⟨fun _ _ _ => rfl, by subst hx₀; wram_simp [hi]; simp, Nat.zero_le _, by simp,
      by subst hx₀; wram_simp; omega, by subst hx₀; wram_simp, by subst hx₀; wram_simp; omega,
      by subst hx₀; wram_simp; omega, fun _ _ => rfl, fun i hi => absurd hi (by omega)⟩
  rw [← hL] at hx₀I
  obtain ⟨y, hrun, hfzy, -, -, hrm, hys, hyc, hloy, hFy, hylo, hdone⟩ := rows_exec hw
    (show BitsHolds w x₀.mem (x₀.regs pa) u by
      rw [show x₀.regs pa = p by subst hx₀; wram_simp [hp], hx₀m]; exact hpa')
    (show bitsEnd (x₀.regs pa) u ≤ f by
      rw [show x₀.regs pa = p by subst hx₀; wram_simp [hp]]; unfold bitsEnd; omega)
    hu (by subst hx₀; wram_simp [hbeta]) (by subst hx₀; wram_simp)
    (by subst hx₀; wram_simp [hL]) hfit hx₀I
  rw [hL] at hrun hloy hFy hdone
  rw [List.take_of_length_le (by rw [length_matrixRows]), hL] at hrm hFy
  refine WP.of_execWithin hrun ?_
  have hyr : y.regs res = f := by
    rw [hfzy res (by decide) (by decide)]; subst hx₀; wram_simp [hf]
  have hyo : y.regs one = 1 := by
    rw [hfzy one (by decide) (by decide)]; subst hx₀; wram_simp
  have hf₅ : Fits w (f + 1) := hfit'.of_le (by omega)
  have hyb : y.regs beta = radix w := by
    rw [hfzy beta (by decide) (by decide)]; subst hx₀; wram_simp [hbeta]
  have hypa : y.regs pa = p := by
    rw [hfzy pa (by decide) (by decide)]; subst hx₀; wram_simp [hp]
  wram_exec [hyr, hyc, hyo]
  refine ⟨?_, by wram_simp [hyr], ?_, by wram_simp; rw [hL]; unfold alloc; omega, fun a ha => ?_,
    by wram_simp [hyb], by wram_simp [hypa, hp]⟩
  · unfold time
    rw [hL]
    omega
  · wram_simp
    refine ⟨by omega, ?_, ?_, fun i' j' => ?_⟩
    · rw [Function.update_of_ne (by omega), Function.update_self]
    · rw [Function.update_self]
    · obtain ⟨hlj, hrec⟩ := hdone i' i'.2 j' j'.2
      have hmi := Nat.mul_le_mul_right m (show (i' : ℕ) + 1 ≤ m from i'.2)
      rw [Nat.succ_mul] at hmi
      have hj' := j'.2
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      have hrE := hrec.2.2.2
      unfold ratEnd intEnd blockEnd at hrE
      have hR := (hrec.frame (mem' := Function.update (Function.update y.mem f m) (f + 1) m)
        fun a ha _ => by
          rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]).ratAt
      rw [ent, getD_getD_matrixRows M i'.2 j'.2] at hR
      exact hR
  · simp only [Data.set_mem, Data.write_mem]
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), hylo a ha, hx₀m]

/-- `ParseMatrix.exec` on any injectively chosen registers; the registers outside the bank keep
their values. -/
theorem exec_rename {r w : ℕ} (g : Fin 33 → Fin r) (hg : g.Injective) (hw : 2 ≤ w) (x : Data r)
    {u : List Bool} {i f m : ℕ} {M : Matrix (Fin m) (Fin m) ℚ}
    (hbeta : x.regs (g beta) = radix w) (hf : x.regs (g frontier) = f)
    (hi : x.regs (g pos) = i) (hpa : BitsHolds w x.mem (x.regs (g pa)) u)
    (hpaf : bitsEnd (x.regs (g pa)) u ≤ f) (hiu : i ≤ u.length)
    (hu : u.drop i = encSquareRat ⟨m, M⟩)
    (hfit : Fits w (f + alloc (encSquareRat ⟨m, M⟩).length)) :
    ∃ y, ExecWithin w (program.rename g) x y (time (encSquareRat ⟨m, M⟩).length) ∧
      y.regs (g res) = f ∧ MatAt w y.mem f M (y.regs (g frontier)) ∧
      y.regs (g frontier) ≤ f + alloc (encSquareRat ⟨m, M⟩).length ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs (g beta) = radix w ∧
      y.regs (g pa) = x.regs (g pa) ∧ ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hbeta hf hi hpa hpaf hiu hu hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, hframe⟩

end ParseMatrix

/-! ### Parsing an instance -/

namespace ParseInstance

/-- Bank register `0`: `Unframe.pa`. -/
abbrev b0 : Fin 41 := 0
/-- Bank register `1`: `Unframe.pos`. -/
abbrev b1 : Fin 41 := 1
/-- Bank register `2`: `Unframe.frontier`. -/
abbrev b2 : Fin 41 := 2
/-- Bank register `3`: `Unframe.res`. -/
abbrev b3 : Fin 41 := 3
/-- `ParseMatrix.pa` in the bank. -/
abbrev mPa : Fin 41 := 18
/-- `ParseMatrix.pos` in the bank. -/
abbrev mPos : Fin 41 := 19
/-- `ParseMatrix.beta` in the bank. -/
abbrev mBeta : Fin 41 := 20
/-- `ParseMatrix.frontier` in the bank. -/
abbrev mFrontier : Fin 41 := 21
/-- `ParseMatrix.res` in the bank. -/
abbrev mRes : Fin 41 := 22
/-- The bit block of the input (preserved). -/
abbrev pa : Fin 41 := 33
/-- The radix `radix w` (preserved). -/
abbrev beta : Fin 41 := 34
/-- The first free address. -/
abbrev frontier : Fin 41 := 35
/-- The result: the address of the matrix `G`. -/
abbrev resG : Fin 41 := 36
/-- The result: the address of the matrix `G'`. -/
abbrev resG' : Fin 41 := 37
/-- The position of the code of `G'` in the input. -/
abbrev t : Fin 41 := 38
/-- The bit block of the code of `G`. -/
abbrev bl : Fin 41 := 39

/-- Unframe the code of `G` (`Unframe`), parse it (`ParseMatrix`), then parse the code of `G'`,
which follows the frame in the input (`ParseMatrix`). -/
def program : Code .standard 41 := ram[
  b0 ← pa; b1 ← #0; b2 ← frontier;
  ⟪Unframe.program.rename (natBank (by norm_num))⟫;
  bl ← b3; t ← b1; frontier ← b2;
  mPa ← bl; mPos ← #0; mFrontier ← frontier; mBeta ← beta;
  ⟪ParseMatrix.program.rename (natBank (by norm_num))⟫;
  resG ← mRes; frontier ← mFrontier;
  mPa ← pa; mPos ← t; mFrontier ← frontier; mBeta ← beta;
  ⟪ParseMatrix.program.rename (natBank (by norm_num))⟫;
  resG' ← mRes; frontier ← mFrontier ]

/-- The instruction bound, for an input of `b` bits. -/
def time (b : ℕ) : ℕ := 26 * b + 61

/-- The memory used, for an input of `b` bits. -/
def alloc (b : ℕ) : ℕ := 3 * b + 3

/-- **Parsing an instance.** For `w ≥ 2`, the bit block of `encInstance a` at `pa` below the
frontier `f`, the radix in `beta`, and `f + alloc b` fitting a word for the length `b = a.bits` of
the input, the program writes the matrices `a.G` and `a.G'` (`MatAt`, of sizes `a.n` and `a.n'`,
the numbers of rows read) at the addresses left in `resG` and `resG'`, at or above `f`, and
advances the frontier to at most `f + alloc b`, within `time b = 26 b + 61` instructions. Memory
below `f` is unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 41) {a : Instance} {f : ℕ}
    (hbeta : x.regs beta = radix w) (hf : x.regs frontier = f)
    (hpa : BitsHolds w x.mem (x.regs pa) (encInstance a))
    (hpaf : bitsEnd (x.regs pa) (encInstance a) ≤ f)
    (hfit : Fits w (f + alloc a.bits)) :
    ∃ y, ExecWithin w program x y (time a.bits) ∧
      f ≤ y.regs resG ∧ MatAt w y.mem (y.regs resG) a.G (y.regs frontier) ∧
      f ≤ y.regs resG' ∧ MatAt w y.mem (y.regs resG') a.G' (y.regs frontier) ∧
      y.regs frontier ≤ f + alloc a.bits ∧
      (∀ c < f, y.mem c = x.mem c) ∧ y.regs beta = radix w ∧ y.regs pa = x.regs pa := by
  obtain ⟨c₁, hc₁⟩ : ∃ c, encSquareRat ⟨a.n, a.G⟩ = c := ⟨_, rfl⟩
  obtain ⟨c₂, hc₂⟩ : ∃ c, encSquareRat ⟨a.n', a.G'⟩ = c := ⟨_, rfl⟩
  have hu : encInstance a = frame c₁ ++ c₂ := by rw [← hc₁, ← hc₂]; rfl
  have hb : a.bits = 2 * c₁.length + 1 + c₂.length := by
    unfold Instance.bits
    rw [hu, List.length_append, length_frame]
  rw [hb] at hfit ⊢
  unfold alloc at hfit
  obtain ⟨p, hp⟩ : ∃ q, x.regs pa = q := ⟨_, rfl⟩
  rw [hp, hu] at hpa hpaf
  unfold bitsEnd at hpaf
  simp only [List.length_append, length_frame] at hpaf
  have h1 : Fits w 1 := fits_one (by omega)
  unfold program
  wram_exec [hp, hf]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = x.mem := by subst hy₁; rfl
  have e₀ : y₁.regs b0 = p := by subst hy₁; wram_simp
  have e₁ : y₁.regs b1 = 0 := by subst hy₁; wram_simp
  have e₂ : y₁.regs b2 = f := by subst hy₁; wram_simp
  wram_call (Unframe.exec hw (y₁.comap (natBank (k := 9) (n := 41) (by norm_num)))
    (u := frame c₁ ++ c₂) (v := c₁) (rest := c₂) (i := 0) (f := f) e₂ e₁
    (by show BitsHolds w y₁.mem (y₁.regs b0) _; rw [e₀, em₁]; exact hpa)
    (by
      show bitsEnd (y₁.regs b0) _ ≤ f
      rw [e₀]; unfold bitsEnd; simp only [List.length_append, length_frame]; omega)
    (by rw [List.drop_zero]) (hfit.of_le (by unfold Unframe.alloc; omega)))
    renamed (natBank_injective _) with y₂ ⟨⟨hres₂, hB₂, hlo₂, hhi₂, hpos₂, hmem₂, -⟩, hout₂⟩
  have hres₂' : y₂.regs b3 = f := hres₂
  have hB₂' : BitsHolds w y₂.mem f c₁ := hB₂
  obtain ⟨F₁, hF₁⟩ : ∃ q, y₂.regs b2 = q := ⟨_, rfl⟩
  have hlo₂' : bitsEnd f c₁ ≤ F₁ := hF₁ ▸ hlo₂
  have hhi₂' : F₁ ≤ f + Unframe.alloc c₁.length := hF₁ ▸ hhi₂
  have hpos₂' : y₂.regs b1 = 0 + 2 * c₁.length + 1 := hpos₂
  have hmem₂' : ∀ c < f, y₂.mem c = y₁.mem c := hmem₂
  have g₂ : ∀ q : Fin 41, 33 ≤ q.val → y₂.regs q = y₁.regs q := fun q hq =>
    hout₂ q (natBank_ne _ (le_trans (by norm_num) hq))
  have hy₂b : y₂.regs beta = radix w := by
    rw [g₂ beta (by decide)]; subst hy₁; wram_simp [hbeta]
  unfold bitsEnd at hlo₂'
  unfold Unframe.alloc at hhi₂'
  wram_exec [hres₂', hpos₂', hF₁, hy₂b]
  refine WP.name fun y₃ hy₃ => ?_
  have em₃ : y₃.mem = y₂.mem := by subst hy₃; rfl
  have e₃ : y₃.regs mPa = f := by subst hy₃; wram_simp
  have e₄ : y₃.regs mPos = 0 := by subst hy₃; wram_simp
  have e₅ : y₃.regs mFrontier = F₁ := by subst hy₃; wram_simp
  have e₆ : y₃.regs mBeta = radix w := by subst hy₃; wram_simp
  wram_call (ParseMatrix.exec hw (y₃.comap (natBank (k := 33) (n := 41) (by norm_num)))
    (u := c₁) (i := 0) (f := F₁) (m := a.n) (M := a.G) e₆ e₅ e₄
    (by show BitsHolds w y₃.mem (y₃.regs mPa) c₁; rw [e₃, em₃]; exact hB₂')
    (by show bitsEnd (y₃.regs mPa) c₁ ≤ F₁; rw [e₃]; unfold bitsEnd; omega)
    (Nat.zero_le _) (by rw [List.drop_zero, hc₁])
    (hfit.of_le (by rw [hc₁]; unfold ParseMatrix.alloc; omega)))
    renamed (natBank_injective _) with y₄ ⟨⟨hres₄, hG₄, hhi₄, hmem₄, -, -⟩, hout₄⟩
  have hres₄' : y₄.regs mRes = F₁ := hres₄
  obtain ⟨F₂, hF₂⟩ : ∃ q, y₄.regs mFrontier = q := ⟨_, rfl⟩
  have hG₄' : MatAt w y₄.mem F₁ a.G F₂ := hF₂ ▸ hG₄
  have hhi₄' : F₂ ≤ F₁ + ParseMatrix.alloc (encSquareRat ⟨a.n, a.G⟩).length := hF₂ ▸ hhi₄
  have hmem₄' : ∀ c < F₁, y₄.mem c = y₃.mem c := hmem₄
  have g₄ : ∀ q : Fin 41, 33 ≤ q.val → y₄.regs q = y₃.regs q := fun q hq =>
    hout₄ q (natBank_ne _ hq)
  rw [hc₁] at hhi₄'
  unfold ParseMatrix.alloc at hhi₄'
  have hy₄pa : y₄.regs pa = p := by
    rw [g₄ pa (by decide)]; subst hy₃; wram_simp
    rw [g₂ pa (by decide)]; subst hy₁; wram_simp [hp]
  have hy₄t : y₄.regs t = 0 + 2 * c₁.length + 1 := by
    rw [g₄ t (by decide)]; subst hy₃; wram_simp
  have hy₄b : y₄.regs beta = radix w := by
    rw [g₄ beta (by decide)]; subst hy₃; wram_simp [hy₂b]
  have hF₁F₂ : F₁ < F₂ := by have := hG₄'.1; omega
  wram_exec [hres₄', hF₂, hy₄pa, hy₄t, hy₄b]
  refine WP.name fun y₅ hy₅ => ?_
  have em₅ : y₅.mem = y₄.mem := by subst hy₅; rfl
  have e₇ : y₅.regs mPa = p := by subst hy₅; wram_simp
  have e₈ : y₅.regs mPos = 2 * c₁.length + 1 := by subst hy₅; wram_simp
  have e₉ : y₅.regs mFrontier = F₂ := by subst hy₅; wram_simp
  have e₁₀ : y₅.regs mBeta = radix w := by subst hy₅; wram_simp
  have hu₅ : BitsHolds w y₅.mem p (frame c₁ ++ c₂) := by
    rw [em₅]
    refine hpa.of_eqOn fun c _ hc => ?_
    unfold bitsEnd at hc
    simp only [List.length_append, length_frame] at hc
    rw [hmem₄' c (by omega), em₃, hmem₂' c (by omega), em₁]
  wram_call (ParseMatrix.exec hw (y₅.comap (natBank (k := 33) (n := 41) (by norm_num)))
    (u := frame c₁ ++ c₂) (i := 2 * c₁.length + 1) (f := F₂) (m := a.n') (M := a.G')
    e₁₀ e₉ e₈ (by show BitsHolds w y₅.mem (y₅.regs mPa) _; rw [e₇]; exact hu₅)
    (by
      show bitsEnd (y₅.regs mPa) _ ≤ F₂
      rw [e₇]; unfold bitsEnd; simp only [List.length_append, length_frame]; omega)
    (by simp only [List.length_append, length_frame]; omega)
    (by rw [List.drop_left' (by rw [length_frame]), hc₂])
    (hfit.of_le (by rw [hc₂]; unfold ParseMatrix.alloc; omega)))
    renamed (natBank_injective _) with y₆ ⟨⟨hres₆, hG₆, hhi₆, hmem₆, -, -⟩, hout₆⟩
  have hres₆' : y₆.regs mRes = F₂ := hres₆
  obtain ⟨F₃, hF₃⟩ : ∃ q, y₆.regs mFrontier = q := ⟨_, rfl⟩
  have hG₆' : MatAt w y₆.mem F₂ a.G' F₃ := hF₃ ▸ hG₆
  have hhi₆' : F₃ ≤ F₂ + ParseMatrix.alloc (encSquareRat ⟨a.n', a.G'⟩).length := hF₃ ▸ hhi₆
  have hmem₆' : ∀ c < F₂, y₆.mem c = y₅.mem c := hmem₆
  have g₆ : ∀ q : Fin 41, 33 ≤ q.val → y₆.regs q = y₅.regs q := fun q hq =>
    hout₆ q (natBank_ne _ hq)
  rw [hc₂] at hhi₆'
  unfold ParseMatrix.alloc at hhi₆'
  have hF₂F₃ : F₂ < F₃ := by have := hG₆'.1; omega
  wram_exec [hres₆', hF₃]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun c hc => ?_, ?_, ?_⟩
  · simp only [Unframe.time, ParseMatrix.time, time, hc₁, hc₂]
    omega
  · wram_simp
    rw [g₆ resG (by decide)]; subst hy₅; wram_simp; omega
  · wram_simp
    rw [g₆ resG (by decide)]; subst hy₅; wram_simp
    refine matAt_mono (hG₄'.mono_mem fun c hc => ?_) hF₂F₃.le
    rw [hmem₆' c hc]
    rfl
  · wram_simp
    omega
  · wram_simp
    exact hG₆'
  · wram_simp
    unfold alloc
    omega
  · wram_simp
    rw [hmem₆' c (by omega), em₅, hmem₄' c (by omega), em₃, hmem₂' c hc, em₁]
  · wram_simp
    rw [g₆ beta (by decide)]; subst hy₅; wram_simp [hy₄b]
  · wram_simp
    rw [g₆ pa (by decide)]; subst hy₅; wram_simp [hy₄pa, hp]

/-- `ParseInstance.exec` on any injectively chosen registers; the registers outside the bank keep
their values. -/
theorem exec_rename {r w : ℕ} (g : Fin 41 → Fin r) (hg : g.Injective) (hw : 2 ≤ w) (x : Data r)
    {a : Instance} {f : ℕ} (hbeta : x.regs (g beta) = radix w) (hf : x.regs (g frontier) = f)
    (hpa : BitsHolds w x.mem (x.regs (g pa)) (encInstance a))
    (hpaf : bitsEnd (x.regs (g pa)) (encInstance a) ≤ f)
    (hfit : Fits w (f + alloc a.bits)) :
    ∃ y, ExecWithin w (program.rename g) x y (time a.bits) ∧
      f ≤ y.regs (g resG) ∧ MatAt w y.mem (y.regs (g resG)) a.G (y.regs (g frontier)) ∧
      f ≤ y.regs (g resG') ∧ MatAt w y.mem (y.regs (g resG')) a.G' (y.regs (g frontier)) ∧
      y.regs (g frontier) ≤ f + alloc a.bits ∧
      (∀ c < f, y.mem c = x.mem c) ∧ y.regs (g beta) = radix w ∧
      y.regs (g pa) = x.regs (g pa) ∧ ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hbeta hf hpa hpaf hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, hframe⟩

/-- **Parsing the input of the headline statement.** The initial memory on the input
`bitWords (encInstance a)` (`Data.init`) holds the bit block of `encInstance a` at address `0`
(`bitsHolds_init`), so `ParseInstance.exec` applies with `pa = 0` and the frontier `a.bits + 1`
right after the input. -/
theorem exec_init {w : ℕ} (hw : 2 ≤ w) (x : Data 41) {a : Instance}
    (hmem : x.mem = (Data.init (r := 41) (bitWords (encInstance a))).mem)
    (hpa : x.regs pa = 0) (hbeta : x.regs beta = radix w) (hf : x.regs frontier = a.bits + 1)
    (hfit : Fits w (a.bits + 1 + alloc a.bits)) :
    ∃ y, ExecWithin w program x y (time a.bits) ∧
      a.bits + 1 ≤ y.regs resG ∧ MatAt w y.mem (y.regs resG) a.G (y.regs frontier) ∧
      a.bits + 1 ≤ y.regs resG' ∧ MatAt w y.mem (y.regs resG') a.G' (y.regs frontier) ∧
      y.regs frontier ≤ a.bits + 1 + alloc a.bits ∧
      (∀ c < a.bits + 1, y.mem c = x.mem c) ∧ y.regs beta = radix w ∧ y.regs pa = 0 := by
  have hB : BitsHolds w x.mem (x.regs pa) (encInstance a) := by
    rw [hmem, hpa]
    exact bitsHolds_init w (encInstance a)
  obtain ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ :=
    exec hw x hbeta hf hB (by rw [hpa]; unfold bitsEnd Instance.bits; omega) hfit
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈.trans hpa⟩

/-- Compute the radix `radix w = 2 ^ (w / 2)` into `beta` and the address after the input into
`frontier`, from the initial data, where `pa = 0` and address `0` holds the input length. -/
def setup : Code .standard 41 := ram[
  t ← width%; bl ← #2; t ← t / bl; bl ← #1; beta ← bl <<< t;
  frontier ← *pa; frontier ← frontier + bl ]

/-- **Parsing the input from the initial data.** From the initial data of the headline statement
on the input `bitWords (encInstance a)` (all registers `0`), `setup` followed by
`ParseInstance.program` writes the matrices `a.G` and `a.G'` above the input, within
`time a.bits + 7` instructions, for `w ≥ 2` and `a.bits + 1 + alloc a.bits` fitting a word. -/
theorem exec_input {w : ℕ} (hw : 2 ≤ w) {a : Instance}
    (hfit : Fits w (a.bits + 1 + alloc a.bits)) :
    ∃ y, ExecWithin w (setup.seq program) (Data.init (bitWords (encInstance a))) y
        (time a.bits + 7) ∧
      a.bits + 1 ≤ y.regs resG ∧ MatAt w y.mem (y.regs resG) a.G (y.regs frontier) ∧
      a.bits + 1 ≤ y.regs resG' ∧ MatAt w y.mem (y.regs resG') a.G' (y.regs frontier) ∧
      y.regs frontier ≤ a.bits + 1 + alloc a.bits ∧ y.regs beta = radix w := by
  have h2 : Fits w 2 := lt_of_lt_of_le (by decide : 2 < 2 ^ 2)
    (Nat.pow_le_pow_right (by decide) hw)
  have hhalf : Fits w (w / 2) := (fits_self w).of_le (Nat.div_le_self _ _)
  have h1 : Fits w 1 := fits_one (by omega)
  have hβ := radix_fits hw
  have hshift : 1 <<< (w / 2) = radix w := by rw [Nat.shiftLeft_eq, one_mul]; rfl
  have hlen : (Data.init (r := 41) (bitWords (encInstance a))).mem 0 = a.bits := by
    simp [bitWords, Instance.bits]
  have hf1 : Fits w (a.bits + 1) := hfit.of_le (by omega)
  have hpa0 : (Data.init (r := 41) (bitWords (encInstance a))).regs pa = 0 := rfl
  refine WP.exists_execWithin ?_
  unfold setup
  wram_exec [hshift, hlen, hpa0]
  refine WP.name fun x hx => ?_
  obtain ⟨y, hy, h₁, h₂, h₃, h₄, h₅, -, h₇, -⟩ := exec_init hw x (by subst hx; rfl)
    (by subst hx; wram_simp [hpa0]) (by subst hx; wram_simp) (by subst hx; wram_simp) hfit
  refine WP.of_execWithin hy ⟨by omega, h₁, h₂, h₃, h₄, h₅, h₇⟩

end ParseInstance

end SingleExponentialLIP.WordRAM
