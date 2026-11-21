import SingleExponentialLIP.WordRAM.Bignum.Basic
import CslibFrontier.Computability.WordRAM.ListOutput
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
import CslibFrontier.Foundations.Data.Nat.Bits
import Mathlib.Data.Nat.Size

/-!
# Bit strings on the word RAM: parsing inputs and printing outputs

The headline statement (`SingleExponentialLIP.CompactLatticeIsomorphismTheorem`, Theorem 1 of
the paper on the word RAM) hands the program its input as a bit string, one bit per word
(`Cslib.WordRAM.State.init`), and expects the output as a bit string returned the same way
(`Cslib.WordRAM.ExecutesList`). The strings are built from cslib-frontier's binary encodings:
`Nat.bits` for natural numbers, `Turing.MultiTapeTM.frame` for the components of pairs and
lists. This module is the layer between these bit strings and the multi-word numbers of
`SingleExponentialLIP.WordRAM.Holds`.

## Representation

A *bit block* at address `p` stores `u : List Bool` when `mem p = u.length` and
`mem (p + 1 + i) = (u[i]).toNat` for `i < u.length` (`BitsHolds`); it occupies
`[p, p + 1 + u.length)` (`bitsEnd`). The initial memory `State.init (u.map Bool.toNat)` holds a
bit block at address `0` (`bitsHolds_init`), and a bit block is exactly the output convention of
`ExecutesList` (`BitsHolds.outputList_eq`).

An integer `z` is stored as its sign word `(decide (z < 0)).toNat` followed by the number block
of `z.natAbs` (`IntHolds`, ending at `intEnd`), and a rational `q` as the integer block of
`q.num` directly followed by the number block of `q.den` (`RatHolds`, ending at `ratEnd`). Both
are canonical.

## Routines

All routines follow the conventions of `SingleExponentialLIP.WordRAM.Bignum.Basic`: inputs are
pointers in registers, the result is a fresh block at the frontier `f`, memory below `f` is
never written, the only width hypotheses are `2 ≤ w` and one `Fits` bound on the largest
address, and the costs are linear in the number of bits processed, independently of the word
size.

* `Unframe`: the bit block of `v` from a position of a bit block where `frame v` starts, and the
  position after the frame.
* `ReadNat`: the canonical number block (`Holds`) of `n` from a position of a bit block from
  which the rest of the block is `Nat.bits n`. Bits are packed into digits of `⌊w / 2⌋` bits with
  a running digit, its next bit weight and a digit counter in registers.
* `WriteNat`: the bit block of `Nat.bits n` from the number block of `n`: `⌊w / 2⌋` bits for each
  digit below the top one, and the bits of the top digit until it is exhausted.
* `Frame`: the bit block of `frame v` from the bit block of `v`.
* `Append`: the bit block of `u ++ v` from the bit blocks of `u` and `v`.
* `ReadInt`, `WriteInt`: between the code `encIntBin z` (a sign bit, then `Nat.bits z.natAbs`)
  and the integer block of `z`; they run `ReadNat` and `WriteNat` on renamed registers.
* `ReadFramedNat`: the number block of `n` from a position where `frame (Nat.bits n)` starts,
  and the position after the frame, packing the data bits of the frame directly.
* `ReadRat`: the rational block of `q` from the code `encRat q`, a framed `encIntBin q.num`
  followed by `Nat.bits q.den`; it runs `ReadFramedNat` and `ReadNat` on renamed registers.

Each routine has a specification `exec` and a version `exec_rename` on injectively renamed
registers that also keeps every register outside the bank.

## Main definitions

* `SingleExponentialLIP.WordRAM.BitsHolds`, `SingleExponentialLIP.WordRAM.bitsEnd`.
* `SingleExponentialLIP.WordRAM.IntHolds`, `SingleExponentialLIP.WordRAM.intEnd`,
  `SingleExponentialLIP.WordRAM.RatHolds`, `SingleExponentialLIP.WordRAM.ratEnd`.
* `program`, `time`, `alloc` in the namespaces `Unframe`, `ReadNat`, `WriteNat`, `Frame`,
  `Append`, `ReadInt`, `WriteInt`, `ReadFramedNat`, `ReadRat`.

## Main results

* `BitsHolds.of_eqOn`, `BitsHolds.unique`, `bitsHolds_init`, `BitsHolds.outputList_eq`,
  `IntHolds.of_eqOn`, `RatHolds.of_eqOn`.
* `exec` and `exec_rename` in each routine namespace.
* `Bits.holds_of_cells`: a block whose cells are the base-`radix w` digits of `n`, with the
  digit count pinned down by `radix w ^ (D - 1) ≤ n < radix w ^ D`, stores `n`.
-/

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword
open Turing.MultiTapeTM (frame frame_cons length_frame frame_ne_nil encIntBin encIntBin_apply encRat
  encRat_apply encPair_apply encNat_apply)

/-! ### Bit blocks -/

/-- The block at address `p` stores the bit string `u`: its first cell holds the length and the
following cells hold the bits, `0` or `1`, in order. The word size plays no role; it is an
argument for uniformity with `Holds`. -/
def BitsHolds (_w : ℕ) (m : ℕ → ℕ) (p : ℕ) (u : List Bool) : Prop :=
  m p = u.length ∧ ∀ i < u.length, m (p + 1 + i) = (u.getD i false).toNat

/-- The first address after the bit block of `u` at `p`. -/
def bitsEnd (p : ℕ) (u : List Bool) : ℕ := p + 1 + u.length

/-- **Frame.** A bit block stays valid when the memory is unchanged on it. -/
theorem BitsHolds.of_eqOn {w : ℕ} {m m' : ℕ → ℕ} {p : ℕ} {u : List Bool} (h : BitsHolds w m p u)
    (hmm' : ∀ a, p ≤ a → a < bitsEnd p u → m' a = m a) : BitsHolds w m' p u := by
  obtain ⟨h0, h1⟩ := h
  refine ⟨?_, fun i hi => ?_⟩
  · rw [hmm' p le_rfl (by unfold bitsEnd; omega), h0]
  · rw [hmm' (p + 1 + i) (by omega) (by unfold bitsEnd; omega), h1 i hi]

/-- A block stores at most one bit string. -/
theorem BitsHolds.unique {w : ℕ} {m : ℕ → ℕ} {p : ℕ} {u u' : List Bool} (h : BitsHolds w m p u)
    (h' : BitsHolds w m p u') : u = u' := by
  obtain ⟨h0, h1⟩ := h
  obtain ⟨h0', h1'⟩ := h'
  have hlen : u.length = u'.length := h0.symm.trans h0'
  refine List.ext_getElem hlen fun i hi hi' => ?_
  have e := (h1 i hi).symm.trans (h1' i (hlen ▸ hi))
  rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hi'] at e
  cases hb : u[i] <;> cases hb' : u'[i] <;> simp_all

/-- The initial memory on the input `u`, one bit per word, holds the bit block of `u` at
address `0`. -/
theorem bitsHolds_init {r : ℕ} (w : ℕ) (u : List Bool) :
    BitsHolds w (Data.init (r := r) (u.map Bool.toNat)).mem 0 u := by
  refine ⟨by simp, fun i _ => ?_⟩
  rw [Nat.zero_add, Nat.add_comm, Data.init_mem_succ, ← List.getD_map u false Bool.toNat]
  rfl

/-- A bit block is the length-prefixed output array of `ExecutesList`, one bit per word. -/
theorem BitsHolds.outputList_eq {w : ℕ} {m : ℕ → ℕ} {p : ℕ} {u : List Bool}
    (h : BitsHolds w m p u) : outputList m p = u.map Bool.toNat := by
  refine List.ext_getElem (by simp [h.1]) fun i hi _ => ?_
  rw [getElem_outputList, List.getElem_map, h.2 i (by simpa [h.1] using hi),
    List.getD_eq_getElem]

/-! ### Helper lemmas -/

namespace Bits

/-- Reading inside a suffix: if `u.drop i = v ++ r`, the bits of `u` from position `i` on are
those of `v`. -/
theorem getD_of_drop_eq {u v r : List Bool} {i : ℕ} (h : u.drop i = v ++ r) {j : ℕ}
    (hj : j < v.length) : u.getD (i + j) false = v.getD j false := by
  rw [List.getD_eq_getElem?_getD, ← List.getElem?_drop, h, ← List.getD_eq_getElem?_getD,
    List.getD_append _ _ _ _ hj]

/-- A nonempty word at position `i` fits in the string. -/
theorem length_le_of_drop_eq {u v r : List Bool} {i : ℕ} (h : u.drop i = v ++ r) (hv : v ≠ []) :
    i + v.length ≤ u.length := by
  have hl := congrArg List.length h
  rw [List.length_drop, List.length_append] at hl
  have : v.length ≠ 0 := by simpa using hv
  omega

/-- The marker bits of a frame: position `2 s` holds `true` for `s < v.length`. -/
theorem frame_getD_two_mul {v : List Bool} {s : ℕ} (hs : s < v.length) :
    (frame v).getD (2 * s) false = true := by
  induction v generalizing s with
  | nil => simp at hs
  | cons c v ih =>
    rcases s with _ | s
    · simp
    · rw [frame_cons, show 2 * (s + 1) = 2 * s + 1 + 1 by omega, List.getD_cons_succ,
        List.getD_cons_succ]
      exact ih (by simpa using hs)

/-- The data bits of a frame: position `2 s + 1` holds bit `s` of `v`. -/
theorem frame_getD_two_mul_add_one {v : List Bool} {s : ℕ} (hs : s < v.length) :
    (frame v).getD (2 * s + 1) false = v.getD s false := by
  induction v generalizing s with
  | nil => simp at hs
  | cons c v ih =>
    rcases s with _ | s
    · simp
    · rw [frame_cons, show 2 * (s + 1) + 1 = 2 * s + 1 + 1 + 1 by omega, List.getD_cons_succ,
        List.getD_cons_succ, List.getD_cons_succ]
      exact ih (by simpa using hs)

/-- The end marker of a frame: position `2 v.length` holds `false`. -/
theorem frame_getD_two_mul_length (v : List Bool) :
    (frame v).getD (2 * v.length) false = false := by
  induction v with
  | nil => simp
  | cons c v ih =>
    rw [frame_cons, List.length_cons, show 2 * (v.length + 1) = 2 * v.length + 1 + 1 by omega,
      List.getD_cons_succ, List.getD_cons_succ]
    exact ih

/-- Bit `k` of `Nat.bits n` is `Nat.testBit n k`. -/
theorem getD_bits (n k : ℕ) : (Nat.bits n).getD k false = n.testBit k := by
  rw [Nat.testBit_eq_inth, ← List.getD_default_eq_getI]
  rfl

/-- Bit `k` of `Nat.bits n`, as a word, is `n / 2 ^ k % 2`. -/
theorem toNat_getD_bits (n k : ℕ) : ((Nat.bits n).getD k false).toNat = n / 2 ^ k % 2 := by
  rw [getD_bits, Nat.toNat_testBit]

/-- `n` is below `2` to the number of its bits. -/
theorem lt_two_pow_length_bits (n : ℕ) : n < 2 ^ (Nat.bits n).length := by
  rw [Nat.size_eq_bits_len]
  exact Nat.lt_size_self n

/-- The top bit of `Nat.bits n` is set: `Nat.bits n` has no trailing `false`. -/
theorem two_pow_length_bits_le {n : ℕ} (hn : 0 < (Nat.bits n).length) :
    2 ^ ((Nat.bits n).length - 1) ≤ n := by
  rw [Nat.size_eq_bits_len] at *
  exact Nat.lt_size.1 (by omega)

/-- Dropping `k` bits. -/
theorem length_bits_div_two_pow (n k : ℕ) :
    (Nat.bits (n / 2 ^ k)).length = (Nat.bits n).length - k := by
  rw [← Nat.shiftRight_eq_div_pow, Nat.bits_shiftRight, List.length_drop]

/-- Appending bit `a + j` to the partial digit `n / 2 ^ a % 2 ^ j`. -/
theorem div_mod_two_pow_succ (n a j : ℕ) :
    n / 2 ^ a % 2 ^ (j + 1) = n / 2 ^ a % 2 ^ j + n / 2 ^ (a + j) % 2 * 2 ^ j := by
  rw [Nat.mod_pow_succ, Nat.div_div_eq_div_mul, ← pow_add, Nat.mul_comm (2 ^ j)]

/-- The powers of the radix are powers of two. -/
theorem radix_pow (w q : ℕ) : radix w ^ q = 2 ^ (w / 2 * q) := by
  rw [radix, ← pow_mul]

/-- Bit `j < h` of the digit `n / 2 ^ a % 2 ^ h` is bit `a + j` of `n`. -/
theorem div_two_pow_mod_digit (n a h j : ℕ) (hj : j < h) :
    n / 2 ^ a % 2 ^ h / 2 ^ j % 2 = n / 2 ^ (a + j) % 2 := by
  rw [← Nat.toNat_testBit, ← Nat.toNat_testBit, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow,
    Nat.add_comm j a]
  simp [hj]

/-- Halving after `j` halvings. -/
theorem div_div_two (m j : ℕ) : m / 2 ^ j / 2 = m / 2 ^ (j + 1) := by
  rw [Nat.div_div_eq_div_mul, pow_succ]

/-- **Building a block from its digits.** If the cells after `m p = D` are the base-`radix w`
digits of `n` and `radix w ^ (D - 1) ≤ n < radix w ^ D` (the first bound only for `D > 0`), then
the block stores `n`. -/
theorem holds_of_cells {w : ℕ} (hw : 2 ≤ w) {m : ℕ → ℕ} {p n D : ℕ}
    (hlen : m p = D) (hcell : ∀ t < D, m (p + 1 + t) = n / radix w ^ t % radix w)
    (hlt : n < radix w ^ D) (hge : 0 < D → radix w ^ (D - 1) ≤ n) : Holds w m p n := by
  have h1 := one_lt_radix hw
  have hD : digitLen w n = D := by
    apply le_antisymm
    · exact (Nat.digits_length_le_iff h1 n).2 hlt
    · rcases Nat.eq_zero_or_pos D with rfl | hD
      · exact Nat.zero_le _
      · have := (Nat.lt_digits_length_iff h1 n).2 (hge hD)
        unfold digitLen digitsOf
        omega
  refine ⟨by rw [hlen, hD], fun t ht => ?_⟩
  rw [hcell t (hD ▸ ht), digitsOf, Nat.getD_digits _ _ (by omega)]

/-- The digit cells of a number block. -/
theorem holds_cell {w : ℕ} (hw : 2 ≤ w) {m : ℕ → ℕ} {p n : ℕ} (h : Holds w m p n) {t : ℕ}
    (ht : t < digitLen w n) : m (p + 1 + t) = n / radix w ^ t % radix w := by
  rw [h.2 t ht, digitsOf, Nat.getD_digits _ _ (by have := one_lt_radix hw; omega)]

/-- A number is below the radix to its digit count. -/
theorem lt_radix_pow_digitLen {w : ℕ} (hw : 2 ≤ w) (n : ℕ) : n < radix w ^ digitLen w n :=
  Nat.lt_base_pow_length_digits (one_lt_radix hw)

/-- The top digit of a number is nonzero. -/
theorem radix_pow_digitLen_le {w n : ℕ} (hw : 2 ≤ w) (hD : 0 < digitLen w n) :
    radix w ^ (digitLen w n - 1) ≤ n :=
  (Nat.lt_digits_length_iff (one_lt_radix hw) n).1 (by
    unfold digitLen at hD ⊢
    unfold digitsOf at *
    omega)

/-- One store extends a written prefix (`prefix_write_step`, with the address and the stored
value given up to equality). -/
theorem prefix_write {m₀ m : ℕ → ℕ} {e : ℕ → ℕ} {d j a c : ℕ}
    (hm : ∀ i < j, m (d + i) = e i) (hf : ∀ a, ¬(d ≤ a ∧ a < d + j) → m a = m₀ a)
    (ha : a = d + j) (hc : c = e j) :
    (∀ i < j + 1, Function.update m a c (d + i) = e i) ∧
      ∀ b, ¬(d ≤ b ∧ b < d + (j + 1)) → Function.update m a c b = m₀ b :=
  prefix_write_step hm hf (by rw [ha, hc])

end Bits

open Bits

/-! ### Unframing -/

namespace Unframe

/-- The bit block containing the frame (preserved). -/
abbrev pa : Fin 9 := 0
/-- The position where the frame starts; on exit, the position after the frame. -/
abbrev pos : Fin 9 := 1
/-- The first free address. -/
abbrev frontier : Fin 9 := 2
/-- The result: the address of the new bit block. -/
abbrev res : Fin 9 := 3
/-- Constant one. -/
abbrev one : Fin 9 := 4
/-- The next address to write. -/
abbrev dst : Fin 9 := 5
/-- The address of the frame symbol being read. -/
abbrev src : Fin 9 := 6
/-- The marker bit of the current frame symbol. -/
abbrev t : Fin 9 := 7
/-- The data bit; scratch. -/
abbrev c : Fin 9 := 8

/-- Copy one framed bit: read the data bit after the marker, store it, read the next marker. -/
def body : Code .standard 9 := ram[
  src ← src + one; c ← *src; *dst ← c; dst ← dst + one; src ← src + one; t ← *src ]

/-- Copy the data bits of the frame starting at position `pos` while the marker is `1`, then
store the length and return the position after the frame in `pos`. -/
def program : Code .standard 9 := ram[
  one ← #1; res ← frontier; dst ← frontier + one; src ← pa + pos; src ← src + one; t ← *src;
  while t = one do [ ⟪body⟫ ];
  c ← dst - res; c ← c - one; *res ← c; frontier ← dst; pos ← src - pa ]

/-- The memory used, for a word of `lv` bits: the result block. -/
def alloc (lv : ℕ) : ℕ := lv + 1

/-- The instruction bound, for a word of `lv` bits. -/
def time (lv : ℕ) : ℕ := 8 * lv + 13

/-- **Unframing.** If the bits of the block `u` from position `i` on start with `frame v`, the
program writes the bit block of `v` at the frontier `f` and sets `pos` to the position
`i + 2 v.length + 1` after the frame, within `8 v.length + 13` instructions. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 9) {u v rest : List Bool} {i f : ℕ}
    (hf : x.regs frontier = f) (hi : x.regs pos = i)
    (hpa : BitsHolds w x.mem (x.regs pa) u) (hpaf : bitsEnd (x.regs pa) u ≤ f)
    (hu : u.drop i = frame v ++ rest) (hfit : Fits w (f + alloc v.length)) :
    ∃ y, ExecWithin w program x y (time v.length) ∧
      y.regs res = f ∧ BitsHolds w y.mem f v ∧
      bitsEnd f v ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc v.length ∧
      y.regs pos = i + 2 * v.length + 1 ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs pa = x.regs pa := by
  obtain ⟨p, hp⟩ : ∃ p, x.regs pa = p := ⟨_, rfl⟩
  rw [hp] at hpa hpaf
  obtain ⟨hlen, hbits⟩ := hpa
  unfold bitsEnd at hpaf
  unfold alloc at hfit
  have h1 : Fits w 1 := fits_one (by omega)
  have hlu : i + (2 * v.length + 1) ≤ u.length := by
    simpa using length_le_of_drop_eq hu (frame_ne_nil v)
  -- the symbols of the frame, read from the input block
  have hcell (a j : ℕ) (ha : a = p + 1 + (i + j)) (hj : j < 2 * v.length + 1) :
      x.mem a = ((frame v).getD j false).toNat := by
    rw [ha, hbits _ (by omega), getD_of_drop_eq hu (by simpa using hj)]
  let I (y : Data 9) : Prop :=
    ∃ k ≤ v.length, y.regs src = p + 1 + i + 2 * k ∧ y.regs dst = f + 1 + k ∧
      y.regs t = ((frame v).getD (2 * k) false).toNat ∧
      y.regs pa = p ∧ y.regs pos = i ∧ y.regs frontier = f ∧ y.regs res = f ∧
      y.regs one = 1 ∧ (∀ j < k, y.mem (f + 1 + j) = (v.getD j false).toNat) ∧
      ∀ a, ¬(f + 1 ≤ a ∧ a < f + 1 + k) → y.mem a = x.mem a
  let μ (y : Data 9) : ℕ := v.length - (y.regs dst - (f + 1))
  have hstep (y : Data 9) (hy : I y) (hc : (Cond.eq t one).Holds y) :
      ∃ z, ExecWithin w body y z 6 ∧ I z ∧ μ z < μ y := by
    obtain ⟨k, hk, hys, hyd, hyt, hya, hyi, hyf, hyr, hyo, hpre, hout⟩ := hy
    have hkv : k < v.length := by
      by_contra hkv
      rw [Cond.holds_eq, hyt, hyo, show k = v.length by omega, frame_getD_two_mul_length] at hc
      exact absurd hc (by decide)
    have hread₁ : y.mem (p + 1 + i + 2 * k + 1) = (v.getD k false).toNat := by
      rw [hout _ (by omega), hcell _ (2 * k + 1) (by omega) (by omega),
        frame_getD_two_mul_add_one hkv]
    have hread₂ : y.mem (p + 1 + i + 2 * k + 1 + 1) =
        ((frame v).getD (2 * (k + 1)) false).toNat := by
      rw [hout _ (by omega), hcell _ (2 * (k + 1)) (by omega) (by omega)]
    obtain ⟨hpre₁, hout₁⟩ := prefix_write (c := (v.getD k false).toNat) hpre hout rfl rfl
    unfold body
    wram_exec [hys, hyd, hyo, hread₁, hread₂]
    refine ⟨⟨k + 1, by omega, ?_⟩, ?_⟩
    · wram_simp [hys, hyd, hyo, hya, hyi, hyf, hyr]
      simp only [Data.write_mem, Data.set_mem]
      exact ⟨by omega, by omega, hpre₁, hout₁⟩
    · simp only [μ]
      wram_simp [hyd]
      omega
  have hread₀ : x.mem (p + i + 1) = ((frame v).getD 0 false).toNat :=
    hcell _ 0 (by omega) (by omega)
  unfold program
  wram_exec [hf, hi, hp, hread₀]
  refine WP.name fun x₀ hx₀ => ?_
  have hx₀I : I x₀ := by
    refine ⟨0, Nat.zero_le _, ?_⟩
    subst hx₀
    wram_simp [hf, hi, hp, hread₀]
    exact ⟨by omega, fun _ h => h.elim, fun _ _ => trivial⟩
  have hμ₀ : μ x₀ = v.length := by subst hx₀; simp only [μ]; wram_simp [hf]
  obtain ⟨y, hrun, ⟨k, hk, hys, hyd, hyt, hya, hyi, hyf, hyr, hyo, hpre, hout⟩, hcy⟩ :=
    ExecWithin.loop_invariant I μ hstep hx₀I
  rw [hμ₀] at hrun
  have hkv : k = v.length := by
    by_contra hkv
    rw [Cond.holds_eq, hyt, hyo, frame_getD_two_mul (by omega)] at hcy
    exact hcy rfl
  subst hkv
  refine WP.of_execWithin hrun ?_
  wram_exec [hyd, hyr, hyo, hys, hya]
  simp only [BitsHolds, bitsEnd, alloc, time]
  wram_simp [hyd, hyr, hyo, hys, hya, hp]
  refine ⟨by omega, ⟨by omega, hpre⟩, by omega, by omega, by omega, fun a ha => ?_⟩
  simp only [Data.write_mem, Data.set_mem]
  rw [Function.update_of_ne (by omega), hout a (by omega)]

/-- `Unframe.exec` on any injectively chosen registers; the registers outside the bank keep
their values. -/
theorem exec_rename {r w : ℕ} (g : Fin 9 → Fin r) (hg : g.Injective) (hw : 2 ≤ w) (x : Data r)
    {u v rest : List Bool} {i f : ℕ} (hf : x.regs (g frontier) = f) (hi : x.regs (g pos) = i)
    (hpa : BitsHolds w x.mem (x.regs (g pa)) u) (hpaf : bitsEnd (x.regs (g pa)) u ≤ f)
    (hu : u.drop i = frame v ++ rest) (hfit : Fits w (f + alloc v.length)) :
    ∃ y, ExecWithin w (program.rename g) x y (time v.length) ∧
      y.regs (g res) = f ∧ BitsHolds w y.mem f v ∧
      bitsEnd f v ≤ y.regs (g frontier) ∧ y.regs (g frontier) ≤ f + alloc v.length ∧
      y.regs (g pos) = i + 2 * v.length + 1 ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs (g pa) = x.regs (g pa) ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hf hi hpa hpaf hu hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, hframe⟩

end Unframe

/-! ### Reading a natural number -/

namespace ReadNat

/-- The bit block holding the bits (preserved). -/
abbrev pa : Fin 12 := 0
/-- The position of the lowest bit (preserved). -/
abbrev pos : Fin 12 := 1
/-- The first free address. -/
abbrev frontier : Fin 12 := 2
/-- The result: the address of the new number block. -/
abbrev res : Fin 12 := 3
/-- The radix `radix w` (preserved). -/
abbrev beta : Fin 12 := 4
/-- Constant one. -/
abbrev one : Fin 12 := 5
/-- The address of the next digit to store. -/
abbrev dst : Fin 12 := 6
/-- The address of the next bit to read. -/
abbrev src : Fin 12 := 7
/-- The end of the bit block. -/
abbrev stop : Fin 12 := 8
/-- The current digit, accumulated so far. -/
abbrev d : Fin 12 := 9
/-- The weight `2 ^ j` of the next bit in the current digit. -/
abbrev wt : Fin 12 := 10
/-- The bit read; scratch. -/
abbrev c : Fin 12 := 11

/-- Add one bit to the current digit; store the digit when it is full. -/
def body : Code .standard 12 := ram[
  c ← *src; c ← c * wt; d ← d + c; wt ← wt + wt; src ← src + one;
  if wt = beta then [ *dst ← d; dst ← dst + one; d ← #0; wt ← #1 ] else [ c ← c ] ]

/-- Pack the bits from position `pos` to the end of the block into digits, store the partial
top digit if there is one, and store the digit count. -/
def program : Code .standard 12 := ram[
  one ← #1; res ← frontier; dst ← frontier + one; src ← pa + pos; src ← src + one;
  stop ← *pa; stop ← pa + stop; stop ← stop + one; d ← #0; wt ← #1;
  while src < stop do [ ⟪body⟫ ];
  if one < wt then [ *dst ← d; dst ← dst + one ] else [ c ← c ];
  c ← dst - res; c ← c - one; *res ← c; frontier ← dst ]

/-- The memory used, for a number of `lb` bits: at most the result block of `lb` digits. -/
def alloc (lb : ℕ) : ℕ := lb + 1

/-- The instruction bound, for a number of `lb` bits. -/
def time (lb : ℕ) : ℕ := 12 * lb + 19

/-- **Reading a number.** If the bits of the block `u` from position `i` to its end are
`Nat.bits n`, the program writes the canonical number block of `n` (`Holds`, which has no leading
zero digit) at the frontier `f`, within `12 L + 19` instructions for `L` the number of bits. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 12) {u : List Bool} {i n f : ℕ}
    (hbeta : x.regs beta = radix w) (hf : x.regs frontier = f) (hi : x.regs pos = i)
    (hpa : BitsHolds w x.mem (x.regs pa) u) (hpaf : bitsEnd (x.regs pa) u ≤ f)
    (hiu : i ≤ u.length) (hu : u.drop i = Nat.bits n)
    (hfit : Fits w (f + alloc (Nat.bits n).length)) :
    ∃ y, ExecWithin w program x y (time (Nat.bits n).length) ∧
      y.regs res = f ∧ Holds w y.mem f n ∧
      blockEnd w f n ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc (Nat.bits n).length ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      y.regs beta = radix w ∧ y.regs pa = x.regs pa ∧ y.regs pos = x.regs pos := by
  obtain ⟨p, hp⟩ : ∃ p, x.regs pa = p := ⟨_, rfl⟩
  rw [hp] at hpa hpaf
  obtain ⟨hlen, hbits⟩ := hpa
  unfold bitsEnd at hpaf
  unfold alloc at hfit
  obtain ⟨L, hL⟩ : ∃ L, (Nat.bits n).length = L := ⟨_, rfl⟩
  obtain ⟨h, hh⟩ : ∃ h, w / 2 = h := ⟨_, rfl⟩
  rw [hL] at hfit ⊢
  have hh0 : 0 < h := by omega
  have hrad : radix w = 2 ^ h := by rw [radix, hh]
  have h1 : Fits w 1 := fits_one (by omega)
  have hβ : Fits w (radix w) := radix_fits hw
  have hlu : u.length = i + L := by
    have := congrArg List.length hu
    rw [List.length_drop, hL] at this
    omega
  -- the bits of `n`, read from the input block
  have hread (a k : ℕ) (ha : a = p + 1 + (i + k)) (hk : k < L) : x.mem a = n / 2 ^ k % 2 := by
    rw [ha, hbits _ (by omega), getD_of_drop_eq (r := []) (by rw [hu, List.append_nil])
      (by omega), toNat_getD_bits]
  -- after `h q + e` bits: `q` digits stored, the partial digit `d` and its next weight `2 ^ e`
  let P (j : ℕ) (y : Data 12) : Prop :=
    ∃ q e, e < h ∧ j = p + 1 + i + (h * q + e) ∧
      y.regs pa = p ∧ y.regs pos = i ∧ y.regs frontier = f ∧ y.regs res = f ∧
      y.regs beta = radix w ∧ y.regs one = 1 ∧ y.regs stop = p + 1 + i + L ∧
      y.regs dst = f + 1 + q ∧ y.regs d = n / 2 ^ (h * q) % 2 ^ e ∧ y.regs wt = 2 ^ e ∧
      (∀ t < q, y.mem (f + 1 + t) = n / radix w ^ t % radix w) ∧
      ∀ a, ¬(f + 1 ≤ a ∧ a < f + 1 + q) → y.mem a = x.mem a
  have hstep (y : Data 12) (hy : P (y.regs src) y) (hlt : y.regs src < p + 1 + i + L) :
      ∃ z, ExecWithin w body y z 10 ∧ P (y.regs src + 1) z ∧ z.regs src = y.regs src + 1 := by
    obtain ⟨q, e, he, hidx, hya, hyi, hyf, hyr, hyb, hyo, hys, hyd, hyd', hyw, hpre, hout⟩ := hy
    have hqL : q ≤ h * q := Nat.le_mul_of_pos_left q hh0
    have hbit : y.mem (y.regs src) = n / 2 ^ (h * q + e) % 2 := by
      rw [hout _ (by omega), hread _ (h * q + e) (by omega) (by omega)]
    have hpow : 2 ^ (e + 1) ≤ radix w := by
      rw [hrad]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have hfc : Fits w (n / 2 ^ (h * q + e) % 2 * 2 ^ e) := hβ.of_le (by
      have : n / 2 ^ (h * q + e) % 2 ≤ 1 := Nat.lt_succ_iff.1 (Nat.mod_lt _ (by norm_num))
      calc n / 2 ^ (h * q + e) % 2 * 2 ^ e ≤ 1 * 2 ^ e := Nat.mul_le_mul_right _ this
        _ ≤ radix w := by
          rw [one_mul]; exact le_trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ e)) hpow)
    have hfd : Fits w (n / 2 ^ (h * q) % 2 ^ e + n / 2 ^ (h * q + e) % 2 * 2 ^ e) := by
      rw [← div_mod_two_pow_succ]
      exact hβ.of_le ((Nat.mod_lt _ (by positivity)).le.trans hpow)
    have hfw : Fits w (2 ^ e + 2 ^ e) := hβ.of_le (by rw [← two_mul, ← pow_succ']; exact hpow)
    have hsum : n / 2 ^ (h * q) % 2 ^ e + n / 2 ^ (h * q + e) % 2 * 2 ^ e =
        n / 2 ^ (h * q) % 2 ^ (e + 1) := (div_mod_two_pow_succ _ _ _).symm
    unfold body
    wram_exec [hbit, hyw, hyd', hyo, hyb, hyd]
    · -- the digit is full: store it and start the next one
      have he1 : e + 1 = h := by
        have : 2 ^ (e + 1) = 2 ^ h := by rw [pow_succ, mul_two, hc, hrad]
        exact Nat.pow_right_injective (le_refl 2) this
      have hdig : n / 2 ^ (h * q) % 2 ^ e + n / 2 ^ (h * q + e) % 2 * 2 ^ e =
          n / radix w ^ q % radix w := by
        rw [hsum, he1, radix_pow, hh, hrad]
      obtain ⟨hpre₁, hout₁⟩ := prefix_write hpre hout rfl hdig
      refine ⟨⟨q + 1, 0, hh0, by rw [hidx, Nat.mul_succ]; omega, ?_⟩, by wram_simp⟩
      wram_simp [hya, hyi, hyf, hyr, hyb, hyo, hys]
      simp only [Data.write_mem, Data.set_mem, pow_zero, Nat.mod_one]
      refine ⟨by omega, ?_, ?_, hpre₁, hout₁⟩ <;> simp
    · -- the digit continues
      have he1 : e + 1 < h := by
        have : e + 1 ≠ h := by
          rintro rfl
          exact hc (by rw [hrad, pow_succ, mul_two])
        omega
      refine ⟨⟨q, e + 1, he1, by rw [hidx]; omega, ?_⟩, by wram_simp⟩
      wram_simp [hya, hyi, hyf, hyr, hyb, hyo, hys, hyd]
      exact ⟨hsum, by rw [pow_succ, mul_two], hpre, hout⟩
  unfold program
  wram_exec [hf, hi, hp, hlen, hlu]
  refine WP.name fun x₀ hx₀ => ?_
  have hx₀P : P (x₀.regs src) x₀ := by
    refine ⟨0, 0, hh0, ?_⟩
    subst hx₀
    wram_simp [hf, hi, hp, hlen, hlu, hbeta]
    refine ⟨by omega, by omega, by simp [Nat.mod_one], by simp, fun _ h => h.elim,
      fun _ _ => trivial⟩
  have hx₀s : x₀.regs src = p + 1 + i := by subst hx₀; wram_simp [hp, hi]; omega
  obtain ⟨y, hrun, ⟨q, e, he, hidx, hya, hyi, hyf, hyr, hyb, hyo, hys, hyd, hyd', hyw, hpre,
      hout⟩, hysrc⟩ :=
    ExecWithin.loop_count P
      (fun _ hy => by obtain ⟨_, _, _, _, _, _, _, _, _, _, h, _⟩ := hy; exact h)
      hstep (by omega) hx₀P
  rw [hx₀s, show p + 1 + i + L - (p + 1 + i) = L by omega] at hrun
  have hLq : L = h * q + e := by omega
  have hqL : q ≤ h * q := Nat.le_mul_of_pos_left q hh0
  have hnL : n < 2 ^ L := hL ▸ lt_two_pow_length_bits n
  have hnL' : 0 < L → 2 ^ (L - 1) ≤ n := fun h0 => hL ▸ two_pow_length_bits_le (hL ▸ h0)
  have hrq (t : ℕ) : radix w ^ t = 2 ^ (h * t) := by rw [radix_pow, hh]
  refine WP.of_execWithin hrun ?_
  rcases Nat.eq_zero_or_pos e with he0 | he0
  · -- no partial digit
    subst he0
    have hyw' : y.regs wt = 1 := by rw [hyw, pow_zero]
    wram_exec [hyo, hyw', hyd, hyr]
    simp only [time, alloc, blockEnd]
    wram_simp [hyo, hyw', hyd, hyr, hyf, hyb, hya, hyi, hp, hi]
    have hLq' : L = h * q := by omega
    have hD : Holds w (Function.update y.mem f (f + 1 + q - f - 1)) f n := by
      apply holds_of_cells hw (D := q)
      · rw [Function.update_self]; omega
      · intro t ht
        rw [Function.update_of_ne (by omega), hpre t ht]
      · rw [hrq, ← hLq']; exact hnL
      · intro hq0
        rw [hrq]
        calc 2 ^ (h * (q - 1)) ≤ 2 ^ (L - 1) :=
              Nat.pow_le_pow_right (by norm_num) (by rw [Nat.mul_sub_one]; omega)
          _ ≤ n := hnL' (by omega)
    have hDl := hD.1
    rw [Function.update_self] at hDl
    refine ⟨by omega, hD, by omega, by omega, fun a ha => ?_⟩
    simp only [Data.write_mem, Data.set_mem]
    rw [Function.update_of_ne (by omega), hout a (by omega)]
  · -- store the partial top digit
    have hc : 1 < 2 ^ e := Nat.one_lt_two_pow (by omega)
    wram_exec [hyo, hyw, hyd, hyd', hyr, hc]
    simp only [time, alloc, blockEnd]
    wram_simp [hyo, hyw, hyd, hyr, hyf, hyb, hya, hyi, hp, hi]
    have hlt : n / 2 ^ (h * q) < 2 ^ e := by
      rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.add_comm, ← hLq]
      exact hnL
    have htop : n / 2 ^ (h * q) % 2 ^ e = n / radix w ^ q % radix w := by
      rw [Nat.mod_eq_of_lt hlt, hrq, hrad, Nat.mod_eq_of_lt (lt_of_lt_of_le hlt
        (Nat.pow_le_pow_right (by norm_num) he.le))]
    have hD : Holds w (Function.update (Function.update y.mem (f + 1 + q)
        (n / 2 ^ (h * q) % 2 ^ e)) f (f + 1 + q + 1 - f - 1)) f n := by
      apply holds_of_cells hw (D := q + 1)
      · rw [Function.update_self]; omega
      · intro t ht
        rw [Function.update_of_ne (by omega)]
        rcases Nat.lt_succ_iff_lt_or_eq.1 ht with ht | rfl
        · rw [Function.update_of_ne (by omega), hpre t ht]
        · rw [Function.update_self, htop]
      · rw [hrq]
        calc n < 2 ^ L := hnL
          _ ≤ 2 ^ (h * (q + 1)) :=
              Nat.pow_le_pow_right (by norm_num) (by rw [Nat.mul_succ]; omega)
      · intro _
        rw [Nat.add_sub_cancel, hrq]
        calc 2 ^ (h * q) ≤ 2 ^ (L - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
          _ ≤ n := hnL' (by omega)
    have hDl := hD.1
    rw [Function.update_self] at hDl
    refine ⟨by omega, hD, by omega, by omega, fun a ha => ?_⟩
    simp only [Data.write_mem, Data.set_mem]
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), hout a (by omega)]

/-- `ReadNat.exec` on any injectively chosen registers; the registers outside the bank keep
their values. -/
theorem exec_rename {r w : ℕ} (g : Fin 12 → Fin r) (hg : g.Injective) (hw : 2 ≤ w) (x : Data r)
    {u : List Bool} {i n f : ℕ} (hbeta : x.regs (g beta) = radix w)
    (hf : x.regs (g frontier) = f) (hi : x.regs (g pos) = i)
    (hpa : BitsHolds w x.mem (x.regs (g pa)) u) (hpaf : bitsEnd (x.regs (g pa)) u ≤ f)
    (hiu : i ≤ u.length) (hu : u.drop i = Nat.bits n)
    (hfit : Fits w (f + alloc (Nat.bits n).length)) :
    ∃ y, ExecWithin w (program.rename g) x y (time (Nat.bits n).length) ∧
      y.regs (g res) = f ∧ Holds w y.mem f n ∧
      blockEnd w f n ≤ y.regs (g frontier) ∧
      y.regs (g frontier) ≤ f + alloc (Nat.bits n).length ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs (g beta) = radix w ∧
      y.regs (g pa) = x.regs (g pa) ∧ y.regs (g pos) = x.regs (g pos) ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hbeta hf hi hpa hpaf hiu hu hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, hframe⟩

end ReadNat

/-! ### Writing a natural number -/

namespace WriteNat

/-- The number block (preserved). -/
abbrev pa : Fin 13 := 0
/-- The first free address. -/
abbrev frontier : Fin 13 := 1
/-- The result: the address of the new bit block. -/
abbrev res : Fin 13 := 2
/-- The radix `radix w` (preserved). -/
abbrev beta : Fin 13 := 3
/-- Constant one. -/
abbrev one : Fin 13 := 4
/-- Constant two. -/
abbrev two : Fin 13 := 5
/-- Constant zero. -/
abbrev zero : Fin 13 := 6
/-- The address of the next bit to store. -/
abbrev dst : Fin 13 := 7
/-- The address of the current digit. -/
abbrev src : Fin 13 := 8
/-- The address of the top digit. -/
abbrev top : Fin 13 := 9
/-- The bits of the current digit not yet stored. -/
abbrev d : Fin 13 := 10
/-- The weight `2 ^ j` of the next bit within the current digit. -/
abbrev wt : Fin 13 := 11
/-- The bit stored; scratch. -/
abbrev c : Fin 13 := 12

/-- Store the low bit of a digit below the top one; after `⌊w / 2⌋` bits, load the next digit. -/
def body₁ : Code .standard 13 := ram[
  c ← d % two; *dst ← c; dst ← dst + one; d ← d / two; wt ← wt + wt;
  if wt = beta then [ src ← src + one; d ← *src; wt ← #1 ] else [ c ← c ] ]

/-- Store the low bit of the top digit. -/
def body₂ : Code .standard 13 := ram[ c ← d % two; *dst ← c; dst ← dst + one; d ← d / two ]

/-- The digits below the top one, the top digit until it is exhausted, and the length. -/
def loops : Code .standard 13 := ram[
  while src < top do [ ⟪body₁⟫ ];
  while zero < d do [ ⟪body₂⟫ ];
  c ← dst - res; c ← c - one; *res ← c; frontier ← dst ]

/-- Load the lowest digit (or `0` for the empty block), then run `loops`. -/
def program : Code .standard 13 := ram[
  one ← #1; two ← #2; zero ← #0; res ← frontier; dst ← frontier + one; src ← pa + one;
  top ← *pa; top ← pa + top; wt ← #1;
  if top < src then [ d ← #0 ] else [ d ← *src ];
  ⟪loops⟫ ]

/-- The memory used, for a number of `lb` bits: the result block. -/
def alloc (lb : ℕ) : ℕ := lb + 1

/-- The instruction bound, for a number of `lb` bits. -/
def time (lb : ℕ) : ℕ := 11 * lb + 20

/-- **Writing a number.** From the number block of `n`, the program writes the bit block of
`Nat.bits n` at the frontier `f`, within `11 L + 20` instructions for `L` the number of bits. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 13) {n f : ℕ}
    (hbeta : x.regs beta = radix w) (hf : x.regs frontier = f)
    (hpa : Holds w x.mem (x.regs pa) n) (hpaf : blockEnd w (x.regs pa) n ≤ f)
    (hfit : Fits w (f + alloc (Nat.bits n).length)) :
    ∃ y, ExecWithin w program x y (time (Nat.bits n).length) ∧
      y.regs res = f ∧ BitsHolds w y.mem f (Nat.bits n) ∧
      bitsEnd f (Nat.bits n) ≤ y.regs frontier ∧
      y.regs frontier ≤ f + alloc (Nat.bits n).length ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs beta = radix w ∧ y.regs pa = x.regs pa := by
  obtain ⟨p, hp⟩ : ∃ p, x.regs pa = p := ⟨_, rfl⟩
  rw [hp] at hpa hpaf
  obtain ⟨D, hD⟩ : ∃ D, digitLen w n = D := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L, (Nat.bits n).length = L := ⟨_, rfl⟩
  obtain ⟨h, hh⟩ : ∃ h, w / 2 = h := ⟨_, rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ δ : ℕ → ℕ, ∀ t, δ t = n / radix w ^ t % radix w := ⟨_, fun _ => rfl⟩
  obtain ⟨k₀, hk₀⟩ : ∃ k₀, h * (D - 1) = k₀ := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, n / 2 ^ k₀ = T := ⟨_, rfl⟩
  unfold blockEnd at hpaf
  unfold alloc at hfit
  rw [hD] at hpaf
  rw [hL] at hfit ⊢
  have hh0 : 0 < h := by omega
  have hrad : radix w = 2 ^ h := by rw [radix, hh]
  have hrq (t : ℕ) : radix w ^ t = 2 ^ (h * t) := by rw [radix_pow, hh]
  have h1 : Fits w 1 := fits_one (by omega)
  have h2 : Fits w 2 := (Nat.lt_pow_self (by norm_num : 1 < 2)).trans_le
    (Nat.pow_le_pow_right (by norm_num) hw)
  have hβ : Fits w (radix w) := radix_fits hw
  have hlen : x.mem p = D := by rw [hpa.1, hD]
  have hcell (t : ℕ) (ht : t < D) : x.mem (p + 1 + t) = δ t := by
    rw [holds_cell hw hpa (by omega), hδ]
  have hδlt (t : ℕ) : δ t < radix w := by
    rw [hδ]; exact Nat.mod_lt _ (by have := one_lt_radix hw; omega)
  have hbit (t j : ℕ) (hj : j < h) : δ t / 2 ^ j % 2 = n / 2 ^ (h * t + j) % 2 := by
    rw [hδ, hrq, hrad, div_two_pow_mod_digit _ _ _ _ hj]
  have hnD : n < radix w ^ D := hD ▸ lt_radix_pow_digitLen hw n
  -- the top digit is `T = n / 2 ^ k₀`, and the bits of `n` are `k₀` bits of the lower digits
  -- followed by the bits of `T`
  have htopδ : δ (D - 1) = T := by
    rcases Nat.eq_zero_or_pos D with hD0 | hD0
    · have hn0 : n = 0 := by
        rw [hD0, pow_zero] at hnD
        omega
      subst hn0
      rw [hδ, ← hT]
      simp
    · rw [hδ, ← hT, ← hk₀, ← hrq, Nat.mod_eq_of_lt]
      rw [Nat.div_lt_iff_lt_mul (pow_pos (by have := one_lt_radix hw; omega) _), ← pow_succ',
        Nat.sub_add_cancel hD0]
      exact hnD
  have hTlt : T < radix w := htopδ ▸ hδlt _
  have hbitT (j : ℕ) : T / 2 ^ j % 2 = n / 2 ^ (k₀ + j) % 2 := by
    rw [← hT, Nat.div_div_eq_div_mul, ← pow_add]
  have hLk : L = k₀ + (Nat.bits T).length := by
    rw [← hT, length_bits_div_two_pow, hL]
    rcases Nat.eq_zero_or_pos D with hD0 | hD0
    · rw [← hk₀, hD0]; simp
    · have h2k : 2 ^ k₀ ≤ n := by
        rw [← hk₀, ← hrq, ← hD]
        exact radix_pow_digitLen_le hw (by omega)
      have : k₀ < L := by
        rw [← hL, Nat.size_eq_bits_len]
        exact Nat.lt_size.2 h2k
      omega
  have hk₀L : k₀ ≤ L := by omega
  -- the digits below the top one: digit `t`, of which `j` bits are stored
  let I₁ (y : Data 13) : Prop :=
    ∃ t j, (t + 1 < D ∧ j < h ∨ t = D - 1 ∧ j = 0) ∧ y.regs src = p + 1 + t ∧
      y.regs dst = f + 1 + (h * t + j) ∧ y.regs d = δ t / 2 ^ j ∧ y.regs wt = 2 ^ j ∧
      y.regs pa = p ∧ y.regs frontier = f ∧ y.regs res = f ∧ y.regs beta = radix w ∧
      y.regs one = 1 ∧ y.regs two = 2 ∧ y.regs zero = 0 ∧ y.regs top = p + D ∧
      (∀ s < h * t + j, y.mem (f + 1 + s) = n / 2 ^ s % 2) ∧
      ∀ a, ¬(f + 1 ≤ a ∧ a < f + 1 + (h * t + j)) → y.mem a = x.mem a
  let μ₁ (y : Data 13) : ℕ := k₀ - (y.regs dst - (f + 1))
  have hstep₁ (y : Data 13) (hy : I₁ y) (hc : (Cond.lt src top).Holds y) :
      ∃ z, ExecWithin w body₁ y z 9 ∧ I₁ z ∧ μ₁ z < μ₁ y := by
    obtain ⟨t, j, htj, hys, hyd, hyd', hyw, hya, hyf, hyr, hyb, hyo, hy2, hyz, hyt, hpre,
      hout⟩ := hy
    have htD : t + 1 < D := by
      rw [Cond.holds_lt, hys, hyt] at hc
      omega
    have hj : j < h := by omega
    have hmul : h * (t + 1) ≤ k₀ := by rw [← hk₀]; exact Nat.mul_le_mul_left _ (by omega)
    have hmul' : h * (t + 1) = h * t + h := Nat.mul_succ h t
    have hpow : 2 ^ (j + 1) ≤ radix w := by
      rw [hrad]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have hfd : Fits w (δ t / 2 ^ j / 2) :=
      hβ.of_le ((Nat.div_le_self _ _).trans ((Nat.div_le_self _ _).trans (hδlt t).le))
    have hfc : Fits w (δ t / 2 ^ j % 2) :=
      h1.of_le (Nat.lt_succ_iff.1 (Nat.mod_lt _ (by norm_num)))
    have hfw : Fits w (2 ^ j + 2 ^ j) := hβ.of_le (by rw [← two_mul, ← pow_succ']; exact hpow)
    obtain ⟨hpre₁, hout₁⟩ := prefix_write (c := δ t / 2 ^ j % 2) hpre hout rfl
      (by rw [hbit t j hj])
    have hnext : y.mem (p + 1 + t + 1) = δ (t + 1) := by
      rw [hout _ (by omega)]; exact hcell (t + 1) (by omega)
    unfold body₁
    wram_exec [hyd, hyd', hyw, hy2, hyo, hyb, hys, hnext]
    · -- the digit is done: load the next one
      have hj1 : j + 1 = h := by
        have : 2 ^ (j + 1) = 2 ^ h := by rw [pow_succ, mul_two, hc, hrad]
        exact Nat.pow_right_injective (le_refl 2) this
      refine ⟨⟨t + 1, 0, ?_, ?_⟩, ?_⟩
      · by_cases ht2 : t + 1 + 1 < D
        · exact Or.inl ⟨ht2, hh0⟩
        · exact Or.inr ⟨by omega, rfl⟩
      · wram_simp [hya, hyf, hyr, hyb, hyo, hy2, hyz, hyt]
        simp only [Data.write_mem, Data.set_mem]
        have heq : h * (t + 1) = h * t + j + 1 := by omega
        rw [heq]
        exact ⟨by omega, by omega, by rw [pow_zero, Nat.div_one], by rw [pow_zero], hpre₁, hout₁⟩
      · simp only [μ₁]
        wram_simp [hyd]
        omega
    · -- the digit continues
      have hj1 : j + 1 < h := by
        have : j + 1 ≠ h := by
          rintro rfl
          exact hc (by rw [hrad, pow_succ, mul_two])
        omega
      refine ⟨⟨t, j + 1, Or.inl ⟨htD, hj1⟩, ?_⟩, ?_⟩
      · wram_simp [hya, hyf, hyr, hyb, hyo, hy2, hyz, hyt, hys]
        simp only [Data.write_mem, Data.set_mem]
        exact ⟨by omega, div_div_two _ _, by rw [pow_succ, mul_two], hpre₁, hout₁⟩
      · simp only [μ₁]
        wram_simp [hyd]
        omega
  -- the top digit, of which `j` bits are stored
  let I₂ (y : Data 13) : Prop :=
    ∃ j ≤ (Nat.bits T).length, y.regs d = T / 2 ^ j ∧ y.regs dst = f + 1 + (k₀ + j) ∧
      y.regs pa = p ∧ y.regs frontier = f ∧ y.regs res = f ∧ y.regs beta = radix w ∧
      y.regs one = 1 ∧ y.regs two = 2 ∧ y.regs zero = 0 ∧
      (∀ s < k₀ + j, y.mem (f + 1 + s) = n / 2 ^ s % 2) ∧
      ∀ a, ¬(f + 1 ≤ a ∧ a < f + 1 + (k₀ + j)) → y.mem a = x.mem a
  let μ₂ (y : Data 13) : ℕ := (Nat.bits (y.regs d)).length
  have hstep₂ (y : Data 13) (hy : I₂ y) (hc : (Cond.lt zero d).Holds y) :
      ∃ z, ExecWithin w body₂ y z 4 ∧ I₂ z ∧ μ₂ z < μ₂ y := by
    obtain ⟨j, hj, hyd', hyd, hya, hyf, hyr, hyb, hyo, hy2, hyz, hpre, hout⟩ := hy
    have hpos : 0 < T / 2 ^ j := by rw [Cond.holds_lt, hyz, hyd'] at hc; exact hc
    have hlj := length_bits_div_two_pow T j
    have hlj' := length_bits_div_two_pow T (j + 1)
    have hjT : j < (Nat.bits T).length := by
      have h0 := Nat.size_pos.2 hpos
      rw [← Nat.size_eq_bits_len, hlj] at h0
      omega
    have hfd : Fits w (T / 2 ^ j / 2) :=
      hβ.of_le ((Nat.div_le_self _ _).trans ((Nat.div_le_self _ _).trans hTlt.le))
    have hfc : Fits w (T / 2 ^ j % 2) := h1.of_le (Nat.lt_succ_iff.1 (Nat.mod_lt _ (by norm_num)))
    obtain ⟨hpre₁, hout₁⟩ := prefix_write (c := T / 2 ^ j % 2) hpre hout rfl (hbitT j)
    unfold body₂
    wram_exec [hyd, hyd', hy2, hyo]
    refine ⟨⟨j + 1, by omega, ?_⟩, ?_⟩
    · wram_simp [hya, hyf, hyr, hyb, hyo, hy2, hyz]
      simp only [Data.write_mem, Data.set_mem]
      exact ⟨div_div_two _ _, by omega, hpre₁, hout₁⟩
    · simp only [μ₂]
      wram_simp [hyd']
      rw [div_div_two]
      omega
  -- both loops and the length, from the state after loading the lowest digit
  have hloops (x₀ : Data 13) (hs : x₀.regs src = p + 1) (hdst : x₀.regs dst = f + 1)
      (hd : x₀.regs d = δ 0) (hwt : x₀.regs wt = 1) (ha : x₀.regs pa = p)
      (hfr : x₀.regs frontier = f) (hr : x₀.regs res = f) (hb : x₀.regs beta = radix w)
      (ho : x₀.regs one = 1) (htwo : x₀.regs two = 2) (hz : x₀.regs zero = 0)
      (htop : x₀.regs top = p + D) (hm : x₀.mem = x.mem) :
      ∃ y, ExecWithin w loops x₀ y (11 * L + 8) ∧ y.regs res = f ∧
        BitsHolds w y.mem f (Nat.bits n) ∧ y.regs frontier = f + 1 + L ∧
        (∀ a < f, y.mem a = x.mem a) ∧ y.regs beta = radix w ∧ y.regs pa = p := by
    have hx₀I : I₁ x₀ := by
      refine ⟨0, 0, ?_, by rw [hs], by rw [hdst]; simp, by rw [hd]; simp, by rw [hwt]; simp,
        ha, hfr, hr, hb, ho, htwo, hz, htop, fun _ h => absurd h (by simp), fun a _ => by rw [hm]⟩
      by_cases h1D : 1 < D
      · exact Or.inl ⟨h1D, hh0⟩
      · exact Or.inr ⟨by omega, rfl⟩
    have hμ₀ : μ₁ x₀ = k₀ := by simp only [μ₁, hdst, Nat.sub_self, Nat.sub_zero]
    obtain ⟨y₁, hrun₁, ⟨t, j, htj, hys, hyd, hyd', hyw, hya, hyf, hyr, hyb, hyo, hy2, hyz, hyt,
      hpre, hout⟩, hcy⟩ := ExecWithin.loop_invariant I₁ μ₁ hstep₁ hx₀I
    rw [hμ₀] at hrun₁
    have ht : t = D - 1 ∧ j = 0 := by
      rw [Cond.holds_lt, hys, hyt] at hcy
      omega
    obtain ⟨rfl, rfl⟩ := ht
    rw [hk₀, Nat.add_zero] at hyd hpre hout
    rw [htopδ, pow_zero, Nat.div_one] at hyd'
    have hy₁I : I₂ y₁ := by
      refine ⟨0, Nat.zero_le _, by rw [hyd', pow_zero, Nat.div_one], by rw [hyd], hya, hyf, hyr,
        hyb, hyo, hy2, hyz, hpre, hout⟩
    obtain ⟨y₂, hrun₂, ⟨j, hj, hy₂d', hy₂d, hy₂a, hy₂f, hy₂r, hy₂b, hy₂o, hy₂2, hy₂z, hpre₂,
      hout₂⟩, hcy₂⟩ := ExecWithin.loop_invariant I₂ μ₂ hstep₂ hy₁I
    have hμ₂ : μ₂ y₁ = (Nat.bits T).length := by simp only [μ₂, hyd']
    rw [hμ₂] at hrun₂
    have hjT : j = (Nat.bits T).length := by
      rw [Cond.holds_lt, hy₂z, hy₂d'] at hcy₂
      have h0 : T / 2 ^ j = 0 := by omega
      have := length_bits_div_two_pow T j
      rw [h0] at this
      simp at this
      omega
    subst hjT
    rw [← hLk] at hy₂d hpre₂ hout₂
    unfold loops
    refine WP.exists_execWithin (WP.seq (WP.of_execWithin hrun₁ (WP.seq
      (WP.of_execWithin hrun₂ ?_))))
    wram_exec [hy₂d, hy₂r, hy₂o]
    simp only [BitsHolds]
    wram_simp [hy₂d, hy₂r, hy₂o, hy₂b, hy₂a]
    refine ⟨⟨by omega, fun i hi => ?_⟩, fun a ha => ?_⟩
    · rw [hpre₂ i (by omega), toNat_getD_bits]
    · simp only [Data.write_mem, Data.set_mem]
      rw [Function.update_of_ne (by omega), hout₂ a (by omega)]
  unfold program
  wram_exec [hf, hp, hlen]
  · -- `n = 0`: there is no digit to load
    have hD0 : D = 0 := by omega
    have hδ0 : δ 0 = 0 := by
      have hn0 : n = 0 := by rw [hD0, pow_zero] at hnD; omega
      rw [hδ, hn0]; simp
    refine WP.name fun x₀ hx₀ => ?_
    obtain ⟨y, hrun, hyr, hyb, hyf, hym, hyβ, hya⟩ := hloops x₀
      (by subst hx₀; wram_simp [hp]) (by subst hx₀; wram_simp [hf])
      (by subst hx₀; wram_simp [hδ0]) (by subst hx₀; wram_simp) (by subst hx₀; wram_simp [hp])
      (by subst hx₀; wram_simp [hf]) (by subst hx₀; wram_simp [hf])
      (by subst hx₀; wram_simp [hbeta]) (by subst hx₀; wram_simp) (by subst hx₀; wram_simp)
      (by subst hx₀; wram_simp) (by subst hx₀; wram_simp [hp, hlen]) (by subst hx₀; rfl)
    refine WP.of_execWithin hrun ?_
    simp only [time, bitsEnd, alloc]
    exact ⟨by omega, hyr, hyb, by rw [hyf, hL], by omega, hym, hyβ, by rw [hya, hp]⟩
  · -- load the lowest digit
    have hD0 : 0 < D := by omega
    refine WP.name fun x₀ hx₀ => ?_
    obtain ⟨y, hrun, hyr, hyb, hyf, hym, hyβ, hya⟩ := hloops x₀
      (by subst hx₀; wram_simp [hp]) (by subst hx₀; wram_simp [hf])
      (by subst hx₀; wram_simp [hp]; exact hcell 0 hD0) (by subst hx₀; wram_simp)
      (by subst hx₀; wram_simp [hp]) (by subst hx₀; wram_simp [hf])
      (by subst hx₀; wram_simp [hf]) (by subst hx₀; wram_simp [hbeta])
      (by subst hx₀; wram_simp) (by subst hx₀; wram_simp) (by subst hx₀; wram_simp)
      (by subst hx₀; wram_simp [hp, hlen]) (by subst hx₀; rfl)
    refine WP.of_execWithin hrun ?_
    simp only [time, bitsEnd, alloc]
    exact ⟨by omega, hyr, hyb, by rw [hyf, hL], by omega, hym, hyβ, by rw [hya, hp]⟩

/-- `WriteNat.exec` on any injectively chosen registers; the registers outside the bank keep
their values. -/
theorem exec_rename {r w : ℕ} (g : Fin 13 → Fin r) (hg : g.Injective) (hw : 2 ≤ w) (x : Data r)
    {n f : ℕ} (hbeta : x.regs (g beta) = radix w) (hf : x.regs (g frontier) = f)
    (hpa : Holds w x.mem (x.regs (g pa)) n) (hpaf : blockEnd w (x.regs (g pa)) n ≤ f)
    (hfit : Fits w (f + alloc (Nat.bits n).length)) :
    ∃ y, ExecWithin w (program.rename g) x y (time (Nat.bits n).length) ∧
      y.regs (g res) = f ∧ BitsHolds w y.mem f (Nat.bits n) ∧
      bitsEnd f (Nat.bits n) ≤ y.regs (g frontier) ∧
      y.regs (g frontier) ≤ f + alloc (Nat.bits n).length ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs (g beta) = radix w ∧
      y.regs (g pa) = x.regs (g pa) ∧ ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hbeta hf hpa hpaf hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, hframe⟩

end WriteNat

/-! ### Framing -/

namespace Frame

/-- The bit block of the word (preserved). -/
abbrev pa : Fin 9 := 0
/-- The first free address. -/
abbrev frontier : Fin 9 := 1
/-- The result: the address of the new bit block. -/
abbrev res : Fin 9 := 2
/-- Constant one. -/
abbrev one : Fin 9 := 3
/-- Constant zero. -/
abbrev zero : Fin 9 := 4
/-- The next address to write. -/
abbrev dst : Fin 9 := 5
/-- The address of the next bit to read. -/
abbrev src : Fin 9 := 6
/-- The end of the input bit block. -/
abbrev stop : Fin 9 := 7
/-- The bit read; scratch. -/
abbrev b : Fin 9 := 8

/-- Store the marker `1` and the bit. -/
def body : Code .standard 9 := ram[
  b ← *src; *dst ← one; dst ← dst + one; *dst ← b; dst ← dst + one; src ← src + one ]

/-- Frame every bit, then store the end marker `0` and the length. -/
def program : Code .standard 9 := ram[
  one ← #1; zero ← #0; res ← frontier; dst ← frontier + one; b ← *pa; src ← pa + one;
  stop ← src + b;
  while src < stop do [ ⟪body⟫ ];
  *dst ← zero; dst ← dst + one; frontier ← dst; b ← dst - res; b ← b - one; *res ← b ]

/-- The memory used, for a word of `lv` bits: the result block. -/
def alloc (lv : ℕ) : ℕ := 2 * lv + 2

/-- The instruction bound, for a word of `lv` bits. -/
def time (lv : ℕ) : ℕ := 8 * lv + 15

/-- **Framing.** From the bit block of `v`, the program writes the bit block of `frame v` at the
frontier `f`, within `8 v.length + 15` instructions. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 9) {v : List Bool} {f : ℕ}
    (hf : x.regs frontier = f)
    (hpa : BitsHolds w x.mem (x.regs pa) v) (hpaf : bitsEnd (x.regs pa) v ≤ f)
    (hfit : Fits w (f + alloc v.length)) :
    ∃ y, ExecWithin w program x y (time v.length) ∧
      y.regs res = f ∧ BitsHolds w y.mem f (frame v) ∧
      bitsEnd f (frame v) ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc v.length ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs pa = x.regs pa := by
  obtain ⟨p, hp⟩ : ∃ p, x.regs pa = p := ⟨_, rfl⟩
  rw [hp] at hpa hpaf
  obtain ⟨hlen, hbits⟩ := hpa
  unfold bitsEnd at hpaf
  unfold alloc at hfit
  have h1 : Fits w 1 := fits_one (by omega)
  let e : ℕ → ℕ := fun i => ((frame v).getD i false).toNat
  let P (j : ℕ) (y : Data 9) : Prop :=
    p + 1 ≤ j ∧ y.regs pa = p ∧ y.regs frontier = f ∧ y.regs res = f ∧ y.regs one = 1 ∧
      y.regs zero = 0 ∧ y.regs stop = p + 1 + v.length ∧
      y.regs dst = f + 1 + 2 * (j - (p + 1)) ∧
      (∀ i < 2 * (j - (p + 1)), y.mem (f + 1 + i) = e i) ∧
      ∀ a, ¬(f + 1 ≤ a ∧ a < f + 1 + 2 * (j - (p + 1))) → y.mem a = x.mem a
  have hstep (y : Data 9) (hy : P (y.regs src) y) (hlt : y.regs src < p + 1 + v.length) :
      ∃ z, ExecWithin w body y z 6 ∧ P (y.regs src + 1) z ∧ z.regs src = y.regs src + 1 := by
    obtain ⟨hj, hya, hyf, hyr, hyo, hyz, hys, hyd, hpre, hout⟩ := hy
    obtain ⟨k, hk⟩ : ∃ k, y.regs src = p + 1 + k := ⟨y.regs src - (p + 1), by omega⟩
    rw [hk] at hyd hpre hout hlt ⊢
    simp only [show p + 1 + k - (p + 1) = k by omega] at hyd hpre hout
    have hread : y.mem (p + 1 + k) = (v.getD k false).toNat := by
      rw [hout _ (by omega), hbits k (by omega)]
    obtain ⟨hpre₁, hout₁⟩ := prefix_write hpre hout rfl
      (by simp only [e]; rw [frame_getD_two_mul (by omega)])
    obtain ⟨hpre₂, hout₂⟩ := prefix_write hpre₁ hout₁ (by omega : f + 1 + 2 * k + 1 = _)
      (by simp only [e]; rw [frame_getD_two_mul_add_one (by omega)])
    unfold body
    wram_exec [hk, hyd, hyo]
    simp only [P]
    wram_simp [hk, hyd, hyo, hya, hyf, hyr, hyz, hys, hread]
    simp only [Data.write_mem, Data.set_mem, show p + 1 + k + 1 - (p + 1) = k + 1 by omega,
      show 2 * (k + 1) = 2 * k + 1 + 1 by omega]
    exact ⟨by omega, by omega, hpre₂, hout₂⟩
  unfold program
  wram_exec [hf, hlen, hp]
  refine WP.name fun x₀ hx₀ => ?_
  have hx₀P : P (x₀.regs src) x₀ := by
    subst hx₀
    simp only [P]
    wram_simp [hf, hlen, hp]
    exact ⟨le_rfl, fun _ h => h.elim, fun _ _ => trivial⟩
  have hx₀s : x₀.regs src = p + 1 := by subst hx₀; wram_simp [hp]
  obtain ⟨y, hrun, ⟨-, hya, hyf, hyr, hyo, hyz, hys, hyd, hpre, hout⟩, hysrc⟩ :=
    ExecWithin.loop_count P (fun _ hy => hy.2.2.2.2.2.2.1) hstep (by omega) hx₀P
  simp only [show p + 1 + v.length - (p + 1) = v.length by omega] at hyd hpre hout
  rw [hx₀s, show p + 1 + v.length - (p + 1) = v.length by omega] at hrun
  refine WP.of_execWithin hrun ?_
  wram_exec [hyd, hyz, hyo, hyr]
  simp only [BitsHolds, bitsEnd, alloc, time, length_frame]
  wram_simp [hyd, hyz, hyo, hyr, hya, hp]
  refine ⟨by omega, ⟨by omega, fun i hi => ?_⟩, by omega, by omega, fun a ha => ?_⟩
  · rw [Data.write_mem, Function.update_apply]
    split_ifs with h
    · rw [show i = 2 * v.length by omega, frame_getD_two_mul_length]; rfl
    · exact hpre i (by omega)
  · simp only [Data.write_mem, Data.set_mem]
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), hout a (by omega)]

/-- `Frame.exec` on any injectively chosen registers; the registers outside the bank keep their
values. -/
theorem exec_rename {r w : ℕ} (g : Fin 9 → Fin r) (hg : g.Injective) (hw : 2 ≤ w) (x : Data r)
    {v : List Bool} {f : ℕ} (hf : x.regs (g frontier) = f)
    (hpa : BitsHolds w x.mem (x.regs (g pa)) v) (hpaf : bitsEnd (x.regs (g pa)) v ≤ f)
    (hfit : Fits w (f + alloc v.length)) :
    ∃ y, ExecWithin w (program.rename g) x y (time v.length) ∧
      y.regs (g res) = f ∧ BitsHolds w y.mem f (frame v) ∧
      bitsEnd f (frame v) ≤ y.regs (g frontier) ∧ y.regs (g frontier) ≤ f + alloc v.length ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs (g pa) = x.regs (g pa) ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hf hpa hpaf hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, hframe⟩

end Frame

/-! ### Concatenation -/

namespace Append

/-- The bit block of the first word (preserved). -/
abbrev pa : Fin 9 := 0
/-- The bit block of the second word (preserved). -/
abbrev pb : Fin 9 := 1
/-- The first free address. -/
abbrev frontier : Fin 9 := 2
/-- The result: the address of the new bit block. -/
abbrev res : Fin 9 := 3
/-- Constant one. -/
abbrev one : Fin 9 := 4
/-- The next address to write. -/
abbrev dst : Fin 9 := 5
/-- The address of the next bit to read. -/
abbrev src : Fin 9 := 6
/-- The end of the bit block being copied. -/
abbrev stop : Fin 9 := 7
/-- The bit read; scratch. -/
abbrev c : Fin 9 := 8

/-- Copy one bit. -/
def body : Code .standard 9 := ram[ c ← *src; *dst ← c; dst ← dst + one; src ← src + one ]

/-- Copy the bits of the first block, then those of the second, then store the length. -/
def program : Code .standard 9 := ram[
  one ← #1; res ← frontier; dst ← frontier + one; c ← *pa; src ← pa + one; stop ← src + c;
  while src < stop do [ ⟪body⟫ ];
  c ← *pb; src ← pb + one; stop ← src + c;
  while src < stop do [ ⟪body⟫ ];
  c ← dst - res; c ← c - one; *res ← c; frontier ← dst ]

/-- The memory used, for words of `lu` and `lv` bits: the result block. -/
def alloc (lu lv : ℕ) : ℕ := lu + lv + 1

/-- The instruction bound, for words of `lu` and `lv` bits. -/
def time (lu lv : ℕ) : ℕ := 6 * (lu + lv) + 17

/-- The copy loop moves the `len` words at `[s₀, s₀ + len)` to `[d₀, d₀ + len)`, within
`6 len + 2` instructions, and changes no other cell. -/
theorem copy_exec {w : ℕ} (y : Data 9) {s₀ d₀ len : ℕ} {e : ℕ → ℕ}
    (hs : y.regs src = s₀) (hstop : y.regs stop = s₀ + len) (hd : y.regs dst = d₀)
    (hone : y.regs one = 1) (hsrc : ∀ j < len, y.mem (s₀ + j) = e j) (hdisj : s₀ + len ≤ d₀)
    (hfit : Fits w (d₀ + len)) :
    ∃ z, ExecWithin w (.loop (.lt src stop) body) y z (len * 6 + 2) ∧
      z.regs dst = d₀ + len ∧ (∀ j < len, z.mem (d₀ + j) = e j) ∧
      ∀ a, ¬(d₀ ≤ a ∧ a < d₀ + len) → z.mem a = y.mem a := by
  let P (j : ℕ) (z : Data 9) : Prop :=
    s₀ ≤ j ∧ z.regs stop = s₀ + len ∧ z.regs one = 1 ∧ z.regs dst = d₀ + (j - s₀) ∧
      (∀ i < j - s₀, z.mem (d₀ + i) = e i) ∧
      ∀ a, ¬(d₀ ≤ a ∧ a < d₀ + (j - s₀)) → z.mem a = y.mem a
  have hstep (z : Data 9) (hz : P (z.regs src) z) (hlt : z.regs src < s₀ + len) :
      ∃ z', ExecWithin w body z z' 4 ∧ P (z.regs src + 1) z' ∧ z'.regs src = z.regs src + 1 := by
    obtain ⟨hj, hzs, hzo, hzd, hpre, hout⟩ := hz
    obtain ⟨k, hk⟩ : ∃ k, z.regs src = s₀ + k := ⟨z.regs src - s₀, by omega⟩
    rw [hk] at hzd hpre hout hlt ⊢
    simp only [show s₀ + k - s₀ = k by omega] at hzd hpre hout
    have hread : z.mem (s₀ + k) = e k := by rw [hout _ (by omega), hsrc k (by omega)]
    obtain ⟨hpre₁, hout₁⟩ := prefix_write (c := e k) hpre hout rfl rfl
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
  rw [hs, show s₀ + len - s₀ = len by omega] at hrun
  simp only [show s₀ + len - s₀ = len by omega] at hzd hpre hout
  exact ⟨z, hrun, hzd, hpre, hout⟩

/-- **Concatenation.** From the bit blocks of `u` and `v`, the program writes the bit block of
`u ++ v` at the frontier `f`, within `6 (u.length + v.length) + 17` instructions. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 9) {u v : List Bool} {f : ℕ}
    (hf : x.regs frontier = f)
    (hpa : BitsHolds w x.mem (x.regs pa) u) (hpaf : bitsEnd (x.regs pa) u ≤ f)
    (hpb : BitsHolds w x.mem (x.regs pb) v) (hpbf : bitsEnd (x.regs pb) v ≤ f)
    (hfit : Fits w (f + alloc u.length v.length)) :
    ∃ y, ExecWithin w program x y (time u.length v.length) ∧
      y.regs res = f ∧ BitsHolds w y.mem f (u ++ v) ∧
      bitsEnd f (u ++ v) ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc u.length v.length ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs pa = x.regs pa ∧ y.regs pb = x.regs pb := by
  obtain ⟨p, hp⟩ : ∃ p, x.regs pa = p := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, x.regs pb = q := ⟨_, rfl⟩
  rw [hp] at hpa hpaf
  rw [hq] at hpb hpbf
  obtain ⟨hlu, hbu⟩ := hpa
  obtain ⟨hlv, hbv⟩ := hpb
  unfold bitsEnd at hpaf hpbf
  unfold alloc at hfit
  have h1 : Fits w 1 := fits_one (by omega)
  unfold program
  wram_exec [hf, hlu, hp]
  refine WP.name fun x₁ hx₁ => ?_
  obtain ⟨y₁, hrun₁, hy₁d, hpre₁, hout₁⟩ := copy_exec (w := w) x₁ (s₀ := p + 1) (d₀ := f + 1)
    (len := u.length) (e := fun j => (u.getD j false).toNat)
    (by subst hx₁; wram_simp [hp]) (by subst hx₁; wram_simp [hp, hlu])
    (by subst hx₁; wram_simp [hf]) (by subst hx₁; wram_simp)
    (fun j hj => by subst hx₁; simpa using hbu j hj) (by omega) (hfit.of_le (by omega))
  have hy₁ (i : Fin 9) (hi : i = pa ∨ i = pb ∨ i = frontier ∨ i = res ∨ i = one) :
      y₁.regs i = x₁.regs i :=
    hrun₁.regs_eq (by rcases hi with rfl | rfl | rfl | rfl | rfl <;> decide)
  have hy₁a : y₁.regs pa = p := by rw [hy₁ pa (by simp)]; subst hx₁; wram_simp [hp]
  have hy₁b : y₁.regs pb = q := by rw [hy₁ pb (by simp)]; subst hx₁; wram_simp [hq]
  have hy₁r : y₁.regs res = f := by rw [hy₁ res (by simp)]; subst hx₁; wram_simp [hf]
  have hy₁o : y₁.regs one = 1 := by rw [hy₁ one (by simp)]; subst hx₁; wram_simp
  have hy₁m : y₁.mem q = v.length := by
    rw [hout₁ q (by omega)]; subst hx₁; simpa using hlv
  refine WP.of_execWithin hrun₁ ?_
  wram_exec [hy₁m, hy₁b, hy₁o]
  refine WP.name fun x₂ hx₂ => ?_
  have hx₂m : x₂.mem = y₁.mem := by subst hx₂; rfl
  obtain ⟨y₂, hrun₂, hy₂d, hpre₂, hout₂⟩ := copy_exec (w := w) x₂ (s₀ := q + 1)
    (d₀ := f + 1 + u.length) (len := v.length) (e := fun j => (v.getD j false).toNat)
    (by subst hx₂; wram_simp) (by subst hx₂; wram_simp)
    (by subst hx₂; wram_simp [hy₁d]) (by subst hx₂; wram_simp [hy₁o])
    (fun j hj => by
      rw [hx₂m, hout₁ _ (by omega)]
      subst hx₁
      simpa using hbv j hj) (by omega) (hfit.of_le (by omega))
  have hy₂ (i : Fin 9) (hi : i = pa ∨ i = pb ∨ i = frontier ∨ i = res ∨ i = one) :
      y₂.regs i = x₂.regs i :=
    hrun₂.regs_eq (by rcases hi with rfl | rfl | rfl | rfl | rfl <;> decide)
  have hy₂a : y₂.regs pa = p := by rw [hy₂ pa (by simp)]; subst hx₂; wram_simp [hy₁a]
  have hy₂b : y₂.regs pb = q := by rw [hy₂ pb (by simp)]; subst hx₂; wram_simp [hy₁b]
  have hy₂r : y₂.regs res = f := by rw [hy₂ res (by simp)]; subst hx₂; wram_simp [hy₁r]
  have hy₂o : y₂.regs one = 1 := by rw [hy₂ one (by simp)]; subst hx₂; wram_simp [hy₁o]
  refine WP.of_execWithin hrun₂ ?_
  wram_exec [hy₂d, hy₂r, hy₂o]
  simp only [BitsHolds, bitsEnd, alloc, time, List.length_append]
  wram_simp [hy₂d, hy₂r, hy₂o, hy₂a, hy₂b, hp, hq]
  refine ⟨by omega, ⟨by omega, fun i hi => ?_⟩, by omega, by omega, fun a ha => ?_⟩
  · rcases lt_or_ge i u.length with hiu | hiu
    · rw [hout₂ _ (by omega), hx₂m, hpre₁ i hiu, List.getD_append _ _ _ _ hiu]
    · rw [show f + 1 + i = f + 1 + u.length + (i - u.length) by omega,
        hpre₂ _ (by omega), List.getD_append_right _ _ _ _ hiu]
  · simp only [Data.write_mem, Data.set_mem]
    rw [Function.update_of_ne (by omega), hout₂ _ (by omega), hx₂m, hout₁ _ (by omega)]
    subst hx₁
    rfl

/-- `Append.exec` on any injectively chosen registers; the registers outside the bank keep their
values. -/
theorem exec_rename {r w : ℕ} (g : Fin 9 → Fin r) (hg : g.Injective) (hw : 2 ≤ w) (x : Data r)
    {u v : List Bool} {f : ℕ} (hf : x.regs (g frontier) = f)
    (hpa : BitsHolds w x.mem (x.regs (g pa)) u) (hpaf : bitsEnd (x.regs (g pa)) u ≤ f)
    (hpb : BitsHolds w x.mem (x.regs (g pb)) v) (hpbf : bitsEnd (x.regs (g pb)) v ≤ f)
    (hfit : Fits w (f + alloc u.length v.length)) :
    ∃ y, ExecWithin w (program.rename g) x y (time u.length v.length) ∧
      y.regs (g res) = f ∧ BitsHolds w y.mem f (u ++ v) ∧
      bitsEnd f (u ++ v) ≤ y.regs (g frontier) ∧
      y.regs (g frontier) ≤ f + alloc u.length v.length ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs (g pa) = x.regs (g pa) ∧
      y.regs (g pb) = x.regs (g pb) ∧ ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hf hpa hpaf hpb hpbf hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, hframe⟩

end Append

/-! ### Integers

An integer `z` is stored as its sign word followed by the number block of its magnitude
(`IntHolds`); this is canonical, since `encIntBin` gives `0` the sign `false`. -/

/-- The block at `p` stores the integer `z`: the sign word `1` for negative integers and `0`
otherwise, followed by the number block of the magnitude `z.natAbs`. -/
def IntHolds (w : ℕ) (m : ℕ → ℕ) (p : ℕ) (z : ℤ) : Prop :=
  m p = (decide (z < 0)).toNat ∧ Holds w m (p + 1) z.natAbs

/-- The first address after the integer block of `z` at `p`. -/
def intEnd (w p : ℕ) (z : ℤ) : ℕ := blockEnd w (p + 1) z.natAbs

/-- **Frame.** An integer block stays valid when the memory is unchanged on it. -/
theorem IntHolds.of_eqOn {w : ℕ} {m m' : ℕ → ℕ} {p : ℕ} {z : ℤ} (h : IntHolds w m p z)
    (hmm' : ∀ a, p ≤ a → a < intEnd w p z → m' a = m a) : IntHolds w m' p z :=
  ⟨by rw [hmm' p le_rfl (by unfold intEnd blockEnd; omega), h.1],
    h.2.of_eqOn fun a ha ha' => hmm' a (by omega) ha'⟩

namespace ReadInt

/-- The bit block holding the code (preserved). -/
abbrev pa : Fin 16 := 0
/-- The position of the sign bit (preserved). -/
abbrev pos : Fin 16 := 1
/-- The first free address. -/
abbrev frontier : Fin 16 := 2
/-- The result: the address of the new integer block. -/
abbrev res : Fin 16 := 3
/-- The radix `radix w` (preserved). -/
abbrev beta : Fin 16 := 4
/-- Constant one. -/
abbrev one : Fin 16 := 5
/-- Address scratch. -/
abbrev t : Fin 16 := 6
/-- The sign bit. -/
abbrev s : Fin 16 := 7
/-- The address of the magnitude block (`ReadNat.res`). -/
abbrev nres : Fin 16 := 8

/-- The registers of `ReadNat.program`, in its order. -/
def bank : Fin 12 → Fin 16 := ![pa, pos, frontier, nres, beta, 9, 10, 11, 12, 13, 14, 15]

/-- The bank registers are distinct. -/
theorem bank_injective : bank.Injective := by decide

/-- `ReadNat.program` on the registers `bank`. -/
def readNat : Code .standard 16 := ReadNat.program.rename bank

/-- Store the sign bit, then read the magnitude after it. -/
def program : Code .standard 16 := ram[
  one ← #1; res ← frontier; t ← pa + pos; t ← t + one; s ← *t; *res ← s;
  frontier ← frontier + one; pos ← pos + one; ⟪readNat⟫; pos ← pos - one ]

/-- The memory used, for a code of `lz` bits. -/
def alloc (lz : ℕ) : ℕ := lz + 1

/-- The instruction bound, for a code of `lz` bits. -/
def time (lz : ℕ) : ℕ := 12 * lz + 16

/-- **Reading an integer.** If the bits of the block `u` from position `i` to its end are
`encIntBin z`, the program writes the integer block of `z` at the frontier `f`, within
`12 L + 16` instructions for `L` the length of the code. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 16) {u : List Bool} {i f : ℕ} {z : ℤ}
    (hbeta : x.regs beta = radix w) (hf : x.regs frontier = f) (hi : x.regs pos = i)
    (hpa : BitsHolds w x.mem (x.regs pa) u) (hpaf : bitsEnd (x.regs pa) u ≤ f)
    (hu : u.drop i = encIntBin z) (hfit : Fits w (f + alloc (encIntBin z).length)) :
    ∃ y, ExecWithin w program x y (time (encIntBin z).length) ∧
      y.regs res = f ∧ IntHolds w y.mem f z ∧
      intEnd w f z ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc (encIntBin z).length ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      y.regs beta = radix w ∧ y.regs pa = x.regs pa ∧ y.regs pos = x.regs pos := by
  obtain ⟨p, hp⟩ : ∃ p, x.regs pa = p := ⟨_, rfl⟩
  have hpa' := hpa
  rw [hp] at hpa' hpaf
  obtain ⟨hlen, hbits⟩ := hpa'
  unfold bitsEnd at hpaf
  rw [encIntBin_apply] at hu hfit ⊢
  simp only [List.length_cons] at hfit ⊢
  unfold alloc at hfit
  obtain ⟨L, hL⟩ : ∃ L, z.natAbs.bits.length = L := ⟨_, rfl⟩
  rw [hL] at hfit ⊢
  have h1 : Fits w 1 := fits_one (by omega)
  have hlu : i + (L + 1) ≤ u.length := by
    have := length_le_of_drop_eq (r := []) (by rw [hu, List.append_nil]) (List.cons_ne_nil _ _)
    simpa [hL] using this
  have hsign : x.mem (p + i + 1) = (decide (z < 0)).toNat := by
    have := getD_of_drop_eq (v := [decide (z < 0)]) (r := z.natAbs.bits) (by simpa using hu)
      (j := 0) (by simp)
    rw [show p + i + 1 = p + 1 + (i + 0) by omega, hbits _ (by omega), this]
    simp
  have hu' : u.drop (i + 1) = z.natAbs.bits := by
    rw [← List.drop_drop, hu]
    simp
  unfold program
  wram_exec [hf, hi, hp, hsign]
  refine WP.name fun x₁ hx₁ => ?_
  obtain ⟨y, hrun, ⟨hres, hholds, hend, hfr, hbelow, hβ, hya, hyi⟩, hframe⟩ :=
    ExecWithin.rename_post bank_injective (ReadNat.exec hw (x₁.comap bank)
      (u := u) (i := i + 1) (n := z.natAbs) (f := f + 1)
      (show x₁.regs beta = radix w by subst hx₁; wram_simp [hbeta])
      (show x₁.regs frontier = f + 1 by subst hx₁; wram_simp [hf])
      (show x₁.regs pos = i + 1 by subst hx₁; wram_simp [hi])
      (show BitsHolds w x₁.mem (x₁.regs pa) u by
        subst hx₁
        wram_simp [hp]
        exact (show BitsHolds w x.mem p u from ⟨hlen, hbits⟩).of_eqOn fun a _ ha => by
          rw [Function.update_of_ne (by unfold bitsEnd at ha; omega)])
      (show bitsEnd (x₁.regs pa) u ≤ f + 1 by subst hx₁; wram_simp [hp]; unfold bitsEnd; omega)
      (by omega) hu' (by unfold ReadNat.alloc; rw [hL]; exact hfit.of_le (by omega)))
  have hholds' : Holds w y.mem (f + 1) z.natAbs := hholds
  have hend' : blockEnd w (f + 1) z.natAbs ≤ y.regs frontier := hend
  have hfr' : y.regs frontier ≤ f + 1 + (L + 1) := by
    have : y.regs frontier ≤ f + 1 + ReadNat.alloc z.natAbs.bits.length := hfr
    rwa [ReadNat.alloc, hL] at this
  have hbelow' : ∀ a < f + 1, y.mem a = x₁.mem a := hbelow
  have hβ' : y.regs beta = radix w := hβ
  rw [ReadNat.time, hL] at hrun
  have hx₁m : x₁.mem = Function.update x.mem f (decide (z < 0)).toNat := by subst hx₁; rfl
  have hyo : y.regs one = 1 := (hframe one (by decide)).trans (by subst hx₁; wram_simp)
  have hyr : y.regs res = f := (hframe res (by decide)).trans (by subst hx₁; wram_simp [hf])
  have hyi' : y.regs pos = i + 1 := by
    have : y.regs pos = x₁.regs pos := hyi
    rw [this]; subst hx₁; wram_simp [hi]
  have hya' : y.regs pa = p := by
    have : y.regs pa = x₁.regs pa := hya
    rw [this]; subst hx₁; wram_simp [hp]
  refine WP.of_execWithin hrun ?_
  wram_exec [hyi', hyo]
  simp only [time, alloc, IntHolds, intEnd]
  wram_simp [hyr, hβ', hya', hp, hi]
  refine ⟨by omega, ⟨?_, hholds'⟩, hend', by omega, fun a ha => ?_⟩
  · rw [hbelow' f (by omega), hx₁m, Function.update_self]
  · rw [hbelow' a (by omega), hx₁m, Function.update_of_ne (by omega)]

/-- `ReadInt.exec` on any injectively chosen registers; the registers outside the bank keep
their values. -/
theorem exec_rename {r w : ℕ} (g : Fin 16 → Fin r) (hg : g.Injective) (hw : 2 ≤ w) (x : Data r)
    {u : List Bool} {i f : ℕ} {z : ℤ} (hbeta : x.regs (g beta) = radix w)
    (hf : x.regs (g frontier) = f) (hi : x.regs (g pos) = i)
    (hpa : BitsHolds w x.mem (x.regs (g pa)) u) (hpaf : bitsEnd (x.regs (g pa)) u ≤ f)
    (hu : u.drop i = encIntBin z) (hfit : Fits w (f + alloc (encIntBin z).length)) :
    ∃ y, ExecWithin w (program.rename g) x y (time (encIntBin z).length) ∧
      y.regs (g res) = f ∧ IntHolds w y.mem f z ∧
      intEnd w f z ≤ y.regs (g frontier) ∧
      y.regs (g frontier) ≤ f + alloc (encIntBin z).length ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs (g beta) = radix w ∧
      y.regs (g pa) = x.regs (g pa) ∧ y.regs (g pos) = x.regs (g pos) ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hbeta hf hi hpa hpaf hu hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, hframe⟩

end ReadInt

namespace WriteInt

/-- The integer block (preserved). -/
abbrev pa : Fin 18 := 0
/-- The first free address. -/
abbrev frontier : Fin 18 := 1
/-- The result: the address of the new bit block. -/
abbrev res : Fin 18 := 2
/-- The radix `radix w` (preserved). -/
abbrev beta : Fin 18 := 3
/-- Constant one. -/
abbrev one : Fin 18 := 4
/-- The sign word. -/
abbrev s : Fin 18 := 5
/-- The length of the code. -/
abbrev len : Fin 18 := 6
/-- The address of the magnitude block (`WriteNat.pa`). -/
abbrev pn : Fin 18 := 7
/-- The address of the bits of the magnitude (`WriteNat.res`). -/
abbrev nres : Fin 18 := 8

/-- The registers of `WriteNat.program`, in its order. -/
def bank : Fin 13 → Fin 18 := ![pn, frontier, nres, beta, 9, 10, 11, 12, 13, 14, 15, 16, 17]

/-- The bank registers are distinct. -/
theorem bank_injective : bank.Injective := by decide

/-- `WriteNat.program` on the registers `bank`. -/
def writeNat : Code .standard 18 := WriteNat.program.rename bank

/-- Write the bits of the magnitude one cell after the frontier, then put the sign bit in place
of their length cell and the length of the code in front. -/
def program : Code .standard 18 := ram[
  one ← #1; s ← *pa; pn ← pa + one; frontier ← frontier + one; ⟪writeNat⟫;
  len ← *nres; *nres ← s; len ← len + one; res ← nres - one; *res ← len ]

/-- The memory used, for a code of `lz` bits. -/
def alloc (lz : ℕ) : ℕ := lz + 1

/-- The instruction bound, for a code of `lz` bits. -/
def time (lz : ℕ) : ℕ := 11 * lz + 18

/-- **Writing an integer.** From the integer block of `z`, the program writes the bit block of
`encIntBin z` at the frontier `f`, within `11 L + 18` instructions for `L` the length of the
code. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 18) {z : ℤ} {f : ℕ}
    (hbeta : x.regs beta = radix w) (hf : x.regs frontier = f)
    (hpa : IntHolds w x.mem (x.regs pa) z) (hpaf : intEnd w (x.regs pa) z ≤ f)
    (hfit : Fits w (f + alloc (encIntBin z).length)) :
    ∃ y, ExecWithin w program x y (time (encIntBin z).length) ∧
      y.regs res = f ∧ BitsHolds w y.mem f (encIntBin z) ∧
      bitsEnd f (encIntBin z) ≤ y.regs frontier ∧
      y.regs frontier ≤ f + alloc (encIntBin z).length ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs beta = radix w ∧ y.regs pa = x.regs pa := by
  obtain ⟨p, hp⟩ : ∃ p, x.regs pa = p := ⟨_, rfl⟩
  rw [hp] at hpa hpaf
  obtain ⟨hsign, hmag⟩ := hpa
  unfold intEnd blockEnd at hpaf
  rw [encIntBin_apply] at hfit ⊢
  simp only [List.length_cons] at hfit ⊢
  unfold alloc at hfit
  obtain ⟨L, hL⟩ : ∃ L, z.natAbs.bits.length = L := ⟨_, rfl⟩
  rw [hL] at hfit
  have h1 : Fits w 1 := fits_one (by omega)
  unfold program
  wram_exec [hp, hsign, hf]
  refine WP.name fun x₁ hx₁ => ?_
  obtain ⟨y, hrun, ⟨hres, hbits, hend, hfr, hbelow, hβ, -⟩, hframe⟩ :=
    ExecWithin.rename_post bank_injective (WriteNat.exec hw (x₁.comap bank) (n := z.natAbs)
      (f := f + 1)
      (show x₁.regs beta = radix w by subst hx₁; wram_simp [hbeta])
      (show x₁.regs frontier = f + 1 by subst hx₁; wram_simp [hf])
      (show Holds w x₁.mem (x₁.regs pn) z.natAbs by subst hx₁; wram_simp [hp]; exact hmag)
      (show blockEnd w (x₁.regs pn) z.natAbs ≤ f + 1 by
        subst hx₁; wram_simp [hp]; unfold blockEnd; omega)
      (by unfold WriteNat.alloc; rw [hL]; exact hfit.of_le (by omega)))
  have hres' : y.regs nres = f + 1 := hres
  have hbits' : BitsHolds w y.mem (f + 1) z.natAbs.bits := hbits
  have hend' : bitsEnd (f + 1) z.natAbs.bits ≤ y.regs frontier := hend
  have hfr' : y.regs frontier ≤ f + 1 + (L + 1) := by
    have : y.regs frontier ≤ f + 1 + WriteNat.alloc z.natAbs.bits.length := hfr
    rwa [WriteNat.alloc, hL] at this
  have hbelow' : ∀ a < f + 1, y.mem a = x₁.mem a := hbelow
  have hβ' : y.regs beta = radix w := hβ
  have hyo : y.regs one = 1 := (hframe one (by decide)).trans (by subst hx₁; wram_simp)
  have hys : y.regs s = (decide (z < 0)).toNat :=
    (hframe s (by decide)).trans (by subst hx₁; wram_simp [hp, hsign])
  have hypa : y.regs pa = p := (hframe pa (by decide)).trans (by subst hx₁; wram_simp [hp])
  have hyL : y.mem (f + 1) = L := by rw [hbits'.1, hL]
  have hx₁m : x₁.mem = x.mem := by subst hx₁; rfl
  rw [WriteNat.time, hL] at hrun
  refine WP.of_execWithin hrun ?_
  wram_exec [hres', hyL, hys, hyo]
  simp only [time, alloc, BitsHolds, bitsEnd, List.length_cons]
  wram_simp [hres', hyL, hys, hyo, hβ', hypa, hp]
  unfold bitsEnd at hend'
  refine ⟨by omega, ⟨by omega, fun i hi => ?_⟩, by omega, by omega, fun a ha => ?_⟩
  · simp only [Data.write_mem, Data.set_mem]
    rcases i with _ | j
    · rw [Nat.add_zero, Function.update_self]
      rfl
    · rw [Function.update_of_ne (by omega), List.getD_cons_succ,
        show f + 1 + (j + 1) = f + 1 + 1 + j by omega, hbits'.2 j (by omega)]
  · simp only [Data.write_mem, Data.set_mem]
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), hbelow' a (by omega),
      hx₁m]

/-- `WriteInt.exec` on any injectively chosen registers; the registers outside the bank keep
their values. -/
theorem exec_rename {r w : ℕ} (g : Fin 18 → Fin r) (hg : g.Injective) (hw : 2 ≤ w) (x : Data r)
    {z : ℤ} {f : ℕ} (hbeta : x.regs (g beta) = radix w) (hf : x.regs (g frontier) = f)
    (hpa : IntHolds w x.mem (x.regs (g pa)) z) (hpaf : intEnd w (x.regs (g pa)) z ≤ f)
    (hfit : Fits w (f + alloc (encIntBin z).length)) :
    ∃ y, ExecWithin w (program.rename g) x y (time (encIntBin z).length) ∧
      y.regs (g res) = f ∧ BitsHolds w y.mem f (encIntBin z) ∧
      bitsEnd f (encIntBin z) ≤ y.regs (g frontier) ∧
      y.regs (g frontier) ≤ f + alloc (encIntBin z).length ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs (g beta) = radix w ∧
      y.regs (g pa) = x.regs (g pa) ∧ ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hbeta hf hpa hpaf hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, hframe⟩

end WriteInt

/-! ### Reading a framed natural number -/

namespace ReadFramedNat

/-- The bit block holding the frame (preserved). -/
abbrev pa : Fin 12 := 0
/-- The position where the frame starts; on exit, the position after the frame. -/
abbrev pos : Fin 12 := 1
/-- The first free address. -/
abbrev frontier : Fin 12 := 2
/-- The result: the address of the new number block. -/
abbrev res : Fin 12 := 3
/-- The radix `radix w` (preserved). -/
abbrev beta : Fin 12 := 4
/-- Constant one. -/
abbrev one : Fin 12 := 5
/-- The address of the next digit to store. -/
abbrev dst : Fin 12 := 6
/-- The address of the frame symbol being read. -/
abbrev src : Fin 12 := 7
/-- The marker bit of the current frame symbol. -/
abbrev t : Fin 12 := 8
/-- The current digit, accumulated so far. -/
abbrev d : Fin 12 := 9
/-- The weight `2 ^ j` of the next bit in the current digit. -/
abbrev wt : Fin 12 := 10
/-- The bit read; scratch. -/
abbrev c : Fin 12 := 11

/-- Add the data bit of one framed symbol to the current digit, store the digit when it is
full, and read the next marker. -/
def body : Code .standard 12 := ram[
  src ← src + one; c ← *src; c ← c * wt; d ← d + c; wt ← wt + wt;
  if wt = beta then [ *dst ← d; dst ← dst + one; d ← #0; wt ← #1 ] else [ c ← c ];
  src ← src + one; t ← *src ]

/-- Pack the data bits of the frame starting at position `pos` into digits while the marker is
`1`, store the partial top digit if there is one and the digit count, and return the position
after the frame in `pos`. -/
def program : Code .standard 12 := ram[
  one ← #1; res ← frontier; dst ← frontier + one; src ← pa + pos; src ← src + one; t ← *src;
  d ← #0; wt ← #1;
  while t = one do [ ⟪body⟫ ];
  if one < wt then [ *dst ← d; dst ← dst + one ] else [ c ← c ];
  c ← dst - res; c ← c - one; *res ← c; frontier ← dst; pos ← src - pa ]

/-- The memory used, for a number of `lb` bits. -/
def alloc (lb : ℕ) : ℕ := lb + 1

/-- The instruction bound, for a number of `lb` bits. -/
def time (lb : ℕ) : ℕ := 14 * lb + 18

/-- **Reading a framed number.** If the bits of the block `u` from position `i` on start with
`frame (Nat.bits n)`, the program writes the canonical number block of `n` at the frontier `f`,
sets the frontier to its end and `pos` to the position after the frame, within `14 L + 18`
instructions for `L` the number of bits. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 12) {u rest : List Bool} {i n f : ℕ}
    (hbeta : x.regs beta = radix w) (hf : x.regs frontier = f) (hi : x.regs pos = i)
    (hpa : BitsHolds w x.mem (x.regs pa) u) (hpaf : bitsEnd (x.regs pa) u ≤ f)
    (hu : u.drop i = frame (Nat.bits n) ++ rest)
    (hfit : Fits w (f + alloc (Nat.bits n).length)) :
    ∃ y, ExecWithin w program x y (time (Nat.bits n).length) ∧
      y.regs res = f ∧ Holds w y.mem f n ∧
      y.regs frontier = blockEnd w f n ∧ y.regs frontier ≤ f + alloc (Nat.bits n).length ∧
      y.regs pos = i + 2 * (Nat.bits n).length + 1 ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs beta = radix w ∧ y.regs pa = x.regs pa := by
  obtain ⟨p, hp⟩ : ∃ p, x.regs pa = p := ⟨_, rfl⟩
  rw [hp] at hpa hpaf
  obtain ⟨hlen, hbits⟩ := hpa
  unfold bitsEnd at hpaf
  unfold alloc at hfit
  obtain ⟨L, hL⟩ : ∃ L, (Nat.bits n).length = L := ⟨_, rfl⟩
  obtain ⟨h, hh⟩ : ∃ h, w / 2 = h := ⟨_, rfl⟩
  rw [hL] at hfit ⊢
  have hh0 : 0 < h := by omega
  have hrad : radix w = 2 ^ h := by rw [radix, hh]
  have h1 : Fits w 1 := fits_one (by omega)
  have hβ : Fits w (radix w) := radix_fits hw
  have hlu : i + (2 * L + 1) ≤ u.length := by
    simpa [hL] using length_le_of_drop_eq hu (frame_ne_nil _)
  -- the symbols of the frame, read from the input block
  have hcell (a j : ℕ) (ha : a = p + 1 + (i + j)) (hj : j < 2 * L + 1) :
      x.mem a = ((frame (Nat.bits n)).getD j false).toNat := by
    rw [ha, hbits _ (by omega), getD_of_drop_eq hu (by simpa [hL] using hj)]
  have hdata (a k : ℕ) (ha : a = p + 1 + (i + (2 * k + 1))) (hk : k < L) :
      x.mem a = n / 2 ^ k % 2 := by
    rw [hcell a _ ha (by omega), frame_getD_two_mul_add_one (by omega), toNat_getD_bits]
  let I (y : Data 12) : Prop :=
    ∃ q e, e < h ∧ h * q + e ≤ L ∧ y.regs src = p + 1 + i + 2 * (h * q + e) ∧
      y.regs t = ((frame (Nat.bits n)).getD (2 * (h * q + e)) false).toNat ∧
      y.regs pa = p ∧ y.regs pos = i ∧ y.regs frontier = f ∧ y.regs res = f ∧
      y.regs beta = radix w ∧ y.regs one = 1 ∧
      y.regs dst = f + 1 + q ∧ y.regs d = n / 2 ^ (h * q) % 2 ^ e ∧ y.regs wt = 2 ^ e ∧
      (∀ t < q, y.mem (f + 1 + t) = n / radix w ^ t % radix w) ∧
      ∀ a, ¬(f + 1 ≤ a ∧ a < f + 1 + q) → y.mem a = x.mem a
  let μ (y : Data 12) : ℕ := L - (y.regs src - (p + 1 + i)) / 2
  have hstep (y : Data 12) (hy : I y) (hc : (Cond.eq t one).Holds y) :
      ∃ z, ExecWithin w body y z 12 ∧ I z ∧ μ z < μ y := by
    obtain ⟨q, e, he, hkL, hys, hyt, hya, hyi, hyf, hyr, hyb, hyo, hyd, hyd', hyw, hpre,
      hout⟩ := hy
    have hkL' : h * q + e < L := by
      by_contra hk
      rw [Cond.holds_eq, hyt, hyo, show h * q + e = L by omega, ← hL,
        frame_getD_two_mul_length] at hc
      exact absurd hc (by decide)
    have hqL : q ≤ h * q := Nat.le_mul_of_pos_left q hh0
    have hbit : y.mem (p + 1 + i + 2 * (h * q + e) + 1) = n / 2 ^ (h * q + e) % 2 := by
      rw [hout _ (by omega), hdata _ (h * q + e) (by omega) hkL']
    have hpow : 2 ^ (e + 1) ≤ radix w := by
      rw [hrad]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have hfc : Fits w (n / 2 ^ (h * q + e) % 2 * 2 ^ e) := hβ.of_le (by
      have : n / 2 ^ (h * q + e) % 2 ≤ 1 := Nat.lt_succ_iff.1 (Nat.mod_lt _ (by norm_num))
      calc n / 2 ^ (h * q + e) % 2 * 2 ^ e ≤ 1 * 2 ^ e := Nat.mul_le_mul_right _ this
        _ ≤ radix w := by
          rw [one_mul]; exact le_trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ e)) hpow)
    have hfd : Fits w (n / 2 ^ (h * q) % 2 ^ e + n / 2 ^ (h * q + e) % 2 * 2 ^ e) := by
      rw [← div_mod_two_pow_succ]
      exact hβ.of_le ((Nat.mod_lt _ (by positivity)).le.trans hpow)
    have hfw : Fits w (2 ^ e + 2 ^ e) := hβ.of_le (by rw [← two_mul, ← pow_succ']; exact hpow)
    have hsum : n / 2 ^ (h * q) % 2 ^ e + n / 2 ^ (h * q + e) % 2 * 2 ^ e =
        n / 2 ^ (h * q) % 2 ^ (e + 1) := (div_mod_two_pow_succ _ _ _).symm
    have hmark : y.mem (p + 1 + i + 2 * (h * q + e) + 1 + 1) =
        ((frame (Nat.bits n)).getD (2 * (h * q + e + 1)) false).toNat := by
      rw [hout _ (by omega), hcell _ (2 * (h * q + e + 1)) (by omega) (by omega)]
    have hμ : μ y = L - (h * q + e) := by
      simp only [μ, hys]
      omega
    unfold body
    wram_exec [hys, hbit, hyw, hyd', hyo, hyb, hyd, hmark]
    · -- the digit is full: store it and start the next one
      have he1 : e + 1 = h := by
        have : 2 ^ (e + 1) = 2 ^ h := by rw [pow_succ, mul_two, hc, hrad]
        exact Nat.pow_right_injective (le_refl 2) this
      have hdig : n / 2 ^ (h * q) % 2 ^ e + n / 2 ^ (h * q + e) % 2 * 2 ^ e =
          n / radix w ^ q % radix w := by
        rw [hsum, he1, radix_pow, hh, hrad]
      obtain ⟨hpre₁, hout₁⟩ := prefix_write hpre hout rfl hdig
      have hk1 : h * (q + 1) + 0 = h * q + e + 1 := by rw [Nat.mul_succ]; omega
      refine ⟨⟨q + 1, 0, hh0, by omega, ?_⟩, ?_⟩
      · rw [hk1]
        wram_simp [hya, hyi, hyf, hyr, hyb, hyo]
        simp only [Data.write_mem, Data.set_mem, pow_zero, Nat.mod_one]
        refine ⟨by omega, by omega, ?_, ?_, hpre₁, hout₁⟩ <;> trivial
      · rw [hμ]
        simp only [μ]
        wram_simp
        omega
    · -- the digit continues
      have he1 : e + 1 < h := by
        have : e + 1 ≠ h := by
          rintro rfl
          exact hc (by rw [hrad, pow_succ, mul_two])
        omega
      refine ⟨⟨q, e + 1, he1, by omega, ?_⟩, ?_⟩
      · rw [show h * q + (e + 1) = h * q + e + 1 by omega]
        wram_simp [hya, hyi, hyf, hyr, hyb, hyo, hyd]
        exact ⟨by omega, hsum, by rw [pow_succ, mul_two], hpre, hout⟩
      · rw [hμ]
        simp only [μ]
        wram_simp
        omega
  have hread₀ : x.mem (p + i + 1) = ((frame (Nat.bits n)).getD 0 false).toNat :=
    hcell _ 0 (by omega) (by omega)
  unfold program
  wram_exec [hf, hi, hp, hread₀]
  refine WP.name fun x₀ hx₀ => ?_
  have hx₀I : I x₀ := by
    refine ⟨0, 0, hh0, by omega, ?_⟩
    subst hx₀
    wram_simp [hf, hi, hp, hread₀, hbeta]
    refine ⟨by rw [Nat.mul_zero]; omega, by rw [Nat.mul_zero, Nat.mul_zero], by simp [Nat.mod_one],
      by simp, fun _ h => h.elim, fun _ _ => trivial⟩
  have hμ₀ : μ x₀ = L := by subst hx₀; simp only [μ]; wram_simp [hp, hi]; omega
  obtain ⟨y, hrun, ⟨q, e, he, hkL, hys, hyt, hya, hyi, hyf, hyr, hyb, hyo, hyd, hyd', hyw, hpre,
    hout⟩, hcy⟩ := ExecWithin.loop_invariant I μ hstep hx₀I
  rw [hμ₀] at hrun
  have hLq : L = h * q + e := by
    by_contra hk
    rw [Cond.holds_eq, hyt, hyo, frame_getD_two_mul (by omega)] at hcy
    exact hcy rfl
  have hqL : q ≤ h * q := Nat.le_mul_of_pos_left q hh0
  have hnL : n < 2 ^ L := hL ▸ lt_two_pow_length_bits n
  have hnL' : 0 < L → 2 ^ (L - 1) ≤ n := fun h0 => hL ▸ two_pow_length_bits_le (hL ▸ h0)
  have hrq (t : ℕ) : radix w ^ t = 2 ^ (h * t) := by rw [radix_pow, hh]
  refine WP.of_execWithin hrun ?_
  rcases Nat.eq_zero_or_pos e with he0 | he0
  · -- no partial digit
    subst he0
    have hyw' : y.regs wt = 1 := by rw [hyw, pow_zero]
    wram_exec [hyo, hyw', hyd, hyr, hys, hya]
    simp only [time, alloc, blockEnd]
    wram_simp [hyo, hyw', hyd, hyr, hyf, hyb, hya, hyi, hp, hi, hys]
    have hLq' : L = h * q := by omega
    have hD : Holds w (Function.update y.mem f (f + 1 + q - f - 1)) f n := by
      apply holds_of_cells hw (D := q)
      · rw [Function.update_self]; omega
      · intro t ht
        rw [Function.update_of_ne (by omega), hpre t ht]
      · rw [hrq, ← hLq']; exact hnL
      · intro hq0
        rw [hrq]
        calc 2 ^ (h * (q - 1)) ≤ 2 ^ (L - 1) :=
              Nat.pow_le_pow_right (by norm_num) (by rw [Nat.mul_sub_one]; omega)
          _ ≤ n := hnL' (by omega)
    have hDl := hD.1
    rw [Function.update_self] at hDl
    refine ⟨by omega, hD, by omega, by omega, by omega, fun a ha => ?_⟩
    simp only [Data.write_mem, Data.set_mem]
    rw [Function.update_of_ne (by omega), hout a (by omega)]
  · -- store the partial top digit
    have hc : 1 < 2 ^ e := Nat.one_lt_two_pow (by omega)
    wram_exec [hyo, hyw, hyd, hyd', hyr, hc, hys, hya]
    simp only [time, alloc, blockEnd]
    wram_simp [hyo, hyw, hyd, hyr, hyf, hyb, hya, hyi, hp, hi, hys]
    have hlt : n / 2 ^ (h * q) < 2 ^ e := by
      rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.add_comm, ← hLq]
      exact hnL
    have htop : n / 2 ^ (h * q) % 2 ^ e = n / radix w ^ q % radix w := by
      rw [Nat.mod_eq_of_lt hlt, hrq, hrad, Nat.mod_eq_of_lt (lt_of_lt_of_le hlt
        (Nat.pow_le_pow_right (by norm_num) he.le))]
    have hD : Holds w (Function.update (Function.update y.mem (f + 1 + q)
        (n / 2 ^ (h * q) % 2 ^ e)) f (f + 1 + q + 1 - f - 1)) f n := by
      apply holds_of_cells hw (D := q + 1)
      · rw [Function.update_self]; omega
      · intro t ht
        rw [Function.update_of_ne (by omega)]
        rcases Nat.lt_succ_iff_lt_or_eq.1 ht with ht | rfl
        · rw [Function.update_of_ne (by omega), hpre t ht]
        · rw [Function.update_self, htop]
      · rw [hrq]
        calc n < 2 ^ L := hnL
          _ ≤ 2 ^ (h * (q + 1)) :=
              Nat.pow_le_pow_right (by norm_num) (by rw [Nat.mul_succ]; omega)
      · intro _
        rw [Nat.add_sub_cancel, hrq]
        calc 2 ^ (h * q) ≤ 2 ^ (L - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
          _ ≤ n := hnL' (by omega)
    have hDl := hD.1
    rw [Function.update_self] at hDl
    refine ⟨by omega, hD, by omega, by omega, by omega, fun a ha => ?_⟩
    simp only [Data.write_mem, Data.set_mem]
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), hout a (by omega)]

/-- `ReadFramedNat.exec` on any injectively chosen registers; the registers outside the bank
keep their values. -/
theorem exec_rename {r w : ℕ} (g : Fin 12 → Fin r) (hg : g.Injective) (hw : 2 ≤ w) (x : Data r)
    {u rest : List Bool} {i n f : ℕ} (hbeta : x.regs (g beta) = radix w)
    (hf : x.regs (g frontier) = f) (hi : x.regs (g pos) = i)
    (hpa : BitsHolds w x.mem (x.regs (g pa)) u) (hpaf : bitsEnd (x.regs (g pa)) u ≤ f)
    (hu : u.drop i = frame (Nat.bits n) ++ rest)
    (hfit : Fits w (f + alloc (Nat.bits n).length)) :
    ∃ y, ExecWithin w (program.rename g) x y (time (Nat.bits n).length) ∧
      y.regs (g res) = f ∧ Holds w y.mem f n ∧
      y.regs (g frontier) = blockEnd w f n ∧
      y.regs (g frontier) ≤ f + alloc (Nat.bits n).length ∧
      y.regs (g pos) = i + 2 * (Nat.bits n).length + 1 ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs (g beta) = radix w ∧
      y.regs (g pa) = x.regs (g pa) ∧ ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hbeta hf hi hpa hpaf hu hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, hframe⟩

end ReadFramedNat

/-! ### Rationals

A rational `q` is stored as the integer block of `q.num` directly followed by the number block
of `q.den` (`RatHolds`). The numerator of `encRat q` is framed, so it is read by
`ReadFramedNat`, which packs the data bits of a frame directly; this keeps the result at the
frontier with no scratch copy of the numerator. -/

/-- The block at `p` stores the rational `q`: the integer block of the numerator `q.num`,
directly followed by the number block of the denominator `q.den`. -/
def RatHolds (w : ℕ) (m : ℕ → ℕ) (p : ℕ) (q : ℚ) : Prop :=
  IntHolds w m p q.num ∧ Holds w m (intEnd w p q.num) q.den

/-- The first address after the rational block of `q` at `p`. -/
def ratEnd (w p : ℕ) (q : ℚ) : ℕ := blockEnd w (intEnd w p q.num) q.den

/-- **Frame.** A rational block stays valid when the memory is unchanged on it. -/
theorem RatHolds.of_eqOn {w : ℕ} {m m' : ℕ → ℕ} {p : ℕ} {q : ℚ} (h : RatHolds w m p q)
    (hmm' : ∀ a, p ≤ a → a < ratEnd w p q → m' a = m a) : RatHolds w m' p q :=
  ⟨h.1.of_eqOn fun a ha ha' => hmm' a ha (by unfold ratEnd blockEnd; omega),
    h.2.of_eqOn fun a ha ha' => hmm' a (by unfold intEnd blockEnd at ha; omega) ha'⟩

namespace ReadRat

/-- The bit block holding the code (preserved). -/
abbrev pa : Fin 18 := 0
/-- The position of the code (preserved). -/
abbrev pos : Fin 18 := 1
/-- The first free address. -/
abbrev frontier : Fin 18 := 2
/-- The result: the address of the new rational block. -/
abbrev res : Fin 18 := 3
/-- The radix `radix w` (preserved). -/
abbrev beta : Fin 18 := 4
/-- Constant one. -/
abbrev one : Fin 18 := 5
/-- Address scratch. -/
abbrev t : Fin 18 := 6
/-- The sign bit of the numerator. -/
abbrev s : Fin 18 := 7
/-- The saved position. -/
abbrev i0 : Fin 18 := 8
/-- The address of the magnitude of the numerator (`ReadFramedNat.res`). -/
abbrev nres : Fin 18 := 9
/-- The address of the denominator (`ReadNat.res`). -/
abbrev dres : Fin 18 := 17

/-- The registers of `ReadFramedNat.program`, in its order. -/
def bank₁ : Fin 12 → Fin 18 := ![pa, pos, frontier, nres, beta, 10, 11, 12, 13, 14, 15, 16]

/-- The first bank registers are distinct. -/
theorem bank₁_injective : bank₁.Injective := by decide

/-- The registers of `ReadNat.program`, in its order. -/
def bank₂ : Fin 12 → Fin 18 := ![pa, pos, frontier, dres, beta, 10, 11, 12, 13, 14, 15, 16]

/-- The second bank registers are distinct. -/
theorem bank₂_injective : bank₂.Injective := by decide

/-- `ReadFramedNat.program` on the registers `bank₁`. -/
def readNum : Code .standard 18 := ReadFramedNat.program.rename bank₁

/-- `ReadNat.program` on the registers `bank₂`. -/
def readDen : Code .standard 18 := ReadNat.program.rename bank₂

/-- Store the sign of the numerator, read its framed magnitude after it, then the denominator
after the frame. -/
def program : Code .standard 18 := ram[
  one ← #1; i0 ← pos; res ← frontier; t ← pa + pos; t ← t + one; t ← t + one; s ← *t;
  *res ← s; frontier ← frontier + one; pos ← t - pa; ⟪readNum⟫; ⟪readDen⟫; pos ← i0 ]

/-- The memory used, for a code of `lq` bits. -/
def alloc (lq : ℕ) : ℕ := lq + 1

/-- The instruction bound, for a code of `lq` bits. -/
def time (lq : ℕ) : ℕ := 12 * lq + 12

/-- **Reading a rational.** If the bits of the block `u` from position `i` to its end are
`encRat q`, the program writes the rational block of `q` at the frontier `f`, within
`12 L + 12` instructions for `L` the length of the code. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 18) {u : List Bool} {i f : ℕ} {q : ℚ}
    (hbeta : x.regs beta = radix w) (hf : x.regs frontier = f) (hi : x.regs pos = i)
    (hpa : BitsHolds w x.mem (x.regs pa) u) (hpaf : bitsEnd (x.regs pa) u ≤ f)
    (hu : u.drop i = encRat q) (hfit : Fits w (f + alloc (encRat q).length)) :
    ∃ y, ExecWithin w program x y (time (encRat q).length) ∧
      y.regs res = f ∧ RatHolds w y.mem f q ∧
      ratEnd w f q ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc (encRat q).length ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      y.regs beta = radix w ∧ y.regs pa = x.regs pa ∧ y.regs pos = x.regs pos := by
  obtain ⟨p, hp⟩ : ∃ p, x.regs pa = p := ⟨_, rfl⟩
  have hpa₀ := hpa
  rw [hp] at hpa₀ hpaf
  obtain ⟨hlen, hbits⟩ := hpa₀
  unfold bitsEnd at hpaf
  obtain ⟨Ln, hLn⟩ : ∃ Ln, q.num.natAbs.bits.length = Ln := ⟨_, rfl⟩
  obtain ⟨Ld, hLd⟩ : ∃ Ld, q.den.bits.length = Ld := ⟨_, rfl⟩
  have hcode :
      encRat q = true :: decide (q.num < 0) :: (frame q.num.natAbs.bits ++ q.den.bits) := by
    simp [encRat_apply, encPair_apply, encIntBin_apply, encNat_apply]
  have hlenq : (encRat q).length = 2 * Ln + Ld + 3 := by
    rw [hcode]; simp [hLn, hLd]; omega
  rw [hlenq] at hfit ⊢
  unfold alloc at hfit
  rw [hcode] at hu
  have h1 : Fits w 1 := fits_one (by omega)
  have hlu : i + (2 * Ln + Ld + 3) ≤ u.length := by
    have := length_le_of_drop_eq (r := []) (by rw [hu, List.append_nil]) (List.cons_ne_nil _ _)
    simp [hLn, hLd] at this
    omega
  have hsign : x.mem (p + i + 1 + 1) = (decide (q.num < 0)).toNat := by
    have := getD_of_drop_eq (v := [true, decide (q.num < 0)])
      (r := frame q.num.natAbs.bits ++ q.den.bits) (by simpa using hu) (j := 1) (by simp)
    rw [show p + i + 1 + 1 = p + 1 + (i + 1) by omega, hbits _ (by omega), this]
    simp
  have hu₁ : u.drop (i + 2) = frame q.num.natAbs.bits ++ q.den.bits := by
    rw [← List.drop_drop, hu]
    simp
  have hu₂ : u.drop (i + 2 * Ln + 3) = q.den.bits := by
    rw [show i + 2 * Ln + 3 = (i + 2) + (2 * Ln + 1) by omega, ← List.drop_drop, hu₁,
      List.drop_left' (by simp [hLn])]
  unfold program
  wram_exec [hf, hi, hp, hsign]
  refine WP.name fun x₁ hx₁ => ?_
  have hx₁m : x₁.mem = Function.update x.mem f (decide (q.num < 0)).toNat := by subst hx₁; rfl
  have hx₁u : BitsHolds w x₁.mem p u := by
    rw [hx₁m]
    exact (show BitsHolds w x.mem p u from ⟨hlen, hbits⟩).of_eqOn fun a _ ha => by
      rw [Function.update_of_ne (by unfold bitsEnd at ha; omega)]
  obtain ⟨y₁, hrun₁, ⟨hres₁, hholds₁, hend₁, hfr₁, hpos₁, hbelow₁, hβ₁, hpa₁⟩, hframe₁⟩ :=
    ExecWithin.rename_post bank₁_injective (ReadFramedNat.exec hw (x₁.comap bank₁)
      (u := u) (rest := q.den.bits) (i := i + 2) (n := q.num.natAbs) (f := f + 1)
      (show x₁.regs beta = radix w by subst hx₁; wram_simp [hbeta])
      (show x₁.regs frontier = f + 1 by subst hx₁; wram_simp [hf])
      (show x₁.regs pos = i + 2 by subst hx₁; wram_simp [hi, hp]; omega)
      (show BitsHolds w x₁.mem (x₁.regs pa) u by
        rw [show x₁.regs pa = p by subst hx₁; wram_simp [hp]]; exact hx₁u)
      (show bitsEnd (x₁.regs pa) u ≤ f + 1 by subst hx₁; wram_simp [hp]; unfold bitsEnd; omega)
      hu₁ (by unfold ReadFramedNat.alloc; rw [hLn]; exact hfit.of_le (by omega)))
  have hholds₁' : Holds w y₁.mem (f + 1) q.num.natAbs := hholds₁
  have hend₁' : y₁.regs frontier = blockEnd w (f + 1) q.num.natAbs := hend₁
  have hfr₁' : y₁.regs frontier ≤ f + 1 + (Ln + 1) := by
    have : y₁.regs frontier ≤ f + 1 + ReadFramedNat.alloc q.num.natAbs.bits.length := hfr₁
    rwa [ReadFramedNat.alloc, hLn] at this
  have hpos₁' : y₁.regs pos = i + 2 * Ln + 3 := by
    have : y₁.regs pos = i + 2 + 2 * q.num.natAbs.bits.length + 1 := hpos₁
    rw [this, hLn]; omega
  have hbelow₁' : ∀ a < f + 1, y₁.mem a = x₁.mem a := hbelow₁
  have hβ₁' : y₁.regs beta = radix w := hβ₁
  have hpa₁' : y₁.regs pa = p := by
    have : y₁.regs pa = x₁.regs pa := hpa₁
    rw [this]; subst hx₁; wram_simp [hp]
  have hy₁o : y₁.regs one = 1 := (hframe₁ one (by decide)).trans (by subst hx₁; wram_simp)
  have hy₁r : y₁.regs res = f := (hframe₁ res (by decide)).trans (by subst hx₁; wram_simp [hf])
  have hy₁i : y₁.regs i0 = i := (hframe₁ i0 (by decide)).trans (by subst hx₁; wram_simp [hi])
  rw [ReadFramedNat.time, hLn] at hrun₁
  have hy₁u : BitsHolds w y₁.mem p u :=
    hx₁u.of_eqOn fun a _ ha => hbelow₁' a (by unfold bitsEnd at ha; omega)
  have hnum : digitLen w q.num.natAbs ≤ Ln := by
    have := hend₁'.symm.trans_le hfr₁'
    unfold blockEnd at this
    omega
  obtain ⟨y₂, hrun₂, ⟨hres₂, hholds₂, hend₂, hfr₂, hbelow₂, hβ₂, hpa₂, hpos₂⟩, hframe₂⟩ :=
    ExecWithin.rename_post bank₂_injective (ReadNat.exec hw (y₁.comap bank₂)
      (u := u) (i := i + 2 * Ln + 3) (n := q.den) (f := blockEnd w (f + 1) q.num.natAbs)
      (show y₁.regs beta = radix w from hβ₁') (show y₁.regs frontier = _ from hend₁')
      (show y₁.regs pos = i + 2 * Ln + 3 from hpos₁')
      (show BitsHolds w y₁.mem (y₁.regs pa) u by rw [hpa₁']; exact hy₁u)
      (show bitsEnd (y₁.regs pa) u ≤ _ by rw [hpa₁']; unfold bitsEnd blockEnd; omega)
      (by omega) hu₂
      (by unfold ReadNat.alloc blockEnd; rw [hLd]; exact hfit.of_le (by omega)))
  have hholds₂' : Holds w y₂.mem (blockEnd w (f + 1) q.num.natAbs) q.den := hholds₂
  have hend₂' : blockEnd w (blockEnd w (f + 1) q.num.natAbs) q.den ≤ y₂.regs frontier := hend₂
  have hfr₂' : y₂.regs frontier ≤ blockEnd w (f + 1) q.num.natAbs + (Ld + 1) := by
    have : y₂.regs frontier ≤ blockEnd w (f + 1) q.num.natAbs + ReadNat.alloc q.den.bits.length :=
      hfr₂
    rwa [ReadNat.alloc, hLd] at this
  have hbelow₂' : ∀ a < blockEnd w (f + 1) q.num.natAbs, y₂.mem a = y₁.mem a := hbelow₂
  have hβ₂' : y₂.regs beta = radix w := hβ₂
  have hpa₂' : y₂.regs pa = p := (show y₂.regs pa = y₁.regs pa from hpa₂).trans hpa₁'
  have hy₂r : y₂.regs res = f := (hframe₂ res (by decide)).trans hy₁r
  have hy₂i : y₂.regs i0 = i := (hframe₂ i0 (by decide)).trans hy₁i
  rw [ReadNat.time, hLd] at hrun₂
  have hbe : blockEnd w (f + 1) q.num.natAbs = f + 1 + 1 + digitLen w q.num.natAbs := rfl
  refine WP.of_execWithin hrun₁ ?_
  refine WP.seq (WP.of_execWithin hrun₂ ?_)
  wram_exec [hy₂i]
  simp only [time, alloc, RatHolds, IntHolds, intEnd, ratEnd]
  wram_simp [hy₂r, hβ₂', hpa₂', hp, hi]
  refine ⟨by omega, ⟨⟨?_, hholds₁'.of_eqOn fun a _ ha => hbelow₂' a ha⟩, hholds₂'⟩, hend₂',
    by omega, fun a ha => ?_⟩
  · rw [hbelow₂' f (by omega), hbelow₁' f (by omega), hx₁m, Function.update_self]
  · rw [hbelow₂' a (by omega), hbelow₁' a (by omega), hx₁m, Function.update_of_ne (by omega)]

/-- `ReadRat.exec` on any injectively chosen registers; the registers outside the bank keep
their values. -/
theorem exec_rename {r w : ℕ} (g : Fin 18 → Fin r) (hg : g.Injective) (hw : 2 ≤ w) (x : Data r)
    {u : List Bool} {i f : ℕ} {q : ℚ} (hbeta : x.regs (g beta) = radix w)
    (hf : x.regs (g frontier) = f) (hi : x.regs (g pos) = i)
    (hpa : BitsHolds w x.mem (x.regs (g pa)) u) (hpaf : bitsEnd (x.regs (g pa)) u ≤ f)
    (hu : u.drop i = encRat q) (hfit : Fits w (f + alloc (encRat q).length)) :
    ∃ y, ExecWithin w (program.rename g) x y (time (encRat q).length) ∧
      y.regs (g res) = f ∧ RatHolds w y.mem f q ∧
      ratEnd w f q ≤ y.regs (g frontier) ∧ y.regs (g frontier) ≤ f + alloc (encRat q).length ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs (g beta) = radix w ∧
      y.regs (g pa) = x.regs (g pa) ∧ y.regs (g pos) = x.regs (g pos) ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hbeta hf hi hpa hpaf hu hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, hframe⟩

end ReadRat

end SingleExponentialLIP.WordRAM
