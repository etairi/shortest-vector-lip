import ShortestVectorLIP.WordRAM.Factoring.PolyW1

/-!
# Integer polynomial tools of [LLL82, §3] on the word RAM, I: layouts and conversions

The factoring algorithm (3.5) of Lenstra–Lenstra–Lovász [LLL82] computes with polynomials over `ℤ`
(the Hensel lift, exact division, primitive parts) and moves between `ℤ` and `𝔽ₚ = ZMod p`. Their
Level-F functions are the list functions of `Factoring/PolyList.lean`. This file fixes the layouts
of integer lists used by the word-RAM programs and implements the conversions between lists of
residues and lists over `ZMod p` in the API layout.

## Layouts

* `IntListAt w m q l f` (`WordRAM/OracleContracts.lean`): the cell `q` holds the length, the cell
  `q + 1 + i` a pointer to the integer `l[i]` (`IntAt`: a sign cell, then the canonical block of
  `|l[i]|`). Lists may share integers.
* `IntView w m q l f`: the pointer cells only, the length being kept in a register; so a prefix
  `l.take n` of an integer list is a view (`IntListAt.take`).
* `IntListAbove w m q l L f`: an integer list all of whose cells and integers lie in `[L, f)`; it
  depends only on the memory in `[L, f)` (`IntListAbove.frame`), so writes below `L` keep it.
* `IntListBound l K`: every entry has absolute value below `2 ^ K`. Costs are expressed through
  such bit bounds and the lengths, never through magnitudes.

## Words as integers

With `p < radix w` a residue `v < p` is a single digit: the integer `v` is the three cells
`[0, min v 1, v]` (`intAt_word`), and conversely the value of a nonnegative integer below the radix
at `q` is `m (q + 2) · m (q + 1)` (`intAt_word_read`): the digit times the digit count, which is
`0` for the integer `0`, whose block has no digit. Both are branch-free.

## Programs

Each program has `exec` (its specification), `exec_rename` and a calling convention `call`,
`call_exec` (arguments copied into a low bank `natBank h`, results copied back), as in
`Factoring/PolyW2.lean`. All need `p < radix w` (and `[NeZero p]`).

* `OfRes.program`: a residue view `l` to `ZModListAt l` (fresh integers, `3` cells each), within
  `19 |l| + 12` instructions and `4 |l| + 1` cells.
* `ZModToRes.program`: `ZModListAt l` to `ResListAt l`, within `14 |l| + 9` instructions and
  `|l| + 1` cells.
* `IntToRes.program`: an integer view `l` with entries below `2 ^ K` to `ResListAt (toZMod p l)`:
  the integer `p` is written once as `[0, 1, p]`, then every entry is divided by it (`IntDiv`) at
  one scratch address whose memory is reused, and the remainder word is read. It takes
  `|l| (IntDiv.time (K + 1) (K + 1) 1 + 20) + 16` instructions; the final frontier is
  `f + |l| + 1`, and the memory used lies below `f + |l| + 4 + IntDiv.alloc (K + 1) (K + 1) 1`.
* `OfResList.program`: `ResListListAt Ls` to `ZModListListAt Ls`, one `OfRes` per list, within
  `|Ls| (19 M + 27) + 9` instructions and `|Ls| (4 M + 2) + 1` cells for lists of length at most
  `M`.

## References

* [LLL82] A. K. Lenstra, H. W. Lenstra, Jr., L. Lovász, *Factoring polynomials with rational
  coefficients*, Math. Ann. 261 (1982), 515–534.
-/

namespace ShortestVectorLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword ShortestVectorLIP.Factoring

/-! ### Layouts of integer lists -/

/-- A view of an integer list at `q`: the cell `q + 1 + i` holds a pointer to the integer
`l.getD i 0`, all below `f`; the length is kept in a register by the programs, so that a prefix of
an integer list is a view (`IntListAt.take`). -/
def IntView (w : ℕ) (m : ℕ → ℕ) (q : ℕ) (l : List ℤ) (f : ℕ) : Prop :=
  q + l.length < f ∧ ∀ i < l.length, IntAt w m (m (q + 1 + i)) (l.getD i 0) f

/-- An integer list at `q` all of whose cells and integers lie in `[L, f)`. -/
def IntListAbove (w : ℕ) (m : ℕ → ℕ) (q : ℕ) (l : List ℤ) (L f : ℕ) : Prop :=
  L ≤ q ∧ IntListAt w m q l f ∧ ∀ i < l.length, L ≤ m (q + 1 + i)

/-- Every entry of `l` has absolute value below `2 ^ K`. -/
def IntListBound (l : List ℤ) (K : ℕ) : Prop := ∀ x ∈ l, x.natAbs < 2 ^ K

section Layouts

variable {w : ℕ} {m m' : ℕ → ℕ} {q f : ℕ} {l : List ℤ}

/-- **Frame.** An integer view below `f` stays valid when memory below `f` is unchanged. -/
theorem IntView.mono_mem (h : IntView w m q l f) (hm : ∀ a < f, m' a = m a) :
    IntView w m' q l f :=
  ⟨h.1, fun i hi => by
    rw [hm (q + 1 + i) (by have := h.1; omega)]
    exact (h.2 i hi).mono_mem hm⟩

/-- Raising the bound keeps an integer view valid. -/
theorem IntView.mono {f' : ℕ} (h : IntView w m q l f) (hf : f ≤ f') : IntView w m q l f' :=
  ⟨by have := h.1; omega, fun i hi => (h.2 i hi).mono hf⟩

/-- An integer list is a view of itself. -/
theorem IntListAt.toView (h : IntListAt w m q l f) : IntView w m q l f :=
  ⟨h.1, fun i hi => by rw [List.getD_eq_getElem _ _ hi]; exact h.2.2 i hi⟩

/-- A view with the length in its first cell is an integer list. -/
theorem IntView.toListAt (h : IntView w m q l f) (hlen : m q = l.length) :
    IntListAt w m q l f :=
  ⟨h.1, hlen, fun i hi => by have := h.2 i hi; rwa [List.getD_eq_getElem _ _ hi] at this⟩

/-- A prefix of an integer view is a view. -/
theorem IntView.take (h : IntView w m q l f) (n : ℕ) : IntView w m q (l.take n) f := by
  refine ⟨by rw [List.length_take]; have := h.1; omega, fun i hi => ?_⟩
  rw [List.length_take] at hi
  rw [PolyW.getD_take, ite_eq_left (by omega)]
  exact h.2 i (by omega)

/-- A prefix of an integer list is a view. -/
theorem IntListAt.take (h : IntListAt w m q l f) (n : ℕ) : IntView w m q (l.take n) f :=
  h.toView.take n

/-- The cells of an integer view lie below `f`. -/
theorem IntView.lt (h : IntView w m q l f) : q + l.length < f := h.1

/-- An entry of an integer view, through `getD`. -/
theorem IntView.getD (h : IntView w m q l f) {i : ℕ} (hi : i < l.length) :
    IntAt w m (m (q + 1 + i)) (l.getD i 0) f := h.2 i hi

/-- Raising the bound keeps an integer list valid. -/
theorem IntListAt.mono {f' : ℕ} (h : IntListAt w m q l f) (hf : f ≤ f') :
    IntListAt w m q l f' :=
  ⟨by have := h.1; omega, h.2.1, fun i hi => (h.2.2 i hi).mono hf⟩

/-- **Frame from below.** An integer list above `L` depends only on the memory in `[L, f)`. -/
theorem IntListAbove.frame {L : ℕ} (h : IntListAbove w m q l L f)
    (hm : ∀ a, L ≤ a → a < f → m' a = m a) : IntListAbove w m' q l L f := by
  obtain ⟨hLq, ⟨hq, hlen, hl⟩, hab⟩ := h
  refine ⟨hLq, ⟨hq, by rw [hm q hLq (by omega), hlen], fun i hi => ?_⟩, fun i hi => ?_⟩
  · rw [hm (q + 1 + i) (by omega) (by omega)]
    exact (hl i hi).frame fun a ha haf => hm a (le_trans (hab i hi) ha) haf
  · rw [hm (q + 1 + i) (by omega) (by omega)]
    exact hab i hi

/-- A write below `L` keeps an integer list above `L`. -/
theorem IntListAbove.update_of_lt {L a v : ℕ} (h : IntListAbove w m q l L f) (ha : a < L) :
    IntListAbove w (Function.update m a v) q l L f :=
  h.frame fun _ hb _ => Function.update_of_ne (by omega) _ _

/-- **Frame.** An integer list above `L` and below `f` stays valid when memory below `f` is
unchanged. -/
theorem IntListAbove.mono_mem {L : ℕ} (h : IntListAbove w m q l L f) (hm : ∀ a < f, m' a = m a) :
    IntListAbove w m' q l L f :=
  h.frame fun a _ ha => hm a ha

/-- Raising the upper bound keeps an integer list above `L` valid. -/
theorem IntListAbove.mono {L f' : ℕ} (h : IntListAbove w m q l L f) (hf : f ≤ f') :
    IntListAbove w m q l L f' :=
  ⟨h.1, h.2.1.mono hf, h.2.2⟩

/-- An entry of a bounded list is bounded. -/
theorem IntListBound.getD {K : ℕ} (h : IntListBound l K) (i : ℕ) :
    (l.getD i 0).natAbs < 2 ^ K := by
  rcases lt_or_ge i l.length with hi | hi
  · rw [List.getD_eq_getElem _ _ hi]
    exact h _ (List.getElem_mem hi)
  · rw [List.getD_eq_default _ _ hi, Int.natAbs_zero]
    exact Nat.two_pow_pos K

/-- A list is bounded as soon as its entries are. -/
theorem IntListBound.of_getD {K : ℕ} (h : ∀ i < l.length, (l.getD i 0).natAbs < 2 ^ K) :
    IntListBound l K := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  have := h i hi
  rwa [List.getD_eq_getElem _ _ hi] at this

/-- A larger bit bound is a bound. -/
theorem IntListBound.mono {K K' : ℕ} (h : IntListBound l K) (hK : K ≤ K') :
    IntListBound l K' :=
  fun x hx => lt_of_lt_of_le (h x hx) (Nat.pow_le_pow_right (by norm_num) hK)

end Layouts

/-! ### Words below the radix as integers -/

section Words

/-- A word below the radix has at most one digit: `digitLen w v = min v 1`. -/
theorem digitLen_word {w v : ℕ} (hv : v < radix w) : digitLen w v = 1 - (1 - v) := by
  rcases Nat.eq_zero_or_pos v with rfl | hv0
  · simp
  · rw [digitLen, digitsOf, Nat.digits_of_lt _ _ hv0.ne' hv, List.length_singleton]
    omega

/-- The digits of a nonzero word below the radix. -/
theorem digitsOf_word {w v : ℕ} (hv0 : 0 < v) (hv : v < radix w) : digitsOf w v = [v] :=
  Nat.digits_of_lt _ _ hv0.ne' hv

/-- The block of a word below the radix: `[min v 1, v]`. -/
theorem holds_word {w : ℕ} {m : ℕ → ℕ} {q v : ℕ} (hv : v < radix w)
    (h0 : m q = 1 - (1 - v)) (h1 : m (q + 1) = v) : Holds w m q v := by
  rcases Nat.eq_zero_or_pos v with rfl | hv0
  · exact holds_zero (by rw [h0])
  · refine ⟨by rw [h0, digitLen_word hv], fun i hi => ?_⟩
    rw [digitLen_word hv] at hi
    obtain rfl : i = 0 := by omega
    rw [digitsOf_word hv0 hv, add_zero, h1]
    rfl

/-- **A word as an integer.** The cells `[0, min v 1, v]` at `q` store the integer `v`, for a word
`v` below the radix. -/
theorem intAt_word {w : ℕ} {m : ℕ → ℕ} {q v f : ℕ} (hv : v < radix w) (hs : m q = 0)
    (h0 : m (q + 1) = 1 - (1 - v)) (h1 : m (q + 2) = v) (hf : q + 3 ≤ f) :
    IntAt w m q (v : ℤ) f := by
  refine ⟨by rw [hs, ite_eq_right (by omega)], ?_, ?_⟩
  · rw [Int.natAbs_natCast]
    exact holds_word hv h0 (by rw [show q + 1 + 1 = q + 2 by omega, h1])
  · unfold blockEnd
    rw [Int.natAbs_natCast, digitLen_word hv]
    omega

/-- **Reading a word.** The magnitude of an integer below the radix at `q` is the digit times the
digit count, `m (q + 1 + 1) · m (q + 1)` (`0` for the integer `0`, whose block has no digit). -/
theorem intAt_word_read {w : ℕ} {m : ℕ → ℕ} {q f : ℕ} {z : ℤ} (h : IntAt w m q z f)
    (hz : z.natAbs < radix w) : m (q + 1 + 1) * m (q + 1) = z.natAbs := by
  obtain ⟨-, hH, -⟩ := h
  rcases Nat.eq_zero_or_pos z.natAbs with h0 | h0
  · rw [hH.1, h0, digitLen_zero, mul_zero]
  · rw [hH.1, digitLen_word hz, show 1 - (1 - z.natAbs) = 1 by omega, mul_one]
    have := hH.2 0 (by rw [digitLen_word hz]; omega)
    rw [add_zero, digitsOf_word h0 hz] at this
    rw [this]
    rfl

/-- The representative of a residue as an integer. -/
theorem ofZMod_getD {p : ℕ} (l : List (ZMod p)) (i : ℕ) :
    (ofZMod l).getD i 0 = ((l.getD i 0).val : ℤ) := by
  rw [ofZMod, getD_map_of_eq (fun a : ZMod p => (a.val : ℤ)) (a := 0) (b := 0)]
  rw [ZMod.val_zero, Nat.cast_zero]

end Words

/-! ### From residues to the API layout -/

namespace OfRes

/-- Input: the residue view `l` (preserved). -/
abbrev pa : Fin 13 := 0
/-- Input: the length of `l` (preserved). -/
abbrev la : Fin 13 := 1
/-- The frontier. -/
abbrev frontier : Fin 13 := 2
/-- Output: the address of the new list. -/
abbrev res : Fin 13 := 3
/-- Constant one. -/
abbrev one : Fin 13 := 4
/-- Constant zero. -/
abbrev zero : Fin 13 := 5
/-- The address `f + |l| + 1` of the first integer. -/
abbrev base : Fin 13 := 6
/-- The loop index `i`. -/
abbrev ii : Fin 13 := 7
/-- The residue read. -/
abbrev v : Fin 13 := 8
/-- Its digit count `min v 1`. -/
abbrev t : Fin 13 := 9
/-- The address of the new integer. -/
abbrev ip : Fin 13 := 10
/-- Address scratch. -/
abbrev addr : Fin 13 := 11
/-- Address scratch. -/
abbrev s : Fin 13 := 12

/-- One entry: the integer `[0, min v 1, v]` at `base + 3 i` and its pointer in the cell
`f + 1 + i`. -/
def body : Code .standard 13 := ram[
  addr ← pa + ii; addr ← addr + one; v ← *addr;
  ip ← ii + ii; ip ← ip + ii; ip ← ip + base;
  *ip ← zero;
  t ← one - v; t ← one - t;
  s ← ip + one; *s ← t;
  s ← s + one; *s ← v;
  addr ← res + ii; addr ← addr + one; *addr ← ip;
  ii ← ii + one ]

/-- **A residue list in the API layout**: the length and the pointer cells at the frontier `f`,
then the integers, three cells each. -/
def program : Code .standard 13 := ram[
  one ← #1; zero ← #0; res ← frontier; *res ← la;
  base ← res + la; base ← base + one; ii ← #0;
  while ii < la do [ ⟪body⟫ ];
  s ← la + la; s ← s + la; frontier ← base + s ]

/-- The instruction bound for a list of length `L`. -/
def time (L : ℕ) : ℕ := 19 * L + 12

/-- The cells allocated for a list of length `L`: the length, `L` pointers and `L` integers of
three cells. -/
def alloc (L : ℕ) : ℕ := 4 * L + 1

/-- The loop invariant after `n` entries. -/
def Inv {p : ℕ} (A L f : ℕ) (M₀ : ℕ → ℕ) (l : List (ZMod p)) (n : ℕ) (y : Data 13) : Prop :=
  y.regs pa = A ∧ y.regs la = L ∧ y.regs res = f ∧ y.regs one = 1 ∧ y.regs zero = 0 ∧
    y.regs base = f + L + 1 ∧ (∀ a < f, y.mem a = M₀ a) ∧ y.mem f = L ∧
    (∀ j < n, y.mem (f + 1 + j) = f + L + 1 + 3 * j) ∧
    ∀ j < n, y.mem (f + L + 1 + 3 * j) = 0 ∧
      y.mem (f + L + 1 + 3 * j + 1) = 1 - (1 - (l.getD j 0).val) ∧
      y.mem (f + L + 1 + 3 * j + 2) = (l.getD j 0).val

/-- **One entry** keeps the invariant. -/
theorem body_step {w p : ℕ} [NeZero p] (hp : p < radix w) {l : List (ZMod p)} {A f : ℕ}
    {M₀ : ℕ → ℕ} (hl : ResView M₀ A l f) (hfit : Fits w (f + alloc l.length)) (y : Data 13)
    (hy : Inv A l.length f M₀ l (y.regs ii) y) (hn : y.regs ii < l.length) :
    ∃ z, ExecWithin w body y z 17 ∧ Inv A l.length f M₀ l (y.regs ii + 1) z ∧
      z.regs ii = y.regs ii + 1 := by
  obtain ⟨hpa, hla, hres, hone, hzero, hbase, hM, hf, hptr, hint⟩ := hy
  obtain ⟨n, hnv⟩ : ∃ n, y.regs ii = n := ⟨_, rfl⟩
  rw [hnv] at hn hptr hint ⊢
  set L := l.length with hL
  unfold alloc at hfit
  have hAf := hl.1
  have hw : 2 ≤ w := AxpyRes.two_le_of_lt_radix hp
  have h1 : Fits w 1 := fits_one (by omega)
  set vn := (l.getD n 0).val with hvn
  have hread : y.mem (A + n + 1) = vn := by
    rw [hM _ (by omega), show A + n + 1 = A + 1 + n by omega, hl.2 n hn]
  have hvlt : vn < p := ZMod.val_lt _
  have hfv : Fits w vn := fits_of_lt_radix hp hvlt
  unfold body
  wram_exec [hpa, hla, hres, hone, hzero, hbase, hnv, hread]
  refine ⟨?_, by wram_simp⟩
  unfold Inv
  wram_simp [hpa, hla, hres, hone, hzero, hbase]
  simp only [Data.write_mem, Data.set_mem]
  refine ⟨fun a ha => ?_, by omega, fun j hj => ?_, fun j hj => ?_⟩
  · have := hM a ha
    simp only [Function.update_apply]
    split_ifs <;> omega
  · have := hptr j
    simp only [Function.update_apply]
    split_ifs <;> omega
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
    · obtain ⟨e₀, e₁, e₂⟩ := hint j hj
      refine ⟨?_, ?_, ?_⟩ <;> (simp only [Function.update_apply]; split_ifs <;> omega)
    · refine ⟨?_, ?_, ?_⟩ <;> (simp only [Function.update_apply]; split_ifs <;> omega)

/-- The cells written by the program form the list `ofZMod l`, above `f`. -/
theorem listAbove_of_cells {w p : ℕ} [NeZero p] (hp : p < radix w) {m : ℕ → ℕ} {f F : ℕ}
    {l : List (ZMod p)} (hf : m f = l.length)
    (hptr : ∀ j < l.length, m (f + 1 + j) = f + l.length + 1 + 3 * j)
    (hint : ∀ j < l.length, m (f + l.length + 1 + 3 * j) = 0 ∧
      m (f + l.length + 1 + 3 * j + 1) = 1 - (1 - (l.getD j 0).val) ∧
      m (f + l.length + 1 + 3 * j + 2) = (l.getD j 0).val)
    (hF : f + alloc l.length ≤ F) : IntListAbove w m f (ofZMod l) f F := by
  unfold alloc at hF
  refine ⟨le_rfl, ⟨by rw [length_ofZMod]; omega, by rw [hf, length_ofZMod], fun i hi => ?_⟩,
    fun i hi => ?_⟩
  · have hi' : i < l.length := by rwa [length_ofZMod] at hi
    rw [hptr i hi', ← List.getD_eq_getElem _ 0 hi, ofZMod_getD]
    obtain ⟨e₀, e₁, e₂⟩ := hint i hi'
    exact intAt_word (lt_trans (ZMod.val_lt _) hp) e₀ e₁ e₂ (by omega)
  · rw [length_ofZMod] at hi
    rw [hptr i hi]
    omega

/-- **A residue list in the API layout.** For a view of a residue list `l` at `pa` below the
frontier `f`, with its length in `la`, and `p < radix w`, the program writes `ofZMod l`
(`ZModListAt`) at `f`, with fresh integers above `f`, leaves `f` in `res` and sets the frontier to
`f + alloc |l| = f + 4 |l| + 1`, within `time |l| = 19 |l| + 12` instructions. Memory below `f`
and the input registers are unchanged. -/
theorem exec {w p : ℕ} [NeZero p] (hp : p < radix w) (x : Data 13) {l : List (ZMod p)} {f : ℕ}
    (hf : x.regs frontier = f) (hl : ResView x.mem (x.regs pa) l f) (hla : x.regs la = l.length)
    (hfit : Fits w (f + alloc l.length)) :
    ∃ y, ExecWithin w program x y (time l.length) ∧
      y.regs res = f ∧ ZModListAt w y.mem f l (y.regs frontier) ∧
      IntListAbove w y.mem f (ofZMod l) f (y.regs frontier) ∧
      y.regs frontier = f + alloc l.length ∧ (∀ q < f, y.mem q = x.mem q) ∧
      y.regs pa = x.regs pa ∧ y.regs la = l.length := by
  obtain ⟨A, hA⟩ : ∃ A, x.regs pa = A := ⟨_, rfl⟩
  rw [hA] at hl ⊢
  set L := l.length with hL
  have hfit' : Fits w (f + (4 * L + 1)) := hfit
  have hw : 2 ≤ w := AxpyRes.two_le_of_lt_radix hp
  have h1 : Fits w 1 := fits_one (by omega)
  have hAf := hl.1
  unfold program
  wram_exec [hA, hla, hf]
  refine WP.name fun x₀ hx₀ => ?_
  have hI : Inv A L f x.mem l (x₀.regs ii) x₀ := by
    subst hx₀
    unfold Inv
    wram_simp [hA, hla, hf]
    exact ⟨fun a ha => Function.update_of_ne (by omega) _ _, fun j hj => hj.elim,
      fun j hj => hj.elim⟩
  have hi₀ : x₀.regs ii = 0 := by subst hx₀; wram_simp
  obtain ⟨y, hy, hyI, -⟩ := ExecWithin.loop_count (index := ii) (limit := la) (N := L)
    (T := 17) (body := body) (fun n y => Inv A L f x.mem l n y)
    (fun y hy => hy.2.1) (fun y hy hn => body_step hp hl hfit y hy hn) (by omega) hI
  rw [hi₀, Nat.sub_zero] at hy
  refine WP.of_execWithin hy ?_
  obtain ⟨hpa', hla', hres', hone', hzero', hbase', hM', hf', hptr', hint'⟩ := hyI
  have hab : IntListAbove w y.mem f (ofZMod l) f (f + alloc L) :=
    listAbove_of_cells hp hf' hptr' hint' le_rfl
  have hfr : f + L + 1 + (L + L + L) = f + alloc L := by unfold alloc; omega
  wram_exec [hla', hbase', hfr]
  refine ⟨by unfold time; omega, ?_, ?_, ?_, ?_, fun q hq => ?_, ?_, ?_⟩
  · wram_simp [hres']
  · wram_simp
    exact hab.2.1
  · wram_simp
    exact hab
  · wram_simp
  · wram_simp
    exact hM' q hq
  · wram_simp [hpa']
  · wram_simp [hla']

/-- `OfRes.exec` on renamed registers. -/
theorem exec_rename {r w p : ℕ} [NeZero p] (g : Fin 13 → Fin r) (hg : g.Injective)
    (hp : p < radix w) (x : Data r) {l : List (ZMod p)} {f : ℕ} (hf : x.regs (g frontier) = f)
    (hl : ResView x.mem (x.regs (g pa)) l f) (hla : x.regs (g la) = l.length)
    (hfit : Fits w (f + alloc l.length)) :
    ∃ y, ExecWithin w (program.rename g) x y (time l.length) ∧
      y.regs (g res) = f ∧ ZModListAt w y.mem f l (y.regs (g frontier)) ∧
      IntListAbove w y.mem f (ofZMod l) f (y.regs (g frontier)) ∧
      y.regs (g frontier) = f + alloc l.length ∧ (∀ q < f, y.mem q = x.mem q) ∧
      y.regs (g pa) = x.regs (g pa) ∧ y.regs (g la) = l.length ∧
      ∀ j, (∀ i, g i ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hp (x.comap g) hf hl hla hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, hframe⟩

/-- Call `OfRes.program` in the bank `0, …, 12` of a file of `n ≥ 13` registers: copy the
arguments from `rpa`, `rla`, `rfr`, run, copy the result to `rres` and the new frontier to
`rfr`. -/
def call {n : ℕ} (h : 13 ≤ n) (rpa rla rfr rres : Fin n) : Code .standard n :=
  let g := natBank h
  let bpa := g pa; let bla := g la; let bfr := g frontier; let bres := g res
  ram[ bpa ← rpa; bla ← rla; bfr ← rfr; ⟪program.rename g⟫; rres ← bres; rfr ← bfr ]

/-- **Calling the conversion.** `OfRes.exec` through `call`, for caller registers outside the
bank: `ofZMod l` at the frontier `f`, its address in `rres` and the new frontier `f + 4 |l| + 1` in
`rfr`; every register outside the bank other than `rres` and `rfr` is unchanged. -/
theorem call_exec {n w p : ℕ} [NeZero p] (h : 13 ≤ n) {rpa rla rfr rres : Fin n}
    (hrla : ∀ i, natBank h i ≠ rla) (hrfr : ∀ i, natBank h i ≠ rfr)
    (hrres : ∀ i, natBank h i ≠ rres) (hrf : rres ≠ rfr) (hp : p < radix w) (x : Data n)
    {l : List (ZMod p)} {f : ℕ} (hf : x.regs rfr = f) (hl : ResView x.mem (x.regs rpa) l f)
    (hla : x.regs rla = l.length) (hfit : Fits w (f + alloc l.length)) :
    ∃ y, ExecWithin w (call h rpa rla rfr rres) x y (time l.length + 5) ∧
      y.regs rres = f ∧ ZModListAt w y.mem f l (f + alloc l.length) ∧
      IntListAbove w y.mem f (ofZMod l) f (f + alloc l.length) ∧
      y.regs rfr = f + alloc l.length ∧ (∀ q < f, y.mem q = x.mem q) ∧
      ∀ j, (∀ i, natBank h i ≠ j) → j ≠ rres → j ≠ rfr → y.regs j = x.regs j := by
  unfold call
  dsimp only
  wram_exec
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have e₁ : x₁.regs (natBank h frontier) = f := by subst hx₁; wram_simp [hf]
  have e₂ : x₁.regs (natBank h pa) = x.regs rpa := by subst hx₁; wram_simp
  have e₃ : x₁.regs (natBank h la) = l.length := by subst hx₁; wram_simp [hla]
  have ex : ∀ j, (∀ i, natBank h i ≠ j) → x₁.regs j = x.regs j := by
    intro j hj; subst hx₁; wram_simp
  wram_call (OfRes.exec hp (x₁.comap (natBank h)) (l := l) (f := f) e₁
    (by show ResView x₁.mem (x₁.regs (natBank h pa)) l f; rw [em₁, e₂]; exact hl) e₃ hfit)
    renamed (natBank_injective h) with y ⟨⟨hres, hlist, hab, hfr, hmem, -, -⟩, hout⟩
  wram_exec [hres, hfr]
  refine ⟨by wram_simp, ?_, ?_, by wram_simp, fun q hq => ?_, fun j hj h1 h2 => ?_⟩
  · wram_simp
    rw [← hfr]
    exact hlist
  · wram_simp
    rw [← hfr]
    exact hab
  · wram_simp
    rw [hmem q hq, em₁]
  · wram_simp
    rw [hout j hj, ex j hj]

end OfRes

/-! ### From the API layout to residues -/

namespace ZModToRes

/-- Input: the list `l` in the API layout (`ZModListAt`; preserved). -/
abbrev pa : Fin 11 := 0
/-- The frontier. -/
abbrev frontier : Fin 11 := 1
/-- Output: the address of the residue list. -/
abbrev res : Fin 11 := 2
/-- Constant one. -/
abbrev one : Fin 11 := 3
/-- The length of `l`. -/
abbrev len : Fin 11 := 4
/-- The loop index `i`. -/
abbrev ii : Fin 11 := 5
/-- Address scratch. -/
abbrev addr : Fin 11 := 6
/-- The pointer to the integer of entry `i`. -/
abbrev ptr : Fin 11 := 7
/-- Address scratch. -/
abbrev s : Fin 11 := 8
/-- The digit count of the entry. -/
abbrev t : Fin 11 := 9
/-- The digit, then the residue. -/
abbrev v : Fin 11 := 10

/-- One entry: the residue `digit · digitCount` of the integer, in the cell `f + 1 + i`. -/
def body : Code .standard 11 := ram[
  addr ← pa + ii; addr ← addr + one; ptr ← *addr;
  s ← ptr + one; t ← *s; s ← s + one; v ← *s; v ← v * t;
  addr ← res + ii; addr ← addr + one; *addr ← v;
  ii ← ii + one ]

/-- **A list over `ZMod p` from the API layout to residues**: the length at the frontier `f`, then
one word per entry. -/
def program : Code .standard 11 := ram[
  one ← #1; len ← *pa; res ← frontier; *res ← len; s ← res + len; frontier ← s + one; ii ← #0;
  while ii < len do [ ⟪body⟫ ] ]

/-- The instruction bound for a list of length `L`. -/
def time (L : ℕ) : ℕ := 14 * L + 9

/-- The loop invariant after `n` entries. -/
def Inv {p : ℕ} (A L f : ℕ) (M₀ : ℕ → ℕ) (l : List (ZMod p)) (n : ℕ) (y : Data 11) : Prop :=
  y.regs pa = A ∧ y.regs len = L ∧ y.regs res = f ∧ y.regs one = 1 ∧
    y.regs frontier = f + L + 1 ∧ (∀ a < f, y.mem a = M₀ a) ∧ y.mem f = L ∧
    ∀ j < n, y.mem (f + 1 + j) = (l.getD j 0).val

/-- **One entry** keeps the invariant. -/
theorem body_step {w p : ℕ} [NeZero p] (hp : p < radix w) {l : List (ZMod p)} {A f : ℕ}
    {M₀ : ℕ → ℕ} (hl : ZModListAt w M₀ A l f) (hfit : Fits w (f + l.length + 1)) (y : Data 11)
    (hy : Inv A l.length f M₀ l (y.regs ii) y) (hn : y.regs ii < l.length) :
    ∃ z, ExecWithin w body y z 12 ∧ Inv A l.length f M₀ l (y.regs ii + 1) z ∧
      z.regs ii = y.regs ii + 1 := by
  obtain ⟨hpa, hlen, hres, hone, hfr, hM, hf, hdone⟩ := hy
  obtain ⟨n, hnv⟩ : ∃ n, y.regs ii = n := ⟨_, rfl⟩
  rw [hnv] at hn hdone ⊢
  set L := l.length with hL
  have hAf : A + l.length < f := by have := hl.1; rwa [length_ofZMod] at this
  have hw : 2 ≤ w := AxpyRes.two_le_of_lt_radix hp
  have h1 : Fits w 1 := fits_one (by omega)
  have hv := hl.toView
  have hent := hv.2 n (by rw [length_ofZMod]; omega)
  rw [ofZMod_getD] at hent
  obtain ⟨P, hP⟩ : ∃ P, M₀ (A + 1 + n) = P := ⟨_, rfl⟩
  rw [hP] at hent
  have hPf : P < f := hent.lt
  have hent' : IntAt w y.mem P ((l.getD n 0).val : ℤ) f := hent.mono_mem hM
  have hvlt : (l.getD n 0).val < radix w := lt_trans (ZMod.val_lt _) hp
  have hread := intAt_word_read hent' (by rw [Int.natAbs_natCast]; exact hvlt)
  rw [Int.natAbs_natCast] at hread
  have hreadP : y.mem (A + n + 1) = P := by
    rw [hM _ (by omega), show A + n + 1 = A + 1 + n by omega, hP]
  have hfv : Fits w (l.getD n 0).val := fits_of_lt_radix hp (ZMod.val_lt _)
  have hfP : Fits w (P + 1 + 1) := hfit.of_le (by have := hent.2.2; unfold blockEnd at this; omega)
  unfold body
  wram_exec [hpa, hres, hone, hnv, hreadP, hread]
  refine ⟨?_, by wram_simp⟩
  unfold Inv
  wram_simp [hpa, hlen, hres, hone, hfr]
  simp only [Data.write_mem, Data.set_mem]
  refine ⟨fun a ha => ?_, hf, fun j hj => ?_⟩
  · rw [Function.update_of_ne (by omega)]
    exact hM a ha
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
    · rw [Function.update_of_ne (by omega)]
      exact hdone j hj
    · rw [show f + 1 + j = f + j + 1 by omega, Function.update_self]

/-- **A list over `ZMod p` from the API layout to residues.** For `l` in the API layout
(`ZModListAt`) at `pa` below the frontier `f` and `p < radix w`, the program writes the residue
list `l` (`ResListAt`) at `f`, leaves `f` in `res` and sets the frontier to `f + |l| + 1`, within
`time |l| = 14 |l| + 9` instructions. Memory below `f` and `pa` are unchanged. -/
theorem exec {w p : ℕ} [NeZero p] (hp : p < radix w) (x : Data 11) {l : List (ZMod p)} {f : ℕ}
    (hf : x.regs frontier = f) (hl : ZModListAt w x.mem (x.regs pa) l f)
    (hfit : Fits w (f + l.length + 1)) :
    ∃ y, ExecWithin w program x y (time l.length) ∧
      y.regs res = f ∧ ResListAt y.mem f l (y.regs frontier) ∧
      y.regs frontier = f + l.length + 1 ∧ (∀ q < f, y.mem q = x.mem q) ∧
      y.regs pa = x.regs pa := by
  obtain ⟨A, hA⟩ : ∃ A, x.regs pa = A := ⟨_, rfl⟩
  rw [hA] at hl ⊢
  set L := l.length with hL
  have hw : 2 ≤ w := AxpyRes.two_le_of_lt_radix hp
  have h1 : Fits w 1 := fits_one (by omega)
  have hAf := hl.1
  have hlen : x.mem A = L := by rw [hl.2.1, length_ofZMod]
  rw [length_ofZMod] at hAf
  unfold program
  wram_exec [hA, hf, hlen]
  refine WP.name fun x₀ hx₀ => ?_
  have hI : Inv A L f x.mem l (x₀.regs ii) x₀ := by
    subst hx₀
    unfold Inv
    wram_simp [hA, hf, hlen]
    exact ⟨fun a ha => Function.update_of_ne (by omega) _ _, fun j hj => hj.elim⟩
  have hi₀ : x₀.regs ii = 0 := by subst hx₀; wram_simp
  obtain ⟨y, hy, hyI, -⟩ := ExecWithin.loop_count (index := ii) (limit := len) (N := L)
    (T := 12) (body := body) (fun n y => Inv A L f x.mem l n y)
    (fun y hy => hy.2.1) (fun y hy hn => body_step hp hl hfit y hy hn) (by omega) hI
  rw [hi₀, Nat.sub_zero] at hy
  refine WP.of_execWithin hy ?_
  obtain ⟨hpa', -, hres', -, hfr', hM', hf', hdone⟩ := hyI
  refine ⟨by unfold time; omega, hres', ⟨by omega, hf', fun i hi => hdone i hi⟩, hfr',
    fun q hq => hM' q hq, hpa'⟩

/-- `ZModToRes.exec` on renamed registers. -/
theorem exec_rename {r w p : ℕ} [NeZero p] (g : Fin 11 → Fin r) (hg : g.Injective)
    (hp : p < radix w) (x : Data r) {l : List (ZMod p)} {f : ℕ} (hf : x.regs (g frontier) = f)
    (hl : ZModListAt w x.mem (x.regs (g pa)) l f) (hfit : Fits w (f + l.length + 1)) :
    ∃ y, ExecWithin w (program.rename g) x y (time l.length) ∧
      y.regs (g res) = f ∧ ResListAt y.mem f l (y.regs (g frontier)) ∧
      y.regs (g frontier) = f + l.length + 1 ∧ (∀ q < f, y.mem q = x.mem q) ∧
      y.regs (g pa) = x.regs (g pa) ∧ ∀ j, (∀ i, g i ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hp (x.comap g) hf hl hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, hframe⟩

/-- Call `ZModToRes.program` in the bank `0, …, 10` of a file of `n ≥ 11` registers: copy the
arguments from `rpa`, `rfr`, run, copy the result to `rres` and the new frontier to `rfr`. -/
def call {n : ℕ} (h : 11 ≤ n) (rpa rfr rres : Fin n) : Code .standard n :=
  let g := natBank h
  let bpa := g pa; let bfr := g frontier; let bres := g res
  ram[ bpa ← rpa; bfr ← rfr; ⟪program.rename g⟫; rres ← bres; rfr ← bfr ]

/-- **Calling the conversion.** `ZModToRes.exec` through `call`, for caller registers outside the
bank: the residue list at the frontier `f`, its address in `rres` and the new frontier
`f + |l| + 1` in `rfr`; every register outside the bank other than `rres` and `rfr` is
unchanged. -/
theorem call_exec {n w p : ℕ} [NeZero p] (h : 11 ≤ n) {rpa rfr rres : Fin n}
    (hrfr : ∀ i, natBank h i ≠ rfr) (hrres : ∀ i, natBank h i ≠ rres) (hrf : rres ≠ rfr)
    (hp : p < radix w) (x : Data n) {l : List (ZMod p)} {f : ℕ} (hf : x.regs rfr = f)
    (hl : ZModListAt w x.mem (x.regs rpa) l f) (hfit : Fits w (f + l.length + 1)) :
    ∃ y, ExecWithin w (call h rpa rfr rres) x y (time l.length + 4) ∧
      y.regs rres = f ∧ ResListAt y.mem f l (f + l.length + 1) ∧
      y.regs rfr = f + l.length + 1 ∧ (∀ q < f, y.mem q = x.mem q) ∧
      ∀ j, (∀ i, natBank h i ≠ j) → j ≠ rres → j ≠ rfr → y.regs j = x.regs j := by
  unfold call
  dsimp only
  wram_exec
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have e₁ : x₁.regs (natBank h frontier) = f := by subst hx₁; wram_simp [hf]
  have e₂ : x₁.regs (natBank h pa) = x.regs rpa := by subst hx₁; wram_simp
  have ex : ∀ j, (∀ i, natBank h i ≠ j) → x₁.regs j = x.regs j := by
    intro j hj; subst hx₁; wram_simp
  wram_call (ZModToRes.exec hp (x₁.comap (natBank h)) (l := l) (f := f) e₁
    (by show ZModListAt w x₁.mem (x₁.regs (natBank h pa)) l f; rw [em₁, e₂]; exact hl) hfit)
    renamed (natBank_injective h) with y ⟨⟨hres, hlist, hfr, hmem, -⟩, hout⟩
  wram_exec [hres, hfr]
  refine ⟨by wram_simp, ?_, by wram_simp, fun q hq => ?_, fun j hj h1 h2 => ?_⟩
  · wram_simp
    rw [← hfr]
    exact hlist
  · wram_simp
    rw [hmem q hq, em₁]
  · wram_simp
    rw [hout j hj, ex j hj]

end ZModToRes

/-! ### From integers to residues -/

/-- The representative of the reduction of an integer entry modulo `p`. -/
theorem toZMod_getD_val {p : ℕ} [NeZero p] (l : List ℤ) (i : ℕ) :
    ((toZMod p l).getD i 0).val = (l.getD i 0 % (p : ℤ)).natAbs := by
  rw [toZMod, getD_map_of_eq (Int.castRingHom (ZMod p)) (a := 0) (map_zero _)]
  change ((l.getD i 0 : ℤ) : ZMod p).val = _
  have := ZMod.val_intCast (n := p) (l.getD i 0)
  omega

/-- `IntDiv.time` is monotone. -/
theorem intDiv_time_mono {a a' b b' c c' : ℕ} (ha : a ≤ a') (hb : b ≤ b') (hc : c ≤ c') :
    IntDiv.time a b c ≤ IntDiv.time a' b' c' := by
  unfold IntDiv.time
  gcongr

/-- `IntDiv.alloc` is monotone. -/
theorem intDiv_alloc_mono {a a' b b' c c' : ℕ} (ha : a ≤ a') (hb : b ≤ b') (hc : c ≤ c') :
    IntDiv.alloc a b c ≤ IntDiv.alloc a' b' c' := by
  unfold IntDiv.alloc
  gcongr

/-- The bit count `⌊log₂ |z|⌋ + 1` of an integer below `2 ^ K` is at most `K + 1`. -/
theorem log_natAbs_succ_le {z : ℤ} {K : ℕ} (h : z.natAbs < 2 ^ K) :
    Nat.log 2 z.natAbs + 1 ≤ K + 1 :=
  Nat.succ_le_succ (log_le_of_le_two_pow h.le)

/-- The digit count of an integer below `2 ^ K` is at most `K + 1`. -/
theorem digitLen_natAbs_le_succ {w : ℕ} (hw : 2 ≤ w) {z : ℤ} {K : ℕ} (h : z.natAbs < 2 ^ K) :
    digitLen w z.natAbs ≤ K + 1 :=
  digitLen_le_of_le_two_pow hw h.le

namespace IntToRes

/-- A register at or above `45` is not one of the bank registers below `45`. -/
theorem ne_low {q i : Fin 62} (hq : 45 ≤ q.val) (hi : i.val < 45) : q ≠ i := by
  intro h
  rw [h] at hq
  omega

/-- The dividend of `IntDiv` (bank register `IntDiv.pa`). -/
abbrev dPa : Fin 62 := 27
/-- The divisor of `IntDiv` (bank register `IntDiv.pb`). -/
abbrev dPb : Fin 62 := 28
/-- The radix of `IntDiv` (bank register `IntDiv.beta`). -/
abbrev dBeta : Fin 62 := 29
/-- The half width of `IntDiv` (bank register `IntDiv.half`). -/
abbrev dHalf : Fin 62 := 30
/-- The frontier of `IntDiv` (bank register `IntDiv.frontier`). -/
abbrev dFrontier : Fin 62 := 31
/-- The remainder of `IntDiv` (bank register `IntDiv.resr`). -/
abbrev dResr : Fin 62 := 33
/-- Input: the integer view `l` (preserved). -/
abbrev pa : Fin 62 := 45
/-- Input: the length of `l` (preserved). -/
abbrev la : Fin 62 := 46
/-- Input: the modulus `p` (preserved). -/
abbrev pp : Fin 62 := 47
/-- The radix (preserved). -/
abbrev beta : Fin 62 := 48
/-- The half width `w / 2` (preserved). -/
abbrev half : Fin 62 := 49
/-- The frontier. -/
abbrev frontier : Fin 62 := 50
/-- Output: the address of the residue list. -/
abbrev res : Fin 62 := 51
/-- Constant one. -/
abbrev one : Fin 62 := 52
/-- Constant zero. -/
abbrev zero : Fin 62 := 53
/-- The address `f + |l| + 1` of the integer `p`. -/
abbrev pint : Fin 62 := 54
/-- The scratch address `f + |l| + 4` at which every division runs. -/
abbrev scr : Fin 62 := 55
/-- The loop index `i`. -/
abbrev ii : Fin 62 := 56
/-- Address scratch. -/
abbrev addr : Fin 62 := 57
/-- Address scratch. -/
abbrev s : Fin 62 := 58
/-- The digit count of the remainder. -/
abbrev t : Fin 62 := 59
/-- The remainder, then the residue. -/
abbrev v : Fin 62 := 60
/-- The pointer to the entry `l_i`. -/
abbrev ent : Fin 62 := 61

/-- One entry: `IntDiv` of `l_i` by `p` at the scratch address, then the remainder word
`digit · digitCount` in the cell `f + 1 + i`. -/
def body : Code .standard 62 := ram[
  addr ← pa + ii; addr ← addr + one; ent ← *addr;
  dPa ← ent; dPb ← pint; dBeta ← beta; dHalf ← half; dFrontier ← scr;
  ⟪IntDiv.program.rename (natBank (by norm_num))⟫;
  v ← dResr;
  s ← v + one; t ← *s; s ← s + one; v ← *s; v ← v * t;
  addr ← res + ii; addr ← addr + one; *addr ← v;
  ii ← ii + one ]

/-- **Reduction of an integer list modulo `p`**: the length at the frontier `f`, the integer `p`
(`[0, 1, p]`) after the `|l|` result cells, then one division per entry at the scratch address
after it, whose memory is reused; the final frontier is `f + |l| + 1`. -/
def program : Code .standard 62 := ram[
  one ← #1; zero ← #0; res ← frontier; *res ← la;
  s ← res + la; pint ← s + one;
  *pint ← zero; s ← pint + one; *s ← one; s ← s + one; *s ← pp;
  scr ← s + one; ii ← #0;
  while ii < la do [ ⟪body⟫ ];
  frontier ← pint ]

/-- The instruction bound of one entry, for entries below `2 ^ K`. -/
def stepTime (K : ℕ) : ℕ := IntDiv.time (K + 1) (K + 1) 1 + 18

/-- The instruction bound for a list of length `L` with entries below `2 ^ K`. -/
def time (L K : ℕ) : ℕ := L * (stepTime K + 2) + 16

/-- The cells used above the frontier: the result, the integer `p` and the scratch of one
division. -/
def alloc (L K : ℕ) : ℕ := L + 4 + IntDiv.alloc (K + 1) (K + 1) 1

/-- The loop invariant after `n` entries. -/
def Inv (w p A L f : ℕ) (M₀ : ℕ → ℕ) (l : List ℤ) (n : ℕ) (y : Data 62) : Prop :=
  y.regs pa = A ∧ y.regs la = L ∧ y.regs pp = p ∧ y.regs beta = radix w ∧
    y.regs half = w / 2 ∧ y.regs res = f ∧ y.regs one = 1 ∧ y.regs pint = f + L + 1 ∧
    y.regs scr = f + L + 4 ∧ (∀ a < f, y.mem a = M₀ a) ∧ y.mem f = L ∧
    y.mem (f + L + 1) = 0 ∧ y.mem (f + L + 2) = 1 ∧ y.mem (f + L + 3) = p ∧
    ∀ j < n, y.mem (f + 1 + j) = (l.getD j 0 % (p : ℤ)).natAbs

/-- The integer `p` written as `[0, 1, p]`. -/
theorem intAt_p {w p : ℕ} [NeZero p] (hp : p < radix w) {m : ℕ → ℕ} {q F : ℕ} (h0 : m q = 0)
    (h1 : m (q + 1) = 1) (h2 : m (q + 2) = p) (hF : q + 3 ≤ F) : IntAt w m q (p : ℤ) F :=
  intAt_word hp h0 (by rw [h1]; have := NeZero.pos p; omega) h2 hF

/-- **One entry** keeps the invariant. -/
theorem body_step {w p : ℕ} [NeZero p] (hp : p < radix w) {l : List ℤ} {A f K : ℕ}
    {M₀ : ℕ → ℕ} (hl : IntView w M₀ A l f) (hK : IntListBound l K)
    (hfit : Fits w (f + alloc l.length K)) (y : Data 62)
    (hy : Inv w p A l.length f M₀ l (y.regs ii) y) (hn : y.regs ii < l.length) :
    ∃ z, ExecWithin w body y z (stepTime K) ∧ Inv w p A l.length f M₀ l (y.regs ii + 1) z ∧
      z.regs ii = y.regs ii + 1 := by
  obtain ⟨hpa, hla, hpp, hbeta, hhalf, hres, hone, hpint, hscr, hM, hf, hp0, hp1, hp2, hdone⟩ :=
    hy
  obtain ⟨n, hnv⟩ : ∃ n, y.regs ii = n := ⟨_, rfl⟩
  rw [hnv] at hn hdone ⊢
  set L := l.length with hL
  set S := f + L + 4 with hS
  unfold alloc at hfit
  have hAf := hl.1
  have hw : 2 ≤ w := AxpyRes.two_le_of_lt_radix hp
  have h1 : Fits w 1 := fits_one (by omega)
  set z := l.getD n 0 with hz
  have hent := hl.2 n hn
  obtain ⟨P, hP⟩ : ∃ P, M₀ (A + 1 + n) = P := ⟨_, rfl⟩
  rw [hP] at hent
  have hreadP : y.mem (A + n + 1) = P := by
    rw [hM _ (by omega), show A + n + 1 = A + 1 + n by omega, hP]
  have hentS : IntAt w y.mem P z S := (hent.mono_mem hM).mono (by omega)
  have hpS : IntAt w y.mem (f + L + 1) (p : ℤ) S :=
    intAt_p hp hp0 (by rw [show f + L + 1 + 1 = f + L + 2 by omega, hp1])
      (by rw [show f + L + 1 + 2 = f + L + 3 by omega, hp2]) (by omega)
  have hzK : z.natAbs < 2 ^ K := hK.getD n
  have hdp : digitLen w (p : ℤ).natAbs = 1 := by
    rw [Int.natAbs_natCast, digitLen_word hp]
    have := NeZero.pos p
    omega
  have hTdiv : IntDiv.time (Nat.log 2 z.natAbs + 1) (digitLen w z.natAbs)
      (digitLen w (p : ℤ).natAbs) ≤ IntDiv.time (K + 1) (K + 1) 1 :=
    intDiv_time_mono (log_natAbs_succ_le hzK) (digitLen_natAbs_le_succ hw hzK) hdp.le
  have hAdiv : IntDiv.alloc (Nat.log 2 z.natAbs + 1) (digitLen w z.natAbs)
      (digitLen w (p : ℤ).natAbs) ≤ IntDiv.alloc (K + 1) (K + 1) 1 :=
    intDiv_alloc_mono (log_natAbs_succ_le hzK) (digitLen_natAbs_le_succ hw hzK) hdp.le
  unfold body
  wram_exec [hpa, hnv, hone, hreadP, hpint, hbeta, hhalf, hscr]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
  wram_call (IntDiv.exec hw (y₁.comap (natBank (k := 45) (n := 62) (by norm_num)))
    (z := z) (d := (p : ℤ)) (f := S)
    (by show y₁.regs dBeta = radix w; subst hy₁; wram_simp [hbeta])
    (by show y₁.regs dHalf = w / 2; subst hy₁; wram_simp [hhalf])
    (by show y₁.regs dFrontier = S; subst hy₁; wram_simp [hscr])
    (by show IntAt w y₁.mem (y₁.regs dPa) z S; rw [em₁]; subst hy₁; wram_simp; exact hentS)
    (by show IntAt w y₁.mem (y₁.regs dPb) (p : ℤ) S; rw [em₁]; subst hy₁; wram_simp [hpint]
        exact hpS)
    (by exact_mod_cast (NeZero.pos p).ne') (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₂ ⟨⟨hr₂, hR₂, hQ₂, hF₂, hm₂, -, -, -, -⟩, hout₂⟩
  obtain ⟨R, hRe⟩ : ∃ R, y₂.regs dResr = R := ⟨_, rfl⟩
  replace hr₂ : S ≤ R := hRe ▸ hr₂
  obtain ⟨Q, hQe⟩ : ∃ Q, y₂.regs (natBank (k := 45) (n := 62) (by norm_num) IntDiv.resq) = Q :=
    ⟨_, rfl⟩
  obtain ⟨F₂, hF₂e⟩ :
      ∃ F, y₂.regs (natBank (k := 45) (n := 62) (by norm_num) IntDiv.frontier) = F := ⟨_, rfl⟩
  replace hR₂ : IntAt w y₂.mem R (z % (p : ℤ)) Q := hRe ▸ hQe ▸ hR₂
  replace hQ₂ : IntAt w y₂.mem Q (z / (p : ℤ)) F₂ := hQe ▸ hF₂e ▸ hQ₂
  replace hF₂ : F₂ ≤ S + IntDiv.alloc (Nat.log 2 z.natAbs + 1) (digitLen w z.natAbs)
      (digitLen w (p : ℤ).natAbs) := hF₂e ▸ hF₂
  have hm₂' : ∀ a < S, y₂.mem a = y.mem a := fun a ha => by rw [hm₂ a ha, em₁]
  have g₂ : ∀ q : Fin 62, 45 ≤ q.val → y₂.regs q = y₁.regs q := fun q hq =>
    hout₂ q (natBank_ne _ hq)
  have hmod : (z % (p : ℤ)).natAbs < radix w := by
    have h0 : 0 ≤ z % (p : ℤ) := Int.emod_nonneg _ (by exact_mod_cast (NeZero.pos p).ne')
    have h1 : z % (p : ℤ) < p := Int.emod_lt_of_pos _ (by exact_mod_cast NeZero.pos p)
    omega
  have hread := intAt_word_read hR₂ hmod
  have hfv : Fits w (z % (p : ℤ)).natAbs := (radix_fits hw).of_le hmod.le
  have hRQ : R + 1 + 1 ≤ Q := by
    have := hR₂.2.2
    unfold blockEnd at this
    omega
  have hQF : Q < F₂ := hQ₂.lt
  have hfR : Fits w (R + 1 + 1) := hfit.of_le (by omega)
  have k₂ : y₂.regs one = 1 ∧ y₂.regs res = f ∧ y₂.regs ii = n := by
    refine ⟨?_, ?_, ?_⟩ <;> (rw [g₂ _ (by decide)]; subst hy₁; wram_simp [hone, hres, hnv])
  obtain ⟨k₂one, k₂res, k₂ii⟩ := k₂
  unfold stepTime
  wram_exec [hRe, k₂one, k₂res, k₂ii, hread]
  refine ⟨?_, by wram_simp⟩
  have g : ∀ q : Fin 62, 45 ≤ q.val → q ≠ addr → q ≠ ent → y₂.regs q = y.regs q := by
    intro q hq h₁ h₂
    have c₁ : q ≠ dPa := ne_low hq (by decide)
    have c₂ : q ≠ dPb := ne_low hq (by decide)
    have c₃ : q ≠ dBeta := ne_low hq (by decide)
    have c₄ : q ≠ dHalf := ne_low hq (by decide)
    have c₅ : q ≠ dFrontier := ne_low hq (by decide)
    rw [g₂ q hq]
    subst hy₁
    wram_simp
  unfold Inv
  wram_simp [g pa (by decide) (by decide) (by decide), g la (by decide) (by decide) (by decide),
    g pp (by decide) (by decide) (by decide), g beta (by decide) (by decide) (by decide),
    g half (by decide) (by decide) (by decide), k₂res, k₂one,
    g pint (by decide) (by decide) (by decide), g scr (by decide) (by decide) (by decide),
    hpa, hla, hpp, hbeta, hhalf, hpint, hscr]
  simp only [Data.write_mem, Data.set_mem]
  refine ⟨hS, fun a ha => ?_, ?_, ?_, ?_, ?_, fun j hj => ?_⟩
  · rw [Function.update_of_ne (by omega), hm₂' a (by omega)]
    exact hM a ha
  · rw [hm₂' f (by omega)]
    exact hf
  · rw [hm₂' _ (by omega)]
    exact hp0
  · rw [hm₂' _ (by omega)]
    exact hp1
  · rw [hm₂' _ (by omega)]
    exact hp2
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
    · rw [Function.update_of_ne (by omega), hm₂' _ (by omega)]
      exact hdone j hj
    · rw [show f + 1 + j = f + j + 1 by omega, Function.update_self]

/-- **Reduction of an integer list modulo `p`.** For a view of an integer list `l` at `pa` below
the frontier `f`, with its length in `la`, entries below `2 ^ K` in absolute value, the modulus
`p < radix w` in `pp`, the radix in `beta` and `w / 2` in `half`, the program writes the residue
list `toZMod p l` (`ResListAt`) at `f`, leaves `f` in `res` and sets the frontier to
`f + |l| + 1`, within `time |l| K` instructions; it uses the memory below `f + alloc |l| K`
(scratch above the new frontier). Memory below `f` and the input registers are unchanged. -/
theorem exec {w p : ℕ} [NeZero p] (hp : p < radix w) (x : Data 62) {l : List ℤ} {f K : ℕ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hpp : x.regs pp = p) (hl : IntView w x.mem (x.regs pa) l f) (hla : x.regs la = l.length)
    (hK : IntListBound l K) (hfit : Fits w (f + alloc l.length K)) :
    ∃ y, ExecWithin w program x y (time l.length K) ∧
      y.regs res = f ∧ ResListAt y.mem f (toZMod p l) (y.regs frontier) ∧
      y.regs frontier = f + l.length + 1 ∧ (∀ q < f, y.mem q = x.mem q) ∧
      y.regs pa = x.regs pa ∧ y.regs la = l.length ∧ y.regs pp = p ∧
      y.regs beta = radix w ∧ y.regs half = w / 2 := by
  obtain ⟨A, hA⟩ : ∃ A, x.regs pa = A := ⟨_, rfl⟩
  rw [hA] at hl ⊢
  set L := l.length with hL
  have hfit' : Fits w (f + (L + 4 + IntDiv.alloc (K + 1) (K + 1) 1)) := hfit
  have hw : 2 ≤ w := AxpyRes.two_le_of_lt_radix hp
  have h1 : Fits w 1 := fits_one (by omega)
  have hfp : Fits w p := (radix_fits hw).of_le hp.le
  have hAf := hl.1
  unfold program
  wram_exec [hA, hla, hf, hpp]
  refine WP.name fun x₀ hx₀ => ?_
  have hI : Inv w p A L f x.mem l (x₀.regs ii) x₀ := by
    subst hx₀
    unfold Inv
    wram_simp [hA, hla, hf, hpp, hbeta, hhalf]
    simp only [Data.write_mem, Data.set_mem]
    refine ⟨fun a ha => ?_, fun j hj => hj.elim⟩
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
  have hi₀ : x₀.regs ii = 0 := by subst hx₀; wram_simp
  obtain ⟨y, hy, hyI, -⟩ := ExecWithin.loop_count (index := ii) (limit := la) (N := L)
    (T := stepTime K) (body := body) (fun n y => Inv w p A L f x.mem l n y)
    (fun y hy => hy.2.1) (fun y hy hn => body_step hp hl hK hfit y hy hn) (by omega) hI
  rw [hi₀, Nat.sub_zero] at hy
  refine WP.of_execWithin hy ?_
  obtain ⟨hpa', hla', hpp', hbeta', hhalf', hres', -, hpint', -, hM', hf', -, -, -, hdone⟩ := hyI
  wram_exec [hpint']
  refine ⟨by unfold time; omega, ?_, ?_, ?_, fun q hq => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · wram_simp [hres']
  · wram_simp
    refine ⟨by rw [length_toZMod]; omega, by rw [hf', length_toZMod], fun i hi => ?_⟩
    rw [length_toZMod] at hi
    rw [hdone i hi, toZMod_getD_val]
  · wram_simp
  · wram_simp
    exact hM' q hq
  · wram_simp [hpa']
  · wram_simp [hla']
  · wram_simp [hpp']
  · wram_simp [hbeta']
  · wram_simp [hhalf']

/-- `IntToRes.exec` on renamed registers. -/
theorem exec_rename {r w p : ℕ} [NeZero p] (g : Fin 62 → Fin r) (hg : g.Injective)
    (hp : p < radix w) (x : Data r) {l : List ℤ} {f K : ℕ} (hbeta : x.regs (g beta) = radix w)
    (hhalf : x.regs (g half) = w / 2) (hf : x.regs (g frontier) = f) (hpp : x.regs (g pp) = p)
    (hl : IntView w x.mem (x.regs (g pa)) l f) (hla : x.regs (g la) = l.length)
    (hK : IntListBound l K) (hfit : Fits w (f + alloc l.length K)) :
    ∃ y, ExecWithin w (program.rename g) x y (time l.length K) ∧
      y.regs (g res) = f ∧ ResListAt y.mem f (toZMod p l) (y.regs (g frontier)) ∧
      y.regs (g frontier) = f + l.length + 1 ∧ (∀ q < f, y.mem q = x.mem q) ∧
      y.regs (g pa) = x.regs (g pa) ∧ y.regs (g la) = l.length ∧ y.regs (g pp) = p ∧
      y.regs (g beta) = radix w ∧ y.regs (g half) = w / 2 ∧
      ∀ j, (∀ i, g i ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hp (x.comap g) hbeta hhalf hf hpp hl hla hK hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, hframe⟩

/-- Call `IntToRes.program` in the bank `0, …, 61` of a file of `n ≥ 62` registers: copy the
arguments from `rpa, rla, rp, rbeta, rhalf, rfr`, run, copy the result to `rres` and the new
frontier to `rfr`. -/
def call {n : ℕ} (h : 62 ≤ n) (rpa rla rp rbeta rhalf rfr rres : Fin n) : Code .standard n :=
  let g := natBank h
  let bpa := g pa; let bla := g la; let bp := g pp; let bbeta := g beta; let bhalf := g half
  let bfr := g frontier; let bres := g res
  ram[ bpa ← rpa; bla ← rla; bp ← rp; bbeta ← rbeta; bhalf ← rhalf; bfr ← rfr;
    ⟪program.rename g⟫; rres ← bres; rfr ← bfr ]

/-- **Calling the reduction.** `IntToRes.exec` through `call`, for caller registers outside the
bank: `toZMod p l` at the frontier `f`, its address in `rres` and the new frontier `f + |l| + 1` in
`rfr`; every register outside the bank other than `rres` and `rfr` is unchanged. -/
theorem call_exec {n w p : ℕ} [NeZero p] (h : 62 ≤ n) {rpa rla rp rbeta rhalf rfr rres : Fin n}
    (hrla : ∀ i, natBank h i ≠ rla) (hrp : ∀ i, natBank h i ≠ rp)
    (hrbeta : ∀ i, natBank h i ≠ rbeta) (hrhalf : ∀ i, natBank h i ≠ rhalf)
    (hrfr : ∀ i, natBank h i ≠ rfr) (hrres : ∀ i, natBank h i ≠ rres) (hrf : rres ≠ rfr)
    (hp : p < radix w) (x : Data n) {l : List ℤ} {f K : ℕ} (hbeta : x.regs rbeta = radix w)
    (hhalf : x.regs rhalf = w / 2) (hf : x.regs rfr = f) (hpp : x.regs rp = p)
    (hl : IntView w x.mem (x.regs rpa) l f) (hla : x.regs rla = l.length)
    (hK : IntListBound l K) (hfit : Fits w (f + alloc l.length K)) :
    ∃ y, ExecWithin w (call h rpa rla rp rbeta rhalf rfr rres) x y (time l.length K + 8) ∧
      y.regs rres = f ∧ ResListAt y.mem f (toZMod p l) (f + l.length + 1) ∧
      y.regs rfr = f + l.length + 1 ∧ (∀ q < f, y.mem q = x.mem q) ∧
      ∀ j, (∀ i, natBank h i ≠ j) → j ≠ rres → j ≠ rfr → y.regs j = x.regs j := by
  unfold call
  dsimp only
  wram_exec
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have e₁ : x₁.regs (natBank h frontier) = f := by subst hx₁; wram_simp [hf]
  have e₂ : x₁.regs (natBank h pa) = x.regs rpa := by subst hx₁; wram_simp
  have e₃ : x₁.regs (natBank h la) = l.length := by subst hx₁; wram_simp [hla]
  have e₄ : x₁.regs (natBank h pp) = p := by subst hx₁; wram_simp [hpp]
  have e₅ : x₁.regs (natBank h beta) = radix w := by subst hx₁; wram_simp [hbeta]
  have e₆ : x₁.regs (natBank h half) = w / 2 := by subst hx₁; wram_simp [hhalf]
  have ex : ∀ j, (∀ i, natBank h i ≠ j) → x₁.regs j = x.regs j := by
    intro j hj; subst hx₁; wram_simp
  wram_call (IntToRes.exec hp (x₁.comap (natBank h)) (l := l) (f := f) e₅ e₆ e₁ e₄
    (by show IntView w x₁.mem (x₁.regs (natBank h pa)) l f; rw [em₁, e₂]; exact hl) e₃ hK hfit)
    renamed (natBank_injective h) with y ⟨⟨hres, hlist, hfr, hmem, -, -, -, -, -⟩, hout⟩
  wram_exec [hres, hfr]
  refine ⟨by wram_simp, ?_, by wram_simp, fun q hq => ?_, fun j hj h1 h2 => ?_⟩
  · wram_simp
    rw [← hfr]
    exact hlist
  · wram_simp
    rw [hmem q hq, em₁]
  · wram_simp
    rw [hout j hj, ex j hj]

end IntToRes

/-! ### Lists of residue lists to the API layout -/

/-- Lowering the bound keeps an integer list above it. -/
theorem IntListAbove.anti {w : ℕ} {m : ℕ → ℕ} {q : ℕ} {l : List ℤ} {L L' f : ℕ}
    (h : IntListAbove w m q l L f) (hL : L' ≤ L) : IntListAbove w m q l L' f :=
  ⟨le_trans hL h.1, h.2.1, fun i hi => le_trans hL (h.2.2 i hi)⟩

/-- `OfRes.time` is monotone. -/
theorem OfRes.time_mono {L L' : ℕ} (h : L ≤ L') : OfRes.time L ≤ OfRes.time L' := by
  unfold OfRes.time
  omega

namespace OfResList

/-- Input: the list of residue lists (`ResListListAt`; preserved). -/
abbrev pa : Fin 23 := 13
/-- The frontier. -/
abbrev frontier : Fin 23 := 14
/-- Output: the address of the new list of lists. -/
abbrev res : Fin 23 := 15
/-- Constant one. -/
abbrev one : Fin 23 := 16
/-- The number of lists. -/
abbrev len : Fin 23 := 17
/-- The loop index `i`. -/
abbrev ii : Fin 23 := 18
/-- Address scratch. -/
abbrev addr : Fin 23 := 19
/-- The pointer to the residue list `L_i`. -/
abbrev q : Fin 23 := 20
/-- Its length. -/
abbrev ql : Fin 23 := 21
/-- The address of the converted list. -/
abbrev rr : Fin 23 := 22

/-- The bank of `OfRes`. -/
theorem h13 : 13 ≤ 23 := by norm_num

/-- A register of the program outside the bank of `OfRes`. -/
theorem nb (j : Fin 23) (hj : 13 ≤ j.val := by decide) : ∀ i, natBank h13 i ≠ j :=
  fun i => natBank_ne h13 hj i

/-- One list: `OfRes` at the frontier, and its address in the cell `f + 1 + i`. -/
def body : Code .standard 23 := ram[
  addr ← pa + ii; addr ← addr + one; q ← *addr; ql ← *q;
  ⟪OfRes.call h13 q ql frontier rr⟫;
  addr ← res + ii; addr ← addr + one; *addr ← rr;
  ii ← ii + one ]

/-- **A list of residue lists in the API layout**: the length and the pointer cells at the
frontier `f`, then the lists, one `OfRes` each. -/
def program : Code .standard 23 := ram[
  one ← #1; len ← *pa; res ← frontier; *res ← len; addr ← res + len; frontier ← addr + one;
  ii ← #0;
  while ii < len do [ ⟪body⟫ ] ]

/-- The instruction bound of one list of length at most `M`. -/
def stepTime (M : ℕ) : ℕ := OfRes.time M + 13

/-- The instruction bound for `N` lists of lengths at most `M`. -/
def time (N M : ℕ) : ℕ := N * (stepTime M + 2) + 9

/-- The cells allocated for `N` lists of lengths at most `M`. -/
def alloc (N M : ℕ) : ℕ := N * (4 * M + 2) + 1

/-- The loop invariant after `n` lists. -/
def Inv {p : ℕ} (w A N f E : ℕ) (M₀ : ℕ → ℕ) (Ls : List (List (ZMod p))) (n : ℕ)
    (y : Data 23) : Prop :=
  y.regs pa = A ∧ y.regs res = f ∧ y.regs one = 1 ∧ y.regs len = N ∧
    f + N + 1 ≤ y.regs frontier ∧ y.regs frontier ≤ f + N + 1 + n * E ∧
    (∀ a < f, y.mem a = M₀ a) ∧ y.mem f = N ∧
    ∀ (j : ℕ) (hj : j < Ls.length), j < n →
      IntListAbove w y.mem (y.mem (f + 1 + j)) (ofZMod Ls[j]) (f + N + 1) (y.regs frontier)

/-- **One list** keeps the invariant. -/
theorem body_step {w p : ℕ} [NeZero p] (hp : p < radix w) {Ls : List (List (ZMod p))}
    {A f M : ℕ} {M₀ : ℕ → ℕ} (hL : ResListListAt M₀ A Ls f) (hM : ∀ l ∈ Ls, l.length ≤ M)
    (hfit : Fits w (f + alloc Ls.length M)) (y : Data 23)
    (hy : Inv w A Ls.length f (4 * M + 1) M₀ Ls (y.regs ii) y) (hn : y.regs ii < Ls.length) :
    ∃ z, ExecWithin w body y z (stepTime M) ∧
      Inv w A Ls.length f (4 * M + 1) M₀ Ls (y.regs ii + 1) z ∧ z.regs ii = y.regs ii + 1 := by
  obtain ⟨hpa, hres, hone, hlen, hF₀, hFn, hM₀, hf, hdone⟩ := hy
  obtain ⟨n, hnv⟩ : ∃ n, y.regs ii = n := ⟨_, rfl⟩
  rw [hnv] at hn hFn hdone ⊢
  obtain ⟨F, hFe⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
  rw [hFe] at hF₀ hFn hdone
  set N := Ls.length with hN
  unfold alloc at hfit
  have hAf := hL.1
  have hw : 2 ≤ w := AxpyRes.two_le_of_lt_radix hp
  have h1 : Fits w 1 := fits_one (by omega)
  have hln : Ls[n].length ≤ M := hM _ (List.getElem_mem hn)
  have hent : ResListAt M₀ (M₀ (A + 1 + n)) Ls[n] f := hL.2.2 n hn
  obtain ⟨Q, hQ⟩ : ∃ Q, M₀ (A + 1 + n) = Q := ⟨_, rfl⟩
  rw [hQ] at hent
  have hQf := hent.1
  have hreadQ : y.mem (A + n + 1) = Q := by
    rw [hM₀ _ (by omega), show A + n + 1 = A + 1 + n by omega, hQ]
  have hreadL : y.mem Q = Ls[n].length := by rw [hM₀ _ (by omega), hent.2.1]
  have hview : ResView y.mem Q Ls[n] F := (hent.toView.mono_mem hM₀).mono (by omega)
  have hstep : (n + 1) * (4 * M + 1) = n * (4 * M + 1) + (4 * M + 1) := by ring
  have hnext : (n + 1) * (4 * M + 1) ≤ N * (4 * M + 1) := Nat.mul_le_mul_right _ hn
  have hfitF : Fits w (F + OfRes.alloc Ls[n].length) := hfit.of_le (by unfold OfRes.alloc; nlinarith)
  have hT := OfRes.time_mono hln
  unfold body stepTime
  wram_exec [hpa, hnv, hone, hreadQ, hreadL]
  refine WP.name fun y₁ hy₁ => ?_
  have k₁ : y₁.regs frontier = F ∧ y₁.regs ql = Ls[n].length ∧ y₁.regs q = Q ∧ y₁.mem = y.mem := by
    subst hy₁
    refine ⟨?_, ?_, ?_, ?_⟩ <;> wram_simp [hFe, hreadL]
  obtain ⟨k₁F, k₁ql, k₁q, k₁m⟩ := k₁
  wram_call (OfRes.call_exec h13 (nb _) (nb _) (nb _) (by decide) hp y₁ (l := Ls[n]) (f := F) k₁F
    (by rw [k₁q, k₁m]; exact hview) k₁ql hfitF)
    with y₂ ⟨h₂res, h₂list, h₂ab, h₂F, h₂m, h₂r⟩
  have k₂ : y₂.regs res = f ∧ y₂.regs ii = n ∧ y₂.regs one = 1 := by
    rw [h₂r res (nb _) (by decide) (by decide), h₂r ii (nb _) (by decide) (by decide),
      h₂r one (nb _) (by decide) (by decide)]
    subst hy₁
    wram_simp [hres, hnv, hone]
  obtain ⟨k₂res, k₂ii, k₂one⟩ := k₂
  wram_exec [h₂res, k₂res, k₂ii, k₂one]
  refine ⟨?_, by wram_simp⟩
  have g : ∀ j : Fin 23, j ≠ addr → j ≠ q → j ≠ ql → j ≠ rr → j ≠ frontier →
      (∀ i, natBank h13 i ≠ j) → y₂.regs j = y.regs j := by
    intro j h₁ h₂ h₃ h₄ h₅ h₆
    rw [h₂r j h₆ h₄ h₅]
    subst hy₁
    wram_simp
  unfold Inv
  wram_simp [g pa (by decide) (by decide) (by decide) (by decide) (by decide) (nb _),
    g len (by decide) (by decide) (by decide) (by decide) (by decide) (nb _), k₂res, k₂one,
    hpa, hlen, h₂F]
  simp only [Data.write_mem, Data.set_mem]
  have hal : OfRes.alloc Ls[n].length ≤ 4 * M + 1 := by unfold OfRes.alloc; omega
  have hm₂ : ∀ a < F, y₂.mem a = y.mem a := fun a ha => by rw [h₂m a ha, k₁m]
  refine ⟨by omega, by omega, fun a ha => ?_, ?_, fun j hj hjn => ?_⟩
  · rw [Function.update_of_ne (by omega), hm₂ a (by omega)]
    exact hM₀ a ha
  · rw [hm₂ f (by omega)]
    exact hf
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hjn with hjn | rfl
    · rw [Function.update_of_ne (by omega), hm₂ (f + 1 + j) (by omega)]
      exact (((hdone j hj hjn).mono_mem fun a ha => hm₂ a ha).mono (by omega)).update_of_lt
        (by omega)
    · rw [show f + 1 + j = f + j + 1 by omega, Function.update_self]
      exact (h₂ab.anti hF₀).update_of_lt (by omega)

/-- **A list of residue lists in the API layout.** For a list `Ls` of residue lists
(`ResListListAt`) at `pa` below the frontier `f`, all of length at most `M`, and `p < radix w`, the
program writes `Ls` in the API layout (`ZModListListAt`) at `f`, leaves `f` in `res` and advances
the frontier to at most `f + alloc |Ls| M = f + |Ls| (4 M + 2) + 1`, within `time |Ls| M`
instructions. Memory below `f` and `pa` are unchanged. -/
theorem exec {w p : ℕ} [NeZero p] (hp : p < radix w) (x : Data 23) {Ls : List (List (ZMod p))}
    {f M : ℕ} (hf : x.regs frontier = f) (hL : ResListListAt x.mem (x.regs pa) Ls f)
    (hM : ∀ l ∈ Ls, l.length ≤ M) (hfit : Fits w (f + alloc Ls.length M)) :
    ∃ y, ExecWithin w program x y (time Ls.length M) ∧
      y.regs res = f ∧ ZModListListAt w y.mem f Ls (y.regs frontier) ∧
      f + Ls.length + 1 ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc Ls.length M ∧
      (∀ q < f, y.mem q = x.mem q) ∧ y.regs pa = x.regs pa := by
  obtain ⟨A, hA⟩ : ∃ A, x.regs pa = A := ⟨_, rfl⟩
  rw [hA] at hL ⊢
  set N := Ls.length with hN
  have hfit' : Fits w (f + (N * (4 * M + 2) + 1)) := hfit
  have hw : 2 ≤ w := AxpyRes.two_le_of_lt_radix hp
  have h1 : Fits w 1 := fits_one (by omega)
  have hAf := hL.1
  have hlen : x.mem A = N := hL.2.1
  have hfN : Fits w (f + N + 1) := hfit'.of_le (by nlinarith)
  unfold program
  wram_exec [hA, hf, hlen]
  refine WP.name fun x₀ hx₀ => ?_
  have hI : Inv w A N f (4 * M + 1) x.mem Ls (x₀.regs ii) x₀ := by
    subst hx₀
    unfold Inv
    wram_simp [hA, hf, hlen]
    simp only [Data.write_mem, Data.set_mem]
    exact ⟨by omega, by omega, fun a ha => Function.update_of_ne (by omega) _ _,
      fun j hj h => h.elim⟩
  have hi₀ : x₀.regs ii = 0 := by subst hx₀; wram_simp
  obtain ⟨y, hy, hyI, -⟩ := ExecWithin.loop_count (index := ii) (limit := len) (N := N)
    (T := stepTime M) (body := body) (fun n y => Inv w A N f (4 * M + 1) x.mem Ls n y)
    (fun y hy => hy.2.2.2.1) (fun y hy hn => body_step hp hL hM hfit y hy hn) (by omega) hI
  rw [hi₀, Nat.sub_zero] at hy
  refine WP.of_execWithin hy ?_
  obtain ⟨hpa', hres', -, -, hF₀', hFn', hM', hf', hdone⟩ := hyI
  have hal : N * (4 * M + 2) = N * (4 * M + 1) + N := by ring
  refine ⟨by unfold time; omega, hres', ⟨by rw [List.length_map]; omega,
    by rw [hf', List.length_map], fun i hi => ?_⟩, by omega, by unfold alloc; omega, hM', hpa'⟩
  rw [List.length_map] at hi
  rw [List.getElem_map]
  exact (hdone i hi hi).2.1

/-- `OfResList.exec` on renamed registers. -/
theorem exec_rename {r w p : ℕ} [NeZero p] (g : Fin 23 → Fin r) (hg : g.Injective)
    (hp : p < radix w) (x : Data r) {Ls : List (List (ZMod p))} {f M : ℕ}
    (hf : x.regs (g frontier) = f) (hL : ResListListAt x.mem (x.regs (g pa)) Ls f)
    (hM : ∀ l ∈ Ls, l.length ≤ M) (hfit : Fits w (f + alloc Ls.length M)) :
    ∃ y, ExecWithin w (program.rename g) x y (time Ls.length M) ∧
      y.regs (g res) = f ∧ ZModListListAt w y.mem f Ls (y.regs (g frontier)) ∧
      f + Ls.length + 1 ≤ y.regs (g frontier) ∧ y.regs (g frontier) ≤ f + alloc Ls.length M ∧
      (∀ q < f, y.mem q = x.mem q) ∧ y.regs (g pa) = x.regs (g pa) ∧
      ∀ j, (∀ i, g i ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hp (x.comap g) hf hL hM hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, hframe⟩

/-- Call `OfResList.program` in the bank `0, …, 22` of a file of `n ≥ 23` registers: copy the
arguments from `rpa`, `rfr`, run, copy the result to `rres` and the new frontier to `rfr`. -/
def call {n : ℕ} (h : 23 ≤ n) (rpa rfr rres : Fin n) : Code .standard n :=
  let g := natBank h
  let bpa := g pa; let bfr := g frontier; let bres := g res
  ram[ bpa ← rpa; bfr ← rfr; ⟪program.rename g⟫; rres ← bres; rfr ← bfr ]

/-- **Calling the conversion.** `OfResList.exec` through `call`, for caller registers outside the
bank: the API layout of `Ls` at the frontier `f`, its address in `rres` and the new frontier in
`rfr`; every register outside the bank other than `rres` and `rfr` is unchanged. -/
theorem call_exec {n w p : ℕ} [NeZero p] (h : 23 ≤ n) {rpa rfr rres : Fin n}
    (hrfr : ∀ i, natBank h i ≠ rfr) (hrres : ∀ i, natBank h i ≠ rres) (hrf : rres ≠ rfr)
    (hp : p < radix w) (x : Data n) {Ls : List (List (ZMod p))} {f M : ℕ} (hf : x.regs rfr = f)
    (hL : ResListListAt x.mem (x.regs rpa) Ls f) (hM : ∀ l ∈ Ls, l.length ≤ M)
    (hfit : Fits w (f + alloc Ls.length M)) :
    ∃ y, ExecWithin w (call h rpa rfr rres) x y (time Ls.length M + 4) ∧
      y.regs rres = f ∧ ZModListListAt w y.mem f Ls (y.regs rfr) ∧
      f + Ls.length + 1 ≤ y.regs rfr ∧ y.regs rfr ≤ f + alloc Ls.length M ∧
      (∀ q < f, y.mem q = x.mem q) ∧
      ∀ j, (∀ i, natBank h i ≠ j) → j ≠ rres → j ≠ rfr → y.regs j = x.regs j := by
  unfold call
  dsimp only
  wram_exec
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have e₁ : x₁.regs (natBank h frontier) = f := by subst hx₁; wram_simp [hf]
  have e₂ : x₁.regs (natBank h pa) = x.regs rpa := by subst hx₁; wram_simp
  have ex : ∀ j, (∀ i, natBank h i ≠ j) → x₁.regs j = x.regs j := by
    intro j hj; subst hx₁; wram_simp
  wram_call (OfResList.exec hp (x₁.comap (natBank h)) (Ls := Ls) (f := f) e₁
    (by show ResListListAt x₁.mem (x₁.regs (natBank h pa)) Ls f; rw [em₁, e₂]; exact hL) hM hfit)
    renamed (natBank_injective h) with y ⟨⟨hres, hlist, hlo, hhi, hmem, -⟩, hout⟩
  wram_exec [hres]
  refine ⟨by wram_simp, ?_, ?_, ?_, fun q hq => ?_, fun j hj h1 h2 => ?_⟩
  · wram_simp
    exact hlist
  · wram_simp
    exact hlo
  · wram_simp
    exact hhi
  · wram_simp
    rw [hmem q hq, em₁]
  · wram_simp
    rw [hout j hj, ex j hj]

end OfResList

end ShortestVectorLIP.WordRAM
