import ShortestVectorLIP.WordRAM.OracleContracts
import ShortestVectorLIP.Factoring.PolyList

/-!
# Polynomial tools of [LLL82, §3] on the word RAM, I: residue lists and the linear operation

The factoring algorithm (3.5) of Lenstra–Lenstra–Lovász [LLL82] computes with polynomials over
`𝔽ₚ = ZMod p` (Berlekamp's algorithm, the Hensel lift) and over `ℤ`. Their Level-F functions are
the list functions of `Factoring/PolyList.lean`. This file starts their word-RAM implementation:
the layouts of lists over `ZMod p`, and the one linear operation from which every linear list
operation over `ZMod p` is obtained.

## Layouts

* `ZModListAt w m q l f`: the API layout of `l : List (ZMod p)`, on top of `IntListAt`
  (`WordRAM/OracleContracts.lean`): the integer list `ofZMod l` of the representatives in
  `[0, p)`.
* `ResListAt m q l f`: the working layout: the cell `q` holds the length and the cell `q + 1 + i`
  the representative `(l.getD i 0).val`, one word each, all below `f`. With `p < radix w` every
  representative, and every product of two representatives, fits a word, so the arithmetic of
  `𝔽ₚ` is done with single instructions (`x * y % p`). This is the single-word shortcut allowed
  for small `p`; the hypothesis `p < radix w` is carried by every program that uses it. It holds
  as soon as `4 p² < 2^w` (`lt_radix_of_fits`).

## The linear operation

`axpyL a c b k = add a (shift k (smul c b))`, i.e. `a + c X^k b`. Its entries are
`a_i + c b_{i − k}` (`getD_axpyL`) and its length is `max |a| (k + |b|)` (`length_axpyL`). It gives
`add`, `sub`, `neg`, `smul` and `shift` (`axpyL_nil_one`, `sub_eq_axpyL`, …), the steps of long
division and of Gaussian elimination.

`AxpyRes.program` computes `axpyL a c b k` for residue lists `a`, `b` (`ResListAt`), a residue `c`
and a shift `k` in registers, writing the result at the frontier. The loop body is branch-free:
an entry outside a list is read as anything and multiplied by the indicator `0` of its absence
(`1 − (1 − (ℓ − i))` is `1` for `i < ℓ` and `0` otherwise, with truncated subtraction).
Its cost is `AxpyRes.time L = 29 L + 13` instructions and `L + 1` cells for the output length `L`.

## References

* [LLL82] A. K. Lenstra, H. W. Lenstra, Jr., L. Lovász, *Factoring polynomials with rational
  coefficients*, Math. Ann. 261 (1982), 515–534.
-/

namespace ShortestVectorLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword ShortestVectorLIP.Factoring Polynomial

/-! ### Level-F facts about the list operations -/

namespace PolyW

section Semiring

variable {R : Type*} [Semiring R]

/-- Entries of a sum of lists. -/
theorem getD_add (a b : List R) (i : ℕ) : (add a b).getD i 0 = a.getD i 0 + b.getD i 0 := by
  rw [← coeff_toPoly, toPoly_add, coeff_add, coeff_toPoly, coeff_toPoly]

/-- Entries of a scalar multiple of a list. -/
theorem getD_smul (c : R) (l : List R) (i : ℕ) : (smul c l).getD i 0 = c * l.getD i 0 := by
  rw [← coeff_toPoly, toPoly_smul, coeff_C_mul, coeff_toPoly]

/-- Entries of a shifted list. -/
theorem getD_shift (k : ℕ) (l : List R) (i : ℕ) :
    (shift k l).getD i 0 = if k ≤ i then l.getD (i - k) 0 else 0 := by
  rw [← coeff_toPoly, toPoly_shift, coeff_X_pow_mul', coeff_toPoly]

/-- The linear operation `a + c X^k b` on coefficient lists. -/
def axpyL (a : List R) (c : R) (b : List R) (k : ℕ) : List R := add a (shift k (smul c b))

/-- Entries of `axpyL a c b k`: `a_i + c b_{i − k}`. -/
theorem getD_axpyL (a : List R) (c : R) (b : List R) (k i : ℕ) :
    (axpyL a c b k).getD i 0 = a.getD i 0 + if k ≤ i then c * b.getD (i - k) 0 else 0 := by
  rw [axpyL, getD_add, getD_shift]
  split_ifs
  · rw [getD_smul]
  · rfl

/-- The length of `axpyL a c b k`: `max |a| (k + |b|)`. -/
theorem length_axpyL (a : List R) (c : R) (b : List R) (k : ℕ) :
    (axpyL a c b k).length = max a.length (k + b.length) := by
  rw [axpyL, length_add, length_shift, length_smul]

/-- Entries of a prefix. -/
theorem getD_take {α : Type*} (l : List α) (n i : ℕ) (d : α) :
    (l.take n).getD i d = if i < n then l.getD i d else d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take]
  split_ifs <;> rfl

/-- Two lists of the same length with the same entries are equal. -/
theorem list_ext_getD {a b : List R} (hlen : a.length = b.length)
    (h : ∀ i < a.length, a.getD i 0 = b.getD i 0) : a = b := by
  apply List.ext_getElem hlen
  intro i hi hi'
  have := h i hi
  rwa [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hi'] at this

/-- `add a b = axpyL a 1 b 0`. -/
theorem add_eq_axpyL (a b : List R) : add a b = axpyL a 1 b 0 := by
  apply list_ext_getD
  · rw [length_add, length_axpyL, zero_add]
  · intro i _
    rw [getD_add, getD_axpyL, ite_eq_left (Nat.zero_le i), one_mul, Nat.sub_zero]

/-- `smul c b = axpyL [] c b 0`. -/
theorem smul_eq_axpyL (c : R) (b : List R) : smul c b = axpyL [] c b 0 := by
  apply list_ext_getD
  · rw [length_smul, length_axpyL]
    simp
  · intro i _
    rw [getD_smul, getD_axpyL, ite_eq_left (Nat.zero_le i), Nat.sub_zero]
    simp

/-- `shift k b = axpyL [] 1 b k`. -/
theorem shift_eq_axpyL (k : ℕ) (b : List R) : shift k b = axpyL [] 1 b k := by
  apply list_ext_getD
  · rw [length_shift, length_axpyL]
    simp
  · intro i _
    rw [getD_shift, getD_axpyL]
    split_ifs <;> simp

end Semiring

section Ring

variable {R : Type*} [Ring R]

/-- Entries of a negated list. -/
theorem getD_neg (l : List R) (i : ℕ) : (neg l).getD i 0 = -l.getD i 0 := by
  rw [← coeff_toPoly, toPoly_neg, coeff_neg, coeff_toPoly]

/-- `sub a b = axpyL a (-1) b 0`. -/
theorem sub_eq_axpyL (a b : List R) : sub a b = axpyL a (-1) b 0 := by
  apply list_ext_getD
  · rw [length_sub, length_axpyL, zero_add]
  · intro i _
    rw [sub, getD_add, getD_neg, getD_axpyL, ite_eq_left (Nat.zero_le i), Nat.sub_zero]
    simp

/-- `neg b = axpyL [] (-1) b 0`. -/
theorem neg_eq_axpyL (b : List R) : neg b = axpyL [] (-1) b 0 := by
  apply list_ext_getD
  · rw [length_neg, length_axpyL]
    simp
  · intro i _
    rw [getD_neg, getD_axpyL, ite_eq_left (Nat.zero_le i), Nat.sub_zero]
    simp

/-- `sub a (shift k (smul c b)) = axpyL a (-c) b k`: the update of long division. -/
theorem sub_shift_smul_eq_axpyL (a : List R) (c : R) (b : List R) (k : ℕ) :
    sub a (shift k (smul c b)) = axpyL a (-c) b k := by
  apply list_ext_getD
  · rw [length_sub, length_axpyL, length_shift, length_smul]
  · intro i _
    rw [sub, getD_add, getD_neg, getD_shift, getD_axpyL]
    split_ifs
    · rw [getD_smul, neg_mul]
    · simp

end Ring

section Trim

variable {R : Type*} [Semiring R] [DecidableEq R]

/-- Trimming a list with one more entry. -/
theorem trim_append_singleton (l : List R) (x : R) :
    trim (l ++ [x]) = if x = 0 then trim l else l ++ [x] := by
  induction l with
  | nil =>
    rw [List.nil_append, trim_cons, trim_nil, trimCons]
    by_cases hx : x = 0
    · rw [ite_eq_left ⟨rfl, hx⟩, ite_eq_left hx]
    · rw [ite_eq_right (fun h => hx h.2), ite_eq_right hx]
  | cons a l ih =>
    rw [List.cons_append, trim_cons, ih]
    split_ifs with hx
    · rfl
    · rw [trimCons, ite_eq_right (fun h => by simp at h)]

/-- The trimmed length of a prefix with one more entry. -/
theorem length_trim_take_succ (l : List R) {i : ℕ} (hi : i < l.length) :
    (trim (l.take (i + 1))).length =
      if l.getD i 0 = 0 then (trim (l.take i)).length else i + 1 := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, trim_append_singleton,
    List.getD_eq_getElem _ _ hi]
  split_ifs
  · rfl
  · rw [List.length_append, List.length_take, List.length_singleton]
    omega

/-- The trimmed list is a prefix. -/
theorem trim_eq_take (l : List R) : trim l = l.take (trim l).length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [trim_cons, trimCons]
    split_ifs
    · rfl
    · rw [List.length_cons, List.take_succ_cons, ← ih]

/-- The trimmed length is at most the length. -/
theorem length_trim_le' (l : List R) : (trim l).length ≤ l.length := length_trim_le l

/-- The leading coefficient is the entry before the trimmed length. -/
theorem lead_eq_getD (l : List R) :
    lead l = if (trim l).length = 0 then 0 else l.getD ((trim l).length - 1) 0 := by
  obtain ⟨n, hn⟩ : ∃ n, (trim l).length = n := ⟨_, rfl⟩
  have hT : trim l = l.take n := hn ▸ trim_eq_take l
  have hle : n ≤ l.length := hn ▸ length_trim_le l
  rw [lead, hn, hT, List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, List.length_take,
    min_eq_left hle, List.getElem?_take, List.getD_eq_getElem?_getD]
  split_ifs with h1 h2 <;> first | omega | rfl

end Trim

end PolyW

/-! ### Lists of residues in memory -/

/-- A list of residues modulo `p` at `q`, one word per entry: the cell `q` holds the length and
the cell `q + 1 + i` the representative `(l.getD i 0).val ∈ [0, p)`, all below `f`. -/
def ResListAt {p : ℕ} (m : ℕ → ℕ) (q : ℕ) (l : List (ZMod p)) (f : ℕ) : Prop :=
  q + l.length < f ∧ m q = l.length ∧ ∀ i < l.length, m (q + 1 + i) = (l.getD i 0).val

/-- A view of a residue list at `q`: the cell `q + 1 + i` holds the representative of the entry
`i`, all below `f`; the length is not read from memory but kept in a register by the programs, so
that a prefix `l.take n` of a residue list is a view (`ResListAt.take`). -/
def ResView {p : ℕ} (m : ℕ → ℕ) (q : ℕ) (l : List (ZMod p)) (f : ℕ) : Prop :=
  q + l.length < f ∧ ∀ i < l.length, m (q + 1 + i) = (l.getD i 0).val

/-- A list of residue lists at `q`: the cell `q` holds the length and the cell `q + 1 + i` a
pointer to the residue list `L[i]` (`ResListAt`), all below `f`. -/
def ResListListAt {p : ℕ} (m : ℕ → ℕ) (q : ℕ) (L : List (List (ZMod p))) (f : ℕ) : Prop :=
  q + L.length < f ∧ m q = L.length ∧
    ∀ (i : ℕ) (hi : i < L.length), ResListAt m (m (q + 1 + i)) L[i] f

/-- The API layout of a list over `ZMod p`: the integer list `ofZMod l` of its representatives in
`[0, p)` (`IntListAt`). -/
def ZModListAt {p : ℕ} (w : ℕ) (m : ℕ → ℕ) (q : ℕ) (l : List (ZMod p)) (f : ℕ) : Prop :=
  IntListAt w m q (ofZMod l) f

/-- The API layout of a list of lists over `ZMod p` (`IntListListAt` of the representatives). -/
def ZModListListAt {p : ℕ} (w : ℕ) (m : ℕ → ℕ) (q : ℕ) (L : List (List (ZMod p))) (f : ℕ) :
    Prop :=
  IntListListAt w m q (L.map ofZMod) f

section ResFrame

variable {p : ℕ} {m m' : ℕ → ℕ} {q f : ℕ} {l : List (ZMod p)}

/-- **Frame.** A residue list below `f` stays valid when memory below `f` is unchanged. -/
theorem ResListAt.mono_mem (h : ResListAt m q l f) (hm : ∀ a < f, m' a = m a) :
    ResListAt m' q l f :=
  ⟨h.1, by rw [hm q (by have := h.1; omega), h.2.1], fun i hi => by
    rw [hm (q + 1 + i) (by have := h.1; omega), h.2.2 i hi]⟩

/-- Raising the bound keeps a residue list valid. -/
theorem ResListAt.mono {f' : ℕ} (h : ResListAt m q l f) (hf : f ≤ f') : ResListAt m q l f' :=
  ⟨by have := h.1; omega, h.2.1, h.2.2⟩

/-- The cells of a residue list lie below `f`. -/
theorem ResListAt.lt (h : ResListAt m q l f) : q + l.length < f := h.1

/-- **Frame.** A residue view below `f` stays valid when memory below `f` is unchanged. -/
theorem ResView.mono_mem (h : ResView m q l f) (hm : ∀ a < f, m' a = m a) :
    ResView m' q l f :=
  ⟨h.1, fun i hi => by rw [hm (q + 1 + i) (by have := h.1; omega), h.2 i hi]⟩

/-- Raising the bound keeps a residue view valid. -/
theorem ResView.mono {f' : ℕ} (h : ResView m q l f) (hf : f ≤ f') : ResView m q l f' :=
  ⟨by have := h.1; omega, h.2⟩

/-- A residue list is a view of itself. -/
theorem ResListAt.toView (h : ResListAt m q l f) : ResView m q l f := ⟨h.1, h.2.2⟩

/-- A prefix of a residue list is a view. -/
theorem ResListAt.take (h : ResListAt m q l f) (n : ℕ) : ResView m q (l.take n) f := by
  refine ⟨by rw [List.length_take]; have := h.1; omega, fun i hi => ?_⟩
  rw [List.length_take] at hi
  rw [h.2.2 i (by omega), PolyW.getD_take, ite_eq_left (by omega)]

/-- **Frame.** A list of residue lists below `f` stays valid when memory below `f` is
unchanged. -/
theorem ResListListAt.mono_mem {L : List (List (ZMod p))} (h : ResListListAt m q L f)
    (hm : ∀ a < f, m' a = m a) : ResListListAt m' q L f := by
  obtain ⟨hq, hlen, hL⟩ := h
  refine ⟨hq, by rw [hm q (by omega), hlen], fun i hi => ?_⟩
  rw [hm (q + 1 + i) (by omega)]
  exact (hL i hi).mono_mem hm

/-- Raising the bound keeps a list of residue lists valid. -/
theorem ResListListAt.mono {L : List (List (ZMod p))} {f' : ℕ} (h : ResListListAt m q L f)
    (hf : f ≤ f') : ResListListAt m q L f' :=
  ⟨by have := h.1; omega, h.2.1, fun i hi => (h.2.2 i hi).mono hf⟩

/-- **Frame.** The API layout below `f` stays valid when memory below `f` is unchanged. -/
theorem ZModListAt.mono_mem {w : ℕ} (h : ZModListAt w m q l f) (hm : ∀ a < f, m' a = m a) :
    ZModListAt w m' q l f :=
  IntListAt.mono_mem h hm

/-- **Frame.** The API layout of a list of lists below `f` stays valid when memory below `f` is
unchanged. -/
theorem ZModListListAt.mono_mem {w : ℕ} {L : List (List (ZMod p))} (h : ZModListListAt w m q L f)
    (hm : ∀ a < f, m' a = m a) : ZModListListAt w m' q L f :=
  IntListListAt.mono_mem h hm

end ResFrame

/-! ### Residue arithmetic in a word -/

section ResArith

/-- A residue modulo `p < radix w` fits a word. -/
theorem fits_of_lt_radix {w v p : ℕ} (hp : p < radix w) (hv : v < p) : Fits w v := by
  have h1 := radix_sq_le w
  unfold Fits
  nlinarith

/-- For `x < p`, `y < p` and `p < radix w`, the word `x + y z` fits for `z < p`. -/
theorem fits_add_mul_of_lt_radix {w x y z p : ℕ} (hp : p < radix w) (hx : x < p) (hy : y < p)
    (hz : z < p) : Fits w (x + y * z) := by
  have h1 := radix_sq_le w
  have hyz : y * z ≤ (p - 1) * (p - 1) := Nat.mul_le_mul (by omega) (by omega)
  have h2 : x + (p - 1) * (p - 1) < p * p := by
    rcases Nat.eq_zero_or_pos p with h | h
    · omega
    · obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      nlinarith
  unfold Fits
  have : p * p ≤ radix w ^ 2 := by nlinarith
  omega

/-- For `x < p`, `y < p` and `p < radix w`, the product `x y` fits a word. -/
theorem fits_mul_of_lt_radix {w x y p : ℕ} (hp : p < radix w) (hx : x < p) (hy : y < p) :
    Fits w (x * y) :=
  (fits_add_mul_of_lt_radix hp (Nat.zero_lt_of_lt hx) hx hy).of_le (by omega)

/-- `4 p² < 2^w` gives `p < radix w`. -/
theorem lt_radix_of_fits {w p : ℕ} (h : Fits w (4 * p * p)) : p < radix w := by
  unfold Fits at h
  unfold radix
  by_contra hcon
  push Not at hcon
  have h1 : 2 ^ (w / 2) * 2 ^ (w / 2) ≤ p * p := Nat.mul_le_mul hcon hcon
  have h2 : 2 ^ w ≤ 4 * (2 ^ (w / 2) * 2 ^ (w / 2)) := by
    rw [← pow_add, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  nlinarith

/-- The representative of `x + c y` in `ZMod p`. -/
theorem val_add_mul {p : ℕ} [NeZero p] (x c y : ZMod p) :
    (x + c * y).val = (x.val + c.val * y.val) % p := by
  rw [ZMod.val_add, ZMod.val_mul, Nat.add_mod_mod]

end ResArith

/-! ### The linear operation on residue lists -/

namespace AxpyRes

/-- Input: the list `a` (a view; preserved). -/
abbrev pa : Fin 18 := 0
/-- Input: the list `b` (a view; preserved). -/
abbrev pb : Fin 18 := 1
/-- Input: the representative of the scalar `c` (preserved). -/
abbrev cc : Fin 18 := 2
/-- Input: the shift `k` (preserved). -/
abbrev kk : Fin 18 := 3
/-- Input: the modulus `p` (preserved). -/
abbrev pp : Fin 18 := 4
/-- The frontier. -/
abbrev frontier : Fin 18 := 5
/-- Output: the address of the new list. -/
abbrev res : Fin 18 := 6
/-- Constant one. -/
abbrev one : Fin 18 := 7
/-- Input: the length of `a` (preserved). -/
abbrev la : Fin 18 := 8
/-- Input: the length of `b` (preserved). -/
abbrev lb : Fin 18 := 9
/-- The length of the result. -/
abbrev len : Fin 18 := 10
/-- The loop index `i`. -/
abbrev ii : Fin 18 := 11
/-- The index `i − k` into `b`. -/
abbrev jj : Fin 18 := 12
/-- Scratch: indicators. -/
abbrev s : Fin 18 := 13
/-- Scratch: indicators. -/
abbrev t : Fin 18 := 14
/-- The entry of `a`. -/
abbrev u : Fin 18 := 15
/-- The entry of `b`, then of the result. -/
abbrev v : Fin 18 := 16
/-- Address scratch. -/
abbrev addr : Fin 18 := 17

/-- One entry: `(a_i + c b_{i − k}) mod p`, branch-free. -/
def body : Code .standard 18 := ram[
  addr ← pa + ii; addr ← addr + one; u ← *addr;
  s ← la - ii; s ← one - s; s ← one - s; u ← u * s;
  jj ← ii - kk; addr ← pb + jj; addr ← addr + one; v ← *addr;
  s ← kk - ii; s ← one - s;
  t ← lb - jj; t ← one - t; t ← one - t; s ← s * t; v ← v * s;
  v ← cc * v; v ← u + v; v ← v % pp;
  addr ← res + ii; addr ← addr + one; *addr ← v;
  ii ← ii + one ]

/-- **The linear operation** `a + c X^k b` on residue lists, written at the frontier. -/
def program : Code .standard 18 := ram[
  one ← #1;
  s ← kk + lb; s ← s - la; len ← la + s;
  res ← frontier; *res ← len; s ← res + len; frontier ← s + one;
  ii ← #0;
  while ii < len do [ ⟪body⟫ ] ]

/-- The instruction bound for the output length `L`. -/
def time (L : ℕ) : ℕ := 29 * L + 13

/-- The loop invariant after `n` entries. -/
def Inv {p : ℕ} (A B C K P f L : ℕ) (M₀ : ℕ → ℕ) (la' lb' : ℕ) (r : List (ZMod p)) (n : ℕ)
    (y : Data 18) : Prop :=
  y.regs pa = A ∧ y.regs pb = B ∧ y.regs cc = C ∧ y.regs kk = K ∧ y.regs pp = P ∧
    y.regs one = 1 ∧ y.regs la = la' ∧ y.regs lb = lb' ∧ y.regs len = L ∧ y.regs res = f ∧
    y.regs frontier = f + L + 1 ∧
    (∀ q, (q < f + 1 ∨ f + 1 + n ≤ q) → y.mem q = M₀ q) ∧
    ∀ j < n, y.mem (f + 1 + j) = (r.getD j 0).val

/-- The value written for entry `n`. -/
theorem entry_val {p : ℕ} [NeZero p] {a b : List (ZMod p)} {c : ZMod p} {k n : ℕ} {ua vb : ℕ}
    (hua : ua * (1 - (1 - (a.length - n))) = (a.getD n 0).val)
    (hvb : vb * ((1 - (k - n)) * (1 - (1 - (b.length - (n - k))))) =
      if k ≤ n then (b.getD (n - k) 0).val else 0) :
    (ua * (1 - (1 - (a.length - n))) +
        c.val * (vb * ((1 - (k - n)) * (1 - (1 - (b.length - (n - k))))))) % p =
      ((PolyW.axpyL a c b k).getD n 0).val := by
  rw [hua, hvb, PolyW.getD_axpyL]
  split_ifs with h
  · rw [val_add_mul]
  · rw [mul_zero, add_zero, add_zero, Nat.mod_eq_of_lt (ZMod.val_lt _)]

/-- Reading an entry of `a`, multiplied by the indicator of `n < |a|`. -/
theorem read_a {p : ℕ} [NeZero p] {m : ℕ → ℕ} {A f : ℕ} {a : List (ZMod p)}
    (ha : ResView m A a f) (n : ℕ) :
    m (A + n + 1) * (1 - (1 - (a.length - n))) = (a.getD n 0).val := by
  by_cases hn : n < a.length
  · rw [show 1 - (1 - (a.length - n)) = 1 by omega, mul_one, show A + n + 1 = A + 1 + n by omega,
      ha.2 n hn]
  · rw [show 1 - (1 - (a.length - n)) = 0 by omega, mul_zero, List.getD_eq_default _ _ (by omega)]
    simp

/-- Reading an entry of `b` at `n − k`, multiplied by the indicator of `k ≤ n < k + |b|`. -/
theorem read_b {p : ℕ} [NeZero p] {m : ℕ → ℕ} {B f k : ℕ} {b : List (ZMod p)}
    (hb : ResView m B b f) (n : ℕ) :
    m (B + (n - k) + 1) * ((1 - (k - n)) * (1 - (1 - (b.length - (n - k))))) =
      if k ≤ n then (b.getD (n - k) 0).val else 0 := by
  by_cases hk : k ≤ n
  · rw [ite_eq_left hk, show 1 - (k - n) = 1 by omega, one_mul]
    by_cases hn : n - k < b.length
    · rw [show 1 - (1 - (b.length - (n - k))) = 1 by omega, mul_one,
        show B + (n - k) + 1 = B + 1 + (n - k) by omega, hb.2 _ hn]
    · rw [show 1 - (1 - (b.length - (n - k))) = 0 by omega, mul_zero,
        List.getD_eq_default _ _ (by omega)]
      simp
  · rw [ite_eq_right hk, show 1 - (k - n) = 0 by omega, zero_mul, mul_zero]

/-- A word-RAM width `w` with `p < radix w` for some `p ≥ 1` is at least `2`. -/
theorem two_le_of_lt_radix {w p : ℕ} [NeZero p] (hp : p < radix w) : 2 ≤ w := by
  by_contra h
  rw [radix_eq_one_of_lt_two (by omega)] at hp
  have := NeZero.pos p
  omega

/-- **One entry** keeps the invariant. -/
theorem body_step {w p : ℕ} [NeZero p] (hp : p < radix w) {a b : List (ZMod p)} {c : ZMod p}
    {k A B f : ℕ} {M₀ : ℕ → ℕ} (ha : ResView M₀ A a f) (hb : ResView M₀ B b f)
    (hfit : Fits w (f + (PolyW.axpyL a c b k).length + 1)) (y : Data 18)
    (hy : Inv A B c.val k p f (PolyW.axpyL a c b k).length M₀ a.length b.length
      (PolyW.axpyL a c b k) (y.regs ii) y)
    (hn : y.regs ii < (PolyW.axpyL a c b k).length) :
    ∃ z, ExecWithin w body y z 27 ∧
      Inv A B c.val k p f (PolyW.axpyL a c b k).length M₀ a.length b.length
        (PolyW.axpyL a c b k) (y.regs ii + 1) z ∧ z.regs ii = y.regs ii + 1 := by
  obtain ⟨hpa, hpb, hcc, hkk, hpp, hone, hla, hlb, hlen, hres, hfr, hM, hdone⟩ := hy
  obtain ⟨n, hnv⟩ : ∃ n, y.regs ii = n := ⟨_, rfl⟩
  rw [hnv] at hn hM hdone ⊢
  set L := (PolyW.axpyL a c b k).length with hL
  have hLv : L = max a.length (k + b.length) := PolyW.length_axpyL a c b k
  have hAf := ha.1
  have hBf := hb.1
  have hw : 2 ≤ w := two_le_of_lt_radix hp
  have h1 : Fits w 1 := fits_one (by omega)
  have hpv : 0 < p := NeZero.pos p
  have hcv : c.val < p := ZMod.val_lt c
  -- the reads
  have hua : y.mem (A + n + 1) * (1 - (1 - (a.length - n))) = (a.getD n 0).val := by
    by_cases hna : n < a.length
    · rw [hM _ (Or.inl (by omega))]
      exact read_a ha n
    · rw [show 1 - (1 - (a.length - n)) = 0 by omega, mul_zero,
        List.getD_eq_default _ _ (by omega)]
      simp
  have hvb : y.mem (B + (n - k) + 1) * ((1 - (k - n)) * (1 - (1 - (b.length - (n - k))))) =
      if k ≤ n then (b.getD (n - k) 0).val else 0 := by
    by_cases hnb : k ≤ n ∧ n - k < b.length
    · rw [hM _ (Or.inl (by omega))]
      exact read_b hb n
    · have : (1 - (k - n)) * (1 - (1 - (b.length - (n - k)))) = 0 := by
        rcases Nat.lt_or_ge n k with h | h
        · rw [show 1 - (k - n) = 0 by omega, zero_mul]
        · rw [show 1 - (1 - (b.length - (n - k))) = 0 by omega, mul_zero]
      rw [this, mul_zero]
      split_ifs with hk
      · rw [List.getD_eq_default _ _ (by omega)]
        simp
      · rfl
  have hval := entry_val (c := c) hua hvb
  have hfu : Fits w ((a.getD n 0).val) := fits_of_lt_radix hp (ZMod.val_lt _)
  have hfv : Fits w (if k ≤ n then (b.getD (n - k) 0).val else 0) := by
    split_ifs
    · exact fits_of_lt_radix hp (ZMod.val_lt _)
    · exact fits_zero w
  have hvlt : (if k ≤ n then (b.getD (n - k) 0).val else 0) < p := by
    split_ifs
    · exact ZMod.val_lt _
    · exact hpv
  have hfcv : Fits w (c.val * if k ≤ n then (b.getD (n - k) 0).val else 0) := by
    have := fits_add_mul_of_lt_radix hp hpv hcv hvlt
    exact this.of_le (by omega)
  have hfsum : Fits w ((a.getD n 0).val + c.val * if k ≤ n then (b.getD (n - k) 0).val else 0) :=
    fits_add_mul_of_lt_radix hp (ZMod.val_lt _) hcv hvlt
  have hfind : Fits w ((1 - (k - n)) * (1 - (1 - (b.length - (n - k))))) :=
    h1.of_le (by
      have := Nat.mul_le_mul (show 1 - (k - n) ≤ 1 by omega)
        (show 1 - (1 - (b.length - (n - k))) ≤ 1 by omega)
      simpa using this)
  have hfmod : Fits w
      (((a.getD n 0).val + c.val * if k ≤ n then (b.getD (n - k) 0).val else 0) % p) :=
    fits_of_lt_radix hp (Nat.mod_lt _ hpv)
  have hval' : ((a.getD n 0).val + c.val * if k ≤ n then (b.getD (n - k) 0).val else 0) % p =
      ((PolyW.axpyL a c b k).getD n 0).val := by
    rw [← hval, hua, hvb]
  unfold body
  wram_exec [hpa, hpb, hcc, hkk, hpp, hone, hla, hlb, hres, hnv, hua, hvb]
  refine ⟨?_, by wram_simp⟩
  unfold Inv
  wram_simp [hpa, hpb, hcc, hkk, hpp, hone, hla, hlb, hlen, hres, hfr]
  simp only [Data.write_mem, Data.set_mem]
  refine ⟨fun q hq => ?_, fun j hj => ?_⟩
  · rw [Function.update_of_ne (by omega)]
    exact hM q (by omega)
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
    · rw [Function.update_of_ne (by omega)]
      exact hdone j hj
    · rw [show f + 1 + j = f + j + 1 by omega, Function.update_self, hval']

/-- **The linear operation on residue lists.** For views of residue lists `a` at `pa` and `b` at
`pb` below the frontier `f`, with their lengths in `la` and `lb`, the representative of `c` in
`cc`, the shift `k` in `kk` and the modulus `p < radix w` in `pp`, the program writes
`axpyL a c b k = a + c X^k b` at `f`, leaves `f` in `res` and sets the frontier to `f + L + 1` for
the output length `L = max |a| (k + |b|)`, within `time L = 29 L + 13` instructions. Memory below
`f` and the input registers are unchanged. -/
theorem exec {w p : ℕ} [NeZero p] (hp : p < radix w) (x : Data 18) {a b : List (ZMod p)}
    {c : ZMod p} {k f : ℕ} (hf : x.regs frontier = f) (hpp : x.regs pp = p)
    (hc : x.regs cc = c.val) (hk : x.regs kk = k) (ha : ResView x.mem (x.regs pa) a f)
    (hla : x.regs la = a.length) (hb : ResView x.mem (x.regs pb) b f)
    (hlb : x.regs lb = b.length) (hfit : Fits w (f + (PolyW.axpyL a c b k).length + 1)) :
    ∃ y, ExecWithin w program x y (time (PolyW.axpyL a c b k).length) ∧
      y.regs res = f ∧ ResListAt y.mem f (PolyW.axpyL a c b k) (y.regs frontier) ∧
      y.regs frontier = f + (PolyW.axpyL a c b k).length + 1 ∧
      (∀ q < f, y.mem q = x.mem q) ∧
      y.regs pa = x.regs pa ∧ y.regs pb = x.regs pb ∧ y.regs cc = c.val ∧ y.regs kk = k ∧
      y.regs pp = p ∧ y.regs la = a.length ∧ y.regs lb = b.length := by
  obtain ⟨A, hA⟩ : ∃ A, x.regs pa = A := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, x.regs pb = B := ⟨_, rfl⟩
  rw [hA] at ha ⊢
  rw [hB] at hb ⊢
  set L := (PolyW.axpyL a c b k).length with hL
  have hLv : L = max a.length (k + b.length) := PolyW.length_axpyL a c b k
  have hw : 2 ≤ w := two_le_of_lt_radix hp
  have h1 : Fits w 1 := fits_one (by omega)
  have hAf := ha.1
  have hBf := hb.1
  have hlenv : a.length + (k + b.length - a.length) = L := by omega
  have hM₀a : ResView (Function.update x.mem f L) A a f :=
    ha.mono_mem fun q hq => Function.update_of_ne (by omega) _ _
  have hM₀b : ResView (Function.update x.mem f L) B b f :=
    hb.mono_mem fun q hq => Function.update_of_ne (by omega) _ _
  unfold program
  wram_exec [hA, hB, hla, hlb, hk, hf, hlenv]
  refine WP.name fun x₀ hx₀ => ?_
  have hI : Inv A B c.val k p f L (Function.update x.mem f L) a.length b.length
      (PolyW.axpyL a c b k) (x₀.regs ii) x₀ := by
    subst hx₀
    unfold Inv
    wram_simp [hA, hB, hc, hk, hpp, hla, hlb, hf, hlenv]
    exact ⟨fun _ _ => rfl, fun _ hj => hj.elim⟩
  have hi₀ : x₀.regs ii = 0 := by subst hx₀; wram_simp
  obtain ⟨y, hy, hyI, -⟩ := ExecWithin.loop_count (index := ii) (limit := len) (N := L)
    (T := 27) (body := body)
    (fun n y => Inv A B c.val k p f L (Function.update x.mem f L) a.length b.length
      (PolyW.axpyL a c b k) n y)
    (fun y hy => hy.2.2.2.2.2.2.2.2.1) (fun y hy hn => body_step hp hM₀a hM₀b hfit y hy hn)
    (by omega) hI
  rw [hi₀, Nat.sub_zero] at hy
  refine WP.of_execWithin hy ?_
  obtain ⟨hpa', hpb', hcc', hkk', hpp', -, hla', hlb', -, hres', hfr', hM', hdone⟩ := hyI
  refine ⟨by unfold time; omega, hres', ⟨by omega, ?_, fun i hi => ?_⟩, hfr', fun q hq => ?_,
    hpa', hpb', hcc', hkk', hpp', hla', hlb'⟩
  · rw [hM' f (Or.inl (by omega)), Function.update_self]
  · exact hdone i hi
  · rw [hM' q (Or.inl (by omega)), Function.update_of_ne (by omega)]

/-- **The linear operation on renamed registers.** `AxpyRes.exec` for the program run on the
registers chosen by an injective `g`; the registers outside the image of `g` are unchanged. -/
theorem exec_rename {r w p : ℕ} [NeZero p] (g : Fin 18 → Fin r) (hg : g.Injective)
    (hp : p < radix w) (x : Data r) {a b : List (ZMod p)} {c : ZMod p} {k f : ℕ}
    (hf : x.regs (g frontier) = f) (hpp : x.regs (g pp) = p) (hc : x.regs (g cc) = c.val)
    (hk : x.regs (g kk) = k) (ha : ResView x.mem (x.regs (g pa)) a f)
    (hla : x.regs (g la) = a.length) (hb : ResView x.mem (x.regs (g pb)) b f)
    (hlb : x.regs (g lb) = b.length) (hfit : Fits w (f + (PolyW.axpyL a c b k).length + 1)) :
    ∃ y, ExecWithin w (program.rename g) x y (time (PolyW.axpyL a c b k).length) ∧
      y.regs (g res) = f ∧ ResListAt y.mem f (PolyW.axpyL a c b k) (y.regs (g frontier)) ∧
      y.regs (g frontier) = f + (PolyW.axpyL a c b k).length + 1 ∧
      (∀ q < f, y.mem q = x.mem q) ∧
      y.regs (g pa) = x.regs (g pa) ∧ y.regs (g pb) = x.regs (g pb) ∧
      y.regs (g cc) = c.val ∧ y.regs (g kk) = k ∧ y.regs (g pp) = p ∧
      y.regs (g la) = a.length ∧ y.regs (g lb) = b.length ∧
      ∀ j, (∀ i, g i ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hp (x.comap g) hf hpp hc hk ha hla hb hlb hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, hframe⟩

end AxpyRes

/-! ### Trimmed length, degree and leading coefficient -/

namespace TrimRes

/-- Input: the list `l` (a view; preserved). -/
abbrev pa : Fin 11 := 0
/-- Input: the length of `l` (preserved). -/
abbrev la : Fin 11 := 1
/-- Output: the trimmed length `(trim l).length`. -/
abbrev tl : Fin 11 := 2
/-- Output: the representative of `lead l`. -/
abbrev ld : Fin 11 := 3
/-- Output: `deg l = (trim l).length − 1`. -/
abbrev dg : Fin 11 := 4
/-- Constant one. -/
abbrev one : Fin 11 := 5
/-- The loop index. -/
abbrev ii : Fin 11 := 6
/-- The entry read. -/
abbrev u : Fin 11 := 7
/-- Scratch: the indicator of a nonzero entry. -/
abbrev s : Fin 11 := 8
/-- Scratch. -/
abbrev t : Fin 11 := 9
/-- Address scratch. -/
abbrev addr : Fin 11 := 10

/-- One entry: `tl ← i + 1` if the entry is nonzero. -/
def body : Code .standard 11 := ram[
  addr ← pa + ii; addr ← addr + one; u ← *addr;
  s ← one - u; s ← one - s;
  t ← ii + one; t ← t - tl; t ← t * s; tl ← tl + t;
  ii ← ii + one ]

/-- **The trimmed length, the degree and the leading coefficient** of a residue list: one scan,
then the entry before the trimmed length (`0` if there is none, by the indicator of `tl > 0`). -/
def program : Code .standard 11 := ram[
  one ← #1; tl ← #0; ii ← #0;
  while ii < la do [ ⟪body⟫ ];
  addr ← pa + tl; u ← *addr; s ← one - tl; s ← one - s; ld ← u * s;
  dg ← tl - one ]

/-- The instruction bound for a list of length `L`. -/
def time (L : ℕ) : ℕ := 12 * L + 11

/-- The loop invariant after `n` entries. -/
def Inv {p : ℕ} (A L : ℕ) (M : ℕ → ℕ) (l : List (ZMod p)) (n : ℕ) (y : Data 11) : Prop :=
  y.regs pa = A ∧ y.regs la = L ∧ y.regs one = 1 ∧ y.regs tl = (trim (l.take n)).length ∧
    y.mem = M

/-- One entry keeps the invariant. -/
theorem body_step {w p : ℕ} [NeZero p] {A f : ℕ} {M : ℕ → ℕ} {l : List (ZMod p)}
    (hl : ResView M A l f) (hfit : Fits w f) (y : Data 11)
    (hy : Inv A l.length M l (y.regs ii) y) (hn : y.regs ii < l.length) :
    ∃ z, ExecWithin w body y z 10 ∧ Inv A l.length M l (y.regs ii + 1) z ∧
      z.regs ii = y.regs ii + 1 := by
  obtain ⟨hpa, hla, hone, htl, hM⟩ := hy
  obtain ⟨n, hnv⟩ : ∃ n, y.regs ii = n := ⟨_, rfl⟩
  rw [hnv] at hn htl ⊢
  have hAf := hl.1
  have hw : w ≠ 0 := by
    rintro rfl
    unfold Fits at hfit
    omega
  have h1 : Fits w 1 := fits_one hw
  have hread : y.mem (A + n + 1) = (l.getD n 0).val := by
    rw [hM, show A + n + 1 = A + 1 + n by omega, hl.2 n hn]
  have htle : (trim (l.take n)).length ≤ n := by
    have := length_trim_le (l.take n)
    rw [List.length_take] at this
    omega
  have hnew := PolyW.length_trim_take_succ l hn
  have hstep : (trim (l.take n)).length + (n + 1 - (trim (l.take n)).length) *
      (1 - (1 - (l.getD n 0).val)) = (trim (l.take (n + 1))).length := by
    rw [hnew]
    by_cases h0 : l.getD n 0 = 0
    · rw [ite_eq_left h0, h0, ZMod.val_zero]
      simp
    · rw [ite_eq_right h0]
      have : (l.getD n 0).val ≠ 0 := fun h => h0 ((ZMod.val_eq_zero _).1 h)
      rw [show 1 - (1 - (l.getD n 0).val) = 1 by omega, mul_one]
      omega
  have hft : Fits w ((n + 1 - (trim (l.take n)).length) * (1 - (1 - (l.getD n 0).val))) :=
    hfit.of_le (by
      have := Nat.mul_le_mul (le_refl (n + 1 - (trim (l.take n)).length))
        (show 1 - (1 - (l.getD n 0).val) ≤ 1 by omega)
      rw [mul_one] at this
      omega)
  have hft' : Fits w ((trim (l.take (n + 1))).length) := hfit.of_le (by
    have := length_trim_le (l.take (n + 1))
    rw [List.length_take] at this
    omega)
  unfold body
  wram_exec [hpa, hla, hone, htl, hnv, hread, hstep]
  refine ⟨?_, by wram_simp⟩
  unfold Inv
  wram_simp [hpa, hla, hone, hM, hstep]

/-- **Trimmed length, degree and leading coefficient.** For a view of a residue list `l` at `pa`
below `f` (`f` fitting a word) with its length in `la`, and `p < radix w`, the program leaves
`(trim l).length` in `tl`, `deg l` in `dg` and the representative of `lead l` in `ld`, within
`time |l| = 12 |l| + 11` instructions, without writing memory. -/
theorem exec {w p : ℕ} [NeZero p] (hp : p < radix w) (x : Data 11) {l : List (ZMod p)} {f : ℕ}
    (hl : ResView x.mem (x.regs pa) l f) (hla : x.regs la = l.length) (hfit : Fits w f) :
    ∃ y, ExecWithin w program x y (time l.length) ∧ y.regs tl = (trim l).length ∧
      y.regs ld = (lead l).val ∧ y.regs dg = deg l ∧ y.mem = x.mem ∧
      y.regs pa = x.regs pa ∧ y.regs la = l.length := by
  obtain ⟨A, hA⟩ : ∃ A, x.regs pa = A := ⟨_, rfl⟩
  rw [hA] at hl ⊢
  have hw : 2 ≤ w := AxpyRes.two_le_of_lt_radix hp
  have h1 : Fits w 1 := fits_one (by omega)
  have hAf := hl.1
  unfold program
  wram_exec [hA, hla]
  refine WP.name fun x₀ hx₀ => ?_
  have hI : Inv A l.length x.mem l (x₀.regs ii) x₀ := by
    subst hx₀
    unfold Inv
    wram_simp [hA, hla]
    simp
  have hi₀ : x₀.regs ii = 0 := by subst hx₀; wram_simp
  obtain ⟨y, hy, hyI, -⟩ := ExecWithin.loop_count (index := ii) (limit := la) (N := l.length)
    (T := 10) (body := body) (fun n y => Inv A l.length x.mem l n y)
    (fun y hy => hy.2.1) (fun y hy hn => body_step hl hfit y hy hn) (by omega) hI
  rw [hi₀, Nat.sub_zero] at hy
  refine WP.of_execWithin hy ?_
  obtain ⟨hpa', hla', hone', htl', hM'⟩ := hyI
  rw [List.take_length] at htl'
  set T := (trim l).length with hT
  have hTle : T ≤ l.length := length_trim_le l
  have hlead : y.mem (A + T) * (1 - (1 - T)) = (lead l).val := by
    rw [PolyW.lead_eq_getD, ← hT]
    by_cases h0 : T = 0
    · rw [h0, ite_eq_left rfl]
      simp
    · rw [ite_eq_right h0, show 1 - (1 - T) = 1 by omega, mul_one, hM',
        show A + T = A + 1 + (T - 1) by omega, hl.2 _ (by omega)]
  have hfl : Fits w ((lead l).val) := fits_of_lt_radix hp (ZMod.val_lt _)
  have hfA : Fits w (A + T) := hfit.of_le (by omega)
  wram_exec [hpa', htl', hone', hlead]
  refine ⟨by unfold time; omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · wram_simp [htl']
  · wram_simp [hlead]
  · wram_simp [htl', hone']
    rfl
  · wram_simp [hM']
  · wram_simp [hpa']
  · wram_simp [hla']

/-- `TrimRes.exec` on renamed registers. -/
theorem exec_rename {r w p : ℕ} [NeZero p] (g : Fin 11 → Fin r) (hg : g.Injective)
    (hp : p < radix w) (x : Data r) {l : List (ZMod p)} {f : ℕ}
    (hl : ResView x.mem (x.regs (g pa)) l f) (hla : x.regs (g la) = l.length) (hfit : Fits w f) :
    ∃ y, ExecWithin w (program.rename g) x y (time l.length) ∧
      y.regs (g tl) = (trim l).length ∧ y.regs (g ld) = (lead l).val ∧ y.regs (g dg) = deg l ∧
      y.mem = x.mem ∧ y.regs (g pa) = x.regs (g pa) ∧ y.regs (g la) = l.length ∧
      ∀ j, (∀ i, g i ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hp (x.comap g) hl hla hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, hframe⟩

end TrimRes

/-! ### Inverses modulo `p` (Fermat) -/

namespace InvRes

/-- Input: the representative of `c` (preserved). -/
abbrev cc : Fin 8 := 0
/-- Input: the prime `p` (preserved). -/
abbrev pp : Fin 8 := 1
/-- Output: the representative of `c⁻¹`. -/
abbrev ri : Fin 8 := 2
/-- Constant one. -/
abbrev one : Fin 8 := 3
/-- The power `c^i`. -/
abbrev acc : Fin 8 := 4
/-- The exponent `p − 2`. -/
abbrev nn : Fin 8 := 5
/-- The loop index `i`. -/
abbrev ii : Fin 8 := 6
/-- Scratch: the indicator of `c ≠ 0`. -/
abbrev s : Fin 8 := 7

/-- One multiplication by `c` modulo `p`. -/
def body : Code .standard 8 := ram[ acc ← acc * cc; acc ← acc % pp; ii ← ii + one ]

/-- **The inverse modulo a prime** by Fermat's little theorem: `c^{p−2}` by `p − 2`
multiplications, times the indicator of `c ≠ 0` (so that `0⁻¹ = 0`, as in `ZMod p`). -/
def program : Code .standard 8 := ram[
  one ← #1; acc ← #1; nn ← pp - one; nn ← nn - one; ii ← #0;
  while ii < nn do [ ⟪body⟫ ];
  s ← one - cc; s ← one - s; ri ← acc * s ]

/-- The instruction bound: `5 p + 10`. -/
def time (p : ℕ) : ℕ := 5 * p + 10

/-- The loop invariant after `n` multiplications. -/
def Inv {p : ℕ} (M : ℕ → ℕ) (c : ZMod p) (n : ℕ) (y : Data 8) : Prop :=
  y.regs cc = c.val ∧ y.regs pp = p ∧ y.regs one = 1 ∧ y.regs nn = p - 1 - 1 ∧
    y.regs acc = (c ^ n).val ∧ y.mem = M

/-- **Fermat's little theorem** for the inverse: `c⁻¹ = c^{p−2}` for `c ≠ 0`. -/
theorem inv_eq_pow {p : ℕ} [hp : Fact p.Prime] {c : ZMod p} (hc : c ≠ 0) :
    c⁻¹ = c ^ (p - 1 - 1) := by
  have h2 := hp.out.two_le
  have h := ZMod.pow_card_sub_one_eq_one hc
  rw [show p - 1 = p - 1 - 1 + 1 by omega, pow_succ] at h
  exact inv_eq_of_mul_eq_one_left h

/-- **The inverse modulo a prime.** For a prime `p < radix w` in `pp` and the representative of
`c` in `cc`, the program leaves the representative of `c⁻¹` (`0` for `c = 0`) in `ri`, within
`time p = 5 p + 10` instructions, without writing memory. -/
theorem exec {w p : ℕ} [hpp : Fact p.Prime] (hp : p < radix w) (x : Data 8) {c : ZMod p}
    (hc : x.regs cc = c.val) (hpr : x.regs pp = p) :
    ∃ y, ExecWithin w program x y (time p) ∧ y.regs ri = (c⁻¹).val ∧ y.mem = x.mem ∧
      y.regs cc = c.val ∧ y.regs pp = p := by
  have h2 := hpp.out.two_le
  have : NeZero p := ⟨by omega⟩
  have hw : 2 ≤ w := AxpyRes.two_le_of_lt_radix hp
  have h1 : Fits w 1 := fits_one (by omega)
  have hfp : Fits w p := (radix_fits hw).of_le hp.le
  have hval1 : (1 : ZMod p).val = 1 := by
    rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega)]
  unfold program
  wram_exec [hc, hpr]
  refine WP.name fun x₀ hx₀ => ?_
  have hI : Inv x.mem c (x₀.regs ii) x₀ := by
    subst hx₀
    unfold Inv
    wram_simp [hc, hpr, pow_zero, hval1]
  have hi₀ : x₀.regs ii = 0 := by subst hx₀; wram_simp
  obtain ⟨y, hy, hyI, -⟩ := ExecWithin.loop_count (index := ii) (limit := nn) (N := p - 1 - 1)
    (T := 3) (body := body) (fun n y => Inv x.mem c n y) (fun y hy => hy.2.2.2.1)
    (fun y hy hn => by
      obtain ⟨hcc, hpp', hone, hnn, hacc, hmem⟩ := hy
      obtain ⟨n, hnv⟩ : ∃ n, y.regs ii = n := ⟨_, rfl⟩
      rw [hnv] at hacc hn ⊢
      have hstep : (c ^ n).val * c.val % p = (c ^ (n + 1)).val := by
        rw [pow_succ, ZMod.val_mul]
      have hf1 : Fits w ((c ^ n).val * c.val) :=
        fits_mul_of_lt_radix hp (ZMod.val_lt _) (ZMod.val_lt c)
      have hf2 : Fits w ((c ^ (n + 1)).val) := fits_of_lt_radix hp (ZMod.val_lt _)
      have hf3 : Fits w (n + 1) := hfp.of_le (by omega)
      unfold body
      wram_exec [hacc, hcc, hpp', hone, hnv, hstep]
      refine ⟨?_, by wram_simp⟩
      unfold Inv
      wram_simp [hcc, hpp', hone, hnn, hstep, hmem])
    (by omega) hI
  rw [hi₀, Nat.sub_zero] at hy
  refine WP.of_execWithin hy ?_
  obtain ⟨hcc', hpp', hone', hnn', hacc', hmem'⟩ := hyI
  have hfin : (c ^ (p - 1 - 1)).val * (1 - (1 - c.val)) = (c⁻¹).val := by
    by_cases h0 : c = 0
    · rw [h0, ZMod.val_zero, inv_zero, ZMod.val_zero]
      simp
    · have : c.val ≠ 0 := fun h => h0 ((ZMod.val_eq_zero _).1 h)
      rw [show 1 - (1 - c.val) = 1 by omega, mul_one, InvRes.inv_eq_pow h0]
  have hfr : Fits w ((c⁻¹).val) := fits_of_lt_radix hp (ZMod.val_lt _)
  wram_exec [hcc', hone', hacc', hfin]
  refine ⟨by unfold time; omega, by wram_simp [hfin], by wram_simp [hmem'], by wram_simp [hcc'],
    by wram_simp [hpp']⟩

/-- `InvRes.exec` on renamed registers. -/
theorem exec_rename {r w p : ℕ} [Fact p.Prime] (g : Fin 8 → Fin r) (hg : g.Injective)
    (hp : p < radix w) (x : Data r) {c : ZMod p} (hc : x.regs (g cc) = c.val)
    (hpr : x.regs (g pp) = p) :
    ∃ y, ExecWithin w (program.rename g) x y (time p) ∧ y.regs (g ri) = (c⁻¹).val ∧
      y.mem = x.mem ∧ y.regs (g cc) = c.val ∧ y.regs (g pp) = p ∧
      ∀ j, (∀ i, g i ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hp (x.comap g) hc hpr)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, hframe⟩

end InvRes

end ShortestVectorLIP.WordRAM
