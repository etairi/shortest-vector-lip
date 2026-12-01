import ShortestVectorLIP.WordRAM.Factoring.IntPolyW2
import ShortestVectorLIP.Factoring.Algorithm

/-!
# The basis of the lattice of (2.6) on the word RAM

Algorithm (3.1) of Lenstra–Lenstra–Lovász [LLL82] reduces the basis
`{p^k X^i : 0 ≤ i < l} ∪ {h X^j : 0 ≤ j ≤ m − l}` of the lattice `L` of (2.6). At Level F this is
the integer matrix `Factoring.latBasis q h l m` (`Factoring/Lattice.lean`), with `q = p^k`: row
`i < l` is `q` on the diagonal and `0` elsewhere, and row `i ≥ l` holds `h_{j − (i − l)}` in the
columns `j ≥ i − l` (`0` beyond the end of `h`) and `0` before. This file writes it exactly as an
integer table (`IntMatTableAt`) on the word RAM. No numbered statement of the paper is proved here.

## The program

`LatBasisW.program` (`21` registers, no subroutine): it writes the integer `0` (two cells `[0, 0]`)
at the frontier `f`, the header `m + 1, m + 1` of the table at `f + 2`, and then, for every index
`t < (m + 1)²` in row-major order (row `i = t / (m + 1)`, column `j = t % (m + 1)`), the pointer of
the entry in the cell `f + 4 + t` (`LatBasisW.select`): the pointer to `q` (input `pq`), a
pointer of the view of `h` (input `ph`, length in `lh`), or the pointer `f` to the integer `0`
(`LatBasisW.ptr`). The integers are shared: nothing but the integer `0`, the header and the
pointer cells is written.

The file also provides integer tables cell by cell (`LatBasisW.intMatTableAt_cells`, the same
statement as `intMatTableAt_iff` of `WordRAM/Lattice/HNF.lean`, which this file does not import).

## Costs

One entry costs at most `16` instructions; the table costs at most
`LatBasisW.time m = 18 (m + 1)² + 30` instructions and `LatBasisW.alloc m = (m + 1)² + 4` cells,
so `O((m + 1)²)` (`LatBasisW.time_le_poly`, `LatBasisW.alloc_le_poly`).

## References

* [LLL82] A. K. Lenstra, H. W. Lenstra, Jr., L. Lovász, *Factoring polynomials with rational
  coefficients*, Math. Ann. 261 (1982), 515–534.
-/

namespace ShortestVectorLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword Cslib.LinearAlgebra ShortestVectorLIP.Factoring

namespace LatBasisW

/-! ### Integer matrices in tables -/

/-- The integer table of the rows of a matrix. -/
def matTable {k l : ℕ} (M : Matrix (Fin k) (Fin l) ℤ) : IntTable :=
  ⟨k, l, List.ofFn fun i => List.ofFn fun j => M i j⟩

/-- The table of a matrix is well formed. -/
theorem matTable_wellFormed {k l : ℕ} (M : Matrix (Fin k) (Fin l) ℤ) :
    (matTable M).WellFormed := by
  refine ⟨by simp [matTable], fun row hrow => ?_⟩
  simp only [matTable, List.mem_ofFn] at hrow
  obtain ⟨i, rfl⟩ := hrow
  simp [matTable]

/-- The entries of the table of a matrix. -/
theorem matTable_entry {k l : ℕ} (M : Matrix (Fin k) (Fin l) ℤ) (i : Fin k) (j : Fin l) :
    (matTable M).entry i j = M i j := by
  simp [matTable, IntTable.entry, Cslib.rowEntry, List.getD_eq_getElem?_getD]

/-- A row-major index is below the size of the table. -/
theorem rowMajor_lt {k l i j : ℕ} (hi : i < k) (hj : j < l) : i * l + j < k * l := by
  have := Nat.mul_le_mul_right l (show i + 1 ≤ k by omega)
  rw [Nat.succ_mul] at this
  omega

/-- **Integer matrices in tables, cell by cell.** An integer matrix at `p` is the header `k, l` and
the `k l` pointers to integers, below `f`. -/
theorem intMatTableAt_cells {w : ℕ} {m : ℕ → ℕ} {p : ℕ} {k l : ℕ}
    {M : Matrix (Fin k) (Fin l) ℤ} {f : ℕ} :
    IntMatTableAt w m p M f ↔ p + 2 + k * l ≤ f ∧ m p = k ∧ m (p + 1) = l ∧
      ∀ (i : Fin k) (j : Fin l), IntAt w m (m (p + 2 + (i * l + j))) (M i j) f := by
  constructor
  · rintro ⟨T, ⟨-, hsz, hr, hc, hent⟩, hk, hl, hM⟩
    subst hk hl
    refine ⟨hsz, hr, hc, fun i j => ?_⟩
    rw [← hM]
    exact hent i i.2 j j.2
  · rintro ⟨hsz, hr, hc, hent⟩
    refine ⟨matTable M, ⟨matTable_wellFormed M, hsz, hr, hc, fun i hi j hj => ?_⟩, rfl, rfl,
      matTable_entry M⟩
    have h₁ := hent ⟨i, hi⟩ ⟨j, hj⟩
    have he : (matTable M).entry i j = M ⟨i, hi⟩ ⟨j, hj⟩ := matTable_entry M ⟨i, hi⟩ ⟨j, hj⟩
    change IntAt w m (m (p + 2 + (i * l + j))) ((matTable M).entry i j) f
    rw [he]
    exact h₁

/-! ### The program -/

/-- Input: the address of the integer `q` (preserved). -/
abbrev pq : Fin 21 := 0
/-- Input: the integer view `h` (preserved). -/
abbrev ph : Fin 21 := 1
/-- Input: the length `|h|` (preserved). -/
abbrev lh : Fin 21 := 2
/-- Input: the word `l` (preserved). -/
abbrev ll : Fin 21 := 3
/-- Input: the word `m` (preserved). -/
abbrev mm : Fin 21 := 4
/-- The frontier. -/
abbrev frontier : Fin 21 := 5
/-- Output: the address of the table. -/
abbrev res : Fin 21 := 6
/-- Constant one. -/
abbrev one : Fin 21 := 7
/-- Constant two. -/
abbrev two : Fin 21 := 8
/-- Constant zero. -/
abbrev zero : Fin 21 := 9
/-- The address `f` of the integer `0`. -/
abbrev zp : Fin 21 := 10
/-- The address `f + 2` of the table. -/
abbrev tb : Fin 21 := 11
/-- `m + 1`. -/
abbrev m1 : Fin 21 := 12
/-- `(m + 1)²`. -/
abbrev nn : Fin 21 := 13
/-- The index `t` of the entry. -/
abbrev tt : Fin 21 := 14
/-- The row `i = t / (m + 1)`. -/
abbrev ri : Fin 21 := 15
/-- The column `j = t % (m + 1)`. -/
abbrev rj : Fin 21 := 16
/-- The pointer of the entry. -/
abbrev val : Fin 21 := 17
/-- `i − l`. -/
abbrev s : Fin 21 := 18
/-- `j − (i − l)`. -/
abbrev d : Fin 21 := 19
/-- Address scratch. -/
abbrev addr : Fin 21 := 20

/-- The pointer of the entry `(i, j)`: to `q` on the diagonal of the first `l` rows, to the entry
`h_{j − (i − l)}` of the view of `h` in the later rows when it exists, and to the integer `0`
otherwise. -/
def select : Code .standard 21 := ram[
  if ri < ll then [
    if ri = rj then [ val ← pq ] else [ val ← zp ] ]
  else [
    s ← ri - ll;
    if rj < s then [ val ← zp ] else [
      d ← rj - s;
      if d < lh then [ addr ← ph + d; addr ← addr + one; val ← *addr ] else [ val ← zp ] ] ] ]

/-- Entry `t`: its row and column, its pointer, written in the cell `f + 4 + t`. -/
def body : Code .standard 21 := ram[
  ri ← tt / m1; rj ← tt % m1; ⟪select⟫;
  addr ← tb + tt; addr ← addr + two; *addr ← val; tt ← tt + one ]

/-- **The basis of (2.6)**: the integer `0` at the frontier, the header of the table, then one
pointer per entry. -/
def program : Code .standard 21 := ram[
  one ← #1; two ← #2; zero ← #0;
  zp ← frontier; *zp ← zero; addr ← zp + one; *addr ← zero;
  tb ← zp + two; m1 ← mm + one; *tb ← m1; addr ← tb + one; *addr ← m1;
  nn ← m1 * m1; frontier ← tb + two; frontier ← frontier + nn; res ← tb; tt ← #0;
  while tt < nn do [ ⟪body⟫ ] ]

/-- The instruction bound. -/
def time (m : ℕ) : ℕ := 18 * ((m + 1) * (m + 1)) + 30

/-- The cells allocated: the integer `0`, the header and the pointer cells. -/
def alloc (m : ℕ) : ℕ := (m + 1) * (m + 1) + 4

/-- The row of a row-major index. -/
theorem rowMajor_div {i j k : ℕ} (hj : j < k) : (i * k + j) / k = i := by
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hj, Nat.zero_add]

/-- The column of a row-major index. -/
theorem rowMajor_mod {i j k : ℕ} (hj : j < k) : (i * k + j) % k = j := by
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]

/-- The pointer of the entry in row `i` and column `j`, for the pointer `PQ` to `q`, the view of
`h` at `PH` of length `LH` in the memory `M₀`, and the integer `0` at `f`. -/
def ptrAt (PQ PH LH L f : ℕ) (M₀ : ℕ → ℕ) (i j : ℕ) : ℕ :=
  if i < L then (if i = j then PQ else f)
  else if j < i - L then f
  else if j - (i - L) < LH then M₀ (PH + 1 + (j - (i - L))) else f

/-- The pointer of the entry of row-major index `t`. -/
def ptr (PQ PH LH L M f : ℕ) (M₀ : ℕ → ℕ) (t : ℕ) : ℕ :=
  ptrAt PQ PH LH L f M₀ (t / (M + 1)) (t % (M + 1))

/-- **The pointer of an entry.** `select` sets `val` to `ptrAt … i j` for the row `i` in `ri` and
the column `j` in `rj`, within `10` instructions, without changing memory or the registers other
than `val`, `s`, `d` and `addr`. -/
theorem select_exec {w : ℕ} (x : Data 21) {PQ PH LH L f i j : ℕ} {M₀ : ℕ → ℕ}
    (hpq : x.regs pq = PQ) (hph : x.regs ph = PH) (hlh : x.regs lh = LH) (hll : x.regs ll = L)
    (hzp : x.regs zp = f) (hone : x.regs one = 1) (hri : x.regs ri = i) (hrj : x.regs rj = j)
    (hM : ∀ a < f, x.mem a = M₀ a) (hPH : PH + LH < f) (hfi : Fits w i) (hfj : Fits w j)
    (hff : Fits w f) :
    ∃ y, ExecWithin w select x y 10 ∧ y.regs val = ptrAt PQ PH LH L f M₀ i j ∧
      y.mem = x.mem ∧ ∀ q, q ≠ val → q ≠ s → q ≠ d → q ≠ addr → y.regs q = x.regs q := by
  unfold select ptrAt
  by_cases h₁ : i < L
  · by_cases h₂ : i = j
    · wram_exec [hri, hll, hrj, hpq]
      refine ⟨by wram_simp; rw [ite_eq_left h₁, ite_eq_left h₂], by wram_simp,
        fun q b₁ _ _ _ => by wram_simp⟩
    · wram_exec [hri, hll, hrj, hzp]
      refine ⟨by wram_simp; rw [ite_eq_left h₁, ite_eq_right h₂], by wram_simp,
        fun q b₁ _ _ _ => by wram_simp⟩
  · by_cases h₃ : j < i - L
    · wram_exec [hri, hll, hrj, hzp]
      refine ⟨by wram_simp; rw [ite_eq_right h₁, ite_eq_left h₃], by wram_simp,
        fun q b₁ b₂ _ _ => by wram_simp⟩
    · by_cases h₄ : j - (i - L) < LH
      · have hfa : Fits w (PH + (j - (i - L))) := hff.of_le (by omega)
        have hfa1 : Fits w (PH + (j - (i - L)) + 1) := hff.of_le (by omega)
        have hrd : x.mem (PH + (j - (i - L)) + 1) = M₀ (PH + 1 + (j - (i - L))) := by
          rw [hM _ (by omega), show PH + (j - (i - L)) + 1 = PH + 1 + (j - (i - L)) by omega]
        wram_exec [hri, hll, hrj, hlh, hph, hone, hrd]
        refine ⟨by wram_simp; rw [ite_eq_right h₁, ite_eq_right h₃, ite_eq_left h₄], by wram_simp,
          fun q b₁ b₂ b₃ b₄ => by wram_simp⟩
      · wram_exec [hri, hll, hrj, hlh, hzp]
        refine ⟨by wram_simp; rw [ite_eq_right h₁, ite_eq_right h₃, ite_eq_right h₄],
          by wram_simp, fun q b₁ b₂ b₃ _ => by wram_simp⟩

/-- The loop invariant after `n` entries. -/
def Inv (PQ PH LH L M f : ℕ) (M₀ : ℕ → ℕ) (n : ℕ) (y : Data 21) : Prop :=
  y.regs pq = PQ ∧ y.regs ph = PH ∧ y.regs lh = LH ∧ y.regs ll = L ∧ y.regs mm = M ∧
    y.regs one = 1 ∧ y.regs two = 2 ∧ y.regs zp = f ∧ y.regs tb = f + 2 ∧ y.regs m1 = M + 1 ∧
    y.regs nn = (M + 1) * (M + 1) ∧ y.regs res = f + 2 ∧
    y.regs frontier = f + 2 + 2 + (M + 1) * (M + 1) ∧
    y.mem f = 0 ∧ y.mem (f + 1) = 0 ∧ y.mem (f + 2) = M + 1 ∧ y.mem (f + 2 + 1) = M + 1 ∧
    (∀ a < f, y.mem a = M₀ a) ∧ ∀ t < n, y.mem (f + 2 + t + 2) = ptr PQ PH LH L M f M₀ t

/-- **One entry** keeps the invariant. -/
theorem body_step {w : ℕ} {PQ PH LH L M f : ℕ} {M₀ : ℕ → ℕ} (hPH : PH + LH < f)
    (hfit : Fits w (f + alloc M)) (y : Data 21) (hy : Inv PQ PH LH L M f M₀ (y.regs tt) y)
    (hn : y.regs tt < (M + 1) * (M + 1)) :
    ∃ z, ExecWithin w body y z 16 ∧ Inv PQ PH LH L M f M₀ (y.regs tt + 1) z ∧
      z.regs tt = y.regs tt + 1 := by
  obtain ⟨hpq, hph, hlh, hll, hmm, hone, htwo, hzp, htb, hm1, hnn, hres, hfr, h0, h1, h2, h3,
    hM, hcells⟩ := hy
  obtain ⟨n, hnv⟩ : ∃ n, y.regs tt = n := ⟨_, rfl⟩
  rw [hnv] at hn hcells ⊢
  unfold alloc at hfit
  have hdiv : n / (M + 1) ≤ n := Nat.div_le_self n (M + 1)
  have hmod : n % (M + 1) < M + 1 := Nat.mod_lt n (Nat.succ_pos M)
  have hfi : Fits w (n / (M + 1)) := hfit.of_le (by omega)
  have hfj : Fits w (n % (M + 1)) := hfit.of_le (by have := Nat.le_mul_self (M + 1); omega)
  have hff : Fits w f := hfit.of_le (by omega)
  have hf2n : Fits w (f + 2 + n) := hfit.of_le (by omega)
  have hf2n2 : Fits w (f + 2 + n + 2) := hfit.of_le (by omega)
  have hn1 : Fits w (n + 1) := hfit.of_le (by omega)
  unfold body
  wram_exec [hnv, hm1]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
  have r₁ (q : Fin 21) (b₁ : q ≠ ri := by decide) (b₂ : q ≠ rj := by decide) :
      y₁.regs q = y.regs q := by subst hy₁; wram_simp
  wram_call (select_exec (w := w) y₁ (PQ := PQ) (PH := PH) (LH := LH) (L := L) (f := f)
    (i := n / (M + 1)) (j := n % (M + 1)) (M₀ := M₀)
    (by rw [r₁ pq, hpq]) (by rw [r₁ ph, hph]) (by rw [r₁ lh, hlh]) (by rw [r₁ ll, hll])
    (by rw [r₁ zp, hzp]) (by rw [r₁ one, hone]) (by subst hy₁; wram_simp)
    (by subst hy₁; wram_simp) (fun a ha => by rw [em₁, hM a ha]) hPH hfi hfj hff)
    with y₂ ⟨hval₂, hmem₂, hr₂⟩
  have r₂ (q : Fin 21) (b₁ : q ≠ ri := by decide) (b₂ : q ≠ rj := by decide)
      (b₃ : q ≠ val := by decide) (b₄ : q ≠ s := by decide) (b₅ : q ≠ d := by decide)
      (b₆ : q ≠ addr := by decide) : y₂.regs q = y.regs q := by
    rw [hr₂ q b₃ b₄ b₅ b₆, r₁ q b₁ b₂]
  have hm₂ : y₂.mem = y.mem := by rw [hmem₂, em₁]
  wram_exec [r₂ tb, htb, r₂ tt, hnv, r₂ two, htwo, hval₂, r₂ one, hone]
  refine ⟨?_, by wram_simp⟩
  unfold Inv
  wram_simp [r₂ pq, r₂ ph, r₂ lh, r₂ ll, r₂ mm, r₂ one, r₂ two, r₂ zp, r₂ tb, r₂ m1, r₂ nn, r₂ res,
    r₂ frontier, hpq, hph, hlh, hll, hmm, hone, htwo, hzp, htb, hm1, hnn, hres, hfr]
  simp only [Data.write_mem, Data.set_mem, hm₂]
  refine ⟨h0, h1, h2, h3, fun a ha => by rw [Function.update_of_ne (by omega), hM a ha],
    fun t ht => ?_⟩
  rcases Nat.lt_succ_iff_lt_or_eq.1 ht with ht | rfl
  · rw [Function.update_of_ne (by omega), hcells t ht]
  · rw [Function.update_self]
    rfl

/-- **The entries.** The pointer of the entry `(i, j)` points to the integer `latBasis q h l m i j`,
for `q` at `PQ`, the view of `h` at `PH` and the integer `0` at `f`, in a memory that agrees with
`M₀` below `f`. -/
theorem ptrAt_intAt {w : ℕ} {M₀ m₁ : ℕ → ℕ} {PQ PH L M f F : ℕ} {q : ℤ} {h : List ℤ}
    (hq : IntAt w M₀ PQ q f) (hh : IntView w M₀ PH h f) (hm : ∀ a < f, m₁ a = M₀ a)
    (h0 : m₁ f = 0) (h1 : m₁ (f + 1) = 0) (hF : f + 2 ≤ F) (i j : Fin (M + 1)) :
    IntAt w m₁ (ptrAt PQ PH h.length L f M₀ i j) (latBasis q h L M i j) F := by
  have hz : IntAt w m₁ f 0 F := intAt_zero_cells h0 h1 hF
  have hf2 : f ≤ F := by omega
  unfold ptrAt latBasis
  by_cases h₁ : (i : ℕ) < L
  · rw [ite_eq_left h₁, ite_eq_left h₁]
    by_cases h₂ : (i : ℕ) = j
    · rw [ite_eq_left h₂, ite_eq_left h₂.symm]
      exact (hq.mono_mem hm).mono hf2
    · rw [ite_eq_right h₂, ite_eq_right (Ne.symm h₂)]
      exact hz
  · rw [ite_eq_right h₁, ite_eq_right h₁]
    by_cases h₃ : (j : ℕ) < (i : ℕ) - L
    · rw [ite_eq_left h₃, ite_eq_right (show ¬ (i : ℕ) - L ≤ j by omega)]
      exact hz
    · rw [ite_eq_right h₃, ite_eq_left (show (i : ℕ) - L ≤ j by omega)]
      by_cases h₄ : (j : ℕ) - ((i : ℕ) - L) < h.length
      · rw [ite_eq_left h₄]
        exact ((hh.2 _ h₄).mono_mem hm).mono hf2
      · rw [ite_eq_right h₄, List.getD_eq_default _ _ (by omega)]
        exact hz

/-- **The basis of (2.6) on the word RAM.** For the integer `q` at `pq` and the integer view `h`
at `ph` with its length in `lh`, both below the frontier `f`, and words `l` in `ll` and `m` in
`mm`, the program writes the table of `latBasis q h l m` (`IntMatTableAt`, `(m + 1) × (m + 1)`,
the integers shared with `q`, `h` and an integer `0` written at `f`) at `f + 2`, leaves its
address in `res` and sets the frontier to `f + alloc m`, within `time m` instructions. Memory below
`f` and the input registers are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 21) {q : ℤ} {h : List ℤ} {l m f : ℕ}
    (hf : x.regs frontier = f) (hq : IntAt w x.mem (x.regs pq) q f)
    (hh : IntView w x.mem (x.regs ph) h f) (hlh : x.regs lh = h.length) (hll : x.regs ll = l)
    (hmm : x.regs mm = m) (hfit : Fits w (f + alloc m)) :
    ∃ y, ExecWithin w program x y (time m) ∧
      f ≤ y.regs res ∧ IntMatTableAt w y.mem (y.regs res) (latBasis q h l m) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc m ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      y.regs pq = x.regs pq ∧ y.regs ph = x.regs ph ∧ y.regs lh = h.length ∧ y.regs ll = l ∧
      y.regs mm = m := by
  obtain ⟨PQ, hPQ⟩ : ∃ p, x.regs pq = p := ⟨_, rfl⟩
  obtain ⟨PH, hPH⟩ : ∃ p, x.regs ph = p := ⟨_, rfl⟩
  rw [hPQ] at hq ⊢
  rw [hPH] at hh ⊢
  have hPHf : PH + h.length < f := hh.1
  have hsq : 0 < (m + 1) * (m + 1) := Nat.mul_pos (Nat.succ_pos m) (Nat.succ_pos m)
  have h1 : Fits w 1 := fits_one (by omega)
  have h2 : Fits w 2 := (fits_self w).of_le hw
  have hf1 : Fits w (f + 1) := hfit.of_le (by unfold alloc; omega)
  have hf2 : Fits w (f + 2) := hfit.of_le (by unfold alloc; omega)
  have hf3 : Fits w (f + 2 + 1) := hfit.of_le (by unfold alloc; omega)
  have hf4 : Fits w (f + 2 + 2) := hfit.of_le (by unfold alloc; omega)
  have hfm : Fits w (m + 1) := hfit.of_le (by unfold alloc; have := Nat.le_mul_self (m + 1); omega)
  have hfmm : Fits w ((m + 1) * (m + 1)) := hfit.of_le (by unfold alloc; omega)
  have hfend : Fits w (f + 2 + 2 + (m + 1) * (m + 1)) := hfit.of_le (by unfold alloc; omega)
  unfold program
  wram_exec [hf, hmm]
  refine WP.name fun x₀ hx₀ => ?_
  have ht₀ : x₀.regs tt = 0 := by subst hx₀; wram_simp
  have hI : Inv PQ PH h.length l m f x.mem (x₀.regs tt) x₀ := by
    rw [ht₀]
    subst hx₀
    unfold Inv
    wram_simp [hPQ, hPH, hlh, hll, hmm, hf]
    simp only [Data.write_mem, Data.set_mem]
    refine ⟨fun a ha => by rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), Function.update_of_ne (by omega)],
      fun t ht => ht.elim⟩
  obtain ⟨y, hy, hyI, -⟩ := ExecWithin.loop_count (index := tt) (limit := nn)
    (N := (m + 1) * (m + 1)) (T := 16) (body := body)
    (fun n y => Inv PQ PH h.length l m f x.mem n y) (fun y hy => hy.2.2.2.2.2.2.2.2.2.2.1)
    (fun y hy hn => body_step hPHf hfit y hy hn) (by omega) hI
  rw [ht₀, Nat.sub_zero] at hy
  refine WP.of_execWithin hy ?_
  obtain ⟨hpq', hph', hlh', hll', hmm', -, -, -, -, -, -, hres', hfr', h0', h1', h2', h3', hM',
    hcells'⟩ := hyI
  refine ⟨by unfold time; omega, by omega, ?_, by omega, by unfold alloc; omega, hM', hpq', hph',
    hlh', hll', hmm'⟩
  rw [hres', hfr']
  refine intMatTableAt_cells.2 ⟨le_refl _, h2', h3', fun i j => ?_⟩
  have hidx := rowMajor_lt i.isLt j.isLt
  rw [show f + 2 + 2 + ((i : ℕ) * (m + 1) + j) = f + 2 + ((i : ℕ) * (m + 1) + j) + 2 by omega,
    hcells' _ hidx]
  unfold ptr
  rw [rowMajor_div j.isLt, rowMajor_mod j.isLt]
  exact ptrAt_intAt hq hh hM' h0' h1' (by omega) i j

/-- `LatBasisW.exec` on renamed registers. -/
theorem exec_rename {r w : ℕ} (g : Fin 21 → Fin r) (hg : g.Injective) (hw : 2 ≤ w) (x : Data r)
    {q : ℤ} {h : List ℤ} {l m f : ℕ} (hf : x.regs (g frontier) = f)
    (hq : IntAt w x.mem (x.regs (g pq)) q f) (hh : IntView w x.mem (x.regs (g ph)) h f)
    (hlh : x.regs (g lh) = h.length) (hll : x.regs (g ll) = l) (hmm : x.regs (g mm) = m)
    (hfit : Fits w (f + alloc m)) :
    ∃ y, ExecWithin w (program.rename g) x y (time m) ∧
      f ≤ y.regs (g res) ∧
      IntMatTableAt w y.mem (y.regs (g res)) (latBasis q h l m) (y.regs (g frontier)) ∧
      f ≤ y.regs (g frontier) ∧ y.regs (g frontier) ≤ f + alloc m ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      y.regs (g pq) = x.regs (g pq) ∧ y.regs (g ph) = x.regs (g ph) ∧
      y.regs (g lh) = h.length ∧ y.regs (g ll) = l ∧ y.regs (g mm) = m ∧
      ∀ j, (∀ i, g i ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hf hq hh hlh hll hmm hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, hframe⟩

/-- Call `LatBasisW.program` in the bank `0, …, 20` of a file of `n ≥ 21` registers: copy the
arguments from `rpq, rph, rlh, rll, rmm, rfr`, run, copy the address of the table to `rres` and
the new frontier to `rfr`. -/
def call {n : ℕ} (hn : 21 ≤ n) (rpq rph rlh rll rmm rfr rres : Fin n) : Code .standard n :=
  let g := natBank hn
  let bpq := g pq; let bph := g ph; let blh := g lh; let bll := g ll; let bmm := g mm
  let bfr := g frontier; let bres := g res
  ram[ bpq ← rpq; bph ← rph; blh ← rlh; bll ← rll; bmm ← rmm; bfr ← rfr; ⟪program.rename g⟫;
    rres ← bres; rfr ← bfr ]

/-- **Calling the basis of (2.6).** `LatBasisW.exec` through `call`, for caller registers outside
the bank: the table of `latBasis q h l m` at the address in `rres` (at least the frontier `f`) and
the new frontier in `rfr`; every register outside the bank other than `rres` and `rfr` is
unchanged. -/
theorem call_exec {n w : ℕ} (hn : 21 ≤ n) {rpq rph rlh rll rmm rfr rres : Fin n}
    (hrph : ∀ i, natBank hn i ≠ rph) (hrlh : ∀ i, natBank hn i ≠ rlh)
    (hrll : ∀ i, natBank hn i ≠ rll) (hrmm : ∀ i, natBank hn i ≠ rmm)
    (hrfr : ∀ i, natBank hn i ≠ rfr) (hrres : ∀ i, natBank hn i ≠ rres) (hrf : rres ≠ rfr)
    (hw : 2 ≤ w) (x : Data n) {q : ℤ} {h : List ℤ} {l m f : ℕ} (hfr : x.regs rfr = f)
    (hq : IntAt w x.mem (x.regs rpq) q f) (hh : IntView w x.mem (x.regs rph) h f)
    (hlh : x.regs rlh = h.length) (hll : x.regs rll = l) (hmm : x.regs rmm = m)
    (hfit : Fits w (f + alloc m)) :
    ∃ y, ExecWithin w (call hn rpq rph rlh rll rmm rfr rres) x y (time m + 8) ∧
      f ≤ y.regs rres ∧ IntMatTableAt w y.mem (y.regs rres) (latBasis q h l m) (y.regs rfr) ∧
      f ≤ y.regs rfr ∧ y.regs rfr ≤ f + alloc m ∧ (∀ a < f, y.mem a = x.mem a) ∧
      ∀ j, (∀ i, natBank hn i ≠ j) → j ≠ rres → j ≠ rfr → y.regs j = x.regs j := by
  unfold call
  dsimp only
  wram_exec
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have e₁ : x₁.regs (natBank hn frontier) = f := by subst hx₁; wram_simp [hfr]
  have e₂ : x₁.regs (natBank hn pq) = x.regs rpq := by subst hx₁; wram_simp
  have e₃ : x₁.regs (natBank hn ph) = x.regs rph := by subst hx₁; wram_simp
  have e₄ : x₁.regs (natBank hn lh) = h.length := by subst hx₁; wram_simp [hlh]
  have e₅ : x₁.regs (natBank hn ll) = l := by subst hx₁; wram_simp [hll]
  have e₆ : x₁.regs (natBank hn mm) = m := by subst hx₁; wram_simp [hmm]
  have ex : ∀ j, (∀ i, natBank hn i ≠ j) → x₁.regs j = x.regs j := by
    intro j hj; subst hx₁; wram_simp
  wram_call (LatBasisW.exec hw (x₁.comap (natBank hn)) (q := q) (h := h) (l := l) (m := m)
    (f := f) e₁ (by show IntAt w x₁.mem (x₁.regs (natBank hn pq)) q f; rw [em₁, e₂]; exact hq)
    (by show IntView w x₁.mem (x₁.regs (natBank hn ph)) h f; rw [em₁, e₃]; exact hh) e₄ e₅ e₆
    hfit)
    renamed (natBank_injective hn) with y ⟨⟨hlo, htab, hflo, hhi, hmem, -, -, -, -, -⟩, hout⟩
  wram_exec
  refine ⟨by wram_simp; exact hlo, ?_, ?_, ?_, fun a ha => ?_, fun j hj h1 h2 => ?_⟩
  · wram_simp
    exact htab
  · wram_simp
    exact hflo
  · wram_simp
    exact hhi
  · wram_simp
    rw [hmem a ha, em₁]
  · wram_simp
    rw [hout j hj, ex j hj]

/-! ### Costs -/

/-- `LatBasisW.time` is monotone. -/
theorem time_mono {m m' : ℕ} (hm : m ≤ m') : time m ≤ time m' := by
  unfold time
  have := Nat.mul_le_mul (show m + 1 ≤ m' + 1 by omega) (show m + 1 ≤ m' + 1 by omega)
  omega

/-- `LatBasisW.alloc` is monotone. -/
theorem alloc_mono {m m' : ℕ} (hm : m ≤ m') : alloc m ≤ alloc m' := by
  unfold alloc
  have := Nat.mul_le_mul (show m + 1 ≤ m' + 1 by omega) (show m + 1 ≤ m' + 1 by omega)
  omega

/-- **The instruction bound is polynomial**: `time m ≤ 50 (P + 1)^2` for `m ≤ P`. -/
theorem time_le_poly {m P : ℕ} (hm : m ≤ P) : time m ≤ 50 * (P + 1) ^ 2 := by
  have h₁ := time_mono hm
  have h₂ : time P ≤ 50 * (P + 1) ^ 2 := by
    unfold time
    ring_nf
    omega
  omega

/-- **The memory bound is polynomial**: `alloc m ≤ 5 (P + 1)^2` for `m ≤ P`. -/
theorem alloc_le_poly {m P : ℕ} (hm : m ≤ P) : alloc m ≤ 5 * (P + 1) ^ 2 := by
  have h₁ := alloc_mono hm
  have h₂ : alloc P ≤ 5 * (P + 1) ^ 2 := by
    unfold alloc
    ring_nf
    omega
  omega

end LatBasisW

end ShortestVectorLIP.WordRAM
