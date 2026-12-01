import ShortestVectorLIP.WordRAM.FactorLA.PickW
import ShortestVectorLIP.WordRAM.LinAlg.Bareiss
import ShortestVectorLIP.Factoring.Resultant

/-!
# The Sylvester matrix of two integer lists on the word RAM

The resultant `R(f, f′)` of the first step of the factoring algorithm (3.5) of
Lenstra–Lenstra–Lovász [LLL82, §3] is computed at Level F as `|det|` of the Sylvester matrix by
Bareiss elimination (`Factoring.resAbs`, `Factoring/Resultant.lean`). This file builds the
Sylvester matrix `Factoring.sylTable f g m n` of two integer lists on the word RAM, as an integer
table (`IntTableAt`) ready for the word-RAM elimination `BareissElimColsW`. No numbered statement
of the paper is proved here.

## The program

`SylTableW.program` (30 registers; `PickW` runs in the bank `0, …, 9`): for integer lists `f` at
`pf` and `g` at `pg` (`IntListAt`) and the formal degrees `m`, `n` in `mm`, `nn`, it writes at the
frontier `F` the integer `0` (two cells), then at `F + 2` the table header `s, s` (`s = m + n`) and
the `s²` pointer cells, row by row. Entry `(i, j)` of `sylTable f g m n` is `sylEntry f g m n i j`,
which is `PickW.pick g j n i` for `j < m` and `PickW.pick f (j − m) m i` for `m ≤ j`
(`sylEntry_eq_pick_g`, `sylEntry_eq_pick_f`): every row is filled by two segments of cells, each
cell by one call of `PickW`. The entries are shared with the lists `f`, `g` and the integer `0`;
no other integer is written.

## Costs

The table of `s = m + n` rows costs at most `time m n = s (23 s + 16) + 18` instructions and
`alloc m n = s² + 4` cells.

## References

* [LLL82] A. K. Lenstra, H. W. Lenstra, Jr., L. Lovász, *Factoring polynomials with rational
  coefficients*, Math. Ann. 261 (1982), 515–534.
-/

namespace ShortestVectorLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword Cslib.LinearAlgebra ShortestVectorLIP.Factoring

namespace SylTableW

/-! ### Level-F facts -/

/-- The columns `j < m` of the Sylvester matrix are shifted copies of `g`. -/
theorem sylEntry_eq_pick_g (f g : List ℤ) {m : ℕ} (n i : ℕ) {j : ℕ} (hj : j < m) :
    sylEntry f g m n i j = PickW.pick g (j - 0) n i := by
  rw [sylEntry, ite_eq_left hj, PickW.pick, Nat.sub_zero]

/-- The columns `j ≥ m` of the Sylvester matrix are shifted copies of `f`. -/
theorem sylEntry_eq_pick_f (f g : List ℤ) {m : ℕ} (n i : ℕ) {j : ℕ} (hj : m ≤ j) :
    sylEntry f g m n i j = PickW.pick f (j - m) m i := by
  rw [sylEntry, ite_eq_right (by omega), PickW.pick]

/-- The entries of the Sylvester table. -/
theorem sylTable_entry_eq (f g : List ℤ) (m n : ℕ) {i j : ℕ} (hi : i < m + n) (hj : j < m + n) :
    (sylTable f g m n).entry i j = sylEntry f g m n i j :=
  Cslib.rowEntry_tabulateTable_of_lt _ hi hj

/-! ### The program -/

/-- The list of `PickW` (bank register `PickW.pl`). -/
abbrev pPl : Fin 30 := 0
/-- The length of `PickW` (bank register `PickW.len`). -/
abbrev pLen : Fin 30 := 1
/-- The offset of `PickW` (bank register `PickW.off`). -/
abbrev pOff : Fin 30 := 2
/-- The window width of `PickW` (bank register `PickW.lim`). -/
abbrev pLim : Fin 30 := 3
/-- The index of `PickW` (bank register `PickW.idx`). -/
abbrev pIdx : Fin 30 := 4
/-- The zero pointer of `PickW` (bank register `PickW.zp`). -/
abbrev pZp : Fin 30 := 5
/-- The pointer picked by `PickW` (bank register `PickW.val`). -/
abbrev pVal : Fin 30 := 6
/-- Input: the integer list `f` (preserved). -/
abbrev pf : Fin 30 := 10
/-- Input: the integer list `g` (preserved). -/
abbrev pg : Fin 30 := 11
/-- Input: the formal degree `m` (preserved). -/
abbrev mm : Fin 30 := 12
/-- Input: the formal degree `n` (preserved). -/
abbrev nn : Fin 30 := 13
/-- The frontier. -/
abbrev frontier : Fin 30 := 14
/-- Output: the address of the table. -/
abbrev res : Fin 30 := 15
/-- The address of the integer `0`. -/
abbrev zp : Fin 30 := 16
/-- The size `s = m + n`. -/
abbrev ss : Fin 30 := 17
/-- The row index `i`. -/
abbrev ii : Fin 30 := 18
/-- The column index `j`. -/
abbrev jj : Fin 30 := 19
/-- The address of the next pointer cell. -/
abbrev ptr : Fin 30 := 20
/-- Constant one. -/
abbrev one : Fin 30 := 21
/-- Constant zero. -/
abbrev zero : Fin 30 := 22
/-- The length of `f`. -/
abbrev lf : Fin 30 := 23
/-- The length of `g`. -/
abbrev lg : Fin 30 := 24
/-- Address scratch. -/
abbrev tmp : Fin 30 := 25
/-- The list of the current segment. -/
abbrev cl : Fin 30 := 26
/-- The length of the list of the current segment. -/
abbrev clen : Fin 30 := 27
/-- The window width of the current segment. -/
abbrev clim : Fin 30 := 28
/-- The first column of the current segment. -/
abbrev cbase : Fin 30 := 29

/-- A register at or above `10` is not one of the bank registers below `10`. -/
theorem ne_low {q i : Fin 30} (hq : 10 ≤ q.val) (hi : i.val < 10) : q ≠ i := by
  intro h
  rw [h] at hq
  omega

/-- One cell `(i, j)` of a segment: the pointer to `pick l (j − b) d i` in the cell `ptr`. -/
def cell : Code .standard 30 := ram[
  pPl ← cl; pLen ← clen; pOff ← jj - cbase; pLim ← clim; pIdx ← ii; pZp ← zp;
  ⟪PickW.program.rename (natBank (by norm_num))⟫;
  *ptr ← pVal; ptr ← ptr + one; jj ← jj + one ]

/-- One row `i`: the columns `j < m` (shifted copies of `g`), then `m ≤ j < m + n` (shifted
copies of `f`). -/
def row : Code .standard 30 := ram[
  jj ← #0; cl ← pg; clen ← lg; clim ← nn; cbase ← zero;
  while jj < mm do [ ⟪cell⟫ ];
  cl ← pf; clen ← lf; clim ← mm; cbase ← mm;
  while jj < ss do [ ⟪cell⟫ ];
  ii ← ii + one ]

/-- **The Sylvester matrix** `sylTable f g m n`: the integer `0` at the frontier, then the table
header and the pointer cells, row by row. -/
def program : Code .standard 30 := ram[
  one ← #1; zero ← #0; lf ← *pf; lg ← *pg; ss ← mm + nn;
  zp ← frontier; *zp ← zero; tmp ← zp + one; *tmp ← zero;
  res ← tmp + one; *res ← ss; tmp ← res + one; *tmp ← ss; ptr ← tmp + one;
  ii ← #0;
  while ii < ss do [ ⟪row⟫ ];
  frontier ← ptr ]

/-- The instruction bound for formal degrees `m`, `n`. -/
def time (m n : ℕ) : ℕ := (m + n) * (23 * (m + n) + 16) + 18

/-- The cells allocated for formal degrees `m`, `n`: the integer `0`, the header and the `(m + n)²`
pointer cells. -/
def alloc (m n : ℕ) : ℕ := (m + n) * (m + n) + 4

/-- The cells of the first `k` positions (row-major) hold pointers to the entries of the Sylvester
matrix, as integers of the memory `M₁` below `F + 2`. -/
def Filled (w : ℕ) (f g : List ℤ) (m n F : ℕ) (M₁ mem : ℕ → ℕ) (k : ℕ) : Prop :=
  ∀ i' j', j' < m + n → i' * (m + n) + j' < k →
    IntAt w M₁ (mem (F + 4 + (i' * (m + n) + j'))) (sylEntry f g m n i' j') (F + 2)

/-- The registers and memory that stay fixed while the table is filled. -/
def Base (f g : List ℤ) (A B m n F : ℕ) (M₁ : ℕ → ℕ) (y : Data 30) : Prop :=
  y.regs pf = A ∧ y.regs pg = B ∧ y.regs mm = m ∧ y.regs nn = n ∧ y.regs frontier = F ∧
    y.regs res = F + 2 ∧ y.regs zp = F ∧ y.regs ss = m + n ∧ y.regs one = 1 ∧ y.regs zero = 0 ∧
    y.regs lf = f.length ∧ y.regs lg = g.length ∧ ∀ a < F + 4, y.mem a = M₁ a

/-- The invariant of a segment of row `i`, for the list `l` at `C`, the window width `d` and the
first column `b ≤ j₀` of the segment, after the cells up to column `j`. -/
def SegInv (w : ℕ) (f g l : List ℤ) (A B m n F C d b j₀ i : ℕ) (M₁ : ℕ → ℕ) (j : ℕ)
    (y : Data 30) : Prop :=
  Base f g A B m n F M₁ y ∧ y.regs cl = C ∧ y.regs clen = l.length ∧ y.regs clim = d ∧
    y.regs cbase = b ∧ y.regs ii = i ∧ j₀ ≤ j ∧ y.regs ptr = F + 4 + (i * (m + n) + j) ∧
    Filled w f g m n F M₁ y.mem (i * (m + n) + j)

/-- **One cell** keeps the invariant of a segment whose cells are the picks of `l`. -/
theorem cell_step {w : ℕ} {f g l : List ℤ} {A B m n F C d b j₀ i N : ℕ} {M₁ : ℕ → ℕ}
    (hC : IntView w M₁ C l F) (hz₀ : M₁ F = 0) (hz₁ : M₁ (F + 1) = 0)
    (hfit : Fits w (F + alloc m n)) (hi : i < m + n) (hN : N ≤ m + n)
    (hseg : ∀ j, j₀ ≤ j → j < N → PickW.pick l (j - b) d i = sylEntry f g m n i j)
    (y : Data 30) (hy : SegInv w f g l A B m n F C d b j₀ i M₁ (y.regs jj) y)
    (hj : y.regs jj < N) :
    ∃ z, ExecWithin w cell y z 21 ∧ SegInv w f g l A B m n F C d b j₀ i M₁ (y.regs jj + 1) z ∧
      z.regs jj = y.regs jj + 1 := by
  obtain ⟨⟨hpf, hpg, hmm, hnn, hfr, hres, hzp, hss, hone, hzero, hlf, hlg, hM⟩, hcl, hclen, hclim,
    hcb, hii, hj₀, hptr, hfill⟩ := hy
  obtain ⟨j, hjv⟩ : ∃ j, y.regs jj = j := ⟨_, rfl⟩
  rw [hjv] at hj₀ hptr hfill hj ⊢
  unfold alloc at hfit
  have hs1 : i * (m + n) + j < (m + n) * (m + n) := by
    have := Nat.mul_le_mul_right (m + n) (show i + 1 ≤ m + n by omega)
    rw [Nat.add_mul, Nat.one_mul] at this
    omega
  have hsq : m + n ≤ (m + n) * (m + n) := Nat.le_mul_self _
  have h1 : Fits w 1 := hfit.of_le (by omega)
  have hfF : Fits w (F + 2) := hfit.of_le (by omega)
  have hfi : Fits w i := hfit.of_le (by omega)
  have hfjb : Fits w (j - b) := hfit.of_le (by omega)
  have hfp : Fits w (F + 4 + (i * (m + n) + j) + 1) := hfit.of_le (by omega)
  have hfj : Fits w (j + 1) := hfit.of_le (by omega)
  have hzero₂ : IntAt w y.mem F 0 (F + 2) :=
    intAt_zero_cells (by rw [hM F (by omega), hz₀]) (by rw [hM (F + 1) (by omega), hz₁]) le_rfl
  have hview : IntView w y.mem C l (F + 2) :=
    (hC.mono_mem fun a ha => hM a (by omega)).mono (by omega)
  unfold cell
  wram_exec [hcl, hclen, hjv, hcb, hclim, hii, hzp]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
  have ev : (y₁.comap (natBank (k := 10) (n := 30) (by norm_num))).regs PickW.off = j - b ∧
      (y₁.comap (natBank (k := 10) (n := 30) (by norm_num))).regs PickW.lim = d ∧
      (y₁.comap (natBank (k := 10) (n := 30) (by norm_num))).regs PickW.idx = i := by
    refine ⟨?_, ?_, ?_⟩
    · show y₁.regs pOff = j - b
      subst hy₁; wram_simp [hjv, hcb]
    · show y₁.regs pLim = d
      subst hy₁; wram_simp [hclim]
    · show y₁.regs pIdx = i
      subst hy₁; wram_simp [hii]
  have hcall := PickW.exec (w := w) (y₁.comap (natBank (k := 10) (n := 30) (by norm_num)))
    (l := l) (F := F + 2)
    (by show IntView w y₁.mem (y₁.regs pPl) l (F + 2); rw [em₁]; subst hy₁; wram_simp [hcl]
        exact hview)
    (by show y₁.regs pLen = l.length; subst hy₁; wram_simp [hclen])
    (by show IntAt w y₁.mem (y₁.regs pZp) 0 (F + 2); rw [em₁]; subst hy₁; wram_simp [hzp]
        exact hzero₂)
    hfF h1 (by rw [ev.2.2]; exact hfi)
  rw [ev.1, ev.2.1, ev.2.2] at hcall
  wram_call hcall renamed (natBank_injective _) with y₂ ⟨⟨hval₂, hmem₂, -, -⟩, hout₂⟩
  obtain ⟨V, hV⟩ : ∃ V, y₂.regs pVal = V := ⟨_, rfl⟩
  replace hval₂ : IntAt w y₂.mem V (PickW.pick l (j - b) d i) (F + 2) := hV ▸ hval₂
  have g₂ : ∀ q : Fin 30, 10 ≤ q.val → y₂.regs q = y.regs q := fun q hq => by
    rw [hout₂ q (natBank_ne _ hq)]
    subst hy₁
    have c₁ : q ≠ pPl := ne_low hq (by decide)
    have c₂ : q ≠ pLen := ne_low hq (by decide)
    have c₃ : q ≠ pOff := ne_low hq (by decide)
    have c₄ : q ≠ pLim := ne_low hq (by decide)
    have c₅ : q ≠ pIdx := ne_low hq (by decide)
    have c₆ : q ≠ pZp := ne_low hq (by decide)
    wram_simp
  have hm₂ : y₂.mem = y.mem := hmem₂.trans em₁
  have k₂ : y₂.regs ptr = F + 4 + (i * (m + n) + j) ∧ y₂.regs one = 1 ∧ y₂.regs jj = j := by
    refine ⟨?_, ?_, ?_⟩ <;> rw [g₂ _ (by decide)]
    · exact hptr
    · exact hone
    · exact hjv
  obtain ⟨k₂ptr, k₂one, k₂jj⟩ := k₂
  have hVF : V < F + 2 := hval₂.lt
  have hfV : Fits w V := hfit.of_le (by omega)
  wram_exec [k₂ptr, hV, k₂one, k₂jj]
  refine ⟨?_, by wram_simp⟩
  have hreg (q : Fin 30) (hq : 10 ≤ q.val := by decide) (b₁ : q ≠ ptr := by decide)
      (b₂ : q ≠ jj := by decide) : (((y₂.write (F + 4 + (i * (m + n) + j)) V).set ptr
        (F + 4 + (i * (m + n) + j) + 1)).set jj (j + 1)).regs q = y.regs q := by
    wram_simp
    exact g₂ q hq
  refine ⟨⟨by rw [hreg pf, hpf], by rw [hreg pg, hpg], by rw [hreg mm, hmm], by rw [hreg nn, hnn],
    by rw [hreg frontier, hfr], by rw [hreg res, hres], by rw [hreg zp, hzp],
    by rw [hreg ss, hss], by rw [hreg one, hone], by rw [hreg zero, hzero],
    by rw [hreg lf, hlf], by rw [hreg lg, hlg], fun a ha => ?_⟩,
    by rw [hreg cl, hcl], by rw [hreg clen, hclen], by rw [hreg clim, hclim],
    by rw [hreg cbase, hcb], by rw [hreg ii, hii], by omega, by wram_simp; omega, ?_⟩
  · wram_simp
    rw [hm₂, hM a ha]
  · intro i' j' hj' hk
    wram_simp
    simp only [Data.write_mem]
    by_cases he : i' * (m + n) + j' = i * (m + n) + j
    · rw [he, Function.update_self]
      have hii' : i' = i ∧ j' = j := by
        have key : ∀ a c : ℕ, c < m + n → (a * (m + n) + c) / (m + n) = a ∧
            (a * (m + n) + c) % (m + n) = c := by
          intro a c hc
          refine ⟨?_, ?_⟩
          · rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hc,
              Nat.zero_add]
          · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc]
        have h1 := key i' j' hj'
        have h2 := key i j (by omega)
        rw [he] at h1
        exact ⟨h1.1.symm.trans h2.1, h1.2.symm.trans h2.2⟩
      rw [hii'.1, hii'.2, ← hseg j hj₀ hj]
      exact hval₂.mono_mem fun a ha => by rw [hm₂, hM a (by omega)]
    · rw [Function.update_of_ne (by omega), hm₂]
      exact hfill i' j' hj' (by omega)

/-- The invariant of the loop over the rows, after `i` rows. -/
def RowInv (w : ℕ) (f g : List ℤ) (A B m n F : ℕ) (M₁ : ℕ → ℕ) (i : ℕ) (y : Data 30) : Prop :=
  Base f g A B m n F M₁ y ∧ y.regs ii = i ∧ y.regs ptr = F + 4 + i * (m + n) ∧
    Filled w f g m n F M₁ y.mem (i * (m + n))

/-- **One row** keeps the invariant. -/
theorem row_step {w : ℕ} {f g : List ℤ} {A B m n F : ℕ} {M₁ : ℕ → ℕ}
    (hA : IntView w M₁ A f F) (hB : IntView w M₁ B g F) (hz₀ : M₁ F = 0) (hz₁ : M₁ (F + 1) = 0)
    (hfit : Fits w (F + alloc m n)) (y : Data 30)
    (hy : RowInv w f g A B m n F M₁ (y.regs ii) y) (hi : y.regs ii < m + n) :
    ∃ z, ExecWithin w row y z (23 * (m + n) + 14) ∧ RowInv w f g A B m n F M₁ (y.regs ii + 1) z ∧
      z.regs ii = y.regs ii + 1 := by
  obtain ⟨⟨hpf, hpg, hmm, hnn, hfr, hres, hzp, hss, hone, hzero, hlf, hlg, hM⟩, hii, hptr,
    hfill⟩ := hy
  obtain ⟨i, hiv⟩ : ∃ i, y.regs ii = i := ⟨_, rfl⟩
  rw [hiv] at hi hptr hfill ⊢
  have hfit' : Fits w (F + ((m + n) * (m + n) + 4)) := hfit
  have hsq : m + n ≤ (m + n) * (m + n) := Nat.le_mul_self _
  have h1 : Fits w 1 := hfit'.of_le (by omega)
  have hfi : Fits w (i + 1) := hfit'.of_le (by omega)
  unfold row
  wram_exec [hpg, hlg, hnn, hzero]
  refine WP.name fun y₁ hy₁ => ?_
  have r₁ : ∀ q : Fin 30, q ≠ jj → q ≠ cl → q ≠ clen → q ≠ clim → q ≠ cbase →
      y₁.regs q = y.regs q := by
    intro q b₁ b₂ b₃ b₄ b₅
    subst hy₁
    wram_simp
  have m₁ : y₁.mem = y.mem := by subst hy₁; rfl
  have hj₁ : y₁.regs jj = 0 := by subst hy₁; wram_simp
  have hcl₁ : y₁.regs cl = B := by subst hy₁; wram_simp [hpg]
  have hclen₁ : y₁.regs clen = g.length := by subst hy₁; wram_simp [hlg]
  have hclim₁ : y₁.regs clim = n := by subst hy₁; wram_simp [hnn]
  have hcb₁ : y₁.regs cbase = 0 := by subst hy₁; wram_simp [hzero]
  have hI₁ : SegInv w f g g A B m n F B n 0 0 i M₁ (y₁.regs jj) y₁ := by
    rw [hj₁]
    refine ⟨⟨by rw [r₁ pf (by decide) (by decide) (by decide) (by decide) (by decide), hpf],
      by rw [r₁ pg (by decide) (by decide) (by decide) (by decide) (by decide), hpg],
      by rw [r₁ mm (by decide) (by decide) (by decide) (by decide) (by decide), hmm],
      by rw [r₁ nn (by decide) (by decide) (by decide) (by decide) (by decide), hnn],
      by rw [r₁ frontier (by decide) (by decide) (by decide) (by decide) (by decide), hfr],
      by rw [r₁ res (by decide) (by decide) (by decide) (by decide) (by decide), hres],
      by rw [r₁ zp (by decide) (by decide) (by decide) (by decide) (by decide), hzp],
      by rw [r₁ ss (by decide) (by decide) (by decide) (by decide) (by decide), hss],
      by rw [r₁ one (by decide) (by decide) (by decide) (by decide) (by decide), hone],
      by rw [r₁ zero (by decide) (by decide) (by decide) (by decide) (by decide), hzero],
      by rw [r₁ lf (by decide) (by decide) (by decide) (by decide) (by decide), hlf],
      by rw [r₁ lg (by decide) (by decide) (by decide) (by decide) (by decide), hlg],
      fun a ha => by rw [m₁, hM a ha]⟩, hcl₁, hclen₁, hclim₁, hcb₁,
      by rw [r₁ ii (by decide) (by decide) (by decide) (by decide) (by decide), hiv], le_rfl,
      by rw [r₁ ptr (by decide) (by decide) (by decide) (by decide) (by decide), hptr]; omega,
      by rw [m₁, Nat.add_zero]; exact hfill⟩
  obtain ⟨y₂, hy₂, hI₂, hjy₂⟩ := ExecWithin.loop_count (index := jj) (limit := mm) (N := m)
    (T := 21) (body := cell) (fun j y => SegInv w f g g A B m n F B n 0 0 i M₁ j y)
    (fun y hy => hy.1.2.2.1)
    (fun y hy hj => cell_step hB hz₀ hz₁ hfit hi (by omega)
      (fun j _ hj => (sylEntry_eq_pick_g f g n i hj).symm) y hy hj) (by omega) hI₁
  rw [hj₁, Nat.sub_zero] at hy₂
  refine WP.of_execWithin hy₂ ?_
  obtain ⟨⟨hpf₂, hpg₂, hmm₂, hnn₂, hfr₂, hres₂, hzp₂, hss₂, hone₂, hzero₂, hlf₂, hlg₂, hM₂⟩, -, -,
    -, -, hii₂, -, hptr₂, hfill₂⟩ := hI₂
  wram_exec [hpf₂, hlf₂, hmm₂]
  refine WP.name fun y₃ hy₃ => ?_
  have r₃ : ∀ q : Fin 30, q ≠ cl → q ≠ clen → q ≠ clim → q ≠ cbase → y₃.regs q = y₂.regs q := by
    intro q b₂ b₃ b₄ b₅
    subst hy₃
    wram_simp
  have m₃ : y₃.mem = y₂.mem := by subst hy₃; rfl
  have hj₃ : y₃.regs jj = m := by
    rw [r₃ jj (by decide) (by decide) (by decide) (by decide), hjy₂]
  have hcl₃ : y₃.regs cl = A := by subst hy₃; wram_simp [hpf₂]
  have hclen₃ : y₃.regs clen = f.length := by subst hy₃; wram_simp [hlf₂]
  have hclim₃ : y₃.regs clim = m := by subst hy₃; wram_simp [hmm₂]
  have hcb₃ : y₃.regs cbase = m := by subst hy₃; wram_simp [hmm₂]
  have hI₃ : SegInv w f g f A B m n F A m m m i M₁ (y₃.regs jj) y₃ := by
    rw [hj₃]
    refine ⟨⟨by rw [r₃ pf (by decide) (by decide) (by decide) (by decide), hpf₂],
      by rw [r₃ pg (by decide) (by decide) (by decide) (by decide), hpg₂],
      by rw [r₃ mm (by decide) (by decide) (by decide) (by decide), hmm₂],
      by rw [r₃ nn (by decide) (by decide) (by decide) (by decide), hnn₂],
      by rw [r₃ frontier (by decide) (by decide) (by decide) (by decide), hfr₂],
      by rw [r₃ res (by decide) (by decide) (by decide) (by decide), hres₂],
      by rw [r₃ zp (by decide) (by decide) (by decide) (by decide), hzp₂],
      by rw [r₃ ss (by decide) (by decide) (by decide) (by decide), hss₂],
      by rw [r₃ one (by decide) (by decide) (by decide) (by decide), hone₂],
      by rw [r₃ zero (by decide) (by decide) (by decide) (by decide), hzero₂],
      by rw [r₃ lf (by decide) (by decide) (by decide) (by decide), hlf₂],
      by rw [r₃ lg (by decide) (by decide) (by decide) (by decide), hlg₂],
      fun a ha => by rw [m₃, hM₂ a ha]⟩, hcl₃, hclen₃, hclim₃, hcb₃,
      by rw [r₃ ii (by decide) (by decide) (by decide) (by decide), hii₂], le_rfl,
      by rw [r₃ ptr (by decide) (by decide) (by decide) (by decide), hptr₂],
      by rw [m₃]; exact hfill₂⟩
  obtain ⟨y₄, hy₄, hI₄, hjy₄⟩ := ExecWithin.loop_count (index := jj) (limit := ss) (N := m + n)
    (T := 21) (body := cell) (fun j y => SegInv w f g f A B m n F A m m m i M₁ j y)
    (fun y hy => hy.1.2.2.2.2.2.2.2.1)
    (fun y hy hj => cell_step hA hz₀ hz₁ hfit hi le_rfl
      (fun j hj₀ _ => (sylEntry_eq_pick_f f g n i hj₀).symm) y hy hj) (by omega) hI₃
  rw [hj₃, show m + n - m = n by omega] at hy₄
  refine WP.of_execWithin hy₄ ?_
  obtain ⟨⟨hpf₄, hpg₄, hmm₄, hnn₄, hfr₄, hres₄, hzp₄, hss₄, hone₄, hzero₄, hlf₄, hlg₄, hM₄⟩, -, -,
    -, -, hii₄, -, hptr₄, hfill₄⟩ := hI₄
  wram_exec [hii₄, hone₄]
  refine ⟨?_, by wram_simp⟩
  have e : i * (m + n) + (m + n) = (i + 1) * (m + n) := by ring
  have r₅ : ∀ q : Fin 30, q ≠ ii → (y₄.set ii (i + 1)).regs q = y₄.regs q := by
    intro q b
    wram_simp
  exact ⟨⟨by rw [r₅ pf (by decide), hpf₄], by rw [r₅ pg (by decide), hpg₄],
    by rw [r₅ mm (by decide), hmm₄], by rw [r₅ nn (by decide), hnn₄],
    by rw [r₅ frontier (by decide), hfr₄], by rw [r₅ res (by decide), hres₄],
    by rw [r₅ zp (by decide), hzp₄], by rw [r₅ ss (by decide), hss₄],
    by rw [r₅ one (by decide), hone₄], by rw [r₅ zero (by decide), hzero₄],
    by rw [r₅ lf (by decide), hlf₄], by rw [r₅ lg (by decide), hlg₄], hM₄⟩,
    by wram_simp, by rw [r₅ ptr (by decide), hptr₄, e], by rw [← e]; exact hfill₄⟩

/-- **The Sylvester matrix on the word RAM.** For integer lists `f` at `pf` and `g` at `pg`
(`IntListAt`) below the frontier `F` and the formal degrees `m`, `n` in `mm`, `nn`, the program
writes the integer `0` at `F` and the table `sylTable f g m n` (`IntTableAt`) at `F + 2`, whose
entries are shared with `f`, `g` and that `0`; it leaves `F + 2` in `res` and sets the frontier to
`F + alloc m n`, within `time m n` instructions. Memory below `F` and the input registers are
unchanged. -/
theorem exec {w : ℕ} (x : Data 30) {f g : List ℤ} {m n F : ℕ}
    (hf : x.regs frontier = F) (hpf : IntListAt w x.mem (x.regs pf) f F)
    (hpg : IntListAt w x.mem (x.regs pg) g F) (hm : x.regs mm = m) (hn : x.regs nn = n)
    (hfit : Fits w (F + alloc m n)) :
    ∃ y, ExecWithin w program x y (time m n) ∧ y.regs res = F + 2 ∧
      IntTableAt w y.mem (F + 2) (sylTable f g m n) (y.regs frontier) ∧
      y.regs frontier = F + alloc m n ∧ (∀ a < F, y.mem a = x.mem a) ∧
      y.regs pf = x.regs pf ∧ y.regs pg = x.regs pg ∧ y.regs mm = m ∧ y.regs nn = n := by
  obtain ⟨A, hA⟩ : ∃ A, x.regs pf = A := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, x.regs pg = B := ⟨_, rfl⟩
  rw [hA] at hpf ⊢
  rw [hB] at hpg ⊢
  have hfit' : Fits w (F + ((m + n) * (m + n) + 4)) := hfit
  have h1 : Fits w 1 := hfit'.of_le (by omega)
  have hAF := hpf.1
  have hBF := hpg.1
  have hfs : Fits w (m + n) := hfit'.of_le (by
    have := Nat.le_mul_self (m + n)
    omega)
  have hf3 : Fits w (F + 3) := hfit'.of_le (by omega)
  have hf4 : Fits w (F + 4) := hfit'.of_le (by omega)
  have hmA : x.mem A = f.length := hpf.2.1
  have hmB : x.mem B = g.length := hpg.2.1
  unfold program
  wram_exec [hA, hB, hmA, hmB, hm, hn, hf]
  refine WP.name fun x₀ hx₀ => ?_
  have hM₀ : ∀ a < F, x₀.mem a = x.mem a := fun a ha => by
    subst hx₀
    wram_simp
  have hz₀ : x₀.mem F = 0 := by
    subst hx₀
    wram_simp
  have hz₁ : x₀.mem (F + 1) = 0 := by
    subst hx₀
    wram_simp
  have hh₀ : x₀.mem (F + 2) = m + n := by
    subst hx₀
    wram_simp
  have hh₁ : x₀.mem (F + 3) = m + n := by
    subst hx₀
    wram_simp
  have hAv : IntView w x₀.mem A f F := (hpf.toView).mono_mem hM₀
  have hBv : IntView w x₀.mem B g F := (hpg.toView).mono_mem hM₀
  have hI₀ : RowInv w f g A B m n F x₀.mem (x₀.regs ii) x₀ := by
    have hi₀ : x₀.regs ii = 0 := by subst hx₀; wram_simp
    rw [hi₀]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun a _ => rfl⟩, hi₀, ?_, ?_⟩
    all_goals first
      | (subst hx₀; wram_simp [hA, hB, hm, hn, hf, hmA, hmB]; done)
      | (subst hx₀; wram_simp [hA, hB, hm, hn, hf, hmA, hmB]; omega)
      | (intro i' j' _ hk; simp at hk)
  have hi₀ : x₀.regs ii = 0 := by subst hx₀; wram_simp
  obtain ⟨y, hy, hyI, -⟩ := ExecWithin.loop_count (index := ii) (limit := ss) (N := m + n)
    (T := 23 * (m + n) + 14) (body := row) (fun i y => RowInv w f g A B m n F x₀.mem i y)
    (fun y hy => hy.1.2.2.2.2.2.2.2.1)
    (fun y hy hi => row_step hAv hBv hz₀ hz₁ hfit y hy hi) (by omega) hI₀
  rw [hi₀, Nat.sub_zero] at hy
  refine WP.of_execWithin hy ?_
  obtain ⟨⟨hpf', hpg', hmm', hnn', hfr', hres', hzp', hss', -, -, -, -, hM'⟩, -, hptr',
    hfill'⟩ := hyI
  wram_exec [hptr']
  have hT : (m + n) * (23 * (m + n) + 14 + 2) + 2 + 15 + 1 ≤ time m n := by
    unfold time
    ring_nf
    omega
  refine ⟨by omega, by wram_simp [hres'], ?_, (by wram_simp; unfold alloc; ring),
    (fun a ha => by wram_simp; rw [hM' a (by omega), hM₀ a ha]),
    by wram_simp [hpf'], by wram_simp [hpg'], by wram_simp [hmm'], by wram_simp [hnn']⟩
  wram_simp
  refine ⟨sylTable_wellFormed f g m n, ?_, ?_, ?_, fun i hi j hj => ?_⟩
  · show F + 2 + 2 + (m + n) * (m + n) ≤ F + 4 + (m + n) * (m + n)
    omega
  · show y.mem (F + 2) = m + n
    rw [hM' _ (by omega), hh₀]
  · show y.mem (F + 2 + 1) = m + n
    rw [hM' _ (by omega), hh₁]
  · have hi' : i < m + n := hi
    have hj' : j < m + n := hj
    rw [show (sylTable f g m n).numCols = m + n from rfl, sylTable_entry_eq f g m n hi' hj',
      show F + 2 + 2 + (i * (m + n) + j) = F + 4 + (i * (m + n) + j) by omega]
    have hk : i * (m + n) + j < (m + n) * (m + n) := by
      have := Nat.mul_le_mul_right (m + n) (show i + 1 ≤ m + n by omega)
      rw [Nat.add_mul, Nat.one_mul] at this
      omega
    exact ((hfill' i j hj' hk).mono_mem fun a ha => hM' a (by omega)).mono (by omega)

/-- `SylTableW.exec` on renamed registers. -/
theorem exec_rename {r w : ℕ} (g' : Fin 30 → Fin r) (hg : g'.Injective) (x : Data r)
    {f g : List ℤ} {m n F : ℕ} (hf : x.regs (g' frontier) = F)
    (hpf : IntListAt w x.mem (x.regs (g' pf)) f F) (hpg : IntListAt w x.mem (x.regs (g' pg)) g F)
    (hm : x.regs (g' mm) = m) (hn : x.regs (g' nn) = n) (hfit : Fits w (F + alloc m n)) :
    ∃ y, ExecWithin w (program.rename g') x y (time m n) ∧ y.regs (g' res) = F + 2 ∧
      IntTableAt w y.mem (F + 2) (sylTable f g m n) (y.regs (g' frontier)) ∧
      y.regs (g' frontier) = F + alloc m n ∧ (∀ a < F, y.mem a = x.mem a) ∧
      y.regs (g' pf) = x.regs (g' pf) ∧ y.regs (g' pg) = x.regs (g' pg) ∧ y.regs (g' mm) = m ∧
      y.regs (g' nn) = n ∧ ∀ j, (∀ i, g' i ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec (x.comap g') hf hpf hpg hm hn hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, hframe⟩

end SylTableW

end ShortestVectorLIP.WordRAM
