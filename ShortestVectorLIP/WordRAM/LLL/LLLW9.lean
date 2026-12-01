import ShortestVectorLIP.WordRAM.LLL.LLLW8

/-!
# The integral reduction algorithm on the word RAM, IX: the tables and the number of passes

The first two parts of the integral version of the basis reduction algorithm of [LLL82, §1] on the
word RAM (`LLLIntW`, `160` registers): from an input basis `z` (an `n × m` integer table,
`IntMatTableAt`), `tables` lays out the tables of `initTables z 0` at the frontier, and `bound`
computes `maxNormSq z`, its bit length `L = ⌊log₂ (maxNormSq z)⌋ + 1` and the number of passes
`lllFuel n (maxNormSq z)`. It proves no numbered lemma of the paper.

## Memory layout

With `f` the frontier on entry (the input table and its integers lie below `f`):

* `f`: the integer `0` (cells `0, 0`); `f + 2`: the integer `1` (cells `0, 1, 1`);
* `Pb = f + 5`: the basis table, the header `n, m` and `n m` pointers (`Pb + 2 + i m + c`), copied
  from the input table, so that it points to the input integers;
* `Pl = Pb + 2 + n m`: the `λ` table, the header `n, n` and `n²` pointers to `0` (`Pl + 2 + i n + j`);
* `Pd = Pl + 2 + n²`: the `d` vector, the header `n + 1` and `n + 1` pointers to `1` (`Pd + 1 + l`);
* the table region is `[lo, hi) = [f + 5, Pd + n + 2)`, and the frontier moves to `hi`.

The tables are updated in place afterwards: every new integer lies at or above `hi`, and the
integers below `lo` (the input and the two constants) are never written (`IntOut`, `TabsAt`).

## Registers

The banks hold `ArrayCopy` and `NatBitLen` (`0, …`), `LLLFillW` (`0, …, 79`), `LLLMaxNormW` and
`LLLInitW` (`0, …, 104`) and `LLLStepW` (`0, …, 129`); the registers of the program are `130, …`.
-/

namespace ShortestVectorLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword Cslib.LinearAlgebra ShortestVectorLIP.LLL

namespace LLLIntW

/-- The source of `ArrayCopy` (bank register `ArrayCopy.src`). -/
abbrev cSrc : Fin 160 := 0
/-- The destination of `ArrayCopy` (bank register `ArrayCopy.dst`). -/
abbrev cDst : Fin 160 := 1
/-- The length of `ArrayCopy` (bank register `ArrayCopy.len`). -/
abbrev cLen : Fin 160 := 2
/-- The block of `NatBitLen` (bank register `NatBitLen.pa`). -/
abbrev lPa : Fin 160 := 0
/-- The half width of `NatBitLen` (bank register `NatBitLen.half`). -/
abbrev lHalf : Fin 160 := 1
/-- The bit length of `NatBitLen` (bank register `NatBitLen.out`). -/
abbrev lOut : Fin 160 := 2
/-- The destination of `LLLFillW` (bank register `LLLFillW.dst`). -/
abbrev fDst : Fin 160 := 64
/-- The length of `LLLFillW` (bank register `LLLFillW.len`). -/
abbrev fLen : Fin 160 := 65
/-- The value of `LLLFillW` (bank register `LLLFillW.val`). -/
abbrev fVal : Fin 160 := 66
/-- `LLLMaxNormW.pbt` / `LLLInitW.pbt` (bank register `80`). -/
abbrev mPbt : Fin 160 := 80
/-- `LLLInitW.plt` (bank register `81`). -/
abbrev mPlt : Fin 160 := 81
/-- `LLLInitW.pdc` (bank register `82`). -/
abbrev mPdc : Fin 160 := 82
/-- `LLLMaxNormW.mm` / `LLLInitW.mm` (bank register `83`). -/
abbrev mMm : Fin 160 := 83
/-- `LLLMaxNormW.nn` / `LLLInitW.nn` (bank register `84`). -/
abbrev mNn : Fin 160 := 84
/-- `LLLMaxNormW.beta` / `LLLInitW.beta` (bank register `85`). -/
abbrev mBeta : Fin 160 := 85
/-- `LLLInitW.half` (bank register `86`). -/
abbrev mHalf : Fin 160 := 86
/-- `LLLMaxNormW.frontier` / `LLLInitW.frontier` (bank register `87`). -/
abbrev mFrontier : Fin 160 := 87
/-- `LLLMaxNormW.pz0` / `LLLInitW.pz0` (bank register `88`). -/
abbrev mPz0 : Fin 160 := 88
/-- `LLLMaxNormW.pone` (bank register `98`). -/
abbrev mPone : Fin 160 := 98
/-- `LLLMaxNormW.res` (bank register `101`). -/
abbrev mRes : Fin 160 := 101
/-- `LLLStepW.pbt` (bank register `105`). -/
abbrev sPbt : Fin 160 := 105
/-- `LLLStepW.plt` (bank register `106`). -/
abbrev sPlt : Fin 160 := 106
/-- `LLLStepW.pdc` (bank register `107`). -/
abbrev sPdc : Fin 160 := 107
/-- `LLLStepW.mm` (bank register `108`). -/
abbrev sMm : Fin 160 := 108
/-- `LLLStepW.nn` (bank register `109`). -/
abbrev sNn : Fin 160 := 109
/-- `LLLStepW.kk` (bank register `110`). -/
abbrev sKk : Fin 160 := 110
/-- `LLLStepW.beta` (bank register `111`). -/
abbrev sBeta : Fin 160 := 111
/-- `LLLStepW.half` (bank register `112`). -/
abbrev sHalf : Fin 160 := 112
/-- `LLLStepW.frontier` (bank register `113`). -/
abbrev sFrontier : Fin 160 := 113
/-- Input: the address of the input table (preserved). -/
abbrev ptab : Fin 160 := 130
/-- Input: the radix `2 ^ (w / 2)` (preserved). -/
abbrev beta : Fin 160 := 131
/-- Input: the half width `w / 2` (preserved). -/
abbrev half : Fin 160 := 132
/-- Output: the address of the reduced basis. -/
abbrev res : Fin 160 := 133
/-- The frontier. -/
abbrev frontier : Fin 160 := 134
/-- Constant one. -/
abbrev one : Fin 160 := 135
/-- Constant zero. -/
abbrev zero : Fin 160 := 136
/-- Constant two. -/
abbrev two : Fin 160 := 137
/-- Constant three. -/
abbrev three : Fin 160 := 138
/-- Constant four. -/
abbrev four : Fin 160 := 139
/-- Constant five. -/
abbrev five : Fin 160 := 140
/-- The number `n` of rows. -/
abbrev nn : Fin 160 := 141
/-- The number `m` of columns. -/
abbrev mm : Fin 160 := 142
/-- `n + 1`. -/
abbrev n1 : Fin 160 := 143
/-- `n m`. -/
abbrev nm : Fin 160 := 144
/-- Scratch. -/
abbrev tmp : Fin 160 := 145
/-- The pointer to the integer `0`. -/
abbrev p0 : Fin 160 := 146
/-- The pointer to the integer `1`. -/
abbrev p1 : Fin 160 := 147
/-- Address scratch. -/
abbrev addr : Fin 160 := 148
/-- `Pb`, the basis table. -/
abbrev pb : Fin 160 := 149
/-- `Pb + 2`. -/
abbrev pbx : Fin 160 := 150
/-- `Pl`, the `λ` table. -/
abbrev pl : Fin 160 := 151
/-- `Pl + 2`. -/
abbrev plx : Fin 160 := 152
/-- `Pd`, the `d` vector. -/
abbrev pd : Fin 160 := 153
/-- `Pd + 1`. -/
abbrev pdx : Fin 160 := 154
/-- The pointer to `maxNormSq z`. -/
abbrev pB : Fin 160 := 155
/-- `L = ⌊log₂ (maxNormSq z)⌋ + 1`. -/
abbrev lb : Fin 160 := 156
/-- The number of passes `lllFuel n (maxNormSq z)`. -/
abbrev fuel : Fin 160 := 157
/-- The passes run so far. -/
abbrev cnt : Fin 160 := 158
/-- The subscript `k`. -/
abbrev kk : Fin 160 := 159

/-! ### The tables of `initTables z 0` -/

/-- The constants, the headers and the addresses of the tables. -/
def consts : Code .standard 160 := ram[
  one ← #1; zero ← #0; two ← #2; three ← #3; four ← #4; five ← #5;
  nn ← *ptab; addr ← ptab + one; mm ← *addr; n1 ← nn + one; nm ← nn * mm; tmp ← nn * nn;
  p0 ← frontier; *p0 ← zero; addr ← p0 + one; *addr ← zero;
  p1 ← p0 + two; *p1 ← zero; addr ← p0 + three; *addr ← one; addr ← p0 + four; *addr ← one;
  pb ← p0 + five; *pb ← nn; addr ← pb + one; *addr ← mm; pbx ← pb + two;
  pl ← pbx + nm; *pl ← nn; addr ← pl + one; *addr ← nn; plx ← pl + two;
  pd ← plx + tmp; *pd ← n1; pdx ← pd + one; frontier ← pdx + n1 ]

/-- The basis pointers, copied from the input table (`ArrayCopy`). -/
def copyPart : Code .standard 160 := ram[
  cSrc ← ptab + two; cDst ← pbx; cLen ← nm;
  ⟪ArrayCopy.program.rename (natBank (by norm_num))⟫ ]

/-- The pointers of `λ` to `0` and of `d` to `1` (`LLLFillW`). -/
def fillPart : Code .standard 160 := ram[
  fDst ← plx; fLen ← tmp; fVal ← p0;
  ⟪LLLFillW.program.rename (natBank (by norm_num))⟫;
  fDst ← pdx; fLen ← n1; fVal ← p1;
  ⟪LLLFillW.program.rename (natBank (by norm_num))⟫ ]

/-- **The tables of `initTables z 0`**: `consts`, the basis pointers copied from the input table,
and the pointers of `λ` to `0` and of `d` to `1`. -/
def tables : Code .standard 160 := ram[ ⟪consts⟫; ⟪copyPart⟫; ⟪fillPart⟫ ]

/-- The cells of the constants and the tables. -/
def tablesAlloc (n m : ℕ) : ℕ := n * m + n * n + n + 11

/-- The instruction bound of `tables`. -/
def tablesTime (n m : ℕ) : ℕ := 7 * (n * m) + 5 * (n * n) + 5 * n + 80

/-- `consts` writes the constants and the headers. -/
theorem consts_exec {w : ℕ} (x : Data 160) {pT f n m : ℕ} (hpT : x.regs ptab = pT)
    (hf : x.regs frontier = f) (hn : x.mem pT = n) (hm : x.mem (pT + 1) = m) (hpTf : pT + 2 ≤ f)
    (hfit : ∀ v, v ≤ f + (n * m + n * n + n + 11) → Fits w v) :
    ∃ y, ExecWithin w consts x y 40 ∧
      y.regs one = 1 ∧ y.regs two = 2 ∧ y.regs nn = n ∧ y.regs mm = m ∧ y.regs n1 = n + 1 ∧
      y.regs nm = n * m ∧ y.regs tmp = n * n ∧ y.regs p0 = f ∧ y.regs p1 = f + 2 ∧
      y.regs pb = f + 5 ∧ y.regs pbx = f + 7 ∧ y.regs plx = f + 9 + n * m ∧
      y.regs pdx = f + 10 + n * m + n * n ∧ y.regs frontier = f + (n * m + n * n + n + 11) ∧
      y.regs beta = x.regs beta ∧ y.regs half = x.regs half ∧ y.regs ptab = x.regs ptab ∧
      y.mem f = 0 ∧ y.mem (f + 1) = 0 ∧ y.mem (f + 2) = 0 ∧ y.mem (f + 3) = 1 ∧
      y.mem (f + 4) = 1 ∧ y.mem (f + 5) = n ∧ y.mem (f + 6) = m ∧ y.mem (f + 7 + n * m) = n ∧
      y.mem (f + 8 + n * m) = n ∧ y.mem (f + 9 + n * m + n * n) = n + 1 ∧
      ∀ a < f, y.mem a = x.mem a := by
  unfold consts
  wram_exec [hpT, hf, hn, hm, hfit]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, fun a ha => ?_⟩ <;> wram_simp <;> omega

/-- **The copy of the basis pointers**: `k` words from `pT + 2` to `d ≥ pT + 2 + k`. -/
private theorem copyPart_exec {w : ℕ} (x : Data 160) {pT d k : ℕ} (hpT : x.regs ptab = pT)
    (htwo : x.regs two = 2) (hpbx : x.regs pbx = d) (hnm : x.regs nm = k) (h1 : Fits w 1)
    (hf₀ : Fits w (pT + 2)) (hfs : Fits w (pT + 2 + k)) (hfd : Fits w (d + k))
    (hdisj : pT + 2 + k ≤ d) :
    ∃ y, ExecWithin w copyPart x y (7 * k + 7) ∧
      y.mem = ArrayCopy.copyPrefix x.mem (pT + 2) d k ∧
      ∀ q : Fin 160, 7 ≤ q.val → y.regs q = x.regs q := by
  unfold copyPart
  wram_exec [hpT, htwo, hpbx, hnm]
  refine WP.name fun x₁ hx₁ => ?_
  have hs' : (x₁.comap (natBank (k := 7) (n := 160) (by norm_num))).regs ArrayCopy.src =
      pT + 2 := by show x₁.regs cSrc = _; subst hx₁; wram_simp
  have hd' : (x₁.comap (natBank (k := 7) (n := 160) (by norm_num))).regs ArrayCopy.dst = d := by
    show x₁.regs cDst = _; subst hx₁; wram_simp
  have hk' : (x₁.comap (natBank (k := 7) (n := 160) (by norm_num))).regs ArrayCopy.len = k := by
    show x₁.regs cLen = _; subst hx₁; wram_simp
  have hm₁ : x₁.mem = x.mem := by subst hx₁; rfl
  refine WP.of_spec (ExecWithin.rename_post (natBank_injective _)
    (ArrayCopy.exec (x₁.comap (natBank (k := 7) (n := 160) (by norm_num))) h1
      (by rw [hs', hk']; exact hfs) (by rw [hd', hk']; exact hfd)
      (by rw [hs', hd', hk']; exact hdisj))) ?_
  rintro y ⟨⟨hm, -, -, -⟩, hout⟩
  simp only [Data.comap_mem] at hm
  rw [hs', hd', hk', hm₁] at hm
  refine ⟨by rw [hk'], hm, fun q hq => ?_⟩
  rw [hout q (natBank_ne _ hq)]
  have b : q ≠ cSrc ∧ q ≠ cDst ∧ q ≠ cLen := by
    refine ⟨?_, ?_, ?_⟩ <;> (intro h; rw [h] at hq; exact absurd hq (by decide))
  obtain ⟨b₁, b₂, b₃⟩ := b
  subst hx₁; wram_simp

/-- **The pointers of `λ` and `d`**: `N₁` copies of `V₁` at `D₁` and `N₂` copies of `V₂` at
`D₂ ≥ D₁ + N₁`. -/
private theorem fillPart_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 160) {D₁ N₁ V₁ D₂ N₂ V₂ : ℕ}
    (hplx : x.regs plx = D₁) (htmp : x.regs tmp = N₁) (hp0 : x.regs p0 = V₁)
    (hpdx : x.regs pdx = D₂) (hn1 : x.regs n1 = N₂) (hp1 : x.regs p1 = V₂)
    (hf₁ : Fits w (D₁ + N₁)) (hf₂ : Fits w (D₂ + N₂)) (hdisj : D₁ + N₁ ≤ D₂) :
    ∃ y, ExecWithin w fillPart x y (5 * N₁ + 5 * N₂ + 14) ∧ (∀ i < N₁, y.mem (D₁ + i) = V₁) ∧
      (∀ i < N₂, y.mem (D₂ + i) = V₂) ∧
      (∀ a, (a < D₁ ∨ (D₁ + N₁ ≤ a ∧ a < D₂) ∨ D₂ + N₂ ≤ a) → y.mem a = x.mem a) ∧
      ∀ q : Fin 160, 80 ≤ q.val → y.regs q = x.regs q := by
  unfold fillPart
  wram_exec [hplx, htmp, hp0]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  wram_call (LLLFillW.exec hw (x₁.comap (natBank (k := 80) (n := 160) (by norm_num)))
    (D := D₁) (N := N₁) (V := V₁)
    (by show x₁.regs fDst = _; subst hx₁; wram_simp)
    (by show x₁.regs fLen = _; subst hx₁; wram_simp)
    (by show x₁.regs fVal = _; subst hx₁; wram_simp) hf₁)
    renamed (natBank_injective _) with x₂ ⟨⟨hl₂, hm₂⟩, o₂⟩
  have q₂ : ∀ q : Fin 160, 80 ≤ q.val → x₂.regs q = x₁.regs q := fun q hq =>
    o₂ q (natBank_ne _ hq)
  have k₂ : x₂.regs pdx = D₂ ∧ x₂.regs n1 = N₂ ∧ x₂.regs p1 = V₂ := by
    refine ⟨?_, ?_, ?_⟩ <;> (rw [q₂ _ (by decide)]; subst hx₁; wram_simp [hpdx, hn1, hp1])
  obtain ⟨k₂d, k₂n, k₂v⟩ := k₂
  refine WP.seq ?_
  wram_exec [k₂d, k₂n, k₂v]
  refine WP.name fun x₃ hx₃ => ?_
  have em₃ : x₃.mem = x₂.mem := by subst hx₃; rfl
  wram_call (LLLFillW.exec hw (x₃.comap (natBank (k := 80) (n := 160) (by norm_num)))
    (D := D₂) (N := N₂) (V := V₂)
    (by show x₃.regs fDst = _; subst hx₃; wram_simp)
    (by show x₃.regs fLen = _; subst hx₃; wram_simp)
    (by show x₃.regs fVal = _; subst hx₃; wram_simp) hf₂)
    renamed (natBank_injective _) with x₄ ⟨⟨hl₄, hm₄⟩, o₄⟩
  refine ⟨by unfold LLLFillW.time; omega, fun i hi => ?_, hl₄, fun a ha => ?_, fun q hq => ?_⟩
  · rw [hm₄ _ (Or.inl (by omega)), em₃, hl₂ i hi]
  · rw [hm₄ a (by omega), em₃, hm₂ a (by omega), em₁]
  · rw [o₄ q (natBank_ne _ hq)]
    have b : q ≠ fDst ∧ q ≠ fLen ∧ q ≠ fVal := by
      refine ⟨?_, ?_, ?_⟩ <;> (intro h; rw [h] at hq; exact absurd hq (by decide))
    obtain ⟨b₁, b₂, b₃⟩ := b
    subst hx₃; wram_simp
    rw [q₂ q hq]; subst hx₁; wram_simp

/-- The integer `0` from its two cells. -/
theorem intAt_zero_of_cells {w : ℕ} {mem : ℕ → ℕ} {p F : ℕ} (h0 : mem p = 0)
    (h1 : mem (p + 1) = 0) (hF : p + 2 ≤ F) : IntAt w mem p 0 F := by
  refine ⟨by rw [h0]; simp, holds_zero (by simpa using h1), ?_⟩
  unfold blockEnd
  simp only [Int.natAbs_zero, digitLen_zero]
  omega

/-- The integer `1` from its three cells. -/
theorem intAt_one_of_cells {w : ℕ} (hw : 2 ≤ w) {mem : ℕ → ℕ} {p F : ℕ} (h0 : mem p = 0)
    (h1 : mem (p + 1) = 1) (h2 : mem (p + 2) = 1) (hF : p + 3 ≤ F) : IntAt w mem p 1 F := by
  have hd1 : digitLen w (1 : ℤ).natAbs = 1 := by simp [digitLen, digitsOf_one hw]
  refine ⟨by rw [h0]; simp, ⟨by rw [hd1]; exact h1, fun i hi => ?_⟩, ?_⟩
  · rw [hd1] at hi
    have hi0 : i = 0 := by omega
    subst hi0
    rw [Int.natAbs_one, digitsOf_one hw, show p + 1 + 1 + 0 = p + 2 by omega, h2]
    rfl
  · unfold blockEnd; rw [hd1]; omega

/-- The tables of `initTables z 0` (all `d_l = 1`, all `λ_ij = 0`). -/
theorem initTables_zero {n m : ℕ} (z : Fin n → Fin m → ℤ) :
    initTables z 0 = (fun _ => 1, fun _ _ => 0) := rfl

/-- **The tables of `initTables z 0` on the word RAM.** For the input basis `z` at `pT` below the
frontier `f` (`IntMatTableAt`), `tables` writes the integers `0` and `1` at `f` and `f + 2`, and
the basis, `λ` and `d` tables of `initTables z 0` at `f + 5`, `f + 7 + n m` and `f + 9 + n m + n²`
(the table region `[f + 5, f + tablesAlloc n m)`), within `tablesTime n m` instructions; the
basis table points to the input integers. Memory below `f` is unchanged. -/
theorem tables_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 160) {n m : ℕ} {z : Fin n → Fin m → ℤ}
    {pT f : ℕ} (hpT : x.regs ptab = pT) (hf : x.regs frontier = f)
    (htab : IntMatTableAt w x.mem pT z f) (hfit : Fits w (f + tablesAlloc n m)) :
    ∃ y, ExecWithin w tables x y (tablesTime n m) ∧
      TabsAt w y.mem (f + 5) (f + 7 + n * m) (f + 9 + n * m + n * n) n m (tabAt z)
        (tabAt (initTables z 0).2) (initTables z 0).1 (f + 5) (f + tablesAlloc n m)
        (f + tablesAlloc n m) ∧
      IntAt w y.mem f 0 (f + 5) ∧ IntAt w y.mem (f + 2) 1 (f + 5) ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      y.regs one = 1 ∧ y.regs nn = n ∧ y.regs mm = m ∧ y.regs n1 = n + 1 ∧ y.regs p0 = f ∧
      y.regs p1 = f + 2 ∧ y.regs pb = f + 5 ∧ y.regs pbx = f + 7 ∧ y.regs plx = f + 9 + n * m ∧
      y.regs pdx = f + 10 + n * m + n * n ∧ y.regs frontier = f + tablesAlloc n m ∧
      y.regs beta = x.regs beta ∧ y.regs half = x.regs half ∧ y.regs ptab = x.regs ptab := by
  obtain ⟨T, ⟨-, hTf, hT0, hT1, hTe⟩, hTr, hTc, hTz⟩ := htab
  rw [hTr] at hTf hT0
  rw [hTc] at hTf hT1
  have hpTf : pT + 2 ≤ f := by have := Nat.zero_le (n * m); omega
  unfold tablesAlloc at hfit ⊢
  have hfitA : ∀ v, v ≤ f + (n * m + n * n + n + 11) → Fits w v := fun v hv => hfit.of_le hv
  have h1 : Fits w 1 := fits_one (by omega)
  unfold tables tablesTime
  refine WP.exists_execWithin (WP.seq ?_)
  wram_call (consts_exec x hpT hf hT0 hT1 hpTf hfitA)
    with x₁ ⟨e₁one, e₁two, e₁n, e₁m, e₁n1, e₁nm, e₁tmp, e₁p0, e₁p1, e₁pb, e₁pbx, e₁plx, e₁pdx,
      e₁f, e₁β, e₁h, e₁pt, c₀, c₁, c₂, c₃, c₄, c₅, c₆, c₇, c₈, c₉, hlow₁⟩
  refine WP.seq ?_
  wram_call (copyPart_exec x₁ (pT := pT) (d := f + 7) (k := n * m) (by rw [e₁pt]; exact hpT)
    e₁two e₁pbx e₁nm h1 (hfitA _ (by omega))
    (hfitA _ (by omega)) (hfitA _ (by omega)) (by omega))
    with x₂ ⟨hm₂, hr₂⟩
  wram_call (fillPart_exec hw x₂ (D₁ := f + 9 + n * m) (N₁ := n * n) (V₁ := f)
    (D₂ := f + 10 + n * m + n * n) (N₂ := n + 1) (V₂ := f + 2)
    (by rw [hr₂ _ (by decide)]; exact e₁plx) (by rw [hr₂ _ (by decide)]; exact e₁tmp)
    (by rw [hr₂ _ (by decide)]; exact e₁p0) (by rw [hr₂ _ (by decide)]; exact e₁pdx)
    (by rw [hr₂ _ (by decide)]; exact e₁n1) (by rw [hr₂ _ (by decide)]; exact e₁p1)
    (hfitA _ (by omega)) (hfitA _ (by omega)) (by omega))
    with x₃ ⟨hl₃, hd₃, hm₃, hr₃⟩
  have hr : ∀ q : Fin 160, 80 ≤ q.val → x₃.regs q = x₁.regs q := fun q hq => by
    rw [hr₃ q hq, hr₂ q (by omega)]
  -- The memory of the tables.
  have hA : ∀ a, a < f + 7 → x₃.mem a = x₁.mem a := by
    intro a ha
    rw [hm₃ a (Or.inl (by omega)), hm₂,
      ArrayCopy.copyPrefix_outside (src := pT + 2) (dst := f + 7) (k := n * m) (a := a) (by omega)]
  have hB : ∀ j < n * m, x₃.mem (f + 7 + j) = x.mem (pT + 2 + j) := by
    intro j hj
    rw [hm₃ _ (Or.inl (by omega)), hm₂, ArrayCopy.copyPrefix_read hj, hlow₁ _ (by omega)]
  have hC : ∀ a, f + 7 + n * m ≤ a → a < f + 9 + n * m → x₃.mem a = x₁.mem a := by
    intro a ha ha'
    rw [hm₃ a (Or.inl (by omega)), hm₂,
      ArrayCopy.copyPrefix_outside (src := pT + 2) (dst := f + 7) (k := n * m) (a := a) (by omega)]
  have hE : x₃.mem (f + 9 + n * m + n * n) = n + 1 := by
    rw [hm₃ _ (Or.inr (Or.inl ⟨by omega, by omega⟩)), hm₂,
      ArrayCopy.copyPrefix_outside (src := pT + 2) (dst := f + 7) (k := n * m)
        (a := f + 9 + n * m + n * n) (by omega), c₉]
  have hlow : ∀ a < f, x₃.mem a = x.mem a := fun a ha => by rw [hA a (by omega), hlow₁ a ha]
  have hz0 : IntAt w x₃.mem f 0 (f + 5) :=
    intAt_zero_of_cells (by rw [hA f (by omega), c₀]) (by rw [hA _ (by omega), c₁]) (by omega)
  have hz1 : IntAt w x₃.mem (f + 2) 1 (f + 5) :=
    intAt_one_of_cells hw (by rw [hA _ (by omega), c₂])
      (by rw [show f + 2 + 1 = f + 3 by omega, hA _ (by omega), c₃])
      (by rw [show f + 2 + 2 = f + 4 by omega, hA _ (by omega), c₄]) (by omega)
  refine ⟨by omega, ⟨⟨?_, ?_, ?_, ?_, hE⟩, fun i hi c hc => ?_, fun i hi j hj => ?_,
    fun l hl => ?_⟩, hz0, hz1, hlow, ?_⟩
  · rw [hA _ (by omega), c₅]
  · rw [show f + 5 + 1 = f + 6 by omega, hA _ (by omega), c₆]
  · rw [hC _ le_rfl (by omega), c₇]
  · rw [hC _ (by omega) (by omega), show f + 7 + n * m + 1 = f + 8 + n * m by omega, c₈]
  · have hrow := lll_row_lt hi hc
    rw [show f + 5 + 2 + i * m + c = f + 7 + (i * m + c) by omega, hB _ hrow]
    refine Or.inl ((?_ : IntAt w x₃.mem _ _ f).mono (by omega))
    have he := hTe i (by rw [hTr]; exact hi) c (by rw [hTc]; exact hc)
    rw [hTc] at he
    have hz : T.entry i c = tabAt z i c := by
      rw [tabAt_of_lt z hi hc]
      exact hTz ⟨i, hi⟩ ⟨c, hc⟩
    rw [hz] at he
    exact he.mono_mem hlow
  · have hrow := lll_row_lt hi hj
    rw [show f + 7 + n * m + 2 + i * n + j = f + 9 + n * m + (i * n + j) by omega, hl₃ _ hrow,
      initTables_zero, tabAt_of_lt _ hi hj]
    exact Or.inl hz0
  · rw [show f + 9 + n * m + n * n + 1 + l = f + 10 + n * m + n * n + l by omega,
      hd₃ l (by omega), initTables_zero]
    exact Or.inl hz1
  · rw [hr _ (by decide), hr _ (by decide), hr _ (by decide), hr _ (by decide),
      hr _ (by decide), hr _ (by decide), hr _ (by decide), hr _ (by decide), hr _ (by decide),
      hr _ (by decide), hr _ (by decide), hr _ (by decide), hr _ (by decide), hr _ (by decide)]
    exact ⟨e₁one, e₁n, e₁m, e₁n1, e₁p0, e₁p1, e₁pb, e₁pbx, e₁plx, e₁pdx, e₁f, e₁β, e₁h, e₁pt⟩

/-! ### The number of passes -/

/-- **The number of passes**: `maxNormSq z` (`LLLMaxNormW`), its bit length `L` (`NatBitLen`) and
`lllFuel n (maxNormSq z) = n + 3 n (n − 1) L`. -/
def bound : Code .standard 160 := ram[
  mPbt ← pbx; mMm ← mm; mNn ← nn; mBeta ← beta; mFrontier ← frontier; mPz0 ← p0; mPone ← p1;
  ⟪LLLMaxNormW.program.rename (natBank (by norm_num))⟫;
  pB ← mRes; frontier ← mFrontier; lPa ← pB + one; lHalf ← half;
  ⟪NatBitLen.program.rename (natBank (by norm_num))⟫;
  lb ← lOut; three ← #3; tmp ← nn - one; tmp ← nn * tmp; tmp ← three * tmp; tmp ← tmp * lb;
  fuel ← nn + tmp ]

/-- The instruction bound of `bound`. -/
def boundTime (n m L : ℕ) : ℕ := LLLMaxNormW.time n m L + NatBitLen.time L + 30

/-- The registers of the program written by `bound`. -/
def boundRegs : List (Fin 160) := [frontier, pB, lb, three, tmp, fuel]

/-- **The number of passes on the word RAM.** For the basis table of `z` in the table region
`[lo, hi)` below the frontier `F`, and pointers to `0` and `1` in `p0` and `p1`, `bound` leaves
`L = ⌊log₂ (maxNormSq z)⌋ + 1` in `lb` and `lllFuel n (maxNormSq z)` in `fuel`, within
`boundTime n m L` instructions and `LLLMaxNormW.alloc n m L` cells. Memory below `F` and the
registers of the program outside `boundRegs` are unchanged. -/
theorem bound_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 160) {n m : ℕ} {z : Fin n → Fin m → ℤ}
    {Pb lo hi F : ℕ} (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hf : x.regs frontier = F) (hpbx : x.regs pbx = Pb + 2) (hmm : x.regs mm = m)
    (hnn : x.regs nn = n) (hone : x.regs one = 1)
    (hz0 : IntOut w x.mem (x.regs p0) 0 lo hi F) (hone1 : IntOut w x.mem (x.regs p1) 1 lo hi F)
    (hlo : lo ≤ hi) (hhiF : hi ≤ F) (hrows : Pb + 2 + n * m ≤ hi) (hnhi : n ≤ hi)
    (htab : ∀ i < n, ∀ c < m, IntOut w x.mem (x.mem (Pb + 2 + i * m + c)) (tabAt z i c) lo hi F)
    (hfit : Fits w (F + LLLMaxNormW.alloc n m (Nat.log 2 (maxNormSq z) + 1)))
    (hL : Fits w (Nat.log 2 (maxNormSq z) + 1)) (hfuel : Fits w (lllFuel n (maxNormSq z))) :
    ∃ y, ExecWithin w bound x y (boundTime n m (Nat.log 2 (maxNormSq z) + 1)) ∧
      y.regs lb = Nat.log 2 (maxNormSq z) + 1 ∧ y.regs fuel = lllFuel n (maxNormSq z) ∧
      (∀ a < F, y.mem a = x.mem a) ∧ F ≤ y.regs frontier ∧
      y.regs frontier ≤ F + LLLMaxNormW.alloc n m (Nat.log 2 (maxNormSq z) + 1) ∧
      ∀ q : Fin 160, 130 ≤ q.val → q ∉ boundRegs → y.regs q = x.regs q := by
  unfold bound boundTime
  wram_exec [hpbx, hmm, hnn, hbeta, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  wram_call (LLLMaxNormW.exec hw (x₁.comap (natBank (k := 105) (n := 160) (by norm_num)))
    (z := z) (Pb := Pb) (lo := lo) (hi := hi) (F := F)
    (by show x₁.regs mBeta = radix w; subst hx₁; wram_simp [hbeta])
    (by show x₁.regs mFrontier = F; subst hx₁; wram_simp [hf])
    (by show x₁.regs mPbt = Pb + 2; subst hx₁; wram_simp [hpbx])
    (by show x₁.regs mMm = m; subst hx₁; wram_simp [hmm])
    (by show x₁.regs mNn = n; subst hx₁; wram_simp [hnn])
    (by show IntOut w x₁.mem (x₁.regs mPz0) 0 lo hi F; rw [em₁]; subst hx₁; wram_simp
        exact hz0)
    (by show IntOut w x₁.mem (x₁.regs mPone) 1 lo hi F; rw [em₁]; subst hx₁; wram_simp
        exact hone1)
    hlo hhiF hrows hnhi
    (fun i hi' c hc => by simp only [Data.comap_mem]; rw [em₁]; exact htab i hi' c hc) hfit)
    renamed (natBank_injective _) with x₂ ⟨⟨hB₂, hm₂, hF₂, hF₂'⟩, o₂⟩
  replace hB₂ : IntOut w x₂.mem (x₂.regs mRes) (maxNormSq z : ℤ) lo hi (x₂.regs mFrontier) := hB₂
  replace hF₂ : F ≤ x₂.regs mFrontier := hF₂
  replace hF₂' : x₂.regs mFrontier ≤ F + LLLMaxNormW.alloc n m (Nat.log 2 (maxNormSq z) + 1) :=
    hF₂'
  obtain ⟨PB, hPB⟩ : ∃ p, x₂.regs mRes = p := ⟨_, rfl⟩
  obtain ⟨F₂, hF₂e⟩ : ∃ g, x₂.regs mFrontier = g := ⟨_, rfl⟩
  rw [hPB, hF₂e] at hB₂
  rw [hF₂e] at hF₂ hF₂'
  have q₂ : ∀ q : Fin 160, 105 ≤ q.val → x₂.regs q = x₁.regs q := fun q hq =>
    o₂ q (natBank_ne _ hq)
  have k₂ : x₂.regs one = 1 ∧ x₂.regs half = w / 2 ∧ x₂.regs nn = n := by
    refine ⟨?_, ?_, ?_⟩ <;> (rw [q₂ _ (by decide)]; subst hx₁; wram_simp [hone, hhalf, hnn])
  obtain ⟨k₂one, k₂h, k₂n⟩ := k₂
  have hBat : IntAt w x₂.mem PB (maxNormSq z : ℤ) F₂ := hB₂.intAt (by omega)
  have hBnat : NatAt w x₂.mem (PB + 1) (maxNormSq z) F₂ := by simpa using hBat.2
  have hPBf : Fits w (PB + 1) := hfit.of_le (by have := hBnat.lt; omega)
  have hbe : Fits w (blockEnd w (PB + 1) (maxNormSq z)) := hfit.of_le (by have := hBnat.2; omega)
  wram_exec [hPB, hF₂e, k₂one, k₂h]
  refine WP.name fun x₃ hx₃ => ?_
  have em₃ : x₃.mem = x₂.mem := by subst hx₃; rfl
  wram_call (NatBitLen.exec hw (x₃.comap (natBank (k := 9) (n := 160) (by norm_num)))
    (A := maxNormSq z)
    (by show x₃.regs lHalf = w / 2; subst hx₃; wram_simp)
    (by show Holds w x₃.mem (x₃.regs lPa) (maxNormSq z); rw [em₃]; subst hx₃; wram_simp
        exact hBnat.1)
    (by show Fits w (blockEnd w (x₃.regs lPa) (maxNormSq z)); subst hx₃; wram_simp; exact hbe)
    hL)
    renamed (natBank_injective _) with x₄ ⟨⟨hout₄, hm₄, -, -⟩, o₄⟩
  replace hout₄ : x₄.regs lOut = if maxNormSq z = 0 then 0 else Nat.log 2 (maxNormSq z) + 1 :=
    hout₄
  have hL₄ : x₄.regs lOut = Nat.log 2 (maxNormSq z) + 1 := by
    rw [hout₄, ite_eq_right (by have := one_le_maxNormSq z; omega)]
  have q₄ : ∀ q : Fin 160, 9 ≤ q.val → x₄.regs q = x₃.regs q := fun q hq =>
    o₄ q (natBank_ne _ hq)
  have k₄ : x₄.regs nn = n ∧ x₄.regs one = 1 ∧ x₄.regs frontier = F₂ := by
    refine ⟨?_, ?_, ?_⟩ <;> (rw [q₄ _ (by decide)]; subst hx₃; wram_simp [k₂n, k₂one])
  obtain ⟨k₄n, k₄one, k₄F⟩ := k₄
  have hL1 : 1 ≤ Nat.log 2 (maxNormSq z) + 1 := by omega
  have hX : 3 * (n * (n - 1)) ≤ 3 * (n * (n - 1)) * (Nat.log 2 (maxNormSq z) + 1) :=
    Nat.le_mul_of_pos_right _ hL1
  have hfu : lllFuel n (maxNormSq z) = n + 3 * (n * (n - 1)) * (Nat.log 2 (maxNormSq z) + 1) := rfl
  have f₁ : Fits w (n - 1) := hfuel.of_le (by omega)
  have f₂ : Fits w (n * (n - 1)) := hfuel.of_le (by omega)
  have f₃ : Fits w (3 * (n * (n - 1))) := hfuel.of_le (by omega)
  have f₄ : Fits w (3 * (n * (n - 1)) * (Nat.log 2 (maxNormSq z) + 1)) := hfuel.of_le (by omega)
  have f₅ : Fits w (n + 3 * (n * (n - 1)) * (Nat.log 2 (maxNormSq z) + 1)) := hfu ▸ hfuel
  have h3 : Fits w 3 :=
    lt_of_lt_of_le (by norm_num : 3 < 2 ^ 2) (Nat.pow_le_pow_right (by norm_num) hw)
  wram_exec [hL₄, k₄n, k₄one]
  have hmem : ∀ a < F, x₄.mem a = x.mem a := fun a ha => by
    rw [hm₄, em₃, hm₂ a ha, em₁]
  refine ⟨by wram_simp, by wram_simp [hfu],
    fun a ha => by wram_simp; exact hmem a ha, by wram_simp [k₄F]; omega,
    by wram_simp [k₄F]; omega, fun q hq hS => ?_⟩
  have hS' := hS
  simp only [boundRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hS'
  obtain ⟨b₁, b₂, b₃, b₄, b₅, b₆⟩ := hS'
  wram_simp
  rw [q₄ q (by omega)]
  have c : q ≠ lPa ∧ q ≠ lHalf := by
    refine ⟨?_, ?_⟩ <;> (intro h; rw [h] at hq; exact absurd hq (by decide))
  obtain ⟨c₁, c₂⟩ := c
  subst hx₃; wram_simp
  rw [q₂ q (by omega)]
  have d : q ≠ mPbt ∧ q ≠ mMm ∧ q ≠ mNn ∧ q ≠ mBeta ∧ q ≠ mFrontier ∧ q ≠ mPz0 ∧ q ≠ mPone := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (intro h; rw [h] at hq; exact absurd hq (by decide))
  obtain ⟨d₁, d₂, d₃, d₄, d₅, d₆, d₇⟩ := d
  subst hx₁; wram_simp

end LLLIntW

end ShortestVectorLIP.WordRAM
