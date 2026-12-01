import ShortestVectorLIP.WordRAM.LLL.LLLW3

/-!
# The integral reduction algorithm on the word RAM, IV: the step `(*)` on the tables

The step `(*)` of [LLL82, (1.22)] in the integral form of `ShortestVectorLIP.LLL.iRed`, on the
tables of `LLLW1.lean`: if `d_{l+1} < 2 |λ_κl|`, then `r = ⌊(2 λ_κl + d_{l+1}) / (2 d_{l+1})⌋`,
`b_κ := b_κ − r b_l`, `λ_κj := λ_κj − r λ_lj` (`j < l`) and `λ_κl := λ_κl − r d_{l+1}`. It proves
no numbered lemma of the paper.

## The program

`LLLRedW.program` (`105` registers; `IntAdd`, `NatCmp`, `IntDiv` and `LLLAxpyW` in the bank
`0, …, 79`):

* `head`: the pointers to `λ_κl` and `d_{l+1}`, the integer `2 λ_κl` (`IntAdd`), and the comparison
  of the magnitudes `|d_{l+1}|` and `|2 λ_κl|` (`NatCmp`); since `d_{l+1} > 0`, the result is `0`
  exactly when `d_{l+1} < 2 |λ_κl|`;
* `round`: `r = (2 λ_κl + d_{l+1}) / (d_{l+1} + d_{l+1})` (`IntAdd`, `IntAdd`, `IntDiv`), which is
  `roundDiv λ_κl d_{l+1}`;
* `rows`: `LLLAxpyW` on row `κ` of the basis (`m` cells), on the first `l` cells of row `κ` of `λ`,
  and on the cell `(κ, l)` of `λ` with the source `d_{l+1}`.

## Costs

For a state all of whose integers are below `2 ^ K` (`LLL.LLLBnd K`), the step costs at most
`time n m K` instructions and `alloc n m K` cells, with `r` below `2 ^ (K + 2)`.
-/

namespace ShortestVectorLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword ShortestVectorLIP.LLL

/-- Distinct rows: a cell of row `i ≠ κ` lies outside row `κ`. -/
theorem lll_row_out {i κ c m : ℕ} (hik : i ≠ κ) (hc : c < m) :
    i * m + c < κ * m ∨ κ * m + m ≤ i * m + c := by
  rcases Nat.lt_or_gt_of_ne hik with h | h
  · exact Or.inl (lll_row_lt_row h hc)
  · right
    have := Nat.mul_le_mul_right m (show κ + 1 ≤ i by omega)
    rw [Nat.succ_mul] at this
    omega

/-- The tables only depend on the values in their cells. -/
theorem TabsAt.congr {w : ℕ} {mem : ℕ → ℕ} {Pb Pl Pd n m lo hi F : ℕ}
    {bv lv bv' lv' : ℕ → ℕ → ℤ} {dv dv' : ℕ → ℤ}
    (h : TabsAt w mem Pb Pl Pd n m bv lv dv lo hi F)
    (hb : ∀ i < n, ∀ c < m, bv i c = bv' i c) (hl : ∀ i < n, ∀ j < n, lv i j = lv' i j)
    (hd : ∀ l ≤ n, dv l = dv' l) : TabsAt w mem Pb Pl Pd n m bv' lv' dv' lo hi F :=
  ⟨h.hdr, fun i hi c hc => hb i hi c hc ▸ h.b i hi c hc,
    fun i hi j hj => hl i hi j hj ▸ h.lam i hi j hj, fun l hl' => hd l hl' ▸ h.d l hl'⟩

namespace LLLRedW

/-- The first block of `NatCmp` (bank register `NatCmp.pa`). -/
abbrev ncPa : Fin 105 := 0
/-- The second block of `NatCmp` (bank register `NatCmp.pb`). -/
abbrev ncPb : Fin 105 := 1
/-- The order of `NatCmp` (bank register `NatCmp.ord`). -/
abbrev ncOrd : Fin 105 := 4
/-- The first summand of `IntAdd` (bank register `IntAdd.pa`). -/
abbrev sPa : Fin 105 := 16
/-- The second summand of `IntAdd` (bank register `IntAdd.pb`). -/
abbrev sPb : Fin 105 := 17
/-- The radix of `IntAdd` (bank register `IntAdd.beta`). -/
abbrev sBeta : Fin 105 := 18
/-- The frontier of `IntAdd` (bank register `IntAdd.frontier`). -/
abbrev sFrontier : Fin 105 := 19
/-- The sum of `IntAdd` (bank register `IntAdd.res`). -/
abbrev sRes : Fin 105 := 20
/-- The dividend of `IntDiv` (bank register `IntDiv.pa`). -/
abbrev dPa : Fin 105 := 27
/-- The divisor of `IntDiv` (bank register `IntDiv.pb`). -/
abbrev dPb : Fin 105 := 28
/-- The radix of `IntDiv` (bank register `IntDiv.beta`). -/
abbrev dBeta : Fin 105 := 29
/-- The half width of `IntDiv` (bank register `IntDiv.half`). -/
abbrev dHalf : Fin 105 := 30
/-- The frontier of `IntDiv` (bank register `IntDiv.frontier`). -/
abbrev dFrontier : Fin 105 := 31
/-- The quotient of `IntDiv` (bank register `IntDiv.resq`). -/
abbrev dResq : Fin 105 := 32
/-- The radix of `LLLAxpyW` (bank register `LLLAxpyW.beta`). -/
abbrev xBeta : Fin 105 := 57
/-- The frontier of `LLLAxpyW` (bank register `LLLAxpyW.frontier`). -/
abbrev xFrontier : Fin 105 := 59
/-- The targets of `LLLAxpyW` (bank register `LLLAxpyW.tgt`). -/
abbrev xTgt : Fin 105 := 64
/-- The sources of `LLLAxpyW` (bank register `LLLAxpyW.src`). -/
abbrev xSrc : Fin 105 := 65
/-- The length of `LLLAxpyW` (bank register `LLLAxpyW.len`). -/
abbrev xLen : Fin 105 := 66
/-- The multiplier of `LLLAxpyW` (bank register `LLLAxpyW.pr`). -/
abbrev xPr : Fin 105 := 67
/-- Input: the first pointer cell `Pb + 2` of the basis (preserved). -/
abbrev pbt : Fin 105 := 80
/-- Input: the first pointer cell `Pl + 2` of `λ` (preserved). -/
abbrev plt : Fin 105 := 81
/-- Input: the first pointer cell `Pd + 1` of `d` (preserved). -/
abbrev pdc : Fin 105 := 82
/-- Input: the dimension `m` (preserved). -/
abbrev mm : Fin 105 := 83
/-- Input: the dimension `n` (preserved). -/
abbrev nn : Fin 105 := 84
/-- Input: the row `κ` (preserved). -/
abbrev kap : Fin 105 := 85
/-- Input: the column `l < κ` (preserved). -/
abbrev ll : Fin 105 := 86
/-- The radix (preserved). -/
abbrev beta : Fin 105 := 87
/-- The half width (preserved). -/
abbrev half : Fin 105 := 88
/-- The frontier. -/
abbrev frontier : Fin 105 := 89
/-- Constant one. -/
abbrev one : Fin 105 := 90
/-- Constant zero. -/
abbrev zero : Fin 105 := 91
/-- Address scratch. -/
abbrev addr : Fin 105 := 92
/-- The first cell `Pl + 2 + κ n` of row `κ` of `λ`. -/
abbrev rowk : Fin 105 := 93
/-- The pointer to `λ_κl`. -/
abbrev plam : Fin 105 := 94
/-- The pointer to `d_{l+1}`. -/
abbrev pdl : Fin 105 := 95
/-- The pointer to `2 λ_κl`. -/
abbrev t2 : Fin 105 := 96
/-- The pointer to `2 λ_κl + d_{l+1}`. -/
abbrev aa : Fin 105 := 97
/-- The pointer to `2 d_{l+1}`. -/
abbrev ee : Fin 105 := 98
/-- The pointer to `r`. -/
abbrev rr : Fin 105 := 99
/-- Scratch. -/
abbrev tmp : Fin 105 := 100

/-- The pointers to `λ_κl` and `d_{l+1}`, `2 λ_κl`, and the comparison `|d_{l+1}| < |2 λ_κl|`. -/
def head : Code .standard 105 := ram[
  one ← #1; zero ← #0;
  rowk ← kap * nn; rowk ← plt + rowk;
  addr ← rowk + ll; plam ← *addr;
  addr ← pdc + ll; addr ← addr + one; pdl ← *addr;
  sPa ← plam; sPb ← plam; sBeta ← beta; sFrontier ← frontier;
  ⟪IntAdd.program.rename (natBank (by norm_num))⟫;
  t2 ← sRes; frontier ← sFrontier;
  ncPa ← pdl + one; ncPb ← t2 + one;
  ⟪NatCmp.program.rename (natBank (by norm_num))⟫ ]

/-- `r = (2 λ_κl + d_{l+1}) / (d_{l+1} + d_{l+1})`. -/
def round : Code .standard 105 := ram[
  sPa ← t2; sPb ← pdl; sBeta ← beta; sFrontier ← frontier;
  ⟪IntAdd.program.rename (natBank (by norm_num))⟫; aa ← sRes; frontier ← sFrontier;
  sPa ← pdl; sPb ← pdl; sBeta ← beta; sFrontier ← frontier;
  ⟪IntAdd.program.rename (natBank (by norm_num))⟫; ee ← sRes; frontier ← sFrontier;
  dPa ← aa; dPb ← ee; dBeta ← beta; dHalf ← half; dFrontier ← frontier;
  ⟪IntDiv.program.rename (natBank (by norm_num))⟫; rr ← dResq; frontier ← dFrontier ]

/-- `b_κ −= r b_l`, `λ_κj −= r λ_lj` (`j < l`), `λ_κl −= r d_{l+1}` (`LLLAxpyW`). -/
def rows : Code .standard 105 := ram[
  tmp ← kap * mm; xTgt ← pbt + tmp; tmp ← ll * mm; xSrc ← pbt + tmp; xLen ← mm; xPr ← rr;
  xBeta ← beta; xFrontier ← frontier;
  ⟪LLLAxpyW.program.rename (natBank (by norm_num))⟫; frontier ← xFrontier;
  tmp ← ll * nn; xSrc ← plt + tmp; xTgt ← rowk; xLen ← ll; xPr ← rr; xBeta ← beta;
  xFrontier ← frontier;
  ⟪LLLAxpyW.program.rename (natBank (by norm_num))⟫; frontier ← xFrontier;
  xTgt ← rowk + ll; tmp ← pdc + ll; xSrc ← tmp + one; xLen ← one; xPr ← rr; xBeta ← beta;
  xFrontier ← frontier;
  ⟪LLLAxpyW.program.rename (natBank (by norm_num))⟫; frontier ← xFrontier ]

/-- **The step `(*)` at `(κ, l)`** (`iRed`). -/
def program : Code .standard 105 := ram[
  ⟪head⟫; if ncOrd = zero then [ ⟪round⟫; ⟪rows⟫ ] else [ tmp ← tmp ] ]

/-- The instruction bound of `head`. -/
def headTime (K : ℕ) : ℕ := 200 * (K + 3) ^ 2

/-- The instruction bound of `round`. -/
def roundTime (K : ℕ) : ℕ := 400 * (K + 3) ^ 2

/-- The cells allocated by `round`. -/
def roundAlloc (K : ℕ) : ℕ := 10 * (K + 3) ^ 2

/-- The instruction bound of `rows`. -/
def rowsTime (n m K : ℕ) : ℕ :=
  LLLVec.time m (K + 2) + LLLVec.time n (K + 2) + LLLVec.time 1 (K + 2) + 40

/-- The cells allocated by `rows`. -/
def rowsAlloc (n m K : ℕ) : ℕ :=
  LLLVec.alloc m (K + 2) + LLLVec.alloc n (K + 2) + LLLVec.alloc 1 (K + 2)

/-- The instruction bound of the step, for integers below `2 ^ K`. -/
def time (n m K : ℕ) : ℕ := headTime K + roundTime K + rowsTime n m K + 5

/-- The cells allocated by the step. -/
def alloc (n m K : ℕ) : ℕ := (K + 3) + roundAlloc K + rowsAlloc n m K

/-- A register at or above the bank is none of the bank registers set by the program. -/
theorem bank_ne {q : Fin 105} (hq : 80 ≤ q.val) :
    q ≠ ncPa ∧ q ≠ ncPb ∧ q ≠ sPa ∧ q ≠ sPb ∧ q ≠ sBeta ∧ q ≠ sFrontier ∧ q ≠ dPa ∧ q ≠ dPb ∧
      q ≠ dBeta ∧ q ≠ dHalf ∧ q ≠ dFrontier ∧ q ≠ xBeta ∧ q ≠ xFrontier ∧ q ≠ xTgt ∧
      q ≠ xSrc ∧ q ≠ xLen ∧ q ≠ xPr := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (intro h; rw [h] at hq; exact absurd hq (by decide))

/-- The comparison of the magnitudes decides the condition of `(*)`, for `d > 0`. -/
theorem cond_iff {d lam : ℤ} (hd : 0 < d) :
    d.natAbs < (lam + lam).natAbs ↔ d < 2 * |lam| := by
  have e1 : ((d.natAbs : ℕ) : ℤ) = d := Int.natAbs_of_nonneg hd.le
  have e2 : (((lam + lam).natAbs : ℕ) : ℤ) = 2 * |lam| := by
    rw [Int.natCast_natAbs, ← two_mul, abs_mul]
    norm_num
  constructor
  · intro h
    have : ((d.natAbs : ℕ) : ℤ) < (((lam + lam).natAbs : ℕ) : ℤ) := by exact_mod_cast h
    rw [e1, e2] at this
    exact this
  · intro h
    have : ((d.natAbs : ℕ) : ℤ) < (((lam + lam).natAbs : ℕ) : ℤ) := by rw [e1, e2]; exact h
    exact_mod_cast this

/-- **The head.** -/
private theorem head_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 105) {n m : ℕ} {s : IState n m}
    {κ l : Fin n} {Pb Pl Pd lo hi F K : ℕ}
    (hbeta : x.regs beta = radix w) (hf : x.regs frontier = F)
    (hplt : x.regs plt = Pl + 2) (hpdc : x.regs pdc = Pd + 1) (hnn : x.regs nn = n)
    (hkap : x.regs kap = κ.val) (hll : x.regs ll = l.val)
    (hlay : TabsLayout Pb Pl Pd n m lo hi) (hhiF : hi ≤ F)
    (hst : StAt w x.mem Pb Pl Pd s lo hi F) (hB : LLLBnd K s) (hlk : l < κ)
    (hfit : Fits w (F + (K + 3))) :
    ∃ y, ExecWithin w head x y (headTime K) ∧
      y.regs plam = x.mem (Pl + 2 + κ.val * n + l.val) ∧
      y.regs pdl = x.mem (Pd + 1 + (l.val + 1)) ∧ y.regs t2 = F ∧
      IntAt w y.mem F (s.lam κ l + s.lam κ l) (y.regs frontier) ∧
      y.regs rowk = Pl + 2 + κ.val * n ∧ y.regs one = 1 ∧ y.regs zero = 0 ∧
      (y.regs ncOrd = 0 ↔ s.d (l.val + 1) < 2 * |s.lam κ l|) ∧
      (∀ a < F, y.mem a = x.mem a) ∧ F < y.regs frontier ∧ y.regs frontier ≤ F + (K + 3) ∧
      ∀ q : Fin 105, 80 ≤ q.val → q ≠ one → q ≠ zero → q ≠ rowk → q ≠ addr → q ≠ plam →
        q ≠ pdl → q ≠ t2 → q ≠ frontier → y.regs q = x.regs q := by
  obtain ⟨hlo, hPl, hPd, hhi⟩ := hlay
  have hκn := κ.2
  have hln := l.2
  have hlk' : l.val < κ.val := hlk
  have hrow := lll_row_lt hκn hln
  have hcell : Pl + 2 + κ.val * n + l.val < hi := by omega
  have hdcell : Pd + 1 + (l.val + 1) < hi := by omega
  have hlam := (hst.lam κ.val hκn l.val hln).intAt (by omega)
  rw [tabAt_fin] at hlam
  have hdl := (hst.d (l.val + 1) (by omega)).intAt (by omega)
  have hdpos : 0 < s.d (l.val + 1) := by have := hB.d_pos (l.val + 1) (by omega); omega
  have hlamK : (s.lam κ l).natAbs < 2 ^ K := by
    have := hB.lam_lt κ.val l.val hlk'
    rwa [tabAt_fin] at this
  have hdK : (s.d (l.val + 1)).natAbs < 2 ^ K := hB.d_lt _ (by omega)
  have hK1 : 1 ≤ K := lll_one_le_of_ne (by omega) hdK
  have hla := lll_digitLen_le hw hlamK
  have hld := lll_digitLen_le hw hdK
  have hl2 : digitLen w (s.lam κ l + s.lam κ l).natAbs ≤ K + 1 := by
    have := lll_digitLen_add hw (s.lam κ l) (s.lam κ l)
    rw [max_self] at this
    omega
  obtain ⟨PL, hPL⟩ : ∃ p, x.mem (Pl + 2 + κ.val * n + l.val) = p := ⟨_, rfl⟩
  obtain ⟨PD, hPD⟩ : ∃ p, x.mem (Pd + 1 + l.val + 1) = p := ⟨_, rfl⟩
  have hPD' : x.mem (Pd + 1 + (l.val + 1)) = PD := by rw [← Nat.add_assoc]; exact hPD
  rw [hPL] at hlam
  rw [hPD'] at hdl
  have hf₁ : Fits w (κ.val * n) := hfit.of_le (by omega)
  have hf₂ : Fits w (Pl + 2 + κ.val * n) := hfit.of_le (by omega)
  have hf₃ : Fits w (Pl + 2 + κ.val * n + l.val) := hfit.of_le (by omega)
  have hf₄ : Fits w (Pd + 1 + l.val) := hfit.of_le (by omega)
  have hf₅ : Fits w (Pd + 1 + l.val + 1) := hfit.of_le (by omega)
  have h1 : Fits w 1 := fits_one (by omega)
  unfold head
  wram_exec [hkap, hnn, hplt, hll, hPL, hpdc, hPD, hbeta, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  wram_call (IntAdd.exec hw (x₁.comap (natBank (k := 30) (n := 105) (by norm_num)))
    (z₁ := s.lam κ l) (z₂ := s.lam κ l) (f := F)
    (by show x₁.regs sBeta = radix w; subst hx₁; wram_simp [hbeta])
    (by show x₁.regs sFrontier = F; subst hx₁; wram_simp [hf])
    (by show IntAt w x₁.mem (x₁.regs sPa) _ F; rw [em₁]; subst hx₁; wram_simp; exact hlam)
    (by show IntAt w x₁.mem (x₁.regs sPb) _ F; rw [em₁]; subst hx₁; wram_simp; exact hlam)
    (hfit.of_le (by unfold IntAdd.alloc; rw [max_self]; omega)))
    renamed (natBank_injective _) with y₁ ⟨⟨r₁, i₁, f₁, m₁, -, -, -⟩, o₁⟩
  obtain ⟨F₁, hF₁⟩ : ∃ F', y₁.regs sFrontier = F' := ⟨_, rfl⟩
  replace r₁ : y₁.regs sRes = F := r₁
  replace i₁ : IntAt w y₁.mem F (s.lam κ l + s.lam κ l) F₁ := hF₁ ▸ i₁
  replace f₁ : F₁ ≤ F + IntAdd.alloc (digitLen w (s.lam κ l).natAbs)
      (digitLen w (s.lam κ l).natAbs) := hF₁ ▸ f₁
  replace m₁ : ∀ a < F, y₁.mem a = x.mem a := fun a ha => by rw [m₁ a ha, em₁]
  have q₁ : ∀ q : Fin 105, 30 ≤ q.val → y₁.regs q = x₁.regs q := fun q hq =>
    o₁ q (natBank_ne _ hq)
  have v₁ : y₁.regs pdl = PD ∧ y₁.regs one = 1 := by
    refine ⟨?_, ?_⟩ <;> (rw [q₁ _ (by decide)]; subst hx₁; wram_simp)
  have lt₁ : F < F₁ := i₁.lt
  unfold IntAdd.alloc at f₁
  rw [max_self] at f₁
  have hdl₁ : IntAt w y₁.mem PD (s.d (l.val + 1)) F₁ := (hdl.mono_mem m₁).mono lt₁.le
  have hfPD : Fits w (PD + 1) := hfit.of_le (by have := hdl.lt; omega)
  have hfF : Fits w (F + 1) := hfit.of_le (by omega)
  wram_exec [r₁, hF₁, v₁.1, v₁.2]
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
  wram_call (NatCmp.exec hw (x₂.comap (natBank (k := 12) (n := 105) (by norm_num)))
    (A := (s.d (l.val + 1)).natAbs) (B := (s.lam κ l + s.lam κ l).natAbs)
    (by show Holds w x₂.mem (x₂.regs ncPa) _; rw [em₂]; subst hx₂; wram_simp; exact hdl₁.2.1)
    (by show Holds w x₂.mem (x₂.regs ncPb) _; rw [em₂]; subst hx₂; wram_simp; exact i₁.2.1)
    (by show Fits w (blockEnd w (x₂.regs ncPa) _); subst hx₂; wram_simp
        exact hfit.of_le (by have := hdl₁.2.2; omega))
    (by show Fits w (blockEnd w (x₂.regs ncPb) _); subst hx₂; wram_simp
        exact hfit.of_le (by have := i₁.2.2; omega)))
    renamed (natBank_injective _) with y₂ ⟨⟨r₂, m₂, -, -, -, -⟩, o₂⟩
  have q₂ : ∀ q : Fin 105, 12 ≤ q.val → y₂.regs q = x₂.regs q := fun q hq =>
    o₂ q (natBank_ne _ hq)
  have hm₂ : y₂.mem = y₁.mem := by rw [m₂, em₂]
  have hthru : ∀ q : Fin 105, 80 ≤ q.val → q ≠ one → q ≠ zero → q ≠ rowk → q ≠ addr →
      q ≠ plam → q ≠ pdl → q ≠ t2 → q ≠ frontier → y₂.regs q = x.regs q := by
    intro q hq b₁ b₂ b₃ b₄ b₅ b₆ b₇ b₈
    obtain ⟨c₁, c₂, c₃, c₄, c₅, c₆, -, -, -, -, -, -, -, -, -, -, -⟩ := bank_ne hq
    rw [q₂ q (by omega)]; subst hx₂; wram_simp
    rw [q₁ q (by omega)]; subst hx₁; wram_simp
  have hTa : IntAdd.time (digitLen w (s.lam κ l).natAbs) (digitLen w (s.lam κ l).natAbs) +
      NatCmp.time (digitLen w (s.d (l.val + 1)).natAbs)
        (digitLen w (s.lam κ l + s.lam κ l).natAbs) + 20 ≤ headTime K := by
    unfold IntAdd.time NatCmp.time headTime
    have : 200 * (K + 3) ^ 2 = 200 * (K * K) + 1200 * K + 1800 := by ring
    omega
  have hFr : y₂.regs frontier = F₁ := by
    rw [q₂ _ (by decide)]; subst hx₂; wram_simp
  have hord : y₂.regs ncOrd = if (s.d (l.val + 1)).natAbs < (s.lam κ l + s.lam κ l).natAbs then 0
      else if (s.d (l.val + 1)).natAbs = (s.lam κ l + s.lam κ l).natAbs then 1 else 2 := r₂
  refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun a ha => ?_, by omega, by omega,
    hthru⟩
  · rw [q₂ _ (by decide)]; subst hx₂; wram_simp; rw [q₁ _ (by decide)]; subst hx₁
    wram_simp [hPL]
  · rw [q₂ _ (by decide)]; subst hx₂; wram_simp; rw [q₁ _ (by decide)]; subst hx₁
    wram_simp [hPD']
  · rw [q₂ _ (by decide)]; subst hx₂; wram_simp [r₁]
  · rw [hm₂, hFr]; exact i₁
  · rw [q₂ _ (by decide)]; subst hx₂; wram_simp; rw [q₁ _ (by decide)]; subst hx₁
    wram_simp [hkap, hnn, hplt]
  · rw [q₂ _ (by decide)]; subst hx₂; wram_simp [v₁.2]
  · rw [q₂ _ (by decide)]; subst hx₂; wram_simp; rw [q₁ _ (by decide)]; subst hx₁
    wram_simp
  · rw [hord, ← cond_iff hdpos]
    by_cases hlt : (s.d (l.val + 1)).natAbs < (s.lam κ l + s.lam κ l).natAbs
    · rw [ite_eq_left hlt]
      exact ⟨fun _ => hlt, fun _ => rfl⟩
    · rw [ite_eq_right hlt]
      refine ⟨fun h => ?_, fun h => absurd h hlt⟩
      split_ifs at h
  · rw [hm₂, m₁ a ha]


/-- `(2 λ + d) / (d + d)` is the rounding integer `roundDiv λ d`. -/
theorem roundDiv_eq_add (lam d : ℤ) : (lam + lam + d) / (d + d) = roundDiv lam d := by
  unfold roundDiv
  congr 1 <;> ring

/-- **The rounding integer.** -/
private theorem round_exec {w : ℕ} (hw : 2 ≤ w) (y : Data 105) {K F₁ : ℕ} {lam d : ℤ}
    (hbeta : y.regs beta = radix w) (hhalf : y.regs half = w / 2) (hf : y.regs frontier = F₁)
    (ht2 : IntAt w y.mem (y.regs t2) (lam + lam) F₁) (hpd : IntAt w y.mem (y.regs pdl) d F₁)
    (hd0 : 0 < d) (hlamK : lam.natAbs < 2 ^ K) (hdK : d.natAbs < 2 ^ K)
    (hfit : Fits w (F₁ + roundAlloc K)) :
    ∃ z, ExecWithin w round y z (roundTime K) ∧ F₁ ≤ z.regs rr ∧
      IntAt w z.mem (z.regs rr) (roundDiv lam d) (z.regs frontier) ∧
      F₁ < z.regs frontier ∧ z.regs frontier ≤ F₁ + roundAlloc K ∧
      (∀ a < F₁, z.mem a = y.mem a) ∧
      ∀ q : Fin 105, 80 ≤ q.val → q ≠ aa → q ≠ ee → q ≠ rr → q ≠ frontier →
        z.regs q = y.regs q := by
  have hK1 : 1 ≤ K := lll_one_le_of_ne (by omega) hdK
  obtain ⟨A, hA⟩ : ∃ v, lam + lam + d = v := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ v, d + d = v := ⟨_, rfl⟩
  have h2K : 2 ^ (K + 1) = 2 * 2 ^ K := by rw [pow_succ]; ring
  have h4K : 2 ^ (K + 2) = 4 * 2 ^ K := by rw [pow_add]; norm_num; ring
  have hl2K : (lam + lam).natAbs < 2 ^ (K + 1) := by
    have := Int.natAbs_add_le lam lam; omega
  have hAK : A.natAbs < 2 ^ (K + 2) := by
    rw [← hA]; have := Int.natAbs_add_le (lam + lam) d; omega
  have hEK : E.natAbs < 2 ^ (K + 1) := by
    rw [← hE]; have := Int.natAbs_add_le d d; omega
  have hl2 := lll_digitLen_le hw hl2K
  have hld := lll_digitLen_le hw hdK
  have hlA := lll_digitLen_le hw hAK
  have hlE := lll_digitLen_le hw hEK
  have hnb : Nat.log 2 A.natAbs + 1 ≤ K + 2 := lll_log_lt (by omega) hAK
  have hE0 : E ≠ 0 := by omega
  have hTr : IntAdd.time (digitLen w (lam + lam).natAbs) (digitLen w d.natAbs) +
      IntAdd.time (digitLen w d.natAbs) (digitLen w d.natAbs) +
      IntDiv.time (Nat.log 2 A.natAbs + 1) (digitLen w A.natAbs) (digitLen w E.natAbs) + 30 ≤
        roundTime K := by
    unfold IntAdd.time IntDiv.time roundTime
    have e₁ : (Nat.log 2 A.natAbs + 1) * (70 * (digitLen w A.natAbs + digitLen w E.natAbs) + 160)
        ≤ (K + 2) * (140 * K + 370) := Nat.mul_le_mul hnb (by omega)
    have e₂ : (K + 2) * (140 * K + 370) = 140 * (K * K) + 650 * K + 740 := by ring
    have e₃ : 400 * (K + 3) ^ 2 = 400 * (K * K) + 2400 * K + 3600 := by ring
    omega
  have hAr : IntAdd.alloc (digitLen w (lam + lam).natAbs) (digitLen w d.natAbs) +
      IntAdd.alloc (digitLen w d.natAbs) (digitLen w d.natAbs) +
      IntDiv.alloc (Nat.log 2 A.natAbs + 1) (digitLen w A.natAbs) (digitLen w E.natAbs) ≤
        roundAlloc K := by
    unfold IntAdd.alloc IntDiv.alloc roundAlloc
    have e₁ : (Nat.log 2 A.natAbs + 1) * (digitLen w A.natAbs + 2 * digitLen w E.natAbs + 6)
        ≤ (K + 2) * (3 * K + 10) := Nat.mul_le_mul hnb (by omega)
    have e₂ : (K + 2) * (3 * K + 10) = 3 * (K * K) + 16 * K + 20 := by ring
    have e₃ : 10 * (K + 3) ^ 2 = 10 * (K * K) + 60 * K + 90 := by ring
    have := max_le (show digitLen w (lam + lam).natAbs ≤ K + 1 by omega)
      (show digitLen w d.natAbs ≤ K + 1 by omega)
    have := max_le hld hld
    omega
  obtain ⟨Pt, hPt⟩ : ∃ p, y.regs t2 = p := ⟨_, rfl⟩
  obtain ⟨Pq, hPq⟩ : ∃ p, y.regs pdl = p := ⟨_, rfl⟩
  rw [hPt] at ht2
  rw [hPq] at hpd
  unfold round
  wram_exec [hPt, hPq, hbeta, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = y.mem := by subst hx₁; rfl
  wram_call (IntAdd.exec hw (x₁.comap (natBank (k := 30) (n := 105) (by norm_num)))
    (z₁ := lam + lam) (z₂ := d) (f := F₁)
    (by show x₁.regs sBeta = radix w; subst hx₁; wram_simp [hbeta])
    (by show x₁.regs sFrontier = F₁; subst hx₁; wram_simp [hf])
    (by show IntAt w x₁.mem (x₁.regs sPa) _ F₁; rw [em₁]; subst hx₁; wram_simp; exact ht2)
    (by show IntAt w x₁.mem (x₁.regs sPb) _ F₁; rw [em₁]; subst hx₁; wram_simp; exact hpd)
    (hfit.of_le (by unfold IntAdd.alloc IntDiv.alloc at hAr; unfold IntAdd.alloc; omega)))
    renamed (natBank_injective _) with y₁ ⟨⟨r₁, i₁, f₁, m₁, -, -, -⟩, o₁⟩
  obtain ⟨G₁, hG₁⟩ : ∃ F', y₁.regs sFrontier = F' := ⟨_, rfl⟩
  replace r₁ : y₁.regs sRes = F₁ := r₁
  replace i₁ : IntAt w y₁.mem F₁ A G₁ := hA ▸ hG₁ ▸ i₁
  replace f₁ : G₁ ≤ F₁ + IntAdd.alloc (digitLen w (lam + lam).natAbs) (digitLen w d.natAbs) :=
    hG₁ ▸ f₁
  replace m₁ : ∀ a < F₁, y₁.mem a = y.mem a := fun a ha => by rw [m₁ a ha, em₁]
  have q₁ : ∀ q : Fin 105, 30 ≤ q.val → y₁.regs q = x₁.regs q := fun q hq =>
    o₁ q (natBank_ne _ hq)
  have v₁ : y₁.regs pdl = Pq ∧ y₁.regs beta = radix w ∧ y₁.regs half = w / 2 := by
    refine ⟨?_, ?_, ?_⟩ <;> (rw [q₁ _ (by decide)]; subst hx₁; wram_simp [hPq, hbeta, hhalf])
  have lt₁ : F₁ < G₁ := i₁.lt
  wram_exec [r₁, hG₁, v₁.1, v₁.2.1]
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
  wram_call (IntAdd.exec hw (x₂.comap (natBank (k := 30) (n := 105) (by norm_num)))
    (z₁ := d) (z₂ := d) (f := G₁)
    (by show x₂.regs sBeta = radix w; subst hx₂; wram_simp [v₁.2.1])
    (by show x₂.regs sFrontier = G₁; subst hx₂; wram_simp)
    (by show IntAt w x₂.mem (x₂.regs sPa) _ G₁; rw [em₂]; subst hx₂; wram_simp
        exact (hpd.mono_mem m₁).mono lt₁.le)
    (by show IntAt w x₂.mem (x₂.regs sPb) _ G₁; rw [em₂]; subst hx₂; wram_simp
        exact (hpd.mono_mem m₁).mono lt₁.le)
    (hfit.of_le (by unfold IntAdd.alloc IntDiv.alloc at *; omega)))
    renamed (natBank_injective _) with y₂ ⟨⟨r₂, i₂, f₂, m₂, -, -, -⟩, o₂⟩
  obtain ⟨G₂, hG₂⟩ : ∃ F', y₂.regs sFrontier = F' := ⟨_, rfl⟩
  replace r₂ : y₂.regs sRes = G₁ := r₂
  replace i₂ : IntAt w y₂.mem G₁ E G₂ := hE ▸ hG₂ ▸ i₂
  replace f₂ : G₂ ≤ G₁ + IntAdd.alloc (digitLen w d.natAbs) (digitLen w d.natAbs) := hG₂ ▸ f₂
  replace m₂ : ∀ a < G₁, y₂.mem a = y₁.mem a := fun a ha => by rw [m₂ a ha, em₂]
  have q₂ : ∀ q : Fin 105, 30 ≤ q.val → y₂.regs q = x₂.regs q := fun q hq =>
    o₂ q (natBank_ne _ hq)
  have v₂ : y₂.regs aa = F₁ ∧ y₂.regs beta = radix w ∧ y₂.regs half = w / 2 := by
    refine ⟨?_, ?_, ?_⟩ <;> (rw [q₂ _ (by decide)]; subst hx₂; wram_simp [r₁, v₁.2.1, v₁.2.2])
  have lt₂ : G₁ < G₂ := i₂.lt
  wram_exec [r₂, hG₂, v₂.1, v₂.2.1, v₂.2.2]
  refine WP.name fun x₃ hx₃ => ?_
  have em₃ : x₃.mem = y₂.mem := by subst hx₃; rfl
  wram_call (IntDiv.exec hw (x₃.comap (natBank (k := 45) (n := 105) (by norm_num)))
    (z := A) (d := E) (f := G₂)
    (by show x₃.regs dBeta = radix w; subst hx₃; wram_simp [v₂.2.1])
    (by show x₃.regs dHalf = w / 2; subst hx₃; wram_simp [v₂.2.2])
    (by show x₃.regs dFrontier = G₂; subst hx₃; wram_simp)
    (by show IntAt w x₃.mem (x₃.regs dPa) _ G₂; rw [em₃]; subst hx₃; wram_simp
        exact (i₁.mono_mem m₂).mono lt₂.le)
    (by show IntAt w x₃.mem (x₃.regs dPb) _ G₂; rw [em₃]; subst hx₃; wram_simp; exact i₂)
    hE0 (hfit.of_le (by unfold IntAdd.alloc IntDiv.alloc at *; omega)))
    renamed (natBank_injective _) with y₃ ⟨⟨r₃, R₃, Q₃, f₃, m₃, -, -, -, -⟩, o₃⟩
  obtain ⟨Q, hQ⟩ : ∃ p, y₃.regs dResq = p := ⟨_, rfl⟩
  obtain ⟨G₃, hG₃⟩ : ∃ F', y₃.regs dFrontier = F' := ⟨_, rfl⟩
  have hRQ : G₂ ≤ Q := by
    have h := R₃.lt
    rw [show y₃.regs (natBank (k := 45) (n := 105) (by norm_num) IntDiv.resq) = Q from hQ] at h
    omega
  replace Q₃ : IntAt w y₃.mem Q (A / E) G₃ := hQ ▸ hG₃ ▸ Q₃
  replace f₃ : G₃ ≤ G₂ + IntDiv.alloc (Nat.log 2 A.natAbs + 1) (digitLen w A.natAbs)
      (digitLen w E.natAbs) := hG₃ ▸ f₃
  replace m₃ : ∀ a < G₂, y₃.mem a = y₂.mem a := fun a ha => by rw [m₃ a ha, em₃]
  have q₃ : ∀ q : Fin 105, 45 ≤ q.val → y₃.regs q = x₃.regs q := fun q hq =>
    o₃ q (natBank_ne _ hq)
  have lt₃ : Q < G₃ := Q₃.lt
  have hval : A / E = roundDiv lam d := by rw [← hA, ← hE]; exact roundDiv_eq_add lam d
  rw [hval] at Q₃
  wram_exec [hQ, hG₃]
  refine ⟨by wram_simp; omega, by wram_simp; exact Q₃, by wram_simp; omega,
    by wram_simp; unfold IntAdd.alloc IntDiv.alloc at *; omega, fun a ha => ?_,
    fun q hq b₁ b₂ b₃ b₄ => ?_⟩
  · simp only [Data.set_mem]
    rw [m₃ a (by omega), m₂ a (by omega), m₁ a ha]
  · obtain ⟨-, -, c₃, c₄, c₅, c₆, c₇, c₈, c₉, c₁₀, c₁₁, -, -, -, -, -, -⟩ := bank_ne hq
    wram_simp
    rw [q₃ q (by omega)]; subst hx₃; wram_simp
    rw [q₂ q (by omega)]; subst hx₂; wram_simp
    rw [q₁ q (by omega)]; subst hx₁; wram_simp


/-- The basis after `rows`: row `κ` is `b_κ − r b_l`. -/
def redB {n m : ℕ} (s : IState n m) (κ l : Fin n) (r : ℤ) (i c : ℕ) : ℤ :=
  if i = κ.val then tabAt s.b κ c - r * tabAt s.b l c else tabAt s.b i c

/-- `λ` after `rows`: `λ_κj − r λ_lj` for `j < l`, `λ_κl − r d_{l+1}`, the rest unchanged. -/
def redLam {n m : ℕ} (s : IState n m) (κ l : Fin n) (r : ℤ) (i j : ℕ) : ℤ :=
  if i = κ.val ∧ j < l.val then tabAt s.lam κ j - r * tabAt s.lam l j
  else if i = κ.val ∧ j = l.val then s.lam κ l - r * s.d (l.val + 1)
  else tabAt s.lam i j

/-- **The rows.** -/
private theorem rows_exec {w : ℕ} (hw : 2 ≤ w) (y : Data 105) {n m : ℕ} {s : IState n m}
    {κ l : Fin n} {r : ℤ} {Pb Pl Pd lo hi F₂ K : ℕ}
    (hbeta : y.regs beta = radix w) (hf : y.regs frontier = F₂)
    (hpbt : y.regs pbt = Pb + 2) (hplt : y.regs plt = Pl + 2) (hpdc : y.regs pdc = Pd + 1)
    (hmm : y.regs mm = m) (hnn : y.regs nn = n) (hkap : y.regs kap = κ.val)
    (hll : y.regs ll = l.val) (hrowk : y.regs rowk = Pl + 2 + κ.val * n)
    (hone : y.regs one = 1) (hlay : TabsLayout Pb Pl Pd n m lo hi) (hhiF : hi ≤ F₂)
    (hst : StAt w y.mem Pb Pl Pd s lo hi F₂) (hr : IntOut w y.mem (y.regs rr) r lo hi F₂)
    (hB : LLLBnd K s) (hrK : r.natAbs < 2 ^ (K + 2)) (hlk : l < κ)
    (hfit : Fits w (F₂ + rowsAlloc n m K)) :
    ∃ z, ExecWithin w rows y z (rowsTime n m K) ∧
      TabsAt w z.mem Pb Pl Pd n m (redB s κ l r) (redLam s κ l r) s.d lo hi (z.regs frontier) ∧
      (∀ a < F₂, (a < lo ∨ hi ≤ a) → z.mem a = y.mem a) ∧ F₂ ≤ z.regs frontier ∧
      z.regs frontier ≤ F₂ + rowsAlloc n m K := by
  obtain ⟨hlo, hPl, hPd, hhi⟩ := hlay
  have hκn := κ.2
  have hln := l.2
  have hlk' : l.val < κ.val := hlk
  have hm1 : κ.val * m + m ≤ n * m := by
    have := Nat.mul_le_mul_right m (show κ.val + 1 ≤ n by omega)
    rw [Nat.succ_mul] at this; omega
  have hm2 : l.val * m + m ≤ κ.val * m := by
    have := Nat.mul_le_mul_right m (show l.val + 1 ≤ κ.val by omega)
    rw [Nat.succ_mul] at this; omega
  have hn1 : κ.val * n + n ≤ n * n := by
    have := Nat.mul_le_mul_right n (show κ.val + 1 ≤ n by omega)
    rw [Nat.succ_mul] at this; omega
  have hn2 : l.val * n + n ≤ κ.val * n := by
    have := Nat.mul_le_mul_right n (show l.val + 1 ≤ κ.val by omega)
    rw [Nat.succ_mul] at this; omega
  have hKK : 2 ^ K ≤ 2 ^ (K + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hal : LLLVec.alloc l.val (K + 2) ≤ LLLVec.alloc n (K + 2) :=
    Nat.mul_le_mul_right _ (by omega)
  have htl : LLLVec.time l.val (K + 2) ≤ LLLVec.time n (K + 2) := by
    unfold LLLVec.time
    have := Nat.mul_le_mul_right (LLLVec.cellTime (K + 2) + 5) (show l.val ≤ n by omega)
    omega
  obtain ⟨Pr, hPr⟩ : ∃ p, y.regs rr = p := ⟨_, rfl⟩
  rw [hPr] at hr
  unfold rowsAlloc at hfit ⊢
  unfold rowsTime
  have h1 : Fits w 1 := fits_one (by omega)
  have hf₁ : Fits w (κ.val * m) := hfit.of_le (by omega)
  have hf₂ : Fits w (Pb + 2 + κ.val * m) := hfit.of_le (by omega)
  have hf₃ : Fits w (l.val * m) := hfit.of_le (by omega)
  have hf₄ : Fits w (Pb + 2 + l.val * m) := hfit.of_le (by omega)
  have hf₅ : Fits w (l.val * n) := hfit.of_le (by omega)
  have hf₆ : Fits w (Pl + 2 + l.val * n) := hfit.of_le (by omega)
  have hf₇ : Fits w (Pl + 2 + κ.val * n + l.val) := hfit.of_le (by omega)
  have hf₈ : Fits w (Pd + 1 + l.val) := hfit.of_le (by omega)
  have hf₉ : Fits w (Pd + 1 + l.val + 1) := hfit.of_le (by omega)
  unfold rows
  -- the row of the basis
  wram_exec [hkap, hmm, hpbt, hll, hPr, hbeta, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = y.mem := by subst hx₁; rfl
  wram_call (LLLAxpyW.exec hw (x₁.comap (natBank (k := 80) (n := 105) (by norm_num)))
    (T := Pb + 2 + κ.val * m) (Sr := Pb + 2 + l.val * m) (N := m) (K := K + 2) (lo := lo)
    (hi := hi) (F := F₂) (u := fun c => tabAt s.b κ.val c) (v := fun c => tabAt s.b l.val c)
    (r := r)
    (by show x₁.regs xBeta = radix w; subst hx₁; wram_simp [hbeta])
    (by show x₁.regs xFrontier = F₂; subst hx₁; wram_simp [hf])
    (by show x₁.regs xTgt = Pb + 2 + κ.val * m; subst hx₁; wram_simp)
    (by show x₁.regs xSrc = Pb + 2 + l.val * m; subst hx₁; wram_simp)
    (by show x₁.regs xLen = m; subst hx₁; wram_simp [hmm])
    (by omega) (by omega) (by omega) (Or.inl (by omega)) hhiF
    (fun c hc => by simp only [Data.comap_mem]; rw [em₁]; exact hst.b κ.val hκn c hc)
    (fun c hc => by simp only [Data.comap_mem]; rw [em₁]; exact hst.b l.val hln c hc)
    (by show IntOut w x₁.mem (x₁.regs xPr) r lo hi F₂; rw [em₁]; subst hx₁; wram_simp; exact hr)
    (fun c _ => lt_of_lt_of_le (hB.b_lt _ _) hKK) (fun c _ => lt_of_lt_of_le (hB.b_lt _ _) hKK)
    hrK (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₁ ⟨⟨u₁, m₁, f₁, f₁'⟩, o₁⟩
  obtain ⟨G₁, hG₁⟩ : ∃ F', y₁.regs xFrontier = F' := ⟨_, rfl⟩
  replace u₁ : ∀ c < m, IntOut w y₁.mem (y₁.mem (Pb + 2 + κ.val * m + c))
      (tabAt s.b κ.val c - r * tabAt s.b l.val c) lo hi G₁ := hG₁ ▸ u₁
  replace m₁ : ∀ a < F₂, (a < Pb + 2 + κ.val * m ∨ Pb + 2 + κ.val * m + m ≤ a) →
      y₁.mem a = y.mem a := fun a ha h => by rw [m₁ a ha h, em₁]
  replace f₁ : F₂ ≤ G₁ := hG₁ ▸ f₁
  replace f₁' : G₁ ≤ F₂ + LLLVec.alloc m (K + 2) := hG₁ ▸ f₁'
  have q₁ : ∀ q : Fin 105, 80 ≤ q.val → y₁.regs q = x₁.regs q := fun q hq =>
    o₁ q (natBank_ne _ hq)
  have v₁ : y₁.regs ll = l.val ∧ y₁.regs nn = n ∧ y₁.regs plt = Pl + 2 ∧
      y₁.regs rowk = Pl + 2 + κ.val * n ∧ y₁.regs rr = Pr ∧ y₁.regs beta = radix w ∧
      y₁.regs pdc = Pd + 1 ∧ y₁.regs one = 1 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (rw [q₁ _ (by decide)]; subst hx₁; wram_simp [hll, hnn, hplt, hrowk, hPr, hbeta, hpdc, hone])
  obtain ⟨v₁l, v₁n, v₁plt, v₁row, v₁r, v₁beta, v₁pdc, v₁one⟩ := v₁
  have hfr₁ : ∀ a < F₂, (a < lo ∨ hi ≤ a) → y₁.mem a = y.mem a := fun a ha h =>
    m₁ a ha (by omega)
  have hlam₁ : ∀ i < n, ∀ j < n, y₁.mem (Pl + 2 + i * n + j) = y.mem (Pl + 2 + i * n + j) :=
    fun i hi j hj => m₁ _ (by have := lll_row_lt hi hj; omega) (Or.inr (by omega))
  have hd₁ : ∀ l' ≤ n, y₁.mem (Pd + 1 + l') = y.mem (Pd + 1 + l') :=
    fun l' hl' => m₁ _ (by omega) (Or.inr (by omega))
  -- the row of `λ`
  wram_exec [hG₁, v₁l, v₁n, v₁plt, v₁row, v₁r, v₁beta]
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
  wram_call (LLLAxpyW.exec hw (x₂.comap (natBank (k := 80) (n := 105) (by norm_num)))
    (T := Pl + 2 + κ.val * n) (Sr := Pl + 2 + l.val * n) (N := l.val) (K := K + 2) (lo := lo)
    (hi := hi) (F := G₁) (u := fun j => tabAt s.lam κ.val j)
    (v := fun j => tabAt s.lam l.val j) (r := r)
    (by show x₂.regs xBeta = radix w; subst hx₂; wram_simp [v₁beta])
    (by show x₂.regs xFrontier = G₁; subst hx₂; wram_simp)
    (by show x₂.regs xTgt = Pl + 2 + κ.val * n; subst hx₂; wram_simp [v₁row])
    (by show x₂.regs xSrc = Pl + 2 + l.val * n; subst hx₂; wram_simp)
    (by show x₂.regs xLen = l.val; subst hx₂; wram_simp [v₁l])
    (by omega) (by omega) (by omega) (Or.inl (by omega)) (by omega)
    (fun j hj => by
      simp only [Data.comap_mem]
      rw [em₂, hlam₁ κ.val hκn j (by omega)]
      exact ((hst.lam κ.val hκn j (by omega)).frame hfr₁ (by omega)).mono f₁)
    (fun j hj => by
      simp only [Data.comap_mem]
      rw [em₂, hlam₁ l.val hln j (by omega)]
      exact ((hst.lam l.val hln j (by omega)).frame hfr₁ (by omega)).mono f₁)
    (by show IntOut w x₂.mem (x₂.regs xPr) r lo hi G₁; rw [em₂]; subst hx₂; wram_simp [v₁r]
        exact (hr.frame hfr₁ (by omega)).mono f₁)
    (fun j hj => lt_of_lt_of_le (hB.lam_lt _ _ (by omega)) hKK)
    (fun j hj => lt_of_lt_of_le (hB.lam_lt _ _ hj) hKK) hrK (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₂ ⟨⟨u₂, m₂, f₂, f₂'⟩, o₂⟩
  obtain ⟨G₂, hG₂⟩ : ∃ F', y₂.regs xFrontier = F' := ⟨_, rfl⟩
  replace u₂ : ∀ j < l.val, IntOut w y₂.mem (y₂.mem (Pl + 2 + κ.val * n + j))
      (tabAt s.lam κ.val j - r * tabAt s.lam l.val j) lo hi G₂ := hG₂ ▸ u₂
  replace m₂ : ∀ a < G₁, (a < Pl + 2 + κ.val * n ∨ Pl + 2 + κ.val * n + l.val ≤ a) →
      y₂.mem a = y₁.mem a := fun a ha h => by rw [m₂ a ha h, em₂]
  replace f₂ : G₁ ≤ G₂ := hG₂ ▸ f₂
  replace f₂' : G₂ ≤ G₁ + LLLVec.alloc l.val (K + 2) := hG₂ ▸ f₂'
  have q₂ : ∀ q : Fin 105, 80 ≤ q.val → y₂.regs q = x₂.regs q := fun q hq =>
    o₂ q (natBank_ne _ hq)
  have v₂ : y₂.regs rowk = Pl + 2 + κ.val * n ∧ y₂.regs ll = l.val ∧ y₂.regs pdc = Pd + 1 ∧
      y₂.regs one = 1 ∧ y₂.regs rr = Pr ∧ y₂.regs beta = radix w := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (rw [q₂ _ (by decide)]; subst hx₂; wram_simp [v₁row, v₁l, v₁pdc, v₁one, v₁r, v₁beta])
  obtain ⟨v₂row, v₂l, v₂pdc, v₂one, v₂r, v₂beta⟩ := v₂
  have hfr₂ : ∀ a < G₁, (a < lo ∨ hi ≤ a) → y₂.mem a = y₁.mem a := fun a ha h =>
    m₂ a ha (by omega)
  -- the entry `(κ, l)` of `λ`
  wram_exec [hG₂, v₂row, v₂l, v₂pdc, v₂one, v₂r, v₂beta]
  refine WP.name fun x₃ hx₃ => ?_
  have em₃ : x₃.mem = y₂.mem := by subst hx₃; rfl
  have hcell₃ : y₂.mem (Pl + 2 + κ.val * n + l.val) = y.mem (Pl + 2 + κ.val * n + l.val) := by
    rw [m₂ _ (by omega) (Or.inr (by omega)), hlam₁ κ.val hκn l.val hln]
  have hdcell : Pd + 1 + l.val + 1 = Pd + 1 + (l.val + 1) := by omega
  have hcell₃' : y₂.mem (Pd + 1 + l.val + 1) = y.mem (Pd + 1 + (l.val + 1)) := by
    rw [m₂ _ (by omega) (Or.inr (by omega)), hdcell, hd₁ _ (by omega)]
  have hfr₁₂ : ∀ a < F₂, (a < lo ∨ hi ≤ a) → y₂.mem a = y.mem a := fun a ha h => by
    rw [hfr₂ a (by omega) h, hfr₁ a ha h]
  wram_call (LLLAxpyW.exec hw (x₃.comap (natBank (k := 80) (n := 105) (by norm_num)))
    (T := Pl + 2 + κ.val * n + l.val) (Sr := Pd + 1 + l.val + 1) (N := 1) (K := K + 2)
    (lo := lo) (hi := hi) (F := G₂) (u := fun _ => tabAt s.lam κ.val l.val)
    (v := fun _ => s.d (l.val + 1)) (r := r)
    (by show x₃.regs xBeta = radix w; subst hx₃; wram_simp [v₂beta])
    (by show x₃.regs xFrontier = G₂; subst hx₃; wram_simp)
    (by show x₃.regs xTgt = Pl + 2 + κ.val * n + l.val; subst hx₃; wram_simp)
    (by show x₃.regs xSrc = Pd + 1 + l.val + 1; subst hx₃; wram_simp)
    (by show x₃.regs xLen = 1; subst hx₃; wram_simp [v₂one])
    (by omega) (by omega) (by omega) (Or.inr (by omega)) (by omega)
    (fun i hi => by
      obtain rfl : i = 0 := by omega
      simp only [Data.comap_mem]
      rw [Nat.add_zero, em₃, hcell₃]
      exact ((hst.lam κ.val hκn l.val hln).frame hfr₁₂ (by omega)).mono (by omega))
    (fun i hi => by
      obtain rfl : i = 0 := by omega
      simp only [Data.comap_mem]
      rw [Nat.add_zero, em₃, hcell₃']
      exact ((hst.d (l.val + 1) (by omega)).frame hfr₁₂ (by omega)).mono (by omega))
    (by show IntOut w x₃.mem (x₃.regs xPr) r lo hi G₂; rw [em₃]; subst hx₃; wram_simp [v₂r]
        exact (hr.frame hfr₁₂ (by omega)).mono (by omega))
    (fun i _ => lt_of_lt_of_le (hB.lam_lt _ _ hlk') hKK)
    (fun i _ => lt_of_lt_of_le (hB.d_lt _ (by omega)) hKK) hrK (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₃ ⟨⟨u₃, m₃, f₃, f₃'⟩, o₃⟩
  obtain ⟨G₃, hG₃⟩ : ∃ F', y₃.regs xFrontier = F' := ⟨_, rfl⟩
  replace u₃ : ∀ i < 1, IntOut w y₃.mem (y₃.mem (Pl + 2 + κ.val * n + l.val + i))
      (tabAt s.lam κ.val l.val - r * s.d (l.val + 1)) lo hi G₃ := hG₃ ▸ u₃
  replace m₃ : ∀ a < G₂, (a < Pl + 2 + κ.val * n + l.val ∨ Pl + 2 + κ.val * n + l.val + 1 ≤ a) →
      y₃.mem a = y₂.mem a := fun a ha h => by rw [m₃ a ha h, em₃]
  replace f₃ : G₂ ≤ G₃ := hG₃ ▸ f₃
  replace f₃' : G₃ ≤ G₂ + LLLVec.alloc 1 (K + 2) := hG₃ ▸ f₃'
  have hfr₃ : ∀ a < G₂, (a < lo ∨ hi ≤ a) → y₃.mem a = y₂.mem a := fun a ha h =>
    m₃ a ha (by omega)
  have hfr : ∀ a < F₂, (a < lo ∨ hi ≤ a) → y₃.mem a = y.mem a := fun a ha h => by
    rw [hfr₃ a (by omega) h, hfr₁₂ a ha h]
  have hfr₁₃ : ∀ a < G₁, (a < lo ∨ hi ≤ a) → y₃.mem a = y₁.mem a := fun a ha h => by
    rw [hfr₃ a (by omega) h, hfr₂ a ha h]
  wram_exec [hG₃]
  refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_⟩, fun i hi c hc => ?_, fun i hi j hj => ?_, fun l' hl' => ?_⟩,
    fun a ha h => ?_, by wram_simp; omega, by wram_simp; omega⟩
  -- the headers
  all_goals simp only [Data.set_mem, Data.set_regs, Function.update_self]
  · rw [m₃ _ (by omega) (Or.inl (by omega)), m₂ _ (by omega) (Or.inl (by omega)),
      m₁ _ (by omega) (Or.inl (by omega))]
    exact hst.hdr.1
  · rw [m₃ _ (by omega) (Or.inl (by omega)), m₂ _ (by omega) (Or.inl (by omega)),
      m₁ _ (by omega) (Or.inl (by omega))]
    exact hst.hdr.2.1
  · rw [m₃ _ (by omega) (Or.inl (by omega)), m₂ _ (by omega) (Or.inl (by omega)),
      m₁ _ (by omega) (Or.inr (by omega))]
    exact hst.hdr.2.2.1
  · rw [m₃ _ (by omega) (Or.inl (by omega)), m₂ _ (by omega) (Or.inl (by omega)),
      m₁ _ (by omega) (Or.inr (by omega))]
    exact hst.hdr.2.2.2.1
  · rw [m₃ _ (by omega) (Or.inr (by omega)), m₂ _ (by omega) (Or.inr (by omega)),
      m₁ _ (by omega) (Or.inr (by omega))]
    exact hst.hdr.2.2.2.2
  -- the basis
  · have hrc := lll_row_lt hi hc
    have hc₃ : y₃.mem (Pb + 2 + i * m + c) = y₁.mem (Pb + 2 + i * m + c) := by
      rw [m₃ _ (by omega) (Or.inl (by omega)), m₂ _ (by omega) (Or.inl (by omega))]
    rw [hc₃]
    unfold redB
    by_cases hik : i = κ.val
    · subst hik
      rw [ite_eq_left rfl]
      exact (u₁ c hc).frame hfr₁₃ (by omega) |>.mono (by omega)
    · rw [ite_eq_right hik]
      have hout := lll_row_out hik hc
      rw [m₁ _ (by omega) (by omega)]
      exact ((hst.b i hi c hc).frame hfr (by omega)).mono (by omega)
  -- `λ`
  · have hrc := lll_row_lt hi hj
    unfold redLam
    by_cases hik : i = κ.val
    · subst hik
      by_cases hjl : j < l.val
      · rw [ite_eq_left ⟨rfl, hjl⟩, m₃ _ (by omega) (Or.inl (by omega))]
        exact ((u₂ j hjl).frame hfr₃ (by omega)).mono (by omega)
      · rw [ite_eq_right (fun h => hjl h.2)]
        by_cases hjl' : j = l.val
        · subst hjl'
          rw [ite_eq_left ⟨rfl, rfl⟩]
          have h := u₃ 0 (by omega)
          rw [Nat.add_zero, tabAt_fin] at h
          exact h.mono (by omega)
        · rw [ite_eq_right (fun h => hjl' h.2), m₃ _ (by omega) (Or.inr (by omega)),
            m₂ _ (by omega) (Or.inr (by omega)), hlam₁ _ hκn j hj]
          exact ((hst.lam _ hκn j hj).frame hfr (by omega)).mono (by omega)
    · rw [ite_eq_right (fun h => hik h.1), ite_eq_right (fun h => hik h.1)]
      have hout := lll_row_out hik hj
      rw [m₃ _ (by omega) (by omega), m₂ _ (by omega) (by omega), hlam₁ i hi j hj]
      exact ((hst.lam i hi j hj).frame hfr (by omega)).mono (by omega)
  -- `d`
  · rw [m₃ _ (by omega) (Or.inr (by omega)), m₂ _ (by omega) (Or.inr (by omega)),
      hd₁ l' hl']
    exact ((hst.d l' hl').frame hfr (by omega)).mono (by omega)
  -- the frame
  · exact hfr a ha h


/-- **The step `(*)` on the word RAM** (`iRed`). For the tables of a state `s` (`StAt`) in the
table region `[lo, hi)` below the frontier `F`, all of whose integers are below `2 ^ K`
(`LLLBnd K s`), and `l < κ < n` in `ll` and `kap`, the program updates the tables to those of
`iRed s κ l`, within `time n m K` instructions and `alloc n m K` cells. Memory below `F` outside
the table region is unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 105) {n m : ℕ} {s : IState n m} {κ l : Fin n}
    {Pb Pl Pd lo hi F K : ℕ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = F)
    (hpbt : x.regs pbt = Pb + 2) (hplt : x.regs plt = Pl + 2) (hpdc : x.regs pdc = Pd + 1)
    (hmm : x.regs mm = m) (hnn : x.regs nn = n) (hkap : x.regs kap = κ.val)
    (hll : x.regs ll = l.val) (hlk : l < κ) (hlay : TabsLayout Pb Pl Pd n m lo hi)
    (hhiF : hi ≤ F) (hst : StAt w x.mem Pb Pl Pd s lo hi F) (hB : LLLBnd K s)
    (hfit : Fits w (F + alloc n m K)) :
    ∃ y, ExecWithin w program x y (time n m K) ∧
      StAt w y.mem Pb Pl Pd (iRed s κ l) lo hi (y.regs frontier) ∧
      (∀ a < F, (a < lo ∨ hi ≤ a) → y.mem a = x.mem a) ∧
      F ≤ y.regs frontier ∧ y.regs frontier ≤ F + alloc n m K := by
  unfold alloc at hfit ⊢
  unfold time
  have hκn := κ.2
  have hln := l.2
  have hlk' : l.val < κ.val := hlk
  have hlamK : (s.lam κ l).natAbs < 2 ^ K := by
    have := hB.lam_lt κ.val l.val hlk'
    rwa [tabAt_fin] at this
  have hdK : (s.d (l.val + 1)).natAbs < 2 ^ K := hB.d_lt _ (by omega)
  have hd₀ : 0 < s.d (l.val + 1) := by have := hB.d_pos (l.val + 1) (by omega); omega
  unfold program
  refine WP.exists_execWithin (WP.seq ?_)
  wram_call (head_exec hw x hbeta hf hplt hpdc hnn hkap hll hlay hhiF hst hB hlk
    (hfit.of_le (by omega)))
    with y₁ ⟨hplam, hpdl, ht2, hint2, hrowk, hone, hzero, hord, hmem, hlt, hle, hthru⟩
  obtain ⟨F₁, hF₁⟩ : ∃ F', y₁.regs frontier = F' := ⟨_, rfl⟩
  rw [hF₁] at hint2 hlt hle
  have k₁ : y₁.regs beta = radix w ∧ y₁.regs half = w / 2 ∧ y₁.regs pbt = Pb + 2 ∧
      y₁.regs plt = Pl + 2 ∧ y₁.regs pdc = Pd + 1 ∧ y₁.regs mm = m ∧ y₁.regs nn = n ∧
      y₁.regs kap = κ.val ∧ y₁.regs ll = l.val := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (rwa [hthru _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)])
  obtain ⟨k₁β, k₁h, k₁b, k₁l, k₁d, k₁m, k₁n, k₁k, k₁ll⟩ := k₁
  have hst₁ : StAt w y₁.mem Pb Pl Pd s lo hi F₁ := (hst.of_mem hlay hhiF hmem).mono (by omega)
  have hlay' := hlay
  obtain ⟨hlo, hPl, hPd, hhi⟩ := hlay'
  have hdl₁ : IntAt w y₁.mem (y₁.regs pdl) (s.d (l.val + 1)) F₁ := by
    rw [hpdl, ← hmem _ (by omega)]
    exact (hst₁.d (l.val + 1) (by omega)).intAt (by omega)
  by_cases hc : s.d (l.val + 1) < 2 * |s.lam κ l|
  · have hord0 : y₁.regs ncOrd = 0 := hord.2 hc
    wram_exec [hord0, hzero]
    wram_call (round_exec hw y₁ (K := K) (F₁ := F₁) (lam := s.lam κ l) (d := s.d (l.val + 1))
      k₁β k₁h hF₁ (by rw [ht2]; exact hint2) hdl₁ hd₀ hlamK hdK (hfit.of_le (by omega)))
      with y₂ ⟨hrr, hrint, hlt₂, hle₂, hmem₂, hthru₂⟩
    obtain ⟨F₂, hF₂⟩ : ∃ F', y₂.regs frontier = F' := ⟨_, rfl⟩
    rw [hF₂] at hrint hlt₂ hle₂
    have k₂ : y₂.regs beta = radix w ∧ y₂.regs pbt = Pb + 2 ∧ y₂.regs plt = Pl + 2 ∧
        y₂.regs pdc = Pd + 1 ∧ y₂.regs mm = m ∧ y₂.regs nn = n ∧ y₂.regs kap = κ.val ∧
        y₂.regs ll = l.val ∧ y₂.regs rowk = Pl + 2 + κ.val * n ∧ y₂.regs one = 1 := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        (rwa [hthru₂ _ (by decide) (by decide) (by decide) (by decide) (by decide)])
    obtain ⟨k₂β, k₂b, k₂l, k₂d, k₂m, k₂n, k₂k, k₂ll, k₂row, k₂one⟩ := k₂
    have hst₂ : StAt w y₂.mem Pb Pl Pd s lo hi F₂ :=
      (hst₁.of_mem hlay (by omega) hmem₂).mono (by omega)
    have hrK : (roundDiv (s.lam κ l) (s.d (l.val + 1))).natAbs < 2 ^ (K + 2) := by
      have h1 := Int.natAbs_ediv_le_natAbs (2 * s.lam κ l + s.d (l.val + 1))
        (2 * s.d (l.val + 1))
      have h2 := Int.natAbs_add_le (2 * s.lam κ l) (s.d (l.val + 1))
      have h3 : (2 * s.lam κ l).natAbs = 2 * (s.lam κ l).natAbs := by
        rw [Int.natAbs_mul]; rfl
      have h4 : 2 ^ (K + 2) = 4 * 2 ^ K := by rw [pow_add]; norm_num; ring
      unfold roundDiv
      omega
    wram_call (rows_exec hw y₂ (s := s) (κ := κ) (l := l)
      (r := roundDiv (s.lam κ l) (s.d (l.val + 1))) k₂β hF₂ k₂b k₂l k₂d k₂m k₂n k₂k k₂ll
      k₂row k₂one hlay (by omega) hst₂ (IntOut.new hrint (by omega)) hB hrK hlk
      (hfit.of_le (by omega)))
      with y₃ ⟨htabs, hfr₃, hle₃, hle₃'⟩
    refine ⟨by omega, ?_, fun a ha h => ?_, by omega, by omega⟩
    · refine htabs.congr (fun i hi c hc' => ?_) (fun i hi j hj => ?_) (fun l' _ => ?_)
      · rw [iRed_b hc hi hc']; rfl
      · rw [iRed_lam hc hi hj]; rfl
      · rw [iRed_d]
    · rw [hfr₃ a (by omega) h, hmem₂ a (by omega), hmem a ha]
  · have hord1 : y₁.regs ncOrd ≠ 0 := fun h => hc (hord.1 h)
    have e : ∀ v, (y₁.set tmp v).regs frontier = F₁ := fun v => by wram_simp [hF₁]
    wram_exec [hzero, hord1]
    refine ⟨?_, fun a ha _ => by wram_simp; exact hmem a ha, by rw [e]; omega, by rw [e]; omega⟩
    rw [e, iRed_of_not hc]
    exact hst₁

/-- `LLLRedW.exec` on renamed registers. -/
theorem exec_rename {r' w : ℕ} (g : Fin 105 → Fin r') (hg : g.Injective) (hw : 2 ≤ w)
    (x : Data r') {n m : ℕ} {s : IState n m} {κ l : Fin n} {Pb Pl Pd lo hi F K : ℕ}
    (hbeta : x.regs (g beta) = radix w) (hhalf : x.regs (g half) = w / 2)
    (hf : x.regs (g frontier) = F) (hpbt : x.regs (g pbt) = Pb + 2)
    (hplt : x.regs (g plt) = Pl + 2) (hpdc : x.regs (g pdc) = Pd + 1) (hmm : x.regs (g mm) = m)
    (hnn : x.regs (g nn) = n) (hkap : x.regs (g kap) = κ.val) (hll : x.regs (g ll) = l.val)
    (hlk : l < κ) (hlay : TabsLayout Pb Pl Pd n m lo hi) (hhiF : hi ≤ F)
    (hst : StAt w x.mem Pb Pl Pd s lo hi F) (hB : LLLBnd K s)
    (hfit : Fits w (F + alloc n m K)) :
    ∃ y, ExecWithin w (program.rename g) x y (time n m K) ∧
      StAt w y.mem Pb Pl Pd (iRed s κ l) lo hi (y.regs (g frontier)) ∧
      (∀ a < F, (a < lo ∨ hi ≤ a) → y.mem a = x.mem a) ∧
      F ≤ y.regs (g frontier) ∧ y.regs (g frontier) ≤ F + alloc n m K ∧
      ∀ j, (∀ i, g i ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hbeta hhalf hf hpbt hplt hpdc hmm hnn hkap hll
      hlk hlay hhiF hst hB hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, hframe⟩

end LLLRedW

end ShortestVectorLIP.WordRAM
