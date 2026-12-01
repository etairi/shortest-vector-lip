import ShortestVectorLIP.WordRAM.FactorLA.SylTableW
import ShortestVectorLIP.WordRAM.FactorLA.DerivW

/-!
# The resultants `|R(f, g)|` and `|R(f, f′)|` on the word RAM

The first step of the factoring algorithm (3.5) of Lenstra–Lenstra–Lovász [LLL82, §3] computes
the resultant `R(f, f′)`. At Level F it is `Factoring.discrResAbs f = resAbs f f′ n (n − 1)`
(`n = deg f`), with `Factoring.resAbs f g m n = bareissDetAbs (sylTable f g m n) (m + n)`: Bareiss
elimination of the Sylvester matrix, and `|pivotDet|` if all `m + n` columns are pivots, `0`
otherwise (`Factoring/Resultant.lean`; `resAbs_eq`: it is `|R(f, g)|` with formal degrees `m`, `n`).
This file computes both exactly on the word RAM. No numbered statement of the paper is proved here.

## The programs

* `ResAbsW.program` (126 registers; `SylTableW` runs in the bank `0, …, 29`, `BareissElimColsW` in
  `0, …, 110`): it builds `sylTable f g m n` at the frontier (`SylTableW`), runs the elimination on
  all its `m + n` columns (`BareissElimColsW`, so the final state is
  `bareissElim (sylTable f g m n)`), and reads the number of pivots in the state record. If it is
  `m + n`, the result is the magnitude block of the final pivot determinant (shared, in the state);
  otherwise it is a fresh block of `0`. The result is a natural number (`NatAt`), the input format
  of `SmallPrimeW`.
* `DiscrResAbsW.program` (136 registers; `TrimZ`, `DerivW` and `ResAbsW` run in the banks
  `0, …, 12`, `0, …, 47` and `0, …, 125`): the degree `n = deg f` (`TrimZ`), the derivative `f′`
  (`DerivW`), and `resAbs f f′ n (n − 1)` (`ResAbsW`).

## Costs

For entries of `f` and `g` of absolute value at most `B` and any `K` with
`⌊log₂ (stageEntryBound (m + n) (m + n) B)⌋ + 1 ≤ K` (the digit bound of the elimination,
`bareissInv_entry_bound`), `ResAbsW` takes at most
`ResAbsW.time m n K = SylTableW.time m n + BareissElimColsW.time (m + n) (m + n) (m + n) K + 30`
instructions and `ResAbsW.alloc m n K = SylTableW.alloc m n +
BareissElimColsW.alloc (m + n) (m + n) (m + n) K + 1` cells. Both are monotone in `K`
(`bareissTime_mono`, `bareissAlloc_mono`), so any bound on the digit count can be plugged in.

For `f` of length `L` with entries below `2 ^ K`, `DiscrResAbsW` takes at most
`DiscrResAbsW.time L K Kd = TrimZ.time L + DerivW.time L K + ResAbsW.time L L Kd + 22`
instructions and `DiscrResAbsW.alloc L K Kd = DerivW.alloc L K + ResAbsW.alloc L L Kd + 2` cells,
for any digit bound `Kd` of the elimination; `Kd = discrK L K = (2L + 1)(3L + K + 3) + 1` always
works (`log_stageEntryBound_discr_le`), so all costs are explicit polynomials in `L` and `K`.

## References

* [LLL82] A. K. Lenstra, H. W. Lenstra, Jr., L. Lovász, *Factoring polynomials with rational
  coefficients*, Math. Ann. 261 (1982), 515–534.
-/

namespace ShortestVectorLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword Cslib.LinearAlgebra ShortestVectorLIP.Factoring

namespace ResAbsW

/-! ### Level-F facts -/

/-- `BareissElimColsW.time` is monotone. -/
theorem bareissTime_mono {m m' n n' c c' K K' : ℕ} (hm : m ≤ m') (hn : n ≤ n') (hc : c ≤ c')
    (hK : K ≤ K') : BareissElimColsW.time m n c K ≤ BareissElimColsW.time m' n' c' K' := by
  unfold BareissElimColsW.time BareissStepW.time BareissEntry.time
  gcongr

/-- `BareissElimColsW.alloc` is monotone. -/
theorem bareissAlloc_mono {m m' n n' c c' K K' : ℕ} (hm : m ≤ m') (hn : n ≤ n') (hc : c ≤ c')
    (hK : K ≤ K') : BareissElimColsW.alloc m n c K ≤ BareissElimColsW.alloc m' n' c' K' := by
  unfold BareissElimColsW.alloc BareissStepW.alloc BareissEntry.alloc
  gcongr

/-- The entries of the Sylvester table are entries of `f`, of `g`, or `0`. -/
theorem sylTable_abs_le {f g : List ℤ} {m n B : ℕ} (hf : ∀ a ∈ f, |a| ≤ (B : ℤ))
    (hg : ∀ a ∈ g, |a| ≤ (B : ℤ)) :
    ∀ (i : Fin (sylTable f g m n).numRows) (j : Fin (sylTable f g m n).numCols),
      |(sylTable f g m n).toMatrix i j| ≤ (B : ℤ) := by
  intro i j
  rw [IntTable.toMatrix_apply]
  simp only [IntTable.entry, sylTable]
  rw [Cslib.rowEntry_tabulateTable_of_lt (r := m + n) (c := m + n) _ i.isLt j.isLt]
  have hgD : ∀ (l : List ℤ) (k : ℕ), (∀ a ∈ l, |a| ≤ B) → |l.getD k 0| ≤ B := by
    intro l k hl
    by_cases hk : k < l.length
    · rw [List.getD_eq_getElem _ _ hk]
      exact hl _ (List.getElem_mem hk)
    · rw [List.getD_eq_default _ _ (not_lt.1 hk), abs_zero]
      exact Int.natCast_nonneg B
  unfold sylEntry
  split_ifs
  · exact hgD g _ hg
  · rw [abs_zero]; exact Int.natCast_nonneg B
  · exact hgD f _ hf
  · rw [abs_zero]; exact Int.natCast_nonneg B

/-- `resAbs` from the final state of the elimination of the Sylvester table. -/
theorem resAbs_eq_state (f g : List ℤ) (m n : ℕ) :
    resAbs f g m n = if (bareissElimCols (sylTable f g m n) (m + n)).pivotRows.length = m + n
      then (bareissElimCols (sylTable f g m n) (m + n)).pivotDet.natAbs else 0 := rfl

/-! ### The program -/

/-- The list `f` of `SylTableW` (bank register `SylTableW.pf`). -/
abbrev sPf : Fin 126 := 10
/-- The list `g` of `SylTableW` (bank register `SylTableW.pg`). -/
abbrev sPg : Fin 126 := 11
/-- The degree `m` of `SylTableW` (bank register `SylTableW.mm`). -/
abbrev sMm : Fin 126 := 12
/-- The degree `n` of `SylTableW` (bank register `SylTableW.nn`). -/
abbrev sNn : Fin 126 := 13
/-- The frontier of `SylTableW` (bank register `SylTableW.frontier`). -/
abbrev sFrontier : Fin 126 := 14
/-- The table of `SylTableW` (bank register `SylTableW.res`). -/
abbrev sRes : Fin 126 := 15
/-- The table of `BareissElimColsW` (bank register `BareissElimColsW.ptab`). -/
abbrev bPtab : Fin 126 := 95
/-- The column limit of `BareissElimColsW` (bank register `BareissElimColsW.lim`). -/
abbrev bLim : Fin 126 := 96
/-- The radix of `BareissElimColsW` (bank register `BareissElimColsW.beta`). -/
abbrev bBeta : Fin 126 := 97
/-- The half width of `BareissElimColsW` (bank register `BareissElimColsW.half`). -/
abbrev bHalf : Fin 126 := 98
/-- The frontier of `BareissElimColsW` (bank register `BareissElimColsW.frontier`). -/
abbrev bFrontier : Fin 126 := 99
/-- The final state of `BareissElimColsW` (bank register `BareissElimColsW.res`). -/
abbrev bRes : Fin 126 := 100
/-- Input: the integer list `f` (preserved). -/
abbrev pf : Fin 126 := 111
/-- Input: the integer list `g` (preserved). -/
abbrev pg : Fin 126 := 112
/-- Input: the formal degree `m` (preserved). -/
abbrev mm : Fin 126 := 113
/-- Input: the formal degree `n` (preserved). -/
abbrev nn : Fin 126 := 114
/-- The radix (preserved). -/
abbrev beta : Fin 126 := 115
/-- The half width `w / 2` (preserved). -/
abbrev half : Fin 126 := 116
/-- The frontier. -/
abbrev frontier : Fin 126 := 117
/-- Output: the address of the block of `resAbs f g m n`. -/
abbrev res : Fin 126 := 118
/-- The size `m + n`. -/
abbrev ss : Fin 126 := 119
/-- The address of the final state. -/
abbrev st : Fin 126 := 120
/-- The number of pivots. -/
abbrev kk : Fin 126 := 121
/-- Address scratch. -/
abbrev tmp : Fin 126 := 122
/-- Constant one. -/
abbrev one : Fin 126 := 123
/-- Constant zero. -/
abbrev zero : Fin 126 := 124
/-- The address of the Sylvester table. -/
abbrev tab : Fin 126 := 125

/-- A register at or above `111` is not one of the bank registers below `111`. -/
theorem ne_low {q i : Fin 126} (hq : 111 ≤ q.val) (hi : i.val < 111) : q ≠ i := by
  intro h
  rw [h] at hq
  omega

/-- **`|R(f, g)|` by Bareiss elimination of the Sylvester matrix** (`resAbs f g m n`). -/
def program : Code .standard 126 := ram[
  one ← #1; zero ← #0;
  sPf ← pf; sPg ← pg; sMm ← mm; sNn ← nn; sFrontier ← frontier;
  ⟪SylTableW.program.rename (natBank (by norm_num))⟫;
  tab ← sRes; frontier ← sFrontier; ss ← mm + nn;
  bPtab ← tab; bLim ← ss; bBeta ← beta; bHalf ← half; bFrontier ← frontier;
  ⟪BareissElimColsW.program.rename (natBank (by norm_num))⟫;
  st ← bRes; frontier ← bFrontier;
  tmp ← st + one; tmp ← tmp + one; kk ← *tmp;
  if kk = ss then [ tmp ← st + one; tmp ← *tmp; res ← tmp + one ]
  else [ res ← frontier; *res ← zero; frontier ← res + one ] ]

/-- The instruction bound for formal degrees `m`, `n` and the digit bound `K` of the
elimination. -/
def time (m n K : ℕ) : ℕ :=
  SylTableW.time m n + BareissElimColsW.time (m + n) (m + n) (m + n) K + 30

/-- The cells allocated for formal degrees `m`, `n` and the digit bound `K` of the elimination. -/
def alloc (m n K : ℕ) : ℕ :=
  SylTableW.alloc m n + BareissElimColsW.alloc (m + n) (m + n) (m + n) K + 1

/-- **`|R(f, g)|` on the word RAM.** For integer lists `f` at `pf` and `g` at `pg` (`IntListAt`)
below the frontier `F`, with entries of absolute value at most `B`, the formal degrees `m`, `n` in
`mm`, `nn`, the radix in `beta`, the half width in `half`, and a digit bound `K` with
`⌊log₂ (stageEntryBound (m + n) (m + n) B)⌋ + 1 ≤ K`, the program leaves in `res` the address of the
block of `resAbs f g m n` (`NatAt`; shared with the elimination, or a fresh block of `0`), within
`time m n K` instructions; the frontier stays in `[F, F + alloc m n K]`. Memory below `F`, the radix,
the half width and the input registers are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 126) {f g : List ℤ} {m n F B K : ℕ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hfr : x.regs frontier = F)
    (hpf : IntListAt w x.mem (x.regs pf) f F) (hpg : IntListAt w x.mem (x.regs pg) g F)
    (hm : x.regs mm = m) (hn : x.regs nn = n)
    (hBf : ∀ a ∈ f, |a| ≤ (B : ℤ)) (hBg : ∀ a ∈ g, |a| ≤ (B : ℤ))
    (hK : Nat.log 2 (stageEntryBound (m + n) (m + n) B) + 1 ≤ K)
    (hfit : Fits w (F + alloc m n K)) :
    ∃ y, ExecWithin w program x y (time m n K) ∧
      NatAt w y.mem (y.regs res) (resAbs f g m n) (y.regs frontier) ∧
      F ≤ y.regs frontier ∧ y.regs frontier ≤ F + alloc m n K ∧
      (∀ a < F, y.mem a = x.mem a) ∧ y.regs beta = radix w ∧ y.regs half = w / 2 ∧
      y.regs pf = x.regs pf ∧ y.regs pg = x.regs pg ∧ y.regs mm = m ∧ y.regs nn = n := by
  obtain ⟨A, hA⟩ : ∃ A, x.regs pf = A := ⟨_, rfl⟩
  obtain ⟨Bp, hBp⟩ : ∃ Bp, x.regs pg = Bp := ⟨_, rfl⟩
  rw [hA] at hpf ⊢
  rw [hBp] at hpg ⊢
  obtain ⟨Ka, hKa⟩ : ∃ Ka, Nat.log 2 (stageEntryBound (m + n) (m + n) B) + 1 = Ka := ⟨_, rfl⟩
  rw [hKa] at hK
  have hTb := bareissTime_mono (le_refl (m + n)) (le_refl (m + n)) (le_refl (m + n)) hK
  have hAb := bareissAlloc_mono (le_refl (m + n)) (le_refl (m + n)) (le_refl (m + n)) hK
  unfold alloc at hfit
  unfold alloc time
  have h1 : Fits w 1 := fits_one (by omega)
  unfold program
  wram_exec [hA, hBp, hm, hn, hfr]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = x.mem := by subst hy₁; rfl
  wram_call (SylTableW.exec (y₁.comap (natBank (k := 30) (n := 126) (by norm_num)))
    (f := f) (g := g) (m := m) (n := n) (F := F)
    (by show y₁.regs sFrontier = F; subst hy₁; wram_simp [hfr])
    (by show IntListAt w y₁.mem (y₁.regs sPf) f F; rw [em₁]; subst hy₁; wram_simp [hA]
        exact hpf)
    (by show IntListAt w y₁.mem (y₁.regs sPg) g F; rw [em₁]; subst hy₁; wram_simp [hBp]
        exact hpg)
    (by show y₁.regs sMm = m; subst hy₁; wram_simp [hm])
    (by show y₁.regs sNn = n; subst hy₁; wram_simp [hn])
    (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₂ ⟨⟨hres₂, htab₂, hfr₂, hmem₂, -, -, -, -⟩, hout₂⟩
  replace hres₂ : y₂.regs sRes = F + 2 := hres₂
  replace hfr₂ : y₂.regs sFrontier = F + SylTableW.alloc m n := hfr₂
  replace htab₂ : IntTableAt w y₂.mem (F + 2) (sylTable f g m n) (F + SylTableW.alloc m n) := by
    rw [← hfr₂]
    exact htab₂
  have g₂ : ∀ q : Fin 126, 30 ≤ q.val → y₂.regs q = y₁.regs q := fun q hq =>
    hout₂ q (natBank_ne _ hq)
  have k₂ : y₂.regs mm = m ∧ y₂.regs nn = n ∧ y₂.regs beta = radix w ∧ y₂.regs half = w / 2 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      (rw [g₂ _ (by decide)]; subst hy₁; wram_simp [hm, hn, hbeta, hhalf])
  obtain ⟨k₂mm, k₂nn, k₂beta, k₂half⟩ := k₂
  have hfs : Fits w (m + n) := hfit.of_le (by
    unfold SylTableW.alloc
    have := Nat.le_mul_self (m + n)
    omega)
  wram_exec [hres₂, hfr₂, k₂mm, k₂nn, k₂beta, k₂half]
  refine WP.name fun y₃ hy₃ => ?_
  have em₃ : y₃.mem = y₂.mem := by subst hy₃; rfl
  have hcall := BareissElimColsW.exec hw (y₃.comap (natBank (k := 111) (n := 126) (by norm_num)))
    (T := sylTable f g m n) (colLimit := m + n) (B := B) (f := F + SylTableW.alloc m n)
    (le_refl (m + n)) (sylTable_abs_le hBf hBg)
    (by show y₃.regs bBeta = radix w; subst hy₃; wram_simp [k₂beta])
    (by show y₃.regs bHalf = w / 2; subst hy₃; wram_simp [k₂half])
    (by show y₃.regs bFrontier = F + SylTableW.alloc m n; subst hy₃; wram_simp [hfr₂])
    (by show y₃.regs bLim = m + n; subst hy₃; wram_simp [k₂mm, k₂nn])
    (by show IntTableAt w y₃.mem (y₃.regs bPtab) (sylTable f g m n) _; rw [em₃]; subst hy₃
        wram_simp [hres₂]; exact htab₂)
    (by
      show Fits w (F + SylTableW.alloc m n + BareissElimColsW.alloc (m + n) (m + n) (m + n)
        (Nat.log 2 (stageEntryBound (m + n) (m + n) B) + 1))
      rw [hKa]
      exact hfit.of_le (by omega))
  rw [show (sylTable f g m n).numRows = m + n from rfl,
    show (sylTable f g m n).numCols = m + n from rfl, hKa] at hcall
  wram_call hcall renamed (natBank_injective _) with y₄
    ⟨⟨hst₄, hF₄lo, hF₄hi, hmem₄, -, -, -, -⟩, hout₄⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, y₄.regs bRes = Q := ⟨_, rfl⟩
  obtain ⟨F₄, hF₄⟩ : ∃ F₄, y₄.regs bFrontier = F₄ := ⟨_, rfl⟩
  replace hst₄ : BareissStateAt w y₄.mem Q (bareissElimCols (sylTable f g m n) (m + n)) F₄ := by
    rw [← hQ, ← hF₄]
    exact hst₄
  replace hF₄lo : F + SylTableW.alloc m n ≤ F₄ := hF₄ ▸ hF₄lo
  replace hF₄hi : F₄ ≤ F + SylTableW.alloc m n +
      BareissElimColsW.alloc (m + n) (m + n) (m + n) Ka := hF₄ ▸ hF₄hi
  have g₄ : ∀ q : Fin 126, 111 ≤ q.val → y₄.regs q = y₃.regs q := fun q hq =>
    hout₄ q (natBank_ne _ hq)
  have hreg : ∀ q : Fin 126, 111 ≤ q.val → q ≠ tab → q ≠ frontier → q ≠ ss →
      y₄.regs q = y₁.regs q := by
    intro q hq b₁ b₂ b₃
    have c₁ : q ≠ bPtab := ne_low hq (by decide)
    have c₂ : q ≠ bLim := ne_low hq (by decide)
    have c₃ : q ≠ bBeta := ne_low hq (by decide)
    have c₄ : q ≠ bHalf := ne_low hq (by decide)
    have c₅ : q ≠ bFrontier := ne_low hq (by decide)
    rw [g₄ q hq]
    subst hy₃
    wram_simp
    exact g₂ q (by omega)
  have k₄ : y₄.regs one = 1 ∧ y₄.regs zero = 0 ∧ y₄.regs beta = radix w ∧
      y₄.regs half = w / 2 ∧ y₄.regs pf = A ∧ y₄.regs pg = Bp ∧ y₄.regs mm = m ∧
      y₄.regs nn = n := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (rw [hreg _ (by decide) (by decide) (by decide) (by decide)]; subst hy₁;
        wram_simp [hbeta, hhalf, hA, hBp, hm, hn])
  obtain ⟨k₄one, k₄zero, k₄beta, k₄half, k₄pf, k₄pg, k₄mm, k₄nn⟩ := k₄
  have k₄ss : y₄.regs ss = m + n := by
    rw [g₄ ss (by decide)]
    subst hy₃
    wram_simp [k₂mm, k₂nn]
  have hk : y₄.mem (Q + 1 + 1) =
      (bareissElimCols (sylTable f g m n) (m + n)).pivotRows.length := by
    rw [show Q + 1 + 1 = Q + 2 by omega]
    exact hst₄.2.2.2.1
  obtain ⟨P, hP⟩ : ∃ P, y₄.mem (Q + 1) = P := ⟨_, rfl⟩
  have hPint : IntAt w y₄.mem P (bareissElimCols (sylTable f g m n) (m + n)).pivotDet F₄ :=
    hP ▸ hst₄.2.2.1
  have hQF : Q + 6 ≤ F₄ := hst₄.1
  have hPF : P < F₄ := hPint.lt
  have hfQ : Fits w (Q + 1 + 1) := hfit.of_le (by omega)
  have hfP : Fits w (P + 1) := hfit.of_le (by omega)
  have hfF₄ : Fits w (F₄ + 1) := hfit.of_le (by omega)
  have hmy : ∀ a < F, y₄.mem a = x.mem a := fun a ha => by
    rw [hmem₄ a (by omega), em₃, hmem₂ a (by omega), em₁]
  wram_exec [hQ, hF₄, k₄one, hk, k₄ss, hP, k₄zero]
  · refine ⟨?_, (by wram_simp; omega), (by wram_simp; omega), fun a ha => by wram_simp; exact hmy a ha,
      by wram_simp [k₄beta],
      by wram_simp [k₄half], by wram_simp [k₄pf], by wram_simp [k₄pg], by wram_simp [k₄mm],
      by wram_simp [k₄nn]⟩
    wram_simp
    rw [resAbs_eq_state, ite_eq_left hc]
    exact hPint.2
  · refine ⟨?_, (by wram_simp; omega), (by wram_simp; omega), fun a ha => ?_, by wram_simp [k₄beta],
      by wram_simp [k₄half],
      by wram_simp [k₄pf], by wram_simp [k₄pg], by wram_simp [k₄mm], by wram_simp [k₄nn]⟩
    · wram_simp
      rw [resAbs_eq_state, ite_eq_right hc]
      exact ⟨holds_zero (by simp), by unfold blockEnd; simp⟩
    · wram_simp
      exact hmy a ha

/-- `ResAbsW.exec` on renamed registers. -/
theorem exec_rename {r w : ℕ} (g' : Fin 126 → Fin r) (hg : g'.Injective) (hw : 2 ≤ w)
    (x : Data r) {f g : List ℤ} {m n F B K : ℕ}
    (hbeta : x.regs (g' beta) = radix w) (hhalf : x.regs (g' half) = w / 2)
    (hfr : x.regs (g' frontier) = F)
    (hpf : IntListAt w x.mem (x.regs (g' pf)) f F) (hpg : IntListAt w x.mem (x.regs (g' pg)) g F)
    (hm : x.regs (g' mm) = m) (hn : x.regs (g' nn) = n)
    (hBf : ∀ a ∈ f, |a| ≤ (B : ℤ)) (hBg : ∀ a ∈ g, |a| ≤ (B : ℤ))
    (hK : Nat.log 2 (stageEntryBound (m + n) (m + n) B) + 1 ≤ K)
    (hfit : Fits w (F + alloc m n K)) :
    ∃ y, ExecWithin w (program.rename g') x y (time m n K) ∧
      NatAt w y.mem (y.regs (g' res)) (resAbs f g m n) (y.regs (g' frontier)) ∧
      F ≤ y.regs (g' frontier) ∧ y.regs (g' frontier) ≤ F + alloc m n K ∧
      (∀ a < F, y.mem a = x.mem a) ∧ y.regs (g' beta) = radix w ∧ y.regs (g' half) = w / 2 ∧
      y.regs (g' pf) = x.regs (g' pf) ∧ y.regs (g' pg) = x.regs (g' pg) ∧ y.regs (g' mm) = m ∧
      y.regs (g' nn) = n ∧ ∀ j, (∀ i, g' i ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g') hbeta hhalf hfr hpf hpg hm hn hBf hBg hK hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, hframe⟩

/-- `ResAbsW.time` is monotone in `m + n` and `K`. -/
theorem time_mono {m m' n n' K K' : ℕ} (hmn : m + n ≤ m' + n') (hK : K ≤ K') :
    time m n K ≤ time m' n' K' := by
  unfold time SylTableW.time
  have h1 := Nat.mul_le_mul hmn (show 23 * (m + n) + 16 ≤ 23 * (m' + n') + 16 by omega)
  have h2 := bareissTime_mono hmn hmn hmn hK
  omega

/-- `ResAbsW.alloc` is monotone in `m + n` and `K`. -/
theorem alloc_mono {m m' n n' K K' : ℕ} (hmn : m + n ≤ m' + n') (hK : K ≤ K') :
    alloc m n K ≤ alloc m' n' K' := by
  unfold alloc SylTableW.alloc
  have h1 := Nat.mul_le_mul hmn hmn
  have h2 := bareissAlloc_mono hmn hmn hmn hK
  omega

end ResAbsW

/-! ### The resultant `|R(f, f′)|` -/

namespace DiscrResAbsW

/-- The digit bound of the elimination of the Sylvester matrix of `f` and `f′`, in closed form,
for `f` of length at most `L` with entries below `2 ^ K`: `(2L + 1)(3L + K + 3) + 1`
(`log_stageEntryBound_le`). -/
def discrK (L K : ℕ) : ℕ := (2 * L + 1) * (3 * L + K + 3) + 1

/-- **The Hadamard/factorial bound in bits**: `⌊log₂ (stageEntryBound s s (2^E))⌋ + 1 ≤
(s + 1)(s + E + 2) + 1` (`(s+1)! ≤ 2^{(s+1)²}` and `2^E + 1 ≤ 2^{E+1}`). -/
theorem log_stageEntryBound_le (s E : ℕ) :
    Nat.log 2 (stageEntryBound s s (2 ^ E)) + 1 ≤ (s + 1) * (s + E + 2) + 1 := by
  have key : stageEntryBound s s (2 ^ E) ≤ 2 ^ ((s + 1) * (s + E + 2)) := by
    unfold stageEntryBound
    rw [min_self]
    have hfact : (s + 1).factorial ≤ 2 ^ ((s + 1) * (s + 1)) := by
      calc (s + 1).factorial ≤ (s + 1) ^ (s + 1) := Nat.factorial_le_pow (s + 1)
        _ ≤ (2 ^ (s + 1)) ^ (s + 1) := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
        _ = 2 ^ ((s + 1) * (s + 1)) := by rw [← pow_mul]
    have hB : 2 ^ E + 1 ≤ 2 ^ (E + 1) := by
      rw [pow_succ]
      have := Nat.one_le_two_pow (n := E)
      omega
    have hpow : (2 ^ E + 1) ^ (s + 1) ≤ 2 ^ ((E + 1) * (s + 1)) := by
      calc (2 ^ E + 1) ^ (s + 1) ≤ (2 ^ (E + 1)) ^ (s + 1) := Nat.pow_le_pow_left hB _
        _ = 2 ^ ((E + 1) * (s + 1)) := by rw [← pow_mul]
    calc (s + 1).factorial * (2 ^ E + 1) ^ (s + 1)
        ≤ 2 ^ ((s + 1) * (s + 1)) * 2 ^ ((E + 1) * (s + 1)) := Nat.mul_le_mul hfact hpow
      _ = 2 ^ ((s + 1) * (s + E + 2)) := by
        rw [← pow_add]
        congr 1
        ring
  have := log_le_of_le_two_pow key
  omega

/-- The digit bound of the elimination of the Sylvester matrix of `f` and `f′` is at most
`discrK |f| K`, for entries of `f` below `2 ^ K` (the entries of `f′` are below
`2 ^ (K + ⌊log₂ |f|⌋ + 1)`, `DerivW.derivL_bound`). -/
theorem log_stageEntryBound_discr_le (f : List ℤ) (K : ℕ) :
    Nat.log 2 (stageEntryBound (deg f + (deg f - 1)) (deg f + (deg f - 1))
      (2 ^ (K + (Nat.log 2 f.length + 1)))) + 1 ≤ discrK f.length K := by
  refine (log_stageEntryBound_le _ _).trans ?_
  unfold discrK
  have hd : deg f + (deg f - 1) ≤ 2 * f.length := by
    have := length_trim_le f
    unfold deg
    omega
  have hl : Nat.log 2 f.length ≤ f.length := Nat.log_le_self 2 f.length
  have := Nat.mul_le_mul (show deg f + (deg f - 1) + 1 ≤ 2 * f.length + 1 by omega)
    (show deg f + (deg f - 1) + (K + (Nat.log 2 f.length + 1)) + 2 ≤ 3 * f.length + K + 3 by
      omega)
  omega

/-- The list of `TrimZ` (bank register `TrimZ.pa`). -/
abbrev tPa : Fin 136 := 0
/-- The length of `TrimZ` (bank register `TrimZ.la`). -/
abbrev tLa : Fin 136 := 1
/-- The frontier of `TrimZ` (bank register `TrimZ.frontier`). -/
abbrev tFrontier : Fin 136 := 2
/-- The degree computed by `TrimZ` (bank register `TrimZ.dg`). -/
abbrev tDg : Fin 136 := 5
/-- The list of `DerivW` (bank register `DerivW.pa`). -/
abbrev dPa : Fin 136 := 36
/-- The radix of `DerivW` (bank register `DerivW.beta`). -/
abbrev dBeta : Fin 136 := 37
/-- The frontier of `DerivW` (bank register `DerivW.frontier`). -/
abbrev dFrontier : Fin 136 := 38
/-- The derivative computed by `DerivW` (bank register `DerivW.res`). -/
abbrev dRes : Fin 136 := 39
/-- The list `f` of `ResAbsW` (bank register `ResAbsW.pf`). -/
abbrev rPf : Fin 136 := 111
/-- The list `g` of `ResAbsW` (bank register `ResAbsW.pg`). -/
abbrev rPg : Fin 136 := 112
/-- The degree `m` of `ResAbsW` (bank register `ResAbsW.mm`). -/
abbrev rMm : Fin 136 := 113
/-- The degree `n` of `ResAbsW` (bank register `ResAbsW.nn`). -/
abbrev rNn : Fin 136 := 114
/-- The radix of `ResAbsW` (bank register `ResAbsW.beta`). -/
abbrev rBeta : Fin 136 := 115
/-- The half width of `ResAbsW` (bank register `ResAbsW.half`). -/
abbrev rHalf : Fin 136 := 116
/-- The frontier of `ResAbsW` (bank register `ResAbsW.frontier`). -/
abbrev rFrontier : Fin 136 := 117
/-- The result of `ResAbsW` (bank register `ResAbsW.res`). -/
abbrev rRes : Fin 136 := 118
/-- Input: the integer list `f` (preserved). -/
abbrev pa : Fin 136 := 126
/-- The radix (preserved). -/
abbrev beta : Fin 136 := 127
/-- The half width `w / 2` (preserved). -/
abbrev half : Fin 136 := 128
/-- The frontier. -/
abbrev frontier : Fin 136 := 129
/-- Output: the address of the block of `discrResAbs f`. -/
abbrev res : Fin 136 := 130
/-- The degree `deg f`. -/
abbrev dg : Fin 136 := 131
/-- The address of the derivative. -/
abbrev pd : Fin 136 := 132
/-- Constant one. -/
abbrev one : Fin 136 := 133
/-- The formal degree `deg f − 1`. -/
abbrev n1 : Fin 136 := 134
/-- The length of `f`. -/
abbrev la : Fin 136 := 135

/-- A register at or above `126` is not one of the bank registers below `126`. -/
theorem ne_low {q i : Fin 136} (hq : 126 ≤ q.val) (hi : i.val < 126) : q ≠ i := by
  intro h
  rw [h] at hq
  omega

/-- **`|R(f, f′)|`** (`discrResAbs f`): the degree `n = deg f` (`TrimZ`), the derivative
(`DerivW`), and `resAbs f f′ n (n − 1)` (`ResAbsW`). -/
def program : Code .standard 136 := ram[
  one ← #1; la ← *pa;
  tPa ← pa; tLa ← la; tFrontier ← frontier;
  ⟪TrimZ.program.rename (natBank (by norm_num))⟫;
  dg ← tDg; frontier ← tFrontier;
  dPa ← pa; dBeta ← beta; dFrontier ← frontier;
  ⟪DerivW.program.rename (natBank (by norm_num))⟫;
  pd ← dRes; frontier ← dFrontier; n1 ← dg - one;
  rPf ← pa; rPg ← pd; rMm ← dg; rNn ← n1; rBeta ← beta; rHalf ← half; rFrontier ← frontier;
  ⟪ResAbsW.program.rename (natBank (by norm_num))⟫;
  res ← rRes; frontier ← rFrontier ]

/-- The instruction bound for a list of length `L` with entries below `2 ^ K`, and the digit
bound `Kd` of the elimination. -/
def time (L K Kd : ℕ) : ℕ := TrimZ.time L + DerivW.time L K + ResAbsW.time L L Kd + 22

/-- The cells allocated for a list of length `L` with entries below `2 ^ K`, and the digit bound
`Kd` of the elimination. -/
def alloc (L K Kd : ℕ) : ℕ := DerivW.alloc L K + ResAbsW.alloc L L Kd + 2

/-- **`|R(f, f′)|` on the word RAM.** For an integer list `f` (`IntListAt`) at `pa` below the
frontier `F`, with entries below `2 ^ K`, the radix in `beta`, the half width in `half`, and a
digit bound `Kd` for the elimination of the Sylvester matrix of `f` and `f′` (for instance
`discrK |f| K`, `log_stageEntryBound_discr_le`), the program leaves in `res` the address of the
block of `discrResAbs f = |R(f, f′)|` (`NatAt`), within `time |f| K Kd` instructions; the frontier
stays in `[F, F + alloc |f| K Kd]`. Memory below `F`, the radix, the half width and `pa` are
unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 136) {f : List ℤ} {F K Kd : ℕ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hfr : x.regs frontier = F)
    (hpa : IntListAt w x.mem (x.regs pa) f F) (hK : IntListBound f K)
    (hKd : Nat.log 2 (stageEntryBound (deg f + (deg f - 1)) (deg f + (deg f - 1))
      (2 ^ (K + (Nat.log 2 f.length + 1)))) + 1 ≤ Kd)
    (hfit : Fits w (F + alloc f.length K Kd)) :
    ∃ y, ExecWithin w program x y (time f.length K Kd) ∧
      NatAt w y.mem (y.regs res) (discrResAbs f) (y.regs frontier) ∧
      F ≤ y.regs frontier ∧ y.regs frontier ≤ F + alloc f.length K Kd ∧
      (∀ a < F, y.mem a = x.mem a) ∧ y.regs beta = radix w ∧ y.regs half = w / 2 ∧
      y.regs pa = x.regs pa := by
  obtain ⟨A, hA⟩ : ∃ A, x.regs pa = A := ⟨_, rfl⟩
  rw [hA] at hpa ⊢
  obtain ⟨L, hL⟩ : ∃ L, f.length = L := ⟨_, rfl⟩
  have hdeg : deg f ≤ L := by
    have := length_trim_le f
    unfold deg
    omega
  have hTr := ResAbsW.time_mono (m := deg f) (n := deg f - 1) (m' := L) (n' := L)
    (by omega) (le_refl Kd)
  have hAr := ResAbsW.alloc_mono (m := deg f) (n := deg f - 1) (m' := L) (n' := L)
    (by omega) (le_refl Kd)
  rw [hL] at hfit hKd ⊢
  unfold alloc at hfit ⊢
  unfold time
  have h1 : Fits w 1 := fits_one (by omega)
  have hmA : x.mem A = L := by rw [← hL]; exact hpa.2.1
  have hAF : A + L < F := by rw [← hL]; exact hpa.1
  -- the bound `B` on the entries of `f` and `f′`
  set B := 2 ^ (K + (Nat.log 2 L + 1)) with hBdef
  have hBf : ∀ a ∈ f, |a| ≤ (B : ℤ) := by
    intro a ha
    have h₁ := hK a ha
    have h₂ : 2 ^ K ≤ B := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [← Int.natCast_natAbs]
    exact_mod_cast (show a.natAbs ≤ B by omega)
  have hBd : ∀ a ∈ derivL f, |a| ≤ (B : ℤ) := by
    intro a ha
    have h₁ := DerivW.derivL_bound hK a ha
    rw [hL] at h₁
    rw [← Int.natCast_natAbs]
    exact_mod_cast (show a.natAbs ≤ B by omega)
  unfold program
  wram_exec [hA, hmA, hfr]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = x.mem := by subst hy₁; rfl
  wram_call (TrimZ.exec hw (y₁.comap (natBank (k := 13) (n := 136) (by norm_num)))
    (l := f) (f := F)
    (by show y₁.regs tFrontier = F; subst hy₁; wram_simp [hfr])
    (by show IntView w y₁.mem (y₁.regs tPa) f F; rw [em₁]; subst hy₁; wram_simp [hA]
        exact hpa.toView)
    (by show y₁.regs tLa = f.length; subst hy₁; wram_simp [hA, hmA, hL])
    (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₂ ⟨⟨-, hdg₂, -, hfr₂, hmem₂, -, -⟩, hout₂⟩
  replace hdg₂ : y₂.regs tDg = deg f := hdg₂
  replace hfr₂ : y₂.regs tFrontier = F + 2 := hfr₂
  have g₂ : ∀ q : Fin 136, 13 ≤ q.val → y₂.regs q = y₁.regs q := fun q hq =>
    hout₂ q (natBank_ne _ hq)
  have k₂ : y₂.regs pa = A ∧ y₂.regs beta = radix w ∧ y₂.regs half = w / 2 ∧
      y₂.regs one = 1 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      (rw [g₂ _ (by decide)]; subst hy₁; wram_simp [hA, hbeta, hhalf])
  obtain ⟨k₂pa, k₂beta, k₂half, k₂one⟩ := k₂
  have hm₂ : ∀ a < F, y₂.mem a = x.mem a := fun a ha => by rw [hmem₂ a ha, em₁]
  wram_exec [hdg₂, hfr₂, k₂pa, k₂beta]
  refine WP.name fun y₃ hy₃ => ?_
  have em₃ : y₃.mem = y₂.mem := by subst hy₃; rfl
  have hpa₃ : IntListAt w y₃.mem A f (F + 2) := by
    rw [em₃]
    exact (hpa.mono_mem fun a ha => hm₂ a ha).mono (by omega)
  wram_call (DerivW.exec hw (y₃.comap (natBank (k := 48) (n := 136) (by norm_num)))
    (l := f) (f := F + 2) (K := K)
    (by show y₃.regs dBeta = radix w; subst hy₃; wram_simp [k₂beta])
    (by show y₃.regs dFrontier = F + 2; subst hy₃; wram_simp [hfr₂])
    (by show IntListAt w y₃.mem (y₃.regs dPa) f (F + 2); subst hy₃; wram_simp [k₂pa]
        exact hpa₃)
    hK (by rw [hL]; exact hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₄ ⟨⟨hres₄, hder₄, -, hlo₄, hhi₄, hmem₄, -, -⟩, hout₄⟩
  obtain ⟨F₄, hF₄⟩ : ∃ F₄, y₄.regs dFrontier = F₄ := ⟨_, rfl⟩
  replace hres₄ : y₄.regs dRes = F + 2 := hres₄
  replace hder₄ : IntListAt w y₄.mem (F + 2) (derivL f) F₄ := hF₄ ▸ hder₄
  replace hlo₄ : F + 2 ≤ F₄ := hF₄ ▸ hlo₄
  replace hhi₄ : F₄ ≤ F + 2 + DerivW.alloc L K := by rw [← hL, ← hF₄]; exact hhi₄
  have g₄ : ∀ q : Fin 136, 48 ≤ q.val → y₄.regs q = y₃.regs q := fun q hq =>
    hout₄ q (natBank_ne _ hq)
  have k₄ : y₄.regs pa = A ∧ y₄.regs beta = radix w ∧ y₄.regs half = w / 2 ∧
      y₄.regs one = 1 ∧ y₄.regs dg = deg f := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      (rw [g₄ _ (by decide)]; subst hy₃; wram_simp [k₂pa, k₂beta, k₂half, k₂one, hdg₂])
  obtain ⟨k₄pa, k₄beta, k₄half, k₄one, k₄dg⟩ := k₄
  have hm₄ : ∀ a < F, y₄.mem a = x.mem a := fun a ha => by
    rw [hmem₄ a (by omega), em₃, hm₂ a ha]
  have hfd : Fits w (deg f - 1) := hfit.of_le (by omega)
  wram_exec [hres₄, hF₄, k₄dg, k₄one, k₄pa, k₄beta, k₄half]
  refine WP.name fun y₅ hy₅ => ?_
  have em₅ : y₅.mem = y₄.mem := by subst hy₅; rfl
  have hcall := ResAbsW.exec hw (y₅.comap (natBank (k := 126) (n := 136) (by norm_num)))
    (f := f) (g := derivL f) (m := deg f) (n := deg f - 1) (F := F₄) (B := B) (K := Kd)
    (by show y₅.regs rBeta = radix w; subst hy₅; wram_simp [k₄beta])
    (by show y₅.regs rHalf = w / 2; subst hy₅; wram_simp [k₄half])
    (by show y₅.regs rFrontier = F₄; subst hy₅; wram_simp [hF₄])
    (by show IntListAt w y₅.mem (y₅.regs rPf) f F₄; rw [em₅]; subst hy₅; wram_simp [k₄pa]
        exact (hpa.mono_mem fun a ha => hm₄ a ha).mono (by omega))
    (by show IntListAt w y₅.mem (y₅.regs rPg) (derivL f) F₄; rw [em₅]; subst hy₅
        wram_simp [hres₄]; exact hder₄)
    (by show y₅.regs rMm = deg f; subst hy₅; wram_simp [k₄dg])
    (by show y₅.regs rNn = deg f - 1; subst hy₅; wram_simp [k₄dg, k₄one])
    hBf hBd hKd (hfit.of_le (by omega))
  wram_call hcall renamed (natBank_injective _) with y₆
    ⟨⟨hnat₆, hlo₆, hhi₆, hmem₆, -, -, -, -, -, -⟩, hout₆⟩
  obtain ⟨R, hR⟩ : ∃ R, y₆.regs rRes = R := ⟨_, rfl⟩
  obtain ⟨F₆, hF₆⟩ : ∃ F₆, y₆.regs rFrontier = F₆ := ⟨_, rfl⟩
  replace hnat₆ : NatAt w y₆.mem R (resAbs f (derivL f) (deg f) (deg f - 1)) F₆ := by
    rw [← hR, ← hF₆]
    exact hnat₆
  replace hlo₆ : F₄ ≤ F₆ := hF₆ ▸ hlo₆
  replace hhi₆ : F₆ ≤ F₄ + ResAbsW.alloc (deg f) (deg f - 1) Kd := hF₆ ▸ hhi₆
  have g₆ : ∀ q : Fin 136, 126 ≤ q.val → y₆.regs q = y₅.regs q := fun q hq =>
    hout₆ q (natBank_ne _ hq)
  have k₆ : y₆.regs pa = A ∧ y₆.regs beta = radix w ∧ y₆.regs half = w / 2 := by
    refine ⟨?_, ?_, ?_⟩ <;>
      (rw [g₆ _ (by decide)]; subst hy₅; wram_simp [k₄pa, k₄beta, k₄half])
  obtain ⟨k₆pa, k₆beta, k₆half⟩ := k₆
  wram_exec [hR, hF₆]
  refine ⟨(by rw [hL]; omega), by wram_simp; exact hnat₆, (by wram_simp; omega),
    (by wram_simp; omega),
    fun a ha => by wram_simp; rw [hmem₆ a (by omega), em₅, hm₄ a ha],
    by wram_simp [k₆beta], by wram_simp [k₆half], by wram_simp [k₆pa]⟩

/-- `DiscrResAbsW.exec` on renamed registers. -/
theorem exec_rename {r w : ℕ} (g : Fin 136 → Fin r) (hg : g.Injective) (hw : 2 ≤ w)
    (x : Data r) {f : List ℤ} {F K Kd : ℕ}
    (hbeta : x.regs (g beta) = radix w) (hhalf : x.regs (g half) = w / 2)
    (hfr : x.regs (g frontier) = F) (hpa : IntListAt w x.mem (x.regs (g pa)) f F)
    (hK : IntListBound f K)
    (hKd : Nat.log 2 (stageEntryBound (deg f + (deg f - 1)) (deg f + (deg f - 1))
      (2 ^ (K + (Nat.log 2 f.length + 1)))) + 1 ≤ Kd)
    (hfit : Fits w (F + alloc f.length K Kd)) :
    ∃ y, ExecWithin w (program.rename g) x y (time f.length K Kd) ∧
      NatAt w y.mem (y.regs (g res)) (discrResAbs f) (y.regs (g frontier)) ∧
      F ≤ y.regs (g frontier) ∧ y.regs (g frontier) ≤ F + alloc f.length K Kd ∧
      (∀ a < F, y.mem a = x.mem a) ∧ y.regs (g beta) = radix w ∧ y.regs (g half) = w / 2 ∧
      y.regs (g pa) = x.regs (g pa) ∧ ∀ j, (∀ i, g i ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hbeta hhalf hfr hpa hK hKd hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, hframe⟩

end DiscrResAbsW

end ShortestVectorLIP.WordRAM
