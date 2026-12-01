import ShortestVectorLIP.WordRAM.LLL.LLLW4

/-!
# The integral reduction algorithm on the word RAM, V: the exchange on the tables

The exchange of [LLL82, (1.22)] in the integral form of `ShortestVectorLIP.LLL.iSwap`, on the
tables of `LLLW1.lean`, for positions `p` and `κ = p + 1`: with `λ = λ_κp`,

* `d_{p+1} := B = (d_p d_{κ+1} + λ²) / d_{p+1}` (`swapD`);
* rows `p` and `κ` of the basis are exchanged, and so are the first `p` entries of rows `p` and `κ`
  of `λ`;
* for every row `i > κ`, `λ_iκ := (d_{κ+1} λ_ip − λ λ_iκ) / d_{p+1}` and
  `λ_ip := (B λ_iκ + λ λ'_iκ) / d_{κ+1}`, with the old `d_{p+1}` (`swapLam`).

It proves no numbered lemma of the paper.

## The program

`LLLSwapStepW.program` (`105` registers; `IntNeg`, `LLLEntryW`, `LLLTailW` and `LLLSwapW` in the
bank `0, …, 79`):

* `prep`: the pointers to `λ_κp`, `d_p`, `d_{p+1}`, `d_{κ+1}`, the integer `−λ_κp` (`IntNeg`), and
  `B = (d_p d_{κ+1} − (−λ) λ) / d_{p+1}` (`LLLEntryW`);
* `tail`: `LLLTailW` on the rows `i > κ` of `λ`;
* `swaps`: the pointer of `B` into the cell of `d_{p+1}`, then `LLLSwapW` on the rows `p` and `κ`
  of the basis (`m` cells) and of `λ` (`p` cells).

## Costs

For a state and its exchange all of whose integers are below `2 ^ K`, the exchange costs at most
`time n m K` instructions and `alloc n K` cells.
-/

namespace ShortestVectorLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword ShortestVectorLIP.LLL

/-- A cell of `λ` that `LLLTailW` does not write. -/
theorem lll_tail_untouched {Lb n i j κ p : ℕ} (hj : j < n) (hκ : κ < n) (hp : p < n)
    (hcase : i ≤ κ ∨ (j ≠ κ ∧ j ≠ p)) :
    ∀ i', κ < i' → i' < n → Lb + i * n + j ≠ Lb + i' * n + κ ∧ Lb + i * n + j ≠ Lb + i' * n + p := by
  intro i' hi' _
  by_cases hii : i = i'
  · subst hii
    refine ⟨fun h => ?_, fun h => ?_⟩ <;> rcases hcase with h' | ⟨h₁, h₂⟩
    · omega
    · exact h₁ (by omega)
    · omega
    · exact h₂ (by omega)
  · exact ⟨fun h => lll_cell_ne hii hj hκ (by omega), fun h => lll_cell_ne hii hj hp (by omega)⟩

namespace LLLSwapStepW

/-- The integer of `IntNeg` (bank register `IntNeg.pa`). -/
abbrev gPa : Fin 105 := 11
/-- The radix of `IntNeg` (bank register `IntNeg.beta`). -/
abbrev gBeta : Fin 105 := 12
/-- The frontier of `IntNeg` (bank register `IntNeg.frontier`). -/
abbrev gFrontier : Fin 105 := 13
/-- The result of `IntNeg` (bank register `IntNeg.res`). -/
abbrev gRes : Fin 105 := 14
/-- The factor `a` of `LLLEntryW` (bank register `BareissEntry.pa`). -/
abbrev ePa : Fin 105 := 45
/-- The factor `b` of `LLLEntryW` (bank register `BareissEntry.pb`). -/
abbrev ePb : Fin 105 := 46
/-- The factor `c` of `LLLEntryW` (bank register `BareissEntry.pc`). -/
abbrev ePc : Fin 105 := 47
/-- The factor `d` of `LLLEntryW` (bank register `BareissEntry.pd`). -/
abbrev ePd : Fin 105 := 48
/-- The divisor `e` of `LLLEntryW` (bank register `BareissEntry.pe`). -/
abbrev ePe : Fin 105 := 49
/-- The radix of `LLLEntryW` (bank register `BareissEntry.beta`). -/
abbrev eBeta : Fin 105 := 50
/-- The half width of `LLLEntryW` (bank register `BareissEntry.half`). -/
abbrev eHalf : Fin 105 := 51
/-- The frontier of `LLLEntryW` (bank register `BareissEntry.frontier`). -/
abbrev eFrontier : Fin 105 := 52
/-- The result of `LLLEntryW` (bank register `BareissEntry.res`). -/
abbrev eRes : Fin 105 := 53
/-- The radix of `LLLTailW` (bank register `LLLTailW.beta`). -/
abbrev tBeta : Fin 105 := 57
/-- The half width of `LLLTailW` (bank register `LLLTailW.half`). -/
abbrev tHalf : Fin 105 := 58
/-- The frontier of `LLLTailW` (bank register `LLLTailW.frontier`). -/
abbrev tFrontier : Fin 105 := 59
/-- The first cell of `λ` for `LLLTailW` (bank register `LLLTailW.lbase`). -/
abbrev tLbase : Fin 105 := 64
/-- The dimension for `LLLTailW` (bank register `LLLTailW.nn`). -/
abbrev tNn : Fin 105 := 65
/-- `p` for `LLLTailW` (bank register `LLLTailW.pp`). -/
abbrev tPp : Fin 105 := 66
/-- `κ` for `LLLTailW` (bank register `LLLTailW.kp`). -/
abbrev tKp : Fin 105 := 67
/-- `d_{κ+1}` for `LLLTailW` (bank register `LLLTailW.pdk1`). -/
abbrev tPdk1 : Fin 105 := 68
/-- `d_{p+1}` for `LLLTailW` (bank register `LLLTailW.pdp1`). -/
abbrev tPdp1 : Fin 105 := 69
/-- `λ_κp` for `LLLTailW` (bank register `LLLTailW.plam`). -/
abbrev tPlam : Fin 105 := 70
/-- `−λ_κp` for `LLLTailW` (bank register `LLLTailW.pneg`). -/
abbrev tPneg : Fin 105 := 71
/-- `B` for `LLLTailW` (bank register `LLLTailW.pBn`). -/
abbrev tPBn : Fin 105 := 72
/-- The first array of `LLLSwapW` (bank register `LLLSwapW.pa`). -/
abbrev wPa : Fin 105 := 64
/-- The second array of `LLLSwapW` (bank register `LLLSwapW.pb`). -/
abbrev wPb : Fin 105 := 65
/-- The length of `LLLSwapW` (bank register `LLLSwapW.len`). -/
abbrev wLen : Fin 105 := 66
/-- Input: `Pb + 2` (preserved). -/
abbrev pbt : Fin 105 := 80
/-- Input: `Pl + 2` (preserved). -/
abbrev plt : Fin 105 := 81
/-- Input: `Pd + 1` (preserved). -/
abbrev pdc : Fin 105 := 82
/-- Input: `m` (preserved). -/
abbrev mm : Fin 105 := 83
/-- Input: `n` (preserved). -/
abbrev nn : Fin 105 := 84
/-- Input: `κ = p + 1` (preserved). -/
abbrev kap : Fin 105 := 85
/-- Input: `p` (preserved). -/
abbrev pp : Fin 105 := 86
/-- The radix (preserved). -/
abbrev beta : Fin 105 := 87
/-- The half width (preserved). -/
abbrev half : Fin 105 := 88
/-- The frontier. -/
abbrev frontier : Fin 105 := 89
/-- Constant one. -/
abbrev one : Fin 105 := 90
/-- Address scratch. -/
abbrev addr : Fin 105 := 92
/-- The pointer to `λ_κp`. -/
abbrev plam : Fin 105 := 94
/-- The pointer to `d_p`. -/
abbrev pdp : Fin 105 := 95
/-- The pointer to `d_{p+1}`. -/
abbrev pdp1 : Fin 105 := 96
/-- The pointer to `d_{κ+1}`. -/
abbrev pdk1 : Fin 105 := 97
/-- The pointer to `−λ_κp`. -/
abbrev pneg : Fin 105 := 98
/-- The pointer to `B`. -/
abbrev pBn : Fin 105 := 99
/-- Scratch. -/
abbrev tmp : Fin 105 := 100

/-- The pointers, `−λ_κp` and `B`. -/
def prep : Code .standard 105 := ram[
  one ← #1;
  tmp ← kap * nn; tmp ← plt + tmp; addr ← tmp + pp; plam ← *addr;
  addr ← pdc + pp; pdp ← *addr; addr ← addr + one; pdp1 ← *addr; addr ← addr + one;
  pdk1 ← *addr;
  gPa ← plam; gBeta ← beta; gFrontier ← frontier;
  ⟪IntNeg.program.rename (natBank (by norm_num))⟫;
  pneg ← gRes; frontier ← gFrontier;
  ePa ← pdp; ePb ← pdk1; ePc ← pneg; ePd ← plam; ePe ← pdp1; eBeta ← beta; eHalf ← half;
  eFrontier ← frontier;
  ⟪BareissEntry.program.rename (natBank (by norm_num))⟫;
  pBn ← eRes; frontier ← eFrontier ]

/-- The rows `i > κ` of `λ`. -/
def tail : Code .standard 105 := ram[
  tLbase ← plt; tNn ← nn; tPp ← pp; tKp ← kap; tPdk1 ← pdk1; tPdp1 ← pdp1; tPlam ← plam;
  tPneg ← pneg; tPBn ← pBn; tBeta ← beta; tHalf ← half; tFrontier ← frontier;
  ⟪LLLTailW.program.rename (natBank (by norm_num))⟫; frontier ← tFrontier ]

/-- The new `d_{p+1}` and the exchanges of rows. -/
def swaps : Code .standard 105 := ram[
  addr ← pdc + pp; addr ← addr + one; *addr ← pBn;
  tmp ← pp * mm; wPa ← pbt + tmp; tmp ← kap * mm; wPb ← pbt + tmp; wLen ← mm;
  ⟪LLLSwapW.program.rename (natBank (by norm_num))⟫;
  tmp ← pp * nn; wPa ← plt + tmp; tmp ← kap * nn; wPb ← plt + tmp; wLen ← pp;
  ⟪LLLSwapW.program.rename (natBank (by norm_num))⟫ ]

/-- **The exchange of positions `p` and `κ = p + 1`** (`iSwap`). -/
def program : Code .standard 105 := ram[ ⟪prep⟫; ⟪tail⟫; ⟪swaps⟫ ]

/-- The instruction bound of `prep`, for integers below `2 ^ K`. -/
def prepTime (K : ℕ) : ℕ := IntNeg.time K + BareissEntry.time K + 40

/-- The instruction bound of the exchange. -/
def time (n m K : ℕ) : ℕ := prepTime K + LLLTailW.time n K + LLLSwapW.time m + LLLSwapW.time n + 40

/-- The cells allocated by the exchange. -/
def alloc (n K : ℕ) : ℕ := (K + 2) + BareissEntry.alloc K + LLLTailW.alloc n K

/-- A register at or above the bank is none of the bank registers set by `prep`. -/
theorem bank_ne {q : Fin 105} (hq : 80 ≤ q.val) :
    q ≠ gPa ∧ q ≠ gBeta ∧ q ≠ gFrontier ∧ q ≠ ePa ∧ q ≠ ePb ∧ q ≠ ePc ∧ q ≠ ePd ∧ q ≠ ePe ∧
      q ≠ eBeta ∧ q ≠ eHalf ∧ q ≠ eFrontier := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (intro h; rw [h] at hq; exact absurd hq (by decide))

/-- `B` as an entry `(a b − c d) / e`. -/
theorem swapD_eq_entry {n m : ℕ} (s : IState n m) (p κ : Fin n) :
    swapD s p κ = (s.d p.val * s.d (κ.val + 1) - -s.lam κ p * s.lam κ p) / s.d (p.val + 1) := by
  unfold swapD
  congr 1
  ring

/-- **The preparation.** -/
private theorem prep_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 105) {n m : ℕ} {s : IState n m}
    {p κ : Fin n} {Pb Pl Pd lo hi F K : ℕ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = F)
    (hplt : x.regs plt = Pl + 2) (hpdc : x.regs pdc = Pd + 1) (hnn : x.regs nn = n)
    (hkap : x.regs kap = κ.val) (hpp : x.regs pp = p.val) (hpk : p.val + 1 = κ.val)
    (hlay : TabsLayout Pb Pl Pd n m lo hi) (hhiF : hi ≤ F)
    (hst : StAt w x.mem Pb Pl Pd s lo hi F) (hB : LLLBnd K s)
    (hfit : Fits w (F + ((K + 2) + BareissEntry.alloc K))) :
    ∃ y, ExecWithin w prep x y (prepTime K) ∧
      y.regs plam = x.mem (Pl + 2 + κ.val * n + p.val) ∧ y.regs pdp = x.mem (Pd + 1 + p.val) ∧
      y.regs pdp1 = x.mem (Pd + 1 + p.val + 1) ∧ y.regs pdk1 = x.mem (Pd + 1 + p.val + 1 + 1) ∧
      F ≤ y.regs pneg ∧ IntAt w y.mem (y.regs pneg) (-s.lam κ p) (y.regs frontier) ∧
      F ≤ y.regs pBn ∧ IntAt w y.mem (y.regs pBn) (swapD s p κ) (y.regs frontier) ∧
      y.regs one = 1 ∧ (∀ a < F, y.mem a = x.mem a) ∧ F ≤ y.regs frontier ∧
      y.regs frontier ≤ F + ((K + 2) + BareissEntry.alloc K) ∧
      ∀ q : Fin 105, 80 ≤ q.val → q ≠ one → q ≠ tmp → q ≠ addr → q ≠ plam → q ≠ pdp →
        q ≠ pdp1 → q ≠ pdk1 → q ≠ pneg → q ≠ pBn → q ≠ frontier → y.regs q = x.regs q := by
  obtain ⟨hlo, hPl, hPd, hhi⟩ := hlay
  have hκn := κ.2
  have hpn := p.2
  have hpk' : p.val < κ.val := by omega
  have hrow := lll_row_lt hκn hpn
  obtain ⟨PL, hPL⟩ : ∃ q, x.mem (Pl + 2 + κ.val * n + p.val) = q := ⟨_, rfl⟩
  obtain ⟨P0, hP0⟩ : ∃ q, x.mem (Pd + 1 + p.val) = q := ⟨_, rfl⟩
  obtain ⟨P1, hP1⟩ : ∃ q, x.mem (Pd + 1 + p.val + 1) = q := ⟨_, rfl⟩
  obtain ⟨P2, hP2⟩ : ∃ q, x.mem (Pd + 1 + p.val + 1 + 1) = q := ⟨_, rfl⟩
  have hiL : IntAt w x.mem PL (s.lam κ p) F := by
    have := (hst.lam κ.val hκn p.val hpn).intAt (by omega)
    rwa [hPL, tabAt_fin] at this
  have hi0 : IntAt w x.mem P0 (s.d p.val) F := by
    have := (hst.d p.val hpn.le).intAt (by omega)
    rwa [hP0] at this
  have hi1 : IntAt w x.mem P1 (s.d (p.val + 1)) F := by
    have := (hst.d (p.val + 1) (by omega)).intAt (by omega)
    rwa [← Nat.add_assoc, hP1] at this
  have hi2 : IntAt w x.mem P2 (s.d (κ.val + 1)) F := by
    have := (hst.d (κ.val + 1) (by omega)).intAt (by omega)
    rwa [show Pd + 1 + (κ.val + 1) = Pd + 1 + p.val + 1 + 1 by omega, hP2] at this
  have hLK : (s.lam κ p).natAbs < 2 ^ K := by
    have := hB.lam_lt κ.val p.val hpk'
    rwa [tabAt_fin] at this
  have hd0K : (s.d p.val).natAbs < 2 ^ K := hB.d_lt _ hpn.le
  have hd1K : (s.d (p.val + 1)).natAbs < 2 ^ K := hB.d_lt _ (by omega)
  have hd2K : (s.d (κ.val + 1)).natAbs < 2 ^ K := hB.d_lt _ (by omega)
  have hd1pos : 0 < s.d (p.val + 1) := by have := hB.d_pos (p.val + 1) (by omega); omega
  have hNK : (-s.lam κ p).natAbs < 2 ^ K := by rwa [Int.natAbs_neg]
  have hlL := lll_digitLen_le hw hLK
  have h1 : Fits w 1 := fits_one (by omega)
  have hf₁ : Fits w (κ.val * n) := hfit.of_le (by omega)
  have hf₂ : Fits w (Pl + 2 + κ.val * n) := hfit.of_le (by omega)
  have hf₃ : Fits w (Pl + 2 + κ.val * n + p.val) := hfit.of_le (by omega)
  have hf₄ : Fits w (Pd + 1 + p.val) := hfit.of_le (by omega)
  have hf₅ : Fits w (Pd + 1 + p.val + 1) := hfit.of_le (by omega)
  have hf₆ : Fits w (Pd + 1 + p.val + 1 + 1) := hfit.of_le (by omega)
  unfold prep
  wram_exec [hkap, hnn, hplt, hpp, hPL, hpdc, hP0, hP1, hP2, hbeta, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  wram_call (IntNeg.exec hw (x₁.comap (natBank (k := 20) (n := 105) (by norm_num)))
    (z := s.lam κ p) (f := F)
    (by show x₁.regs gBeta = radix w; subst hx₁; wram_simp [hbeta])
    (by show x₁.regs gFrontier = F; subst hx₁; wram_simp [hf])
    (by show IntAt w x₁.mem (x₁.regs gPa) _ F; rw [em₁]; subst hx₁; wram_simp; exact hiL)
    (hfit.of_le (by unfold IntNeg.alloc; omega)))
    renamed (natBank_injective _) with y₁ ⟨⟨r₁, i₁, f₁, m₁, -, -⟩, o₁⟩
  obtain ⟨F₁, hF₁⟩ : ∃ F', y₁.regs gFrontier = F' := ⟨_, rfl⟩
  replace r₁ : y₁.regs gRes = F := r₁
  replace i₁ : IntAt w y₁.mem F (-s.lam κ p) F₁ := hF₁ ▸ i₁
  replace f₁ : F₁ ≤ F + IntNeg.alloc (digitLen w (s.lam κ p).natAbs) := hF₁ ▸ f₁
  replace m₁ : ∀ a < F, y₁.mem a = x.mem a := fun a ha => by rw [m₁ a ha, em₁]
  have q₁ : ∀ q : Fin 105, 20 ≤ q.val → y₁.regs q = x₁.regs q := fun q hq =>
    o₁ q (natBank_ne _ hq)
  have v₁ : y₁.regs pdp = P0 ∧ y₁.regs pdk1 = P2 ∧ y₁.regs plam = PL ∧ y₁.regs pdp1 = P1 ∧
      y₁.regs beta = radix w ∧ y₁.regs half = w / 2 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (rw [q₁ _ (by decide)]; subst hx₁; wram_simp [hbeta, hhalf])
  obtain ⟨v₁0, v₁2, v₁L, v₁1, v₁β, v₁h⟩ := v₁
  have lt₁ : F < F₁ := i₁.lt
  unfold IntNeg.alloc at f₁
  have hmv : ∀ {P : ℕ} {z : ℤ}, IntAt w x.mem P z F → IntAt w y₁.mem P z F₁ := fun h =>
    (h.mono_mem m₁).mono lt₁.le
  wram_exec [r₁, hF₁, v₁0, v₁2, v₁L, v₁1, v₁β, v₁h]
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
  wram_call (LLLEntryW.exec hw (x₂.comap (natBank (k := 57) (n := 105) (by norm_num)))
    (a := s.d p.val) (b := s.d (κ.val + 1)) (c := -s.lam κ p) (d := s.lam κ p)
    (e := s.d (p.val + 1)) (K := K) (f := F₁)
    (by show x₂.regs eBeta = radix w; subst hx₂; wram_simp [v₁β])
    (by show x₂.regs eHalf = w / 2; subst hx₂; wram_simp [v₁h])
    (by show x₂.regs eFrontier = F₁; subst hx₂; wram_simp)
    (by show IntAt w x₂.mem (x₂.regs ePa) _ F₁; rw [em₂]; subst hx₂; wram_simp; exact hmv hi0)
    (by show IntAt w x₂.mem (x₂.regs ePb) _ F₁; rw [em₂]; subst hx₂; wram_simp; exact hmv hi2)
    (by show IntAt w x₂.mem (x₂.regs ePc) _ F₁; rw [em₂]; subst hx₂; wram_simp; exact i₁)
    (by show IntAt w x₂.mem (x₂.regs ePd) _ F₁; rw [em₂]; subst hx₂; wram_simp; exact hmv hiL)
    (by show IntAt w x₂.mem (x₂.regs ePe) _ F₁; rw [em₂]; subst hx₂; wram_simp; exact hmv hi1)
    (by omega) hd0K hd2K hNK hLK hd1K (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₂ ⟨⟨r₂, i₂, f₂, m₂⟩, o₂⟩
  obtain ⟨R₂, hR₂⟩ : ∃ q, y₂.regs eRes = q := ⟨_, rfl⟩
  obtain ⟨F₂, hF₂⟩ : ∃ F', y₂.regs eFrontier = F' := ⟨_, rfl⟩
  replace r₂ : F₁ ≤ R₂ := hR₂ ▸ r₂
  replace i₂ : IntAt w y₂.mem R₂ (swapD s p κ) F₂ := by
    rw [swapD_eq_entry]; exact hR₂ ▸ hF₂ ▸ i₂
  replace f₂ : F₂ ≤ F₁ + BareissEntry.alloc K := hF₂ ▸ f₂
  replace m₂ : ∀ a < F₁, y₂.mem a = y₁.mem a := fun a ha => by rw [m₂ a ha, em₂]
  have q₂ : ∀ q : Fin 105, 57 ≤ q.val → y₂.regs q = x₂.regs q := fun q hq =>
    o₂ q (natBank_ne _ hq)
  have lt₂ : R₂ < F₂ := i₂.lt
  have hthru : ∀ q : Fin 105, 80 ≤ q.val → q ≠ one → q ≠ tmp → q ≠ addr → q ≠ plam →
      q ≠ pdp → q ≠ pdp1 → q ≠ pdk1 → q ≠ pneg → q ≠ pBn → q ≠ frontier →
        y₂.regs q = x.regs q := by
    intro q hq b₁ b₂ b₃ b₄ b₅ b₆ b₇ b₈ b₉ b₁₀
    obtain ⟨c₁, c₂, c₃, c₄, c₅, c₆, c₇, c₈, c₉, c₁₀, c₁₁⟩ := bank_ne hq
    rw [q₂ q (by omega)]; subst hx₂; wram_simp
    rw [q₁ q (by omega)]; subst hx₁; wram_simp
  have v₂ : y₂.regs plam = PL ∧ y₂.regs pdp = P0 ∧ y₂.regs pdp1 = P1 ∧
      y₂.regs pdk1 = P2 ∧ y₂.regs pneg = F := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      (rw [q₂ _ (by decide)]; subst hx₂; wram_simp [r₁, v₁L, v₁0, v₁1, v₁2])
  obtain ⟨v₂L, v₂0, v₂1, v₂2, v₂neg⟩ := v₂
  have v₂one : y₂.regs one = 1 := by
    rw [q₂ _ (by decide)]; subst hx₂; wram_simp; rw [q₁ _ (by decide)]; subst hx₁; wram_simp
  have hTp : IntNeg.time (digitLen w (s.lam κ p).natAbs) + BareissEntry.time K + 30 ≤
      prepTime K := by
    unfold prepTime IntNeg.time; omega
  wram_exec [hR₂, hF₂]
  refine ⟨by wram_simp [v₂L, hPL], by wram_simp [v₂0, hP0], by wram_simp [v₂1, hP1],
    by wram_simp [v₂2, hP2], by wram_simp [v₂neg]; omega, ?_, by wram_simp; omega,
    by wram_simp; exact i₂,
    by wram_simp [v₂one], fun a ha => ?_, by wram_simp; omega, by wram_simp; omega,
    fun q hq b₁ b₂ b₃ b₄ b₅ b₆ b₇ b₈ b₉ b₁₀ => ?_⟩
  · wram_simp [v₂neg]
    exact (i₁.mono_mem m₂).mono (by omega)
  · simp only [Data.set_mem]
    rw [m₂ a (by omega), m₁ a ha]
  · wram_simp
    exact hthru q hq b₁ b₂ b₃ b₄ b₅ b₆ b₇ b₈ b₉ b₁₀


/-- The new `λ_iκ` of `LLLTailW` is that of the exchange. -/
theorem tailT1_eq {n m : ℕ} (s : IState n m) {p κ : Fin n} (hpk : p.val + 1 = κ.val) {i : ℕ}
    (hi : κ.val < i) (hin : i < n) :
    tailT1 (tabAt s.lam) p.val κ.val (s.d (κ.val + 1)) (s.d (p.val + 1)) (s.lam κ p) i =
      tabAt (iSwap s p κ).lam i κ.val := by
  rw [iSwap_lam, tabAt_swapLam _ _ _ _ _ hin κ.2, ite_eq_right (fun h => by omega),
    ite_eq_right (fun h => by omega), ite_eq_left ⟨hi, rfl⟩]
  rfl

/-- The new `λ_ip` of `LLLTailW` is that of the exchange. -/
theorem tailT2_eq {n m : ℕ} (s : IState n m) {p κ : Fin n} (hpk : p.val + 1 = κ.val) {i : ℕ}
    (hi : κ.val < i) (hin : i < n) :
    tailT2 (tabAt s.lam) p.val κ.val (s.d (κ.val + 1)) (s.d (p.val + 1)) (s.lam κ p)
        (-s.lam κ p) (swapD s p κ) i =
      tabAt (iSwap s p κ).lam i p.val := by
  rw [iSwap_lam, tabAt_swapLam _ _ _ _ _ hin p.2, ite_eq_right (fun h => by omega),
    ite_eq_right (fun h => by omega), ite_eq_right (fun h => by omega),
    ite_eq_left ⟨hi, rfl⟩]
  unfold tailT2 tailT1
  congr 1
  ring


/-- **The tables after the exchange**, from the memories before and after each of its parts: the
rows below `κ` of `λ` (`M₁ → M₂`), the cell of `d_{p+1}` (`M₂ → M₃`), the rows of the basis
(`M₃ → M₄`) and the rows of `λ` (`M₄ → M₅`). -/
theorem swap_tables {w : ℕ} {n m : ℕ} {s : IState n m} {p κ : Fin n}
    {Pb Pl Pd lo hi F₁ G₂ Pbn : ℕ} {M₁ M₂ M₃ M₄ M₅ : ℕ → ℕ}
    (hpk : p.val + 1 = κ.val) (hlay : TabsLayout Pb Pl Pd n m lo hi) (hhiF : hi ≤ F₁)
    (hFG : F₁ ≤ G₂) (hst₁ : StAt w M₁ Pb Pl Pd s lo hi F₁)
    (hBn : IntOut w M₁ Pbn (swapD s p κ) lo hi F₁)
    (hT₂ : ∀ i, κ.val < i → i < n →
      IntOut w M₂ (M₂ (Pl + 2 + i * n + κ.val)) (tabAt (iSwap s p κ).lam i κ.val) lo hi G₂ ∧
      IntOut w M₂ (M₂ (Pl + 2 + i * n + p.val)) (tabAt (iSwap s p κ).lam i p.val) lo hi G₂)
    (m₂ : ∀ a < F₁, (∀ i, κ.val < i → i < n → a ≠ Pl + 2 + i * n + κ.val ∧
      a ≠ Pl + 2 + i * n + p.val) → M₂ a = M₁ a)
    (hfr₁₂ : ∀ a < G₂, (a < lo ∨ hi ≤ a) → a < F₁ → M₂ a = M₁ a)
    (em₃ : M₃ = Function.update M₂ (Pd + 1 + p.val + 1) Pbn)
    (s₃ : ∀ c < m, M₄ (Pb + 2 + p.val * m + c) = M₃ (Pb + 2 + κ.val * m + c) ∧
      M₄ (Pb + 2 + κ.val * m + c) = M₃ (Pb + 2 + p.val * m + c))
    (r₃ : ∀ a, (a < Pb + 2 + p.val * m ∨ Pb + 2 + p.val * m + m ≤ a) →
      (a < Pb + 2 + κ.val * m ∨ Pb + 2 + κ.val * m + m ≤ a) → M₄ a = M₃ a)
    (s₄ : ∀ j < p.val, M₅ (Pl + 2 + p.val * n + j) = M₄ (Pl + 2 + κ.val * n + j) ∧
      M₅ (Pl + 2 + κ.val * n + j) = M₄ (Pl + 2 + p.val * n + j))
    (r₄ : ∀ a, (a < Pl + 2 + p.val * n ∨ Pl + 2 + p.val * n + p.val ≤ a) →
      (a < Pl + 2 + κ.val * n ∨ Pl + 2 + κ.val * n + p.val ≤ a) → M₅ a = M₄ a) :
    StAt w M₅ Pb Pl Pd (iSwap s p κ) lo hi G₂ ∧
      ∀ a < F₁, (a < lo ∨ hi ≤ a) → M₅ a = M₁ a := by
  obtain ⟨hlo, hPl, hPd, hhi⟩ := hlay
  have hκn := κ.2
  have hpn := p.2
  have hpk' : p.val < κ.val := by omega
  have hm1 : κ.val * m + m ≤ n * m := by
    have := Nat.mul_le_mul_right m (show κ.val + 1 ≤ n by omega)
    rw [Nat.succ_mul] at this; omega
  have hm2 : p.val * m + m ≤ κ.val * m := by
    have := Nat.mul_le_mul_right m (show p.val + 1 ≤ κ.val by omega)
    rw [Nat.succ_mul] at this; omega
  have hn1 : κ.val * n + n ≤ n * n := by
    have := Nat.mul_le_mul_right n (show κ.val + 1 ≤ n by omega)
    rw [Nat.succ_mul] at this; omega
  have hn2 : p.val * n + n ≤ κ.val * n := by
    have := Nat.mul_le_mul_right n (show p.val + 1 ≤ κ.val by omega)
    rw [Nat.succ_mul] at this; omega
  have hdcell : Pd + 1 + p.val + 1 = Pd + 1 + (p.val + 1) := by omega
  have hM25 : ∀ a, (a < Pb + 2 + p.val * m ∨ Pb + 2 + p.val * m + m ≤ a) →
      (a < Pb + 2 + κ.val * m ∨ Pb + 2 + κ.val * m + m ≤ a) →
      (a < Pl + 2 + p.val * n ∨ Pl + 2 + p.val * n + p.val ≤ a) →
      (a < Pl + 2 + κ.val * n ∨ Pl + 2 + κ.val * n + p.val ≤ a) → a ≠ Pd + 1 + p.val + 1 →
        M₅ a = M₂ a := fun a h₁ h₂ h₃ h₄ h₅ => by
    rw [r₄ a h₃ h₄, r₃ a h₁ h₂, em₃, Function.update_of_ne h₅]
  have hfr₂₅ : ∀ a < G₂, (a < lo ∨ hi ≤ a) → M₅ a = M₂ a := fun a _ h =>
    hM25 a (by omega) (by omega) (by omega) (by omega) (by omega)
  have hfr₁₅ : ∀ a < F₁, (a < lo ∨ hi ≤ a) → M₅ a = M₁ a := fun a ha h => by
    rw [hfr₂₅ a (by omega) h, hfr₁₂ a (by omega) h ha]
  have hno : ∀ a < Pl + 2 + n * n, a < Pl + 2 → (∀ i, κ.val < i → i < n →
      a ≠ Pl + 2 + i * n + κ.val ∧ a ≠ Pl + 2 + i * n + p.val) := fun a _ ha i _ hin => by
    constructor <;> omega
  have hnoD : ∀ a, Pl + 2 + n * n ≤ a → (∀ i, κ.val < i → i < n →
      a ≠ Pl + 2 + i * n + κ.val ∧ a ≠ Pl + 2 + i * n + p.val) := fun a ha i _ hin => by
    have := lll_row_lt hin hκn
    have := lll_row_lt hin hpn
    constructor <;> omega
  have hL12 : ∀ i < n, ∀ j < n, (i ≤ κ.val ∨ (j ≠ κ.val ∧ j ≠ p.val)) →
      M₂ (Pl + 2 + i * n + j) = M₁ (Pl + 2 + i * n + j) := fun i hin j hj hcase =>
    m₂ _ (by have := lll_row_lt hin hj; omega) (lll_tail_untouched hj hκn hpn hcase)
  refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_⟩, fun i hin c hc => ?_, fun i hin j hj => ?_, fun l hl => ?_⟩,
    hfr₁₅⟩
  -- the headers
  · rw [hM25 Pb (by omega) (by omega) (by omega) (by omega) (by omega),
      m₂ Pb (by omega) (hno Pb (by omega) (by omega))]
    exact hst₁.hdr.1
  · rw [hM25 (Pb + 1) (by omega) (by omega) (by omega) (by omega) (by omega),
      m₂ (Pb + 1) (by omega) (hno (Pb + 1) (by omega) (by omega))]
    exact hst₁.hdr.2.1
  · rw [hM25 Pl (by omega) (by omega) (by omega) (by omega) (by omega),
      m₂ Pl (by omega) (hno Pl (by omega) (by omega))]
    exact hst₁.hdr.2.2.1
  · rw [hM25 (Pl + 1) (by omega) (by omega) (by omega) (by omega) (by omega),
      m₂ (Pl + 1) (by omega) (hno (Pl + 1) (by omega) (by omega))]
    exact hst₁.hdr.2.2.2.1
  · rw [hM25 Pd (by omega) (by omega) (by omega) (by omega) (by omega),
      m₂ Pd (by omega) (hnoD Pd (by omega))]
    exact hst₁.hdr.2.2.2.2
  -- the basis
  · have hrc := lll_row_lt hin hc
    rw [iSwap_b s p κ hin hc]
    have hb₁ : ∀ i' < n, M₂ (Pb + 2 + i' * m + c) = M₁ (Pb + 2 + i' * m + c) :=
      fun i' hi' => m₂ _ (by have := lll_row_lt hi' hc; omega)
        (hno _ (by have := lll_row_lt hi' hc; omega) (by have := lll_row_lt hi' hc; omega))
    have hb₃ : ∀ i' < n, M₃ (Pb + 2 + i' * m + c) = M₂ (Pb + 2 + i' * m + c) :=
      fun i' hi' => by
        rw [em₃, Function.update_of_ne (by have := lll_row_lt hi' hc; omega)]
    have hb₄ : M₅ (Pb + 2 + i * m + c) = M₄ (Pb + 2 + i * m + c) :=
      r₄ _ (Or.inl (by omega)) (Or.inl (by omega))
    rw [hb₄]
    by_cases hip : i = p.val
    · subst hip
      rw [ite_eq_left rfl, (s₃ c hc).1, hb₃ κ.val hκn, hb₁ κ.val hκn]
      exact ((hst₁.b κ.val hκn c hc).frame hfr₁₅ (by omega)).mono hFG
    · rw [ite_eq_right hip]
      by_cases hik : i = κ.val
      · subst hik
        rw [ite_eq_left rfl, (s₃ c hc).2, hb₃ p.val hpn, hb₁ p.val hpn]
        exact ((hst₁.b p.val hpn c hc).frame hfr₁₅ (by omega)).mono hFG
      · rw [ite_eq_right hik]
        have h₁ := lll_row_out hip hc
        have h₂ := lll_row_out hik hc
        rw [r₃ _ (by omega) (by omega), hb₃ i hin, hb₁ i hin]
        exact ((hst₁.b i hin c hc).frame hfr₁₅ (by omega)).mono hFG
  -- `λ`
  · have hrc := lll_row_lt hin hj
    have hl₄ : ∀ i' < n, ∀ j' < n, M₄ (Pl + 2 + i' * n + j') = M₂ (Pl + 2 + i' * n + j') :=
      fun i' hi' j' hj' => by
        have := lll_row_lt hi' hj'
        rw [r₃ _ (Or.inr (by omega)) (Or.inr (by omega)), em₃, Function.update_of_ne (by omega)]
    rw [iSwap_lam, tabAt_swapLam _ _ _ _ _ hin hj]
    by_cases hc1 : i = p.val ∧ j < p.val
    · obtain ⟨rfl, hjp⟩ := hc1
      rw [ite_eq_left ⟨rfl, hjp⟩, (s₄ j hjp).1, hl₄ κ.val hκn j hj,
        hL12 κ.val hκn j hj (Or.inl le_rfl)]
      exact ((hst₁.lam κ.val hκn j hj).frame hfr₁₅ (by omega)).mono hFG
    rw [ite_eq_right hc1]
    by_cases hc2 : i = κ.val ∧ j < p.val
    · obtain ⟨rfl, hjp⟩ := hc2
      rw [ite_eq_left ⟨rfl, hjp⟩, (s₄ j hjp).2, hl₄ p.val hpn j hj,
        hL12 p.val hpn j hj (Or.inl hpk'.le)]
      exact ((hst₁.lam p.val hpn j hj).frame hfr₁₅ (by omega)).mono hFG
    rw [ite_eq_right hc2]
    have hout₁ : (Pl + 2 + i * n + j < Pl + 2 + p.val * n ∨
        Pl + 2 + p.val * n + p.val ≤ Pl + 2 + i * n + j) := by
      by_cases hip : i = p.val
      · subst hip; omega
      · have := lll_row_out hip hj; omega
    have hout₂ : (Pl + 2 + i * n + j < Pl + 2 + κ.val * n ∨
        Pl + 2 + κ.val * n + p.val ≤ Pl + 2 + i * n + j) := by
      by_cases hik : i = κ.val
      · subst hik; omega
      · have := lll_row_out hik hj; omega
    rw [r₄ _ hout₁ hout₂, hl₄ i hin j hj]
    by_cases hc3 : κ.val < i ∧ j = κ.val
    · obtain ⟨hκi, rfl⟩ := hc3
      rw [ite_eq_left ⟨hκi, rfl⟩]
      have h := (hT₂ i hκi hin).1
      rw [iSwap_lam, tabAt_swapLam _ _ _ _ _ hin hκn, ite_eq_right (fun h => by omega),
        ite_eq_right (fun h => by omega), ite_eq_left ⟨hκi, rfl⟩] at h
      exact h.frame hfr₂₅ (by omega)
    rw [ite_eq_right hc3]
    by_cases hc4 : κ.val < i ∧ j = p.val
    · obtain ⟨hκi, rfl⟩ := hc4
      rw [ite_eq_left ⟨hκi, rfl⟩]
      have h := (hT₂ i hκi hin).2
      rw [iSwap_lam, tabAt_swapLam _ _ _ _ _ hin hpn, ite_eq_right (fun h => by omega),
        ite_eq_right (fun h => by omega), ite_eq_right (fun h => by omega),
        ite_eq_left ⟨hκi, rfl⟩] at h
      exact h.frame hfr₂₅ (by omega)
    rw [ite_eq_right hc4]
    have hcase : i ≤ κ.val ∨ (j ≠ κ.val ∧ j ≠ p.val) := by
      by_cases hik : i ≤ κ.val
      · exact Or.inl hik
      · exact Or.inr ⟨fun h => hc3 ⟨by omega, h⟩, fun h => hc4 ⟨by omega, h⟩⟩
    rw [hL12 i hin j hj hcase]
    exact ((hst₁.lam i hin j hj).frame hfr₁₅ (by omega)).mono hFG
  -- `d`
  · rw [iSwap_d]
    have hd₄ : M₅ (Pd + 1 + l) = M₃ (Pd + 1 + l) := by
      rw [r₄ _ (Or.inr (by omega)) (Or.inr (by omega)), r₃ _ (Or.inr (by omega))
        (Or.inr (by omega))]
    rw [hd₄, em₃]
    by_cases hlp : l = p.val + 1
    · subst hlp
      rw [← hdcell, Function.update_self, Function.update_self]
      exact (hBn.frame hfr₁₅ (by omega)).mono hFG
    · rw [Function.update_of_ne (by omega), Function.update_of_ne hlp,
        m₂ _ (by omega) (hnoD _ (by omega))]
      exact ((hst₁.d l hl).frame hfr₁₅ (by omega)).mono hFG

/-- **The exchange on the word RAM** (`iSwap`). For the tables of a state `s` (`StAt`) in the
table region `[lo, hi)` below the frontier `F`, with all integers of `s` and of `iSwap s p κ`
below `2 ^ K`, and `κ = p + 1 < n` in `kap` and `pp`, the program updates the tables to those of
`iSwap s p κ`, within `time n m K` instructions and `alloc n K` cells. Memory below `F` outside
the table region is unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 105) {n m : ℕ} {s : IState n m} {p κ : Fin n}
    {Pb Pl Pd lo hi F K : ℕ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = F)
    (hpbt : x.regs pbt = Pb + 2) (hplt : x.regs plt = Pl + 2) (hpdc : x.regs pdc = Pd + 1)
    (hmm : x.regs mm = m) (hnn : x.regs nn = n) (hkap : x.regs kap = κ.val)
    (hpp : x.regs pp = p.val) (hpk : p.val + 1 = κ.val) (hlay : TabsLayout Pb Pl Pd n m lo hi)
    (hhiF : hi ≤ F) (hst : StAt w x.mem Pb Pl Pd s lo hi F) (hB : LLLBnd K s)
    (hB' : LLLBnd K (iSwap s p κ)) (hfit : Fits w (F + alloc n K)) :
    ∃ y, ExecWithin w program x y (time n m K) ∧
      StAt w y.mem Pb Pl Pd (iSwap s p κ) lo hi (y.regs frontier) ∧
      (∀ a < F, (a < lo ∨ hi ≤ a) → y.mem a = x.mem a) ∧
      F ≤ y.regs frontier ∧ y.regs frontier ≤ F + alloc n K := by
  have hlay' := hlay
  obtain ⟨hlo, hPl, hPd, hhi⟩ := hlay'
  have hκn := κ.2
  have hpn := p.2
  have hpk' : p.val < κ.val := by omega
  have hm1 : κ.val * m + m ≤ n * m := by
    have := Nat.mul_le_mul_right m (show κ.val + 1 ≤ n by omega)
    rw [Nat.succ_mul] at this; omega
  have hm2 : p.val * m + m ≤ κ.val * m := by
    have := Nat.mul_le_mul_right m (show p.val + 1 ≤ κ.val by omega)
    rw [Nat.succ_mul] at this; omega
  have hn1 : κ.val * n + n ≤ n * n := by
    have := Nat.mul_le_mul_right n (show κ.val + 1 ≤ n by omega)
    rw [Nat.succ_mul] at this; omega
  have hn2 : p.val * n + n ≤ κ.val * n := by
    have := Nat.mul_le_mul_right n (show p.val + 1 ≤ κ.val by omega)
    rw [Nat.succ_mul] at this; omega
  have htl : LLLTailW.time (n - (κ.val + 1)) K ≤ LLLTailW.time n K := by
    unfold LLLTailW.time
    have := Nat.mul_le_mul_right (2 * BareissEntry.time K + 33) (show n - (κ.val + 1) ≤ n by omega)
    omega
  have hal : LLLTailW.alloc (n - (κ.val + 1)) K ≤ LLLTailW.alloc n K :=
    Nat.mul_le_mul_right _ (by omega)
  have hsl : LLLSwapW.time p.val ≤ LLLSwapW.time n := by unfold LLLSwapW.time; omega
  unfold alloc at hfit ⊢
  unfold time
  unfold program
  refine WP.exists_execWithin (WP.seq ?_)
  wram_call (prep_exec hw x hbeta hhalf hf hplt hpdc hnn hkap hpp hpk hlay hhiF hst hB
    (hfit.of_le (by omega)))
    with y₁ ⟨hPL, hP0, hP1, hP2, hneg₁, ineg, hbn₁, ibn, hone, hmem₁, hF₁lo, hF₁hi, hthru₁⟩
  obtain ⟨F₁, hF₁⟩ : ∃ F', y₁.regs frontier = F' := ⟨_, rfl⟩
  rw [hF₁] at ineg ibn hF₁lo hF₁hi
  have k₁ : y₁.regs beta = radix w ∧ y₁.regs half = w / 2 ∧ y₁.regs pbt = Pb + 2 ∧
      y₁.regs plt = Pl + 2 ∧ y₁.regs pdc = Pd + 1 ∧ y₁.regs mm = m ∧ y₁.regs nn = n ∧
      y₁.regs kap = κ.val ∧ y₁.regs pp = p.val := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (rwa [hthru₁ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide)])
  obtain ⟨k₁β, k₁h, k₁b, k₁l, k₁d, k₁m, k₁n, k₁k, k₁p⟩ := k₁
  have hst₁ : StAt w y₁.mem Pb Pl Pd s lo hi F₁ := (hst.of_mem hlay hhiF hmem₁).mono hF₁lo
  have hPL' : y₁.regs plam = y₁.mem (Pl + 2 + κ.val * n + p.val) := by
    rw [hPL, hmem₁ _ (by have := lll_row_lt hκn hpn; omega)]
  have hP1' : y₁.regs pdp1 = y₁.mem (Pd + 1 + (p.val + 1)) := by
    rw [hP1, hmem₁ _ (by omega), Nat.add_assoc (Pd + 1)]
  have hP2' : y₁.regs pdk1 = y₁.mem (Pd + 1 + (κ.val + 1)) := by
    rw [hP2, hmem₁ _ (by omega), show Pd + 1 + p.val + 1 + 1 = Pd + 1 + (κ.val + 1) by omega]
  have hD1₁ : IntOut w y₁.mem (y₁.regs pdk1) (s.d (κ.val + 1)) lo hi F₁ := by
    rw [hP2']; exact hst₁.d _ (by omega)
  have hDp1₁ : IntOut w y₁.mem (y₁.regs pdp1) (s.d (p.val + 1)) lo hi F₁ := by
    rw [hP1']; exact hst₁.d _ (by omega)
  have hLm₁ : IntOut w y₁.mem (y₁.regs plam) (s.lam κ p) lo hi F₁ := by
    rw [hPL']; have := hst₁.lam κ.val hκn p.val hpn; rwa [tabAt_fin] at this
  have hNg₁ : IntOut w y₁.mem (y₁.regs pneg) (-s.lam κ p) lo hi F₁ := IntOut.new ineg (by omega)
  have hBn₁ : IntOut w y₁.mem (y₁.regs pBn) (swapD s p κ) lo hi F₁ := IntOut.new ibn (by omega)
  have hBnK : (swapD s p κ).natAbs < 2 ^ K := by
    have := hB'.d_lt (p.val + 1) (by omega)
    rwa [iSwap_d, Function.update_self] at this
  have hLm₁K : (s.lam κ p).natAbs < 2 ^ K := by
    have := hB.lam_lt κ.val p.val hpk'
    rwa [tabAt_fin] at this
  have hf₁ : Fits w (Pd + 1 + p.val) := hfit.of_le (by omega)
  have hf₂ : Fits w (Pd + 1 + p.val + 1) := hfit.of_le (by omega)
  have hf₃ : Fits w (p.val * m) := hfit.of_le (by omega)
  have hf₄ : Fits w (Pb + 2 + p.val * m) := hfit.of_le (by omega)
  have hf₅ : Fits w (κ.val * m) := hfit.of_le (by omega)
  have hf₆ : Fits w (Pb + 2 + κ.val * m) := hfit.of_le (by omega)
  have hf₇ : Fits w (p.val * n) := hfit.of_le (by omega)
  have hf₈ : Fits w (Pl + 2 + p.val * n) := hfit.of_le (by omega)
  have hf₉ : Fits w (κ.val * n) := hfit.of_le (by omega)
  have hf₁₀ : Fits w (Pl + 2 + κ.val * n) := hfit.of_le (by omega)
  unfold tail swaps
  wram_exec [k₁β, k₁h, k₁l, k₁n, k₁k, k₁p, hF₁]
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
  wram_call (LLLTailW.exec hw (x₂.comap (natBank (k := 80) (n := 105) (by norm_num)))
    (Lb := Pl + 2) (n := n) (p := p.val) (κ := κ.val) (K := K) (lo := lo) (hi := hi) (F := F₁)
    (L := tabAt s.lam) (D1 := s.d (κ.val + 1)) (Dp1 := s.d (p.val + 1)) (Lm := s.lam κ p)
    (Ng := -s.lam κ p) (Bn := swapD s p κ)
    (by show x₂.regs tBeta = radix w; subst hx₂; wram_simp [k₁β])
    (by show x₂.regs tHalf = w / 2; subst hx₂; wram_simp [k₁h])
    (by show x₂.regs tFrontier = F₁; subst hx₂; wram_simp [hF₁])
    (by show x₂.regs tLbase = Pl + 2; subst hx₂; wram_simp [k₁l])
    (by show x₂.regs tNn = n; subst hx₂; wram_simp [k₁n])
    (by show x₂.regs tPp = p.val; subst hx₂; wram_simp [k₁p])
    (by show x₂.regs tKp = κ.val; subst hx₂; wram_simp [k₁k])
    hpk' hκn (by omega) (by omega) (by omega)
    (fun i _ hin => by
      simp only [Data.comap_mem]
      rw [em₂]
      exact ⟨hst₁.lam i hin p.val hpn, hst₁.lam i hin κ.val hκn⟩)
    (by show IntOut w x₂.mem (x₂.regs tPdk1) _ lo hi F₁; rw [em₂]; subst hx₂; wram_simp
        exact hD1₁)
    (by show IntOut w x₂.mem (x₂.regs tPdp1) _ lo hi F₁; rw [em₂]; subst hx₂; wram_simp
        exact hDp1₁)
    (by show IntOut w x₂.mem (x₂.regs tPlam) _ lo hi F₁; rw [em₂]; subst hx₂; wram_simp
        exact hLm₁)
    (by show IntOut w x₂.mem (x₂.regs tPneg) _ lo hi F₁; rw [em₂]; subst hx₂; wram_simp
        exact hNg₁)
    (by show IntOut w x₂.mem (x₂.regs tPBn) _ lo hi F₁; rw [em₂]; subst hx₂; wram_simp
        exact hBn₁)
    (by have := hB.d_pos (κ.val + 1) (by omega); omega)
    (by have := hB.d_pos (p.val + 1) (by omega); omega)
    (hB.d_lt _ (by omega)) (hB.d_lt _ (by omega)) hLm₁K (by rwa [Int.natAbs_neg]) hBnK
    (fun i hi hin => ⟨hB.lam_lt _ _ (by omega), hB.lam_lt _ _ hi,
      by rw [tailT1_eq s hpk hi hin]; exact hB'.lam_lt _ _ hi⟩)
    (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₂ ⟨⟨hT₂, m₂, f₂, f₂'⟩, o₂⟩
  obtain ⟨G₂, hG₂⟩ : ∃ F', y₂.regs tFrontier = F' := ⟨_, rfl⟩
  replace hT₂ : ∀ i, κ.val < i → i < n →
      IntOut w y₂.mem (y₂.mem (Pl + 2 + i * n + κ.val)) (tabAt (iSwap s p κ).lam i κ.val) lo hi
        G₂ ∧
      IntOut w y₂.mem (y₂.mem (Pl + 2 + i * n + p.val)) (tabAt (iSwap s p κ).lam i p.val) lo hi
        G₂ := fun i hi hin => by
    rw [← tailT1_eq s hpk hi hin, ← tailT2_eq s hpk hi hin]
    exact hG₂ ▸ hT₂ i hi hin
  replace m₂ : ∀ a < F₁, (∀ i, κ.val < i → i < n → a ≠ Pl + 2 + i * n + κ.val ∧
      a ≠ Pl + 2 + i * n + p.val) → y₂.mem a = y₁.mem a := fun a ha h => by
    rw [m₂ a ha h, em₂]
  replace f₂ : F₁ ≤ G₂ := hG₂ ▸ f₂
  replace f₂' : G₂ ≤ F₁ + LLLTailW.alloc (n - (κ.val + 1)) K := hG₂ ▸ f₂'
  have q₂ : ∀ q : Fin 105, 80 ≤ q.val → y₂.regs q = x₂.regs q := fun q hq =>
    o₂ q (natBank_ne _ hq)
  have v₂ : y₂.regs pdc = Pd + 1 ∧ y₂.regs pp = p.val ∧ y₂.regs one = 1 ∧
      y₂.regs pBn = y₁.regs pBn ∧ y₂.regs mm = m ∧ y₂.regs pbt = Pb + 2 ∧ y₂.regs kap = κ.val ∧
      y₂.regs nn = n ∧ y₂.regs plt = Pl + 2 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (rw [q₂ _ (by decide)]; subst hx₂; wram_simp [k₁d, k₁p, hone, k₁m, k₁b, k₁k, k₁n, k₁l])
  obtain ⟨v₂d, v₂p, v₂one, v₂bn, v₂m, v₂b, v₂k, v₂n, v₂l⟩ := v₂
  have hfr₁₂ : ∀ a < F₁, (a < lo ∨ hi ≤ a) → y₂.mem a = y₁.mem a := fun a ha h =>
    m₂ a ha fun i _ hin => by
      have := lll_row_lt hin hκn
      have := lll_row_lt hin hpn
      omega
  -- the cell of `d_{p+1}`, then the rows of the basis
  wram_exec [hG₂, v₂d, v₂p, v₂one, v₂bn, v₂m, v₂b, v₂k]
  refine WP.name fun x₃ hx₃ => ?_
  have em₃ : x₃.mem = Function.update y₂.mem (Pd + 1 + p.val + 1) (y₁.regs pBn) := by
    subst hx₃; rfl
  wram_call (LLLSwapW.exec hw (x₃.comap (natBank (k := 80) (n := 105) (by norm_num)))
    (A := Pb + 2 + p.val * m) (B := Pb + 2 + κ.val * m) (N := m)
    (by show x₃.regs wPa = _; subst hx₃; wram_simp)
    (by show x₃.regs wPb = _; subst hx₃; wram_simp)
    (by show x₃.regs wLen = m; subst hx₃; wram_simp [v₂m])
    (Or.inl (by omega)) (hfit.of_le (by omega)) (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₃ ⟨⟨s₃, r₃⟩, o₃⟩
  have q₃ : ∀ q : Fin 105, 80 ≤ q.val → y₃.regs q = x₃.regs q := fun q hq =>
    o₃ q (natBank_ne _ hq)
  have v₃ : y₃.regs pp = p.val ∧ y₃.regs nn = n ∧ y₃.regs plt = Pl + 2 ∧
      y₃.regs kap = κ.val := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (rw [q₃ _ (by decide)]; subst hx₃; wram_simp [v₂p, v₂n, v₂l, v₂k])
  obtain ⟨v₃p, v₃n, v₃l, v₃k⟩ := v₃
  -- the rows of `λ`
  wram_exec [v₃p, v₃n, v₃l, v₃k]
  refine WP.name fun x₄ hx₄ => ?_
  have em₄ : x₄.mem = y₃.mem := by subst hx₄; rfl
  wram_call (LLLSwapW.exec hw (x₄.comap (natBank (k := 80) (n := 105) (by norm_num)))
    (A := Pl + 2 + p.val * n) (B := Pl + 2 + κ.val * n) (N := p.val)
    (by show x₄.regs wPa = _; subst hx₄; wram_simp)
    (by show x₄.regs wPb = _; subst hx₄; wram_simp)
    (by show x₄.regs wLen = p.val; subst hx₄; wram_simp [v₃p])
    (Or.inl (by omega)) (hfit.of_le (by omega)) (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₄ ⟨⟨s₄, r₄⟩, o₄⟩
  have q₄ : ∀ q : Fin 105, 80 ≤ q.val → y₄.regs q = x₄.regs q := fun q hq =>
    o₄ q (natBank_ne _ hq)
  have hF₄ : y₄.regs frontier = G₂ := by
    rw [q₄ _ (by decide)]; subst hx₄; wram_simp; rw [q₃ _ (by decide)]; subst hx₃; wram_simp
  have em₄ : x₄.mem = y₃.mem := em₄
  obtain ⟨hst', hfr⟩ := swap_tables (w := w) (M₁ := y₁.mem) (M₂ := y₂.mem) (M₃ := x₃.mem)
    (M₄ := y₃.mem) (M₅ := y₄.mem) (Pbn := y₁.regs pBn) hpk hlay (by omega) f₂ hst₁ hBn₁ hT₂ m₂
    (fun a _ h ha => hfr₁₂ a ha h) em₃ s₃ r₃ (fun j hj => by rw [← em₄]; exact s₄ j hj)
    (fun a h₁ h₂ => by rw [r₄ a h₁ h₂, em₄])
  rw [hF₄]
  exact ⟨by omega, hst', fun a ha h => by rw [hfr a (by omega) h, hmem₁ a ha], by omega,
    by omega⟩

end LLLSwapStepW

end ShortestVectorLIP.WordRAM
