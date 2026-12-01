import ShortestVectorLIP.WordRAM.FactorLLL82.NatPow3
import ShortestVectorLIP.WordRAM.FactorLLL82.LatTable
import ShortestVectorLIP.Factoring.Algorithm

/-!
# The tests (2.15) and (2.17) of algorithm (3.1) on the word RAM

After the basis reduction, algorithm (3.1) of Lenstra–Lenstra–Lovász [LLL82] tests (2.15) for
`b_1` and finds `t` as `1 +` the largest index satisfying (2.17). At Level F both use
`Factoring.test217 F m n Q b j`, the integer form `F^m |b_j|^{2n} < Q` (with `F = |f|²`,
`Q = (p^k)^{2l}`, and `|b_j|² = vecNormSq (b j)`), and `t = Factoring.lastIdx (test217 …) (m + 1)`.
This file computes `[test217 … 0]` and `lastIdx (test217 …) (m + 1)` exactly on the word RAM. No
numbered statement of the paper is proved here.

## The program

`Test217W.program` (`55` registers; `NatPowW`, `ListNormSqW`, `NatMul` and `NatCmp` run in the bank
`0, …, 35`): the power `F^m` once (`NatPowW`), then for `j = 0, …, m`: the squared length
`|b_j|²` of row `j` of the table (`ListNormSqW` on the view at `pb + 1 + j (m + 1)`), its power
`|b_j|^{2n}` (`NatPowW`), the product with `F^m` (`NatMul`, `Test217W.valPart`) and its comparison
with `Q` (`NatCmp`); on success `tt := j + 1` and `ok0 := ok0 + [j = 0]`. The loop invariant records
`tt = lastIdx (test217 …) j` (`Factoring.lastIdx_succ`) and `ok0 = [0 < j ∧ test217 … 0]`.

## Costs

For entries of `b` below `2 ^ K_b` in absolute value, `F < 2 ^ K_F` and `Q < 2 ^ K_Q`: `F^m` has at
most `K_F m + 1` digits, `|b_j|² < 2 ^ (2 K_b + m + 1)` (`ListNormSqW.listNormSq_lt`), so
`|b_j|^{2n}` has at most `(2 K_b + m + 1) n + 1` digits. One row costs at most
`Test217W.stepTime m n K_b K_F K_Q` instructions and `Test217W.stepAlloc m n K_b K_F` cells; the
whole test at most
`Test217W.time m n K_b K_F K_Q = NatPowW.time m K_F + (m + 1) (stepTime + 2) + 20` instructions
and `Test217W.alloc m n K_b K_F = m + 2 + NatPowW.alloc m K_F + (m + 1) stepAlloc` cells. Both
are polynomial (`Test217W.time_le_poly`, `Test217W.alloc_le_poly`).

## References

* [LLL82] A. K. Lenstra, H. W. Lenstra, Jr., L. Lovász, *Factoring polynomials with rational
  coefficients*, Math. Ann. 261 (1982), 515–534.
-/

namespace ShortestVectorLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword ShortestVectorLIP.Factoring

namespace Test217W

/-! ### Level-F facts -/

/-- `|v|²` of a vector is the squared length of its list of entries. -/
theorem listNormSq_ofFn {r : ℕ} (v : Fin r → ℤ) : listNormSq (List.ofFn v) = vecNormSq v := by
  rw [listNormSq_eq, toPoly_ofFn, polyNormSq_vecPoly]

/-- The test of row `j < m + 1` through the squared length of its list of entries. -/
theorem test217_eq {F m n Q : ℕ} {b : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ} {j : ℕ}
    (hj : j < m + 1) :
    test217 F m n Q b j = decide (F ^ m * listNormSq (List.ofFn (b ⟨j, hj⟩)) ^ n < Q) := by
  unfold test217
  rw [dite_eq_left hj, listNormSq_ofFn]

/-- **A row of a table is a view**: row `j` of the table of `b` at `PB` is the integer view of
`List.ofFn (b j)` at `j r + PB + 1`. -/
theorem rowView {w : ℕ} {mem : ℕ → ℕ} {PB F r : ℕ} {b : Matrix (Fin r) (Fin r) ℤ}
    (hb : IntMatTableAt w mem PB b F) {j : ℕ} (hj : j < r) :
    IntView w mem (j * r + PB + 1) (List.ofFn (b ⟨j, hj⟩)) F := by
  obtain ⟨hsz, -, -, hent⟩ := LatBasisW.intMatTableAt_cells.1 hb
  have h₁ : (j + 1) * r ≤ r * r := Nat.mul_le_mul_right _ hj
  have h₂ : (j + 1) * r = j * r + r := Nat.succ_mul j r
  refine ⟨by rw [List.length_ofFn]; omega, fun i hi => ?_⟩
  rw [List.length_ofFn] at hi
  rw [List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact hi), List.getElem_ofFn,
    show j * r + PB + 1 + 1 + i = PB + 2 + (j * r + i) by omega]
  exact hent ⟨j, hj⟩ ⟨i, hi⟩

/-- The entries of a row are bounded as the entries of the matrix. -/
theorem rowBound {r Kb : ℕ} {b : Matrix (Fin r) (Fin r) ℤ} (hKb : ∀ i k, (b i k).natAbs < 2 ^ Kb)
    (j : Fin r) : IntListBound (List.ofFn (b j)) Kb := by
  intro z hz
  obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hz
  exact hKb j k

/-! ### The program -/

/-- The first factor of `NatMul` (bank register `NatMul.pa`). -/
abbrev mPa : Fin 55 := 0
/-- The second factor of `NatMul` (bank register `NatMul.pb`). -/
abbrev mPb : Fin 55 := 1
/-- The radix of `NatMul` (bank register `NatMul.beta`). -/
abbrev mBeta : Fin 55 := 2
/-- The frontier of `NatMul` (bank register `NatMul.frontier`). -/
abbrev mFrontier : Fin 55 := 3
/-- The product of `NatMul` (bank register `NatMul.res`). -/
abbrev mRes : Fin 55 := 4
/-- The first operand of `NatCmp` (bank register `NatCmp.pa`). -/
abbrev cPa : Fin 55 := 0
/-- The second operand of `NatCmp` (bank register `NatCmp.pb`). -/
abbrev cPb : Fin 55 := 1
/-- The answer of `NatCmp` (bank register `NatCmp.ord`). -/
abbrev cOrd : Fin 55 := 4
/-- Input: the address of the table of `b` (preserved). -/
abbrev pb : Fin 55 := 36
/-- Input: the address of the block of `F` (preserved). -/
abbrev pf : Fin 55 := 37
/-- Input: the address of the block of `Q` (preserved). -/
abbrev pq : Fin 55 := 38
/-- Input: the word `m` (preserved). -/
abbrev mm : Fin 55 := 39
/-- Input: the word `n` (preserved). -/
abbrev nn : Fin 55 := 40
/-- The radix (preserved). -/
abbrev beta : Fin 55 := 41
/-- The frontier. -/
abbrev frontier : Fin 55 := 42
/-- Output: `[test217 … 0]`. -/
abbrev ok0 : Fin 55 := 43
/-- Output: `lastIdx (test217 …) (m + 1)`. -/
abbrev tt : Fin 55 := 44
/-- Constant one. -/
abbrev one : Fin 55 := 45
/-- `m + 1`. -/
abbrev m1 : Fin 55 := 46
/-- The row index `j`. -/
abbrev jj : Fin 55 := 47
/-- The address of the block of `F^m`. -/
abbrev fm : Fin 55 := 48
/-- The address of the view of row `j`. -/
abbrev rv : Fin 55 := 49
/-- The address of the block of `|b_j|²`. -/
abbrev ps : Fin 55 := 50
/-- The address of the block of `|b_j|^{2n}`. -/
abbrev psn : Fin 55 := 51
/-- The address of the block of `F^m |b_j|^{2n}`. -/
abbrev px : Fin 55 := 52
/-- The answer of the comparison. -/
abbrev ord : Fin 55 := 53
/-- Scratch. -/
abbrev z : Fin 55 := 54

/-- The bank of `NatPowW`. -/
theorem h33 : 33 ≤ 55 := by norm_num
/-- The bank of `ListNormSqW`. -/
theorem h36 : 36 ≤ 55 := by norm_num

/-- A register outside the bank of `NatPowW`. -/
theorem nb33 (j : Fin 55) (hj : 36 ≤ j.val := by decide) : ∀ i, natBank h33 i ≠ j :=
  fun i => natBank_ne h33 (by omega) i
/-- A register outside the bank of `ListNormSqW`. -/
theorem nb36 (j : Fin 55) (hj : 36 ≤ j.val := by decide) : ∀ i, natBank h36 i ≠ j :=
  fun i => natBank_ne h36 (by omega) i

/-- A register at or above `36` is not one of the bank registers below `36`. -/
theorem ne_low {q i : Fin 55} (hq : 36 ≤ q.val) (hi : i.val < 36) : q ≠ i := by
  intro h
  rw [h] at hq
  omega

/-- The value `F^m |b_j|^{2n}` of row `j`: the squared length of the row (`ListNormSqW`), its
power (`NatPowW`) and the product with `F^m` (`NatMul`). -/
def valPart : Code .standard 55 := ram[
  rv ← jj * m1; rv ← rv + pb; rv ← rv + one;
  ⟪ListNormSqW.call h36 rv m1 beta frontier ps⟫;
  ⟪NatPowW.call h33 ps nn beta frontier psn⟫;
  mPa ← fm; mPb ← psn; mBeta ← beta; mFrontier ← frontier;
  ⟪NatMul.program.rename (natBank (by norm_num))⟫;
  px ← mRes; frontier ← mFrontier ]

/-- Row `j`: its value, compared with `Q`; on success `tt := j + 1` and `ok0 := ok0 + [j = 0]`. -/
def body : Code .standard 55 := ram[
  ⟪valPart⟫;
  cPa ← px; cPb ← pq;
  ⟪NatCmp.program.rename (natBank (by norm_num))⟫;
  ord ← cOrd;
  if ord < one then [ tt ← jj + one; z ← one - jj; ok0 ← ok0 + z ] else [ z ← z ];
  jj ← jj + one ]

/-- **The tests (2.15) and (2.17)**: `F^m`, then one comparison per row. -/
def program : Code .standard 55 := ram[
  one ← #1;
  ⟪NatPowW.call h33 pf mm beta frontier fm⟫;
  m1 ← mm + one; ok0 ← #0; tt ← #0; jj ← #0;
  while jj < m1 do [ ⟪body⟫ ] ]

/-- The bit bound `2 K_b + m + 1` of the squared lengths of the rows. -/
def sqBits (m Kb : ℕ) : ℕ := 2 * Kb + (m + 1)

/-- The instruction bound of the value of a row, for `F^m` with at most `dF` digits. -/
def valTime (m n Kb dF : ℕ) : ℕ :=
  ListNormSqW.time (m + 1) Kb + NatPowW.time n (sqBits m Kb) +
    NatMul.time dF (sqBits m Kb * n + 1) + 21

/-- The cells allocated by the value of a row, for `F^m` with at most `dF` digits. -/
def valAlloc (m n Kb dF : ℕ) : ℕ :=
  ListNormSqW.alloc (m + 1) Kb + NatPowW.alloc n (sqBits m Kb) +
    NatMul.alloc dF (sqBits m Kb * n + 1)

/-- The instruction bound of one row. -/
def stepTime (m n Kb KF KQ : ℕ) : ℕ :=
  valTime m n Kb (KF * m + 1) + NatCmp.time (KF * m + 1 + (sqBits m Kb * n + 1)) KQ + 10

/-- The cells allocated by one row. -/
def stepAlloc (m n Kb KF : ℕ) : ℕ := valAlloc m n Kb (KF * m + 1)

/-- The instruction bound of the tests. -/
def time (m n Kb KF KQ : ℕ) : ℕ := NatPowW.time m KF + (m + 1) * (stepTime m n Kb KF KQ + 2) + 20

/-- The cells allocated by the tests (the summand `m + 2` bounds the words written). -/
def alloc (m n Kb KF : ℕ) : ℕ := m + 2 + NatPowW.alloc m KF + (m + 1) * stepAlloc m n Kb KF

/-- **The value of a row.** For the table of `b` at `PB`, the block of `V` (with at most `dF`
digits) at the address in `fm`, both below the frontier `F₀`, and the row `j ≤ m` in `jj`,
`valPart` writes the block of `V |b_j|^{2n}` at or above `F₀` and leaves its address in `px`, within
`valTime m n Kb dF` instructions and `valAlloc m n Kb dF` cells. Memory below `F₀` and the
registers `≥ 36` other than `rv`, `ps`, `psn`, `px` and `frontier` are unchanged. -/
theorem valPart_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 55) {m n Kb dF F₀ PB FM V j : ℕ}
    {b : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ} (hj : j < m + 1)
    (hjj : x.regs jj = j) (hm1 : x.regs m1 = m + 1) (hpb : x.regs pb = PB)
    (hone : x.regs one = 1) (hnn : x.regs nn = n) (hbeta : x.regs beta = radix w)
    (hfr : x.regs frontier = F₀) (hfm : x.regs fm = FM)
    (hb : IntMatTableAt w x.mem PB b F₀) (hKb : ∀ i k, (b i k).natAbs < 2 ^ Kb)
    (hV : NatAt w x.mem FM V F₀) (hVd : digitLen w V ≤ dF)
    (hfit : Fits w (F₀ + valAlloc m n Kb dF)) :
    ∃ y, ExecWithin w valPart x y (valTime m n Kb dF) ∧
      F₀ ≤ y.regs px ∧
      NatAt w y.mem (y.regs px) (V * listNormSq (List.ofFn (b ⟨j, hj⟩)) ^ n) (y.regs frontier) ∧
      y.regs frontier ≤ F₀ + valAlloc m n Kb dF ∧ (∀ a < F₀, y.mem a = x.mem a) ∧
      ∀ q : Fin 55, 36 ≤ q.val → q ≠ rv → q ≠ ps → q ≠ psn → q ≠ px → q ≠ frontier →
        y.regs q = x.regs q := by
  have hrow := rowView hb hj
  have hbd := rowBound hKb ⟨j, hj⟩
  have hlen : (List.ofFn (b ⟨j, hj⟩)).length = m + 1 := List.length_ofFn
  obtain ⟨hsz, -, -, -⟩ := LatBasisW.intMatTableAt_cells.1 hb
  have hjm : (j + 1) * (m + 1) ≤ (m + 1) * (m + 1) := Nat.mul_le_mul_right _ hj
  have hjm' : (j + 1) * (m + 1) = j * (m + 1) + (m + 1) := Nat.succ_mul j (m + 1)
  have hf₁ : Fits w (j * (m + 1)) := hfit.of_le (by omega)
  have hf₂ : Fits w (j * (m + 1) + PB) := hfit.of_le (by omega)
  have hf₃ : Fits w (j * (m + 1) + PB + 1) := hfit.of_le (by omega)
  obtain ⟨S, hS⟩ : ∃ S, listNormSq (List.ofFn (b ⟨j, hj⟩)) = S := ⟨_, rfl⟩
  have hSlt : S < 2 ^ sqBits m Kb := by
    have := ListNormSqW.listNormSq_lt hbd
    rw [hlen, hS] at this
    exact this
  have hdS : digitLen w (S ^ n) ≤ sqBits m Kb * n + 1 :=
    NatPowW.digitLen_le_of_lt hw (NatPowW.pow_lt hSlt n)
  have hTl : ListNormSqW.time (List.ofFn (b ⟨j, hj⟩)).length Kb = ListNormSqW.time (m + 1) Kb := by
    rw [hlen]
  have hAl : ListNormSqW.alloc (List.ofFn (b ⟨j, hj⟩)).length Kb =
      ListNormSqW.alloc (m + 1) Kb := by rw [hlen]
  have hTm := NatPowW.natMul_time_mono hVd hdS
  have hAm : NatMul.alloc (digitLen w V) (digitLen w (S ^ n)) ≤
      NatMul.alloc dF (sqBits m Kb * n + 1) := by unfold NatMul.alloc; omega
  unfold valPart valTime
  wram_exec [hjj, hm1, hpb, hone]
  -- the squared length of the row
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  wram_call (ListNormSqW.call_exec h36 (nb36 m1) (nb36 beta) (nb36 frontier) (nb36 ps)
    (by decide) hw x₁ (l := List.ofFn (b ⟨j, hj⟩)) (f := F₀) (K := Kb)
    (by subst hx₁; wram_simp [hbeta]) (by subst hx₁; wram_simp [hfr])
    (by rw [em₁]; subst hx₁; wram_simp; exact hrow) (by subst hx₁; wram_simp [hm1, hlen]) hbd
    (hfit.of_le (by rw [hAl]; unfold valAlloc; omega)))
    with y₁ ⟨hlo₁, hS₁, hflo₁, hhi₁, hm₁, hr₁⟩
  obtain ⟨F₁, hF₁⟩ : ∃ F', y₁.regs frontier = F' := ⟨_, rfl⟩
  rw [hF₁] at hS₁ hflo₁ hhi₁
  rw [hS] at hS₁
  have k₁ (q : Fin 55) (hq : 36 ≤ q.val := by decide) (b₁ : q ≠ ps := by decide)
      (b₂ : q ≠ frontier := by decide) : y₁.regs q = x₁.regs q := hr₁ q (nb36 q hq) b₁ b₂
  -- its power
  wram_exec
  wram_call (NatPowW.call_exec h33 (nb33 nn) (nb33 beta) (nb33 frontier) (nb33 psn) (by decide)
    hw y₁ (A := S) (f := F₁) (e := n) (K := sqBits m Kb)
    (by rw [k₁ beta]; subst hx₁; wram_simp [hbeta]) hF₁ hS₁
    (by rw [k₁ nn]; subst hx₁; wram_simp [hnn]) hSlt
    (hfit.of_le (by rw [hAl] at hhi₁; unfold valAlloc; omega)))
    with y₂ ⟨hlo₂, hP₂, hflo₂, hhi₂, hm₂, hr₂⟩
  obtain ⟨F₂, hF₂⟩ : ∃ F', y₂.regs frontier = F' := ⟨_, rfl⟩
  rw [hF₂] at hP₂ hflo₂ hhi₂
  obtain ⟨P2, hP2⟩ : ∃ p, y₂.regs psn = p := ⟨_, rfl⟩
  rw [hP2] at hlo₂ hP₂
  have k₂ (q : Fin 55) (hq : 36 ≤ q.val := by decide) (b₁ : q ≠ psn := by decide)
      (b₂ : q ≠ frontier := by decide) (b₃ : q ≠ ps := by decide) : y₂.regs q = x₁.regs q := by
    rw [hr₂ q (nb33 q hq) b₁ b₂, k₁ q hq b₃ b₂]
  have hVy : NatAt w y₂.mem FM V F₂ := by
    refine (hV.mono_mem fun a ha => ?_).mono (by omega)
    rw [hm₂ a (by omega), hm₁ a ha, em₁]
  have hfm₂ : y₂.regs fm = FM := by rw [k₂ fm]; subst hx₁; wram_simp [hfm]
  have hbeta₂ : y₂.regs beta = radix w := by rw [k₂ beta]; subst hx₁; wram_simp [hbeta]
  wram_exec [hfm₂, hP2, hbeta₂, hF₂]
  -- the product with `V`
  refine WP.name fun x₃ hx₃ => ?_
  have em₃ : x₃.mem = y₂.mem := by subst hx₃; rfl
  wram_call (NatMul.exec hw (x₃.comap (natBank (k := 25) (n := 55) (by norm_num)))
    (A := V) (B := S ^ n) (f := F₂)
    (by show x₃.regs mBeta = radix w; subst hx₃; wram_simp)
    (by show x₃.regs mFrontier = F₂; subst hx₃; wram_simp)
    (by show Holds w x₃.mem (x₃.regs mPa) _; rw [em₃]; subst hx₃; wram_simp; exact hVy.1)
    (by show blockEnd w (x₃.regs mPa) _ ≤ F₂; subst hx₃; wram_simp; exact hVy.2)
    (by show Holds w x₃.mem (x₃.regs mPb) _; rw [em₃]; subst hx₃; wram_simp; exact hP₂.1)
    (by show blockEnd w (x₃.regs mPb) _ ≤ F₂; subst hx₃; wram_simp; exact hP₂.2)
    (hfit.of_le (by rw [hAl] at hhi₁; unfold valAlloc; omega)))
    renamed (natBank_injective _) with y₃ ⟨⟨hres₃, hH₃, hlo₃, hhi₃, hmem₃, -, -, -⟩, hout₃⟩
  replace hres₃ : y₃.regs mRes = F₂ := hres₃
  obtain ⟨F₃, hF₃⟩ : ∃ F', y₃.regs mFrontier = F' := ⟨_, rfl⟩
  replace hH₃ : Holds w y₃.mem F₂ (V * S ^ n) := hH₃
  replace hlo₃ : blockEnd w F₂ (V * S ^ n) ≤ F₃ := hF₃ ▸ hlo₃
  replace hhi₃ : F₃ ≤ F₂ + NatMul.alloc (digitLen w V) (digitLen w (S ^ n)) := hF₃ ▸ hhi₃
  have hm₃ : ∀ a < F₂, y₃.mem a = y₂.mem a := fun a ha => by rw [hmem₃ a ha, em₃]
  have k₃ (q : Fin 55) (hq : 36 ≤ q.val := by decide) : y₃.regs q = y₂.regs q := by
    have c₁ : q ≠ mPa := ne_low hq (by decide)
    have c₂ : q ≠ mPb := ne_low hq (by decide)
    have c₃ : q ≠ mBeta := ne_low hq (by decide)
    have c₄ : q ≠ mFrontier := ne_low hq (by decide)
    rw [hout₃ q (natBank_ne _ (by omega))]
    subst hx₃
    wram_simp
  have hF₂₃ : F₂ < F₃ := by have := hlo₃; unfold blockEnd at this; omega
  wram_exec [hres₃, hF₃]
  rw [hAl] at hhi₁
  refine ⟨by wram_simp; omega, by wram_simp; rw [hS]; exact ⟨hH₃, hlo₃⟩,
    by wram_simp; unfold valAlloc; omega, fun a ha => ?_, fun q hq b₁ b₂ b₃ b₄ b₅ => ?_⟩
  · wram_simp
    rw [hm₃ a (by omega), hm₂ a (by omega), hm₁ a ha, em₁]
  · wram_simp
    rw [k₃ q hq, k₂ q hq b₃ b₅ b₂]
    subst hx₁
    wram_simp

/-- The answer `ok0` after `i` rows: `[0 < i ∧ test217 … 0]`. -/
def okVal (F m n Q : ℕ) (b : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ) (i : ℕ) : ℕ :=
  if 0 < i ∧ test217 F m n Q b 0 = true then 1 else 0

/-- The loop invariant after `i` rows. -/
def Inv (w F m n Q PB PF PQ FM G E : ℕ) (b : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ)
    (M₀ : ℕ → ℕ) (f i : ℕ) (y : Data 55) : Prop :=
  y.regs pb = PB ∧ y.regs pf = PF ∧ y.regs pq = PQ ∧ y.regs mm = m ∧ y.regs nn = n ∧
    y.regs beta = radix w ∧ y.regs one = 1 ∧ y.regs m1 = m + 1 ∧ y.regs fm = FM ∧
    y.regs tt = lastIdx (test217 F m n Q b) i ∧ y.regs ok0 = okVal F m n Q b i ∧
    NatAt w y.mem FM (F ^ m) (y.regs frontier) ∧ G ≤ y.regs frontier ∧
    y.regs frontier ≤ G + i * E ∧ (∀ a < f, y.mem a = M₀ a)

/-- **One row** keeps the invariant. -/
theorem body_step {w : ℕ} (hw : 2 ≤ w) {F m n Q PB PF PQ FM G f Kb KF KQ : ℕ}
    {b : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ} {M₀ : ℕ → ℕ}
    (hb : IntMatTableAt w M₀ PB b f) (hKb : ∀ i k, (b i k).natAbs < 2 ^ Kb)
    (hKF : F < 2 ^ KF) (hQ : NatAt w M₀ PQ Q f) (hKQ : Q < 2 ^ KQ) (hfG : f ≤ G)
    (hfit : Fits w (G + (m + 1) * stepAlloc m n Kb KF)) (hm : Fits w (m + 1)) (y : Data 55)
    (hy : Inv w F m n Q PB PF PQ FM G (stepAlloc m n Kb KF) b M₀ f (y.regs jj) y)
    (hn : y.regs jj < m + 1) :
    ∃ z, ExecWithin w body y z (stepTime m n Kb KF KQ) ∧
      Inv w F m n Q PB PF PQ FM G (stepAlloc m n Kb KF) b M₀ f (y.regs jj + 1) z ∧
      z.regs jj = y.regs jj + 1 := by
  obtain ⟨hpb, hpf, hpq, hmm, hnn, hbeta, hone, hm1, hfm, htt, hok, hFM, hG, hGn, hM⟩ := hy
  obtain ⟨i, hiv⟩ : ∃ i, y.regs jj = i := ⟨_, rfl⟩
  rw [hiv] at hn htt hok hGn ⊢
  obtain ⟨F₀, hF₀⟩ : ∃ F', y.regs frontier = F' := ⟨_, rfl⟩
  rw [hF₀] at hFM hG hGn
  obtain ⟨E, hE⟩ : ∃ E, stepAlloc m n Kb KF = E := ⟨_, rfl⟩
  rw [hE] at hGn hfit ⊢
  have hEv : E = valAlloc m n Kb (KF * m + 1) := by rw [← hE]; rfl
  have hiE : (i + 1) * E ≤ (m + 1) * E := Nat.mul_le_mul_right _ hn
  have hsE : (i + 1) * E = i * E + E := Nat.succ_mul i E
  have hdF : digitLen w (F ^ m) ≤ KF * m + 1 := NatPowW.digitLen_le_of_lt hw (NatPowW.pow_lt hKF m)
  have hi1 : Fits w (i + 1) := hm.of_le (by omega)
  have h1 : Fits w 1 := hm.of_le (by omega)
  have hby : IntMatTableAt w y.mem PB b F₀ := (hb.mono_mem hM).mono (by omega)
  unfold body stepTime
  wram_exec
  wram_call (valPart_exec hw y (m := m) (n := n) (Kb := Kb) (dF := KF * m + 1) (F₀ := F₀)
    (PB := PB) (FM := FM) (V := F ^ m) (j := i) (b := b) hn hiv hm1 hpb hone hnn hbeta hF₀ hfm
    hby hKb hFM hdF (hfit.of_le (by omega)))
    with y₁ ⟨hlo₁, hX₁, hhi₁, hm₁, hr₁⟩
  obtain ⟨F₁, hF₁⟩ : ∃ F', y₁.regs frontier = F' := ⟨_, rfl⟩
  rw [hF₁] at hX₁ hhi₁
  obtain ⟨PX, hPX⟩ : ∃ p, y₁.regs px = p := ⟨_, rfl⟩
  rw [hPX] at hlo₁ hX₁
  have hPXF : PX < F₁ := hX₁.lt
  obtain ⟨X, hXv⟩ : ∃ X, F ^ m * listNormSq (List.ofFn (b ⟨i, hn⟩)) ^ n = X := ⟨_, rfl⟩
  rw [hXv] at hX₁
  have k₁ (q : Fin 55) (hq : 36 ≤ q.val := by decide) (b₁ : q ≠ rv := by decide)
      (b₂ : q ≠ ps := by decide) (b₃ : q ≠ psn := by decide) (b₄ : q ≠ px := by decide)
      (b₅ : q ≠ frontier := by decide) : y₁.regs q = y.regs q := hr₁ q hq b₁ b₂ b₃ b₄ b₅
  have hQy : NatAt w y₁.mem PQ Q F₁ := by
    refine (hQ.mono_mem fun a ha => ?_).mono (by have := hX₁.lt; omega)
    rw [hm₁ a (by omega), hM a ha]
  -- sizes of the comparison
  have hdX : digitLen w X ≤ KF * m + 1 + (sqBits m Kb * n + 1) := by
    have hS := ListNormSqW.listNormSq_lt (rowBound hKb ⟨i, hn⟩)
    rw [List.length_ofFn] at hS
    have hdS := NatPowW.digitLen_le_of_lt hw (NatPowW.pow_lt hS n)
    have := NatMul.digitLen_mul_le hw (F ^ m) (listNormSq (List.ofFn (b ⟨i, hn⟩)) ^ n)
    rw [hXv] at this
    unfold sqBits
    omega
  have hdQ : digitLen w Q ≤ KQ := NatPowW.digitLen_le_of_lt hw hKQ
  have hTc : NatCmp.time (digitLen w X) (digitLen w Q) ≤
      NatCmp.time (KF * m + 1 + (sqBits m Kb * n + 1)) KQ := by
    unfold NatCmp.time; omega
  have hfX : Fits w (blockEnd w PX X) := hfit.of_le (by have := hX₁.2; omega)
  have hfQ : Fits w (blockEnd w PQ Q) := hfit.of_le (by have := hQy.2; omega)
  wram_exec [hPX, k₁ pq, hpq]
  refine WP.name fun y₂ hy₂ => ?_
  have em₂ : y₂.mem = y₁.mem := by subst hy₂; rfl
  wram_call (NatCmp.exec hw (y₂.comap (natBank (k := 12) (n := 55) (by norm_num)))
    (A := X) (B := Q)
    (by show Holds w y₂.mem (y₂.regs cPa) X; rw [em₂]; subst hy₂; wram_simp; exact hX₁.1)
    (by show Holds w y₂.mem (y₂.regs cPb) Q; rw [em₂]; subst hy₂; wram_simp; exact hQy.1)
    (by show Fits w (blockEnd w (y₂.regs cPa) X); subst hy₂; wram_simp; exact hfX)
    (by show Fits w (blockEnd w (y₂.regs cPb) Q); subst hy₂; wram_simp; exact hfQ))
    renamed (natBank_injective _) with y₃ ⟨⟨hord₃, hmem₃, -, -, -, -⟩, hout₃⟩
  replace hord₃ : y₃.regs cOrd = (if X < Q then 0 else if X = Q then 1 else 2) := hord₃
  have k₃ (q : Fin 55) (hq : 36 ≤ q.val := by decide) : y₃.regs q = y₁.regs q := by
    have c₁ : q ≠ cPa := ne_low hq (by decide)
    have c₂ : q ≠ cPb := ne_low hq (by decide)
    rw [hout₃ q (natBank_ne _ (by omega))]
    subst hy₂
    wram_simp
  have hm₃ : y₃.mem = y₁.mem := by rw [hmem₃, em₂]
  have kall (q : Fin 55) (hq : 36 ≤ q.val := by decide) (b₁ : q ≠ rv := by decide)
      (b₂ : q ≠ ps := by decide) (b₃ : q ≠ psn := by decide) (b₄ : q ≠ px := by decide)
      (b₅ : q ≠ frontier := by decide) : y₃.regs q = y.regs q := by
    rw [k₃ q hq, k₁ q hq b₁ b₂ b₃ b₄ b₅]
  have hjj₃ : y₃.regs jj = i := by rw [kall jj, hiv]
  have hone₃ : y₃.regs one = 1 := by rw [kall one, hone]
  have htt₃ : y₃.regs tt = lastIdx (test217 F m n Q b) i := by rw [kall tt, htt]
  have hok₃ : y₃.regs ok0 = okVal F m n Q b i := by rw [kall ok0, hok]
  have hfr₃ : y₃.regs frontier = F₁ := by rw [k₃ frontier, hF₁]
  have hFM₃ : NatAt w y₃.mem FM (F ^ m) F₁ := by
    rw [hm₃]
    refine (hFM.mono_mem fun a ha => ?_).mono (by omega)
    rw [hm₁ a ha]
  have hM₃ : ∀ a < f, y₃.mem a = M₀ a := fun a ha => by rw [hm₃, hm₁ a (by omega), hM a ha]
  have htest : test217 F m n Q b i = decide (X < Q) := by rw [test217_eq hn, hXv]
  by_cases hXQ : X < Q
  · -- success: `tt := i + 1`, `ok0 := ok0 + [i = 0]`
    rw [ite_eq_left hXQ] at hord₃
    have hP : test217 F m n Q b i = true := by rw [htest]; exact decide_eq_true hXQ
    have hok' : okVal F m n Q b i + (1 - i) = okVal F m n Q b (i + 1) := by
      unfold okVal
      by_cases h0 : test217 F m n Q b 0 = true
      · rw [ite_eq_left (show 0 < i + 1 ∧ test217 F m n Q b 0 = true from ⟨by omega, h0⟩)]
        rcases Nat.eq_zero_or_pos i with rfl | hi0
        · rw [ite_eq_right (show ¬(0 < 0 ∧ test217 F m n Q b 0 = true) from
            fun h => absurd h.1 (lt_irrefl 0))]
        · rw [ite_eq_left (show 0 < i ∧ test217 F m n Q b 0 = true from ⟨hi0, h0⟩)]
          omega
      · have hi0 : 0 < i := by
          rcases Nat.eq_zero_or_pos i with rfl | hi0
          · exact absurd hP h0
          · exact hi0
        rw [ite_eq_right (show ¬(0 < i ∧ test217 F m n Q b 0 = true) from fun h => h0 h.2),
          ite_eq_right (show ¬(0 < i + 1 ∧ test217 F m n Q b 0 = true) from fun h => h0 h.2)]
        omega
    have hok1 : okVal F m n Q b i ≤ 1 := by unfold okVal; split_ifs <;> omega
    have hfo : Fits w (okVal F m n Q b i + (1 - i)) := h1.of_le (by
      rw [hok']; unfold okVal; split_ifs <;> omega)
    wram_exec [hord₃, hone₃, hjj₃, hok₃]
    refine ⟨?_, by wram_simp⟩
    unfold Inv
    wram_simp [kall pb, kall pf, kall pq, kall mm, kall nn, kall beta, kall one, kall m1, kall fm,
      hpb, hpf, hpq, hmm, hnn, hbeta, hone, hm1, hfm, hfr₃, hok']
    refine ⟨by rw [lastIdx_succ, ite_eq_left hP], hFM₃, by omega, by omega, hM₃⟩
  · -- failure: nothing changes but the row index
    obtain ⟨o, hov⟩ : ∃ o, y₃.regs ord = o := ⟨_, rfl⟩
    have hP : test217 F m n Q b i = false := by rw [htest]; exact decide_eq_false hXQ
    have hok' : okVal F m n Q b i = okVal F m n Q b (i + 1) := by
      unfold okVal
      by_cases h0 : test217 F m n Q b 0 = true
      · have hi0 : 0 < i := by
          rcases Nat.eq_zero_or_pos i with rfl | hi0
          · exact absurd (hP.symm.trans h0) (by simp)
          · exact hi0
        rw [ite_eq_left (show 0 < i ∧ test217 F m n Q b 0 = true from ⟨hi0, h0⟩),
          ite_eq_left (show 0 < i + 1 ∧ test217 F m n Q b 0 = true from ⟨by omega, h0⟩)]
      · rw [ite_eq_right (show ¬(0 < i ∧ test217 F m n Q b 0 = true) from fun h => h0 h.2),
          ite_eq_right (show ¬(0 < i + 1 ∧ test217 F m n Q b 0 = true) from fun h => h0 h.2)]
    have hord' : 1 ≤ y₃.regs cOrd := by rw [hord₃, ite_eq_right hXQ]; split_ifs <;> omega
    wram_exec [hone₃, hjj₃]
    refine ⟨?_, by wram_simp⟩
    unfold Inv
    wram_simp [kall pb, kall pf, kall pq, kall mm, kall nn, kall beta, kall one, kall m1, kall fm,
      hpb, hpf, hpq, hmm, hnn, hbeta, hone, hm1, hfm, hfr₃, htt₃, hok₃]
    refine ⟨by rw [lastIdx_succ, ite_eq_right (by rw [hP]; simp)], hok', hFM₃, by omega, by omega,
      hM₃⟩

/-- **The tests (2.15) and (2.17) on the word RAM.** For the integer table of
`b : Fin (m + 1) → Fin (m + 1) → ℤ` at `pb` with entries below `2 ^ Kb` in absolute value, the
blocks of `F < 2 ^ KF` at `pf` and `Q < 2 ^ KQ` at `pq`, all below the frontier `f`, words `m` in
`mm` and `n` in `nn`, and the radix in `beta`, the program sets `ok0` to `[test217 F m n Q b 0]`
and `tt` to `lastIdx (test217 F m n Q b) (m + 1)`, and advances the frontier to at most
`f + alloc m n Kb KF`, within `time m n Kb KF KQ` instructions. Memory below `f`, the radix and
the input registers are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 55) {m n F Q f Kb KF KQ : ℕ}
    {b : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ}
    (hbeta : x.regs beta = radix w) (hf : x.regs frontier = f)
    (hb : IntMatTableAt w x.mem (x.regs pb) b f) (hKb : ∀ i j, (b i j).natAbs < 2 ^ Kb)
    (hF : NatAt w x.mem (x.regs pf) F f) (hKF : F < 2 ^ KF)
    (hQ : NatAt w x.mem (x.regs pq) Q f) (hKQ : Q < 2 ^ KQ)
    (hmm : x.regs mm = m) (hnn : x.regs nn = n) (hfit : Fits w (f + alloc m n Kb KF)) :
    ∃ y, ExecWithin w program x y (time m n Kb KF KQ) ∧
      y.regs ok0 = (if test217 F m n Q b 0 then 1 else 0) ∧
      y.regs tt = lastIdx (test217 F m n Q b) (m + 1) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc m n Kb KF ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      y.regs beta = radix w ∧ y.regs pb = x.regs pb ∧ y.regs pf = x.regs pf ∧
      y.regs pq = x.regs pq ∧ y.regs mm = m ∧ y.regs nn = n := by
  obtain ⟨PB, hPB⟩ : ∃ p, x.regs pb = p := ⟨_, rfl⟩
  obtain ⟨PF, hPF⟩ : ∃ p, x.regs pf = p := ⟨_, rfl⟩
  obtain ⟨PQ, hPQ⟩ : ∃ p, x.regs pq = p := ⟨_, rfl⟩
  rw [hPB] at hb ⊢
  rw [hPF] at hF ⊢
  rw [hPQ] at hQ ⊢
  have h1 : Fits w 1 := fits_one (by omega)
  have hfm : Fits w (m + 1) := hfit.of_le (by unfold alloc; omega)
  unfold program
  wram_exec
  -- `F ^ m`
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  wram_call (NatPowW.call_exec h33 (nb33 mm) (nb33 beta) (nb33 frontier) (nb33 fm) (by decide)
    hw x₁ (A := F) (f := f) (e := m) (K := KF) (by subst hx₁; wram_simp [hbeta])
    (by subst hx₁; wram_simp [hf]) (by rw [em₁]; subst hx₁; wram_simp [hPF]; exact hF)
    (by subst hx₁; wram_simp [hmm]) hKF (hfit.of_le (by unfold alloc; omega)))
    with y₁ ⟨hlo₁, hFM₁, hflo₁, hhi₁, hm₁, hr₁⟩
  obtain ⟨G, hG⟩ : ∃ F', y₁.regs frontier = F' := ⟨_, rfl⟩
  rw [hG] at hFM₁ hflo₁ hhi₁
  obtain ⟨FM, hFMe⟩ : ∃ p, y₁.regs fm = p := ⟨_, rfl⟩
  rw [hFMe] at hlo₁ hFM₁
  have k₁ (q : Fin 55) (hq : 36 ≤ q.val := by decide) (b₁ : q ≠ fm := by decide)
      (b₂ : q ≠ frontier := by decide) (b₃ : q ≠ one := by decide) : y₁.regs q = x.regs q := by
    rw [hr₁ q (nb33 q hq) b₁ b₂]
    subst hx₁
    wram_simp
  have hone₁ : y₁.regs one = 1 := by
    rw [hr₁ one (nb33 one) (by decide) (by decide)]; subst hx₁; wram_simp
  have hmm₁ : y₁.regs mm = m := by rw [k₁ mm, hmm]
  wram_exec [hmm₁, hone₁]
  refine WP.name fun x₂ hx₂ => ?_
  have hj₂ : x₂.regs jj = 0 := by subst hx₂; wram_simp
  have hI : Inv w F m n Q PB PF PQ FM G (stepAlloc m n Kb KF) b x.mem f (x₂.regs jj) x₂ := by
    rw [hj₂]
    subst hx₂
    unfold Inv
    wram_simp [k₁ pb, k₁ pf, k₁ pq, k₁ nn, k₁ beta, hPB, hPF, hPQ, hnn, hbeta, hmm₁, hone₁, hFMe,
      hG]
    refine ⟨by rfl, by unfold okVal; simp, hFM₁, le_rfl, by omega,
      fun a ha => by rw [hm₁ a ha, em₁]⟩
  obtain ⟨y, hy, hyI, -⟩ := ExecWithin.loop_count (index := jj) (limit := m1) (N := m + 1)
    (T := stepTime m n Kb KF KQ) (body := body)
    (fun i y => Inv w F m n Q PB PF PQ FM G (stepAlloc m n Kb KF) b x.mem f i y)
    (fun y hy => hy.2.2.2.2.2.2.2.1)
    (fun y hy hn => body_step hw hb hKb hKF hQ hKQ hflo₁ (hfit.of_le (by unfold alloc; omega))
      hfm y hy hn) (by omega) hI
  rw [hj₂, Nat.sub_zero] at hy
  refine WP.of_execWithin hy ?_
  obtain ⟨hpb', hpf', hpq', hmm', hnn', hbeta', -, -, -, htt', hok', -, hG', hGn', hM'⟩ := hyI
  have hok'' : okVal F m n Q b (m + 1) = (if test217 F m n Q b 0 then 1 else 0) := by
    unfold okVal
    by_cases h0 : test217 F m n Q b 0 = true
    · rw [ite_eq_left ⟨by omega, h0⟩, ite_eq_left h0]
    · rw [ite_eq_right (fun h => h0 h.2), ite_eq_right h0]
  refine ⟨by unfold time; omega, by rw [hok', hok''], htt', by omega, by unfold alloc; omega, hM',
    hbeta', hpb', hpf', hpq', hmm', hnn'⟩

/-- `Test217W.exec` on renamed registers. -/
theorem exec_rename {r w : ℕ} (g : Fin 55 → Fin r) (hg : g.Injective) (hw : 2 ≤ w) (x : Data r)
    {m n F Q f Kb KF KQ : ℕ} {b : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ}
    (hbeta : x.regs (g beta) = radix w) (hf : x.regs (g frontier) = f)
    (hb : IntMatTableAt w x.mem (x.regs (g pb)) b f) (hKb : ∀ i j, (b i j).natAbs < 2 ^ Kb)
    (hF : NatAt w x.mem (x.regs (g pf)) F f) (hKF : F < 2 ^ KF)
    (hQ : NatAt w x.mem (x.regs (g pq)) Q f) (hKQ : Q < 2 ^ KQ)
    (hmm : x.regs (g mm) = m) (hnn : x.regs (g nn) = n) (hfit : Fits w (f + alloc m n Kb KF)) :
    ∃ y, ExecWithin w (program.rename g) x y (time m n Kb KF KQ) ∧
      y.regs (g ok0) = (if test217 F m n Q b 0 then 1 else 0) ∧
      y.regs (g tt) = lastIdx (test217 F m n Q b) (m + 1) ∧
      f ≤ y.regs (g frontier) ∧ y.regs (g frontier) ≤ f + alloc m n Kb KF ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      y.regs (g beta) = radix w ∧ y.regs (g pb) = x.regs (g pb) ∧
      y.regs (g pf) = x.regs (g pf) ∧ y.regs (g pq) = x.regs (g pq) ∧ y.regs (g mm) = m ∧
      y.regs (g nn) = n ∧ ∀ j, (∀ i, g i ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hbeta hf hb hKb hF hKF hQ hKQ hmm hnn hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, hframe⟩

/-- Call `Test217W.program` in the bank `0, …, 54` of a file of `k ≥ 55` registers: copy the
arguments from `rpb, rpf, rpq, rmm, rnn, rbeta, rfr`, run, copy the answers to `rok0` and `rtt`
and the new frontier to `rfr`. -/
def call {k : ℕ} (h : 55 ≤ k) (rpb rpf rpq rmm rnn rbeta rfr rok0 rtt : Fin k) :
    Code .standard k :=
  let g := natBank h
  let bpb := g pb; let bpf := g pf; let bpq := g pq; let bmm := g mm; let bnn := g nn
  let bbeta := g beta; let bfr := g frontier; let bok0 := g ok0; let btt := g tt
  ram[ bpb ← rpb; bpf ← rpf; bpq ← rpq; bmm ← rmm; bnn ← rnn; bbeta ← rbeta; bfr ← rfr;
    ⟪program.rename g⟫; rok0 ← bok0; rtt ← btt; rfr ← bfr ]

/-- **Calling the tests (2.15) and (2.17).** `Test217W.exec` through `call`, for caller registers
outside the bank: `[test217 F m n Q b 0]` in `rok0`, `lastIdx (test217 F m n Q b) (m + 1)` in
`rtt` and the new frontier in `rfr`; every register outside the bank other than `rok0`, `rtt` and
`rfr` is unchanged. -/
theorem call_exec {k w : ℕ} (h : 55 ≤ k) {rpb rpf rpq rmm rnn rbeta rfr rok0 rtt : Fin k}
    (hrpf : ∀ i, natBank h i ≠ rpf) (hrpq : ∀ i, natBank h i ≠ rpq)
    (hrmm : ∀ i, natBank h i ≠ rmm) (hrnn : ∀ i, natBank h i ≠ rnn)
    (hrbeta : ∀ i, natBank h i ≠ rbeta) (hrfr : ∀ i, natBank h i ≠ rfr)
    (hrok0 : ∀ i, natBank h i ≠ rok0) (hrtt : ∀ i, natBank h i ≠ rtt) (h12 : rok0 ≠ rtt)
    (h13 : rok0 ≠ rfr) (h23 : rtt ≠ rfr) (hw : 2 ≤ w) (x : Data k) {m n F Q f Kb KF KQ : ℕ}
    {b : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ} (hbeta : x.regs rbeta = radix w)
    (hfr : x.regs rfr = f) (hb : IntMatTableAt w x.mem (x.regs rpb) b f)
    (hKb : ∀ i j, (b i j).natAbs < 2 ^ Kb) (hF : NatAt w x.mem (x.regs rpf) F f)
    (hKF : F < 2 ^ KF) (hQ : NatAt w x.mem (x.regs rpq) Q f) (hKQ : Q < 2 ^ KQ)
    (hmm : x.regs rmm = m) (hnn : x.regs rnn = n) (hfit : Fits w (f + alloc m n Kb KF)) :
    ∃ y, ExecWithin w (call h rpb rpf rpq rmm rnn rbeta rfr rok0 rtt) x y
        (time m n Kb KF KQ + 10) ∧
      y.regs rok0 = (if test217 F m n Q b 0 then 1 else 0) ∧
      y.regs rtt = lastIdx (test217 F m n Q b) (m + 1) ∧
      f ≤ y.regs rfr ∧ y.regs rfr ≤ f + alloc m n Kb KF ∧ (∀ a < f, y.mem a = x.mem a) ∧
      ∀ j, (∀ i, natBank h i ≠ j) → j ≠ rok0 → j ≠ rtt → j ≠ rfr → y.regs j = x.regs j := by
  unfold call
  dsimp only
  wram_exec
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have e₁ : x₁.regs (natBank h beta) = radix w := by subst hx₁; wram_simp [hbeta]
  have e₂ : x₁.regs (natBank h frontier) = f := by subst hx₁; wram_simp [hfr]
  have e₃ : x₁.regs (natBank h pb) = x.regs rpb := by subst hx₁; wram_simp
  have e₄ : x₁.regs (natBank h pf) = x.regs rpf := by subst hx₁; wram_simp
  have e₅ : x₁.regs (natBank h pq) = x.regs rpq := by subst hx₁; wram_simp
  have e₆ : x₁.regs (natBank h mm) = m := by subst hx₁; wram_simp [hmm]
  have e₇ : x₁.regs (natBank h nn) = n := by subst hx₁; wram_simp [hnn]
  have ex : ∀ j, (∀ i, natBank h i ≠ j) → x₁.regs j = x.regs j := by
    intro j hj; subst hx₁; wram_simp
  wram_call (Test217W.exec hw (x₁.comap (natBank h)) (m := m) (n := n) (F := F) (Q := Q) (f := f)
    (Kb := Kb) (KF := KF) (KQ := KQ) (b := b) e₁ e₂
    (by show IntMatTableAt w x₁.mem (x₁.regs (natBank h pb)) b f; rw [em₁, e₃]; exact hb) hKb
    (by show NatAt w x₁.mem (x₁.regs (natBank h pf)) F f; rw [em₁, e₄]; exact hF) hKF
    (by show NatAt w x₁.mem (x₁.regs (natBank h pq)) Q f; rw [em₁, e₅]; exact hQ) hKQ e₆ e₇
    hfit)
    renamed (natBank_injective h) with y ⟨⟨hok, htt, hflo, hhi, hmem, -, -, -, -, -, -⟩, hout⟩
  wram_exec
  refine ⟨by wram_simp; exact hok, by wram_simp; exact htt, ?_, ?_, fun a ha => ?_,
    fun j hj h1 h2 h3 => ?_⟩
  · wram_simp
    exact hflo
  · wram_simp
    exact hhi
  · wram_simp
    rw [hmem a ha, em₁]
  · wram_simp
    rw [hout j hj, ex j hj]

/-! ### Costs -/

/-- `Test217W.valTime` is monotone. -/
theorem valTime_mono {m m' n n' Kb Kb' dF dF' : ℕ} (hm : m ≤ m') (hn : n ≤ n') (hb : Kb ≤ Kb')
    (hd : dF ≤ dF') : valTime m n Kb dF ≤ valTime m' n' Kb' dF' := by
  unfold valTime
  have hs : sqBits m Kb ≤ sqBits m' Kb' := by unfold sqBits; omega
  have h₁ := ListNormSqW.time_mono (show m + 1 ≤ m' + 1 by omega) hb
  have h₂ := NatPowW.time_mono hn hs
  have h₃ := NatPowW.natMul_time_mono hd
    (show sqBits m Kb * n + 1 ≤ sqBits m' Kb' * n' + 1 by have := Nat.mul_le_mul hs hn; omega)
  omega

/-- `Test217W.valAlloc` is monotone. -/
theorem valAlloc_mono {m m' n n' Kb Kb' dF dF' : ℕ} (hm : m ≤ m') (hn : n ≤ n') (hb : Kb ≤ Kb')
    (hd : dF ≤ dF') : valAlloc m n Kb dF ≤ valAlloc m' n' Kb' dF' := by
  unfold valAlloc NatMul.alloc
  have hs : sqBits m Kb ≤ sqBits m' Kb' := by unfold sqBits; omega
  have h₁ := ListNormSqW.alloc_mono (show m + 1 ≤ m' + 1 by omega) hb
  have h₂ := NatPowW.alloc_mono hn hs
  have h₃ := Nat.mul_le_mul hs hn
  omega

/-- `Test217W.time` is monotone. -/
theorem time_mono {m m' n n' Kb Kb' KF KF' KQ KQ' : ℕ} (hm : m ≤ m') (hn : n ≤ n')
    (hb : Kb ≤ Kb') (hF : KF ≤ KF') (hQ : KQ ≤ KQ') :
    time m n Kb KF KQ ≤ time m' n' Kb' KF' KQ' := by
  unfold time stepTime NatCmp.time
  have hd : KF * m + 1 ≤ KF' * m' + 1 := by have := Nat.mul_le_mul hF hm; omega
  have hs : sqBits m Kb * n ≤ sqBits m' Kb' * n' :=
    Nat.mul_le_mul (by unfold sqBits; omega) hn
  have h₁ := NatPowW.time_mono hm hF
  have h₂ := valTime_mono hm hn hb hd
  have h₃ := Nat.mul_le_mul (show m + 1 ≤ m' + 1 by omega)
    (show valTime m n Kb (KF * m + 1) + (6 * (KF * m + 1 + (sqBits m Kb * n + 1) + KQ) + 11) + 10 +
        2 ≤ valTime m' n' Kb' (KF' * m' + 1) +
          (6 * (KF' * m' + 1 + (sqBits m' Kb' * n' + 1) + KQ') + 11) + 10 + 2 by omega)
  omega

/-- `Test217W.alloc` is monotone. -/
theorem alloc_mono {m m' n n' Kb Kb' KF KF' : ℕ} (hm : m ≤ m') (hn : n ≤ n') (hb : Kb ≤ Kb')
    (hF : KF ≤ KF') : alloc m n Kb KF ≤ alloc m' n' Kb' KF' := by
  unfold alloc stepAlloc
  have hd : KF * m + 1 ≤ KF' * m' + 1 := by have := Nat.mul_le_mul hF hm; omega
  have h₁ := NatPowW.alloc_mono hm hF
  have h₂ := Nat.mul_le_mul (show m + 1 ≤ m' + 1 by omega) (valAlloc_mono hm hn hb hd)
  omega

set_option maxHeartbeats 4000000 in
/-- **The instruction bound is polynomial**: `time m n K_b K_F K_Q ≤ 1000 (P + 1)^5` for all
parameters `≤ P`. -/
theorem time_le_poly {m n Kb KF KQ P : ℕ} (hm : m ≤ P) (hn : n ≤ P) (hb : Kb ≤ P) (hF : KF ≤ P)
    (hQ : KQ ≤ P) : time m n Kb KF KQ ≤ 1000 * (P + 1) ^ 5 := by
  have h₁ := time_mono hm hn hb hF hQ
  have h₂ : time P P P P P ≤ 1000 * (P + 1) ^ 5 := by
    unfold time stepTime valTime sqBits NatPowW.time NatPowW.stepTime ListNormSqW.time
      ListNormSqW.stepTime NatMul.time NatCmp.time
    ring_nf
    omega
  omega

set_option maxHeartbeats 4000000 in
/-- **The memory bound is polynomial**: `alloc m n K_b K_F ≤ 50 (P + 1)^4` for all parameters
`≤ P`. -/
theorem alloc_le_poly {m n Kb KF P : ℕ} (hm : m ≤ P) (hn : n ≤ P) (hb : Kb ≤ P) (hF : KF ≤ P) :
    alloc m n Kb KF ≤ 50 * (P + 1) ^ 4 := by
  have h₁ := alloc_mono hm hn hb hF
  have h₂ : alloc P P P P ≤ 50 * (P + 1) ^ 4 := by
    unfold alloc stepAlloc valAlloc sqBits NatPowW.alloc NatPowW.stepAlloc ListNormSqW.alloc
      ListNormSqW.stepAlloc NatMul.alloc
    ring_nf
    omega
  omega

end Test217W

end ShortestVectorLIP.WordRAM
