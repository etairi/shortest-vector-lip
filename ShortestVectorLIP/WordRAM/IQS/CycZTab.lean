import ShortestVectorLIP.WordRAM.IQS.CycPoly
import ShortestVectorLIP.WordRAM.LinAlg.GramRealize

/-!
# The table of the powers of `ζ_d` on the word RAM: `ZTabW`

Stage S5.3 of milestone M8, the word-RAM implementation of the oracle `Algorithm.iqsShrunkSubspaceOracle`, which
replaces the cited result [FSG23] behind Lemma 7 of the paper. From the coefficient list `cycListZ d` of `Φ_d`
(`CycPolyW`) and `φ(d)`, `ZTabW.program` writes the table of the powers of `ζ_d` (`ZTabAt`): the rows
`Z[s] = cycZetaPow d s`, `s < d`, as rational vectors of `φ(d)` coordinates. It proves no numbered lemma of the paper.

## The program (`128` registers, the register file of `CycPolyW`; the rational arithmetic in the bank `0, …, 76`)

* `consts01`: the rationals `0` (`RatVec.ratAt_zero`) and `1` (`GramRealizeW.ratAt_one`).
* `coeffs`: the coefficients `cᵢ = ((cycListZ d).getD i 0 : ℚ)`, `i < φ(d)`, by `RatOfInt` (an array of pointers).
* the first table (`d + 2` cells, the header `d, φ(d)`).
* `row0`: `Z[0] = e₀` (`cycZetaPow_of_lt`), with pointers to the shared `0` and `1`; a new table with `Z[0]`
  (`CycPolyW.tabCopy`). These four steps form `setup`.
* the loop over `s = 1, …, d − 1` (`rowStep`): `Z[s] = cycShiftZeta c Z[s − 1]` (`shiftRow`: coordinate `i` is
  `Z[s−1]_{i−1} − Z[s−1]_{φ−1} cᵢ`, by `RatMul` and `RatSub`; `cycZetaPow_succ_cycListZ`), then a new table with
  `Z[s]` (`CycPolyW.tabCopy`). Tables are never written once the frontier has passed them.

## Costs

The entries of every row are integers of absolute value at most `cycZetaBound d ≤ 2 ^ (d² + d)` (`isIntLE_cycZetaPow`)
and the coefficients at most `2 ^ d` (`abs_coeff_cyclotomic_le`), so every rational formed has at most
`zb d = d² + 2 d + 2` bits and digits (`ratBits_zeta_le`, `ratBits_coeff_le`, `ratBits_prod_le`), and every call is
charged at these sizes.
-/

namespace ShortestVectorLIP.WordRAM.IqsW

open Cslib.WordRAM Cslib.WordRAM.Multiword ShortestVectorLIP.WordRAM ShortestVectorLIP.ShrunkSubspace

/-! ### Sizes -/

namespace ZTabW

/-- The bit bound `d² + 2 d + 2` of the rationals formed by `ZTabW`. -/
def zb (d : ℕ) : ℕ := d * d + 2 * d + 2

/-- The bits of an integer of absolute value at most `2 ^ b`. -/
theorem ratBits_intCast_le {z : ℤ} {b : ℕ} (hz : z.natAbs ≤ 2 ^ b) : ratBits (z : ℚ) ≤ b + 2 := by
  unfold ratBits
  rw [Rat.num_intCast, Rat.den_intCast, Nat.log_one_right]
  have := log_le_of_le_two_pow hz
  omega

/-- The digits are at most the bits. -/
theorem ratDigits_le {w : ℕ} (hw : 2 ≤ w) (q : ℚ) : ratDigits w q ≤ ratBits q :=
  GramRealizeW.ratDigits_le_ratBits hw q

/-- The coefficients of `Φ_d` are at most `2 ^ d`. -/
theorem natAbs_coeff_le (d i : ℕ) : ((cycListZ d).getD i 0).natAbs ≤ 2 ^ d := by
  rw [getD_cycListZ]
  have h1 := abs_coeff_cyclotomic_le d i
  have h2 : (2 : ℤ) ^ d.totient ≤ 2 ^ d := pow_le_pow_right₀ (by norm_num) (Nat.totient_le d)
  have h3 : (((Polynomial.cyclotomic d ℤ).coeff i).natAbs : ℤ) ≤ ((2 ^ d : ℕ) : ℤ) := by
    rw [Int.natCast_natAbs]
    push_cast
    exact h1.trans h2
  exact_mod_cast h3

/-- The bits of a coefficient of `Φ_d`. -/
theorem ratBits_coeff_le (d i : ℕ) : ratBits (((cycListZ d).getD i 0 : ℤ) : ℚ) ≤ zb d := by
  have := ratBits_intCast_le (natAbs_coeff_le d i)
  unfold zb
  nlinarith

/-- The digits of the magnitude of a coefficient of `Φ_d`. -/
theorem digitLen_coeff_le {w : ℕ} (hw : 2 ≤ w) (d i : ℕ) : digitLen w ((cycListZ d).getD i 0).natAbs ≤ d + 1 :=
  (digitLen_le_log hw _).trans (Nat.succ_le_succ (log_le_of_le_two_pow (natAbs_coeff_le d i)))

/-- The coordinates of the powers of `ζ_d` are integers of absolute value at most `2 ^ (d² + d)`. -/
theorem zeta_eq_int (d : ℕ) [NeZero d] (s : ℕ) (i : Fin d.totient) :
    ∃ z : ℤ, cycZetaPow d s i = z ∧ z.natAbs ≤ 2 ^ (d * d + d) := by
  obtain ⟨z, hz, hle⟩ := isIntLE_cycZetaPow d s i
  refine ⟨z, hz, ?_⟩
  have h1 := cycZetaBound_le d
  have h2 : ((z.natAbs : ℕ) : ℤ) ≤ ((cycZetaBound d : ℕ) : ℤ) := by
    rw [Int.natCast_natAbs]
    exact hle
  have h3 : z.natAbs ≤ cycZetaBound d := by exact_mod_cast h2
  rw [show d * d = d ^ 2 by ring]
  exact h3.trans h1

/-- The bits of the coordinates of the powers of `ζ_d`. -/
theorem ratBits_zeta_le (d : ℕ) [NeZero d] (s : ℕ) (i : Fin d.totient) : ratBits (cycZetaPow d s i) ≤ zb d := by
  obtain ⟨z, hz, hle⟩ := zeta_eq_int d s i
  rw [hz]
  have := ratBits_intCast_le hle
  unfold zb
  omega

/-- The bits of a product of a coordinate of a power of `ζ_d` and a coefficient of `Φ_d`. -/
theorem ratBits_prod_le (d : ℕ) [NeZero d] (s : ℕ) (j : Fin d.totient) (i : ℕ) :
    ratBits (cycZetaPow d s j * (((cycListZ d).getD i 0 : ℤ) : ℚ)) ≤ zb d := by
  obtain ⟨z, hz, hle⟩ := zeta_eq_int d s j
  rw [hz, ← Int.cast_mul]
  have h : (z * (cycListZ d).getD i 0).natAbs ≤ 2 ^ (d * d + 2 * d) := by
    rw [Int.natAbs_mul, show d * d + 2 * d = (d * d + d) + d by ring, pow_add]
    exact Nat.mul_le_mul hle (natAbs_coeff_le d i)
  have := ratBits_intCast_le h
  unfold zb
  omega

/-- The bits of `0`. -/
theorem ratBits_zero_le (d : ℕ) : ratBits (0 : ℚ) ≤ zb d := by
  unfold ratBits zb
  simp

/-! ### Registers -/

/-- Input: `d` (preserved). -/
abbrev dd : Fin 128 := CycPolyW.dd
/-- The radix (preserved). -/
abbrev beta : Fin 128 := CycPolyW.beta
/-- `w / 2` (preserved). -/
abbrev half : Fin 128 := CycPolyW.half
/-- The frontier. -/
abbrev frontier : Fin 128 := CycPolyW.frontier
/-- Output: the address of the table. -/
abbrev res : Fin 128 := 116
/-- Input: `φ(d)` (preserved). -/
abbrev phi : Fin 128 := CycPolyW.phi
/-- Input: the address of `cycListZ d` (preserved). -/
abbrev pphi : Fin 128 := CycPolyW.pphi
/-- Constant one (also used by `CycPolyW.tabCopy`). -/
abbrev one : Fin 128 := CycPolyW.one
/-- Constant zero. -/
abbrev zero : Fin 128 := CycPolyW.zero
/-- The offset `s + 2` of the new row in the table (`CycPolyW.tabCopy`). -/
abbrev ee : Fin 128 := CycPolyW.ee
/-- The row index `s`. -/
abbrev ss : Fin 128 := 87
/-- The current table (`CycPolyW.tabCopy`). -/
abbrev tab : Fin 128 := CycPolyW.tab
/-- The address of the rational `0`. -/
abbrev z0 : Fin 128 := 89
/-- The address of the rational `1`. -/
abbrev z1 : Fin 128 := 90
/-- The array of the coefficients of `Φ_d`. -/
abbrev pc : Fin 128 := 91
/-- The coordinate index `i`. -/
abbrev ii : Fin 128 := 92
/-- The current row. -/
abbrev pv : Fin 128 := 93
/-- The new row. -/
abbrev nv : Fin 128 := 94
/-- The pointer to the top coordinate `v_{φ−1}` of the current row. -/
abbrev top : Fin 128 := 95
/-- The product `v_{φ−1} cᵢ`. -/
abbrev prd : Fin 128 := 96
/-- The coordinate `v_{i−1}` (or `0`). -/
abbrev prv : Fin 128 := 97
/-- Constant two. -/
abbrev two : Fin 128 := 98
/-- The new row for `CycPolyW.tabCopy`. -/
abbrev pPhi : Fin 128 := CycPolyW.pPhi
/-- Address scratch (`CycPolyW.tabCopy`). -/
abbrev addr : Fin 128 := CycPolyW.addr
/-- Scratch (`CycPolyW.tabCopy`). -/
abbrev tmp : Fin 128 := CycPolyW.tmp
/-- The copy index (`CycPolyW.tabCopy`). -/
abbrev ix : Fin 128 := CycPolyW.ix
/-- The number `d + 2` of cells of a table (`CycPolyW.tabCopy`). -/
abbrev d1 : Fin 128 := CycPolyW.d1
/-- The new table (`CycPolyW.tabCopy`). -/
abbrev ntab : Fin 128 := CycPolyW.ntab

/-- The first operand of the rational arithmetic (bank register `RatArith.pa`). -/
abbrev rPa : Fin 128 := 57
/-- The second operand (bank register `RatArith.pb`). -/
abbrev rPb : Fin 128 := 58
/-- The radix of the rational arithmetic (bank register `RatArith.beta`). -/
abbrev rBeta : Fin 128 := 59
/-- The half width of the rational arithmetic (bank register `RatArith.half`). -/
abbrev rHalf : Fin 128 := 60
/-- The frontier of the rational arithmetic (bank register `RatArith.frontier`). -/
abbrev rFrontier : Fin 128 := 61
/-- The result of the rational arithmetic (bank register `RatArith.res`). -/
abbrev rRes : Fin 128 := 62

/-- The bank of the rational arithmetic. -/
theorem h77 : 77 ≤ 128 := by norm_num

/-! ### The program -/

/-- The rationals `0` (six cells at `F`) and `1` (five cells at `F + 6`). -/
def consts01 : Code .standard 128 := ram[
  z0 ← frontier; tmp ← z0 + two; *z0 ← tmp; addr ← z0 + one; tmp ← tmp + two; *addr ← tmp;
  addr ← addr + one; *addr ← zero; addr ← addr + one; *addr ← zero;
  addr ← addr + one; *addr ← one; addr ← addr + one; *addr ← one;
  z1 ← addr + one; tmp ← z1 + two; *z1 ← tmp; addr ← z1 + one; tmp ← tmp + one; *addr ← tmp;
  addr ← addr + one; *addr ← zero; addr ← addr + one; *addr ← one; addr ← addr + one; *addr ← one;
  frontier ← addr + one ]

/-- One coefficient: `RatOfInt` on the entry `i` of `cycListZ d`, its address in the cell `pc + i`. -/
def coeffBody : Code .standard 128 := ram[
  addr ← pphi + one; addr ← addr + ii; tmp ← *addr; rPa ← tmp; rBeta ← beta; rFrontier ← frontier;
  ⟪RatOfInt.program.rename (natBank h77)⟫;
  tmp ← rRes; addr ← pc + ii; *addr ← tmp; frontier ← rFrontier; ii ← ii + one ]

/-- The array of the `φ(d)` coefficients at the frontier, then `coeffBody` for `i = 0, …, φ(d) − 1`. -/
def coeffs : Code .standard 128 := ram[
  pc ← frontier; frontier ← frontier + phi; ii ← #0;
  while ii < phi do [ ⟪coeffBody⟫ ] ]

/-- One pointer cell of `Z[0]`: the pointer to `0`. -/
def row0Body : Code .standard 128 := ram[ addr ← pv + one; addr ← addr + ii; *addr ← z0; ii ← ii + one ]

/-- `Z[0] = e₀` at the frontier: the length `φ(d)`, the pointers to `0`, then `1` at `0`. -/
def row0 : Code .standard 128 := ram[
  pv ← frontier; *pv ← phi; tmp ← phi + one; frontier ← frontier + tmp; ii ← #0;
  while ii < phi do [ ⟪row0Body⟫ ];
  addr ← pv + one; *addr ← z1 ]

/-- One coordinate of the new row: `v_{i−1} − v_{φ−1} cᵢ` (`RatMul`, `RatSub`), its address in the cell
`nv + 1 + i`. The pointer to `v_{i−1}`, or to `0` for `i = 0`, is selected without branching:
`[i = 0] z0 + [i ≠ 0] v_{i−1}`. -/
def shiftBody : Code .standard 128 := ram[
  addr ← pc + ii; tmp ← *addr; rPa ← top; rPb ← tmp; rBeta ← beta; rHalf ← half; rFrontier ← frontier;
  ⟪RatMul.program.rename (natBank h77)⟫;
  prd ← rRes; frontier ← rFrontier;
  addr ← pv + ii; tmp ← *addr; prv ← one - ii; addr ← prv * z0; prv ← one - prv; prv ← prv * tmp;
  prv ← prv + addr;
  rPa ← prv; rPb ← prd; rBeta ← beta; rHalf ← half; rFrontier ← frontier;
  ⟪RatSub.program.rename (natBank h77)⟫;
  tmp ← rRes; frontier ← rFrontier; addr ← nv + one; addr ← addr + ii; *addr ← tmp; ii ← ii + one ]

/-- The new row `cycShiftZeta c v` of the current row `v` at the frontier. -/
def shiftRow : Code .standard 128 := ram[
  nv ← frontier; *nv ← phi; tmp ← phi + one; frontier ← frontier + tmp; addr ← pv + phi; top ← *addr; ii ← #0;
  while ii < phi do [ ⟪shiftBody⟫ ] ]

/-- One row: the new row, then a new table with it at `s + 2`. -/
def rowStep : Code .standard 128 := ram[
  ⟪shiftRow⟫; pv ← nv; ee ← ss + two; pPhi ← pv; ⟪CycPolyW.tabCopy⟫; ss ← ss + one ]

/-- The set-up: the constants, the coefficients, the first table (the header), `Z[0]` and the table with `Z[0]`. -/
def setup : Code .standard 128 := ram[
  one ← #1; two ← #2; zero ← #0;
  ⟪consts01⟫;
  ⟪coeffs⟫;
  tab ← frontier; *tab ← dd; tmp ← tab + one; *tmp ← phi; d1 ← dd + two; frontier ← frontier + d1;
  ⟪row0⟫;
  ee ← two; pPhi ← pv; ⟪CycPolyW.tabCopy⟫ ]

/-- **The table of the powers of `ζ_d`.** -/
def program : Code .standard 128 := ram[
  ⟪setup⟫;
  ss ← #1;
  while ss < dd do [ ⟪rowStep⟫ ];
  res ← tab ]

/-! ### The constants `0` and `1` -/

/-- **The rationals `0` and `1`.** -/
theorem consts01_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 128) {F : ℕ} (hF : x.regs frontier = F)
    (hone : x.regs one = 1) (htwo : x.regs two = 2) (hzero : x.regs zero = 0) (hfit : Fits w (F + 11)) :
    ∃ y, ExecWithin w consts01 x y 27 ∧ y.regs z0 = F ∧ y.regs z1 = F + 6 ∧ y.regs frontier = F + 11 ∧
      RatAt w y.mem F 0 (F + 6) ∧ RatAt w y.mem (F + 6) 1 (F + 11) ∧ (∀ a < F, y.mem a = x.mem a) ∧
      ∀ q : Fin 128, q ≠ z0 → q ≠ tmp → q ≠ addr → q ≠ z1 → q ≠ frontier → y.regs q = x.regs q := by
  have hf' : ∀ k ≤ 11, Fits w (F + k) := fun k hk => hfit.of_le (by omega)
  unfold consts01
  wram_exec [hF, hone, htwo, hzero, hf' 1 (by omega), hf' 2 (by omega), hf' 3 (by omega), hf' 4 (by omega),
    hf' 5 (by omega), hf' 6 (by omega), hf' 7 (by omega), hf' 8 (by omega), hf' 9 (by omega),
    hf' 10 (by omega), hf' 11 (by omega)]
  refine ⟨by wram_simp, by wram_simp, by wram_simp, ?_, ?_, fun a ha => by wram_simp,
    fun q h₁ h₂ h₃ h₄ h₅ => by wram_simp⟩
  · exact RatVec.ratAt_zero hw (by wram_simp) (by wram_simp) (by wram_simp) (by wram_simp) (by wram_simp)
      (by wram_simp) (by omega)
  · exact GramRealizeW.ratAt_one hw (by wram_simp) (by wram_simp) (by wram_simp) (by wram_simp) (by wram_simp)
      (by omega)

/-! ### The coefficients -/

/-- The cells allocated by one coefficient. -/
def coeffAlloc (d : ℕ) : ℕ := RatOfInt.alloc (d + 1)

/-- The instruction bound of one coefficient. -/
def coeffTime (d : ℕ) : ℕ := RatOfInt.time (d + 1) + 12

/-- The invariant of the coefficient loop after `j` rounds, from the data `y₀` at its start (the array at
`C = y₀.regs pc`, the frontier `C + φ(d)`): the pointers `pc + i`, `i < j`, to the coefficients `cᵢ` above the array,
each with its two pointers above it; memory below `C` and the registers other than the scratch unchanged. -/
def CoInv (w d A : ℕ) (y₀ : Data 128) (j : ℕ) (y : Data 128) : Prop :=
  y₀.regs pc + d.totient ≤ y.regs frontier ∧ y.regs frontier ≤ y₀.regs pc + d.totient + j * A ∧
    (∀ i < j, y₀.regs pc + d.totient ≤ y.mem (y₀.regs pc + i) ∧
      y.mem (y₀.regs pc + i) + 2 ≤ y.mem (y.mem (y₀.regs pc + i)) ∧
      y.mem (y₀.regs pc + i) + 2 ≤ y.mem (y.mem (y₀.regs pc + i) + 1) ∧
      RatAt w y.mem (y.mem (y₀.regs pc + i)) (((cycListZ d).getD i 0 : ℤ) : ℚ) (y.regs frontier)) ∧
    (∀ a < y₀.regs pc, y.mem a = y₀.mem a) ∧
    ∀ q : Fin 128, 77 ≤ q.val → q ≠ addr → q ≠ tmp → q ≠ ii → q ≠ frontier → y.regs q = y₀.regs q

/-- **One coefficient.** -/
theorem coeffBody_exec {w : ℕ} (hw : 2 ≤ w) {d : ℕ} (y₀ : Data 128) {C P : ℕ} (hC : y₀.regs pc = C)
    (hP : y₀.regs pphi = P) (hone : y₀.regs one = 1) (hbeta : y₀.regs beta = radix w)
    (hΦ : IntListAt w y₀.mem P (cycListZ d) C) (hfit : Fits w (C + d.totient + d.totient * coeffAlloc d))
    (y : Data 128) (hy : CoInv w d (coeffAlloc d) y₀ (y.regs ii) y) (hlt : y.regs ii < d.totient) :
    ∃ z, ExecWithin w coeffBody y z (coeffTime d) ∧ CoInv w d (coeffAlloc d) y₀ (y.regs ii + 1) z ∧
      z.regs ii = y.regs ii + 1 := by
  obtain ⟨j, hj⟩ : ∃ j, y.regs ii = j := ⟨_, rfl⟩
  rw [hj] at hy hlt ⊢
  obtain ⟨hF0, hFj, hent, hmem, hreg⟩ := hy
  rw [hC] at hF0 hFj hent hmem
  obtain ⟨F, hFr⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
  rw [hFr] at hF0 hFj hent
  have r_P : y.regs pphi = P := by rw [hreg pphi (by decide) (by decide) (by decide) (by decide) (by decide), hP]
  have r_C : y.regs pc = C := by rw [hreg pc (by decide) (by decide) (by decide) (by decide) (by decide), hC]
  have r_one : y.regs one = 1 := by rw [hreg one (by decide) (by decide) (by decide) (by decide) (by decide), hone]
  have r_beta : y.regs beta = radix w := by
    rw [hreg beta (by decide) (by decide) (by decide) (by decide) (by decide), hbeta]
  have hlenΦ : (cycListZ d).length = d.totient + 1 := length_cycListZ d
  have hPf := hΦ.1
  have hjA : (j + 1) * coeffAlloc d ≤ d.totient * coeffAlloc d := Nat.mul_le_mul_right _ hlt
  have hsA : (j + 1) * coeffAlloc d = j * coeffAlloc d + coeffAlloc d := Nat.succ_mul _ _
  -- the integer `c_j`
  have hI : IntAt w y.mem (y.mem (P + 1 + j)) ((cycListZ d).getD j 0) F := by
    have h := hΦ.2.2 j (by omega)
    rw [← List.getD_eq_getElem _ 0 (by omega)] at h
    rw [hmem _ (by omega)]
    exact (h.mono_mem fun a ha => hmem a ha).mono (by omega)
  have hdl := digitLen_coeff_le hw d j
  have htm : RatOfInt.time (digitLen w ((cycListZ d).getD j 0).natAbs) ≤ RatOfInt.time (d + 1) := by
    unfold RatOfInt.time; omega
  have ham : RatOfInt.alloc (digitLen w ((cycListZ d).getD j 0).natAbs) ≤ coeffAlloc d := by
    unfold coeffAlloc RatOfInt.alloc; omega
  have h1 : Fits w 1 := fits_one (by omega)
  have hfa : Fits w (P + 1 + j) := hfit.of_le (by omega)
  have hfa1 : Fits w (P + 1) := hfit.of_le (by omega)
  unfold coeffBody
  wram_exec [r_P, r_one, hj, r_beta, hFr, hfa, hfa1]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = y.mem := by subst hx₁; rfl
  have e₁ : x₁.regs rPa = y.mem (P + 1 + j) := by subst hx₁; wram_simp
  have e₃ : x₁.regs rBeta = radix w := by subst hx₁; wram_simp
  have e₅ : x₁.regs rFrontier = F := by subst hx₁; wram_simp
  have g₁ : ∀ r' : Fin 128, 77 ≤ r'.val → r' ≠ tmp → r' ≠ addr → x₁.regs r' = y.regs r' := by
    intro r' hr' h₁ h₂
    have n₁ : r' ≠ rPa := RatVec.fin_ne_of_lt hr' (by decide)
    have n₃ : r' ≠ rBeta := RatVec.fin_ne_of_lt hr' (by decide)
    have n₅ : r' ≠ rFrontier := RatVec.fin_ne_of_lt hr' (by decide)
    subst hx₁; wram_simp
  wram_call (RatOfInt.exec hw (x₁.comap (natBank (k := 77) (n := 128) (by norm_num)))
    (z := (cycListZ d).getD j 0) (f := F) e₃ e₅
    (by show IntAt w x₁.mem (x₁.regs rPa) _ F; rw [e₁, em₁]; exact hI) (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₁ ⟨⟨hres₁, hR₁, hp₁, hq₁, hhi₁, hmem₁, -, -⟩, hout₁⟩
  have hres₁' : y₁.regs rRes = F := hres₁
  obtain ⟨F₁, hF₁⟩ : ∃ F', y₁.regs rFrontier = F' := ⟨_, rfl⟩
  have hR₁' : RatAt w y₁.mem F (((cycListZ d).getD j 0 : ℤ) : ℚ) F₁ := hF₁ ▸ hR₁
  have hhi₁' : F₁ ≤ F + RatOfInt.alloc (digitLen w ((cycListZ d).getD j 0).natAbs) := hF₁ ▸ hhi₁
  have hFF₁ : F + 1 < F₁ := hR₁'.1
  have k₂ : ∀ r' : Fin 128, 77 ≤ r'.val → r' ≠ tmp → r' ≠ addr → y₁.regs r' = y.regs r' :=
    fun r' hr' h₁ h₂ => by rw [hout₁ r' (natBank_ne _ hr'), g₁ r' hr' h₁ h₂]
  have y₁C : y₁.regs pc = C := by rw [k₂ pc (by decide) (by decide) (by decide), r_C]
  have y₁ii : y₁.regs ii = j := by rw [k₂ ii (by decide) (by decide) (by decide), hj]
  have y₁one : y₁.regs one = 1 := by rw [k₂ one (by decide) (by decide) (by decide), r_one]
  have hm₁ : ∀ a < F, y₁.mem a = y.mem a := fun a ha => by rw [hmem₁ a ha, em₁]
  have hfo : Fits w (C + j) := hfit.of_le (by omega)
  have hfj : Fits w (j + 1) := hfit.of_le (by omega)
  wram_exec [hres₁', y₁C, y₁ii, hF₁, y₁one]
  refine ⟨by unfold coeffTime; omega, ⟨by wram_simp; omega, by wram_simp; omega, fun i hi => ?_, fun a ha => ?_,
    fun q hq h₁ h₂ h₃ h₄ => ?_⟩, by wram_simp⟩
  · rw [hC]
    by_cases hij : i = j
    · subst hij
      wram_simp
      refine ⟨by omega, hp₁, hq₁, ?_⟩
      exact RatVec.ratAt_update_of_lt hR₁' (by omega) (by omega) (by omega)
    · have hi' : i < j := by omega
      obtain ⟨h₁, h₂, h₃, h₄⟩ := hent i hi'
      have hP' := h₄.1
      have r₀ : y₁.mem (C + i) = y.mem (C + i) := hm₁ _ (by omega)
      have r₁ : y₁.mem (y.mem (C + i)) = y.mem (y.mem (C + i)) := hm₁ _ (by omega)
      have r₂ : y₁.mem (y.mem (C + i) + 1) = y.mem (y.mem (C + i) + 1) := hm₁ _ (by omega)
      wram_simp [r₀, r₁, r₂]
      refine ⟨h₁, h₂, h₃, ?_⟩
      exact RatVec.ratAt_update_of_lt ((h₄.mono_mem fun a ha => hm₁ a ha).mono (by omega))
        (by omega) (by omega) (by omega)
  · rw [hC] at ha
    wram_simp
    rw [hm₁ a (by omega), hmem a ha]
  · wram_simp
    rw [k₂ q hq h₂ h₁]
    exact hreg q hq h₁ h₂ h₃ h₄

/-- **The coefficients.** With `φ(d)` in `phi` and the list `cycListZ d` at `pphi` below the frontier `F`, `coeffs`
writes at `F` the array of the pointers to the coefficients `cᵢ = ((cycListZ d).getD i 0 : ℚ)`, `i < φ(d)`, its
address in `pc`. -/
theorem coeffs_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 128) {d F P : ℕ} (hF : x.regs frontier = F)
    (hphi : x.regs phi = d.totient) (hP : x.regs pphi = P) (hone : x.regs one = 1) (hbeta : x.regs beta = radix w)
    (hΦ : IntListAt w x.mem P (cycListZ d) F) (hfit : Fits w (F + d.totient + d.totient * coeffAlloc d)) :
    ∃ y, ExecWithin w coeffs x y (d.totient * (coeffTime d + 2) + 5) ∧ y.regs pc = F ∧
      F + d.totient ≤ y.regs frontier ∧ y.regs frontier ≤ F + d.totient + d.totient * coeffAlloc d ∧
      (∀ i < d.totient, RatAt w y.mem (y.mem (F + i)) (((cycListZ d).getD i 0 : ℤ) : ℚ) (y.regs frontier)) ∧
      (∀ a < F, y.mem a = x.mem a) ∧
      ∀ q : Fin 128, 77 ≤ q.val → q ≠ addr → q ≠ tmp → q ≠ ii → q ≠ frontier → q ≠ pc → y.regs q = x.regs q := by
  have hf1 : Fits w (F + d.totient) := hfit.of_le (by omega)
  unfold coeffs
  wram_exec [hF, hphi, hf1]
  refine WP.name fun y₀ hy₀ => ?_
  have e₀C : y₀.regs pc = F := by subst hy₀; wram_simp [hF]
  have e₀P : y₀.regs pphi = P := by subst hy₀; wram_simp [hP]
  have e₀one : y₀.regs one = 1 := by subst hy₀; wram_simp [hone]
  have e₀beta : y₀.regs beta = radix w := by subst hy₀; wram_simp [hbeta]
  have e₀ii : y₀.regs ii = 0 := by subst hy₀; wram_simp
  have e₀F : y₀.regs frontier = F + d.totient := by subst hy₀; wram_simp [hF, hphi]
  have e₀phi : y₀.regs phi = d.totient := by subst hy₀; wram_simp [hphi]
  have em₀ : y₀.mem = x.mem := by subst hy₀; rfl
  have e₀regs : ∀ q : Fin 128, q ≠ pc → q ≠ frontier → q ≠ ii → y₀.regs q = x.regs q := by
    intro q h₁ h₂ h₃
    subst hy₀
    wram_simp
  obtain ⟨y, hrun, ⟨hF0, hFj, hent, hmem, hreg⟩, -⟩ := ExecWithin.loop_count (index := ii) (limit := phi)
    (N := d.totient) (T := coeffTime d) (body := coeffBody) (CoInv w d (coeffAlloc d) y₀)
    (fun y hy => by rw [hy.2.2.2.2 phi (by decide) (by decide) (by decide) (by decide) (by decide), e₀phi])
    (coeffBody_exec hw y₀ e₀C e₀P e₀one e₀beta (by rw [em₀]; exact hΦ) hfit) (by omega)
    ⟨by rw [e₀C, e₀F], by rw [e₀C, e₀F]; omega, fun i hi => by rw [e₀ii] at hi; omega, fun a _ => rfl,
      fun _ _ _ _ _ _ => rfl⟩
  rw [e₀ii, Nat.sub_zero] at hrun
  refine WP.of_execWithin hrun ?_
  rw [e₀C] at hF0 hFj hent hmem
  refine ⟨by omega, by rw [hreg pc (by decide) (by decide) (by decide) (by decide) (by decide), e₀C], hF0, hFj,
    fun i hi => (hent i hi).2.2.2, fun a ha => by rw [hmem a ha, em₀], fun q hq h₁ h₂ h₃ h₄ h₅ => ?_⟩
  rw [hreg q hq h₁ h₂ h₃ h₄, e₀regs q h₅ h₄ h₃]

/-! ### The first row -/

/-- The invariant of the loop of `row0` after `j` rounds, from the data `y₀` at its start. -/
def R0Inv (y₀ : Data 128) (D Z j : ℕ) (y : Data 128) : Prop :=
  (∀ q : Fin 128, q ≠ addr → q ≠ ii → y.regs q = y₀.regs q) ∧
    (∀ i < j, y.mem (D + i) = Z) ∧ (∀ a, ¬(D ≤ a ∧ a < D + j) → y.mem a = y₀.mem a)

/-- **One pointer cell of `Z[0]`.** -/
theorem row0Body_exec {w : ℕ} (y₀ : Data 128) {D Z L : ℕ} (hpv : y₀.regs pv + 1 = D) (hz0 : y₀.regs z0 = Z)
    (hone : y₀.regs one = 1) (hfit : Fits w (D + L)) (y : Data 128) (hy : R0Inv y₀ D Z (y.regs ii) y)
    (hlt : y.regs ii < L) :
    ∃ z, ExecWithin w row0Body y z 4 ∧ R0Inv y₀ D Z (y.regs ii + 1) z ∧ z.regs ii = y.regs ii + 1 := by
  obtain ⟨j, hj⟩ : ∃ j, y.regs ii = j := ⟨_, rfl⟩
  rw [hj] at hy hlt ⊢
  obtain ⟨hregs, hpre, hrest⟩ := hy
  have r_pv : y.regs pv + 1 = D := by rw [hregs pv (by decide) (by decide), hpv]
  have r_z0 : y.regs z0 = Z := by rw [hregs z0 (by decide) (by decide), hz0]
  have r_one : y.regs one = 1 := by rw [hregs one (by decide) (by decide), hone]
  have hf₁ : Fits w (D + j) := hfit.of_le (by omega)
  have hf₀ : Fits w D := hfit.of_le (by omega)
  have hf₂ : Fits w (j + 1) := hfit.of_le (by omega)
  obtain ⟨hc', hr'⟩ := prefix_write_step (e := fun _ => Z) hpre hrest rfl
  unfold row0Body
  wram_exec [r_pv, r_one, hj, r_z0, hf₀]
  refine ⟨⟨fun q h₁ h₂ => ?_, hc', hr'⟩, by wram_simp⟩
  wram_simp
  exact hregs q h₁ h₂

/-- **The first row** `Z[0] = e₀` at the frontier `F`: the length `φ(d)`, pointers to the shared `0` at `Z0` and, at
`0`, to `1` at `Z1`. -/
theorem row0_exec {w : ℕ} (y : Data 128) {d F Z0 Z1 : ℕ} (hd : 0 < d) (hF : y.regs frontier = F)
    (hphi : y.regs phi = d.totient) (hone : y.regs one = 1) (hz0 : y.regs z0 = Z0) (hz1 : y.regs z1 = Z1)
    (h0 : RatAt w y.mem Z0 0 F) (h1 : RatAt w y.mem Z1 1 F) (hfit : Fits w (F + d.totient + 1)) :
    ∃ z, ExecWithin w row0 y z (6 * d.totient + 12) ∧ z.regs pv = F ∧
      CycVecAt w z.mem F (cycZetaPow d 0) (F + d.totient + 1) ∧ z.regs frontier = F + d.totient + 1 ∧
      (∀ a < F, z.mem a = y.mem a) ∧
      ∀ q : Fin 128, q ≠ pv → q ≠ tmp → q ≠ frontier → q ≠ ii → q ≠ addr → z.regs q = y.regs q := by
  have : NeZero d := ⟨hd.ne'⟩
  have hφ : 0 < d.totient := Nat.totient_pos.2 hd
  have hf1 : Fits w (d.totient + 1) := hfit.of_le (by omega)
  have hf3 : Fits w (F + (d.totient + 1)) := hfit.of_le (by omega)
  unfold row0
  wram_exec [hF, hphi, hone, hf1, hf3]
  refine WP.name fun y₀ hy₀ => ?_
  have e₀ : y₀.regs pv + 1 = F + 1 := by subst hy₀; wram_simp
  have e₁ : y₀.regs z0 = Z0 := by subst hy₀; wram_simp [hz0]
  have e₂ : y₀.regs one = 1 := by subst hy₀; wram_simp [hone]
  have e₃ : y₀.regs ii = 0 := by subst hy₀; wram_simp
  have e₄ : y₀.regs phi = d.totient := by subst hy₀; wram_simp [hphi]
  have e₅ : y₀.regs pv = F := by subst hy₀; wram_simp [hF]
  have e₆ : y₀.regs frontier = F + (d.totient + 1) := by subst hy₀; wram_simp [hF, hphi, hone]
  have e₇ : y₀.regs z1 = Z1 := by subst hy₀; wram_simp [hz1]
  have cF : y₀.mem F = d.totient := by subst hy₀; wram_simp [hphi]
  have cm : ∀ a < F, y₀.mem a = y.mem a := fun a ha => by subst hy₀; wram_simp
  have eregs : ∀ q : Fin 128, q ≠ pv → q ≠ tmp → q ≠ frontier → q ≠ ii → y₀.regs q = y.regs q := by
    intro q h₁ h₂ h₃ h₄
    subst hy₀
    wram_simp
  obtain ⟨y₁, hrun, ⟨hregs, hpre, hrest⟩, -⟩ := ExecWithin.loop_count (index := ii) (limit := phi)
    (N := d.totient) (T := 4) (body := row0Body) (R0Inv y₀ (F + 1) Z0)
    (fun y hy => by rw [hy.1 phi (by decide) (by decide), e₄])
    (row0Body_exec y₀ e₀ e₁ e₂ (hfit.of_le (by omega))) (by omega)
    ⟨fun _ _ _ => rfl, fun i hi => by rw [e₃] at hi; omega, fun a _ => rfl⟩
  rw [e₃, Nat.sub_zero] at hrun
  refine WP.of_execWithin hrun ?_
  have r_pv : y₁.regs pv = F := by rw [hregs pv (by decide) (by decide), e₅]
  have r_one : y₁.regs one = 1 := by rw [hregs one (by decide) (by decide), e₂]
  have r_z1 : y₁.regs z1 = Z1 := by rw [hregs z1 (by decide) (by decide), e₇]
  have hfF1 : Fits w (F + 1) := hfit.of_le (by omega)
  wram_exec [r_pv, r_one, r_z1, hfF1]
  have m₁ : ∀ a < F, y₁.mem a = y.mem a := fun a ha => by rw [hrest a (by omega), cm a ha]
  set M' := ((y₁.set addr (F + 1)).write (F + 1) Z1).mem with hM'
  have hMF : ∀ a < F, M' a = y.mem a := fun a ha => by
    rw [hM']
    simp only [Data.write_mem, Data.set_mem]
    rw [Function.update_of_ne (by omega), m₁ a ha]
  have hMFF : M' F = d.totient := by
    rw [hM']
    simp only [Data.write_mem, Data.set_mem]
    rw [Function.update_of_ne (by omega), hrest F (by omega), cF]
  have hM0 : M' (F + 1) = Z1 := by
    rw [hM']
    simp only [Data.write_mem, Data.set_mem]
    rw [Function.update_self]
  have hMi : ∀ i, 0 < i → i < d.totient → M' (F + 1 + i) = Z0 := fun i hi₀ hiφ => by
    rw [hM']
    simp only [Data.write_mem, Data.set_mem]
    rw [Function.update_of_ne (by omega), hpre i hiφ]
  have h0' : RatAt w M' Z0 0 (F + d.totient + 1) := (h0.mono_mem hMF).mono (by omega)
  have h1' : RatAt w M' Z1 1 (F + d.totient + 1) := (h1.mono_mem hMF).mono (by omega)
  refine ⟨by wram_simp [r_pv], ⟨by omega, hMFF, fun i => ?_⟩,
    by wram_simp; rw [hregs frontier (by decide) (by decide), e₆]; omega, fun a ha => hMF a ha,
    fun q h₁ h₂ h₃ h₄ h₅ => by wram_simp; rw [hregs q h₅ h₄, eregs q h₁ h₂ h₃ h₄]⟩
  rw [cycZetaPow_of_lt hφ]
  dsimp only
  rcases Nat.eq_zero_or_pos (i : ℕ) with h | h
  · rw [h, show F + 1 + 0 = F + 1 by omega, hM0, ite_eq_left rfl]
    exact h1'
  · rw [hMi i h i.isLt, ite_eq_right (by omega)]
    exact h0'

/-! ### One row -/

/-- The coefficients `cᵢ = ((cycListZ d).getD i 0 : ℚ)` of `Φ_d`. -/
def cyc (d : ℕ) : ℕ → ℚ := fun i => (((cycListZ d).getD i 0 : ℤ) : ℚ)

/-- The instruction bound of one coordinate of a new row. -/
def shiftTime (d : ℕ) : ℕ := RatMul.time (2 * zb d) (2 * zb d) + RatSub.time (2 * zb d) (2 * zb d) + 40

/-- The cells allocated by one coordinate of a new row. -/
def shiftAlloc (d : ℕ) : ℕ := RatMul.alloc (2 * zb d) (2 * zb d) + RatSub.alloc (2 * zb d) (2 * zb d)

/-- `RatMul.time` is monotone. -/
theorem ratMul_time_mono {n n' l l' : ℕ} (hn : n ≤ n') (hl : l ≤ l') : RatMul.time n l ≤ RatMul.time n' l' := by
  unfold RatMul.time
  gcongr

/-- `RatMul.alloc` is monotone. -/
theorem ratMul_alloc_mono {n n' l l' : ℕ} (hn : n ≤ n') (hl : l ≤ l') : RatMul.alloc n l ≤ RatMul.alloc n' l' := by
  unfold RatMul.alloc
  gcongr

/-- `RatSub.time` is monotone. -/
theorem ratSub_time_mono {n n' l l' : ℕ} (hn : n ≤ n') (hl : l ≤ l') : RatSub.time n l ≤ RatSub.time n' l' := by
  unfold RatSub.time
  gcongr

/-- `RatSub.alloc` is monotone. -/
theorem ratSub_alloc_mono {n n' l l' : ℕ} (hn : n ≤ n') (hl : l ≤ l') : RatSub.alloc n l ≤ RatSub.alloc n' l' := by
  unfold RatSub.alloc
  gcongr

/-- The branchless selection `[j = 0] a + [j ≠ 0] b`. -/
theorem select_eq (j a b : ℕ) : (1 - (1 - j)) * b + (1 - j) * a = if j = 0 then a else b := by
  rcases Nat.eq_zero_or_pos j with rfl | h
  · simp
  · rw [show 1 - j = 0 by omega, ite_eq_right (by omega)]
    simp

/-- The invariant of the loop of `shiftRow` after `j` rounds, from the data `y₀` at its start (the new row at
`N = y₀.regs nv`): the coordinates `i < j` of `cycShiftZeta (cyc d) (cycZetaPow d t)` above the pointer cells, each
with its two pointers above it; the length cell; memory below `N` and the registers other than the scratch
unchanged. -/
def SInv (w d t A : ℕ) [NeZero d] (y₀ : Data 128) (j : ℕ) (y : Data 128) : Prop :=
  y₀.regs nv + d.totient + 1 ≤ y.regs frontier ∧ y.regs frontier ≤ y₀.regs nv + d.totient + 1 + j * A ∧
    y.mem (y₀.regs nv) = d.totient ∧
    (∀ i : Fin d.totient, (i : ℕ) < j → y₀.regs nv + d.totient + 1 ≤ y.mem (y₀.regs nv + 1 + i) ∧
      y.mem (y₀.regs nv + 1 + i) + 2 ≤ y.mem (y.mem (y₀.regs nv + 1 + i)) ∧
      y.mem (y₀.regs nv + 1 + i) + 2 ≤ y.mem (y.mem (y₀.regs nv + 1 + i) + 1) ∧
      RatAt w y.mem (y.mem (y₀.regs nv + 1 + i)) (cycShiftZeta (cyc d) (cycZetaPow d t) i) (y.regs frontier)) ∧
    (∀ a < y₀.regs nv, y.mem a = y₀.mem a) ∧
    ∀ q : Fin 128, 77 ≤ q.val → q ≠ addr → q ≠ tmp → q ≠ prd → q ≠ prv → q ≠ ii → q ≠ frontier →
      y.regs q = y₀.regs q

/-- **One coordinate of a new row.** -/
theorem shiftBody_exec {w : ℕ} (hw : 2 ≤ w) {d t : ℕ} [NeZero d] (y₀ : Data 128) {N V C Z0 : ℕ}
    (hN : y₀.regs nv = N) (hV : y₀.regs pv = V) (hC : y₀.regs pc = C) (hz0 : y₀.regs z0 = Z0)
    (htop : y₀.regs top = y₀.mem (V + d.totient)) (hone : y₀.regs one = 1) (hbeta : y₀.regs beta = radix w)
    (hhalf : y₀.regs half = w / 2) (hv : CycVecAt w y₀.mem V (cycZetaPow d t) N)
    (hcs : ∀ i < d.totient, RatAt w y₀.mem (y₀.mem (C + i)) (cyc d i) N) (hCN : C + d.totient ≤ N)
    (h0 : RatAt w y₀.mem Z0 0 N) (hfit : Fits w (N + d.totient + 1 + d.totient * shiftAlloc d))
    (y : Data 128) (hy : SInv w d t (shiftAlloc d) y₀ (y.regs ii) y) (hlt : y.regs ii < d.totient) :
    ∃ z, ExecWithin w shiftBody y z (shiftTime d) ∧ SInv w d t (shiftAlloc d) y₀ (y.regs ii + 1) z ∧
      z.regs ii = y.regs ii + 1 := by
  obtain ⟨j, hj⟩ : ∃ j, y.regs ii = j := ⟨_, rfl⟩
  rw [hj] at hy hlt ⊢
  obtain ⟨hF0, hFj, hlen, hent, hmem, hreg⟩ := hy
  rw [hN] at hF0 hFj hlen hent hmem
  obtain ⟨F, hFr⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
  rw [hFr] at hF0 hFj hent
  have hφ : 0 < d.totient := Nat.totient_pos.2 (NeZero.pos d)
  have hreg' (q : Fin 128) (hq : 77 ≤ q.val := by decide) (b₁ : q ≠ addr := by decide) (b₂ : q ≠ tmp := by decide)
      (b₃ : q ≠ prd := by decide) (b₄ : q ≠ prv := by decide) (b₅ : q ≠ ii := by decide)
      (b₆ : q ≠ frontier := by decide) : y.regs q = y₀.regs q := hreg q hq b₁ b₂ b₃ b₄ b₅ b₆
  have r_V : y.regs pv = V := by rw [hreg' pv, hV]
  have r_C : y.regs pc = C := by rw [hreg' pc, hC]
  have r_z0 : y.regs z0 = Z0 := by rw [hreg' z0, hz0]
  have r_N : y.regs nv = N := by rw [hreg' nv, hN]
  have r_one : y.regs one = 1 := by rw [hreg' one, hone]
  have r_beta : y.regs beta = radix w := by rw [hreg' beta, hbeta]
  have r_half : y.regs half = w / 2 := by rw [hreg' half, hhalf]
  have hvN := hv.1
  have hvlen := hv.2.1
  -- the operands, in `y.mem`
  have hm : ∀ a < N, y.mem a = y₀.mem a := hmem
  have r_top : y.regs top = y.mem (V + d.totient) := by rw [hreg' top, htop, hm _ (by omega)]
  have hTop : RatAt w y.mem (y.mem (V + d.totient)) (cycZetaPow d t ⟨d.totient - 1, by omega⟩) F := by
    have h := hv.2.2 ⟨d.totient - 1, by omega⟩
    rw [show V + 1 + (d.totient - 1) = V + d.totient by omega] at h
    rw [hm _ (by omega)]
    exact (h.mono_mem hm).mono (by omega)
  have hCj : RatAt w y.mem (y.mem (C + j)) (cyc d j) F := by
    rw [hm _ (by omega)]
    exact ((hcs j hlt).mono_mem hm).mono (by omega)
  -- the sizes
  have hb₁ : ratBits (cycZetaPow d t ⟨d.totient - 1, by omega⟩) + ratBits (cyc d j) ≤ 2 * zb d := by
    have := ratBits_zeta_le d t ⟨d.totient - 1, by omega⟩
    have := ratBits_coeff_le d j
    unfold cyc
    omega
  have hd₁ : ratDigits w (cycZetaPow d t ⟨d.totient - 1, by omega⟩) + ratDigits w (cyc d j) ≤ 2 * zb d := by
    have := ratDigits_le hw (cycZetaPow d t ⟨d.totient - 1, by omega⟩)
    have := ratDigits_le hw (cyc d j)
    omega
  have hjA : (j + 1) * shiftAlloc d ≤ d.totient * shiftAlloc d := Nat.mul_le_mul_right _ hlt
  have hsA : (j + 1) * shiftAlloc d = j * shiftAlloc d + shiftAlloc d := Nat.succ_mul _ _
  have hA : shiftAlloc d = RatMul.alloc (2 * zb d) (2 * zb d) + RatSub.alloc (2 * zb d) (2 * zb d) := rfl
  have hAm := ratMul_alloc_mono hb₁ hd₁
  have hTm := ratMul_time_mono hb₁ hd₁
  have hfC : Fits w (C + j) := hfit.of_le (by omega)
  unfold shiftBody
  wram_exec [r_C, hj, hfC, r_top, r_beta, r_half, hFr]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = y.mem := by subst hx₁; rfl
  have e₁ : x₁.regs rPa = y.mem (V + d.totient) := by subst hx₁; wram_simp
  have e₂ : x₁.regs rPb = y.mem (C + j) := by subst hx₁; wram_simp
  have e₃ : x₁.regs rBeta = radix w := by subst hx₁; wram_simp
  have e₄ : x₁.regs rHalf = w / 2 := by subst hx₁; wram_simp
  have e₅ : x₁.regs rFrontier = F := by subst hx₁; wram_simp
  have g₁ : ∀ r' : Fin 128, 77 ≤ r'.val → r' ≠ tmp → r' ≠ addr → x₁.regs r' = y.regs r' := by
    intro r' hr' h₁ h₂
    have n₁ : r' ≠ rPa := RatVec.fin_ne_of_lt hr' (by decide)
    have n₂ : r' ≠ rPb := RatVec.fin_ne_of_lt hr' (by decide)
    have n₃ : r' ≠ rBeta := RatVec.fin_ne_of_lt hr' (by decide)
    have n₄ : r' ≠ rHalf := RatVec.fin_ne_of_lt hr' (by decide)
    have n₅ : r' ≠ rFrontier := RatVec.fin_ne_of_lt hr' (by decide)
    subst hx₁; wram_simp
  wram_call (RatMul.exec hw (x₁.comap (natBank (k := 77) (n := 128) (by norm_num)))
    (q₁ := cycZetaPow d t ⟨d.totient - 1, by omega⟩) (q₂ := cyc d j) (f := F) e₃ e₄ e₅
    (by show RatAt w x₁.mem (x₁.regs rPa) _ F; rw [e₁, em₁]; exact hTop)
    (by show RatAt w x₁.mem (x₁.regs rPb) _ F; rw [e₂, em₁]; exact hCj) (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₁ ⟨⟨hres₁, hR₁, hp₁, hq₁, hhi₁, hmem₁, -, -, -, -⟩, hout₁⟩
  have hres₁' : y₁.regs rRes = F := hres₁
  obtain ⟨F₁, hF₁⟩ : ∃ F', y₁.regs rFrontier = F' := ⟨_, rfl⟩
  have hR₁' : RatAt w y₁.mem F (cycZetaPow d t ⟨d.totient - 1, by omega⟩ * cyc d j) F₁ := hF₁ ▸ hR₁
  have hhi₁' : F₁ ≤ F + RatMul.alloc (ratBits (cycZetaPow d t ⟨d.totient - 1, by omega⟩) + ratBits (cyc d j))
      (ratDigits w (cycZetaPow d t ⟨d.totient - 1, by omega⟩) + ratDigits w (cyc d j)) := hF₁ ▸ hhi₁
  have hFF₁ : F + 1 < F₁ := hR₁'.1
  have k₂ : ∀ r' : Fin 128, 77 ≤ r'.val → r' ≠ tmp → r' ≠ addr → y₁.regs r' = y.regs r' :=
    fun r' hr' h₁ h₂ => by rw [hout₁ r' (natBank_ne _ hr'), g₁ r' hr' h₁ h₂]
  have hm₁ : ∀ a < F, y₁.mem a = y.mem a := fun a ha => by rw [hmem₁ a ha, em₁]
  -- the pointer to `v_{j−1}`, or to `0`
  obtain ⟨T, hT⟩ : ∃ T, y.mem (V + j) = T := ⟨_, rfl⟩
  have hT₁ : y₁.mem (V + j) = T := by rw [hm₁ _ (by omega), hT]
  have hTN : T < N := by
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · rw [← hT, Nat.add_zero, hm V (by omega), hvlen]
      omega
    · have h := (hv.2.2 ⟨j - 1, by omega⟩).1
      rw [show V + 1 + (j - 1) = V + j by omega, ← hm _ (by omega), hT] at h
      omega
  have hfV : Fits w (V + j) := hfit.of_le (by omega)
  have hfa : Fits w ((1 - j) * Z0) := hfit.of_le (by
    have : (1 - j) * Z0 ≤ Z0 := mul_le_of_le_one_left (Nat.zero_le _) (by omega)
    have := h0.1
    omega)
  have hfb : Fits w ((1 - (1 - j)) * T) := hfit.of_le (by
    have : (1 - (1 - j)) * T ≤ T := mul_le_of_le_one_left (Nat.zero_le _) (by omega)
    omega)
  have hfs : Fits w ((1 - (1 - j)) * T + (1 - j) * Z0) := by
    rw [select_eq]
    split_ifs
    · exact hfit.of_le (by have := h0.1; omega)
    · exact hfit.of_le (by omega)
  have hf₁ : Fits w (1 - j) := hfit.of_le (by omega)
  have hf₂ : Fits w (1 - (1 - j)) := hfit.of_le (by omega)
  have y₁V : y₁.regs pv = V := by rw [k₂ pv (by decide) (by decide) (by decide), r_V]
  have y₁ii : y₁.regs ii = j := by rw [k₂ ii (by decide) (by decide) (by decide), hj]
  have y₁one : y₁.regs one = 1 := by rw [k₂ one (by decide) (by decide) (by decide), r_one]
  have y₁z0 : y₁.regs z0 = Z0 := by rw [k₂ z0 (by decide) (by decide) (by decide), r_z0]
  have y₁beta : y₁.regs beta = radix w := by rw [k₂ beta (by decide) (by decide) (by decide), r_beta]
  have y₁half : y₁.regs half = w / 2 := by rw [k₂ half (by decide) (by decide) (by decide), r_half]
  wram_exec [hres₁', hF₁, y₁V, y₁ii, hfV, hT₁, y₁one, y₁z0, hf₁, hf₂, hfa, hfb, hfs, y₁beta, y₁half]
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
  have e₂₁ : x₂.regs rPa = (1 - (1 - j)) * T + (1 - j) * Z0 := by subst hx₂; wram_simp
  have e₂₂ : x₂.regs rPb = F := by subst hx₂; wram_simp
  have e₂₃ : x₂.regs rBeta = radix w := by subst hx₂; wram_simp
  have e₂₄ : x₂.regs rHalf = w / 2 := by subst hx₂; wram_simp
  have e₂₅ : x₂.regs rFrontier = F₁ := by subst hx₂; wram_simp
  have g₂ : ∀ r' : Fin 128, 77 ≤ r'.val → r' ≠ tmp → r' ≠ addr → r' ≠ prd → r' ≠ prv → r' ≠ frontier →
      x₂.regs r' = y₁.regs r' := by
    intro r' hr' h₁ h₂ h₃ h₄ h₅
    have n₁ : r' ≠ rPa := RatVec.fin_ne_of_lt hr' (by decide)
    have n₂ : r' ≠ rPb := RatVec.fin_ne_of_lt hr' (by decide)
    have n₃ : r' ≠ rBeta := RatVec.fin_ne_of_lt hr' (by decide)
    have n₄ : r' ≠ rHalf := RatVec.fin_ne_of_lt hr' (by decide)
    have n₅ : r' ≠ rFrontier := RatVec.fin_ne_of_lt hr' (by decide)
    subst hx₂; wram_simp
  -- the operands of the subtraction
  set pv0 : ℚ := if j = 0 then 0 else cycZetaPow d t ⟨j - 1, by omega⟩ with hpv0
  have hPrev : RatAt w y₁.mem ((1 - (1 - j)) * T + (1 - j) * Z0) pv0 F₁ := by
    rw [select_eq, hpv0]
    split_ifs with hj0
    · exact ((h0.mono_mem fun a ha => by rw [hm₁ a (by omega), hm a ha]).mono (by omega))
    · have h := hv.2.2 ⟨j - 1, by omega⟩
      rw [show V + 1 + (j - 1) = V + j by omega, ← hm _ (by omega), hT] at h
      exact (h.mono_mem fun a ha => by rw [hm₁ a (by omega), hm a ha]).mono (by omega)
  have hb₂ : ratBits pv0 + ratBits (cycZetaPow d t ⟨d.totient - 1, by omega⟩ * cyc d j) ≤ 2 * zb d := by
    have h₁ : ratBits pv0 ≤ zb d := by
      rw [hpv0]
      split_ifs
      · exact ratBits_zero_le d
      · exact ratBits_zeta_le d t _
    have h₂ := ratBits_prod_le d t ⟨d.totient - 1, by omega⟩ j
    unfold cyc
    omega
  have hd₂ : ratDigits w pv0 + ratDigits w (cycZetaPow d t ⟨d.totient - 1, by omega⟩ * cyc d j) ≤ 2 * zb d := by
    have := ratDigits_le hw pv0
    have := ratDigits_le hw (cycZetaPow d t ⟨d.totient - 1, by omega⟩ * cyc d j)
    omega
  have hAs := ratSub_alloc_mono hb₂ hd₂
  have hTs := ratSub_time_mono hb₂ hd₂
  wram_call (RatSub.exec hw (x₂.comap (natBank (k := 77) (n := 128) (by norm_num)))
    (q₁ := pv0) (q₂ := cycZetaPow d t ⟨d.totient - 1, by omega⟩ * cyc d j) (f := F₁) e₂₃ e₂₄ e₂₅
    (by show RatAt w x₂.mem (x₂.regs rPa) _ F₁; rw [e₂₁, em₂]; exact hPrev)
    (by show RatAt w x₂.mem (x₂.regs rPb) _ F₁; rw [e₂₂, em₂]; exact hR₁') (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₂ ⟨⟨hres₂, hR₂, hp₂, hq₂, hhi₂, hmem₂, -, -, -, -⟩, hout₂⟩
  have hres₂' : y₂.regs rRes = F₁ := hres₂
  obtain ⟨F₂, hF₂⟩ : ∃ F', y₂.regs rFrontier = F' := ⟨_, rfl⟩
  have hR₂' : RatAt w y₂.mem F₁ (pv0 - cycZetaPow d t ⟨d.totient - 1, by omega⟩ * cyc d j) F₂ := hF₂ ▸ hR₂
  have hhi₂' : F₂ ≤ F₁ + RatSub.alloc (ratBits pv0 +
      ratBits (cycZetaPow d t ⟨d.totient - 1, by omega⟩ * cyc d j))
      (ratDigits w pv0 + ratDigits w (cycZetaPow d t ⟨d.totient - 1, by omega⟩ * cyc d j)) := hF₂ ▸ hhi₂
  have hF₁F₂ : F₁ + 1 < F₂ := hR₂'.1
  have k₃ : ∀ r' : Fin 128, 77 ≤ r'.val → r' ≠ tmp → r' ≠ addr → r' ≠ prd → r' ≠ prv → r' ≠ frontier →
      y₂.regs r' = y.regs r' := fun r' hr' h₁ h₂ h₃ h₄ h₅ => by
    rw [hout₂ r' (natBank_ne _ hr'), g₂ r' hr' h₁ h₂ h₃ h₄ h₅, k₂ r' hr' h₁ h₂]
  have hm₂ : ∀ a < F₁, y₂.mem a = y₁.mem a := fun a ha => by rw [hmem₂ a ha, em₂]
  have y₂N : y₂.regs nv = N := by rw [k₃ nv (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide), r_N]
  have y₂ii : y₂.regs ii = j := by rw [k₃ ii (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide), hj]
  have y₂one : y₂.regs one = 1 := by rw [k₃ one (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide), r_one]
  have hfN : Fits w (N + 1 + j) := hfit.of_le (by omega)
  have hfN1 : Fits w (N + 1) := hfit.of_le (by omega)
  have hfj : Fits w (j + 1) := hfit.of_le (by omega)
  -- the value of the new coordinate
  have hval : pv0 - cycZetaPow d t ⟨d.totient - 1, by omega⟩ * cyc d j =
      cycShiftZeta (cyc d) (cycZetaPow d t) ⟨j, hlt⟩ := by
    rw [hpv0]
    unfold cycShiftZeta
    simp only
    rw [cycCoord_of_lt _ (by omega : d.totient - 1 < d.totient)]
    split_ifs with h1
    · rfl
    · rw [cycCoord_of_lt _ (by omega : j - 1 < d.totient)]
  have hmy : ∀ a < N, y₂.mem a = y.mem a := fun a ha => by rw [hm₂ a (by omega), hm₁ a (by omega)]
  wram_exec [hres₂', hF₂, y₂N, y₂ii, y₂one, hfN, hfN1, hfj]
  refine ⟨by unfold shiftTime; omega, ⟨?_, ?_, ?_, fun i hi => ?_, fun a ha => ?_,
    fun q hq h₁ h₂ h₃ h₄ h₅ h₆ => ?_⟩, by wram_simp⟩
  · rw [hN]; wram_simp; omega
  · rw [hN]; wram_simp; omega
  · rw [hN]; wram_simp; rw [hm₂ _ (by omega), hm₁ _ (by omega), hlen]
  · rw [hN]
    by_cases hij : (i : ℕ) = j
    · have hi' : i = ⟨j, hlt⟩ := Fin.ext hij
      subst hi'
      wram_simp
      refine ⟨by omega, hp₂, hq₂, ?_⟩
      rw [← hval]
      exact RatVec.ratAt_update_of_lt hR₂' (by omega) (by omega) (by omega)
    · have hi' : (i : ℕ) < j := by omega
      obtain ⟨h₁, h₂, h₃, h₄⟩ := hent i hi'
      have hP := h₄.1
      have r₀ : y₂.mem (N + 1 + i) = y.mem (N + 1 + i) := by rw [hm₂ _ (by omega), hm₁ _ (by omega)]
      have r₁ : y₂.mem (y.mem (N + 1 + i)) = y.mem (y.mem (N + 1 + i)) := by
        rw [hm₂ _ (by omega), hm₁ _ (by omega)]
      have r₂ : y₂.mem (y.mem (N + 1 + i) + 1) = y.mem (y.mem (N + 1 + i) + 1) := by
        rw [hm₂ _ (by omega), hm₁ _ (by omega)]
      wram_simp [r₀, r₁, r₂]
      refine ⟨h₁, h₂, h₃, ?_⟩
      exact RatVec.ratAt_update_of_lt ((h₄.mono_mem fun a ha => by
        rw [hm₂ a (by omega), hm₁ a (by omega)]).mono (by omega)) (by omega) (by omega) (by omega)
  · rw [hN] at ha
    wram_simp
    rw [hmy a ha, hm a ha]
  · wram_simp
    rw [k₃ q hq h₂ h₁ h₃ h₄ h₆]
    exact hreg q hq h₁ h₂ h₃ h₄ h₅ h₆

end ZTabW

end ShortestVectorLIP.WordRAM.IqsW
