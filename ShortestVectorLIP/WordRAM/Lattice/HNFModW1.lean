import ShortestVectorLIP.WordRAM.Lattice.HNF
import ShortestVectorLIP.Algorithm.HNFMod

/-!
# The Hermite normal form modulo the determinant on the word RAM, I: the column operation

The Hermite normal form modulo the determinant of `Algorithm/HNFMod.lean` (`hnfModOracle`, which
implements the cited oracle [KB79] of Lemma 1 of the paper) stores its matrices column by column
and has a single arithmetic operation on columns, `Algorithm.hnfModColOp d r q v w`: the column
`v − q w`, with the rows below `r` reduced into `[0, d)`. This file fixes the representation of
columns in word-RAM memory and implements the column operation on the word RAM, with the
multi-word integer routines of `Bignum/Int.lean` and `Bignum/IntDiv.lean`. It proves no numbered
lemma of the paper; it is the first part of the word-RAM implementation of [KB79] that replaces
the hypothesis by `hnfModCode` (`WordRAM/Lattice/HNFModW6.lean`).

## Representation

* `HnfModColAt w m p v f`: a column `v : Vector ℤ k` at `p`: the cells `p, …, p + k − 1` hold
  pointers to its entries (`IntAt`), all below `f`. Frame lemmas `HnfModColAt.mono_mem`,
  `HnfModColAt.mono`.

## The program

`HNFModColOpW.program` (62 registers; `IntMul`, `IntSub` and `IntDiv` in the bank `0, …, 44`):
the `k` pointer cells of the new column at the frontier `f`, then, for every row `s`, the integer
`v_s − q w_s` (`IntMul`, `IntSub`), reduced by `IntDiv` (the remainder) when `r < s`, at the
frontier, and its pointer in cell `f + s`. The new integers lie above the pointer cells
(`IntAbove`), so writing a pointer cell keeps them.

## Costs

For entries, multiplier and modulus at most `d` in absolute value and `K = ⌊log₂ d⌋ + 1`, the
products have at most `2 K` digits and the differences, which are at most `d (d + 1) ≤ 2 d²`, at
most `2 K + 1` bits (`log_le_of_le_two_mul_sq`). One row costs at most
`cellTime K = 1000 (K + 1)²` instructions and `cellAlloc K = 25 (K + 1)²` cells, and the column
operation at most `time k K = k (cellTime K + 5) + 10` instructions and
`alloc k K = k + k cellAlloc K` cells. The word size enters only through `2 ≤ w` and the single
`Fits` hypothesis.

## Main results

* `HNFModColOpW.exec`, `HNFModColOpW.exec_rename`: the column operation on the word RAM.
* `hnfModColOp_getElem`: the entries of `Algorithm.hnfModColOp`, indexed by natural numbers.
-/

namespace ShortestVectorLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword

variable {k : ℕ}

/-! ### Columns in memory -/

/-- A column `v` of `k` integers at `p`: the cells `p, …, p + k − 1` hold pointers to the entries
(`IntAt`), and all cells lie below `f`. -/
def HnfModColAt (w : ℕ) (m : ℕ → ℕ) (p : ℕ) (v : Vector ℤ k) (f : ℕ) : Prop :=
  p + k ≤ f ∧ ∀ (r : ℕ) (hr : r < k), IntAt w m (m (p + r)) v[r] f

section Col

variable {w : ℕ} {m m' : ℕ → ℕ} {p f : ℕ} {v : Vector ℤ k}

/-- **Frame.** A column below `f` stays valid when memory below `f` is unchanged. -/
theorem HnfModColAt.mono_mem (h : HnfModColAt w m p v f) (hm : ∀ a < f, m' a = m a) :
    HnfModColAt w m' p v f :=
  ⟨h.1, fun r hr => by
    rw [hm (p + r) (by have := h.1; omega)]
    exact (h.2 r hr).mono_mem hm⟩

/-- Raising the bound keeps a column valid. -/
theorem HnfModColAt.mono {f' : ℕ} (h : HnfModColAt w m p v f) (hf : f ≤ f') :
    HnfModColAt w m p v f' :=
  ⟨h.1.trans hf, fun r hr => (h.2 r hr).mono hf⟩

end Col

/-- The entries of the column operation, indexed by natural numbers. -/
theorem hnfModColOp_getElem (d : ℕ) (r : Fin k) (q : ℤ) (v u : Vector ℤ k) (n : ℕ) (hn : n < k) :
    (Algorithm.hnfModColOp d r q v u)[n] =
      if (r : ℕ) < n then (v[n] - q * u[n]) % (d : ℤ) else v[n] - q * u[n] := by
  simp only [Algorithm.hnfModColOp, Vector.getElem_ofFn, Fin.getElem_fin, Fin.lt_def]

/-- A bound in absolute value as a bound on the magnitude. -/
theorem hnfMod_natAbs_le_of_abs_le {a : ℤ} {d : ℕ} (h : |a| ≤ (d : ℤ)) : a.natAbs ≤ d := by
  rw [Int.abs_eq_natAbs] at h
  exact_mod_cast h

/-! ### The column operation on the word RAM -/

namespace HNFModColOpW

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
/-- The quotient of `IntDiv` (bank register `IntDiv.resq`). -/
abbrev dResq : Fin 62 := 32
/-- The remainder of `IntDiv` (bank register `IntDiv.resr`). -/
abbrev dResr : Fin 62 := 33
/-- The first factor of `IntMul` (bank register `IntMul.pa`). -/
abbrev mPa : Fin 62 := 25
/-- The second factor of `IntMul` (bank register `IntMul.pb`). -/
abbrev mPb : Fin 62 := 26
/-- The radix of `IntMul` (bank register `IntMul.beta`). -/
abbrev mBeta : Fin 62 := 27
/-- The frontier of `IntMul` (bank register `IntMul.frontier`). -/
abbrev mFrontier : Fin 62 := 28
/-- The product of `IntMul` (bank register `IntMul.res`). -/
abbrev mRes : Fin 62 := 29
/-- The minuend of `IntSub` (bank register `IntSub.pa`). -/
abbrev sPa : Fin 62 := 16
/-- The subtrahend of `IntSub` (bank register `IntSub.pb`). -/
abbrev sPb : Fin 62 := 17
/-- The radix of `IntSub` (bank register `IntSub.beta`). -/
abbrev sBeta : Fin 62 := 18
/-- The frontier of `IntSub` (bank register `IntSub.frontier`). -/
abbrev sFrontier : Fin 62 := 19
/-- The difference of `IntSub` (bank register `IntSub.res`). -/
abbrev sRes : Fin 62 := 20
/-- Input: the column `v` (preserved). -/
abbrev pv : Fin 62 := 45
/-- Input: the column `w` (preserved). -/
abbrev pw : Fin 62 := 46
/-- Input: the multiplier `q` (preserved). -/
abbrev pq : Fin 62 := 47
/-- Input: the modulus `d` (preserved). -/
abbrev pd : Fin 62 := 48
/-- Input: the row `r` (preserved). -/
abbrev rr : Fin 62 := 49
/-- Input: the number `k` of rows (preserved). -/
abbrev kk : Fin 62 := 50
/-- The radix (preserved). -/
abbrev beta : Fin 62 := 51
/-- The half width `w / 2` (preserved). -/
abbrev half : Fin 62 := 52
/-- The frontier. -/
abbrev frontier : Fin 62 := 53
/-- Output: the address of the new column. -/
abbrev res : Fin 62 := 54
/-- Constant one. -/
abbrev one : Fin 62 := 55
/-- The row counter `s`. -/
abbrev ss : Fin 62 := 56
/-- Address scratch. -/
abbrev addr : Fin 62 := 57
/-- The pointer to `w_s`. -/
abbrev pws : Fin 62 := 58
/-- The pointer to `v_s`. -/
abbrev pvs : Fin 62 := 59
/-- The pointer to `q w_s`. -/
abbrev pprod : Fin 62 := 60
/-- The pointer to the new entry. -/
abbrev val : Fin 62 := 61

/-- The new entry of row `s`: `v_s − q w_s` (`IntMul`, `IntSub`), reduced modulo `d` (`IntDiv`, the
remainder) if `r < s`. -/
def cellCompute : Code .standard 62 := ram[
  addr ← pw + ss; pws ← *addr;
  mPa ← pq; mPb ← pws; mBeta ← beta; mFrontier ← frontier;
  ⟪IntMul.program.rename (natBank (by norm_num))⟫;
  pprod ← mRes; frontier ← mFrontier;
  addr ← pv + ss; pvs ← *addr;
  sPa ← pvs; sPb ← pprod; sBeta ← beta; sFrontier ← frontier;
  ⟪IntSub.program.rename (natBank (by norm_num))⟫;
  val ← sRes; frontier ← sFrontier;
  if rr < ss then [
    dPa ← val; dPb ← pd; dBeta ← beta; dHalf ← half; dFrontier ← frontier;
    ⟪IntDiv.program.rename (natBank (by norm_num))⟫;
    val ← dResr; frontier ← dFrontier ] else [ val ← val ] ]

/-- Row `s`: the new entry and its pointer cell. -/
def cellBody : Code .standard 62 := ram[ ⟪cellCompute⟫; addr ← res + ss; *addr ← val; ss ← ss + one ]

/-- The loop over the rows. -/
def rowsLoop : Code .standard 62 := .loop (.lt ss kk) cellBody

/-- **The column operation** `v − q w`, with the rows below `r` reduced into `[0, d)`
(`Algorithm.hnfModColOp`): the pointer cells at the frontier, then every row. -/
def program : Code .standard 62 := ram[
  one ← #1; res ← frontier; frontier ← frontier + kk; ss ← #0; ⟪rowsLoop⟫ ]

/-! #### Costs -/

/-- The instruction bound of one row, for entries of bit length at most `K`. -/
def cellTime (K : ℕ) : ℕ := 1000 * (K + 1) ^ 2

/-- The cells allocated by one row. -/
def cellAlloc (K : ℕ) : ℕ := 25 * (K + 1) ^ 2

/-- The instruction bound of the column operation on `k` rows. -/
def time (k K : ℕ) : ℕ := k * (cellTime K + 5) + 10

/-- The cells allocated by the column operation: the pointer cells and the new integers. -/
def alloc (k K : ℕ) : ℕ := k + k * cellAlloc K

/-! #### Registers -/

/-- A register at or above the bank is none of the bank registers set by the program. -/
theorem bank_ne {q : Fin 62} (hq : 45 ≤ q.val) :
    q ≠ dPa ∧ q ≠ dPb ∧ q ≠ dBeta ∧ q ≠ dHalf ∧ q ≠ dFrontier ∧ q ≠ mPa ∧ q ≠ mPb ∧
      q ≠ mBeta ∧ q ≠ mFrontier ∧ q ≠ sPa ∧ q ≠ sPb ∧ q ≠ sBeta ∧ q ≠ sFrontier := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (intro h; rw [h] at hq; exact absurd hq (by decide))

/-! #### Arithmetic of the costs -/

/-- The three calls of one row fit `cellTime`. -/
theorem cell_time_le {K l₁ l₂ l₃ l₄ nb l₅ l₆ : ℕ} (h₁ : l₁ ≤ K) (h₂ : l₂ ≤ K) (h₃ : l₃ ≤ K)
    (h₄ : l₄ ≤ 2 * K) (hnb : nb ≤ 2 * K + 1) (h₅ : l₅ ≤ 2 * K + 1) (h₆ : l₆ ≤ K) :
    IntMul.time l₁ l₂ + IntSub.time l₃ l₄ + IntDiv.time nb l₅ l₆ + 30 ≤ cellTime K := by
  unfold IntMul.time IntSub.time IntDiv.time cellTime
  have e₁ : 13 * l₁ * l₂ = 13 * (l₁ * l₂) := by ring
  have e₂ : l₁ * l₂ ≤ K * K := Nat.mul_le_mul h₁ h₂
  have e₃ : nb * (70 * (l₅ + l₆) + 160) ≤ (2 * K + 1) * (210 * K + 230) :=
    Nat.mul_le_mul hnb (by omega)
  have e₄ : (2 * K + 1) * (210 * K + 230) = 420 * (K * K) + 670 * K + 230 := by ring
  have e₅ : 1000 * (K + 1) ^ 2 = 1000 * (K * K) + 2000 * K + 1000 := by ring
  omega

/-- The three calls of one row fit `cellAlloc`. -/
theorem cell_alloc_le {K l₁ l₂ l₃ l₄ nb l₅ l₆ : ℕ} (h₁ : l₁ ≤ K) (h₂ : l₂ ≤ K) (h₃ : l₃ ≤ K)
    (h₄ : l₄ ≤ 2 * K) (hnb : nb ≤ 2 * K + 1) (h₅ : l₅ ≤ 2 * K + 1) (h₆ : l₆ ≤ K) :
    IntMul.alloc l₁ l₂ + IntSub.alloc l₃ l₄ + IntDiv.alloc nb l₅ l₆ ≤ cellAlloc K := by
  unfold IntMul.alloc IntSub.alloc IntDiv.alloc cellAlloc
  have e₁ : nb * (l₅ + 2 * l₆ + 6) ≤ (2 * K + 1) * (4 * K + 7) := Nat.mul_le_mul hnb (by omega)
  have e₂ : (2 * K + 1) * (4 * K + 7) = 8 * (K * K) + 18 * K + 7 := by ring
  have e₃ : 25 * (K + 1) ^ 2 = 25 * (K * K) + 50 * K + 25 := by ring
  have e₄ : max l₃ l₄ ≤ 2 * K := max_le (by omega) h₄
  omega

/-- The digit counts of one row: the product has at most `2 K` digits, and the difference at most
`2 K + 1` bits and digits, for `K = ⌊log₂ d⌋ + 1` and entries at most `d ≥ 1`. -/
theorem cell_digits {w : ℕ} (hw : 2 ≤ w) {d K : ℕ} (hd0 : 0 < d) (hK : Nat.log 2 d + 1 = K)
    {qv a b : ℤ} (haD : a.natAbs ≤ d) (hbD : b.natAbs ≤ d) (hqD : qv.natAbs ≤ d) :
    digitLen w (qv * b).natAbs ≤ 2 * K ∧ Nat.log 2 (a - qv * b).natAbs + 1 ≤ 2 * K + 1 ∧
      digitLen w (a - qv * b).natAbs ≤ 2 * K + 1 := by
  have hlb : digitLen w b.natAbs ≤ K := hK ▸ digitLen_natAbs_le hw hbD
  have hlq : digitLen w qv.natAbs ≤ K := hK ▸ digitLen_natAbs_le hw hqD
  have hlp : digitLen w (qv * b).natAbs ≤ 2 * K := by
    rw [Int.natAbs_mul]
    have := NatMul.digitLen_mul_le hw qv.natAbs b.natAbs
    omega
  have hdiff : (a - qv * b).natAbs ≤ 2 * (d * d) := by
    have h1 : (a - qv * b).natAbs ≤ a.natAbs + (qv * b).natAbs := Int.natAbs_sub_le _ _
    rw [Int.natAbs_mul] at h1
    have h2 := Nat.mul_le_mul hqD hbD
    have h3 : d ≤ d * d := Nat.le_mul_of_pos_left d hd0
    omega
  have hlog : Nat.log 2 (a - qv * b).natAbs ≤ 2 * K := by
    have := log_le_of_le_two_mul_sq hdiff
    omega
  exact ⟨hlp, by omega, (digitLen_le_log hw _).trans (by omega)⟩

/-! #### One row -/

/-- The new entry of row `s` from `a = v_s`, `b = w_s` and the multiplier `q`: `a − q b`, reduced
modulo `d` if `r < s`. -/
def cellVal (r s d : ℕ) (q a b : ℤ) : ℤ := if r < s then (a - q * b) % (d : ℤ) else a - q * b


/-- **The new entry of one row.** For integers `a = v_s`, `b = w_s`, the multiplier `q` and the
modulus `d > 0` below the frontier `F`, all at most `d` in absolute value, `cellCompute` writes the
integer `a − q b`, reduced modulo `d` if `r < s`, at an address `≥ F` held in `val`, within
`cellTime K` instructions and `cellAlloc K` cells. -/
private theorem cellCompute_exec {w : ℕ} (hw : 2 ≤ w) {d K F r n : ℕ} (hd0 : 0 < d)
    (hK : Nat.log 2 d + 1 = K) {qv a b : ℤ} (y : Data 62) (hyrr : y.regs rr = r)
    (hyss : y.regs ss = n) (hybeta : y.regs beta = radix w) (hyhalf : y.regs half = w / 2)
    (hyF : y.regs frontier = F) {Pa Pb : ℕ} (hPa : y.mem (y.regs pv + n) = Pa)
    (hPb : y.mem (y.regs pw + n) = Pb) (hPaF : y.regs pv + n < F) (hPbF : y.regs pw + n < F)
    (ha : IntAt w y.mem Pa a F) (hb : IntAt w y.mem Pb b F)
    (hq : IntAt w y.mem (y.regs pq) qv F) (hdd : IntAt w y.mem (y.regs pd) (d : ℤ) F)
    (haD : a.natAbs ≤ d) (hbD : b.natAbs ≤ d) (hqD : qv.natAbs ≤ d)
    (hfit : Fits w (F + cellAlloc K)) :
    ∃ z, ExecWithin w cellCompute y z (cellTime K) ∧ F ≤ z.regs val ∧
      IntAt w z.mem (z.regs val) (cellVal r n d qv a b) (z.regs frontier) ∧
      F ≤ z.regs frontier ∧ z.regs frontier ≤ F + cellAlloc K ∧
      (∀ a' < F, z.mem a' = y.mem a') ∧
      ∀ q : Fin 62, 45 ≤ q.val → q ≠ addr → q ≠ pws → q ≠ pvs → q ≠ pprod → q ≠ val →
        q ≠ frontier → z.regs q = y.regs q := by
  have hla : digitLen w a.natAbs ≤ K := hK ▸ digitLen_natAbs_le hw haD
  have hlb : digitLen w b.natAbs ≤ K := hK ▸ digitLen_natAbs_le hw hbD
  have hlq : digitLen w qv.natAbs ≤ K := hK ▸ digitLen_natAbs_le hw hqD
  have hld : digitLen w (d : ℤ).natAbs ≤ K := hK ▸ digitLen_natAbs_le hw (by simp)
  obtain ⟨hlp, hnb, hldiff⟩ := cell_digits hw hd0 hK haD hbD hqD
  have hA := cell_alloc_le hlq hlb hla hlp hnb hldiff hld
  have hT := cell_time_le hlq hlb hla hlp hnb hldiff hld
  obtain ⟨Pq, hPq⟩ : ∃ p, y.regs pq = p := ⟨_, rfl⟩
  obtain ⟨Pd, hPd⟩ : ∃ p, y.regs pd = p := ⟨_, rfl⟩
  obtain ⟨Pv, hPv⟩ : ∃ p, y.regs pv = p := ⟨_, rfl⟩
  obtain ⟨Pw, hPw⟩ : ∃ p, y.regs pw = p := ⟨_, rfl⟩
  rw [hPv] at hPa hPaF
  rw [hPw] at hPb hPbF
  rw [hPq] at hq
  rw [hPd] at hdd
  have hfb : Fits w (Pw + n) := hfit.of_le (by omega)
  have hfa : Fits w (Pv + n) := hfit.of_le (by omega)
  unfold cellCompute
  wram_exec [hPw, hyss, hPb, hPq, hybeta, hyF]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
  wram_call (IntMul.exec hw (y₁.comap (natBank (k := 36) (n := 62) (by norm_num)))
    (z₁ := qv) (z₂ := b) (f := F)
    (by show y₁.regs mBeta = radix w; subst hy₁; wram_simp [hybeta])
    (by show y₁.regs mFrontier = F; subst hy₁; wram_simp [hyF])
    (by show IntAt w y₁.mem (y₁.regs mPa) qv F; rw [em₁]; subst hy₁; wram_simp [hPq]; exact hq)
    (by show IntAt w y₁.mem (y₁.regs mPb) b F; rw [em₁]; subst hy₁; wram_simp; exact hb)
    (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₂ ⟨⟨hres₂, hint₂, hhi₂, hmem₂, -, -, -⟩, hout₂⟩
  obtain ⟨F₂, hF₂⟩ : ∃ F', y₂.regs mFrontier = F' := ⟨_, rfl⟩
  replace hres₂ : y₂.regs mRes = F := hres₂
  replace hint₂ : IntAt w y₂.mem F (qv * b) F₂ := hF₂ ▸ hint₂
  replace hhi₂ : F₂ ≤ F + IntMul.alloc (digitLen w qv.natAbs) (digitLen w b.natAbs) := hF₂ ▸ hhi₂
  have hm₂ : ∀ a' < F, y₂.mem a' = y.mem a' := fun a' ha' => by rw [hmem₂ a' ha', em₁]
  have g₂ : ∀ q : Fin 62, 45 ≤ q.val → y₂.regs q = y₁.regs q := fun q hq =>
    hout₂ q (natBank_ne _ (le_trans (by norm_num) hq))
  have hFF₂ : F < F₂ := hint₂.lt
  have k₂ : y₂.regs pv = Pv ∧ y₂.regs ss = n ∧ y₂.regs beta = radix w := by
    refine ⟨?_, ?_, ?_⟩ <;> (rw [g₂ _ (by decide)]; subst hy₁; wram_simp [hPv, hyss, hybeta])
  obtain ⟨k₂pv, k₂ss, k₂beta⟩ := k₂
  have hPa₂ : y₂.mem (Pv + n) = Pa := by rw [hm₂ _ hPaF, hPa]
  wram_exec [hres₂, hF₂, k₂pv, k₂ss, hPa₂, k₂beta]
  refine WP.name fun y₃ hy₃ => ?_
  have em₃ : y₃.mem = y₂.mem := by subst hy₃; rfl
  have a₁ : y₃.regs sBeta = radix w := by subst hy₃; wram_simp [k₂beta]
  have a₂ : y₃.regs sFrontier = F₂ := by subst hy₃; wram_simp
  have a₃ : IntAt w y₃.mem (y₃.regs sPa) a F₂ := by
    rw [em₃]; subst hy₃; wram_simp
    exact (ha.mono_mem fun a' ha' => hm₂ a' ha').mono hFF₂.le
  have a₄ : IntAt w y₃.mem (y₃.regs sPb) (qv * b) F₂ := by
    rw [em₃]; subst hy₃; wram_simp; exact hint₂
  wram_call (IntSub.exec hw (y₃.comap (natBank (k := 30) (n := 62) (by norm_num)))
    (z₁ := a) (z₂ := qv * b) (f := F₂) a₁ a₂ a₃ a₄ (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₄ ⟨⟨hres₄, hint₄, hhi₄, hmem₄, -, -, -⟩, hout₄⟩
  obtain ⟨F₄, hF₄⟩ : ∃ F', y₄.regs sFrontier = F' := ⟨_, rfl⟩
  replace hres₄ : y₄.regs sRes = F₂ := hres₄
  replace hint₄ : IntAt w y₄.mem F₂ (a - qv * b) F₄ := hF₄ ▸ hint₄
  replace hhi₄ : F₄ ≤ F₂ + IntSub.alloc (digitLen w a.natAbs) (digitLen w (qv * b).natAbs) :=
    hF₄ ▸ hhi₄
  have hm₄ : ∀ a' < F₂, y₄.mem a' = y₂.mem a' := fun a' ha' => by rw [hmem₄ a' ha', em₃]
  have g₄ : ∀ q : Fin 62, 45 ≤ q.val → y₄.regs q = y₃.regs q := fun q hq =>
    hout₄ q (natBank_ne _ (le_trans (by norm_num) hq))
  have hF₂F₄ : F₂ < F₄ := hint₄.lt
  have hthru : ∀ q : Fin 62, 45 ≤ q.val → q ≠ addr → q ≠ pws → q ≠ pvs → q ≠ pprod →
      q ≠ val → q ≠ frontier → y₄.regs q = y.regs q := by
    intro q hq b₁ b₂ b₃ b₄ b₅ b₆
    obtain ⟨c₁, c₂, c₃, c₄, c₅, c₆, c₇, c₈, c₉, c₁₀, c₁₁, c₁₂, c₁₃⟩ := bank_ne hq
    rw [g₄ q hq]; subst hy₃; wram_simp
    rw [g₂ q hq]; subst hy₁; wram_simp
  have k₄rr : y₄.regs rr = r := by rw [hthru rr (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide), hyrr]
  have k₄ss : y₄.regs ss = n := by rw [hthru ss (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide), hyss]
  have k₄beta : y₄.regs beta = radix w := by rw [hthru beta (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide), hybeta]
  have k₄half : y₄.regs half = w / 2 := by rw [hthru half (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide), hyhalf]
  have k₄pd : y₄.regs pd = Pd := by rw [hthru pd (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide), hPd]
  have hm₄' : ∀ a' < F, y₄.mem a' = y.mem a' := fun a' ha' => by
    rw [hm₄ a' (by omega), hm₂ a' ha']
  by_cases hrn : r < n
  · have hd₄ : IntAt w y₄.mem Pd (d : ℤ) F₄ :=
      (hdd.mono_mem fun a' ha' => hm₄' a' ha').mono (by omega)
    wram_exec [hres₄, hF₄, k₄rr, k₄ss, hrn, k₄beta, k₄half, k₄pd]
    refine WP.name fun y₅ hy₅ => ?_
    have em₅ : y₅.mem = y₄.mem := by subst hy₅; rfl
    wram_call (IntDiv.exec hw (y₅.comap (natBank (k := 45) (n := 62) (by norm_num)))
      (z := a - qv * b) (d := (d : ℤ)) (f := F₄)
      (by show y₅.regs dBeta = radix w; subst hy₅; wram_simp [k₄beta])
      (by show y₅.regs dHalf = w / 2; subst hy₅; wram_simp [k₄half])
      (by show y₅.regs dFrontier = F₄; subst hy₅; wram_simp)
      (by show IntAt w y₅.mem (y₅.regs dPa) _ F₄; rw [em₅]; subst hy₅; wram_simp; exact hint₄)
      (by show IntAt w y₅.mem (y₅.regs dPb) _ F₄; rw [em₅]; subst hy₅; wram_simp [k₄pd]
          exact hd₄)
      (by exact_mod_cast hd0.ne') (hfit.of_le (by omega)))
      renamed (natBank_injective _) with y₆ ⟨⟨hr₆, hR₆, hQ₆, hF₆, hm₆, -, -, -, -⟩, hout₆⟩
    obtain ⟨R₆, hR₆e⟩ : ∃ p, y₆.regs dResr = p := ⟨_, rfl⟩
    obtain ⟨Q₆, hQ₆e⟩ : ∃ p, y₆.regs dResq = p := ⟨_, rfl⟩
    obtain ⟨F₆, hF₆e⟩ : ∃ F', y₆.regs dFrontier = F' := ⟨_, rfl⟩
    replace hr₆ : F₄ ≤ R₆ := hR₆e ▸ hr₆
    replace hR₆ : IntAt w y₆.mem R₆ ((a - qv * b) % (d : ℤ)) Q₆ := hR₆e ▸ hQ₆e ▸ hR₆
    replace hQ₆ : IntAt w y₆.mem Q₆ ((a - qv * b) / (d : ℤ)) F₆ := hQ₆e ▸ hF₆e ▸ hQ₆
    replace hF₆ : F₆ ≤ F₄ + IntDiv.alloc (Nat.log 2 (a - qv * b).natAbs + 1)
        (digitLen w (a - qv * b).natAbs) (digitLen w (d : ℤ).natAbs) := hF₆e ▸ hF₆
    have hm₆' : ∀ a' < F₄, y₆.mem a' = y₄.mem a' := fun a' ha' => by rw [hm₆ a' ha', em₅]
    have g₆ : ∀ q : Fin 62, 45 ≤ q.val → y₆.regs q = y₅.regs q := fun q hq =>
      hout₆ q (natBank_ne _ hq)
    have hRQ : R₆ < Q₆ := hR₆.lt
    have hQF : Q₆ < F₆ := hQ₆.lt
    wram_exec [hR₆e, hF₆e]
    refine ⟨by wram_simp; omega, ?_, by wram_simp; omega, by wram_simp; omega,
      fun a' ha' => ?_, fun q hq b₁ b₂ b₃ b₄ b₅ b₆ => ?_⟩
    · wram_simp
      rw [cellVal, ite_eq_left hrn]
      exact hR₆.mono hQF.le
    · wram_simp
      rw [hm₆' a' (by omega), hm₄' a' ha']
    · obtain ⟨c₁, c₂, c₃, c₄, c₅, c₆, c₇, c₈, c₉, c₁₀, c₁₁, c₁₂, c₁₃⟩ := bank_ne hq
      wram_simp
      rw [g₆ q hq]
      subst hy₅
      wram_simp
      exact hthru q hq b₁ b₂ b₃ b₄ b₅ b₆
  · wram_exec [hres₄, hF₄, k₄rr, k₄ss, hrn]
    refine ⟨by wram_simp; omega, ?_, by wram_simp; omega, by wram_simp; omega,
      fun a' ha' => ?_, fun q hq b₁ b₂ b₃ b₄ b₅ b₆ => ?_⟩
    · wram_simp
      rw [cellVal, ite_eq_right hrn]
      exact hint₄
    · wram_simp
      exact hm₄' a' ha'
    · wram_simp
      exact hthru q hq b₁ b₂ b₃ b₄ b₅ b₆

/-! #### The loop over the rows -/

/-- The registers written by the loop over the rows. -/
def loopRegs : List (Fin 62) := [ss, addr, pws, pvs, pprod, val, frontier]

/-- The registers at or above the bank, other than those of `loopRegs`, are those of `x₀`. -/
def Frozen (x₀ y : Data 62) : Prop :=
  ∀ q : Fin 62, 45 ≤ q.val → q ∉ loopRegs → y.regs q = x₀.regs q

/-- The invariant of the loop over the rows: after `n` rows, the pointer cells `R + s`, `s < n`,
of the new column `col` point to new integers above the pointer cells. -/
def RowsInv (w : ℕ) (col : Vector ℤ k) (R E : ℕ) (M₀ : ℕ → ℕ) (x₀ : Data 62) (n : ℕ)
    (y : Data 62) : Prop :=
  Frozen x₀ y ∧ R + k ≤ y.regs frontier ∧ y.regs frontier ≤ R + k + n * E ∧
    (∀ a < R, y.mem a = M₀ a) ∧
    ∀ (s : ℕ) (hs : s < k), s < n →
      IntAbove w y.mem (y.mem (R + s)) col[s] (R + k) (y.regs frontier)

/-- **One row**: the new entry and its pointer cell keep the invariant. -/
private theorem cell_step {w : ℕ} (hw : 2 ≤ w) {d K R : ℕ} (hd0 : 0 < d)
    (hK : Nat.log 2 d + 1 = K) {r : Fin k} {qv : ℤ} {v u : Vector ℤ k} {M₀ : ℕ → ℕ}
    {x₀ : Data 62} (hx₀rr : x₀.regs rr = r) (hx₀res : x₀.regs res = R)
    (hx₀one : x₀.regs one = 1) (hx₀beta : x₀.regs beta = radix w)
    (hx₀half : x₀.regs half = w / 2)
    (hv : HnfModColAt w M₀ (x₀.regs pv) v R) (hu : HnfModColAt w M₀ (x₀.regs pw) u R)
    (hq : IntAt w M₀ (x₀.regs pq) qv R) (hdd : IntAt w M₀ (x₀.regs pd) (d : ℤ) R)
    (hvD : ∀ (s : ℕ) (hs : s < k), v[s].natAbs ≤ d)
    (huD : ∀ (s : ℕ) (hs : s < k), u[s].natAbs ≤ d) (hqD : qv.natAbs ≤ d)
    (hfit : Fits w (R + k + k * cellAlloc K)) (y : Data 62)
    (hy : RowsInv w (Algorithm.hnfModColOp d r qv v u) R (cellAlloc K) M₀ x₀ (y.regs ss) y)
    (hn : y.regs ss < k) :
    ∃ z, ExecWithin w cellBody y z (cellTime K + 3) ∧
      RowsInv w (Algorithm.hnfModColOp d r qv v u) R (cellAlloc K) M₀ x₀ (y.regs ss + 1) z ∧
      z.regs ss = y.regs ss + 1 := by
  obtain ⟨hfz, hRk, hyF, hyM, hdone⟩ := hy
  obtain ⟨n, hnv⟩ : ∃ n, y.regs ss = n := ⟨_, rfl⟩
  rw [hnv] at hn hyF hdone ⊢
  obtain ⟨Fy, hFy⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
  rw [hFy] at hRk hyF hdone
  have hyrr : y.regs rr = r := (hfz rr (by decide) (by decide)).trans hx₀rr
  have hyres : y.regs res = R := (hfz res (by decide) (by decide)).trans hx₀res
  have hyone : y.regs one = 1 := (hfz one (by decide) (by decide)).trans hx₀one
  have hybeta : y.regs beta = radix w := (hfz beta (by decide) (by decide)).trans hx₀beta
  have hyhalf : y.regs half = w / 2 := (hfz half (by decide) (by decide)).trans hx₀half
  have hypv : y.regs pv = x₀.regs pv := hfz pv (by decide) (by decide)
  have hypw : y.regs pw = x₀.regs pw := hfz pw (by decide) (by decide)
  have hypq : y.regs pq = x₀.regs pq := hfz pq (by decide) (by decide)
  have hypd : y.regs pd = x₀.regs pd := hfz pd (by decide) (by decide)
  have hRF : R ≤ Fy := by omega
  have hint : ∀ {P : ℕ} {z : ℤ}, IntAt w M₀ P z R → IntAt w y.mem P z Fy :=
    fun h => (h.mono_mem hyM).mono hRF
  have hpvn : x₀.regs pv + n < R := by have := hv.1; omega
  have hpwn : x₀.regs pw + n < R := by have := hu.1; omega
  have hnext : (n + 1) * cellAlloc K ≤ k * cellAlloc K := Nat.mul_le_mul_right _ hn
  have hstep : (n + 1) * cellAlloc K = n * cellAlloc K + cellAlloc K := by ring
  have hfRn : Fits w (R + n) := hfit.of_le (by omega)
  have hfn : Fits w (n + 1) := hfit.of_le (by omega)
  unfold cellBody
  refine WP.exists_execWithin (WP.seq ?_)
  wram_call (cellCompute_exec hw hd0 hK (qv := qv) (a := v[n]) (b := u[n]) y hyrr hnv hybeta
    hyhalf hFy (Pa := M₀ (x₀.regs pv + n)) (Pb := M₀ (x₀.regs pw + n))
    (by rw [hypv, hyM _ hpvn]) (by rw [hypw, hyM _ hpwn]) (by rw [hypv]; omega)
    (by rw [hypw]; omega) (hint (hv.2 n hn)) (hint (hu.2 n hn)) (by rw [hypq]; exact hint hq)
    (by rw [hypd]; exact hint hdd) (hvD n hn) (huD n hn) hqD (hfit.of_le (by omega)))
    with z₁ ⟨hval₁, hint₁, hF₁, hF₁', hm₁, hr₁⟩
  obtain ⟨P₁, hP₁⟩ : ∃ p, z₁.regs val = p := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁e⟩ : ∃ F, z₁.regs frontier = F := ⟨_, rfl⟩
  rw [hP₁, hF₁e] at hint₁
  rw [hP₁] at hval₁
  rw [hF₁e] at hF₁ hF₁'
  have hthr : ∀ q : Fin 62, 45 ≤ q.val → q ∉ loopRegs → z₁.regs q = y.regs q := by
    intro q hq hS
    have hS' := hS
    simp only [loopRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hS'
    obtain ⟨-, b₁, b₂, b₃, b₄, b₅, b₆⟩ := hS'
    exact hr₁ q hq b₁ b₂ b₃ b₄ b₅ b₆
  have k₁res : z₁.regs res = R := by rw [hthr res (by decide) (by decide), hyres]
  have k₁ss : z₁.regs ss = n := by
    rw [hr₁ ss (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), hnv]
  have k₁one : z₁.regs one = 1 := by rw [hthr one (by decide) (by decide), hyone]
  have hval : (Algorithm.hnfModColOp d r qv v u)[n] = cellVal r n d qv v[n] u[n] :=
    hnfModColOp_getElem d r qv v u n hn
  wram_exec [k₁res, k₁ss, hP₁, k₁one]
  refine ⟨⟨fun q hq hS => ?_, by wram_simp; omega, by wram_simp; omega,
    fun a ha => ?_, fun s hs hsn => ?_⟩, by wram_simp⟩
  · have hS' := hS
    simp only [loopRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hS'
    obtain ⟨b₀, b₁, -, -, -, -, -⟩ := hS'
    wram_simp
    rw [hthr q hq hS, hfz q hq hS]
  · wram_simp
    rw [hm₁ a (by omega), hyM a ha]
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hsn with hlt | rfl
    · have h := hdone s hs hlt
      rw [← hm₁ (R + s) (by omega)] at h
      have h' := ((h.mono_mem fun a ha => hm₁ a ha).mono hF₁).update_of_lt
        (a := R + n) (v := P₁) (by omega)
      wram_simp [hF₁e]
      exact h'
    · have h' : IntAbove w (Function.update z₁.mem (R + s) P₁) P₁
          (Algorithm.hnfModColOp d r qv v u)[s] (R + k) F₁ :=
        IntAbove.update_of_lt ⟨by omega, by rw [hval]; exact hint₁⟩ (by omega)
      wram_simp [hF₁e]
      exact h'

/-! #### The column operation -/

/-- **The column operation on the word RAM.** For columns `v` at `pv` and `w` at `pw`, a
multiplier `q` at `pq` and the modulus `d > 0` at `pd`, all below the frontier `f` and with all
entries at most `d` in absolute value, and a row `r` in `rr`, the program writes the column
`Algorithm.hnfModColOp d r q v w` (`v − q w`, the rows below `r` reduced into `[0, d)`) at `f`,
within `time k K` instructions and `alloc k K` cells, `K = ⌊log₂ d⌋ + 1`. Memory below `f` and the
input registers are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 62) {d f : ℕ} {r : Fin k} {qv : ℤ}
    {v u : Vector ℤ k} (hd0 : 0 < d) (hbeta : x.regs beta = radix w)
    (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f) (hk : x.regs kk = k)
    (hr : x.regs rr = r) (hv : HnfModColAt w x.mem (x.regs pv) v f)
    (hu : HnfModColAt w x.mem (x.regs pw) u f) (hq : IntAt w x.mem (x.regs pq) qv f)
    (hdd : IntAt w x.mem (x.regs pd) (d : ℤ) f)
    (hvD : ∀ (s : ℕ) (hs : s < k), v[s].natAbs ≤ d)
    (huD : ∀ (s : ℕ) (hs : s < k), u[s].natAbs ≤ d) (hqD : qv.natAbs ≤ d)
    (hfit : Fits w (f + alloc k (Nat.log 2 d + 1))) :
    ∃ y, ExecWithin w program x y (time k (Nat.log 2 d + 1)) ∧ y.regs res = f ∧
      HnfModColAt w y.mem f (Algorithm.hnfModColOp d r qv v u) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc k (Nat.log 2 d + 1) ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs beta = radix w ∧ y.regs half = w / 2 ∧
      y.regs kk = k ∧ y.regs rr = r ∧ y.regs pv = x.regs pv ∧ y.regs pw = x.regs pw ∧
      y.regs pq = x.regs pq ∧ y.regs pd = x.regs pd := by
  obtain ⟨K, hK⟩ : ∃ K, Nat.log 2 d + 1 = K := ⟨_, rfl⟩
  rw [hK] at hfit ⊢
  unfold alloc at hfit ⊢
  have h1 : Fits w 1 := fits_one (by omega)
  have hfk : Fits w (f + k) := hfit.of_le (by omega)
  unfold program
  wram_exec [hf, hk]
  refine WP.name fun x₀ hx₀ => ?_
  have e : x₀.regs one = 1 ∧ x₀.regs res = f ∧ x₀.regs frontier = f + k ∧ x₀.regs ss = 0 ∧
      x₀.regs rr = r ∧ x₀.regs kk = k ∧ x₀.regs beta = radix w ∧ x₀.regs half = w / 2 ∧
      x₀.regs pv = x.regs pv ∧ x₀.regs pw = x.regs pw ∧ x₀.regs pq = x.regs pq ∧
      x₀.regs pd = x.regs pd := by
    subst hx₀
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      wram_simp [hf, hk, hr, hbeta, hhalf]
  obtain ⟨e₁, e₂, e₃, e₄, e₅, e₆, e₇, e₈, e₉, e₁₀, e₁₁, e₁₂⟩ := e
  have em₀ : x₀.mem = x.mem := by subst hx₀; rfl
  have hI : RowsInv w (Algorithm.hnfModColOp d r qv v u) f (cellAlloc K) x.mem x₀
      (x₀.regs ss) x₀ := by
    rw [e₄]
    refine ⟨fun _ _ _ => rfl, by rw [e₃], by rw [e₃]; omega, fun a _ => by rw [em₀],
      fun s _ hs => absurd hs (Nat.not_lt_zero _)⟩
  obtain ⟨y, hy, hyI, -⟩ := ExecWithin.loop_count (index := ss) (limit := kk) (N := k)
    (T := cellTime K + 3) (body := cellBody)
    (fun n y => RowsInv w (Algorithm.hnfModColOp d r qv v u) f (cellAlloc K) x.mem x₀ n y)
    (fun y hy => (hy.1 kk (by decide) (by decide)).trans e₆)
    (fun y hy hn => cell_step hw hd0 hK e₅ e₂ e₁ e₇ e₈ (by rw [e₉]; exact hv)
      (by rw [e₁₀]; exact hu) (by rw [e₁₁]; exact hq) (by rw [e₁₂]; exact hdd) hvD huD hqD
      (hfit.of_le (by omega)) y hy hn)
    (by omega) hI
  rw [e₄, Nat.sub_zero] at hy
  refine WP.of_execWithin hy ?_
  obtain ⟨hyfz, hyRk, hyF, hyM, hydone⟩ := hyI
  have k : y.regs res = f ∧ y.regs beta = radix w ∧ y.regs half = w / 2 ∧ y.regs kk = k ∧
      y.regs rr = r ∧ y.regs pv = x.regs pv ∧ y.regs pw = x.regs pw ∧
      y.regs pq = x.regs pq ∧ y.regs pd = x.regs pd := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [hyfz _ (by decide) (by decide)]
    exacts [e₂, e₇, e₈, e₆, e₅, e₉, e₁₀, e₁₁, e₁₂]
  obtain ⟨k₁, k₂, k₃, k₄, k₅, k₆, k₇, k₈, k₉⟩ := k
  have ht : k * (cellTime K + 3 + 2) = k * (cellTime K + 5) := by ring
  refine ⟨by unfold time; omega, k₁, ⟨hyRk, fun s hs => (hydone s hs hs).2⟩, by omega,
    by omega, hyM, k₂, k₃, k₄, k₅, k₆, k₇, k₈, k₉⟩

/-- `HNFModColOpW.exec` on renamed registers. -/
theorem exec_rename {r' w : ℕ} (g : Fin 62 → Fin r') (hg : g.Injective) (hw : 2 ≤ w)
    (x : Data r') {d f : ℕ} {r : Fin k} {qv : ℤ} {v u : Vector ℤ k} (hd0 : 0 < d)
    (hbeta : x.regs (g beta) = radix w) (hhalf : x.regs (g half) = w / 2)
    (hf : x.regs (g frontier) = f) (hk : x.regs (g kk) = k) (hr : x.regs (g rr) = r)
    (hv : HnfModColAt w x.mem (x.regs (g pv)) v f)
    (hu : HnfModColAt w x.mem (x.regs (g pw)) u f) (hq : IntAt w x.mem (x.regs (g pq)) qv f)
    (hdd : IntAt w x.mem (x.regs (g pd)) (d : ℤ) f)
    (hvD : ∀ (s : ℕ) (hs : s < k), v[s].natAbs ≤ d)
    (huD : ∀ (s : ℕ) (hs : s < k), u[s].natAbs ≤ d) (hqD : qv.natAbs ≤ d)
    (hfit : Fits w (f + alloc k (Nat.log 2 d + 1))) :
    ∃ y, ExecWithin w (program.rename g) x y (time k (Nat.log 2 d + 1)) ∧ y.regs (g res) = f ∧
      HnfModColAt w y.mem f (Algorithm.hnfModColOp d r qv v u) (y.regs (g frontier)) ∧
      f ≤ y.regs (g frontier) ∧ y.regs (g frontier) ≤ f + alloc k (Nat.log 2 d + 1) ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs (g beta) = radix w ∧ y.regs (g half) = w / 2 ∧
      y.regs (g kk) = k ∧ y.regs (g rr) = r ∧ y.regs (g pv) = x.regs (g pv) ∧
      y.regs (g pw) = x.regs (g pw) ∧ y.regs (g pq) = x.regs (g pq) ∧
      y.regs (g pd) = x.regs (g pd) ∧ ∀ j, (∀ i, g i ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, h₁₃⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hd0 hbeta hhalf hf hk hr hv hu hq hdd hvD huD
      hqD hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, h₁₃, hframe⟩

end HNFModColOpW

end ShortestVectorLIP.WordRAM
