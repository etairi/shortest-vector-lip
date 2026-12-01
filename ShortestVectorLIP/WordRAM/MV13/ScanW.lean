import ShortestVectorLIP.WordRAM.MV13.Basic
import ShortestVectorLIP.WordRAM.MV13.CvppF

/-!
# [MV13] on the word RAM: the scan of Algorithm 1

The scan `argmax_{v ∈ cV} 2⟨t, v⟩/‖v‖²` of the Voronoi cell algorithm of Micciancio–Voulgaris
(Algorithm 1, `MV13.argmaxZ`) on the word RAM, in the integer form `MV13W.scanF` of `CvppF.lean`:
`ScanW.program` (`110` registers; `LLLDotW`, `IntMul`, `IntCmp` and `IntAdd` in the bank
`0, …, 79`) folds over the records of a list `W` (`VNListAt`) with the state `(D, Q, v)` (integers
`D`, `Q` and a vector `v`, from `(0, 1, 0)`): for the entry `u` it computes `d = ⟨t, u⟩`
(`LLLDotW`), `q = S‖u‖²` (the squared norm is stored in the record), `D q` and `d Q` (`IntMul`),
and takes `(d, q, u)` iff `D q < d Q` (`IntCmp`). At the end it computes `2D` and compares it with
`Q`, the test `2D/Q ≤ 1` of `CVPP2` and `CVPP`. It proves no numbered lemma of the paper.

The scale `S` is an input integer; for `S > 0` the result is the scan of `W.map (S • ·)`
(`scan_argmaxZ`). All integers are bounded by the squared norms (`ScanState.bounds`), so every
arithmetic routine runs on at most `3b + 1` digits when `‖t‖², ‖u‖² < 2ᵇ` and `0 ≤ S ≤ 2ᵇ`.
-/

namespace ShortestVectorLIP.WordRAM.MV13W

open Cslib.WordRAM Cslib.WordRAM.Multiword ShortestVectorLIP.WordRAM ShortestVectorLIP.MV13

/-- Registers at or above `c` differ from registers below `c`. -/
theorem scan_fin_ne {n c : ℕ} {j i : Fin n} (hj : c ≤ j.val) (hi : i.val < c) : j ≠ i :=
  fun h => by rw [h] at hj; omega

/-- An integer product below a power of two. -/
theorem scan_natAbs_mul_lt {x y : ℤ} {a c : ℕ} (hx : x.natAbs < 2 ^ a) (hy : y.natAbs ≤ 2 ^ c) :
    (x * y).natAbs < 2 ^ (a + c) := by
  rw [Int.natAbs_mul, pow_add]
  rcases Nat.eq_zero_or_pos y.natAbs with h0 | hpos
  · rw [h0, Nat.mul_zero]; positivity
  · calc x.natAbs * y.natAbs ≤ x.natAbs * 2 ^ c := Nat.mul_le_mul_left _ hy
      _ < 2 ^ a * 2 ^ c := Nat.mul_lt_mul_of_pos_right hx (by positivity)

namespace ScanW

/-! ### Registers -/

/-- The radix of `LLLDotW` (bank register `LLLDotW.beta`). -/
abbrev dBeta : Fin 110 := 57
/-- The frontier of `LLLDotW` (bank register `LLLDotW.frontier`). -/
abbrev dFrontier : Fin 110 := 59
/-- The result of `LLLDotW` (bank register `LLLDotW.res`). -/
abbrev dRes : Fin 110 := 60
/-- The first vector of `LLLDotW` (bank register `LLLDotW.pa`). -/
abbrev dPa : Fin 110 := 64
/-- The second vector of `LLLDotW` (bank register `LLLDotW.pb`). -/
abbrev dPb : Fin 110 := 65
/-- The length of `LLLDotW` (bank register `LLLDotW.len`). -/
abbrev dLen : Fin 110 := 66
/-- The accumulator of `LLLDotW` (bank register `LLLDotW.acc`). -/
abbrev dAcc : Fin 110 := 67
/-- The first factor of `IntMul` (bank register `IntMul.pa`). -/
abbrev mPa : Fin 110 := 25
/-- The second factor of `IntMul` (bank register `IntMul.pb`). -/
abbrev mPb : Fin 110 := 26
/-- The radix of `IntMul` (bank register `IntMul.beta`). -/
abbrev mBeta : Fin 110 := 27
/-- The frontier of `IntMul` (bank register `IntMul.frontier`). -/
abbrev mFrontier : Fin 110 := 28
/-- The result of `IntMul` (bank register `IntMul.res`). -/
abbrev mRes : Fin 110 := 29
/-- The first operand of `IntCmp` (bank register `IntCmp.pa`). -/
abbrev cPa : Fin 110 := 12
/-- The second operand of `IntCmp` (bank register `IntCmp.pb`). -/
abbrev cPb : Fin 110 := 13
/-- The answer of `IntCmp` (bank register `IntCmp.ord`). -/
abbrev cOrd : Fin 110 := 14
/-- The first summand of `IntAdd` (bank register `IntAdd.pa`). -/
abbrev aPa : Fin 110 := 16
/-- The second summand of `IntAdd` (bank register `IntAdd.pb`). -/
abbrev aPb : Fin 110 := 17
/-- The radix of `IntAdd` (bank register `IntAdd.beta`). -/
abbrev aBeta : Fin 110 := 18
/-- The frontier of `IntAdd` (bank register `IntAdd.frontier`). -/
abbrev aFrontier : Fin 110 := 19
/-- The result of `IntAdd` (bank register `IntAdd.res`). -/
abbrev aRes : Fin 110 := 20
/-- Input: the list `W` (`VNListAt`; preserved). -/
abbrev pw : Fin 110 := 80
/-- Input: the length of `W` (preserved). -/
abbrev nw : Fin 110 := 81
/-- Input: the target `t` (`PVecAt`; preserved). -/
abbrev pt : Fin 110 := 82
/-- Input: the scale `S` (`IntAt`; preserved). -/
abbrev ps : Fin 110 := 83
/-- Input: the integer `0` (preserved). -/
abbrev pz : Fin 110 := 84
/-- Input: the integer `1` (preserved). -/
abbrev p1 : Fin 110 := 85
/-- Input: the zero vector of length `m` (preserved). -/
abbrev pzv : Fin 110 := 86
/-- Input: the length `m` of the vectors (preserved). -/
abbrev len : Fin 110 := 87
/-- The radix (preserved). -/
abbrev beta : Fin 110 := 88
/-- The frontier. -/
abbrev frontier : Fin 110 := 89
/-- Output: the integer `D` of the state. -/
abbrev bd : Fin 110 := 90
/-- Output: the integer `Q` of the state. -/
abbrev bq : Fin 110 := 91
/-- Output: the vector `v` of the state. -/
abbrev bv : Fin 110 := 92
/-- Output: the integer `2D`. -/
abbrev d2 : Fin 110 := 93
/-- Output: `0`, `1`, `2` for `2D < Q`, `2D = Q`, `2D > Q`. -/
abbrev ord : Fin 110 := 94
/-- The index of the entry. -/
abbrev idx : Fin 110 := 95
/-- Constant one. -/
abbrev one : Fin 110 := 96
/-- Address scratch. -/
abbrev addr : Fin 110 := 97
/-- The record of the entry. -/
abbrev rcd : Fin 110 := 98
/-- The vector `u` of the entry. -/
abbrev vec : Fin 110 := 99
/-- The squared norm of the entry. -/
abbrev nrm : Fin 110 := 100
/-- The integer `d = ⟨t, u⟩`. -/
abbrev dd : Fin 110 := 101
/-- The integer `q = S‖u‖²`. -/
abbrev qq : Fin 110 := 102
/-- The integer `D q`. -/
abbrev lhs : Fin 110 := 103
/-- The integer `d Q`. -/
abbrev rhs : Fin 110 := 104
/-- Scratch (the empty alternative). -/
abbrev nop : Fin 110 := 105

/-! ### Costs -/

/-- The digit bound of the integers of a scan, for squared norms below `2 ^ b`. -/
def digB (b : ℕ) : ℕ := 3 * b + 1

/-- The instruction (and cell) bound of a product of integers of at most `L` digits. -/
def mulT (L : ℕ) : ℕ := IntMul.time L L + 7

/-- The instruction bound of a comparison of integers of at most `L` digits. -/
def cmpT (L : ℕ) : ℕ := IntCmp.time L L + 3

/-- The instruction (and cell) bound of the fetch of an entry and its dot product with `t`. -/
def dotT (m b : ℕ) : ℕ := LLLVec.time m (b + 2) + 15

/-- The instruction (and cell) bound of one entry. -/
def bodyTime (m b : ℕ) : ℕ := dotT m b + 3 * mulT (digB b) + cmpT (digB b) + 20

/-- **The instruction (and cell) bound of the scan** of `N` entries of length `m`, for squared
norms below `2 ^ b`. -/
def time (m N b : ℕ) : ℕ :=
  N * (bodyTime m b + 2) + IntAdd.time (digB b) (digB b) + cmpT (digB b) + 30

/-- The cells of `LLLVec` are at most its instructions. -/
theorem lllVec_alloc_le_time (N K : ℕ) : LLLVec.alloc N K ≤ LLLVec.time N K := by
  unfold LLLVec.alloc LLLVec.time LLLVec.cellAlloc LLLVec.cellTime
  have : 5 * (K + 1) ≤ 150 * (K + 1) ^ 2 + 5 := by nlinarith
  calc N * (5 * (K + 1)) ≤ N * (150 * (K + 1) ^ 2 + 5) := Nat.mul_le_mul_left _ this
    _ ≤ N * (150 * (K + 1) ^ 2 + 5) + 5 := Nat.le_add_right _ _

/-- `IntMul.time` is monotone. -/
theorem intMul_time_le {la lb L : ℕ} (ha : la ≤ L) (hb : lb ≤ L) :
    IntMul.time la lb ≤ IntMul.time L L := by
  unfold IntMul.time
  have h1 : 13 * la * lb ≤ 13 * L * L := Nat.mul_le_mul (Nat.mul_le_mul_left _ ha) hb
  omega

/-- The cells of `IntMul` are at most its instruction bound. -/
theorem intMul_alloc_le {la lb L : ℕ} (ha : la ≤ L) (hb : lb ≤ L) :
    IntMul.alloc la lb ≤ IntMul.time L L := by
  unfold IntMul.alloc IntMul.time
  omega

/-- `IntCmp.time` is monotone. -/
theorem intCmp_time_le {la lb L : ℕ} (ha : la ≤ L) (hb : lb ≤ L) :
    IntCmp.time la lb ≤ IntCmp.time L L := by
  unfold IntCmp.time
  omega

/-- `IntAdd.time` is monotone. -/
theorem intAdd_time_le {la lb L : ℕ} (ha : la ≤ L) (hb : lb ≤ L) :
    IntAdd.time la lb ≤ IntAdd.time L L := by
  unfold IntAdd.time
  omega

/-- The cells of `IntAdd` are at most its instruction bound. -/
theorem intAdd_alloc_le {la lb L : ℕ} (ha : la ≤ L) (hb : lb ≤ L) :
    IntAdd.alloc la lb ≤ IntAdd.time L L := by
  unfold IntAdd.alloc IntAdd.time
  have : max la lb ≤ L := max_le ha hb
  omega

/-! ### A product in the bank -/

/-- `IntMul` in the bank on the integers at `a` and `b`; the address of the product goes to `d`. -/
def mulCall (a b d : Fin 110) : Code .standard 110 := ram[
  mPa ← a; mPb ← b; mBeta ← beta; mFrontier ← frontier;
  ⟪IntMul.program.rename (natBank (by norm_num))⟫;
  frontier ← mFrontier; d ← mRes ]

/-- **A product in the bank.** For integers `z₁` at `A` (in register `a`) and `z₂` at `B` (in
`b`) below the frontier `F`, of at most `L` digits, `mulCall a b d` writes `z₁ z₂` at `F`, leaves
`F` in `d` and advances the frontier, within `mulT L` instructions and cells. Registers from `80` on
other than `frontier` and `d` are unchanged. -/
theorem mulCall_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 110) {a b d : Fin 110}
    (hb : 80 ≤ b.val) (hdf : d ≠ frontier) {A B F L : ℕ} {z₁ z₂ : ℤ}
    (hbeta : x.regs beta = radix w) (hf : x.regs frontier = F) (hA : x.regs a = A)
    (hB : x.regs b = B) (h₁ : IntAt w x.mem A z₁ F) (h₂ : IntAt w x.mem B z₂ F)
    (hL₁ : digitLen w z₁.natAbs ≤ L) (hL₂ : digitLen w z₂.natAbs ≤ L)
    (hfit : Fits w (F + mulT L)) :
    ∃ y, ExecWithin w (mulCall a b d) x y (mulT L) ∧ y.regs d = F ∧
      IntAt w y.mem F (z₁ * z₂) (y.regs frontier) ∧ F < y.regs frontier ∧
      y.regs frontier ≤ F + mulT L ∧ (∀ c < F, y.mem c = x.mem c) ∧
      ∀ q : Fin 110, 80 ≤ q.val → q ≠ frontier → q ≠ d → y.regs q = x.regs q := by
  have hbm : b ≠ mPa := scan_fin_ne hb (by decide)
  have hfd : frontier ≠ d := fun h => hdf h.symm
  have hal := intMul_alloc_le hL₁ hL₂
  have htl := intMul_time_le hL₁ hL₂
  unfold mulCall
  wram_exec [hA, hB, hbeta, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  wram_call (IntMul.exec_rename (natBank (k := 36) (n := 110) (by norm_num)) (natBank_injective _)
    hw x₁ (z₁ := z₁) (z₂ := z₂) (f := F)
    (by subst hx₁; wram_simp [hbeta]) (by subst hx₁; wram_simp [hf])
    (by subst hx₁; wram_simp; exact h₁) (by subst hx₁; wram_simp; exact h₂)
    (hfit.of_le (by unfold mulT at *; omega)))
    with y₁ ⟨hres₁, hint₁, hhi₁, hm₁, -, -, -, hout₁⟩
  obtain ⟨F₁, hF₁⟩ : ∃ g, y₁.regs mFrontier = g := ⟨_, rfl⟩
  have hres₁' : y₁.regs mRes = F := hres₁
  have hint₁' : IntAt w y₁.mem F (z₁ * z₂) F₁ := hF₁ ▸ hint₁
  have hhi₁' : F₁ ≤ F + IntMul.alloc (digitLen w z₁.natAbs) (digitLen w z₂.natAbs) := hF₁ ▸ hhi₁
  have hlt₁ : F < F₁ := hint₁'.lt
  wram_exec [hF₁, hres₁']
  refine ⟨by unfold mulT; omega, by wram_simp, by wram_simp; exact hint₁', by wram_simp; omega,
    by wram_simp; unfold mulT; omega, fun c hc => by wram_simp; rw [hm₁ c hc, em₁],
    fun q hq h₁ h₂ => ?_⟩
  wram_simp
  rw [hout₁ q (natBank_ne _ (by omega))]
  have n₁ : q ≠ mPa := scan_fin_ne hq (by decide)
  have n₂ : q ≠ mPb := scan_fin_ne hq (by decide)
  have n₃ : q ≠ mBeta := scan_fin_ne hq (by decide)
  have n₄ : q ≠ mFrontier := scan_fin_ne hq (by decide)
  subst hx₁; wram_simp

/-! ### A comparison in the bank -/

/-- `IntCmp` in the bank on the integers at `a` and `b`; the answer is left in `cOrd`. -/
def cmpCall (a b : Fin 110) : Code .standard 110 := ram[
  cPa ← a; cPb ← b; ⟪IntCmp.program.rename (natBank (by norm_num))⟫ ]

/-- **A comparison in the bank.** For integers `z₁` at `A` (in `a`) and `z₂` at `B` (in `b`) below
an address `F` that fits a word, of at most `L` digits, `cmpCall a b` leaves `0`, `1`, `2` in
`cOrd` for `z₁ < z₂`, `z₁ = z₂`, `z₁ > z₂`, within `cmpT L` instructions. Memory and the registers
from `80` on are unchanged. -/
theorem cmpCall_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 110) {a b : Fin 110} (hb : 80 ≤ b.val)
    {A B F L : ℕ} {z₁ z₂ : ℤ} (hA : x.regs a = A) (hB : x.regs b = B)
    (h₁ : IntAt w x.mem A z₁ F) (h₂ : IntAt w x.mem B z₂ F)
    (hL₁ : digitLen w z₁.natAbs ≤ L) (hL₂ : digitLen w z₂.natAbs ≤ L) (hfit : Fits w F) :
    ∃ y, ExecWithin w (cmpCall a b) x y (cmpT L) ∧
      y.regs cOrd = (if z₁ < z₂ then 0 else if z₁ = z₂ then 1 else 2) ∧ y.mem = x.mem ∧
      ∀ q : Fin 110, 80 ≤ q.val → y.regs q = x.regs q := by
  have hbm : b ≠ cPa := scan_fin_ne hb (by decide)
  have htl := intCmp_time_le hL₁ hL₂
  unfold cmpCall
  wram_exec [hA, hB]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  wram_call (IntCmp.exec_rename (natBank (k := 18) (n := 110) (by norm_num)) (natBank_injective _)
    hw x₁ (z₁ := z₁) (z₂ := z₂) (f := F)
    (by subst hx₁; wram_simp; exact h₁) (by subst hx₁; wram_simp; exact h₂) hfit)
    with y₁ ⟨hord₁, hm₁, -, -, hout₁⟩
  refine ⟨by unfold cmpT; omega, hord₁, by rw [hm₁, em₁], fun q hq => ?_⟩
  rw [hout₁ q (natBank_ne _ (by omega))]
  have n₁ : q ≠ cPa := scan_fin_ne hq (by decide)
  have n₂ : q ≠ cPb := scan_fin_ne hq (by decide)
  subst hx₁; wram_simp

/-! ### The fetch of an entry and its dot product with the target -/

/-- Fetch the record of the entry `idx` of `W` (its vector and squared norm) and compute
`⟨t, u⟩` with `LLLDotW` in the bank. -/
def fetchDot : Code .standard 110 := ram[
  addr ← pw + idx; rcd ← *addr; vec ← *rcd; addr ← rcd + one; nrm ← *addr;
  dPa ← pt; dPb ← vec; dLen ← len; dAcc ← pz; dBeta ← beta; dFrontier ← frontier;
  ⟪LLLDotW.program.rename (natBank (by norm_num))⟫;
  frontier ← dFrontier; dd ← dRes ]

/-- The registers written by `fetchDot` among those from `80` on. -/
def fetchRegs : List (Fin 110) := [frontier, dd, addr, rcd, vec, nrm]

/-- **The fetch of entry `i` and its dot product with `t`.** -/
theorem fetchDot_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 110) {m F b Pw Pt Pz i : ℕ}
    {W : List (Fin m → ℤ)} {t : Fin m → ℤ} (hi : i < W.length)
    (hbeta : x.regs beta = radix w) (hf : x.regs frontier = F) (hpw : x.regs pw = Pw)
    (hidx : x.regs idx = i) (hone : x.regs one = 1) (hpt : x.regs pt = Pt)
    (hpz : x.regs pz = Pz) (hlen : x.regs len = m)
    (hWat : VNListAt w x.mem Pw W F) (htat : PVecAt w x.mem Pt t F) (hz : IntAt w x.mem Pz 0 F)
    (htb : t ⬝ᵥ t < 2 ^ b) (hub : W[i] ⬝ᵥ W[i] < 2 ^ b) (hfit : Fits w (F + dotT m b)) :
    ∃ y, ExecWithin w fetchDot x y (dotT m b) ∧
      PVecAt w y.mem (y.regs vec) W[i] F ∧ IntAt w y.mem (y.regs nrm) (W[i] ⬝ᵥ W[i]) F ∧
      IntAt w y.mem (y.regs dd) (t ⬝ᵥ W[i]) (y.regs frontier) ∧
      F ≤ y.regs frontier ∧ y.regs frontier ≤ F + dotT m b ∧ (∀ c < F, y.mem c = x.mem c) ∧
      ∀ q : Fin 110, 80 ≤ q.val → q ∉ fetchRegs → y.regs q = x.regs q := by
  obtain ⟨R, hR⟩ : ∃ R, x.mem (Pw + i) = R := ⟨_, rfl⟩
  have hrec : VNAt w x.mem R W[i] F := hR ▸ hWat.get hi
  obtain ⟨hR2, hRv, hRn⟩ := hrec
  obtain ⟨V, hV⟩ : ∃ V, x.mem R = V := ⟨_, rfl⟩
  obtain ⟨Nn, hN⟩ : ∃ Nn, x.mem (R + 1) = Nn := ⟨_, rfl⟩
  rw [hV] at hRv
  rw [hN] at hRn
  have hWl := hWat.1
  have hfi : Fits w (Pw + i) := hfit.of_le (by omega)
  have hfR : Fits w (R + 1) := hfit.of_le (by omega)
  have hal := lllVec_alloc_le_time m (b + 2)
  unfold fetchDot
  wram_exec [hpw, hidx, hR, hV, hone, hN, hpt, hlen, hpz, hbeta, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have hX : (2 : ℕ) * 2 ^ b < 2 ^ (b + 2) := by
    have h0 : 0 < 2 ^ b := Nat.two_pow_pos b
    calc 2 * 2 ^ b < 4 * 2 ^ b := by omega
      _ = 2 ^ (b + 2) := by ring
  wram_call (dot_exec (natBank (k := 80) (n := 110) (by norm_num)) (natBank_injective _) hw x₁
    (P1 := Pt) (P2 := V) (Pz := Pz) (F := F) (X := 2 ^ b) (K := b + 2) (u := t) (v := W[i])
    (by subst hx₁; wram_simp [hbeta]) (by subst hx₁; wram_simp [hf])
    (by subst hx₁; wram_simp [hpt]) (by subst hx₁; wram_simp)
    (by subst hx₁; wram_simp [hlen]) (by subst hx₁; wram_simp [hpz])
    (by rw [em₁]; exact htat) (by rw [em₁]; exact hRv) (by rw [em₁]; exact hz)
    (by push_cast; omega) (by push_cast; omega) hX (hfit.of_le (by unfold dotT; omega)))
    with y₁ ⟨hint₁, hm₁, hF₁, hF₁', hout₁⟩
  obtain ⟨F₁, hF₁e⟩ : ∃ g, y₁.regs dFrontier = g := ⟨_, rfl⟩
  obtain ⟨Q₁, hQ₁⟩ : ∃ q, y₁.regs dRes = q := ⟨_, rfl⟩
  have hint₁' : IntAt w y₁.mem Q₁ (t ⬝ᵥ W[i]) F₁ := hF₁e ▸ hQ₁ ▸ hint₁
  have hF₁a : F ≤ F₁ := hF₁e ▸ hF₁
  have hF₁b : F₁ ≤ F + LLLVec.alloc m (b + 2) := hF₁e ▸ hF₁'
  have g₁ : ∀ q : Fin 110, 80 ≤ q.val → y₁.regs q = x₁.regs q := fun q hq =>
    hout₁ q (natBank_ne _ hq)
  have hm₁' : ∀ c < F, y₁.mem c = x.mem c := fun c hc => by rw [hm₁ c hc, em₁]
  have y₁vec : y₁.regs vec = V := by rw [g₁ vec (by decide)]; subst hx₁; wram_simp
  have y₁nrm : y₁.regs nrm = Nn := by rw [g₁ nrm (by decide)]; subst hx₁; wram_simp
  wram_exec [hF₁e, hQ₁]
  refine ⟨by unfold dotT; omega, ?_, ?_, ?_, by wram_simp; omega, by wram_simp; unfold dotT; omega,
    fun c hc => by wram_simp; exact hm₁' c hc, fun q hq hS => ?_⟩
  · wram_simp [y₁vec]
    exact hRv.mono_mem hm₁'
  · wram_simp [y₁nrm]
    exact hRn.mono_mem hm₁'
  · wram_simp
    exact hint₁'
  · simp only [fetchRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hS
    obtain ⟨n₁, n₂, n₃, n₄, n₅, n₆⟩ := hS
    wram_simp
    rw [g₁ q hq]
    have b₁ : q ≠ dPa := scan_fin_ne hq (by decide)
    have b₂ : q ≠ dPb := scan_fin_ne hq (by decide)
    have b₃ : q ≠ dLen := scan_fin_ne hq (by decide)
    have b₄ : q ≠ dAcc := scan_fin_ne hq (by decide)
    have b₅ : q ≠ dBeta := scan_fin_ne hq (by decide)
    have b₆ : q ≠ dFrontier := scan_fin_ne hq (by decide)
    subst hx₁; wram_simp

/-! ### One entry -/

/-- **One entry** of the scan: fetch it with its dot product `d = ⟨t, u⟩`, form `q = S‖u‖²`,
`D q` and `d Q`, compare, take `(d, q, u)` iff `D q < d Q`, and count the entry. -/
def body : Code .standard 110 := ram[
  ⟪fetchDot⟫; ⟪mulCall ps nrm qq⟫; ⟪mulCall bd qq lhs⟫; ⟪mulCall dd bq rhs⟫;
  ⟪cmpCall lhs rhs⟫;
  if cOrd < one then [ bd ← dd; bq ← qq; bv ← vec ] else [ nop ← one ];
  idx ← idx + one ]

/-- **The loop invariant** after `i` entries: the inputs are in place, the state of
`(W.take i).foldl (scanStepF t S) (0, 1, 0)` is at `bd`, `bq`, `bv` below the frontier, which has
moved by at most `E` cells per entry, and memory below the initial frontier `F₀` is `M₀`. -/
def Inv (w : ℕ) {m : ℕ} (W : List (Fin m → ℤ)) (t : Fin m → ℤ) (S : ℤ)
    (Pw Pt Ps Pz P1 Pzv F₀ E : ℕ) (M₀ : ℕ → ℕ) (i : ℕ) (y : Data 110) : Prop :=
  y.regs pw = Pw ∧ y.regs nw = W.length ∧ y.regs pt = Pt ∧ y.regs ps = Ps ∧ y.regs pz = Pz ∧
    y.regs p1 = P1 ∧ y.regs pzv = Pzv ∧ y.regs len = m ∧ y.regs beta = radix w ∧
    y.regs one = 1 ∧ y.regs idx = i ∧ F₀ ≤ y.regs frontier ∧
    y.regs frontier ≤ F₀ + i * E ∧ (∀ c < F₀, y.mem c = M₀ c) ∧
    IntAt w y.mem (y.regs bd) ((W.take i).foldl (scanStepF t S) (0, 1, 0)).1 (y.regs frontier) ∧
    IntAt w y.mem (y.regs bq) ((W.take i).foldl (scanStepF t S) (0, 1, 0)).2.1
      (y.regs frontier) ∧
    PVecAt w y.mem (y.regs bv) ((W.take i).foldl (scanStepF t S) (0, 1, 0)).2.2 (y.regs frontier)

/-- The registers written by an entry among those from `80` on, apart from the state and the
index. -/
def bodyRegs : List (Fin 110) := [frontier, dd, addr, rcd, vec, nrm, qq, lhs, rhs]

/-- **One entry keeps the invariant.** -/
theorem body_exec {w : ℕ} (hw : 2 ≤ w) {m F₀ b Pw Pt Ps Pz P1 Pzv : ℕ} {M₀ : ℕ → ℕ}
    {W : List (Fin m → ℤ)} {t : Fin m → ℤ} {S : ℤ}
    (hWat : VNListAt w M₀ Pw W F₀) (htat : PVecAt w M₀ Pt t F₀) (hsat : IntAt w M₀ Ps S F₀)
    (hz : IntAt w M₀ Pz 0 F₀) (hS0 : 0 ≤ S) (hSb : S ≤ 2 ^ b) (htb : t ⬝ᵥ t < 2 ^ b)
    (hWb : ∀ v ∈ W, v ⬝ᵥ v < 2 ^ b) (hfit : Fits w (F₀ + W.length * bodyTime m b))
    (y : Data 110) (hy : Inv w W t S Pw Pt Ps Pz P1 Pzv F₀ (bodyTime m b) M₀ (y.regs idx) y)
    (hlt : y.regs idx < W.length) :
    ∃ z, ExecWithin w body y z (bodyTime m b) ∧
      Inv w W t S Pw Pt Ps Pz P1 Pzv F₀ (bodyTime m b) M₀ (y.regs idx + 1) z ∧
      z.regs idx = y.regs idx + 1 := by
  obtain ⟨i, hi⟩ : ∃ i, y.regs idx = i := ⟨_, rfl⟩
  rw [hi] at hy hlt ⊢
  obtain ⟨ypw, ynw, ypt, yps, ypz, yp1, ypzv, ylen, ybeta, yone, yidx, hF₀y, hyF, hyM,
    hbd, hbq, hbv⟩ := hy
  obtain ⟨Fy, hFy⟩ : ∃ g, y.regs frontier = g := ⟨_, rfl⟩
  rw [hFy] at hF₀y hyF hbd hbq hbv
  obtain ⟨st, hst⟩ : ∃ st, (W.take i).foldl (scanStepF t S) (0, 1, 0) = st := ⟨_, rfl⟩
  rw [hst] at hbd hbq hbv
  obtain ⟨Bd, hBd⟩ : ∃ g, y.regs bd = g := ⟨_, rfl⟩
  obtain ⟨Bq, hBq⟩ : ∃ g, y.regs bq = g := ⟨_, rfl⟩
  obtain ⟨Bv, hBv⟩ : ∃ g, y.regs bv = g := ⟨_, rfl⟩
  rw [hBd] at hbd
  rw [hBq] at hbq
  rw [hBv] at hbv
  -- the bounds
  have hstS : ScanState t S W st := hst ▸ scanState_take t S W i
  obtain ⟨hDb, hQ0, hQb, -⟩ := hstS.bounds hS0 hSb htb hWb
  have hui : W[i] ∈ W := List.getElem_mem hlt
  have hub := hWb _ hui
  have hn0 := dot_self_nonneg_int W[i]
  have hdb2 := cvpp_two_mul_natAbs_dot_le t W[i]
  have hL : ∀ (z : ℤ) (k : ℕ), k ≤ digB b → z.natAbs < 2 ^ k → digitLen w z.natAbs ≤ digB b :=
    fun z k hk h => (digitLen_le_of_lt_pow hw h).trans hk
  have hSn : S.natAbs ≤ 2 ^ b := by
    have : ((S.natAbs : ℕ) : ℤ) ≤ 2 ^ b := by rw [Int.natCast_natAbs, abs_of_nonneg hS0]; exact hSb
    exact_mod_cast this
  have hSn' : S.natAbs < 2 ^ (b + 1) := by
    have : 2 ^ b < 2 ^ (b + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
    omega
  have hnn : (W[i] ⬝ᵥ W[i]).natAbs < 2 ^ b := by
    have : (((W[i] ⬝ᵥ W[i]).natAbs : ℕ) : ℤ) < 2 ^ b := by
      rw [Int.natCast_natAbs, abs_of_nonneg hn0]; exact hub
    exact_mod_cast this
  have hDn : st.1.natAbs < 2 ^ b := by exact_mod_cast hDb
  have hdn : (t ⬝ᵥ W[i]).natAbs < 2 ^ b := by
    have : (((t ⬝ᵥ W[i]).natAbs : ℕ) : ℤ) < 2 ^ b := by linarith
    exact_mod_cast this
  have hQn : st.2.1.natAbs ≤ 2 ^ (2 * b) := by
    have : ((st.2.1.natAbs : ℕ) : ℤ) ≤ 2 ^ (2 * b) := by rw [Int.natCast_natAbs, abs_of_nonneg hQ0]; exact hQb
    exact_mod_cast this
  have hqn : (S * (W[i] ⬝ᵥ W[i])).natAbs < 2 ^ (b + b) := by
    rw [mul_comm]; exact scan_natAbs_mul_lt hnn hSn
  have hlhs : (st.1 * (S * (W[i] ⬝ᵥ W[i]))).natAbs < 2 ^ (b + (b + b)) :=
    scan_natAbs_mul_lt hDn hqn.le
  have hrhs : ((t ⬝ᵥ W[i]) * st.2.1).natAbs < 2 ^ (b + 2 * b) := scan_natAbs_mul_lt hdn hQn
  have hdigB : b + 2 * b ≤ digB b := by unfold digB; omega
  -- the data below `Fy`
  have hWy : VNListAt w y.mem Pw W Fy := (hWat.mono_mem hyM).mono hF₀y
  have hty : PVecAt w y.mem Pt t Fy := (htat.mono_mem hyM).mono hF₀y
  have hsy : IntAt w y.mem Ps S Fy := (hsat.mono_mem hyM).mono hF₀y
  have hzy : IntAt w y.mem Pz 0 Fy := (hz.mono_mem hyM).mono hF₀y
  have hiE : (i + 1) * bodyTime m b ≤ W.length * bodyTime m b := Nat.mul_le_mul_right _ hlt
  have hsE : (i + 1) * bodyTime m b = i * bodyTime m b + bodyTime m b := Nat.succ_mul _ _
  have hE : bodyTime m b = dotT m b + 3 * mulT (digB b) + cmpT (digB b) + 20 := rfl
  have hE0 : i + 1 ≤ (i + 1) * bodyTime m b :=
    Nat.le_mul_of_pos_right _ (by rw [hE]; omega)
  have hfi : Fits w (i + 1) := hfit.of_le (by omega)
  -- 1. the entry and its dot product
  unfold body
  wram_exec
  wram_call (fetchDot_exec hw y hlt ybeta hFy ypw yidx yone ypt ypz ylen hWy hty hzy htb hub
    (hfit.of_le (by omega)))
    with y₁ ⟨hvec₁, hnrm₁, hdd₁, hF₁a, hF₁b, hm₁, hk₁⟩
  obtain ⟨F₁, hF₁⟩ : ∃ g, y₁.regs frontier = g := ⟨_, rfl⟩
  obtain ⟨Vv, hVv⟩ : ∃ g, y₁.regs vec = g := ⟨_, rfl⟩
  obtain ⟨Nr, hNr⟩ : ∃ g, y₁.regs nrm = g := ⟨_, rfl⟩
  obtain ⟨Dd, hDd⟩ : ∃ g, y₁.regs dd = g := ⟨_, rfl⟩
  rw [hF₁] at hdd₁ hF₁a hF₁b
  rw [hVv] at hvec₁
  rw [hNr] at hnrm₁
  rw [hDd] at hdd₁
  have k₁ : ∀ q : Fin 110, 80 ≤ q.val → q ∉ fetchRegs → y₁.regs q = y.regs q := hk₁
  have y₁ps : y₁.regs ps = Ps := by rw [k₁ ps (by decide) (by decide), yps]
  have y₁beta : y₁.regs beta = radix w := by rw [k₁ beta (by decide) (by decide), ybeta]
  have y₁bd : y₁.regs bd = Bd := by rw [k₁ bd (by decide) (by decide), hBd]
  have y₁bq : y₁.regs bq = Bq := by rw [k₁ bq (by decide) (by decide), hBq]
  -- 2. `q = S ‖u‖²`
  wram_exec
  wram_call (mulCall_exec hw y₁ (a := ps) (b := nrm) (d := qq) (by decide) (by decide)
    (z₁ := S) (z₂ := W[i] ⬝ᵥ W[i]) (L := digB b) y₁beta hF₁ y₁ps hNr
    ((hsy.mono_mem hm₁).mono hF₁a) (hnrm₁.mono hF₁a) (hL _ (b + 1) (by unfold digB; omega) hSn')
    (hL _ b (by unfold digB; omega) hnn) (hfit.of_le (by omega)))
    with y₂ ⟨hqq₂, hint₂, hF₂a, hF₂b, hm₂, hk₂⟩
  obtain ⟨F₂, hF₂⟩ : ∃ g, y₂.regs frontier = g := ⟨_, rfl⟩
  rw [hF₂] at hint₂ hF₂a hF₂b
  have y₂beta : y₂.regs beta = radix w := by rw [hk₂ beta (by decide) (by decide) (by decide), y₁beta]
  have y₂bd : y₂.regs bd = Bd := by rw [hk₂ bd (by decide) (by decide) (by decide), y₁bd]
  have hm₂₀ : ∀ c < Fy, y₂.mem c = y.mem c := fun c hc => by
    rw [hm₂ c (by omega), hm₁ c hc]
  -- 3. `D q`
  wram_exec
  wram_call (mulCall_exec hw y₂ (a := bd) (b := qq) (d := lhs) (by decide) (by decide)
    (z₁ := st.1) (z₂ := S * (W[i] ⬝ᵥ W[i])) (L := digB b) y₂beta hF₂ y₂bd hqq₂
    ((hbd.mono_mem hm₂₀).mono (by omega)) hint₂ (hL _ b (by unfold digB; omega) hDn)
    (hL _ (b + b) (by unfold digB; omega) hqn) (hfit.of_le (by omega)))
    with y₃ ⟨hlhs₃, hint₃, hF₃a, hF₃b, hm₃, hk₃⟩
  obtain ⟨F₃, hF₃⟩ : ∃ g, y₃.regs frontier = g := ⟨_, rfl⟩
  rw [hF₃] at hint₃ hF₃a hF₃b
  have y₃beta : y₃.regs beta = radix w := by
    rw [hk₃ beta (by decide) (by decide) (by decide), y₂beta]
  have y₃dd : y₃.regs dd = Dd := by
    rw [hk₃ dd (by decide) (by decide) (by decide), hk₂ dd (by decide) (by decide) (by decide),
      hDd]
  have y₃bq : y₃.regs bq = Bq := by
    rw [hk₃ bq (by decide) (by decide) (by decide), hk₂ bq (by decide) (by decide) (by decide),
      y₁bq]
  have hm₃₀ : ∀ c < Fy, y₃.mem c = y.mem c := fun c hc => by
    rw [hm₃ c (by omega), hm₂₀ c hc]
  have hm₃₁ : ∀ c < F₁, y₃.mem c = y₁.mem c := fun c hc => by
    rw [hm₃ c (by omega), hm₂ c hc]
  -- 4. `d Q`
  wram_exec
  wram_call (mulCall_exec hw y₃ (a := dd) (b := bq) (d := rhs) (by decide) (by decide)
    (z₁ := t ⬝ᵥ W[i]) (z₂ := st.2.1) (L := digB b) y₃beta hF₃ y₃dd y₃bq
    ((hdd₁.mono_mem hm₃₁).mono (by omega)) ((hbq.mono_mem hm₃₀).mono (by omega))
    (hL _ b (by unfold digB; omega) hdn)
    (hL _ (2 * b + 1) (by unfold digB; omega) (by
      have : 2 ^ (2 * b) < 2 ^ (2 * b + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
      omega))
    (hfit.of_le (by omega)))
    with y₄ ⟨hrhs₄, hint₄, hF₄a, hF₄b, hm₄, hk₄⟩
  obtain ⟨F₄, hF₄⟩ : ∃ g, y₄.regs frontier = g := ⟨_, rfl⟩
  rw [hF₄] at hint₄ hF₄a hF₄b
  have y₄lhs : y₄.regs lhs = F₂ := by
    rw [hk₄ lhs (by decide) (by decide) (by decide), hlhs₃]
  -- 5. the comparison
  wram_exec
  wram_call (cmpCall_exec hw y₄ (a := lhs) (b := rhs) (by decide)
    (z₁ := st.1 * (S * (W[i] ⬝ᵥ W[i]))) (z₂ := (t ⬝ᵥ W[i]) * st.2.1) (L := digB b)
    (F := F₄) y₄lhs hrhs₄ ((hint₃.mono_mem fun c hc => hm₄ c hc).mono (by omega)) hint₄
    (hL _ (b + (b + b)) (by unfold digB; omega) hlhs)
    (hL _ (b + 2 * b) hdigB hrhs) (hfit.of_le (by omega)))
    with y₅ ⟨hord₅, hm₅, hk₅⟩
  -- the registers after the comparison
  have kk : ∀ q : Fin 110, 80 ≤ q.val → q ∉ bodyRegs → y₅.regs q = y.regs q := by
    intro q hq hS
    simp only [bodyRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hS
    obtain ⟨n₁, n₂, n₃, n₄, n₅, n₆, n₇, n₈, n₉⟩ := hS
    rw [hk₅ q hq, hk₄ q hq n₁ n₉, hk₃ q hq n₁ n₈, hk₂ q hq n₁ n₇]
    have hS' : q ∉ fetchRegs := by
      simp only [fetchRegs, List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨n₁, n₂, n₃, n₄, n₅, n₆⟩
    exact k₁ q hq hS'
  have y₅one : y₅.regs one = 1 := by rw [kk one (by decide) (by decide), yone]
  have y₅idx : y₅.regs idx = i := by rw [kk idx (by decide) (by decide), yidx]
  have y₅fr : y₅.regs frontier = F₄ := by rw [hk₅ frontier (by decide), hF₄]
  have y₅dd : y₅.regs dd = Dd := by
    rw [hk₅ dd (by decide), hk₄ dd (by decide) (by decide) (by decide), y₃dd]
  have y₅qq : y₅.regs qq = F₁ := by
    rw [hk₅ qq (by decide), hk₄ qq (by decide) (by decide) (by decide),
      hk₃ qq (by decide) (by decide) (by decide), hqq₂]
  have y₅vec : y₅.regs vec = Vv := by
    rw [hk₅ vec (by decide), hk₄ vec (by decide) (by decide) (by decide),
      hk₃ vec (by decide) (by decide) (by decide), hk₂ vec (by decide) (by decide) (by decide),
      hVv]
  have hm₅₀ : ∀ c < Fy, y₅.mem c = y.mem c := fun c hc => by
    rw [hm₅, hm₄ c (by omega), hm₃₀ c hc]
  have hm₅₁ : ∀ c < F₁, y₅.mem c = y₁.mem c := fun c hc => by
    rw [hm₅, hm₄ c (by omega), hm₃₁ c hc]
  have hm₅₂ : ∀ c < F₂, y₅.mem c = y₂.mem c := fun c hc => by
    rw [hm₅, hm₄ c (by omega), hm₃ c hc]
  have hmM : ∀ c < F₀, y₅.mem c = M₀ c := fun c hc => by
    rw [hm₅₀ c (by omega), hyM c hc]
  have hnext : (W.take (i + 1)).foldl (scanStepF t S) (0, 1, 0) = scanStepF t S st W[i] := by
    rw [scan_take_succ t S W hlt, hst]
  have hF₄E : F₄ ≤ F₀ + (i + 1) * bodyTime m b := by omega
  have hT : dotT m b + mulT (digB b) + mulT (digB b) + mulT (digB b) + cmpT (digB b) + 5 ≤
      bodyTime m b := by omega
  by_cases hc : st.1 * (S * (W[i] ⬝ᵥ W[i])) < (t ⬝ᵥ W[i]) * st.2.1
  · rw [ite_eq_left hc] at hord₅
    have hstep : scanStepF t S st W[i] = (t ⬝ᵥ W[i], S * (W[i] ⬝ᵥ W[i]), W[i]) := by
      unfold scanStepF; rw [ite_eq_left hc]
    wram_exec [hord₅, y₅one, y₅dd, y₅qq, y₅vec, y₅idx]
    refine ⟨?_, by wram_simp⟩
    unfold Inv
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · wram_simp; rw [kk pw (by decide) (by decide), ypw]
    · wram_simp; rw [kk nw (by decide) (by decide), ynw]
    · wram_simp; rw [kk pt (by decide) (by decide), ypt]
    · wram_simp; rw [kk ps (by decide) (by decide), yps]
    · wram_simp; rw [kk pz (by decide) (by decide), ypz]
    · wram_simp; rw [kk p1 (by decide) (by decide), yp1]
    · wram_simp; rw [kk pzv (by decide) (by decide), ypzv]
    · wram_simp; rw [kk len (by decide) (by decide), ylen]
    · wram_simp; rw [kk beta (by decide) (by decide), ybeta]
    · wram_simp; exact y₅one
    · wram_simp
    · wram_simp [y₅fr]; omega
    · wram_simp [y₅fr]; exact hF₄E
    · intro c hc; wram_simp; exact hmM c hc
    · wram_simp [y₅fr]
      rw [hnext, hstep]
      exact (hdd₁.mono_mem hm₅₁).mono (by omega)
    · wram_simp [y₅fr]
      rw [hnext, hstep]
      exact (hint₂.mono_mem hm₅₂).mono (by omega)
    · wram_simp [y₅fr]
      rw [hnext, hstep]
      exact ((hvec₁.mono_mem fun c hc => hm₅₁ c (by omega)).mono (by omega))
  · obtain ⟨o, ho⟩ : ∃ o, y₅.regs cOrd = o := ⟨_, rfl⟩
    have ho1 : 1 ≤ o := by
      rw [ite_eq_right hc] at hord₅
      rw [← ho, hord₅]
      split_ifs <;> omega
    have hstep : scanStepF t S st W[i] = st := by
      unfold scanStepF; rw [ite_eq_right hc]
    wram_exec [ho, y₅one, y₅idx]
    refine ⟨?_, by wram_simp⟩
    unfold Inv
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · wram_simp; rw [kk pw (by decide) (by decide), ypw]
    · wram_simp; rw [kk nw (by decide) (by decide), ynw]
    · wram_simp; rw [kk pt (by decide) (by decide), ypt]
    · wram_simp; rw [kk ps (by decide) (by decide), yps]
    · wram_simp; rw [kk pz (by decide) (by decide), ypz]
    · wram_simp; rw [kk p1 (by decide) (by decide), yp1]
    · wram_simp; rw [kk pzv (by decide) (by decide), ypzv]
    · wram_simp; rw [kk len (by decide) (by decide), ylen]
    · wram_simp; rw [kk beta (by decide) (by decide), ybeta]
    · wram_simp; exact y₅one
    · wram_simp
    · wram_simp [y₅fr]; omega
    · wram_simp [y₅fr]; exact hF₄E
    · intro c hc; wram_simp; exact hmM c hc
    · wram_simp [y₅fr]
      rw [kk bd (by decide) (by decide), hBd, hnext, hstep]
      exact (hbd.mono_mem hm₅₀).mono (by omega)
    · wram_simp [y₅fr]
      rw [kk bq (by decide) (by decide), hBq, hnext, hstep]
      exact (hbq.mono_mem hm₅₀).mono (by omega)
    · wram_simp [y₅fr]
      rw [kk bv (by decide) (by decide), hBv, hnext, hstep]
      exact (hbv.mono_mem hm₅₀).mono (by omega)

/-! ### The scan -/

/-- The loop over the entries of `W`. -/
def loop : Code .standard 110 := .loop (.lt idx nw) body

/-- **The scan**: from the state `(0, 1, 0)` (the integers at `pz`, `p1` and the zero vector at
`pzv`), one `body` per entry of `W`; then `2D` (`IntAdd`) and its comparison with `Q` (`IntCmp`). -/
def program : Code .standard 110 := ram[
  one ← #1; idx ← #0; bd ← pz; bq ← p1; bv ← pzv;
  ⟪loop⟫;
  aPa ← bd; aPb ← bd; aBeta ← beta; aFrontier ← frontier;
  ⟪IntAdd.program.rename (natBank (by norm_num))⟫;
  frontier ← aFrontier; d2 ← aRes;
  ⟪cmpCall d2 bq⟫;
  ord ← cOrd ]

/-- **The scan on the word RAM.** For the list `W` of records at `pw` (`VNListAt`, length in
`nw`), the target `t` at `pt`, the scale `S` at `ps` (`0 ≤ S ≤ 2ᵇ`), the integers `0`, `1` and the
zero vector at `pz`, `p1`, `pzv`, all below the frontier `F`, with squared norms below `2ᵇ`, the
program leaves the state `(D, Q, v) = scanF t S W` at `bd`, `bq`, `bv`, the integer `2D` at `d2`
and the order of `2D` and `Q` (`0`, `1`, `2`) in `ord`, within `time m N b` instructions and cells.
Memory below `F` and the inputs are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 110) {m F b Pw Pt Ps Pz P1 Pzv : ℕ}
    {W : List (Fin m → ℤ)} {t : Fin m → ℤ} {S : ℤ}
    (hbeta : x.regs beta = radix w) (hf : x.regs frontier = F) (hpw : x.regs pw = Pw)
    (hnw : x.regs nw = W.length) (hpt : x.regs pt = Pt) (hps : x.regs ps = Ps)
    (hpz : x.regs pz = Pz) (hp1 : x.regs p1 = P1) (hpzv : x.regs pzv = Pzv)
    (hlen : x.regs len = m)
    (hWat : VNListAt w x.mem Pw W F) (htat : PVecAt w x.mem Pt t F) (hsat : IntAt w x.mem Ps S F)
    (hz : IntAt w x.mem Pz 0 F) (h1 : IntAt w x.mem P1 1 F)
    (hzv : PVecAt w x.mem Pzv (0 : Fin m → ℤ) F)
    (hS0 : 0 ≤ S) (hSb : S ≤ 2 ^ b) (htb : t ⬝ᵥ t < 2 ^ b) (hWb : ∀ v ∈ W, v ⬝ᵥ v < 2 ^ b)
    (hfit : Fits w (F + time m W.length b)) :
    ∃ y, ExecWithin w program x y (time m W.length b) ∧
      IntAt w y.mem (y.regs bd) (scanF t S W).1 (y.regs frontier) ∧
      IntAt w y.mem (y.regs bq) (scanF t S W).2.1 (y.regs frontier) ∧
      PVecAt w y.mem (y.regs bv) (scanF t S W).2.2 (y.regs frontier) ∧
      IntAt w y.mem (y.regs d2) ((scanF t S W).1 + (scanF t S W).1) (y.regs frontier) ∧
      y.regs ord = (if (scanF t S W).1 + (scanF t S W).1 < (scanF t S W).2.1 then 0
        else if (scanF t S W).1 + (scanF t S W).1 = (scanF t S W).2.1 then 1 else 2) ∧
      F ≤ y.regs frontier ∧ y.regs frontier ≤ F + time m W.length b ∧
      (∀ a < F, y.mem a = x.mem a) ∧ y.regs beta = radix w ∧ y.regs pw = Pw ∧
      y.regs nw = W.length ∧ y.regs pt = Pt ∧ y.regs ps = Ps ∧ y.regs pz = Pz ∧
      y.regs p1 = P1 ∧ y.regs pzv = Pzv ∧ y.regs len = m := by
  have h1f : Fits w 1 := fits_one (by omega)
  have hT : time m W.length b = W.length * (bodyTime m b + 2) +
      IntAdd.time (digB b) (digB b) + cmpT (digB b) + 30 := rfl
  have hNE : W.length * (bodyTime m b + 2) = W.length * bodyTime m b + 2 * W.length := by ring
  unfold program
  wram_exec [hpz, hp1, hpzv]
  refine WP.name fun x₀ hx₀ => ?_
  have hx₀i : x₀.regs idx = 0 := by subst hx₀; wram_simp
  have hx₀I : Inv w W t S Pw Pt Ps Pz P1 Pzv F (bodyTime m b) x.mem (x₀.regs idx) x₀ := by
    rw [hx₀i]
    unfold Inv
    simp only [List.take_zero, List.foldl_nil, Nat.zero_mul, Nat.add_zero]
    subst hx₀
    refine ⟨by wram_simp [hpw], by wram_simp [hnw], by wram_simp [hpt], by wram_simp [hps],
      by wram_simp [hpz], by wram_simp [hp1], by wram_simp [hpzv], by wram_simp [hlen],
      by wram_simp [hbeta], by wram_simp, by wram_simp, by wram_simp [hf]; omega,
      by wram_simp [hf]; omega, fun c _ => by wram_simp, by wram_simp [hpz, hf]; exact hz,
      by wram_simp [hp1, hf]; exact h1, by wram_simp [hpzv, hf]; exact hzv⟩
  obtain ⟨y, hrun, hIy, -⟩ := ExecWithin.loop_count (index := idx) (limit := nw) (N := W.length)
    (T := bodyTime m b) (body := body)
    (Inv w W t S Pw Pt Ps Pz P1 Pzv F (bodyTime m b) x.mem) (fun y hy => hy.2.1)
    (body_exec hw hWat htat hsat hz hS0 hSb htb hWb (hfit.of_le (by omega))) (by omega) hx₀I
  rw [hx₀i, Nat.sub_zero] at hrun
  refine WP.of_execWithin hrun ?_
  obtain ⟨g_pw, g_nw, g_pt, g_ps, g_pz, g_p1, g_pzv, g_len, g_beta, g_one, -, hFNa, hFNb, hmN,
    hbdN, hbqN, hbvN⟩ := hIy
  rw [List.take_length] at hbdN hbqN hbvN
  obtain ⟨FN, hFN⟩ : ∃ g, y.regs frontier = g := ⟨_, rfl⟩
  rw [hFN] at hFNa hFNb hbdN hbqN hbvN
  obtain ⟨Bd, hBd⟩ : ∃ g, y.regs bd = g := ⟨_, rfl⟩
  obtain ⟨Bq, hBq⟩ : ∃ g, y.regs bq = g := ⟨_, rfl⟩
  obtain ⟨Bv, hBv⟩ : ∃ g, y.regs bv = g := ⟨_, rfl⟩
  rw [hBd] at hbdN
  rw [hBq] at hbqN
  rw [hBv] at hbvN
  -- the bounds of the result
  have hstS : ScanState t S W (scanF t S W) := by
    have := scanState_take t S W W.length
    rwa [List.take_length] at this
  obtain ⟨hDb, hQ0, hQb, -⟩ := hstS.bounds hS0 hSb htb hWb
  have hDn : (scanF t S W).1.natAbs < 2 ^ b := by exact_mod_cast hDb
  have hD2 : ((scanF t S W).1 + (scanF t S W).1).natAbs < 2 ^ (b + 1) := by
    rw [pow_succ]; omega
  have hQn : (scanF t S W).2.1.natAbs < 2 ^ (2 * b + 1) := by
    have h2 : (2 : ℤ) ^ (2 * b) < 2 ^ (2 * b + 1) := pow_lt_pow_right₀ (by norm_num) (by omega)
    have : (((scanF t S W).2.1.natAbs : ℕ) : ℤ) < 2 ^ (2 * b + 1) := by
      rw [Int.natCast_natAbs, abs_of_nonneg hQ0]; linarith
    exact_mod_cast this
  have hLD : digitLen w (scanF t S W).1.natAbs ≤ digB b :=
    (digitLen_le_of_lt_pow hw hDn).trans (by unfold digB; omega)
  have hLD2 : digitLen w ((scanF t S W).1 + (scanF t S W).1).natAbs ≤ digB b :=
    (digitLen_le_of_lt_pow hw hD2).trans (by unfold digB; omega)
  have hLQ : digitLen w (scanF t S W).2.1.natAbs ≤ digB b :=
    (digitLen_le_of_lt_pow hw hQn).trans (by unfold digB; omega)
  have hat := intAdd_time_le hLD hLD
  have haa := intAdd_alloc_le hLD hLD
  -- `2D`
  wram_exec [hBd, g_beta, hFN]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = y.mem := by subst hx₁; rfl
  wram_call (IntAdd.exec_rename (natBank (k := 30) (n := 110) (by norm_num)) (natBank_injective _)
    hw x₁ (z₁ := (scanF t S W).1) (z₂ := (scanF t S W).1) (f := FN)
    (by subst hx₁; wram_simp [g_beta]) (by subst hx₁; wram_simp [hFN])
    (by subst hx₁; wram_simp; exact hbdN) (by subst hx₁; wram_simp; exact hbdN)
    (hfit.of_le (by omega)))
    with y₁ ⟨hres₁, hint₁, hhi₁, hm₁, -, -, -, hout₁⟩
  obtain ⟨F₁, hF₁⟩ : ∃ g, y₁.regs aFrontier = g := ⟨_, rfl⟩
  have hres₁' : y₁.regs aRes = FN := hres₁
  have hint₁' : IntAt w y₁.mem FN ((scanF t S W).1 + (scanF t S W).1) F₁ := hF₁ ▸ hint₁
  have hhi₁' : F₁ ≤ FN + IntAdd.alloc (digitLen w (scanF t S W).1.natAbs)
      (digitLen w (scanF t S W).1.natAbs) := hF₁ ▸ hhi₁
  have hlt₁ : FN < F₁ := hint₁'.lt
  have g₁ : ∀ q : Fin 110, 80 ≤ q.val → y₁.regs q = x₁.regs q := fun q hq =>
    hout₁ q (natBank_ne _ (by omega))
  have hm₁' : ∀ c < FN, y₁.mem c = y.mem c := fun c hc => by rw [hm₁ c hc, em₁]
  have y₁bq : y₁.regs bq = Bq := by rw [g₁ bq (by decide)]; subst hx₁; wram_simp [hBq]
  wram_exec [hF₁, hres₁']
  -- the comparison of `2D` and `Q`
  refine WP.name fun x₂ hx₂ => ?_
  have e₂d : x₂.regs d2 = FN := by subst hx₂; wram_simp
  have e₂q : x₂.regs bq = Bq := by subst hx₂; wram_simp [y₁bq]
  have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
  wram_call (cmpCall_exec hw x₂ (a := d2) (b := bq) (by decide) (A := FN) (B := Bq) (F := F₁)
    (L := digB b) e₂d e₂q (by rw [em₂]; exact hint₁')
    (by rw [em₂]; exact (hbqN.mono_mem hm₁').mono (by omega)) hLD2 hLQ (hfit.of_le (by omega)))
    with y₂ ⟨hord₂, hm₂, hk₂⟩
  -- the registers at the end
  have hreg : ∀ q : Fin 110, 80 ≤ q.val → q ≠ frontier → q ≠ d2 → y₂.regs q = y.regs q := by
    intro q hq h₁ h₂
    rw [hk₂ q hq]
    have n₁ : q ≠ aPa := scan_fin_ne hq (by decide)
    have n₂ : q ≠ aPb := scan_fin_ne hq (by decide)
    have n₃ : q ≠ aBeta := scan_fin_ne hq (by decide)
    have n₄ : q ≠ aFrontier := scan_fin_ne hq (by decide)
    subst hx₂; wram_simp
    rw [g₁ q hq]
    subst hx₁; wram_simp
  have y₂fr : y₂.regs frontier = F₁ := by rw [hk₂ frontier (by decide)]; subst hx₂; wram_simp
  have y₂d2 : y₂.regs d2 = FN := by rw [hk₂ d2 (by decide), e₂d]
  have y₂mem : ∀ c < FN, y₂.mem c = y.mem c := fun c hc => by rw [hm₂, em₂, hm₁' c hc]
  have hmx : ∀ c < F, y.mem c = x.mem c := hmN
  wram_exec [hord₂]
  refine ⟨?_, ?_, ?_, ?_, by wram_simp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · wram_simp [hreg bd (by decide) (by decide) (by decide), hBd, y₂fr]
    exact ((hbdN.mono_mem y₂mem).mono (by omega))
  · wram_simp [hreg bq (by decide) (by decide) (by decide), hBq, y₂fr]
    exact ((hbqN.mono_mem y₂mem).mono (by omega))
  · wram_simp [hreg bv (by decide) (by decide) (by decide), hBv, y₂fr]
    exact ((hbvN.mono_mem y₂mem).mono (by omega))
  · wram_simp [y₂d2, y₂fr]
    rw [hm₂, em₂]
    exact hint₁'
  · wram_simp [y₂fr]; omega
  · wram_simp [y₂fr]; omega
  · intro c hc; wram_simp; rw [y₂mem c (by omega), hmx c hc]
  · wram_simp [hreg beta (by decide) (by decide) (by decide), g_beta]
  · wram_simp [hreg pw (by decide) (by decide) (by decide), g_pw]
  · wram_simp [hreg nw (by decide) (by decide) (by decide), g_nw]
  · wram_simp [hreg pt (by decide) (by decide) (by decide), g_pt]
  · wram_simp [hreg ps (by decide) (by decide) (by decide), g_ps]
  · wram_simp [hreg pz (by decide) (by decide) (by decide), g_pz]
  · wram_simp [hreg p1 (by decide) (by decide) (by decide), g_p1]
  · wram_simp [hreg pzv (by decide) (by decide) (by decide), g_pzv]
  · wram_simp [hreg len (by decide) (by decide) (by decide), g_len]

/-- `ScanW.exec` on renamed registers. -/
theorem exec_rename {r w : ℕ} (g : Fin 110 → Fin r) (hg : g.Injective) (hw : 2 ≤ w)
    (x : Data r) {m F b Pw Pt Ps Pz P1 Pzv : ℕ} {W : List (Fin m → ℤ)} {t : Fin m → ℤ} {S : ℤ}
    (hbeta : x.regs (g beta) = radix w) (hf : x.regs (g frontier) = F)
    (hpw : x.regs (g pw) = Pw) (hnw : x.regs (g nw) = W.length) (hpt : x.regs (g pt) = Pt)
    (hps : x.regs (g ps) = Ps) (hpz : x.regs (g pz) = Pz) (hp1 : x.regs (g p1) = P1)
    (hpzv : x.regs (g pzv) = Pzv) (hlen : x.regs (g len) = m)
    (hWat : VNListAt w x.mem Pw W F) (htat : PVecAt w x.mem Pt t F) (hsat : IntAt w x.mem Ps S F)
    (hz : IntAt w x.mem Pz 0 F) (h1 : IntAt w x.mem P1 1 F)
    (hzv : PVecAt w x.mem Pzv (0 : Fin m → ℤ) F)
    (hS0 : 0 ≤ S) (hSb : S ≤ 2 ^ b) (htb : t ⬝ᵥ t < 2 ^ b) (hWb : ∀ v ∈ W, v ⬝ᵥ v < 2 ^ b)
    (hfit : Fits w (F + time m W.length b)) :
    ∃ y, ExecWithin w (program.rename g) x y (time m W.length b) ∧
      IntAt w y.mem (y.regs (g bd)) (scanF t S W).1 (y.regs (g frontier)) ∧
      IntAt w y.mem (y.regs (g bq)) (scanF t S W).2.1 (y.regs (g frontier)) ∧
      PVecAt w y.mem (y.regs (g bv)) (scanF t S W).2.2 (y.regs (g frontier)) ∧
      IntAt w y.mem (y.regs (g d2)) ((scanF t S W).1 + (scanF t S W).1) (y.regs (g frontier)) ∧
      y.regs (g ord) = (if (scanF t S W).1 + (scanF t S W).1 < (scanF t S W).2.1 then 0
        else if (scanF t S W).1 + (scanF t S W).1 = (scanF t S W).2.1 then 1 else 2) ∧
      F ≤ y.regs (g frontier) ∧ y.regs (g frontier) ≤ F + time m W.length b ∧
      (∀ a < F, y.mem a = x.mem a) ∧ y.regs (g beta) = radix w ∧ y.regs (g pw) = Pw ∧
      y.regs (g nw) = W.length ∧ y.regs (g pt) = Pt ∧ y.regs (g ps) = Ps ∧
      y.regs (g pz) = Pz ∧ y.regs (g p1) = P1 ∧ y.regs (g pzv) = Pzv ∧ y.regs (g len) = m ∧
      ∀ j, (∀ i, g i ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, h₁₃, h₁₄, h₁₅, h₁₆, h₁₇⟩,
    hframe⟩ := ExecWithin.rename_post hg (exec hw (x.comap g) hbeta hf hpw hnw hpt hps hpz hp1
      hpzv hlen hWat htat hsat hz h1 hzv hS0 hSb htb hWb hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, h₁₃, h₁₄, h₁₅, h₁₆, h₁₇,
    hframe⟩

end ScanW

end ShortestVectorLIP.WordRAM.MV13W
