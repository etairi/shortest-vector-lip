import ShortestVectorLIP.WordRAM.MV13.Cvpp2W
import ShortestVectorLIP.WordRAM.Bignum.IntDiv
import ShortestVectorLIP.WordRAM.Bignum.Shift

/-!
# [MV13] on the word RAM: `CVPP` of Algorithm 1

`CVPP(t, V)` of the Voronoi cell algorithm of Micciancio–Voulgaris (Algorithm 1, Theorem 4.2,
`MV13.cvppZ`) on the word RAM: `CvppW.program` (`200` registers; `ScanW`, `Cvpp2W`, `IntSub`,
`IntAdd`, `IntDiv` and `NatBitLen` in the bank `0, …, 129`) computes `cvppZ r W t` exactly, for
the list `W` of the relevant vectors of a lattice of rank `r` (records, `VNListAt`), the target `t`
and the fuel `2ʳ` of `CVPP2` in a register.

* The integer `1` is written at the frontier; the first scan (`ScanW`, scale `1`) gives the state
  `(D₀, Q₀)` of `scanF t 1 W`, with `argmaxZ t W = (2D₀/Q₀, _)` (`scan_argmaxZ_one`).
* If `2D₀ ≤ Q₀` the result is `t`. Otherwise the fuel of `CVPP` is computed exactly: the depth
  `⌈log₂ ⌈2D₀/Q₀⌉⌉` is the bit length of `(2D₀ − 1)/Q₀` (`cvpp_depthZ_eq`; `IntSub`, `IntDiv`,
  `NatBitLen`), plus `2`.
* Each round (`roundBody`) scans the current target with scale `1`; it stops if `2D ≤ Q`, else it
  computes the scale `⌈(2D/Q)/2⌉ = (D − 1)/Q + 1` (`cvpp_scaleOf_eq`; `IntSub`, `IntDiv`, `IntAdd`)
  and runs `Cvpp2W` with it. The counter mirrors the fuel recursion of `cvppLoopZ`.

Sizes: every target scanned (rounds and calls of `CVPP2`) has squared norm below `2ᵇ`
(`CvppBounded`, from the lattice: `cvppBounded_of_norm_le`), the vectors of `W` too, so all integers
have `O(b)` digits, the scale is at most `2ᵇ`, and the depth is at most `b + 1`. It proves no
numbered lemma of the paper; it implements Theorem 4.2's algorithm, whose correctness is
`MV13.theorem_4_2`.
-/

namespace ShortestVectorLIP.WordRAM.MV13W

open Cslib.WordRAM Cslib.WordRAM.Multiword ShortestVectorLIP.WordRAM ShortestVectorLIP.MV13

namespace CvppW

/-! ### Registers -/

/-- `NatBitLen`: the block (bank register `NatBitLen.pa`). -/
abbrev bPa : Fin 200 := 0
/-- `NatBitLen`: the half width (bank register `NatBitLen.half`). -/
abbrev bHalf : Fin 200 := 1
/-- `NatBitLen`: the bit length (bank register `NatBitLen.out`). -/
abbrev bOut : Fin 200 := 2
/-- `IntSub`, `IntAdd`: the first operand (bank register `IntAdd.pa`). -/
abbrev uPa : Fin 200 := 16
/-- `IntSub`, `IntAdd`: the second operand (bank register `IntAdd.pb`). -/
abbrev uPb : Fin 200 := 17
/-- `IntSub`, `IntAdd`: the radix (bank register `IntAdd.beta`). -/
abbrev uBeta : Fin 200 := 18
/-- `IntSub`, `IntAdd`: the frontier (bank register `IntAdd.frontier`). -/
abbrev uFrontier : Fin 200 := 19
/-- `IntSub`, `IntAdd`: the result (bank register `IntAdd.res`). -/
abbrev uRes : Fin 200 := 20
/-- `IntDiv`: the dividend (bank register `IntDiv.pa`). -/
abbrev vPa : Fin 200 := 27
/-- `IntDiv`: the divisor (bank register `IntDiv.pb`). -/
abbrev vPb : Fin 200 := 28
/-- `IntDiv`: the radix (bank register `IntDiv.beta`). -/
abbrev vBeta : Fin 200 := 29
/-- `IntDiv`: the half width (bank register `IntDiv.half`). -/
abbrev vHalf : Fin 200 := 30
/-- `IntDiv`: the frontier (bank register `IntDiv.frontier`). -/
abbrev vFrontier : Fin 200 := 31
/-- `IntDiv`: the quotient (bank register `IntDiv.resq`). -/
abbrev vResq : Fin 200 := 32
/-- `ScanW`: the list (bank register `ScanW.pw`). -/
abbrev sPw : Fin 200 := 80
/-- `ScanW`: its length (bank register `ScanW.nw`). -/
abbrev sNw : Fin 200 := 81
/-- `ScanW`: the target (bank register `ScanW.pt`). -/
abbrev sPt : Fin 200 := 82
/-- `ScanW`: the scale (bank register `ScanW.ps`). -/
abbrev sPs : Fin 200 := 83
/-- `ScanW`: the integer `0` (bank register `ScanW.pz`). -/
abbrev sPz : Fin 200 := 84
/-- `ScanW`: the integer `1` (bank register `ScanW.p1`). -/
abbrev sP1 : Fin 200 := 85
/-- `ScanW`: the zero vector (bank register `ScanW.pzv`). -/
abbrev sPzv : Fin 200 := 86
/-- `ScanW`: the length of the vectors (bank register `ScanW.len`). -/
abbrev sLen : Fin 200 := 87
/-- `ScanW`: the radix (bank register `ScanW.beta`). -/
abbrev sBeta : Fin 200 := 88
/-- `ScanW`: the frontier (bank register `ScanW.frontier`). -/
abbrev sFrontier : Fin 200 := 89
/-- `ScanW`: the integer `D` (bank register `ScanW.bd`). -/
abbrev sBd : Fin 200 := 90
/-- `ScanW`: the integer `Q` (bank register `ScanW.bq`). -/
abbrev sBq : Fin 200 := 91
/-- `ScanW`: the integer `2D` (bank register `ScanW.d2`). -/
abbrev sD2 : Fin 200 := 93
/-- `ScanW`: the order of `2D` and `Q` (bank register `ScanW.ord`). -/
abbrev sOrd : Fin 200 := 94
/-- `Cvpp2W`: the list (bank register `Cvpp2W.pw`). -/
abbrev cPw : Fin 200 := 110
/-- `Cvpp2W`: its length (bank register `Cvpp2W.nw`). -/
abbrev cNw : Fin 200 := 111
/-- `Cvpp2W`: the target (bank register `Cvpp2W.pt`). -/
abbrev cPt : Fin 200 := 112
/-- `Cvpp2W`: the scale (bank register `Cvpp2W.ps`). -/
abbrev cPs : Fin 200 := 113
/-- `Cvpp2W`: the integer `0` (bank register `Cvpp2W.pz`). -/
abbrev cPz : Fin 200 := 114
/-- `Cvpp2W`: the integer `1` (bank register `Cvpp2W.p1`). -/
abbrev cP1 : Fin 200 := 115
/-- `Cvpp2W`: the zero vector (bank register `Cvpp2W.pzv`). -/
abbrev cPzv : Fin 200 := 116
/-- `Cvpp2W`: the length of the vectors (bank register `Cvpp2W.len`). -/
abbrev cLen : Fin 200 := 117
/-- `Cvpp2W`: the fuel (bank register `Cvpp2W.pow2`). -/
abbrev cPow2 : Fin 200 := 118
/-- `Cvpp2W`: the radix (bank register `Cvpp2W.beta`). -/
abbrev cBeta : Fin 200 := 119
/-- `Cvpp2W`: the frontier (bank register `Cvpp2W.frontier`). -/
abbrev cFrontier : Fin 200 := 120
/-- `Cvpp2W`: the result (bank register `Cvpp2W.res`). -/
abbrev cRes : Fin 200 := 121
/-- The integer `1` (written by the program). -/
abbrev p1 : Fin 200 := 130
/-- Constant one. -/
abbrev one : Fin 200 := 131
/-- Constant two. -/
abbrev two : Fin 200 := 132
/-- Constant zero. -/
abbrev zero : Fin 200 := 133
/-- Address scratch. -/
abbrev tmp : Fin 200 := 134
/-- The counter of the rounds. -/
abbrev cnt : Fin 200 := 135
/-- The fuel of `CVPP`, `⌈log₂ ⌈α₀⌉⌉ + 2`. -/
abbrev fuel : Fin 200 := 136
/-- The current target. -/
abbrev cur : Fin 200 := 137
/-- The integer `D` of the last scan. -/
abbrev bd : Fin 200 := 138
/-- The integer `Q` of the last scan. -/
abbrev bq : Fin 200 := 139
/-- The integer `2D` of the last scan. -/
abbrev d2 : Fin 200 := 140
/-- The order of `2D` and `Q` of the last scan. -/
abbrev ord : Fin 200 := 141
/-- The integer `D − 1` or `2D − 1`. -/
abbrev e : Fin 200 := 142
/-- The quotient `(D − 1)/Q` or `(2D − 1)/Q`. -/
abbrev qd : Fin 200 := 143
/-- The scale `(D − 1)/Q + 1`. -/
abbrev sc : Fin 200 := 144
/-- Input: the list `W` of relevant vectors (`VNListAt`; preserved). -/
abbrev pw : Fin 200 := 180
/-- Input: the length of `W` (preserved). -/
abbrev nw : Fin 200 := 181
/-- Input: the target `t` (`PVecAt`; preserved). -/
abbrev pt : Fin 200 := 182
/-- Input: the integer `0` (preserved). -/
abbrev pz : Fin 200 := 183
/-- Input: the zero vector of length `m` (preserved). -/
abbrev pzv : Fin 200 := 184
/-- Input: the length `m` of the vectors (preserved). -/
abbrev len : Fin 200 := 185
/-- Input: the fuel `2ʳ` of `CVPP2` (preserved). -/
abbrev pow2 : Fin 200 := 186
/-- The radix (preserved). -/
abbrev beta : Fin 200 := 187
/-- The half width `w / 2` (preserved). -/
abbrev half : Fin 200 := 188
/-- The frontier. -/
abbrev frontier : Fin 200 := 189
/-- Output: the vector `cvppZ r W t`. -/
abbrev res : Fin 200 := 190

/-! ### Costs -/

/-- The instruction (and cell) bound of a subtraction or an addition of integers of at most `L`
digits. -/
def subT (L : ℕ) : ℕ := IntSub.time L L + 8

/-- The instruction (and cell) bound of a Euclidean division of integers of at most `L` digits
and at most `L` bits. -/
def divT (L : ℕ) : ℕ := IntDiv.time L L L + 8

/-- The instruction (and cell) bound of one scan in the bank. -/
def scanT (m N b : ℕ) : ℕ := ScanW.time m N b + 16

/-- The instruction (and cell) bound of one call of `CVPP2` in the bank. -/
def cvpp2T (m N P b : ℕ) : ℕ := Cvpp2W.time m N P b + 14

/-- The instruction (and cell) bound of the depth. -/
def depthT (b : ℕ) : ℕ := subT (ScanW.digB b) + divT (ScanW.digB b) +
  NatBitLen.time (ScanW.digB b) + 10

/-- The instruction (and cell) bound of one round. -/
def roundTime (m N P b : ℕ) : ℕ :=
  scanT m N b + 2 * subT (ScanW.digB b) + divT (ScanW.digB b) + cvpp2T m N P b + 10

/-- `IntSub.time` is monotone. -/
theorem intSub_time_le {la lb L : ℕ} (ha : la ≤ L) (hb : lb ≤ L) :
    IntSub.time la lb ≤ IntSub.time L L := by
  unfold IntSub.time
  omega

/-- The cells of `IntSub` are at most its instruction bound. -/
theorem intSub_alloc_le {la lb L : ℕ} (ha : la ≤ L) (hb : lb ≤ L) :
    IntSub.alloc la lb ≤ IntSub.time L L := by
  unfold IntSub.alloc IntSub.time
  have : max la lb ≤ L := max_le ha hb
  omega

/-- `IntAdd` and `IntSub` have the same instruction bound. -/
theorem intAdd_time_eq_intSub (L : ℕ) : IntAdd.time L L = IntSub.time L L := rfl

/-- `IntDiv.time` is monotone. -/
theorem intDiv_time_le {n la lb L : ℕ} (hn : n ≤ L) (ha : la ≤ L) (hb : lb ≤ L) :
    IntDiv.time n la lb ≤ IntDiv.time L L L := by
  unfold IntDiv.time
  have h1 : n * (70 * (la + lb) + 160) ≤ L * (70 * (L + L) + 160) :=
    Nat.mul_le_mul hn (by omega)
  omega

/-- The cells of `IntDiv` are at most its instruction bound. -/
theorem intDiv_alloc_le {n la lb L : ℕ} (hn : n ≤ L) (ha : la ≤ L) (hb : lb ≤ L) :
    IntDiv.alloc n la lb ≤ IntDiv.time L L L := by
  unfold IntDiv.alloc IntDiv.time
  have h1 : n * (la + 2 * lb + 6) ≤ L * (70 * (L + L) + 160) := Nat.mul_le_mul hn (by omega)
  omega

/-! ### Integer routines in the bank -/

/-- `IntSub` in the bank on the integers at `a` and `b`; the address of the difference goes to
`d`. -/
def subCall (a b d : Fin 200) : Code .standard 200 := ram[
  uPa ← a; uPb ← b; uBeta ← beta; uFrontier ← frontier;
  ⟪IntSub.program.rename (natBank (by norm_num))⟫;
  frontier ← uFrontier; d ← uRes ]

/-- `IntAdd` in the bank on the integers at `a` and `b`; the address of the sum goes to `d`. -/
def addCall (a b d : Fin 200) : Code .standard 200 := ram[
  uPa ← a; uPb ← b; uBeta ← beta; uFrontier ← frontier;
  ⟪IntAdd.program.rename (natBank (by norm_num))⟫;
  frontier ← uFrontier; d ← uRes ]

/-- `IntDiv` in the bank on the integers at `a` and `b`; the address of the quotient goes to
`d`. -/
def divCall (a b d : Fin 200) : Code .standard 200 := ram[
  vPa ← a; vPb ← b; vBeta ← beta; vHalf ← half; vFrontier ← frontier;
  ⟪IntDiv.program.rename (natBank (by norm_num))⟫;
  frontier ← vFrontier; d ← vResq ]

/-- **A difference in the bank.** For integers `z₁` at `A` (in `a`) and `z₂` at `B` (in `b`)
below the frontier `F`, of at most `L` digits, `subCall a b d` writes `z₁ − z₂` at `F`, leaves `F`
in `d` and advances the frontier, within `subT L` instructions and cells. Registers from `130` on
other than `frontier` and `d` are unchanged. -/
theorem subCall_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 200) {a b d : Fin 200}
    (hb : 130 ≤ b.val) (hdf : d ≠ frontier) {A B F L : ℕ} {z₁ z₂ : ℤ}
    (hbeta : x.regs beta = radix w) (hf : x.regs frontier = F) (hA : x.regs a = A)
    (hB : x.regs b = B) (h₁ : IntAt w x.mem A z₁ F) (h₂ : IntAt w x.mem B z₂ F)
    (hL₁ : digitLen w z₁.natAbs ≤ L) (hL₂ : digitLen w z₂.natAbs ≤ L)
    (hfit : Fits w (F + subT L)) :
    ∃ y, ExecWithin w (subCall a b d) x y (subT L) ∧ y.regs d = F ∧
      IntAt w y.mem F (z₁ - z₂) (y.regs frontier) ∧ F < y.regs frontier ∧
      y.regs frontier ≤ F + subT L ∧ (∀ c < F, y.mem c = x.mem c) ∧
      ∀ q : Fin 200, 130 ≤ q.val → q ≠ frontier → q ≠ d → y.regs q = x.regs q := by
  have hbm : b ≠ uPa := scan_fin_ne hb (by decide)
  have hfd : frontier ≠ d := fun h => hdf h.symm
  have hal := intSub_alloc_le hL₁ hL₂
  have htl := intSub_time_le hL₁ hL₂
  unfold subCall
  wram_exec [hA, hB, hbeta, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  wram_call (IntSub.exec_rename (natBank (k := 30) (n := 200) (by norm_num)) (natBank_injective _)
    hw x₁ (z₁ := z₁) (z₂ := z₂) (f := F)
    (by subst hx₁; wram_simp [hbeta]) (by subst hx₁; wram_simp [hf])
    (by subst hx₁; wram_simp; exact h₁) (by subst hx₁; wram_simp; exact h₂)
    (hfit.of_le (by unfold subT at *; omega)))
    with y₁ ⟨hres₁, hint₁, hhi₁, hm₁, -, -, -, hout₁⟩
  obtain ⟨F₁, hF₁⟩ : ∃ g, y₁.regs uFrontier = g := ⟨_, rfl⟩
  have hres₁' : y₁.regs uRes = F := hres₁
  have hint₁' : IntAt w y₁.mem F (z₁ - z₂) F₁ := hF₁ ▸ hint₁
  have hhi₁' : F₁ ≤ F + IntSub.alloc (digitLen w z₁.natAbs) (digitLen w z₂.natAbs) := hF₁ ▸ hhi₁
  have hlt₁ : F < F₁ := hint₁'.lt
  wram_exec [hF₁, hres₁']
  refine ⟨by unfold subT; omega, by wram_simp, by wram_simp; exact hint₁', by wram_simp; omega,
    by wram_simp; unfold subT; omega, fun c hc => by wram_simp; rw [hm₁ c hc, em₁],
    fun q hq h₁ h₂ => ?_⟩
  wram_simp
  rw [hout₁ q (natBank_ne _ (by omega))]
  have n₁ : q ≠ uPa := scan_fin_ne hq (by decide)
  have n₂ : q ≠ uPb := scan_fin_ne hq (by decide)
  have n₃ : q ≠ uBeta := scan_fin_ne hq (by decide)
  have n₄ : q ≠ uFrontier := scan_fin_ne hq (by decide)
  subst hx₁; wram_simp

/-- **A sum in the bank** (as `subCall_exec`). -/
theorem addCall_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 200) {a b d : Fin 200}
    (hb : 130 ≤ b.val) (hdf : d ≠ frontier) {A B F L : ℕ} {z₁ z₂ : ℤ}
    (hbeta : x.regs beta = radix w) (hf : x.regs frontier = F) (hA : x.regs a = A)
    (hB : x.regs b = B) (h₁ : IntAt w x.mem A z₁ F) (h₂ : IntAt w x.mem B z₂ F)
    (hL₁ : digitLen w z₁.natAbs ≤ L) (hL₂ : digitLen w z₂.natAbs ≤ L)
    (hfit : Fits w (F + subT L)) :
    ∃ y, ExecWithin w (addCall a b d) x y (subT L) ∧ y.regs d = F ∧
      IntAt w y.mem F (z₁ + z₂) (y.regs frontier) ∧ F < y.regs frontier ∧
      y.regs frontier ≤ F + subT L ∧ (∀ c < F, y.mem c = x.mem c) ∧
      ∀ q : Fin 200, 130 ≤ q.val → q ≠ frontier → q ≠ d → y.regs q = x.regs q := by
  have hbm : b ≠ uPa := scan_fin_ne hb (by decide)
  have hfd : frontier ≠ d := fun h => hdf h.symm
  have hal := ScanW.intAdd_alloc_le hL₁ hL₂
  have htl := ScanW.intAdd_time_le hL₁ hL₂
  rw [intAdd_time_eq_intSub] at hal htl
  unfold addCall
  wram_exec [hA, hB, hbeta, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  wram_call (IntAdd.exec_rename (natBank (k := 30) (n := 200) (by norm_num)) (natBank_injective _)
    hw x₁ (z₁ := z₁) (z₂ := z₂) (f := F)
    (by subst hx₁; wram_simp [hbeta]) (by subst hx₁; wram_simp [hf])
    (by subst hx₁; wram_simp; exact h₁) (by subst hx₁; wram_simp; exact h₂)
    (hfit.of_le (by unfold subT at *; omega)))
    with y₁ ⟨hres₁, hint₁, hhi₁, hm₁, -, -, -, hout₁⟩
  obtain ⟨F₁, hF₁⟩ : ∃ g, y₁.regs uFrontier = g := ⟨_, rfl⟩
  have hres₁' : y₁.regs uRes = F := hres₁
  have hint₁' : IntAt w y₁.mem F (z₁ + z₂) F₁ := hF₁ ▸ hint₁
  have hhi₁' : F₁ ≤ F + IntAdd.alloc (digitLen w z₁.natAbs) (digitLen w z₂.natAbs) := hF₁ ▸ hhi₁
  have hlt₁ : F < F₁ := hint₁'.lt
  wram_exec [hF₁, hres₁']
  refine ⟨by unfold subT; omega, by wram_simp, by wram_simp; exact hint₁', by wram_simp; omega,
    by wram_simp; unfold subT; omega, fun c hc => by wram_simp; rw [hm₁ c hc, em₁],
    fun q hq h₁ h₂ => ?_⟩
  wram_simp
  rw [hout₁ q (natBank_ne _ (by omega))]
  have n₁ : q ≠ uPa := scan_fin_ne hq (by decide)
  have n₂ : q ≠ uPb := scan_fin_ne hq (by decide)
  have n₃ : q ≠ uBeta := scan_fin_ne hq (by decide)
  have n₄ : q ≠ uFrontier := scan_fin_ne hq (by decide)
  subst hx₁; wram_simp

/-- **A Euclidean division in the bank.** For integers `z₁` at `A` (in `a`) and `z₂ ≠ 0` at `B`
(in `b`) below the frontier `F`, of at most `L` digits, with `log₂ |z₁| + 1 ≤ L`, `divCall a b d`
writes `z₁ / z₂` at an address `≥ F`, left in `d`, and advances the frontier, within `divT L`
instructions and cells. Registers from `130` on other than `frontier` and `d` are unchanged. -/
theorem divCall_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 200) {a b d : Fin 200}
    (hb : 130 ≤ b.val) (hdf : d ≠ frontier) {A B F L : ℕ} {z₁ z₂ : ℤ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = F)
    (hA : x.regs a = A) (hB : x.regs b = B) (h₁ : IntAt w x.mem A z₁ F)
    (h₂ : IntAt w x.mem B z₂ F) (hz₂ : z₂ ≠ 0) (hn : Nat.log 2 z₁.natAbs + 1 ≤ L)
    (hL₁ : digitLen w z₁.natAbs ≤ L) (hL₂ : digitLen w z₂.natAbs ≤ L)
    (hfit : Fits w (F + divT L)) :
    ∃ y, ExecWithin w (divCall a b d) x y (divT L) ∧ F ≤ y.regs d ∧
      IntAt w y.mem (y.regs d) (z₁ / z₂) (y.regs frontier) ∧ F ≤ y.regs frontier ∧
      y.regs frontier ≤ F + divT L ∧ (∀ c < F, y.mem c = x.mem c) ∧
      ∀ q : Fin 200, 130 ≤ q.val → q ≠ frontier → q ≠ d → y.regs q = x.regs q := by
  have hbm : b ≠ vPa := scan_fin_ne hb (by decide)
  have hfd : frontier ≠ d := fun h => hdf h.symm
  have hal := intDiv_alloc_le hn hL₁ hL₂
  have htl := intDiv_time_le hn hL₁ hL₂
  unfold divCall
  wram_exec [hA, hB, hbeta, hhalf, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  wram_call (IntDiv.exec_rename (natBank (k := 45) (n := 200) (by norm_num)) (natBank_injective _)
    hw x₁ (z := z₁) (d := z₂) (f := F)
    (by subst hx₁; wram_simp [hbeta]) (by subst hx₁; wram_simp [hhalf])
    (by subst hx₁; wram_simp [hf])
    (by subst hx₁; wram_simp; exact h₁) (by subst hx₁; wram_simp; exact h₂) hz₂
    (hfit.of_le (by unfold divT at *; omega)))
    with y₁ ⟨hr₁, hrem₁, hquo₁, hhi₁, hm₁, -, -, -, -, hout₁⟩
  obtain ⟨F₁, hF₁⟩ : ∃ g, y₁.regs vFrontier = g := ⟨_, rfl⟩
  obtain ⟨Qd, hQd⟩ : ∃ g, y₁.regs vResq = g := ⟨_, rfl⟩
  obtain ⟨Rd, hRd⟩ : ∃ g, y₁.regs (natBank (k := 45) (n := 200) (by norm_num) IntDiv.resr) = g :=
    ⟨_, rfl⟩
  have hquo₁' : IntAt w y₁.mem Qd (z₁ / z₂) F₁ := hF₁ ▸ hQd ▸ hquo₁
  have hrem₁' : IntAt w y₁.mem Rd (z₁ % z₂) Qd := hQd ▸ hRd ▸ hrem₁
  have hr₁' : F ≤ Rd := hRd ▸ hr₁
  have hhi₁' : F₁ ≤ F + IntDiv.alloc (Nat.log 2 z₁.natAbs + 1) (digitLen w z₁.natAbs)
      (digitLen w z₂.natAbs) := hF₁ ▸ hhi₁
  have hlt₁ : Rd < Qd := hrem₁'.lt
  have hlt₂ : Qd < F₁ := hquo₁'.lt
  wram_exec [hF₁, hQd]
  refine ⟨by unfold divT; omega, by wram_simp; omega, by wram_simp; exact hquo₁',
    by wram_simp; omega, by wram_simp; unfold divT; omega,
    fun c hc => by wram_simp; rw [hm₁ c hc, em₁], fun q hq h₁ h₂ => ?_⟩
  wram_simp
  rw [hout₁ q (natBank_ne _ (by omega))]
  have n₁ : q ≠ vPa := scan_fin_ne hq (by decide)
  have n₂ : q ≠ vPb := scan_fin_ne hq (by decide)
  have n₃ : q ≠ vBeta := scan_fin_ne hq (by decide)
  have n₄ : q ≠ vHalf := scan_fin_ne hq (by decide)
  have n₅ : q ≠ vFrontier := scan_fin_ne hq (by decide)
  subst hx₁; wram_simp

/-! ### A scan in the bank -/

/-- `ScanW` in the bank on the current target with scale `1`; the integers `D`, `Q`, `2D` and the
order of `2D` and `Q` are copied to `bd`, `bq`, `d2`, `ord`. -/
def scanCall : Code .standard 200 := ram[
  sPw ← pw; sNw ← nw; sPt ← cur; sPs ← p1; sPz ← pz; sP1 ← p1; sPzv ← pzv; sLen ← len;
  sBeta ← beta; sFrontier ← frontier;
  ⟪ScanW.program.rename (natBank (by norm_num))⟫;
  frontier ← sFrontier; bd ← sBd; bq ← sBq; d2 ← sD2; ord ← sOrd ]

/-- The registers from `130` on written by `scanCall`. -/
def scanRegs : List (Fin 200) := [frontier, bd, bq, d2, ord]

/-- **A scan with scale `1` in the bank** (`ScanW.exec`). -/
theorem scanCall_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 200) {m F b Pw Pc P1 Pz Pzv : ℕ}
    {W : List (Fin m → ℤ)} {t : Fin m → ℤ}
    (hbeta : x.regs beta = radix w) (hf : x.regs frontier = F) (hpw : x.regs pw = Pw)
    (hnw : x.regs nw = W.length) (hcur : x.regs cur = Pc) (hp1 : x.regs p1 = P1)
    (hpz : x.regs pz = Pz) (hpzv : x.regs pzv = Pzv) (hlen : x.regs len = m)
    (hWat : VNListAt w x.mem Pw W F) (htat : PVecAt w x.mem Pc t F) (h1 : IntAt w x.mem P1 1 F)
    (hz : IntAt w x.mem Pz 0 F) (hzv : PVecAt w x.mem Pzv (0 : Fin m → ℤ) F)
    (htb : t ⬝ᵥ t < 2 ^ b) (hWb : ∀ v ∈ W, v ⬝ᵥ v < 2 ^ b)
    (hfit : Fits w (F + scanT m W.length b)) :
    ∃ y, ExecWithin w scanCall x y (scanT m W.length b) ∧
      IntAt w y.mem (y.regs bd) (scanF t 1 W).1 (y.regs frontier) ∧
      IntAt w y.mem (y.regs bq) (scanF t 1 W).2.1 (y.regs frontier) ∧
      IntAt w y.mem (y.regs d2) ((scanF t 1 W).1 + (scanF t 1 W).1) (y.regs frontier) ∧
      y.regs ord = (if (scanF t 1 W).1 + (scanF t 1 W).1 < (scanF t 1 W).2.1 then 0
        else if (scanF t 1 W).1 + (scanF t 1 W).1 = (scanF t 1 W).2.1 then 1 else 2) ∧
      F ≤ y.regs frontier ∧ y.regs frontier ≤ F + scanT m W.length b ∧
      (∀ c < F, y.mem c = x.mem c) ∧
      ∀ q : Fin 200, 130 ≤ q.val → q ∉ scanRegs → y.regs q = x.regs q := by
  have h1b : (1 : ℤ) ≤ 2 ^ b := one_le_pow₀ (by norm_num)
  unfold scanCall
  wram_exec [hpw, hnw, hcur, hp1, hpz, hpzv, hlen, hbeta, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  wram_call (ScanW.exec_rename (natBank (k := 110) (n := 200) (by norm_num)) (natBank_injective _)
    hw x₁ (W := W) (t := t) (S := 1) (b := b) (F := F) (Pw := Pw) (Pt := Pc) (Ps := P1) (Pz := Pz)
    (P1 := P1) (Pzv := Pzv)
    (by subst hx₁; wram_simp [hbeta]) (by subst hx₁; wram_simp [hf])
    (by subst hx₁; wram_simp [hpw]) (by subst hx₁; wram_simp [hnw])
    (by subst hx₁; wram_simp [hcur]) (by subst hx₁; wram_simp [hp1])
    (by subst hx₁; wram_simp [hpz]) (by subst hx₁; wram_simp [hp1])
    (by subst hx₁; wram_simp [hpzv]) (by subst hx₁; wram_simp [hlen])
    (by rw [em₁]; exact hWat) (by rw [em₁]; exact htat) (by rw [em₁]; exact h1)
    (by rw [em₁]; exact hz) (by rw [em₁]; exact h1) (by rw [em₁]; exact hzv) zero_le_one h1b htb
    hWb (hfit.of_le (by unfold scanT; omega)))
    with y₁ ⟨hbd₁, hbq₁, -, hd2₁, hord₁, hF₁a, hF₁b, hm₁, -, -, -, -, -, -, -, -, -, hout₁⟩
  obtain ⟨F₁, hF₁⟩ : ∃ g, y₁.regs sFrontier = g := ⟨_, rfl⟩
  obtain ⟨Bd, hBd⟩ : ∃ g, y₁.regs sBd = g := ⟨_, rfl⟩
  obtain ⟨Bq, hBq⟩ : ∃ g, y₁.regs sBq = g := ⟨_, rfl⟩
  obtain ⟨B2, hB2⟩ : ∃ g, y₁.regs sD2 = g := ⟨_, rfl⟩
  obtain ⟨O, hO⟩ : ∃ g, y₁.regs sOrd = g := ⟨_, rfl⟩
  have hbd₁' : IntAt w y₁.mem Bd (scanF t 1 W).1 F₁ := hF₁ ▸ hBd ▸ hbd₁
  have hbq₁' : IntAt w y₁.mem Bq (scanF t 1 W).2.1 F₁ := hF₁ ▸ hBq ▸ hbq₁
  have hd2₁' : IntAt w y₁.mem B2 ((scanF t 1 W).1 + (scanF t 1 W).1) F₁ := hF₁ ▸ hB2 ▸ hd2₁
  have hord₁' : O = (if (scanF t 1 W).1 + (scanF t 1 W).1 < (scanF t 1 W).2.1 then 0
      else if (scanF t 1 W).1 + (scanF t 1 W).1 = (scanF t 1 W).2.1 then 1 else 2) := hO ▸ hord₁
  have hF₁a' : F ≤ F₁ := hF₁ ▸ hF₁a
  have hF₁b' : F₁ ≤ F + ScanW.time m W.length b := hF₁ ▸ hF₁b
  wram_exec [hF₁, hBd, hBq, hB2, hO]
  refine ⟨by unfold scanT; omega, by wram_simp; exact hbd₁', by wram_simp; exact hbq₁',
    by wram_simp; exact hd2₁', by wram_simp; exact hord₁', by wram_simp; omega,
    by wram_simp; unfold scanT; omega, fun c hc => by wram_simp; rw [hm₁ c hc, em₁],
    fun q hq hS => ?_⟩
  simp only [scanRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hS
  obtain ⟨n₁, n₂, n₃, n₄, n₅⟩ := hS
  wram_simp
  rw [hout₁ q (natBank_ne _ (by omega))]
  have b₁ : q ≠ sPw := scan_fin_ne hq (by decide)
  have b₂ : q ≠ sNw := scan_fin_ne hq (by decide)
  have b₃ : q ≠ sPt := scan_fin_ne hq (by decide)
  have b₄ : q ≠ sPs := scan_fin_ne hq (by decide)
  have b₅ : q ≠ sPz := scan_fin_ne hq (by decide)
  have b₆ : q ≠ sP1 := scan_fin_ne hq (by decide)
  have b₇ : q ≠ sPzv := scan_fin_ne hq (by decide)
  have b₈ : q ≠ sLen := scan_fin_ne hq (by decide)
  have b₉ : q ≠ sBeta := scan_fin_ne hq (by decide)
  have b₁₀ : q ≠ sFrontier := scan_fin_ne hq (by decide)
  subst hx₁; wram_simp

/-! ### `CVPP2` in the bank -/

/-- `Cvpp2W` in the bank on the current target with the scale at `sc` and the fuel at `pow2`; the
result becomes the current target. -/
def cvpp2Call : Code .standard 200 := ram[
  cPw ← pw; cNw ← nw; cPt ← cur; cPs ← sc; cPz ← pz; cP1 ← p1; cPzv ← pzv; cLen ← len;
  cPow2 ← pow2; cBeta ← beta; cFrontier ← frontier;
  ⟪Cvpp2W.program.rename (natBank (by norm_num))⟫;
  frontier ← cFrontier; cur ← cRes ]

/-- **`CVPP2` in the bank** (`Cvpp2W.exec`). -/
theorem cvpp2Call_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 200) {m F b P Pw Pc Ps P1 Pz Pzv : ℕ}
    {W : List (Fin m → ℤ)} {t : Fin m → ℤ} {S : ℤ}
    (hbeta : x.regs beta = radix w) (hf : x.regs frontier = F) (hpw : x.regs pw = Pw)
    (hnw : x.regs nw = W.length) (hcur : x.regs cur = Pc) (hsc : x.regs sc = Ps)
    (hp1 : x.regs p1 = P1) (hpz : x.regs pz = Pz) (hpzv : x.regs pzv = Pzv)
    (hlen : x.regs len = m) (hpow : x.regs pow2 = P)
    (hWat : VNListAt w x.mem Pw W F) (htat : PVecAt w x.mem Pc t F) (hsat : IntAt w x.mem Ps S F)
    (h1 : IntAt w x.mem P1 1 F) (hz : IntAt w x.mem Pz 0 F)
    (hzv : PVecAt w x.mem Pzv (0 : Fin m → ℤ) F)
    (hS : 0 < S) (hSb : S ≤ 2 ^ b) (hWb : ∀ v ∈ W, v ⬝ᵥ v < 2 ^ b)
    (htr : ∀ s ∈ cvpp2TraceZ (W.map (S • ·)) P t, s ⬝ᵥ s < 2 ^ b)
    (hfit : Fits w (F + cvpp2T m W.length P b)) :
    ∃ y, ExecWithin w cvpp2Call x y (cvpp2T m W.length P b) ∧
      PVecAt w y.mem (y.regs cur) (cvpp2Z (W.map (S • ·)) P t) (y.regs frontier) ∧
      F ≤ y.regs frontier ∧ y.regs frontier ≤ F + cvpp2T m W.length P b ∧
      (∀ c < F, y.mem c = x.mem c) ∧
      ∀ q : Fin 200, 130 ≤ q.val → q ≠ frontier → q ≠ cur → y.regs q = x.regs q := by
  unfold cvpp2Call
  wram_exec [hpw, hnw, hcur, hsc, hpz, hp1, hpzv, hlen, hpow, hbeta, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  wram_call (Cvpp2W.exec_rename (natBank (k := 130) (n := 200) (by norm_num))
    (natBank_injective _) hw x₁ (W := W) (t := t) (S := S) (b := b) (f := P) (F := F) (Pw := Pw)
    (Pt := Pc) (Ps := Ps) (Pz := Pz) (P1 := P1) (Pzv := Pzv)
    (by subst hx₁; wram_simp [hbeta]) (by subst hx₁; wram_simp [hf])
    (by subst hx₁; wram_simp [hpw]) (by subst hx₁; wram_simp [hnw])
    (by subst hx₁; wram_simp [hcur]) (by subst hx₁; wram_simp [hsc])
    (by subst hx₁; wram_simp [hpz]) (by subst hx₁; wram_simp [hp1])
    (by subst hx₁; wram_simp [hpzv]) (by subst hx₁; wram_simp [hlen])
    (by subst hx₁; wram_simp [hpow])
    (by rw [em₁]; exact hWat) (by rw [em₁]; exact htat) (by rw [em₁]; exact hsat)
    (by rw [em₁]; exact hz) (by rw [em₁]; exact h1) (by rw [em₁]; exact hzv) hS hSb hWb htr
    (hfit.of_le (by unfold cvpp2T; omega)))
    with y₁ ⟨hres₁, hF₁a, hF₁b, hm₁, -, -, -, -, -, -, -, -, -, -, hout₁⟩
  obtain ⟨F₁, hF₁⟩ : ∃ g, y₁.regs cFrontier = g := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ g, y₁.regs cRes = g := ⟨_, rfl⟩
  have hres₁' : PVecAt w y₁.mem R (cvpp2Z (W.map (S • ·)) P t) F₁ := hF₁ ▸ hR ▸ hres₁
  have hF₁a' : F ≤ F₁ := hF₁ ▸ hF₁a
  have hF₁b' : F₁ ≤ F + Cvpp2W.time m W.length P b := hF₁ ▸ hF₁b
  wram_exec [hF₁, hR]
  refine ⟨by unfold cvpp2T; omega, by wram_simp; exact hres₁', by wram_simp; omega,
    by wram_simp; unfold cvpp2T; omega, fun c hc => by wram_simp; rw [hm₁ c hc, em₁],
    fun q hq h₁ h₂ => ?_⟩
  wram_simp
  rw [hout₁ q (natBank_ne _ (by omega))]
  have b₁ : q ≠ cPw := scan_fin_ne hq (by decide)
  have b₂ : q ≠ cNw := scan_fin_ne hq (by decide)
  have b₃ : q ≠ cPt := scan_fin_ne hq (by decide)
  have b₄ : q ≠ cPs := scan_fin_ne hq (by decide)
  have b₅ : q ≠ cPz := scan_fin_ne hq (by decide)
  have b₆ : q ≠ cP1 := scan_fin_ne hq (by decide)
  have b₇ : q ≠ cPzv := scan_fin_ne hq (by decide)
  have b₈ : q ≠ cLen := scan_fin_ne hq (by decide)
  have b₉ : q ≠ cPow2 := scan_fin_ne hq (by decide)
  have b₁₀ : q ≠ cBeta := scan_fin_ne hq (by decide)
  have b₁₁ : q ≠ cFrontier := scan_fin_ne hq (by decide)
  subst hx₁; wram_simp

/-! ### The depth -/

/-- **The fuel of `CVPP`**: `e = 2D − 1` (`IntSub`), `q = e/Q` (`IntDiv`), the bit length of `q`
(`NatBitLen` on its magnitude block), plus `2`. -/
def depthCall : Code .standard 200 := ram[
  ⟪subCall d2 p1 e⟫; ⟪divCall e bq qd⟫;
  tmp ← qd + one; bPa ← tmp; bHalf ← half;
  ⟪NatBitLen.program.rename (natBank (by norm_num))⟫;
  fuel ← bOut; fuel ← fuel + two ]

/-- The registers from `130` on written by `depthCall`. -/
def depthRegs : List (Fin 200) := [frontier, e, qd, tmp, fuel]

/-- **The depth on the word RAM**: for integers `2D` (at `d2`), `Q` (at `bq`) and `1` (at `p1`)
with `1 ≤ D < 2ᵇ` and `0 < Q ≤ 2^{2b}`, `depthCall` sets `fuel` to the bit length of `(2D − 1)/Q`
plus `2`, within `depthT b` instructions and cells. -/
theorem depthCall_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 200) {F b A2 Bq P1 : ℕ} {D Q : ℤ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = F)
    (hd2 : x.regs d2 = A2) (hbq : x.regs bq = Bq) (hp1 : x.regs p1 = P1)
    (hone : x.regs one = 1) (htwo : x.regs two = 2)
    (h2 : IntAt w x.mem A2 (D + D) F) (hq : IntAt w x.mem Bq Q F) (h1 : IntAt w x.mem P1 1 F)
    (hD1 : 1 ≤ D) (hDb : D < 2 ^ b) (hQ0 : 0 < Q) (hQb : Q ≤ 2 ^ (2 * b))
    (hfit : Fits w (F + depthT b)) :
    ∃ y, ExecWithin w depthCall x y (depthT b) ∧
      y.regs fuel = ((2 * D - 1) / Q).natAbs.size + 2 ∧
      F ≤ y.regs frontier ∧ y.regs frontier ≤ F + depthT b ∧ (∀ c < F, y.mem c = x.mem c) ∧
      ∀ q : Fin 200, 130 ≤ q.val → q ∉ depthRegs → y.regs q = x.regs q := by
  have hE : depthT b = subT (ScanW.digB b) + divT (ScanW.digB b) +
      NatBitLen.time (ScanW.digB b) + 10 := rfl
  -- the bounds
  have hpow : (2 : ℤ) ^ (b + 1) = 2 * 2 ^ b := by ring
  have h2n : (D + D).natAbs < 2 ^ (b + 1) := by
    have : (((D + D).natAbs : ℕ) : ℤ) < 2 ^ (b + 1) := by
      rw [Int.natCast_natAbs, abs_of_pos (by omega)]; omega
    exact_mod_cast this
  have hen : (D + D - 1).natAbs < 2 ^ (b + 1) := by
    have : (((D + D - 1).natAbs : ℕ) : ℤ) < 2 ^ (b + 1) := by
      rw [Int.natCast_natAbs, abs_of_pos (by omega)]; omega
    exact_mod_cast this
  have hQn : Q.natAbs < 2 ^ (2 * b + 1) := by
    have h3 : (2 : ℤ) ^ (2 * b) < 2 ^ (2 * b + 1) := pow_lt_pow_right₀ (by norm_num) (by omega)
    have : ((Q.natAbs : ℕ) : ℤ) < 2 ^ (2 * b + 1) := by
      rw [Int.natCast_natAbs, abs_of_pos hQ0]; omega
    exact_mod_cast this
  have hdig : b + 1 ≤ ScanW.digB b := by unfold ScanW.digB; omega
  have hdig2 : 2 * b + 1 ≤ ScanW.digB b := by unfold ScanW.digB; omega
  have hL2 : digitLen w (D + D).natAbs ≤ ScanW.digB b :=
    (digitLen_le_of_lt_pow hw h2n).trans hdig
  have hLe : digitLen w (D + D - 1).natAbs ≤ ScanW.digB b :=
    (digitLen_le_of_lt_pow hw hen).trans hdig
  have hLQ : digitLen w Q.natAbs ≤ ScanW.digB b := (digitLen_le_of_lt_pow hw hQn).trans hdig2
  have hL1 : digitLen w (1 : ℤ).natAbs ≤ ScanW.digB b := by
    rw [Int.natAbs_one, digitLen_one hw]; unfold ScanW.digB; omega
  have hlog : Nat.log 2 (D + D - 1).natAbs + 1 ≤ ScanW.digB b := by
    rcases Nat.eq_zero_or_pos (D + D - 1).natAbs with h0 | hpos
    · rw [h0]; simp; unfold ScanW.digB; omega
    · have := Nat.log_lt_of_lt_pow hpos.ne' hen
      omega
  -- the quotient
  have hqd0 : 0 ≤ (D + D - 1) / Q := Int.ediv_nonneg (by omega) hQ0.le
  have hqdle : (D + D - 1) / Q ≤ D + D - 1 := Int.ediv_le_self _ (by omega)
  have hqn : ((D + D - 1) / Q).natAbs < 2 ^ (b + 1) := by
    have : ((((D + D - 1) / Q).natAbs : ℕ) : ℤ) < 2 ^ (b + 1) := by
      rw [Int.natCast_natAbs, abs_of_nonneg hqd0]; omega
    exact_mod_cast this
  have hqlog : Nat.log 2 ((D + D - 1) / Q).natAbs + 1 ≤ b + 1 := by
    rcases Nat.eq_zero_or_pos ((D + D - 1) / Q).natAbs with h0 | hpos
    · rw [h0]; simp
    · have := Nat.log_lt_of_lt_pow hpos.ne' hqn
      omega
  have hbt : NatBitLen.time (Nat.log 2 ((D + D - 1) / Q).natAbs + 1) ≤
      NatBitLen.time (ScanW.digB b) := by
    unfold NatBitLen.time; omega
  have hbD : b + 3 ≤ depthT b := by unfold depthT NatBitLen.time ScanW.digB; omega
  -- 1. `e = 2D − 1`
  unfold depthCall
  wram_exec
  wram_call (subCall_exec hw x (a := d2) (b := p1) (d := e) (by decide) (by decide) (L := ScanW.digB b)
    hbeta hf hd2 hp1 h2 h1 hL2 hL1 (hfit.of_le (by omega)))
    with y₁ ⟨he₁, hint₁, hF₁a, hF₁b, hm₁, hk₁⟩
  obtain ⟨F₁, hF₁⟩ : ∃ g, y₁.regs frontier = g := ⟨_, rfl⟩
  rw [hF₁] at hint₁ hF₁a hF₁b
  have y₁bq : y₁.regs bq = Bq := by rw [hk₁ bq (by decide) (by decide) (by decide), hbq]
  have y₁beta : y₁.regs beta = radix w := by
    rw [hk₁ beta (by decide) (by decide) (by decide), hbeta]
  have y₁half : y₁.regs half = w / 2 := by
    rw [hk₁ half (by decide) (by decide) (by decide), hhalf]
  -- 2. `q = e / Q`
  wram_exec
  wram_call (divCall_exec hw y₁ (a := e) (b := bq) (d := qd) (by decide) (by decide)
    (L := ScanW.digB b) (z₁ := D + D - 1) (z₂ := Q) y₁beta y₁half hF₁ he₁ y₁bq hint₁
    ((hq.mono_mem fun c hc => hm₁ c hc).mono (by omega)) hQ0.ne' hlog hLe hLQ
    (hfit.of_le (by omega)))
    with y₂ ⟨hqd₂, hint₂, hF₂a, hF₂b, hm₂, hk₂⟩
  obtain ⟨F₂, hF₂⟩ : ∃ g, y₂.regs frontier = g := ⟨_, rfl⟩
  obtain ⟨Qd, hQd⟩ : ∃ g, y₂.regs qd = g := ⟨_, rfl⟩
  rw [hF₂] at hint₂ hF₂a hF₂b
  rw [hQd] at hint₂ hqd₂
  have y₂one : y₂.regs one = 1 := by
    rw [hk₂ one (by decide) (by decide) (by decide), hk₁ one (by decide) (by decide) (by decide),
      hone]
  have y₂two : y₂.regs two = 2 := by
    rw [hk₂ two (by decide) (by decide) (by decide), hk₁ two (by decide) (by decide) (by decide),
      htwo]
  have y₂half : y₂.regs half = w / 2 := by
    rw [hk₂ half (by decide) (by decide) (by decide), y₁half]
  -- 3. the bit length of `q`
  obtain ⟨hsg, hnat⟩ := hint₂
  have hQd1 : Fits w (Qd + 1) := hfit.of_le (by have := hnat.lt; omega)
  wram_exec [hQd, y₂one, y₂half]
  refine WP.name fun x₃ hx₃ => ?_
  have em₃ : x₃.mem = y₂.mem := by subst hx₃; rfl
  wram_call (NatBitLen.exec_rename (natBank (k := 9) (n := 200) (by norm_num))
    (natBank_injective _) hw x₃ (A := ((D + D - 1) / Q).natAbs)
    (by subst hx₃; wram_simp [y₂half])
    (by subst hx₃; wram_simp; exact hnat.1)
    (by subst hx₃; wram_simp; exact hfit.of_le (by have := hnat.2; omega))
    (hfit.of_le (by omega)))
    with y₃ ⟨hout₃, hm₃, -, -, hk₃⟩
  have hout₃' : y₃.regs bOut = ((D + D - 1) / Q).natAbs.size := by
    rw [size_eq_ite]; exact hout₃
  have y₃two : y₃.regs two = 2 := by
    rw [hk₃ two (natBank_ne _ (by decide))]; subst hx₃; wram_simp [y₂two]
  have hsz : ((D + D - 1) / Q).natAbs.size ≤ b + 1 := Nat.size_le.mpr hqn
  have hfz : Fits w (((D + D - 1) / Q).natAbs.size + 2) := hfit.of_le (by omega)
  wram_exec [hout₃', y₃two]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · wram_simp
    rw [show 2 * D - 1 = D + D - 1 by ring]
  · wram_simp
    rw [hk₃ frontier (natBank_ne _ (by decide))]; subst hx₃; wram_simp [hF₂]; omega
  · wram_simp
    rw [hk₃ frontier (natBank_ne _ (by decide))]; subst hx₃; wram_simp [hF₂]; omega
  · intro c hc; wram_simp; rw [hm₃, em₃, hm₂ c (by omega), hm₁ c hc]
  · intro q hq hS
    simp only [depthRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hS
    obtain ⟨n₁, n₂, n₃, n₄, n₅⟩ := hS
    wram_simp
    rw [hk₃ q (natBank_ne _ (by omega))]
    have b₁ : q ≠ bPa := scan_fin_ne hq (by decide)
    have b₂ : q ≠ bHalf := scan_fin_ne hq (by decide)
    subst hx₃; wram_simp
    rw [hk₂ q hq n₁ n₃, hk₁ q hq n₁ n₂]

/-! ### One round -/

/-- **One round of `CVPP`**: scan the current target (scale `1`); stop if `2D ≤ Q` (the counter
jumps to the fuel); else the scale `sc = (D − 1)/Q + 1` (`IntSub`, `IntDiv`, `IntAdd`), `CVPP2`
with it, and count the round. -/
def roundBody : Code .standard 200 := ram[
  ⟪scanCall⟫;
  if ord < two then [ cnt ← fuel ] else [
    ⟪subCall bd p1 e⟫; ⟪divCall e bq qd⟫; ⟪addCall qd p1 sc⟫; ⟪cvpp2Call⟫; cnt ← cnt + one ] ]

/-- **The loop invariant of `CVPP`**: the inputs are in place, the counter is at most the fuel
`fu`, the frontier has moved by at most `E` cells per counted round, memory below `F₀` is `M₀`, and
the current target `t'` satisfies `cvppLoopZ W P (fu − cnt) t' = cvppLoopZ W P fu t` with the size
hypothesis `CvppBounded W P (2ᵇ) (fu − cnt) t'`. -/
def Inv (w : ℕ) {m : ℕ} (W : List (Fin m → ℤ)) (P fu : ℕ) (t : Fin m → ℤ)
    (Pw Pt Pz Pzv P1 F₀ E b : ℕ) (M₀ : ℕ → ℕ) (y : Data 200) : Prop :=
  y.regs pw = Pw ∧ y.regs nw = W.length ∧ y.regs pt = Pt ∧ y.regs pz = Pz ∧ y.regs pzv = Pzv ∧
    y.regs len = m ∧ y.regs pow2 = P ∧ y.regs beta = radix w ∧ y.regs half = w / 2 ∧
    y.regs p1 = P1 ∧ y.regs one = 1 ∧ y.regs two = 2 ∧ y.regs fuel = fu ∧ y.regs cnt ≤ fu ∧
    F₀ ≤ y.regs frontier ∧ y.regs frontier ≤ F₀ + y.regs cnt * E ∧
    (∀ c < F₀, y.mem c = M₀ c) ∧
    ∃ t' : Fin m → ℤ, PVecAt w y.mem (y.regs cur) t' (y.regs frontier) ∧
      cvppLoopZ W P (fu - y.regs cnt) t' = cvppLoopZ W P fu t ∧
      CvppBounded W P (2 ^ b) (fu - y.regs cnt) t'

/-- The registers from `130` on written by a round, apart from the counter. -/
def roundRegs : List (Fin 200) := [frontier, bd, bq, d2, ord, e, qd, sc, cur]

/-- **One round keeps the invariant** and lowers `fu − cnt`. -/
theorem round_exec {w : ℕ} (hw : 2 ≤ w) {m F₀ b P fu Pw Pt Pz Pzv P1 : ℕ} {M₀ : ℕ → ℕ}
    {W : List (Fin m → ℤ)} {t : Fin m → ℤ}
    (hWat : VNListAt w M₀ Pw W F₀) (hz : IntAt w M₀ Pz 0 F₀) (h1 : IntAt w M₀ P1 1 F₀)
    (hzv : PVecAt w M₀ Pzv (0 : Fin m → ℤ) F₀) (hWb : ∀ v ∈ W, v ⬝ᵥ v < 2 ^ b)
    (hfit : Fits w (F₀ + fu * roundTime m W.length P b))
    (y : Data 200) (hy : Inv w W P fu t Pw Pt Pz Pzv P1 F₀ (roundTime m W.length P b) b M₀ y)
    (hc : (Cond.lt cnt fuel).Holds y) :
    ∃ z, ExecWithin w roundBody y z (roundTime m W.length P b) ∧
      Inv w W P fu t Pw Pt Pz Pzv P1 F₀ (roundTime m W.length P b) b M₀ z ∧
      fu - z.regs cnt < fu - y.regs cnt := by
  obtain ⟨ypw, ynw, ypt, ypz, ypzv, ylen, ypow, ybeta, yhalf, yp1, yone, ytwo, yfuel, hcf,
    hF₀y, hyF, hyM, t', ht', hrel, hbd⟩ := hy
  rw [Cond.holds_lt, yfuel] at hc
  obtain ⟨c, hcv⟩ : ∃ c, y.regs cnt = c := ⟨_, rfl⟩
  rw [hcv] at hc hcf hyF hrel hbd ⊢
  obtain ⟨k, hk⟩ : ∃ k, fu - c = k + 1 := ⟨fu - c - 1, by omega⟩
  rw [hk] at hrel hbd
  obtain ⟨ht'b, hnext⟩ := hbd
  obtain ⟨Fy, hFy⟩ : ∃ g, y.regs frontier = g := ⟨_, rfl⟩
  obtain ⟨Pc, hPc⟩ : ∃ g, y.regs cur = g := ⟨_, rfl⟩
  rw [hFy] at hF₀y hyF ht'
  rw [hPc] at ht'
  -- the data below `Fy`
  have hWy : VNListAt w y.mem Pw W Fy := (hWat.mono_mem hyM).mono hF₀y
  have hzy : IntAt w y.mem Pz 0 Fy := (hz.mono_mem hyM).mono hF₀y
  have h1y : IntAt w y.mem P1 1 Fy := (h1.mono_mem hyM).mono hF₀y
  have hzvy : PVecAt w y.mem Pzv (0 : Fin m → ℤ) Fy := (hzv.mono_mem hyM).mono hF₀y
  -- the costs
  have hcE : (c + 1) * roundTime m W.length P b ≤ fu * roundTime m W.length P b :=
    Nat.mul_le_mul_right _ hc
  have hsE : (c + 1) * roundTime m W.length P b = c * roundTime m W.length P b +
      roundTime m W.length P b := Nat.succ_mul _ _
  have hE : roundTime m W.length P b = scanT m W.length b + 2 * subT (ScanW.digB b) +
      divT (ScanW.digB b) + cvpp2T m W.length P b + 10 := rfl
  have hE0 : c + 1 ≤ (c + 1) * roundTime m W.length P b :=
    Nat.le_mul_of_pos_right _ (by rw [hE]; omega)
  have hfc : Fits w (c + 1) := hfit.of_le (by omega)
  -- the scan of the current target
  obtain ⟨hargs, hD0, hQ0⟩ := scan_argmaxZ_one t' W
  unfold roundBody
  wram_exec
  wram_call (scanCall_exec hw y (W := W) (t := t') (b := b) ybeta hFy ypw ynw hPc yp1 ypz ypzv
    ylen hWy ht' h1y hzy hzvy ht'b hWb (hfit.of_le (by omega)))
    with y₁ ⟨hbd₁, hbq₁, hd2₁, hord₁, hF₁a, hF₁b, hm₁, hk₁⟩
  obtain ⟨F₁, hF₁⟩ : ∃ g, y₁.regs frontier = g := ⟨_, rfl⟩
  rw [hF₁] at hbd₁ hbq₁ hd2₁ hF₁a hF₁b
  have k₁ : ∀ q : Fin 200, 130 ≤ q.val → q ∉ scanRegs → y₁.regs q = y.regs q := hk₁
  have y₁two : y₁.regs two = 2 := by rw [k₁ two (by decide) (by decide), ytwo]
  have y₁fuel : y₁.regs fuel = fu := by rw [k₁ fuel (by decide) (by decide), yfuel]
  have hm₁₀ : ∀ c' < F₀, y₁.mem c' = M₀ c' := fun c' hc' => by
    rw [hm₁ c' (by omega), hyM c' hc']
  by_cases htest : (scanF t' 1 W).1 + (scanF t' 1 W).1 ≤ (scanF t' 1 W).2.1
  · -- the test holds: stop
    obtain ⟨o, ho⟩ : ∃ o, y₁.regs ord = o := ⟨_, rfl⟩
    have ho2 : o < 2 := by
      rw [← ho, hord₁]
      split_ifs <;> omega
    have hle1 : (argmaxZ t' W).1 ≤ 1 := by
      rw [hargs, scan_test_iff hQ0]; omega
    have hstop : cvppLoopZ W P (k + 1) t' = t' := by
      rw [cvppLoopZ, ite_eq_left hle1]
    wram_exec [ho, y₁two, y₁fuel]
    refine ⟨?_, by wram_simp; omega⟩
    unfold Inv
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · wram_simp; rw [k₁ pw (by decide) (by decide), ypw]
    · wram_simp; rw [k₁ nw (by decide) (by decide), ynw]
    · wram_simp; rw [k₁ pt (by decide) (by decide), ypt]
    · wram_simp; rw [k₁ pz (by decide) (by decide), ypz]
    · wram_simp; rw [k₁ pzv (by decide) (by decide), ypzv]
    · wram_simp; rw [k₁ len (by decide) (by decide), ylen]
    · wram_simp; rw [k₁ pow2 (by decide) (by decide), ypow]
    · wram_simp; rw [k₁ beta (by decide) (by decide), ybeta]
    · wram_simp; rw [k₁ half (by decide) (by decide), yhalf]
    · wram_simp; rw [k₁ p1 (by decide) (by decide), yp1]
    · wram_simp; rw [k₁ one (by decide) (by decide), yone]
    · wram_simp; exact y₁two
    · wram_simp; exact y₁fuel
    · wram_simp; omega
    · wram_simp [hF₁]; omega
    · wram_simp [hF₁]
      have : F₀ + (c + 1) * roundTime m W.length P b ≤ F₀ + fu * roundTime m W.length P b := by
        omega
      omega
    · intro c' hc'; wram_simp; exact hm₁₀ c' hc'
    · refine ⟨t', ?_, ?_, ?_⟩
      · wram_simp [hF₁]
        rw [k₁ cur (by decide) (by decide), hPc]
        exact (ht'.mono_mem fun c' hc' => hm₁ c' hc').mono hF₁a
      · wram_simp
        rw [cvppLoopZ, ← hrel, hstop]
      · wram_simp
        trivial
  · -- the test fails: the scale and `CVPP2`
    have hord₁' : y₁.regs ord = 2 := by
      rw [hord₁, ite_eq_right (by omega), ite_eq_right (by omega)]
    have hnle1 : ¬ (argmaxZ t' W).1 ≤ 1 := by
      rw [hargs, scan_test_iff hQ0]; omega
    have hD1 : 1 ≤ (scanF t' 1 W).1 := by omega
    have hsc : ((scaleOf (argmaxZ t' W).1 : ℕ) : ℤ) = ((scanF t' 1 W).1 - 1) / (scanF t' 1 W).2.1 + 1 := by
      rw [hargs]; exact cvpp_scaleOf_eq hD1 hQ0
    have hgo : cvppLoopZ W P (k + 1) t' = cvppLoopZ W P k
        (cvpp2Z (W.map ((((scanF t' 1 W).1 - 1) / (scanF t' 1 W).2.1 + 1) • ·)) P t') := by
      rw [cvppLoopZ, ite_eq_right hnle1, hsc]
    obtain ⟨htr, hbdk⟩ := hnext hnle1
    rw [hsc] at htr hbdk
    -- the bounds
    have hstS : ScanState t' 1 W (scanF t' 1 W) := by
      have := scanState_take t' 1 W W.length
      rwa [List.take_length] at this
    obtain ⟨hDb, -, hQb, -⟩ := hstS.bounds zero_le_one (one_le_pow₀ (by norm_num)) ht'b hWb
    have hDb' : (scanF t' 1 W).1 < 2 ^ b := by
      have : (scanF t' 1 W).1 ≤ ((scanF t' 1 W).1.natAbs : ℤ) := Int.le_natAbs
      linarith
    have hq0 : 0 ≤ ((scanF t' 1 W).1 - 1) / (scanF t' 1 W).2.1 :=
      Int.ediv_nonneg (by omega) hQ0.le
    have hqle : ((scanF t' 1 W).1 - 1) / (scanF t' 1 W).2.1 ≤ (scanF t' 1 W).1 - 1 :=
      Int.ediv_le_self _ (by omega)
    have hdig : b + 1 ≤ ScanW.digB b := by unfold ScanW.digB; omega
    have hdig2 : 2 * b + 1 ≤ ScanW.digB b := by unfold ScanW.digB; omega
    have hnat : ∀ z : ℤ, 0 ≤ z → z < 2 ^ b → z.natAbs < 2 ^ (b + 1) := by
      intro z hz0 hzb
      have h2 : (2 : ℤ) ^ b < 2 ^ (b + 1) := pow_lt_pow_right₀ (by norm_num) (by omega)
      have : ((z.natAbs : ℕ) : ℤ) < 2 ^ (b + 1) := by
        rw [Int.natCast_natAbs, abs_of_nonneg hz0]; linarith
      exact_mod_cast this
    have hLD : digitLen w (scanF t' 1 W).1.natAbs ≤ ScanW.digB b :=
      (digitLen_le_of_lt_pow hw (hnat _ hD0 hDb')).trans hdig
    have hLe : digitLen w ((scanF t' 1 W).1 - 1).natAbs ≤ ScanW.digB b :=
      (digitLen_le_of_lt_pow hw (hnat _ (by omega) (by omega))).trans hdig
    have hLq : digitLen w (((scanF t' 1 W).1 - 1) / (scanF t' 1 W).2.1).natAbs ≤ ScanW.digB b :=
      (digitLen_le_of_lt_pow hw (hnat _ hq0 (by omega))).trans hdig
    have hQn : (scanF t' 1 W).2.1.natAbs < 2 ^ (2 * b + 1) := by
      have h3 : (2 : ℤ) ^ (2 * b) < 2 ^ (2 * b + 1) := pow_lt_pow_right₀ (by norm_num) (by omega)
      have : (((scanF t' 1 W).2.1.natAbs : ℕ) : ℤ) < 2 ^ (2 * b + 1) := by
        rw [Int.natCast_natAbs, abs_of_pos hQ0]; omega
      exact_mod_cast this
    have hLQ : digitLen w (scanF t' 1 W).2.1.natAbs ≤ ScanW.digB b :=
      (digitLen_le_of_lt_pow hw hQn).trans hdig2
    have hL1 : digitLen w (1 : ℤ).natAbs ≤ ScanW.digB b := by
      rw [Int.natAbs_one, digitLen_one hw]; unfold ScanW.digB; omega
    have hlog : Nat.log 2 ((scanF t' 1 W).1 - 1).natAbs + 1 ≤ ScanW.digB b := by
      rcases Nat.eq_zero_or_pos ((scanF t' 1 W).1 - 1).natAbs with h0 | hpos
      · rw [h0]; simp; unfold ScanW.digB; omega
      · have := Nat.log_lt_of_lt_pow hpos.ne' (hnat _ (by omega) (by omega))
        omega
    obtain ⟨Bd, hBd⟩ : ∃ g, y₁.regs bd = g := ⟨_, rfl⟩
    obtain ⟨Bq, hBq⟩ : ∃ g, y₁.regs bq = g := ⟨_, rfl⟩
    rw [hBd] at hbd₁
    rw [hBq] at hbq₁
    have y₁p1 : y₁.regs p1 = P1 := by rw [k₁ p1 (by decide) (by decide), yp1]
    have y₁beta : y₁.regs beta = radix w := by rw [k₁ beta (by decide) (by decide), ybeta]
    have y₁half : y₁.regs half = w / 2 := by rw [k₁ half (by decide) (by decide), yhalf]
    have h1₁ : IntAt w y₁.mem P1 1 F₁ := (h1y.mono_mem fun c' hc' => hm₁ c' hc').mono hF₁a
    -- 1. `e = D − 1`
    wram_exec [hord₁', y₁two]
    wram_call (subCall_exec hw y₁ (a := bd) (b := p1) (d := e) (by decide) (by decide)
      (L := ScanW.digB b) y₁beta hF₁ hBd y₁p1 hbd₁ h1₁ hLD hL1 (hfit.of_le (by omega)))
      with y₂ ⟨he₂, hint₂, hF₂a, hF₂b, hm₂, hk₂⟩
    obtain ⟨F₂, hF₂⟩ : ∃ g, y₂.regs frontier = g := ⟨_, rfl⟩
    rw [hF₂] at hint₂ hF₂a hF₂b
    have y₂bq : y₂.regs bq = Bq := by rw [hk₂ bq (by decide) (by decide) (by decide), hBq]
    have y₂beta : y₂.regs beta = radix w := by
      rw [hk₂ beta (by decide) (by decide) (by decide), y₁beta]
    have y₂half : y₂.regs half = w / 2 := by
      rw [hk₂ half (by decide) (by decide) (by decide), y₁half]
    -- 2. `q = (D − 1)/Q`
    wram_exec
    wram_call (divCall_exec hw y₂ (a := e) (b := bq) (d := qd) (by decide) (by decide)
      (L := ScanW.digB b) (z₁ := (scanF t' 1 W).1 - 1) (z₂ := (scanF t' 1 W).2.1) y₂beta y₂half
      hF₂ he₂ y₂bq hint₂ ((hbq₁.mono_mem fun c' hc' => hm₂ c' hc').mono (by omega)) hQ0.ne' hlog
      hLe hLQ (hfit.of_le (by omega)))
      with y₃ ⟨hqd₃, hint₃, hF₃a, hF₃b, hm₃, hk₃⟩
    obtain ⟨F₃, hF₃⟩ : ∃ g, y₃.regs frontier = g := ⟨_, rfl⟩
    obtain ⟨Qd, hQd⟩ : ∃ g, y₃.regs qd = g := ⟨_, rfl⟩
    rw [hF₃] at hint₃ hF₃a hF₃b
    rw [hQd] at hint₃ hqd₃
    have y₃p1 : y₃.regs p1 = P1 := by
      rw [hk₃ p1 (by decide) (by decide) (by decide), hk₂ p1 (by decide) (by decide) (by decide),
        y₁p1]
    have y₃beta : y₃.regs beta = radix w := by
      rw [hk₃ beta (by decide) (by decide) (by decide), y₂beta]
    have hm₃₁ : ∀ c' < F₁, y₃.mem c' = y₁.mem c' := fun c' hc' => by
      rw [hm₃ c' (by omega), hm₂ c' hc']
    -- 3. `sc = q + 1`
    wram_exec
    wram_call (addCall_exec hw y₃ (a := qd) (b := p1) (d := sc) (by decide) (by decide)
      (L := ScanW.digB b) y₃beta hF₃ hQd y₃p1 hint₃
      ((h1₁.mono_mem hm₃₁).mono (by omega)) hLq hL1 (hfit.of_le (by omega)))
      with y₄ ⟨hsc₄, hint₄, hF₄a, hF₄b, hm₄, hk₄⟩
    obtain ⟨F₄, hF₄⟩ : ∃ g, y₄.regs frontier = g := ⟨_, rfl⟩
    rw [hF₄] at hint₄ hF₄a hF₄b
    have kk₄ : ∀ q : Fin 200, 130 ≤ q.val → q ∉ roundRegs → y₄.regs q = y.regs q := by
      intro q hq hS
      simp only [roundRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hS
      obtain ⟨n₁, n₂, n₃, n₄, n₅, n₆, n₇, n₈, n₉⟩ := hS
      rw [hk₄ q hq n₁ n₈, hk₃ q hq n₁ n₇, hk₂ q hq n₁ n₆]
      have hS' : q ∉ scanRegs := by
        simp only [scanRegs, List.mem_cons, List.not_mem_nil, or_false, not_or]
        exact ⟨n₁, n₂, n₃, n₄, n₅⟩
      exact k₁ q hq hS'
    have y₄cur : y₄.regs cur = Pc := by
      rw [hk₄ cur (by decide) (by decide) (by decide), hk₃ cur (by decide) (by decide) (by decide),
        hk₂ cur (by decide) (by decide) (by decide), k₁ cur (by decide) (by decide), hPc]
    have hm₄₀ : ∀ c' < Fy, y₄.mem c' = y.mem c' := fun c' hc' => by
      rw [hm₄ c' (by omega), hm₃ c' (by omega), hm₂ c' (by omega), hm₁ c' hc']
    -- 4. `CVPP2` with the scale
    have hS0 : 0 < ((scanF t' 1 W).1 - 1) / (scanF t' 1 W).2.1 + 1 := by omega
    have hSb : ((scanF t' 1 W).1 - 1) / (scanF t' 1 W).2.1 + 1 ≤ 2 ^ b := by omega
    wram_exec
    wram_call (cvpp2Call_exec hw y₄ (W := W) (t := t') (b := b) (P := P)
      (S := ((scanF t' 1 W).1 - 1) / (scanF t' 1 W).2.1 + 1)
      (by rw [kk₄ beta (by decide) (by decide), ybeta]) hF₄
      (by rw [kk₄ pw (by decide) (by decide), ypw]) (by rw [kk₄ nw (by decide) (by decide), ynw])
      y₄cur hsc₄ (by rw [kk₄ p1 (by decide) (by decide), yp1])
      (by rw [kk₄ pz (by decide) (by decide), ypz]) (by rw [kk₄ pzv (by decide) (by decide), ypzv])
      (by rw [kk₄ len (by decide) (by decide), ylen]) (by rw [kk₄ pow2 (by decide) (by decide), ypow])
      ((hWy.mono_mem hm₄₀).mono (by omega)) ((ht'.mono_mem hm₄₀).mono (by omega)) hint₄
      ((h1y.mono_mem hm₄₀).mono (by omega)) ((hzy.mono_mem hm₄₀).mono (by omega))
      ((hzvy.mono_mem hm₄₀).mono (by omega)) hS0 hSb hWb htr (hfit.of_le (by omega)))
      with y₅ ⟨hcur₅, hF₅a, hF₅b, hm₅, hk₅⟩
    obtain ⟨F₅, hF₅⟩ : ∃ g, y₅.regs frontier = g := ⟨_, rfl⟩
    rw [hF₅] at hcur₅ hF₅a hF₅b
    have kk : ∀ q : Fin 200, 130 ≤ q.val → q ∉ roundRegs → y₅.regs q = y.regs q := by
      intro q hq hS
      have hS' := hS
      simp only [roundRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hS'
      obtain ⟨n₁, -, -, -, -, -, -, -, n₉⟩ := hS'
      rw [hk₅ q hq n₁ n₉, kk₄ q hq hS]
    have y₅cnt : y₅.regs cnt = c := by rw [kk cnt (by decide) (by decide), hcv]
    have y₅one : y₅.regs one = 1 := by rw [kk one (by decide) (by decide), yone]
    wram_exec [y₅cnt, y₅one]
    refine ⟨?_, by wram_simp; omega⟩
    unfold Inv
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · wram_simp; rw [kk pw (by decide) (by decide), ypw]
    · wram_simp; rw [kk nw (by decide) (by decide), ynw]
    · wram_simp; rw [kk pt (by decide) (by decide), ypt]
    · wram_simp; rw [kk pz (by decide) (by decide), ypz]
    · wram_simp; rw [kk pzv (by decide) (by decide), ypzv]
    · wram_simp; rw [kk len (by decide) (by decide), ylen]
    · wram_simp; rw [kk pow2 (by decide) (by decide), ypow]
    · wram_simp; rw [kk beta (by decide) (by decide), ybeta]
    · wram_simp; rw [kk half (by decide) (by decide), yhalf]
    · wram_simp; rw [kk p1 (by decide) (by decide), yp1]
    · wram_simp; exact y₅one
    · wram_simp; rw [kk two (by decide) (by decide), ytwo]
    · wram_simp; rw [kk fuel (by decide) (by decide), yfuel]
    · wram_simp; omega
    · wram_simp [hF₅]; omega
    · wram_simp [hF₅]; omega
    · intro c' hc'
      wram_simp
      rw [hm₅ c' (by omega), hm₄₀ c' (by omega), hyM c' hc']
    · refine ⟨cvpp2Z (W.map ((((scanF t' 1 W).1 - 1) / (scanF t' 1 W).2.1 + 1) • ·)) P t', ?_, ?_,
        ?_⟩
      · wram_simp [hF₅]
        exact hcur₅
      · wram_simp
        rw [show fu - (c + 1) = k by omega, ← hgo]
        exact hrel
      · wram_simp
        rw [show fu - (c + 1) = k by omega]
        exact hbdk

/-! ### `CVPP` -/

/-- The loop of `CVPP`. -/
def loop : Code .standard 200 := .loop (.lt cnt fuel) roundBody

/-- After a first scan with `2D₀ > Q₀`: the fuel, the rounds, the result. -/
def tailCode : Code .standard 200 := ram[ ⟪depthCall⟫; cnt ← #0; ⟪loop⟫; res ← cur ]

/-- The instruction (and cell) bound of `tailCode`. -/
def tailT (m N P b : ℕ) : ℕ := depthT b + (b + 3) * (roundTime m N P b + 2) + 10

/-- **The instruction (and cell) bound of `CVPP`** on a list of `N` vectors of length `m`, with
fuel `P` for `CVPP2`, for squared norms below `2 ^ b`. -/
def time (m N P b : ℕ) : ℕ := scanT m N b + tailT m N P b + 30

/-- **The tail of `CVPP`** (after a first scan whose test fails): the result
`cvppLoopZ W P (depthZ (argmaxZ t W).1 + 2) t`. -/
theorem tail_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 200) {m F b P Pw Pt Pz Pzv P1 Bq A2 : ℕ}
    {W : List (Fin m → ℤ)} {t : Fin m → ℤ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = F)
    (hpw : x.regs pw = Pw) (hnw : x.regs nw = W.length) (hpt : x.regs pt = Pt)
    (hpz : x.regs pz = Pz) (hpzv : x.regs pzv = Pzv) (hlen : x.regs len = m)
    (hpow : x.regs pow2 = P) (hp1 : x.regs p1 = P1) (hone : x.regs one = 1)
    (htwo : x.regs two = 2) (hcur : x.regs cur = Pt) (hd2 : x.regs d2 = A2)
    (hbq : x.regs bq = Bq)
    (hWat : VNListAt w x.mem Pw W F) (htat : PVecAt w x.mem Pt t F) (hz : IntAt w x.mem Pz 0 F)
    (hzv : PVecAt w x.mem Pzv (0 : Fin m → ℤ) F) (h1 : IntAt w x.mem P1 1 F)
    (h2 : IntAt w x.mem A2 ((scanF t 1 W).1 + (scanF t 1 W).1) F)
    (hq : IntAt w x.mem Bq (scanF t 1 W).2.1 F)
    (htest : ¬ (scanF t 1 W).1 + (scanF t 1 W).1 ≤ (scanF t 1 W).2.1)
    (htb : t ⬝ᵥ t < 2 ^ b) (hWb : ∀ v ∈ W, v ⬝ᵥ v < 2 ^ b)
    (hbd : CvppBounded W P (2 ^ b) (depthZ (argmaxZ t W).1 + 2) t)
    (hfit : Fits w (F + tailT m W.length P b)) :
    ∃ y, ExecWithin w tailCode x y (tailT m W.length P b) ∧
      PVecAt w y.mem (y.regs res) (cvppLoopZ W P (depthZ (argmaxZ t W).1 + 2) t)
        (y.regs frontier) ∧
      F ≤ y.regs frontier ∧ y.regs frontier ≤ F + tailT m W.length P b ∧
      (∀ c < F, y.mem c = x.mem c) ∧ y.regs beta = radix w ∧ y.regs half = w / 2 ∧
      y.regs pw = Pw ∧ y.regs nw = W.length ∧ y.regs pt = Pt ∧ y.regs pz = Pz ∧
      y.regs pzv = Pzv ∧ y.regs len = m ∧ y.regs pow2 = P := by
  obtain ⟨hargs, hD0, hQ0⟩ := scan_argmaxZ_one t W
  have hD1 : 1 ≤ (scanF t 1 W).1 := by omega
  have hstS : ScanState t 1 W (scanF t 1 W) := by
    have := scanState_take t 1 W W.length
    rwa [List.take_length] at this
  obtain ⟨hDb, -, hQb, -⟩ := hstS.bounds zero_le_one (one_le_pow₀ (by norm_num)) htb hWb
  have hDb' : (scanF t 1 W).1 < 2 ^ b := by
    have : (scanF t 1 W).1 ≤ ((scanF t 1 W).1.natAbs : ℤ) := Int.le_natAbs
    linarith
  have hdepth : depthZ (argmaxZ t W).1 = ((2 * (scanF t 1 W).1 - 1) / (scanF t 1 W).2.1).natAbs.size := by
    rw [hargs]; exact cvpp_depthZ_eq hD1 hQ0
  have hsz : ((2 * (scanF t 1 W).1 - 1) / (scanF t 1 W).2.1).natAbs.size ≤ b + 1 := by
    have hq0 : 0 ≤ (2 * (scanF t 1 W).1 - 1) / (scanF t 1 W).2.1 :=
      Int.ediv_nonneg (by omega) hQ0.le
    have hqle : (2 * (scanF t 1 W).1 - 1) / (scanF t 1 W).2.1 ≤ 2 * (scanF t 1 W).1 - 1 :=
      Int.ediv_le_self _ (by omega)
    have : (((2 * (scanF t 1 W).1 - 1) / (scanF t 1 W).2.1).natAbs : ℤ) < 2 ^ (b + 1) := by
      rw [Int.natCast_natAbs, abs_of_nonneg hq0, pow_succ]; omega
    exact Nat.size_le.mpr (by exact_mod_cast this)
  -- the costs
  obtain ⟨fu, hfu⟩ : ∃ fu, depthZ (argmaxZ t W).1 + 2 = fu := ⟨_, rfl⟩
  rw [hfu] at hbd ⊢
  have hfub : fu ≤ b + 3 := by omega
  have hT : tailT m W.length P b = depthT b + (b + 3) * (roundTime m W.length P b + 2) + 10 := rfl
  have hfuT : fu * (roundTime m W.length P b + 2) ≤ (b + 3) * (roundTime m W.length P b + 2) :=
    Nat.mul_le_mul_right _ hfub
  have hfuR : fu * roundTime m W.length P b ≤ fu * (roundTime m W.length P b + 2) :=
    Nat.mul_le_mul_left _ (by omega)
  -- 1. the fuel
  unfold tailCode
  wram_exec
  wram_call (depthCall_exec hw x (b := b) (D := (scanF t 1 W).1) (Q := (scanF t 1 W).2.1)
    hbeta hhalf hf hd2 hbq hp1 hone htwo h2 hq h1 hD1 hDb' hQ0 hQb (hfit.of_le (by omega)))
    with y₁ ⟨hfuel₁, hF₁a, hF₁b, hm₁, hk₁⟩
  have hfuel₁' : y₁.regs fuel = fu := by rw [hfuel₁, ← hfu, hdepth]
  obtain ⟨F₁, hF₁⟩ : ∃ g, y₁.regs frontier = g := ⟨_, rfl⟩
  rw [hF₁] at hF₁a hF₁b
  have k₁ : ∀ q : Fin 200, 130 ≤ q.val → q ∉ depthRegs → y₁.regs q = x.regs q := hk₁
  wram_exec
  refine WP.name fun x₂ hx₂ => ?_
  have hx₂c : x₂.regs cnt = 0 := by subst hx₂; wram_simp
  have e₂ : ∀ q : Fin 200, q ≠ cnt → x₂.regs q = y₁.regs q := fun q hq => by
    subst hx₂; wram_simp
  have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
  have hm₂ : ∀ c < F, x₂.mem c = x.mem c := fun c hc => by rw [em₂, hm₁ c hc]
  have hx₂I : Inv w W P fu t Pw Pt Pz Pzv P1 F₁ (roundTime m W.length P b) b x₂.mem x₂ := by
    unfold Inv
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun c _ => rfl, t,
      ?_, ?_, ?_⟩
    · rw [e₂ pw (by decide), k₁ pw (by decide) (by decide), hpw]
    · rw [e₂ nw (by decide), k₁ nw (by decide) (by decide), hnw]
    · rw [e₂ pt (by decide), k₁ pt (by decide) (by decide), hpt]
    · rw [e₂ pz (by decide), k₁ pz (by decide) (by decide), hpz]
    · rw [e₂ pzv (by decide), k₁ pzv (by decide) (by decide), hpzv]
    · rw [e₂ len (by decide), k₁ len (by decide) (by decide), hlen]
    · rw [e₂ pow2 (by decide), k₁ pow2 (by decide) (by decide), hpow]
    · rw [e₂ beta (by decide), k₁ beta (by decide) (by decide), hbeta]
    · rw [e₂ half (by decide), k₁ half (by decide) (by decide), hhalf]
    · rw [e₂ p1 (by decide), k₁ p1 (by decide) (by decide), hp1]
    · rw [e₂ one (by decide), k₁ one (by decide) (by decide), hone]
    · rw [e₂ two (by decide), k₁ two (by decide) (by decide), htwo]
    · rw [e₂ fuel (by decide), hfuel₁']
    · rw [hx₂c]; omega
    · rw [e₂ frontier (by decide), hF₁]
    · rw [e₂ frontier (by decide), hF₁, hx₂c]; omega
    · rw [e₂ cur (by decide), k₁ cur (by decide) (by decide), hcur, e₂ frontier (by decide), hF₁]
      exact (htat.mono_mem hm₂).mono hF₁a
    · rw [hx₂c, Nat.sub_zero]
    · rw [hx₂c, Nat.sub_zero]; exact hbd
  obtain ⟨y, hrun, hIy, hstop⟩ := ExecWithin.loop_invariant (cond := .lt cnt fuel)
    (body := roundBody)
    (Inv w W P fu t Pw Pt Pz Pzv P1 F₁ (roundTime m W.length P b) b x₂.mem)
    (fun d => fu - d.regs cnt)
    (fun d hd hc => round_exec hw ((hWat.mono_mem hm₂).mono hF₁a) ((hz.mono_mem hm₂).mono hF₁a)
      ((h1.mono_mem hm₂).mono hF₁a) ((hzv.mono_mem hm₂).mono hF₁a) hWb
      (hfit.of_le (by omega)) d hd hc) hx₂I
  rw [hx₂c, Nat.sub_zero] at hrun
  refine WP.of_execWithin hrun ?_
  obtain ⟨g_pw, g_nw, g_pt, g_pz, g_pzv, g_len, g_pow, g_beta, g_half, -, -, -, g_fuel, hcf, hFa,
    hFb, hmy, t', ht', hrel, -⟩ := hIy
  rw [Cond.holds_lt, g_fuel] at hstop
  have hcnt : y.regs cnt = fu := by omega
  rw [hcnt, Nat.sub_self, cvppLoopZ] at hrel
  rw [hcnt] at hFb
  wram_exec
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · wram_simp; rw [← hrel]; exact ht'
  · wram_simp; omega
  · wram_simp; omega
  · intro c hc; wram_simp; rw [hmy c (by omega), hm₂ c hc]
  · wram_simp; exact g_beta
  · wram_simp; exact g_half
  · wram_simp; exact g_pw
  · wram_simp; exact g_nw
  · wram_simp; exact g_pt
  · wram_simp; exact g_pz
  · wram_simp; exact g_pzv
  · wram_simp; exact g_len
  · wram_simp; exact g_pow

/-- **`CVPP`**: the integer `1` at the frontier, the first scan of `t` (scale `1`); if
`2D₀ ≤ Q₀` the result is `t`, else `tailCode`. -/
def program : Code .standard 200 := ram[
  one ← #1; two ← #2; zero ← #0;
  p1 ← frontier; *p1 ← zero; tmp ← p1 + one; *tmp ← one; tmp ← tmp + one; *tmp ← one;
  frontier ← tmp + one; cur ← pt;
  ⟪scanCall⟫;
  if ord < two then [ res ← pt ] else [ ⟪tailCode⟫ ] ]

/-- **`CVPP` on the word RAM, exact under size bounds.** For the list `W` of records at `pw`
(`VNListAt`, length in `nw`), the target `t` at `pt`, the integer `0` and the zero vector at `pz`,
`pzv`, all below the frontier `F`, the length `m` in `len`, a fuel `P` in `pow2`, the radix in
`beta` and `w / 2` in `half`, with `‖t‖² < 2ᵇ`, `‖v‖² < 2ᵇ` on `W` and every target scanned below
`2ᵇ` (`CvppBounded`), the program leaves a pointer to `cvppLoopZ W P (depthZ (argmaxZ t W).1 + 2) t`
in `res`, within `time m N P b` instructions and cells. Memory below `F` and the inputs are
unchanged. No lattice hypothesis is needed. -/
theorem exec_bounded {w : ℕ} (hw : 2 ≤ w) (x : Data 200) {m F b P Pw Pt Pz Pzv : ℕ}
    {W : List (Fin m → ℤ)} {t : Fin m → ℤ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = F)
    (hpw : x.regs pw = Pw) (hnw : x.regs nw = W.length) (hpt : x.regs pt = Pt)
    (hpz : x.regs pz = Pz) (hpzv : x.regs pzv = Pzv) (hlen : x.regs len = m)
    (hpow : x.regs pow2 = P)
    (hWat : VNListAt w x.mem Pw W F) (htat : PVecAt w x.mem Pt t F) (hz : IntAt w x.mem Pz 0 F)
    (hzv : PVecAt w x.mem Pzv (0 : Fin m → ℤ) F)
    (htb : t ⬝ᵥ t < 2 ^ b) (hWb : ∀ v ∈ W, v ⬝ᵥ v < 2 ^ b)
    (hbd : CvppBounded W P (2 ^ b) (depthZ (argmaxZ t W).1 + 2) t)
    (hfit : Fits w (F + time m W.length P b)) :
    ∃ y, ExecWithin w program x y (time m W.length P b) ∧
      PVecAt w y.mem (y.regs res) (cvppLoopZ W P (depthZ (argmaxZ t W).1 + 2) t)
        (y.regs frontier) ∧
      F ≤ y.regs frontier ∧ y.regs frontier ≤ F + time m W.length P b ∧
      (∀ a < F, y.mem a = x.mem a) ∧ y.regs beta = radix w ∧ y.regs half = w / 2 ∧
      y.regs pw = Pw ∧ y.regs nw = W.length ∧ y.regs pt = Pt ∧ y.regs pz = Pz ∧
      y.regs pzv = Pzv ∧ y.regs len = m ∧ y.regs pow2 = P := by
  have h1f : Fits w 1 := fits_one (by omega)
  have h2f : Fits w 2 := (fits_self w).of_le hw
  have hT : time m W.length P b = scanT m W.length b + tailT m W.length P b + 30 := rfl
  have hf3 : Fits w (F + 3) := hfit.of_le (by omega)
  have hf1 : Fits w (F + 1) := hfit.of_le (by omega)
  have hf2 : Fits w (F + 2) := hfit.of_le (by omega)
  unfold program
  wram_exec [hf, hpt]
  refine WP.name fun x₁ hx₁ => ?_
  have r₁p1 : x₁.regs p1 = F := by subst hx₁; wram_simp [hf]
  have r₁f : x₁.regs frontier = F + 3 := by subst hx₁; wram_simp [hf]
  have r₁cur : x₁.regs cur = Pt := by subst hx₁; wram_simp [hpt]
  have r₁one : x₁.regs one = 1 := by subst hx₁; wram_simp
  have r₁two : x₁.regs two = 2 := by subst hx₁; wram_simp
  have e₁ : ∀ q : Fin 200, 180 ≤ q.val → q ≠ frontier → x₁.regs q = x.regs q := by
    intro q hq hqf
    have n₁ : q ≠ one := scan_fin_ne hq (by decide)
    have n₂ : q ≠ two := scan_fin_ne hq (by decide)
    have n₃ : q ≠ zero := scan_fin_ne hq (by decide)
    have n₄ : q ≠ p1 := scan_fin_ne hq (by decide)
    have n₅ : q ≠ tmp := scan_fin_ne hq (by decide)
    have n₆ : q ≠ cur := scan_fin_ne hq (by decide)
    subst hx₁; wram_simp
  have c₀ : x₁.mem F = 0 := by subst hx₁; wram_simp [hf]
  have c₁ : x₁.mem (F + 1) = 1 := by subst hx₁; wram_simp [hf]
  have c₂ : x₁.mem (F + 2) = 1 := by subst hx₁; wram_simp [hf]
  have cm : ∀ c < F, x₁.mem c = x.mem c := by intro c hc; subst hx₁; wram_simp [hf]
  have h1₁ : IntAt w x₁.mem F 1 (F + 3) := intAt_one_cells hw c₀ c₁ c₂ (by omega)
  -- the first scan
  obtain ⟨hargs, hD0, hQ0⟩ := scan_argmaxZ_one t W
  wram_call (scanCall_exec hw x₁ (W := W) (t := t) (b := b) (F := F + 3) (Pw := Pw) (Pc := Pt)
    (P1 := F) (Pz := Pz) (Pzv := Pzv) (by rw [e₁ beta (by decide) (by decide), hbeta]) r₁f
    (by rw [e₁ pw (by decide) (by decide), hpw]) (by rw [e₁ nw (by decide) (by decide), hnw])
    r₁cur r₁p1 (by rw [e₁ pz (by decide) (by decide), hpz])
    (by rw [e₁ pzv (by decide) (by decide), hpzv]) (by rw [e₁ len (by decide) (by decide), hlen])
    ((hWat.mono_mem cm).mono (by omega)) ((htat.mono_mem cm).mono (by omega)) h1₁
    ((hz.mono_mem cm).mono (by omega)) ((hzv.mono_mem cm).mono (by omega)) htb hWb
    (hfit.of_le (by omega)))
    with y₁ ⟨hbd₁, hbq₁, hd2₁, hord₁, hF₁a, hF₁b, hm₁, hk₁⟩
  obtain ⟨F₁, hF₁⟩ : ∃ g, y₁.regs frontier = g := ⟨_, rfl⟩
  rw [hF₁] at hbd₁ hbq₁ hd2₁ hF₁a hF₁b
  have k₁ : ∀ q : Fin 200, 130 ≤ q.val → q ∉ scanRegs → y₁.regs q = x₁.regs q := hk₁
  have kx : ∀ q : Fin 200, 180 ≤ q.val → q ∉ scanRegs → y₁.regs q = x.regs q := fun q hq hS => by
    have hqf : q ≠ frontier := fun h => hS (by rw [h]; simp [scanRegs])
    rw [k₁ q (by omega) hS, e₁ q hq hqf]
  have y₁two : y₁.regs two = 2 := by rw [k₁ two (by decide) (by decide), r₁two]
  have hm₁x : ∀ c < F, y₁.mem c = x.mem c := fun c hc => by rw [hm₁ c (by omega), cm c hc]
  by_cases htest : (scanF t 1 W).1 + (scanF t 1 W).1 ≤ (scanF t 1 W).2.1
  · -- `t` is the result
    obtain ⟨o, ho⟩ : ∃ o, y₁.regs ord = o := ⟨_, rfl⟩
    have ho2 : o < 2 := by
      rw [← ho, hord₁]
      split_ifs <;> omega
    have hle1 : (argmaxZ t W).1 ≤ 1 := by
      rw [hargs, scan_test_iff hQ0]; omega
    have hres : cvppLoopZ W P (depthZ (argmaxZ t W).1 + 2) t = t := by
      rw [show depthZ (argmaxZ t W).1 + 2 = depthZ (argmaxZ t W).1 + 1 + 1 by ring, cvppLoopZ,
        ite_eq_left hle1]
    have y₁pt : y₁.regs pt = Pt := by rw [kx pt (by decide) (by decide), hpt]
    wram_exec [ho, y₁two, y₁pt]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · wram_simp [hF₁]
      rw [hres]
      exact (htat.mono_mem hm₁x).mono (by omega)
    · wram_simp [hF₁]; omega
    · wram_simp [hF₁]; omega
    · intro c hc; wram_simp; exact hm₁x c hc
    · wram_simp; rw [kx beta (by decide) (by decide), hbeta]
    · wram_simp; rw [kx half (by decide) (by decide), hhalf]
    · wram_simp; rw [kx pw (by decide) (by decide), hpw]
    · wram_simp; rw [kx nw (by decide) (by decide), hnw]
    · wram_simp; exact y₁pt
    · wram_simp; rw [kx pz (by decide) (by decide), hpz]
    · wram_simp; rw [kx pzv (by decide) (by decide), hpzv]
    · wram_simp; rw [kx len (by decide) (by decide), hlen]
    · wram_simp; rw [kx pow2 (by decide) (by decide), hpow]
  · -- the tail
    have hord₁' : y₁.regs ord = 2 := by
      rw [hord₁, ite_eq_right (by omega), ite_eq_right (by omega)]
    obtain ⟨Bq, hBq⟩ : ∃ g, y₁.regs bq = g := ⟨_, rfl⟩
    obtain ⟨A2, hA2⟩ : ∃ g, y₁.regs d2 = g := ⟨_, rfl⟩
    rw [hBq] at hbq₁
    rw [hA2] at hd2₁
    have hm₁₁ : ∀ c < F + 3, y₁.mem c = x₁.mem c := fun c hc => hm₁ c hc
    wram_exec [hord₁', y₁two]
    wram_call (tail_exec hw y₁ (b := b) (P := P) (W := W) (t := t)
      (by rw [kx beta (by decide) (by decide), hbeta]) (by rw [kx half (by decide) (by decide), hhalf])
      hF₁ (by rw [kx pw (by decide) (by decide), hpw]) (by rw [kx nw (by decide) (by decide), hnw])
      (by rw [kx pt (by decide) (by decide), hpt]) (by rw [kx pz (by decide) (by decide), hpz])
      (by rw [kx pzv (by decide) (by decide), hpzv]) (by rw [kx len (by decide) (by decide), hlen])
      (by rw [kx pow2 (by decide) (by decide), hpow]) (by rw [k₁ p1 (by decide) (by decide), r₁p1])
      (by rw [k₁ one (by decide) (by decide), r₁one]) y₁two
      (by rw [k₁ cur (by decide) (by decide), r₁cur]) hA2 hBq
      ((hWat.mono_mem hm₁x).mono (by omega)) ((htat.mono_mem hm₁x).mono (by omega))
      ((hz.mono_mem hm₁x).mono (by omega)) ((hzv.mono_mem hm₁x).mono (by omega))
      ((h1₁.mono_mem hm₁₁).mono (by omega)) hd2₁ hbq₁ htest htb hWb hbd (hfit.of_le (by omega)))
      with y₂ ⟨hres₂, hF₂a, hF₂b, hm₂, g_beta, g_half, g_pw, g_nw, g_pt, g_pz, g_pzv, g_len, g_pow⟩
    refine ⟨by omega, hres₂, by omega, by omega, fun c hc => by rw [hm₂ c (by omega), hm₁x c hc],
      g_beta, g_half, g_pw, g_nw, g_pt, g_pz, g_pzv, g_len, g_pow⟩

/-- **`CVPP` (Algorithm 1, Theorem 4.2) on the word RAM.** For the list `W` of the relevant vectors
of a lattice `L(B)` of rank `r` (records at `pw`, `VNListAt`, length in `nw`), the target `t` at
`pt`, the integer `0` and the zero vector at `pz`, `pzv`, all below the frontier `F`, the length `m`
in `len`, `2ʳ` in `pow2`, the radix in `beta` and `w / 2` in `half`, with `‖t‖² < 2ᵇ` and
`‖v‖² < 2ᵇ` on `W`, the program leaves a pointer to `MV13.cvppZ r W t` in `res`, within
`time m N 2ʳ b` instructions and cells. Memory below `F` and the inputs are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 200) {m r F b Pw Pt Pz Pzv : ℕ}
    {B : Fin r → Fin m → ℤ} {W : List (Fin m → ℤ)} {t : Fin m → ℤ}
    (hB : LinearIndependent ℤ B)
    (hW : ∀ v, v ∈ W ↔ MV13.toE v ∈ MV13.relevantSet (MV13.latOf (MV13.rowsE B)))
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = F)
    (hpw : x.regs pw = Pw) (hnw : x.regs nw = W.length) (hpt : x.regs pt = Pt)
    (hpz : x.regs pz = Pz) (hpzv : x.regs pzv = Pzv) (hlen : x.regs len = m)
    (hpow : x.regs pow2 = 2 ^ r)
    (hWat : VNListAt w x.mem Pw W F) (htat : PVecAt w x.mem Pt t F)
    (hz : IntAt w x.mem Pz 0 F) (hzv : PVecAt w x.mem Pzv (0 : Fin m → ℤ) F)
    (htb : t ⬝ᵥ t < 2 ^ b) (hWb : ∀ v ∈ W, v ⬝ᵥ v < 2 ^ b)
    (hfit : Fits w (F + time m W.length (2 ^ r) b)) :
    ∃ y, ExecWithin w program x y (time m W.length (2 ^ r) b) ∧
      PVecAt w y.mem (y.regs res) (MV13.cvppZ r W t) (y.regs frontier) ∧
      F ≤ y.regs frontier ∧ y.regs frontier ≤ F + time m W.length (2 ^ r) b ∧
      (∀ a < F, y.mem a = x.mem a) ∧ y.regs beta = radix w ∧ y.regs half = w / 2 ∧
      y.regs pw = Pw ∧ y.regs nw = W.length ∧ y.regs pt = Pt ∧ y.regs pz = Pz ∧
      y.regs pzv = Pzv ∧ y.regs len = m ∧ y.regs pow2 = 2 ^ r :=
  exec_bounded hw x hbeta hhalf hf hpw hnw hpt hpz hpzv hlen hpow hWat htat hz hzv htb hWb
    (cvppBounded_of_norm_le hB hW htb _ t le_rfl) hfit

/-- **`CVPP` on the word RAM, on renamed registers** (`exec` for `program.rename g`); the registers
outside the image of `g` are unchanged. -/
theorem exec_rename {r' w : ℕ} (g : Fin 200 → Fin r') (hg : g.Injective) (hw : 2 ≤ w)
    (x : Data r') {m r F b Pw Pt Pz Pzv : ℕ}
    {B : Fin r → Fin m → ℤ} {W : List (Fin m → ℤ)} {t : Fin m → ℤ}
    (hB : LinearIndependent ℤ B)
    (hW : ∀ v, v ∈ W ↔ MV13.toE v ∈ MV13.relevantSet (MV13.latOf (MV13.rowsE B)))
    (hbeta : x.regs (g beta) = radix w) (hhalf : x.regs (g half) = w / 2)
    (hf : x.regs (g frontier) = F) (hpw : x.regs (g pw) = Pw) (hnw : x.regs (g nw) = W.length)
    (hpt : x.regs (g pt) = Pt) (hpz : x.regs (g pz) = Pz) (hpzv : x.regs (g pzv) = Pzv)
    (hlen : x.regs (g len) = m) (hpow : x.regs (g pow2) = 2 ^ r)
    (hWat : VNListAt w x.mem Pw W F) (htat : PVecAt w x.mem Pt t F)
    (hz : IntAt w x.mem Pz 0 F) (hzv : PVecAt w x.mem Pzv (0 : Fin m → ℤ) F)
    (htb : t ⬝ᵥ t < 2 ^ b) (hWb : ∀ v ∈ W, v ⬝ᵥ v < 2 ^ b)
    (hfit : Fits w (F + time m W.length (2 ^ r) b)) :
    ∃ y, ExecWithin w (program.rename g) x y (time m W.length (2 ^ r) b) ∧
      PVecAt w y.mem (y.regs (g res)) (MV13.cvppZ r W t) (y.regs (g frontier)) ∧
      F ≤ y.regs (g frontier) ∧ y.regs (g frontier) ≤ F + time m W.length (2 ^ r) b ∧
      (∀ a < F, y.mem a = x.mem a) ∧ y.regs (g beta) = radix w ∧ y.regs (g half) = w / 2 ∧
      y.regs (g pw) = Pw ∧ y.regs (g nw) = W.length ∧ y.regs (g pt) = Pt ∧
      y.regs (g pz) = Pz ∧ y.regs (g pzv) = Pzv ∧ y.regs (g len) = m ∧
      y.regs (g pow2) = 2 ^ r ∧ ∀ j, (∀ i, g i ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, h₁₃⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hB hW hbeta hhalf hf hpw hnw hpt hpz hpzv
      hlen hpow hWat htat hz hzv htb hWb hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, h₁₃, hframe⟩

/-! ### The cost bound -/

/-- **The cost of `CVPP` is monotone** in the length `m`, the number `N` of relevant vectors, the
fuel `P` and the size `b`. -/
theorem time_mono {m N P b m' N' P' b' : ℕ} (hm : m ≤ m') (hN : N ≤ N') (hP : P ≤ P')
    (hb : b ≤ b') : time m N P b ≤ time m' N' P' b' := by
  simp only [time, scanT, tailT, depthT, roundTime, subT, divT, cvpp2T, Cvpp2W.time,
    Cvpp2W.bodyTime, Cvpp2W.scanT, Cvpp2W.axpyT, ScanW.time, ScanW.bodyTime, ScanW.dotT,
    ScanW.mulT, ScanW.cmpT, ScanW.digB, AxpyW.time, LLLVec.time, LLLVec.cellTime, IntMul.time,
    IntCmp.time, IntAdd.time, IntSub.time, IntDiv.time, NatBitLen.time]
  gcongr

/-- **The closed form of the cost of `CVPP`**:
`time m N P b ≤ 2⁴⁰ (P + 1)(N + 1)(m + 1)(b + 1)⁵` (in fact `≤ 37300 (P + 1)(N + 1)(m + 1)(b + 1)³`:
at most `b + 3` rounds, each one scan of `N` vectors of length `m` and one `CVPP2` of `P` iterations,
on integers of `O(b)` digits). -/
theorem time_le (m N P b : ℕ) :
    time m N P b ≤ 2 ^ 40 * (P + 1) * (N + 1) * (m + 1) * (b + 1) ^ 5 := by
  obtain ⟨u, hu⟩ : ∃ u, u = b + 1 := ⟨_, rfl⟩
  obtain ⟨U2, hU2⟩ : ∃ U, U = u ^ 2 := ⟨_, rfl⟩
  obtain ⟨X1, hX1⟩ : ∃ X, X = (m + 1) * U2 := ⟨_, rfl⟩
  obtain ⟨X2, hX2⟩ : ∃ X, X = (N + 1) * X1 := ⟨_, rfl⟩
  obtain ⟨X3, hX3⟩ : ∃ X, X = (P + 1) * X2 := ⟨_, rfl⟩
  obtain ⟨X4, hX4⟩ : ∃ X, X = u * X3 := ⟨_, rfl⟩
  have hu1 : 1 ≤ u := by omega
  have hL : ScanW.digB b ≤ 3 * u := by unfold ScanW.digB; omega
  have hU2u : u ≤ U2 := by rw [hU2]; nlinarith
  have hU21 : 1 ≤ U2 := by omega
  have hX1U : U2 ≤ X1 := by rw [hX1]; nlinarith
  have hX1m : m + 1 ≤ X1 := by rw [hX1]; nlinarith
  have hX21 : X1 ≤ X2 := by rw [hX2]; nlinarith
  have hX2N : N * X1 ≤ X2 := by rw [hX2]; exact Nat.mul_le_mul_right _ (by omega)
  have hX32 : X2 ≤ X3 := by rw [hX3]; nlinarith
  have hX3P : P * X2 ≤ X3 := by rw [hX3]; exact Nat.mul_le_mul_right _ (by omega)
  have hX43 : X3 ≤ X4 := by rw [hX4]; nlinarith
  have hX4b : (b + 3) * X3 ≤ 3 * X4 := by
    rw [hX4, ← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)
  -- the arithmetic routines
  have hlv : ∀ c ≤ 2, LLLVec.time m (b + c) ≤ 1400 * X1 := by
    intro c hc
    unfold LLLVec.time LLLVec.cellTime
    have h1 : (b + c + 1) ^ 2 ≤ 9 * U2 := by
      have : b + c + 1 ≤ 3 * u := by omega
      calc (b + c + 1) ^ 2 ≤ (3 * u) ^ 2 := Nat.pow_le_pow_left this 2
        _ = 9 * U2 := by rw [hU2]; ring
    have h2 : m * (150 * (b + c + 1) ^ 2 + 5) ≤ (m + 1) * (1355 * U2) :=
      Nat.mul_le_mul (by omega) (by omega)
    have h3 : (m + 1) * (1355 * U2) = 1355 * X1 := by rw [hX1]; ring
    omega
  have hmul : IntMul.time (ScanW.digB b) (ScanW.digB b) ≤ 300 * U2 := by
    unfold IntMul.time
    have h1 : 13 * ScanW.digB b * ScanW.digB b ≤ 13 * (3 * u) * (3 * u) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ hL) hL
    have h2 : 13 * (3 * u) * (3 * u) = 117 * U2 := by rw [hU2]; ring
    omega
  have hcmp : IntCmp.time (ScanW.digB b) (ScanW.digB b) ≤ 60 * U2 := by
    unfold IntCmp.time; omega
  have hadd : IntAdd.time (ScanW.digB b) (ScanW.digB b) ≤ 230 * U2 := by
    unfold IntAdd.time; omega
  have hsub : IntSub.time (ScanW.digB b) (ScanW.digB b) ≤ 230 * U2 := by
    unfold IntSub.time; omega
  have hdiv : IntDiv.time (ScanW.digB b) (ScanW.digB b) (ScanW.digB b) ≤ 2300 * U2 := by
    unfold IntDiv.time
    have h1 : ScanW.digB b * (70 * (ScanW.digB b + ScanW.digB b) + 160) ≤
        (3 * u) * (420 * u + 160) := Nat.mul_le_mul hL (by omega)
    have h2 : (3 * u) * (420 * u + 160) = 1260 * U2 + 480 * u := by rw [hU2]; ring
    omega
  have hbit : NatBitLen.time (ScanW.digB b) ≤ 25 * U2 := by
    unfold NatBitLen.time; omega
  -- the scan
  have hbody : ScanW.bodyTime m b ≤ 2500 * X1 := by
    have := hlv 2 le_rfl
    unfold ScanW.bodyTime ScanW.dotT ScanW.mulT ScanW.cmpT
    omega
  have hscan : ScanW.time m N b ≤ 3000 * X2 := by
    unfold ScanW.time ScanW.cmpT
    have h1 : N * (ScanW.bodyTime m b + 2) ≤ N * (2502 * X1) := Nat.mul_le_mul_left _ (by omega)
    have h2 : N * (2502 * X1) = 2502 * (N * X1) := by ring
    omega
  -- `CVPP2`
  have haxpy : AxpyW.time m (b + 1) ≤ 1427 * X1 := by
    have := hlv 1 (by omega)
    unfold AxpyW.time
    omega
  have hc2body : Cvpp2W.bodyTime m N b ≤ 4500 * X2 := by
    unfold Cvpp2W.bodyTime Cvpp2W.scanT Cvpp2W.axpyT
    omega
  have hc2 : Cvpp2W.time m N P b ≤ 4600 * X3 := by
    unfold Cvpp2W.time
    have h1 : P * (Cvpp2W.bodyTime m N b + 2) ≤ P * (4502 * X2) :=
      Nat.mul_le_mul_left _ (by omega)
    have h2 : P * (4502 * X2) = 4502 * (P * X2) := by ring
    omega
  -- `CVPP`
  have hround : roundTime m N P b ≤ 10500 * X3 := by
    unfold roundTime scanT subT divT cvpp2T
    omega
  have hdepth : depthT b ≤ 2600 * U2 := by
    unfold depthT subT divT
    omega
  have htail : tailT m N P b ≤ 34200 * X4 := by
    unfold tailT
    have h1 : (b + 3) * (roundTime m N P b + 2) ≤ (b + 3) * (10502 * X3) :=
      Nat.mul_le_mul_left _ (by omega)
    have h2 : (b + 3) * (10502 * X3) = 10502 * ((b + 3) * X3) := by ring
    omega
  have htime : time m N P b ≤ 37300 * X4 := by
    unfold time scanT
    omega
  have hX4' : X4 ≤ (P + 1) * (N + 1) * (m + 1) * (b + 1) ^ 5 := by
    have h1 : X4 = (P + 1) * (N + 1) * (m + 1) * u ^ 3 := by
      rw [hX4, hX3, hX2, hX1, hU2]; ring
    have h2 : u ^ 3 ≤ u ^ 5 := Nat.pow_le_pow_right hu1 (by norm_num)
    rw [h1, ← hu]
    exact Nat.mul_le_mul_left _ h2
  calc time m N P b ≤ 37300 * X4 := htime
    _ ≤ 2 ^ 40 * ((P + 1) * (N + 1) * (m + 1) * (b + 1) ^ 5) :=
        Nat.mul_le_mul (by norm_num) hX4'
    _ = 2 ^ 40 * (P + 1) * (N + 1) * (m + 1) * (b + 1) ^ 5 := by ring

end CvppW

end ShortestVectorLIP.WordRAM.MV13W
