import SingleExponentialLIP.WordRAM.Lattice.HNF
import SingleExponentialLIP.WordRAM.LinAlg.RatVec
import SingleExponentialLIP.Algorithm.Lattices

/-!
# Integral bases of integer spans on the word RAM

Word-RAM programs that refine exactly the Level-F functions of `Algorithm/Lattices.lean` for
clearing denominators (`commonDen`, `intRows`) and for an integral basis of the integer span of a
list of rational vectors (`spanBasis`, through `toHermiteOracle` of the oracle
`SquareHNFOracle.toHNFOracle O` derived from the cited normal form of [KB79]):

* `HNFDen`: the common denominator `famDen P` (the least common multiple of the entry
  denominators), by `cur ← (cur / gcd(cur, den)) · den` over the entries in row-major order.
* `HNFAug`: the table of `[famRows P | I]` (`augmentId (famRows P)`): each entry is
  `(famDen P / den) · num`; the identity columns point to two shared integers `0` and `1`.
* `HNFOut`: for the table of an integer matrix `H : m × (n + m)` and `d > 0`, the number of rows
  of `H` with a nonzero entry among the first `n` columns (`outRank`), then the list of the vectors
  `(H i j / d)_{j < n}` of the rows before it (`outVec`), each entry in lowest terms (`RatMake`).
* `HNFPre`: the table of the first `n` columns of an integer table (pointers copied, integers
  shared).
* `SpanBasisW` (register file `C.r + 170`; the cited program `C : SquareHNFCode O` is called
  through `HNFW`): `HNFDen`, `HNFAug`, `HNFW` on `[intRows B | I]`, then `HNFOut`. The output is
  `spanBasis (SquareHNFOracle.toHNFOracle O).toHermiteOracle B` by `spanBasis_toHermiteOracle`:
  the Hermite rows of the derived multiplier oracle are the first `hermiteRank` rows of the
  `A`-part of `O'.run [A | I]` (`HNFOracle.hermiteMult_mul_apply`), and
  `hermiteRank A = outRank (O'.run [A | I])` by definition.
* `IntRowsW` (register file `100`): `HNFDen`, `HNFAug` and `HNFPre`, for `intRows B` and
  `commonDen B`; `IntRowsW.commonDen_exec` is `HNFDen.exec` at `P = B.get`.

## Heights and costs

The input size `S = ratVecListSize B` counts the vectors, their length `n` and `ratBits` of all
entries, so numerators and denominators are at most `2^S` (`bits_le_ratVecListSize`). For
`m = B.length`: `famDen ≤ 2^(m n S)`, the entries of `famRows` are at most `2^((m n + 1) S)`, and
the entries of the normal form of `[intRows B | I]` are at most `m · m! · (2^((m n + 1) S))^m`
(`HNFOracle.abs_run_le`; the rows of `[A | I]` are independent), all bounded by `zBound m n S`.
The bounds `time` and `alloc` of the programs are explicit polynomials in `m`, `n` and these bit
lengths. `SpanBasisW.time C B` is `HNFW.time C [intRows B | I]` (the contract's bound at the actual
call argument of the cited program, plus `HNFW.polyTime` at the size of `[intRows B | I]`) plus
`polyTime m n S`; `SpanBasisW.time_le` bounds it by `citedPolyBound C.c (augSize m n S)`, plus
`HNFW.polyTime` at `intMatSize [intRows B | I] ≤ augSize m n S`, plus `polyTime m n S`.

## Main results

* `SpanBasisW.exec`, `SpanBasisW.exec_rename`, `SpanBasisW.time_le`, `SpanBasisW.alloc_le`.
* `IntRowsW.exec`, `IntRowsW.exec_rename`, `IntRowsW.commonDen_exec`.
* `HNFDen.exec`, `HNFAug.exec`, `HNFOut.exec`, `HNFPre.exec`, with `exec_rename`.
-/

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword Cslib.LinearAlgebra Algorithm
open scoped Matrix

/-! ### The common denominator of a family -/

namespace HNFDen

/-- The lcm of the denominators of the first `t` entries of a family, in row-major order. -/
def lcmPrefix {m n : ℕ} (P : Fin m → Vec n) (t : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin m × Fin n)).filter fun p => (p.1 : ℕ) * n + p.2 < t).lcm
    fun p => (P p.1 p.2).den

/-- The empty prefix has denominator `1`. -/
theorem lcmPrefix_zero {m n : ℕ} (P : Fin m → Vec n) : lcmPrefix P 0 = 1 := by
  unfold lcmPrefix
  rw [Finset.filter_false_of_mem (fun p _ => Nat.not_lt_zero _), Finset.lcm_empty]

/-- One more entry: the least common multiple with its denominator. -/
theorem lcmPrefix_succ {m n : ℕ} (P : Fin m → Vec n) {i j : ℕ} (hi : i < m) (hj : j < n) :
    lcmPrefix P (i * n + j + 1) = Nat.lcm (lcmPrefix P (i * n + j)) (P ⟨i, hi⟩ ⟨j, hj⟩).den := by
  unfold lcmPrefix
  have hset : ((Finset.univ : Finset (Fin m × Fin n)).filter
      fun p => (p.1 : ℕ) * n + p.2 < i * n + j + 1) =
      insert (⟨i, hi⟩, ⟨j, hj⟩) ((Finset.univ : Finset (Fin m × Fin n)).filter
        fun p => (p.1 : ℕ) * n + p.2 < i * n + j) := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Prod.mk.injEq]
    constructor
    · intro h
      rcases Nat.lt_succ_iff_lt_or_eq.mp h with h' | h'
      · exact Or.inr h'
      · left
        have hb := b.2
        have hab : (a : ℕ) * n + b = i * n + j := h'
        have h1 : (a : ℕ) = i := by
          by_contra hne
          exact rowMajor_ne (l := n) hb hj (Or.inl hne) hab
        have h2 : (b : ℕ) = j := by rw [h1] at hab; omega
        exact ⟨Fin.ext h1, Fin.ext h2⟩
    · rintro (⟨rfl, rfl⟩ | h)
      · show i * n + j < i * n + j + 1; omega
      · omega
  rw [hset, Finset.lcm_insert, Nat.lcm_comm]
  rfl

/-- The full prefix is `famDen P`. -/
theorem lcmPrefix_full {m n : ℕ} (P : Fin m → Vec n) : lcmPrefix P (m * n) = famDen P := by
  unfold lcmPrefix famDen
  rw [Finset.filter_true_of_mem (fun p _ => rowMajor_lt p.1.2 p.2.2)]

/-- The prefix denominators are positive. -/
theorem lcmPrefix_pos {m n : ℕ} (P : Fin m → Vec n) (t : ℕ) : 0 < lcmPrefix P t := by
  refine Nat.pos_of_ne_zero fun h => ?_
  obtain ⟨p, -, hp⟩ := Finset.lcm_eq_zero_iff.1 h
  exact (P p.1 p.2).den_nz hp

/-- The lcm of `t` denominators at most `2^b` is at most `2^(t b)`. -/
theorem lcm_le_pow {a d t b : ℕ} (ha : a ≤ 2 ^ (t * b)) (hd : d ≤ 2 ^ b) :
    Nat.lcm a d ≤ 2 ^ ((t + 1) * b) := by
  rcases Nat.eq_zero_or_pos a with rfl | ha0
  · simp
  rcases Nat.eq_zero_or_pos d with rfl | hd0
  · simp
  calc Nat.lcm a d ≤ a * d := Nat.le_of_dvd (Nat.mul_pos ha0 hd0) (Nat.lcm_dvd_mul a d)
    _ ≤ 2 ^ (t * b) * 2 ^ b := Nat.mul_le_mul ha hd
    _ = 2 ^ ((t + 1) * b) := by rw [← pow_add]; ring_nf

/-- The lcm as `(a / gcd a d) * d`. -/
theorem lcm_eq_div_mul (a d : ℕ) : Nat.lcm a d = a / Nat.gcd a d * d := by
  rw [Nat.lcm, Nat.div_mul_right_comm (Nat.gcd_dvd_left a d)]

/-- The first operand of `NatGcd` (bank register `NatGcd.pa`). -/
abbrev gPa : Fin 51 := 16
/-- The second operand of `NatGcd` (bank register `NatGcd.pb`). -/
abbrev gPb : Fin 51 := 17
/-- The radix of `NatGcd` (bank register `NatGcd.beta`). -/
abbrev gBeta : Fin 51 := 18
/-- The half width of `NatGcd` (bank register `NatGcd.half`). -/
abbrev gHalf : Fin 51 := 19
/-- The frontier of `NatGcd` (bank register `NatGcd.frontier`). -/
abbrev gFrontier : Fin 51 := 20
/-- The result of `NatGcd` (bank register `NatGcd.res`). -/
abbrev gRes : Fin 51 := 21
/-- The dividend of `NatDivMod` (bank register `NatDivMod.pa`). -/
abbrev dPa : Fin 51 := 16
/-- The divisor of `NatDivMod` (bank register `NatDivMod.pb`). -/
abbrev dPb : Fin 51 := 17
/-- The radix of `NatDivMod` (bank register `NatDivMod.beta`). -/
abbrev dBeta : Fin 51 := 18
/-- The half width of `NatDivMod` (bank register `NatDivMod.half`). -/
abbrev dHalf : Fin 51 := 19
/-- The frontier of `NatDivMod` (bank register `NatDivMod.frontier`). -/
abbrev dFrontier : Fin 51 := 20
/-- The quotient of `NatDivMod` (bank register `NatDivMod.resq`). -/
abbrev dResq : Fin 51 := 21
/-- The remainder of `NatDivMod` (bank register `NatDivMod.resr`). -/
abbrev dResr : Fin 51 := 22
/-- The first factor of `NatMul` (bank register `NatMul.pa`). -/
abbrev mPa : Fin 51 := 0
/-- The second factor of `NatMul` (bank register `NatMul.pb`). -/
abbrev mPb : Fin 51 := 1
/-- The radix of `NatMul` (bank register `NatMul.beta`). -/
abbrev mBeta : Fin 51 := 2
/-- The frontier of `NatMul` (bank register `NatMul.frontier`). -/
abbrev mFrontier : Fin 51 := 3
/-- The result of `NatMul` (bank register `NatMul.res`). -/
abbrev mRes : Fin 51 := 4
/-- Input: the address of the list of vectors (`VecListAt`, preserved). -/
abbrev pv : Fin 51 := 32
/-- The radix (preserved). -/
abbrev beta : Fin 51 := 33
/-- The half width `w / 2` (preserved). -/
abbrev half : Fin 51 := 34
/-- The frontier. -/
abbrev frontier : Fin 51 := 35
/-- Output: the address of the block of the common denominator. -/
abbrev res : Fin 51 := 36
/-- Constant one. -/
abbrev one : Fin 51 := 37
/-- Constant two. -/
abbrev two : Fin 51 := 38
/-- The number `m` of vectors. -/
abbrev mm : Fin 51 := 39
/-- The length `n` of the vectors. -/
abbrev nn : Fin 51 := 40
/-- The vector counter `i`. -/
abbrev ii : Fin 51 := 41
/-- The entry counter `j`. -/
abbrev jj : Fin 51 := 42
/-- The address of vector `i`. -/
abbrev vp : Fin 51 := 43
/-- The address of the rational entry `(i, j)`. -/
abbrev qp : Fin 51 := 44
/-- The address of its denominator. -/
abbrev dp : Fin 51 := 45
/-- The address of the current lcm. -/
abbrev cur : Fin 51 := 46
/-- The address of the gcd. -/
abbrev gp : Fin 51 := 47
/-- The address of the quotient `cur / gcd`. -/
abbrev qq : Fin 51 := 48
/-- Address scratch. -/
abbrev addr : Fin 51 := 49
/-- Scratch. -/
abbrev tmp : Fin 51 := 50

/-- One entry: `cur ← lcm(cur, den) = (cur / gcd(cur, den)) · den` (`NatGcd`, `NatDivMod`,
`NatMul`). -/
def cellBody : Code .standard 51 := ram[
  addr ← vp + one; addr ← addr + jj; qp ← *addr; addr ← qp + one; dp ← *addr;
  gPa ← cur; gPb ← dp; gBeta ← beta; gHalf ← half; gFrontier ← frontier;
  ⟪NatGcd.program.rename (natBank (by norm_num))⟫;
  gp ← gRes; frontier ← gFrontier;
  dPa ← cur; dPb ← gp; dBeta ← beta; dHalf ← half; dFrontier ← frontier;
  ⟪NatDivMod.program.rename (natBank (by norm_num))⟫;
  qq ← dResq; frontier ← dFrontier;
  mPa ← qq; mPb ← dp; mBeta ← beta; mFrontier ← frontier;
  ⟪NatMul.program.rename (natBank (by norm_num))⟫;
  cur ← mRes; frontier ← mFrontier;
  jj ← jj + one ]

/-- The loop over the entries of a vector. -/
def cellLoop : Code .standard 51 := .loop (.lt jj nn) cellBody

/-- Vector `i`. -/
def rowBody : Code .standard 51 := ram[
  addr ← pv + two; addr ← addr + ii; vp ← *addr; jj ← #0; ⟪cellLoop⟫; ii ← ii + one ]

/-- The loop over the vectors. -/
def rowsLoop : Code .standard 51 := .loop (.lt ii mm) rowBody

/-- **The common denominator** `famDen P` of a list of `m` vectors of length `n`: the lcm of all
entry denominators, from the block `1`, in row-major order. -/
def program : Code .standard 51 := ram[
  one ← #1; two ← #2; mm ← *pv; addr ← pv + one; nn ← *addr;
  cur ← frontier; *cur ← one; addr ← cur + one; *addr ← one; frontier ← cur + two;
  ii ← #0; ⟪rowsLoop⟫; res ← cur ]

/-- The bit-length parameter for `m n` denominators at most `2^b`. -/
def sizeL (m n b : ℕ) : ℕ := m * n * b + 1

/-- The instruction bound of an entry. -/
def cellTime (L : ℕ) : ℕ :=
  8 * L * (112 * L + 82) + L * (140 * L + 160) + 13 * L * L + 34 * L + 150

/-- The cells allocated by an entry. -/
def cellAlloc (L : ℕ) : ℕ := 8 * L * (2 * L + 2) + 2 * L + 1 + (L * (3 * L + 6) + 2) + (2 * L + 1)

/-- The instruction bound. -/
def time (m n b : ℕ) : ℕ := m * (n * (cellTime (sizeL m n b) + 2) + 10) + 20

/-- The cells allocated at the frontier. -/
def alloc (m n b : ℕ) : ℕ := 2 + m * n * cellAlloc (sizeL m n b)

/-- The registers written by the loop over the entries. -/
def cellRegs : List (Fin 51) := [jj, addr, qp, dp, cur, gp, qq, frontier]

/-- A register at or above the bank is none of the bank registers set by the loop. -/
theorem bank_ne {q : Fin 51} (hq : 32 ≤ q.val) :
    q ≠ gPa ∧ q ≠ gPb ∧ q ≠ gBeta ∧ q ≠ gHalf ∧ q ≠ gFrontier ∧ q ≠ mPa ∧ q ≠ mPb ∧
      q ≠ mBeta ∧ q ≠ mFrontier := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (intro h; rw [h] at hq; exact absurd hq (by decide))

/-- The invariant of the loop over the entries `j` of vector `i`. -/
def CellInv (w m n b f _pP : ℕ) (P : Fin m → Vec n) (M₀ : ℕ → ℕ) (x₀ : Data 51) (i j : ℕ)
    (y : Data 51) : Prop :=
  (∀ q : Fin 51, 32 ≤ q.val → q ∉ cellRegs → y.regs q = x₀.regs q) ∧
    NatAt w y.mem (y.regs cur) (lcmPrefix P (i * n + j)) (y.regs frontier) ∧
    lcmPrefix P (i * n + j) ≤ 2 ^ ((i * n + j) * b) ∧ f ≤ y.regs frontier ∧
    y.regs frontier ≤ f + 2 + (i * n + j) * cellAlloc (sizeL m n b) ∧ (∀ a < f, y.mem a = M₀ a)

/-- A number at most `2^(m n b)` has digit count and bit length at most `sizeL m n b`. -/
theorem sizes_le {w : ℕ} (hw : 2 ≤ w) {m n b A : ℕ} (hA : A ≤ 2 ^ (m * n * b)) :
    digitLen w A ≤ sizeL m n b ∧ Nat.log 2 A + 1 ≤ sizeL m n b :=
  ⟨digitLen_le_of_le_two_pow hw hA, Nat.succ_le_succ (log_le_of_le_two_pow hA)⟩

private theorem cell_step {w : ℕ} (hw : 2 ≤ w) {m n b f pP : ℕ} {P : Fin m → Vec n}
    {M₀ : ℕ → ℕ} {x₀ : Data 51} {i : ℕ} (hi : i < m) (hb : ∀ a c, (P a c).den ≤ 2 ^ b)
    (hP : VecListAt w M₀ pP P f) (hx₀vp : x₀.regs vp = M₀ (pP + 2 + i))
    (_hx₀nn : x₀.regs nn = n) (hx₀one : x₀.regs one = 1) (hx₀beta : x₀.regs beta = radix w)
    (hx₀half : x₀.regs half = w / 2)
    (hfit : Fits w (f + 2 + m * n * cellAlloc (sizeL m n b))) (y : Data 51)
    (hy : CellInv w m n b f pP P M₀ x₀ i (y.regs jj) y) (hj : y.regs jj < n) :
    ∃ z, ExecWithin w cellBody y z (cellTime (sizeL m n b)) ∧
      CellInv w m n b f pP P M₀ x₀ i (y.regs jj + 1) z ∧ z.regs jj = y.regs jj + 1 := by
  obtain ⟨hfz, hcur, hcurb, hF₀y, hyF, hyM⟩ := hy
  obtain ⟨L, hL⟩ : ∃ L, sizeL m n b = L := ⟨_, rfl⟩
  rw [hL] at hfit hyF ⊢
  obtain ⟨jv, hjv⟩ : ∃ v, y.regs jj = v := ⟨_, rfl⟩
  rw [hjv] at hj hcur hcurb hyF ⊢
  have hyvp : y.regs vp = M₀ (pP + 2 + i) := (hfz vp (by decide) (by decide)).trans hx₀vp
  have hyone : y.regs one = 1 := (hfz one (by decide) (by decide)).trans hx₀one
  have hybeta : y.regs beta = radix w := (hfz beta (by decide) (by decide)).trans hx₀beta
  have hyhalf : y.regs half = w / 2 := (hfz half (by decide) (by decide)).trans hx₀half
  obtain ⟨Fy, hFy⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
  rw [hFy] at hcur hF₀y hyF
  obtain ⟨Pc, hPc⟩ : ∃ p, y.regs cur = p := ⟨_, rfl⟩
  rw [hPc] at hcur
  obtain ⟨hPsz, hPm, hPn, hPv⟩ := hP
  obtain ⟨V, hV⟩ : ∃ v, M₀ (pP + 2 + i) = v := ⟨_, rfl⟩
  have hVec := hPv ⟨i, hi⟩
  simp only at hVec
  rw [hV] at hVec hyvp
  obtain ⟨hVsz, hVn, hVr⟩ := hVec
  obtain ⟨Q, hQ⟩ : ∃ q, M₀ (V + 1 + jv) = q := ⟨_, rfl⟩
  have hRat := hVr ⟨jv, hj⟩
  simp only at hRat
  rw [hQ] at hRat
  obtain ⟨hQf, -, hden⟩ := hRat
  obtain ⟨D, hD⟩ : ∃ d, M₀ (Q + 1) = d := ⟨_, rfl⟩
  rw [hD] at hden
  have htn : i * n + jv < m * n := rowMajor_lt hi hj
  have hmn : 1 ≤ m * n := by omega
  -- sizes
  set a := lcmPrefix P (i * n + jv) with ha
  set d := (P ⟨i, hi⟩ ⟨jv, hj⟩).den with hd
  have hdpos : 0 < d := (P ⟨i, hi⟩ ⟨jv, hj⟩).den_pos
  have hapos : 0 < a := lcmPrefix_pos P _
  have hpow : ∀ {t : ℕ}, t ≤ m * n → 2 ^ (t * b) ≤ 2 ^ (m * n * b) := fun ht =>
    Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right _ ht)
  have hab : a ≤ 2 ^ (m * n * b) := hcurb.trans (hpow htn.le)
  have hdb : d ≤ 2 ^ (m * n * b) := (hb _ _).trans (Nat.pow_le_pow_right (by norm_num)
    (Nat.le_mul_of_pos_left _ hmn))
  have hgb : Nat.gcd a d ≤ 2 ^ (m * n * b) := (Nat.le_of_dvd hapos (Nat.gcd_dvd_left a d)).trans hab
  have hgpos : 0 < Nat.gcd a d := Nat.gcd_pos_of_pos_left _ hapos
  have hqb : a / Nat.gcd a d ≤ 2 ^ (m * n * b) := (Nat.div_le_self _ _).trans hab
  have hnew := lcm_le_pow (t := i * n + jv) hcurb (hb ⟨i, hi⟩ ⟨jv, hj⟩)
  have hlcm : a / Nat.gcd a d * d = lcmPrefix P (i * n + jv + 1) := by
    rw [lcmPrefix_succ P hi hj, lcm_eq_div_mul]
  have hnewb : a / Nat.gcd a d * d ≤ 2 ^ (m * n * b) := by
    rw [hlcm, lcmPrefix_succ P hi hj]; exact hnew.trans (hpow (by omega))
  have za := sizes_le hw hab
  have zd := sizes_le hw hdb
  have zg := sizes_le hw hgb
  have zq := sizes_le hw hqb
  rw [hL] at za zd zg zq
  have hcA : cellAlloc L = 8 * L * (2 * L + 2) + 2 * L + 1 + (L * (3 * L + 6) + 2) + (2 * L + 1) :=
    rfl
  have hgA : NatGcd.alloc (Nat.log 2 a + Nat.log 2 d + 2) (digitLen w a + digitLen w d) ≤
      8 * L * (2 * L + 2) + 2 * L + 1 := by
    unfold NatGcd.alloc
    have := Nat.mul_le_mul (show 4 * (Nat.log 2 a + Nat.log 2 d + 2) ≤ 8 * L by omega)
      (show digitLen w a + digitLen w d + 2 ≤ 2 * L + 2 by omega)
    omega
  have hdA : NatDivMod.alloc (Nat.log 2 a + 1) (digitLen w a) (digitLen w (Nat.gcd a d)) ≤
      L * (3 * L + 6) + 2 := by
    unfold NatDivMod.alloc
    have := Nat.mul_le_mul za.2 (show digitLen w a + 2 * digitLen w (Nat.gcd a d) + 6 ≤
      3 * L + 6 by omega)
    omega
  have hmA : NatMul.alloc (digitLen w (a / Nat.gcd a d)) (digitLen w d) ≤ 2 * L + 1 := by
    unfold NatMul.alloc; omega
  have hgT : NatGcd.time (Nat.log 2 a + Nat.log 2 d + 2) (digitLen w a + digitLen w d) ≤
      8 * L * (112 * L + 82) := by
    unfold NatGcd.time
    have := Nat.mul_le_mul (show 4 * (Nat.log 2 a + Nat.log 2 d + 2) ≤ 8 * L by omega)
      (show 56 * (digitLen w a + digitLen w d) + 82 ≤ 112 * L + 82 by omega)
    omega
  have hdT : NatDivMod.time (Nat.log 2 a + 1) (digitLen w a) (digitLen w (Nat.gcd a d)) ≤
      L * (140 * L + 160) + 40 := by
    unfold NatDivMod.time
    have := Nat.mul_le_mul za.2 (show 70 * (digitLen w a + digitLen w (Nat.gcd a d)) + 160 ≤
      140 * L + 160 by omega)
    omega
  have hmT : NatMul.time (digitLen w (a / Nat.gcd a d)) (digitLen w d) ≤ 13 * L * L + 34 * L + 26 := by
    unfold NatMul.time
    have := Nat.mul_le_mul zq.1 zd.1
    have : 13 * digitLen w (a / Nat.gcd a d) * digitLen w d ≤ 13 * L * L := by
      rw [Nat.mul_assoc, Nat.mul_assoc]; exact Nat.mul_le_mul_left _ this
    omega
  have hnext : (i * n + (jv + 1)) * cellAlloc L ≤ m * n * cellAlloc L :=
    Nat.mul_le_mul_right _ (by omega)
  have hstepA : (i * n + (jv + 1)) * cellAlloc L = (i * n + jv) * cellAlloc L + cellAlloc L := by
    ring
  have hVf : V + 1 + jv < f := by omega
  have hrd₁ : y.mem (V + 1 + jv) = Q := by rw [hyM _ hVf, hQ]
  have hrd₂ : y.mem (Q + 1) = D := by rw [hyM _ hQf, hD]
  have hf₁ : Fits w (V + 1 + jv) := hfit.of_le (by omega)
  have hf₂ : Fits w (Q + 1) := hfit.of_le (by omega)
  have hf₃ : Fits w (jv + 1) := hfit.of_le (by
    have : jv + 1 ≤ n := hj
    have : n ≤ m * n := Nat.le_mul_of_pos_left _ (by omega)
    omega)
  have hden' : NatAt w y.mem D d Fy := (hden.mono_mem hyM).mono hF₀y
  unfold cellBody
  wram_exec [hyvp, hyone, hjv, hrd₁, hrd₂, hPc, hybeta, hyhalf, hFy]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
  wram_call (NatGcd.exec hw (y₁.comap (natBank (k := 32) (n := 51) (by norm_num)))
    (A := a) (B := d) (f := Fy)
    (by show y₁.regs gBeta = radix w; subst hy₁; wram_simp [hybeta])
    (by show y₁.regs gHalf = w / 2; subst hy₁; wram_simp [hyhalf])
    (by show y₁.regs gFrontier = Fy; subst hy₁; wram_simp [hFy])
    (by show Holds w y₁.mem (y₁.regs gPa) a; rw [em₁]; subst hy₁; wram_simp [hPc]; exact hcur.1)
    (by show blockEnd w (y₁.regs gPa) a ≤ Fy; subst hy₁; wram_simp [hPc]; exact hcur.2)
    (by show Holds w y₁.mem (y₁.regs gPb) d; rw [em₁]; subst hy₁; wram_simp; exact hden'.1)
    (by show blockEnd w (y₁.regs gPb) d ≤ Fy; subst hy₁; wram_simp; exact hden'.2)
    (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₂ ⟨⟨hres₂, hg₂, hbe₂, hF₂, hm₂, -, -, -, -⟩, hout₂⟩
  obtain ⟨F₂, hF₂e⟩ : ∃ F, y₂.regs gFrontier = F := ⟨_, rfl⟩
  replace hres₂ : y₂.regs gRes = Fy := hres₂
  replace hg₂ : NatAt w y₂.mem Fy (Nat.gcd a d) F₂ := ⟨hg₂, hF₂e ▸ hbe₂⟩
  replace hF₂ : F₂ ≤ Fy + NatGcd.alloc (Nat.log 2 a + Nat.log 2 d + 2)
      (digitLen w a + digitLen w d) := hF₂e ▸ hF₂
  have hFyF₂ : Fy ≤ F₂ := by have := hg₂.lt; omega
  have g₂ : ∀ q : Fin 51, 32 ≤ q.val → y₂.regs q = y₁.regs q := fun q hq =>
    hout₂ q (natBank_ne _ hq)
  have hm₂' : ∀ a' < Fy, y₂.mem a' = y.mem a' := fun a' ha' => by rw [hm₂ a' ha', em₁]
  have k₂ : y₂.regs cur = Pc ∧ y₂.regs beta = radix w ∧ y₂.regs half = w / 2 ∧
      y₂.regs dp = D := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (rw [g₂ _ (by decide)]; subst hy₁; wram_simp [hPc, hybeta, hyhalf])
  obtain ⟨k₂cur, k₂beta, k₂half, k₂dp⟩ := k₂
  have hcur₂ : NatAt w y₂.mem Pc a F₂ := (hcur.mono_mem hm₂').mono hFyF₂
  wram_exec [hres₂, hF₂e, k₂cur, k₂beta, k₂half]
  refine WP.name fun y₃ hy₃ => ?_
  have em₃ : y₃.mem = y₂.mem := by subst hy₃; rfl
  wram_call (NatDivMod.exec hw (y₃.comap (natBank (k := 27) (n := 51) (by norm_num)))
    (A := a) (B := Nat.gcd a d) (f := F₂)
    (by show y₃.regs dBeta = radix w; subst hy₃; wram_simp [k₂beta])
    (by show y₃.regs dHalf = w / 2; subst hy₃; wram_simp [k₂half])
    (by show y₃.regs dFrontier = F₂; subst hy₃; wram_simp)
    (by show Holds w y₃.mem (y₃.regs dPa) a; rw [em₃]; subst hy₃; wram_simp [k₂cur]
        exact hcur₂.1)
    (by show blockEnd w (y₃.regs dPa) a ≤ F₂; subst hy₃; wram_simp [k₂cur]; exact hcur₂.2)
    (by show Holds w y₃.mem (y₃.regs dPb) (Nat.gcd a d); rw [em₃]; subst hy₃; wram_simp
        exact hg₂.1)
    (by show blockEnd w (y₃.regs dPb) (Nat.gcd a d) ≤ F₂; subst hy₃; wram_simp; exact hg₂.2)
    hgpos (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₄ ⟨⟨hr₄, -, hbr₄, hq₄, hbq₄, hF₄, hm₄, -, -, -, -⟩, hout₄⟩
  obtain ⟨Rq, hRq⟩ : ∃ p, y₄.regs dResq = p := ⟨_, rfl⟩
  obtain ⟨F₄, hF₄e⟩ : ∃ F, y₄.regs dFrontier = F := ⟨_, rfl⟩
  replace hq₄ : NatAt w y₄.mem Rq (a / Nat.gcd a d) F₄ := ⟨hRq ▸ hq₄, hRq ▸ hF₄e ▸ hbq₄⟩
  replace hF₄ : F₄ ≤ F₂ + NatDivMod.alloc (Nat.log 2 a + 1) (digitLen w a)
      (digitLen w (Nat.gcd a d)) := hF₄e ▸ hF₄
  have hF₂F₄ : F₂ ≤ F₄ := by
    have h1 : F₂ ≤ y₄.regs dResr := hr₄
    have h2 : blockEnd w (y₄.regs dResr) (a % Nat.gcd a d) ≤ y₄.regs dResq := hbr₄
    unfold blockEnd at h2
    rw [hRq] at h2
    have h3 := hq₄.lt
    omega
  have g₄ : ∀ q : Fin 51, 32 ≤ q.val → y₄.regs q = y₃.regs q := fun q hq =>
    hout₄ q (natBank_ne _ (le_trans (by norm_num) hq))
  have hm₄' : ∀ a' < F₂, y₄.mem a' = y₂.mem a' := fun a' ha' => by rw [hm₄ a' ha', em₃]
  have k₄ : y₄.regs dp = D ∧ y₄.regs beta = radix w := by
    refine ⟨?_, ?_⟩ <;> (rw [g₄ _ (by decide)]; subst hy₃; wram_simp [k₂dp, k₂beta])
  obtain ⟨k₄dp, k₄beta⟩ := k₄
  have hden₄ : NatAt w y₄.mem D d F₄ :=
    ((hden'.mono_mem fun a' ha' => by rw [hm₄' a' (by omega), hm₂' a' ha']).mono (by omega))
  wram_exec [hRq, hF₄e, k₄dp, k₄beta]
  refine WP.name fun y₅ hy₅ => ?_
  have em₅ : y₅.mem = y₄.mem := by subst hy₅; rfl
  wram_call (NatMul.exec hw (y₅.comap (natBank (k := 25) (n := 51) (by norm_num)))
    (A := a / Nat.gcd a d) (B := d) (f := F₄)
    (by show y₅.regs mBeta = radix w; subst hy₅; wram_simp [k₄beta])
    (by show y₅.regs mFrontier = F₄; subst hy₅; wram_simp)
    (by show Holds w y₅.mem (y₅.regs mPa) _; rw [em₅]; subst hy₅; wram_simp; exact hq₄.1)
    (by show blockEnd w (y₅.regs mPa) _ ≤ F₄; subst hy₅; wram_simp; exact hq₄.2)
    (by show Holds w y₅.mem (y₅.regs mPb) d; rw [em₅]; subst hy₅; wram_simp [k₄dp]
        exact hden₄.1)
    (by show blockEnd w (y₅.regs mPb) d ≤ F₄; subst hy₅; wram_simp [k₄dp]; exact hden₄.2)
    (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₆ ⟨⟨hres₆, hp₆, hbe₆, hF₆, hm₆, -, -, -⟩, hout₆⟩
  obtain ⟨F₆, hF₆e⟩ : ∃ F, y₆.regs mFrontier = F := ⟨_, rfl⟩
  replace hres₆ : y₆.regs mRes = F₄ := hres₆
  replace hp₆ : NatAt w y₆.mem F₄ (a / Nat.gcd a d * d) F₆ := ⟨hp₆, hF₆e ▸ hbe₆⟩
  replace hF₆ : F₆ ≤ F₄ + NatMul.alloc (digitLen w (a / Nat.gcd a d)) (digitLen w d) :=
    hF₆e ▸ hF₆
  have hF₄F₆ : F₄ ≤ F₆ := by have := hp₆.lt; omega
  have g₆ : ∀ q : Fin 51, 32 ≤ q.val → y₆.regs q = y₅.regs q := fun q hq =>
    hout₆ q (natBank_ne _ (le_trans (by norm_num) hq))
  have hthru : ∀ q : Fin 51, 32 ≤ q.val → q ∉ cellRegs → y₆.regs q = y.regs q := by
    intro q hq hS
    have hS' := hS
    simp only [cellRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hS'
    obtain ⟨b₁, b₂, b₃, b₄, b₅, b₆, b₇, b₈⟩ := hS'
    obtain ⟨c₁, c₂, c₃, c₄, c₅, c₆, c₇, c₈, c₉⟩ := bank_ne hq
    rw [g₆ q hq]; subst hy₅; wram_simp
    rw [g₄ q hq]; subst hy₃; wram_simp
    rw [g₂ q hq]; subst hy₁; wram_simp
  have k₆ : y₆.regs one = 1 ∧ y₆.regs jj = jv := by
    refine ⟨?_, ?_⟩
    · rw [hthru one (by decide) (by decide)]; exact hyone
    · rw [g₆ jj (by decide)]; subst hy₅; wram_simp
      rw [g₄ jj (by decide)]; subst hy₃; wram_simp
      rw [g₂ jj (by decide)]; subst hy₁; wram_simp [hjv]
  obtain ⟨k₆one, k₆jj⟩ := k₆
  have hm₆' : ∀ a' < F₄, y₆.mem a' = y₄.mem a' := fun a' ha' => by rw [hm₆ a' ha', em₅]
  have htime : NatGcd.time (Nat.log 2 a + Nat.log 2 d + 2) (digitLen w a + digitLen w d) +
      NatDivMod.time (Nat.log 2 a + 1) (digitLen w a) (digitLen w (Nat.gcd a d)) +
      NatMul.time (digitLen w (a / Nat.gcd a d)) (digitLen w d) + 40 ≤ cellTime L := by
    unfold cellTime; omega
  wram_exec [hres₆, hF₆e, k₆one, k₆jj]
  refine ⟨⟨fun q hq hS => ?_, ?_, ?_, by wram_simp; omega,
    by wram_simp; rw [hL]; omega, fun a' ha' => ?_⟩, by wram_simp⟩
  · have hS' := hS
    simp only [cellRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hS'
    obtain ⟨b₁, b₂, b₃, b₄, b₅, b₆, b₇, b₈⟩ := hS'
    wram_simp
    rw [hthru q hq hS]
    exact hfz q hq hS
  · wram_simp
    rw [show i * n + (jv + 1) = i * n + jv + 1 by omega, ← hlcm]
    exact hp₆
  · rw [show i * n + (jv + 1) = i * n + jv + 1 by omega, lcmPrefix_succ P hi hj]
    rw [show (i * n + jv + 1) * b = (i * n + jv + 1) * b from rfl]
    exact hnew
  · wram_simp
    rw [hm₆' a' (by omega), hm₄' a' (by omega), hm₂' a' (by omega), hyM a' ha']

/-- The registers written by the loop over the vectors. -/
def rowRegs : List (Fin 51) := [jj, addr, qp, dp, cur, gp, qq, frontier, vp, ii]

/-- The invariant of the loop over the vectors. -/
def RowsInv (w m n b f : ℕ) (P : Fin m → Vec n) (M₀ : ℕ → ℕ) (x₀ : Data 51) (i : ℕ)
    (y : Data 51) : Prop :=
  (∀ q : Fin 51, 32 ≤ q.val → q ∉ rowRegs → y.regs q = x₀.regs q) ∧
    NatAt w y.mem (y.regs cur) (lcmPrefix P (i * n)) (y.regs frontier) ∧
    lcmPrefix P (i * n) ≤ 2 ^ (i * n * b) ∧ f ≤ y.regs frontier ∧
    y.regs frontier ≤ f + 2 + i * n * cellAlloc (sizeL m n b) ∧ (∀ a < f, y.mem a = M₀ a)

private theorem row_step {w : ℕ} (hw : 2 ≤ w) {m n b f pP : ℕ} {P : Fin m → Vec n}
    {M₀ : ℕ → ℕ} {x₀ : Data 51} (hb : ∀ a c, (P a c).den ≤ 2 ^ b)
    (hP : VecListAt w M₀ pP P f) (hx₀pv : x₀.regs pv = pP) (hx₀nn : x₀.regs nn = n)
    (hx₀one : x₀.regs one = 1) (hx₀two : x₀.regs two = 2) (hx₀beta : x₀.regs beta = radix w)
    (hx₀half : x₀.regs half = w / 2)
    (hfit : Fits w (f + 2 + m * n * cellAlloc (sizeL m n b))) (y : Data 51)
    (hy : RowsInv w m n b f P M₀ x₀ (y.regs ii) y) (hi : y.regs ii < m) :
    ∃ z, ExecWithin w rowBody y z (n * (cellTime (sizeL m n b) + 2) + 8) ∧
      RowsInv w m n b f P M₀ x₀ (y.regs ii + 1) z ∧ z.regs ii = y.regs ii + 1 := by
  obtain ⟨hfz, hcur, hcurb, hF₀y, hyF, hyM⟩ := hy
  obtain ⟨iv, hiv⟩ : ∃ v, y.regs ii = v := ⟨_, rfl⟩
  rw [hiv] at hi hcur hcurb hyF ⊢
  have hfr : ∀ q : Fin 51, q ∉ rowRegs → 32 ≤ q.val → y.regs q = x₀.regs q :=
    fun q hq hq' => hfz q hq' hq
  have hypv : y.regs pv = pP := (hfr pv (by decide) (by decide)).trans hx₀pv
  have hytwo : y.regs two = 2 := (hfr two (by decide) (by decide)).trans hx₀two
  have hyone : y.regs one = 1 := (hfr one (by decide) (by decide)).trans hx₀one
  have hP' := hP
  obtain ⟨hPsz, -, -, -⟩ := hP'
  have hrd : y.mem (pP + 2 + iv) = M₀ (pP + 2 + iv) := hyM _ (by omega)
  have h₁ : Fits w (pP + 2) := hfit.of_le (by omega)
  have h₂ : Fits w (pP + 2 + iv) := hfit.of_le (by omega)
  have h₃ : Fits w (iv + 1) := hfit.of_le (by omega)
  unfold rowBody
  wram_exec [hypv, hytwo, hiv, hrd]
  refine WP.name fun y₁ hy₁ => ?_
  have hI : CellInv w m n b f pP P M₀ y₁ iv (y₁.regs jj) y₁ := by
    have hjj : y₁.regs jj = 0 := by subst hy₁; wram_simp
    rw [hjj]
    refine ⟨fun _ _ _ => rfl, ?_, hcurb, by subst hy₁; wram_simp; exact hF₀y,
      by subst hy₁; wram_simp; exact hyF, fun a ha => by subst hy₁; wram_simp; exact hyM a ha⟩
    subst hy₁; wram_simp
    exact hcur
  have e₁ : y₁.regs vp = M₀ (pP + 2 + iv) ∧ y₁.regs nn = n ∧ y₁.regs one = 1 ∧
      y₁.regs beta = radix w ∧ y₁.regs half = w / 2 ∧ y₁.regs jj = 0 := by
    subst hy₁
    refine ⟨by wram_simp, ?_, ?_, ?_, ?_, by wram_simp⟩ <;> (wram_simp; rw [hfr _ (by decide) (by decide)])
    exacts [hx₀nn, hx₀one, hx₀beta, hx₀half]
  obtain ⟨e₁₁, e₁₂, e₁₃, e₁₄, e₁₅, e₁₆⟩ := e₁
  obtain ⟨z, hz, hzI, -⟩ := ExecWithin.loop_count (index := jj) (limit := nn) (N := n)
    (T := cellTime (sizeL m n b)) (body := cellBody)
    (fun j y => CellInv w m n b f pP P M₀ y₁ iv j y)
    (fun y hy => (hy.1 nn (by decide) (by decide)).trans e₁₂)
    (fun y hy hj => cell_step hw hi hb hP e₁₁ e₁₂ e₁₃ e₁₄ e₁₅ hfit y hy hj) (by omega) hI
  rw [e₁₆, Nat.sub_zero] at hz
  refine WP.of_execWithin hz ?_
  obtain ⟨hzfz, hzcur, hzb, hzF₀, hzF, hzM⟩ := hzI
  have hzii : z.regs ii = iv := by
    rw [hzfz ii (by decide) (by decide)]; subst hy₁; wram_simp [hiv]
  have hzone : z.regs one = 1 := by rw [hzfz one (by decide) (by decide)]; exact e₁₃
  have hrow : iv * n + n = (iv + 1) * n := by ring
  wram_exec [hzii, hzone]
  refine ⟨⟨fun q hq hS => ?_, ?_, ?_, by wram_simp; exact hzF₀, ?_,
    fun a ha => by wram_simp; exact hzM a ha⟩, by wram_simp⟩
  · have hS' := hS
    simp only [rowRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hS'
    obtain ⟨b₁, b₂, b₃, b₄, b₅, b₆, b₇, b₈, b₉, b₁₀⟩ := hS'
    have hnot : q ∉ cellRegs := by
      simp only [cellRegs, List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨b₁, b₂, b₃, b₄, b₅, b₆, b₇, b₈⟩
    wram_simp
    rw [hzfz q hq hnot]; subst hy₁; wram_simp; exact hfz q hq hS
  · wram_simp; rw [← hrow]; exact hzcur
  · rw [← hrow]; exact hzb
  · wram_simp; rw [← hrow]; exact hzF

/-- **The common denominator on the word RAM.** For a list `P` of `m` vectors of length `n` at
`pv` (`VecListAt`) below the frontier `f`, with denominators at most `2^b`, the program writes the
block of `famDen P` (the lcm of all entry denominators; `commonDen B = famDen B.get`) in
`[f, frontier)` and leaves its address in `res`, within `time m n b` instructions and
`alloc m n b` cells. Memory below `f`, `pv`, `beta` and `half` are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 51) {m n b f : ℕ} {P : Fin m → Vec n}
    (hb : ∀ a c, (P a c).den ≤ 2 ^ b) (hbeta : x.regs beta = radix w)
    (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hP : VecListAt w x.mem (x.regs pv) P f) (hfit : Fits w (f + alloc m n b)) :
    ∃ y, ExecWithin w program x y (time m n b) ∧
      NatAt w y.mem (y.regs res) (famDen P) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc m n b ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs beta = radix w ∧ y.regs half = w / 2 ∧
      y.regs pv = x.regs pv := by
  obtain ⟨pP, hpP⟩ : ∃ p, x.regs pv = p := ⟨_, rfl⟩
  rw [hpP] at hP ⊢
  have hP' := hP
  obtain ⟨hPsz, hPm, hPn, -⟩ := hP'
  unfold alloc at hfit ⊢
  unfold time
  have h1 : Fits w 1 := hfit.of_le (by omega)
  have h2 : Fits w 2 := hfit.of_le (by omega)
  have hfa : Fits w (pP + 1) := hfit.of_le (by omega)
  have hf₁ : Fits w (f + 1) := hfit.of_le (by omega)
  have hf₂ : Fits w (f + 2) := hfit.of_le (by omega)
  unfold program
  wram_exec [hpP, hPm, hPn, hf]
  refine WP.name fun x₀ hx₀ => ?_
  have hm₀ : ∀ a < f, x₀.mem a = x.mem a := fun a ha => by subst hx₀; wram_simp
  have e : x₀.regs pv = pP ∧ x₀.regs nn = n ∧ x₀.regs one = 1 ∧ x₀.regs two = 2 ∧
      x₀.regs beta = radix w ∧ x₀.regs half = w / 2 ∧ x₀.regs mm = m ∧ x₀.regs ii = 0 ∧
      x₀.regs cur = f ∧ x₀.regs frontier = f + 2 := by
    subst hx₀
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> wram_simp [hpP, hPm, hPn, hbeta, hhalf, hf]
  obtain ⟨e₁, e₂, e₃, e₄, e₅, e₆, e₇, e₈, e₉, e₁₀⟩ := e
  have hP₀ : VecListAt w x₀.mem pP P f := hP.mono_mem hm₀
  have hone : NatAt w x₀.mem f 1 (f + 2) := by
    have hd1 : digitLen w 1 = 1 := by simp [digitLen, digitsOf_one hw]
    refine ⟨⟨?_, fun i hi => ?_⟩, by unfold blockEnd; omega⟩
    · rw [hd1]; subst hx₀; wram_simp
    · rw [hd1] at hi
      obtain rfl : i = 0 := by omega
      rw [digitsOf_one hw]
      subst hx₀; wram_simp; rfl
  have hI : RowsInv w m n b f P x₀.mem x₀ (x₀.regs ii) x₀ := by
    rw [e₈]
    refine ⟨fun _ _ _ => rfl, ?_, by simp [lcmPrefix_zero], by rw [e₁₀]; omega,
      by rw [e₁₀]; omega, fun _ _ => rfl⟩
    rw [e₉, e₁₀, Nat.zero_mul, lcmPrefix_zero]
    exact hone
  obtain ⟨y, hy, hyI, -⟩ := ExecWithin.loop_count (index := ii) (limit := mm) (N := m)
    (T := n * (cellTime (sizeL m n b) + 2) + 8) (body := rowBody)
    (fun i y => RowsInv w m n b f P x₀.mem x₀ i y)
    (fun y hy => (hy.1 mm (by decide) (by decide)).trans e₇)
    (fun y hy hi => row_step hw hb hP₀ e₁ e₂ e₃ e₄ e₅ e₆ (hfit.of_le (by omega)) y hy hi)
    (by omega) hI
  rw [e₈, Nat.sub_zero] at hy
  refine WP.of_execWithin hy ?_
  obtain ⟨hyfz, hycur, -, hyF₀, hyF, hyM⟩ := hyI
  have k : y.regs beta = radix w ∧ y.regs half = w / 2 ∧ y.regs pv = pP := by
    refine ⟨?_, ?_, ?_⟩ <;> rw [hyfz _ (by decide) (by decide)]
    exacts [e₅, e₆, e₁]
  obtain ⟨k₁, k₂, k₃⟩ := k
  rw [lcmPrefix_full] at hycur
  have ht : m * (n * (cellTime (sizeL m n b) + 2) + 8 + 2) =
      m * (n * (cellTime (sizeL m n b) + 2) + 10) := rfl
  wram_exec
  refine ⟨by wram_simp; exact hycur, by wram_simp; exact hyF₀, by wram_simp; omega,
    fun a ha => by wram_simp; rw [hyM a ha, hm₀ a ha], by wram_simp [k₁], by wram_simp [k₂],
    by wram_simp [k₃]⟩

/-- `HNFDen.exec` on renamed registers. -/
theorem exec_rename {r w : ℕ} (g : Fin 51 → Fin r) (hg : g.Injective) (hw : 2 ≤ w) (x : Data r)
    {m n b f : ℕ} {P : Fin m → Vec n} (hb : ∀ a c, (P a c).den ≤ 2 ^ b)
    (hbeta : x.regs (g beta) = radix w) (hhalf : x.regs (g half) = w / 2)
    (hf : x.regs (g frontier) = f) (hP : VecListAt w x.mem (x.regs (g pv)) P f)
    (hfit : Fits w (f + alloc m n b)) :
    ∃ y, ExecWithin w (program.rename g) x y (time m n b) ∧
      NatAt w y.mem (y.regs (g res)) (famDen P) (y.regs (g frontier)) ∧
      f ≤ y.regs (g frontier) ∧ y.regs (g frontier) ≤ f + alloc m n b ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs (g beta) = radix w ∧ y.regs (g half) = w / 2 ∧
      y.regs (g pv) = x.regs (g pv) ∧ ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hb hbeta hhalf hf hP hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, hframe⟩

end HNFDen

end SingleExponentialLIP.WordRAM

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword Cslib.LinearAlgebra Algorithm
open scoped Matrix

/-! ### The augmented integer table `[famRows P | I]` -/

namespace HNFAug

/-- The dividend of `NatDivMod`. -/
abbrev dPa : Fin 63 := 16
/-- The divisor of `NatDivMod`. -/
abbrev dPb : Fin 63 := 17
/-- The radix of `NatDivMod`. -/
abbrev dBeta : Fin 63 := 18
/-- The half width of `NatDivMod`. -/
abbrev dHalf : Fin 63 := 19
/-- The frontier of `NatDivMod`. -/
abbrev dFrontier : Fin 63 := 20
/-- The quotient of `NatDivMod`. -/
abbrev dResq : Fin 63 := 21
/-- The remainder of `NatDivMod`. -/
abbrev dResr : Fin 63 := 22
/-- The operand of `IntOfNat`. -/
abbrev iPa : Fin 63 := 11
/-- The radix of `IntOfNat`. -/
abbrev iBeta : Fin 63 := 12
/-- The frontier of `IntOfNat`. -/
abbrev iFrontier : Fin 63 := 13
/-- The result of `IntOfNat`. -/
abbrev iRes : Fin 63 := 14
/-- The first factor of `IntMul`. -/
abbrev mPa : Fin 63 := 25
/-- The second factor of `IntMul`. -/
abbrev mPb : Fin 63 := 26
/-- The radix of `IntMul`. -/
abbrev mBeta : Fin 63 := 27
/-- The frontier of `IntMul`. -/
abbrev mFrontier : Fin 63 := 28
/-- The result of `IntMul`. -/
abbrev mRes : Fin 63 := 29
/-- Input: the address of the list of vectors (preserved). -/
abbrev pv : Fin 63 := 36
/-- Input: the address of the block of the common denominator (preserved). -/
abbrev pd : Fin 63 := 37
/-- The radix (preserved). -/
abbrev beta : Fin 63 := 38
/-- The half width (preserved). -/
abbrev half : Fin 63 := 39
/-- The frontier. -/
abbrev frontier : Fin 63 := 40
/-- Output: the address of the table. -/
abbrev res : Fin 63 := 41
/-- Constant one. -/
abbrev one : Fin 63 := 42
/-- Constant two. -/
abbrev two : Fin 63 := 43
/-- Constant zero. -/
abbrev zero : Fin 63 := 44
/-- The number `m` of vectors. -/
abbrev mm : Fin 63 := 45
/-- The length `n` of the vectors. -/
abbrev nn : Fin 63 := 46
/-- The number `n + m` of columns of the table. -/
abbrev nc2 : Fin 63 := 47
/-- The row counter `i`. -/
abbrev ii : Fin 63 := 48
/-- The column counter `j < n`. -/
abbrev jj : Fin 63 := 49
/-- The column counter `l < m` of the identity block. -/
abbrev ll : Fin 63 := 50
/-- The address of vector `i`. -/
abbrev vp : Fin 63 := 51
/-- The address of the rational entry. -/
abbrev qp : Fin 63 := 52
/-- The address of its denominator. -/
abbrev dp : Fin 63 := 53
/-- The address of its numerator. -/
abbrev np : Fin 63 := 54
/-- The address of the quotient `d / den`. -/
abbrev qq : Fin 63 := 55
/-- The address of the integer `d / den`. -/
abbrev qi : Fin 63 := 56
/-- The new pointer. -/
abbrev v : Fin 63 := 57
/-- Address scratch. -/
abbrev addr : Fin 63 := 58
/-- Scratch. -/
abbrev tmp : Fin 63 := 59
/-- The first pointer cell of the table. -/
abbrev tbase : Fin 63 := 60
/-- The address of the integer `0`. -/
abbrev p0 : Fin 63 := 61
/-- The address of the integer `1`. -/
abbrev p1 : Fin 63 := 62

/-- Entry `(i, j)` for `j < n`: `(d / den) · num` (`NatDivMod`, `IntOfNat`, `IntMul`). -/
def cellBody : Code .standard 63 := ram[
  addr ← vp + one; addr ← addr + jj; qp ← *addr; np ← *qp; addr ← qp + one; dp ← *addr;
  dPa ← pd; dPb ← dp; dBeta ← beta; dHalf ← half; dFrontier ← frontier;
  ⟪NatDivMod.program.rename (natBank (by norm_num))⟫;
  qq ← dResq; frontier ← dFrontier;
  iPa ← qq; iBeta ← beta; iFrontier ← frontier;
  ⟪IntOfNat.program.rename (natBank (by norm_num))⟫;
  qi ← iRes; frontier ← iFrontier;
  mPa ← qi; mPb ← np; mBeta ← beta; mFrontier ← frontier;
  ⟪IntMul.program.rename (natBank (by norm_num))⟫;
  v ← mRes; frontier ← mFrontier;
  tmp ← ii * nc2; tmp ← tmp + jj; tmp ← tbase + tmp; *tmp ← v;
  jj ← jj + one ]

/-- The loop over the columns `j < n`. -/
def cellLoop : Code .standard 63 := .loop (.lt jj nn) cellBody

/-- Store the pointer in `v` as entry `(i, n + l)` and advance. -/
def idStore : Code .standard 63 := ram[
  tmp ← ii * nc2; tmp ← tmp + nn; tmp ← tmp + ll; tmp ← tbase + tmp; *tmp ← v;
  ll ← ll + one ]

/-- Entry `(i, n + l)`: a pointer to the shared integer `1` if `l = i`, `0` otherwise. -/
def idBody : Code .standard 63 := ram[ if ll = ii then [ v ← p1 ] else [ v ← p0 ]; ⟪idStore⟫ ]

/-- The loop over the identity block. -/
def idLoop : Code .standard 63 := .loop (.lt ll mm) idBody

/-- Row `i`. -/
def rowBody : Code .standard 63 := ram[
  addr ← pv + two; addr ← addr + ii; vp ← *addr; jj ← #0; ⟪cellLoop⟫; ll ← #0; ⟪idLoop⟫;
  ii ← ii + one ]

/-- The loop over the rows. -/
def rowsLoop : Code .standard 63 := .loop (.lt ii mm) rowBody

/-- **The augmented integer table** `augmentId (famRows P)`: the shared integers `0` and `1`, the
header `m, n + m`, then every row. -/
def program : Code .standard 63 := ram[
  one ← #1; two ← #2; zero ← #0;
  mm ← *pv; addr ← pv + one; nn ← *addr; nc2 ← nn + mm;
  p0 ← frontier; *p0 ← zero; addr ← p0 + one; *addr ← zero;
  p1 ← p0 + two; *p1 ← zero; addr ← p1 + one; *addr ← one; addr ← addr + one; *addr ← one;
  res ← addr + one; *res ← mm; addr ← res + one; *addr ← nc2; tbase ← res + two;
  tmp ← mm * nc2; frontier ← tbase + tmp;
  ii ← #0; ⟪rowsLoop⟫ ]

/-- The bit-length parameter: numerators and denominators at most `2^b`, the common denominator at
most `2^(m n b)`. -/
def sizeL (m n b : ℕ) : ℕ := (m * n + 1) * b + 1

/-- The instruction bound of an entry `j < n`. -/
def cellTime (L : ℕ) : ℕ := L * (140 * L + 160) + 7 * L + 13 * L * L + 34 * L + 140

/-- The cells allocated by an entry `j < n`. -/
def cellAlloc (L : ℕ) : ℕ := L * (3 * L + 6) + 2 + (L + 2) + (2 * L + 2)

/-- The instruction bound. -/
def time (m n b : ℕ) : ℕ :=
  m * (n * (cellTime (sizeL m n b) + 2) + m * 12 + 14) + 40

/-- The cells allocated at the frontier. -/
def alloc (m n b : ℕ) : ℕ := 7 + (n + m) + m * (n + m) + m * n * cellAlloc (sizeL m n b)

/-- Entry `(i', c')` of the table at `T`: for `c' < n` a new integer `famRows P i' c'` at or above
`F₀`, and otherwise the shared `1` (at `p0 + 2`) on the diagonal of the identity block and the
shared `0` (at `p0`) off it. -/
def CellDone (w m n T F₀ p0 : ℕ) (P : Fin m → Vec n) (mem : ℕ → ℕ) (F i' c' : ℕ) : Prop :=
  (∀ (hi : i' < m) (hc : c' < n),
    IntAbove w mem (mem (T + 2 + (i' * (n + m) + c'))) (famRows P ⟨i', hi⟩ ⟨c', hc⟩) F₀ F) ∧
  (n ≤ c' → mem (T + 2 + (i' * (n + m) + c')) = if i' = c' - n then p0 + 2 else p0)

/-- Finished cells survive when memory below the bound is unchanged. -/
theorem CellDone.of_mem {w m n T F₀ p0 : ℕ} {P : Fin m → Vec n} {mem mem' : ℕ → ℕ}
    {F F' i' c' : ℕ} (h : CellDone w m n T F₀ p0 P mem F i' c')
    (hcell : T + 2 + (i' * (n + m) + c') < F) (hF : F ≤ F') (hm : ∀ a < F, mem' a = mem a) :
    CellDone w m n T F₀ p0 P mem' F' i' c' := by
  have hc : mem' (T + 2 + (i' * (n + m) + c')) = mem (T + 2 + (i' * (n + m) + c')) := hm _ hcell
  refine ⟨fun hi hc' => ?_, fun hn => ?_⟩
  · rw [hc]; exact ((h.1 hi hc').mono_mem hm).mono hF
  · rw [hc]; exact h.2 hn

/-- Finished cells survive a write to another cell of the table. -/
theorem CellDone.of_write {w m n T F₀ p0 : ℕ} {P : Fin m → Vec n} {mem : ℕ → ℕ}
    {F i' c' a u : ℕ} (h : CellDone w m n T F₀ p0 P mem F i' c')
    (ha : a ≠ T + 2 + (i' * (n + m) + c')) (haF : a < F₀) :
    CellDone w m n T F₀ p0 P (Function.update mem a u) F i' c' := by
  have hc : Function.update mem a u (T + 2 + (i' * (n + m) + c')) =
      mem (T + 2 + (i' * (n + m) + c')) := Function.update_of_ne ha.symm _ _
  refine ⟨fun hi hc' => ?_, fun hn => ?_⟩
  · rw [hc]; exact (h.1 hi hc').update_of_lt haF
  · rw [hc]; exact h.2 hn

/-- The shared integers `0` at `p0` and `1` at `p0 + 2`, and the table header at `p0 + 5`. -/
def Shared (w m n p0 : ℕ) (mem : ℕ → ℕ) : Prop :=
  IntAt w mem p0 0 (p0 + 2) ∧ IntAt w mem (p0 + 2) 1 (p0 + 5) ∧ mem (p0 + 5) = m ∧
    mem (p0 + 5 + 1) = n + m

/-- The shared integers survive when memory below the table is unchanged. -/
theorem Shared.of_eq {w m n p0 : ℕ} {mem mem' : ℕ → ℕ} (h : Shared w m n p0 mem)
    (hm : ∀ a < p0 + 7, mem' a = mem a) : Shared w m n p0 mem' :=
  ⟨h.1.mono_mem fun a ha => hm a (by omega), h.2.1.mono_mem fun a ha => hm a (by omega),
    by rw [hm _ (by omega), h.2.2.1], by rw [hm _ (by omega), h.2.2.2]⟩

/-- The registers written by the loops. -/
def loopRegs : List (Fin 63) :=
  [ii, jj, ll, vp, qp, dp, np, qq, qi, v, addr, tmp, frontier]

/-- A register at or above the bank is none of the bank registers set by the loops. -/
theorem bank_ne {q : Fin 63} (hq : 36 ≤ q.val) :
    q ≠ dPa ∧ q ≠ dPb ∧ q ≠ dBeta ∧ q ≠ dHalf ∧ q ≠ dFrontier ∧ q ≠ iPa ∧ q ≠ iBeta ∧
      q ≠ iFrontier ∧ q ≠ mPa ∧ q ≠ mPb ∧ q ≠ mBeta ∧ q ≠ mFrontier := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (intro h; rw [h] at hq; exact absurd hq (by decide))

/-- The invariant of the loops over row `i`: cells before `(i, c)` in row-major order are done. -/
def RowInv (w m n f F₀ CA pP i : ℕ) (P : Fin m → Vec n) (M₀ : ℕ → ℕ) (x₀ : Data 63) (c : ℕ)
    (y : Data 63) : Prop :=
  (∀ q : Fin 63, 36 ≤ q.val → q ∉ loopRegs → y.regs q = x₀.regs q) ∧ y.regs ii = i ∧
    y.regs vp = M₀ (pP + 2 + i) ∧
    F₀ ≤ y.regs frontier ∧ y.regs frontier ≤ F₀ + (i * n + min c n) * CA ∧
    (∀ a < f, y.mem a = M₀ a) ∧ Shared w m n f y.mem ∧
    ∀ i' c', c' < n + m → (i' < i ∨ i' = i ∧ c' < c) →
      CellDone w m n (f + 5) F₀ f P y.mem (y.regs frontier) i' c'

/-- Bounds for the entries: `d ≤ 2^(m n b)`, numerators and denominators `≤ 2^b`. -/
theorem famRows_natAbs_le {m n b : ℕ} {P : Fin m → Vec n}
    (hb : ∀ a c, (P a c).num.natAbs ≤ 2 ^ b ∧ (P a c).den ≤ 2 ^ b) (i : Fin m) (j : Fin n) :
    (famRows P i j).natAbs ≤ 2 ^ ((m * n + 1) * b) := by
  have hd : famDen P ≤ 2 ^ (m * n * b) := by
    rw [← HNFDen.lcmPrefix_full]
    clear i j
    suffices h : ∀ t ≤ m * n, HNFDen.lcmPrefix P t ≤ 2 ^ (t * b) by
      exact h _ le_rfl
    intro t
    induction t with
    | zero => intro _; rw [HNFDen.lcmPrefix_zero]; simp
    | succ t ih =>
      intro ht
      have hn : 0 < n := by
        rcases Nat.eq_zero_or_pos n with h | h
        · rw [h] at ht; simp at ht
        · exact h
      have hi : t / n < m := by
        rw [Nat.div_lt_iff_lt_mul hn]; omega
      have hj : t % n < n := Nat.mod_lt _ hn
      have heq : t / n * n + t % n = t := by rw [Nat.mul_comm]; exact Nat.div_add_mod t n
      have := HNFDen.lcmPrefix_succ P hi hj
      rw [heq] at this
      rw [this]
      exact HNFDen.lcm_le_pow (ih (by omega)) (hb _ _).2
  unfold famRows
  rw [Int.natAbs_mul, Int.natAbs_natCast]
  calc famDen P / (P i j).den * (P i j).num.natAbs ≤ famDen P * 2 ^ b :=
        Nat.mul_le_mul (Nat.div_le_self _ _) (hb i j).1
    _ ≤ 2 ^ (m * n * b) * 2 ^ b := Nat.mul_le_mul_right _ hd
    _ = 2 ^ ((m * n + 1) * b) := by rw [← pow_add]; ring_nf

/-- The common denominator is at most `2^(m n b)`. -/
theorem famDen_le {m n b : ℕ} {P : Fin m → Vec n} (hb : ∀ a c, (P a c).den ≤ 2 ^ b) :
    famDen P ≤ 2 ^ (m * n * b) := by
  rw [← HNFDen.lcmPrefix_full]
  suffices h : ∀ t ≤ m * n, HNFDen.lcmPrefix P t ≤ 2 ^ (t * b) by exact h _ le_rfl
  intro t
  induction t with
  | zero => intro _; rw [HNFDen.lcmPrefix_zero]; simp
  | succ t ih =>
    intro ht
    have hn : 0 < n := by
      rcases Nat.eq_zero_or_pos n with h | h
      · rw [h] at ht; simp at ht
      · exact h
    have hi : t / n < m := by rw [Nat.div_lt_iff_lt_mul hn]; omega
    have hj : t % n < n := Nat.mod_lt _ hn
    have heq : t / n * n + t % n = t := by rw [Nat.mul_comm]; exact Nat.div_add_mod t n
    have := HNFDen.lcmPrefix_succ P hi hj
    rw [heq] at this
    rw [this]
    exact HNFDen.lcm_le_pow (ih (by omega)) (hb _ _)

private theorem cell_step {w : ℕ} (hw : 2 ≤ w) {m n b f pP pD i : ℕ} {P : Fin m → Vec n}
    {M₀ : ℕ → ℕ} {x₀ : Data 63} (hi : i < m)
    (hb : ∀ a c, (P a c).num.natAbs ≤ 2 ^ b ∧ (P a c).den ≤ 2 ^ b)
    (hP : VecListAt w M₀ pP P f) (hd : NatAt w M₀ pD (famDen P) f)
    (hx₀pd : x₀.regs pd = pD) (hx₀one : x₀.regs one = 1) (hx₀beta : x₀.regs beta = radix w)
    (hx₀half : x₀.regs half = w / 2) (hx₀nc2 : x₀.regs nc2 = n + m)
    (hx₀tb : x₀.regs tbase = f + 7)
    (hfit : Fits w (f + 7 + m * (n + m) + m * n * cellAlloc (sizeL m n b))) (y : Data 63)
    (hy : RowInv w m n f (f + 7 + m * (n + m)) (cellAlloc (sizeL m n b)) pP i P M₀ x₀ (y.regs jj) y)
    (hj : y.regs jj < n) :
    ∃ z, ExecWithin w cellBody y z (cellTime (sizeL m n b)) ∧
      RowInv w m n f (f + 7 + m * (n + m)) (cellAlloc (sizeL m n b)) pP i P M₀ x₀ (y.regs jj + 1) z ∧
      z.regs jj = y.regs jj + 1 := by
  obtain ⟨hfz, hyi, hyvp, hF₀y, hyF, hyM, hysh, hdone⟩ := hy
  obtain ⟨L, hL⟩ : ∃ L, sizeL m n b = L := ⟨_, rfl⟩
  rw [hL] at hfit hyF ⊢
  obtain ⟨jv, hjv⟩ : ∃ v, y.regs jj = v := ⟨_, rfl⟩
  rw [hjv] at hj hyF hdone ⊢
  rw [min_eq_left hj.le] at hyF
  have hfr : ∀ q : Fin 63, q ∉ loopRegs → 36 ≤ q.val → y.regs q = x₀.regs q :=
    fun q hq hq' => hfz q hq' hq
  have hypd : y.regs pd = pD := (hfr pd (by decide) (by decide)).trans hx₀pd
  have hyone : y.regs one = 1 := (hfr one (by decide) (by decide)).trans hx₀one
  have hybeta : y.regs beta = radix w := (hfr beta (by decide) (by decide)).trans hx₀beta
  have hyhalf : y.regs half = w / 2 := (hfr half (by decide) (by decide)).trans hx₀half
  have hync2 : y.regs nc2 = n + m := (hfr nc2 (by decide) (by decide)).trans hx₀nc2
  have hytb : y.regs tbase = f + 7 := (hfr tbase (by decide) (by decide)).trans hx₀tb
  obtain ⟨Fy, hFy⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
  rw [hFy] at hF₀y hyF hdone
  obtain ⟨hPsz, hPm, hPn, hPv⟩ := hP
  obtain ⟨V, hV⟩ : ∃ v, M₀ (pP + 2 + i) = v := ⟨_, rfl⟩
  have hVec := hPv ⟨i, hi⟩
  rw [hV] at hVec hyvp
  obtain ⟨hVsz, hVn, hVr⟩ := hVec
  obtain ⟨Q, hQ⟩ : ∃ q, M₀ (V + 1 + jv) = q := ⟨_, rfl⟩
  have hRat := hVr ⟨jv, hj⟩
  rw [hQ] at hRat
  obtain ⟨hQf, hnum, hden⟩ := hRat
  obtain ⟨Nm, hNm⟩ : ∃ p, M₀ Q = p := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ d, M₀ (Q + 1) = d := ⟨_, rfl⟩
  rw [hNm] at hnum
  rw [hD] at hden
  have hidx : i * (n + m) + jv < m * (n + m) := rowMajor_lt hi (by omega)
  -- values and sizes
  set q := famDen P / (P ⟨i, hi⟩ ⟨jv, hj⟩).den with hq
  set z := (P ⟨i, hi⟩ ⟨jv, hj⟩).num with hz
  have hdvd : (P ⟨i, hi⟩ ⟨jv, hj⟩).den ∣ famDen P := den_dvd_famDen P _ _
  have hdenpos : 0 < (P ⟨i, hi⟩ ⟨jv, hj⟩).den := (P ⟨i, hi⟩ ⟨jv, hj⟩).den_pos
  have hdb : famDen P ≤ 2 ^ ((m * n + 1) * b) := (famDen_le (fun a c => (hb a c).2)).trans
    (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right b (Nat.le_succ _)))
  have hpow : 2 ^ b ≤ 2 ^ ((m * n + 1) * b) :=
    Nat.pow_le_pow_right (by norm_num) (Nat.le_mul_of_pos_left b (Nat.succ_pos _))
  have hqb : q ≤ 2 ^ ((m * n + 1) * b) := (Nat.div_le_self _ _).trans hdb
  have hzb : z.natAbs ≤ 2 ^ ((m * n + 1) * b) := (hb _ _).1.trans hpow
  have hdenb : (P ⟨i, hi⟩ ⟨jv, hj⟩).den ≤ 2 ^ ((m * n + 1) * b) := (hb _ _).2.trans hpow
  have hval : famRows P ⟨i, hi⟩ ⟨jv, hj⟩ = (q : ℤ) * z := rfl
  have zd := digitLen_le_of_le_two_pow hw hdb
  have zd' := log_le_of_le_two_pow hdb
  have zq := digitLen_le_of_le_two_pow hw hqb
  have zz := digitLen_le_of_le_two_pow hw hzb
  have zden := digitLen_le_of_le_two_pow hw hdenb
  have hLdef : L = (m * n + 1) * b + 1 := hL.symm
  rw [← hLdef] at zd zq zz zden
  have zd'' : Nat.log 2 (famDen P) + 1 ≤ L := by omega
  have hdA : NatDivMod.alloc (Nat.log 2 (famDen P) + 1) (digitLen w (famDen P))
      (digitLen w (P ⟨i, hi⟩ ⟨jv, hj⟩).den) ≤ L * (3 * L + 6) + 2 := by
    unfold NatDivMod.alloc
    have := Nat.mul_le_mul zd'' (show digitLen w (famDen P) +
      2 * digitLen w (P ⟨i, hi⟩ ⟨jv, hj⟩).den + 6 ≤ 3 * L + 6 by omega)
    omega
  have hdT : NatDivMod.time (Nat.log 2 (famDen P) + 1) (digitLen w (famDen P))
      (digitLen w (P ⟨i, hi⟩ ⟨jv, hj⟩).den) ≤ L * (140 * L + 160) + 40 := by
    unfold NatDivMod.time
    have := Nat.mul_le_mul zd'' (show 70 * (digitLen w (famDen P) +
      digitLen w (P ⟨i, hi⟩ ⟨jv, hj⟩).den) + 160 ≤ 140 * L + 160 by omega)
    omega
  have hiA : IntOfNat.alloc (digitLen w q) ≤ L + 2 := by unfold IntOfNat.alloc; omega
  have hiT : IntOfNat.time (digitLen w q) ≤ 7 * L + 18 := by unfold IntOfNat.time; omega
  have hqi : (q : ℤ).natAbs = q := Int.natAbs_natCast q
  have hmA : IntMul.alloc (digitLen w (q : ℤ).natAbs) (digitLen w z.natAbs) ≤ 2 * L + 2 := by
    unfold IntMul.alloc; rw [hqi]; omega
  have hmT : IntMul.time (digitLen w (q : ℤ).natAbs) (digitLen w z.natAbs) ≤
      13 * L * L + 34 * L + 44 := by
    unfold IntMul.time
    rw [hqi]
    have := Nat.mul_le_mul zq zz
    have : 13 * digitLen w q * digitLen w z.natAbs ≤ 13 * L * L := by
      rw [Nat.mul_assoc, Nat.mul_assoc]; exact Nat.mul_le_mul_left _ this
    omega
  have hcA : cellAlloc L = L * (3 * L + 6) + 2 + (L + 2) + (2 * L + 2) := rfl
  have htime : NatDivMod.time (Nat.log 2 (famDen P) + 1) (digitLen w (famDen P))
      (digitLen w (P ⟨i, hi⟩ ⟨jv, hj⟩).den) + IntOfNat.time (digitLen w q) +
      IntMul.time (digitLen w (q : ℤ).natAbs) (digitLen w z.natAbs) + 30 ≤ cellTime L := by
    unfold cellTime; omega
  have hnext : (i * n + (jv + 1)) * cellAlloc L ≤ m * n * cellAlloc L :=
    Nat.mul_le_mul_right _ (by
      have := Nat.mul_le_mul_right n (show i + 1 ≤ m by omega)
      rw [Nat.succ_mul] at this; omega)
  have hstepA : (i * n + (jv + 1)) * cellAlloc L = (i * n + jv) * cellAlloc L + cellAlloc L := by
    ring
  have hrd₁ : y.mem (V + 1 + jv) = Q := by rw [hyM _ (by omega), hQ]
  have hrd₂ : y.mem Q = Nm := by rw [hyM _ (by omega), hNm]
  have hrd₃ : y.mem (Q + 1) = D := by rw [hyM _ hQf, hD]
  have hf₁ : Fits w (V + 1 + jv) := hfit.of_le (by omega)
  have hf₂ : Fits w (Q + 1) := hfit.of_le (by omega)
  have hf₃ : Fits w (i * (n + m)) := hfit.of_le (by omega)
  have hf₄ : Fits w (i * (n + m) + jv) := hfit.of_le (by omega)
  have hf₅ : Fits w (f + 7 + (i * (n + m) + jv)) := hfit.of_le (by omega)
  have hf₆ : Fits w (jv + 1) := hfit.of_le (by omega)
  have hd' : NatAt w y.mem pD (famDen P) Fy := (hd.mono_mem hyM).mono (by omega)
  have hden' : NatAt w y.mem D (P ⟨i, hi⟩ ⟨jv, hj⟩).den Fy := (hden.mono_mem hyM).mono (by omega)
  have hnum' : IntAt w y.mem Nm z Fy := (hnum.mono_mem hyM).mono (by omega)
  unfold cellBody
  wram_exec [hyvp, hyone, hjv, hrd₁, hrd₂, hrd₃, hypd, hybeta, hyhalf, hFy]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
  wram_call (NatDivMod.exec hw (y₁.comap (natBank (k := 27) (n := 63) (by norm_num)))
    (A := famDen P) (B := (P ⟨i, hi⟩ ⟨jv, hj⟩).den) (f := Fy)
    (by show y₁.regs dBeta = radix w; subst hy₁; wram_simp [hybeta])
    (by show y₁.regs dHalf = w / 2; subst hy₁; wram_simp [hyhalf])
    (by show y₁.regs dFrontier = Fy; subst hy₁; wram_simp [hFy])
    (by show Holds w y₁.mem (y₁.regs dPa) _; rw [em₁]; subst hy₁; wram_simp [hypd]; exact hd'.1)
    (by show blockEnd w (y₁.regs dPa) _ ≤ Fy; subst hy₁; wram_simp [hypd]; exact hd'.2)
    (by show Holds w y₁.mem (y₁.regs dPb) _; rw [em₁]; subst hy₁; wram_simp; exact hden'.1)
    (by show blockEnd w (y₁.regs dPb) _ ≤ Fy; subst hy₁; wram_simp; exact hden'.2)
    hdenpos (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₂ ⟨⟨hr₂, -, hbr₂, hq₂, hbq₂, hF₂, hm₂, -, -, -, -⟩, hout₂⟩
  obtain ⟨Rq, hRq⟩ : ∃ p, y₂.regs dResq = p := ⟨_, rfl⟩
  obtain ⟨F₂, hF₂e⟩ : ∃ F, y₂.regs dFrontier = F := ⟨_, rfl⟩
  replace hq₂ : NatAt w y₂.mem Rq q F₂ := ⟨hRq ▸ hq₂, hRq ▸ hF₂e ▸ hbq₂⟩
  replace hF₂ : F₂ ≤ Fy + NatDivMod.alloc (Nat.log 2 (famDen P) + 1) (digitLen w (famDen P))
      (digitLen w (P ⟨i, hi⟩ ⟨jv, hj⟩).den) := hF₂e ▸ hF₂
  have hFyF₂ : Fy ≤ F₂ := by
    have h1 : Fy ≤ y₂.regs dResr := hr₂
    have h2 : blockEnd w (y₂.regs dResr) (famDen P % (P ⟨i, hi⟩ ⟨jv, hj⟩).den) ≤
        y₂.regs dResq := hbr₂
    unfold blockEnd at h2
    rw [hRq] at h2
    have h3 := hq₂.lt
    omega
  have g₂ : ∀ q' : Fin 63, 36 ≤ q'.val → y₂.regs q' = y₁.regs q' := fun q' hq' =>
    hout₂ q' (natBank_ne _ (le_trans (by norm_num) hq'))
  have hm₂' : ∀ a < Fy, y₂.mem a = y.mem a := fun a ha => by rw [hm₂ a ha, em₁]
  have k₂ : y₂.regs beta = radix w ∧ y₂.regs np = Nm := by
    refine ⟨?_, ?_⟩ <;> (rw [g₂ _ (by decide)]; subst hy₁; wram_simp [hybeta])
  obtain ⟨k₂beta, k₂np⟩ := k₂
  wram_exec [hRq, hF₂e, k₂beta]
  refine WP.name fun y₃ hy₃ => ?_
  have em₃ : y₃.mem = y₂.mem := by subst hy₃; rfl
  wram_call (IntOfNat.exec hw (y₃.comap (natBank (k := 17) (n := 63) (by norm_num)))
    (A := q) (f := F₂)
    (by show y₃.regs iBeta = radix w; subst hy₃; wram_simp [k₂beta])
    (by show y₃.regs iFrontier = F₂; subst hy₃; wram_simp)
    (by show NatAt w y₃.mem (y₃.regs iPa) q F₂; rw [em₃]; subst hy₃; wram_simp; exact hq₂)
    (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₄ ⟨⟨hres₄, hint₄, hF₄, hm₄, -, -⟩, hout₄⟩
  obtain ⟨F₄, hF₄e⟩ : ∃ F, y₄.regs iFrontier = F := ⟨_, rfl⟩
  replace hres₄ : y₄.regs iRes = F₂ := hres₄
  replace hint₄ : IntAt w y₄.mem F₂ (q : ℤ) F₄ := hF₄e ▸ hint₄
  replace hF₄ : F₄ ≤ F₂ + IntOfNat.alloc (digitLen w q) := hF₄e ▸ hF₄
  have hF₂F₄ : F₂ ≤ F₄ := by have := hint₄.lt; omega
  have g₄ : ∀ q' : Fin 63, 36 ≤ q'.val → y₄.regs q' = y₃.regs q' := fun q' hq' =>
    hout₄ q' (natBank_ne _ (le_trans (by norm_num) hq'))
  have hm₄' : ∀ a < F₂, y₄.mem a = y₂.mem a := fun a ha => by rw [hm₄ a ha, em₃]
  have k₄ : y₄.regs beta = radix w ∧ y₄.regs np = Nm := by
    refine ⟨?_, ?_⟩ <;> (rw [g₄ _ (by decide)]; subst hy₃; wram_simp [k₂beta, k₂np])
  obtain ⟨k₄beta, k₄np⟩ := k₄
  have hnum₄ : IntAt w y₄.mem Nm z F₄ :=
    (hnum'.mono_mem fun a ha => by rw [hm₄' a (by omega), hm₂' a ha]).mono (by omega)
  wram_exec [hres₄, hF₄e, k₄beta, k₄np]
  refine WP.name fun y₅ hy₅ => ?_
  have em₅ : y₅.mem = y₄.mem := by subst hy₅; rfl
  wram_call (IntMul.exec hw (y₅.comap (natBank (k := 36) (n := 63) (by norm_num)))
    (z₁ := (q : ℤ)) (z₂ := z) (f := F₄)
    (by show y₅.regs mBeta = radix w; subst hy₅; wram_simp [k₄beta])
    (by show y₅.regs mFrontier = F₄; subst hy₅; wram_simp)
    (by show IntAt w y₅.mem (y₅.regs mPa) _ F₄; rw [em₅]; subst hy₅; wram_simp; exact hint₄)
    (by show IntAt w y₅.mem (y₅.regs mPb) _ F₄; rw [em₅]; subst hy₅; wram_simp [k₄np]
        exact hnum₄)
    (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₆ ⟨⟨hres₆, hint₆, hF₆, hm₆, -, -, -⟩, hout₆⟩
  obtain ⟨F₆, hF₆e⟩ : ∃ F, y₆.regs mFrontier = F := ⟨_, rfl⟩
  replace hres₆ : y₆.regs mRes = F₄ := hres₆
  replace hint₆ : IntAt w y₆.mem F₄ ((q : ℤ) * z) F₆ := hF₆e ▸ hint₆
  replace hF₆ : F₆ ≤ F₄ + IntMul.alloc (digitLen w (q : ℤ).natAbs) (digitLen w z.natAbs) :=
    hF₆e ▸ hF₆
  have hF₄F₆ : F₄ ≤ F₆ := by have := hint₆.lt; omega
  have g₆ : ∀ q' : Fin 63, 36 ≤ q'.val → y₆.regs q' = y₅.regs q' := fun q' hq' =>
    hout₆ q' (natBank_ne _ (le_trans (by norm_num) hq'))
  have hm₆' : ∀ a < F₄, y₆.mem a = y₄.mem a := fun a ha => by rw [hm₆ a ha, em₅]
  have hthru : ∀ q' : Fin 63, 36 ≤ q'.val → q' ∉ loopRegs → y₆.regs q' = y.regs q' := by
    intro q' hq' hS
    have hS' := hS
    simp only [loopRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hS'
    obtain ⟨b₁, b₂, b₃, b₄, b₅, b₆, b₇, b₈, b₉, b₁₀, b₁₁, b₁₂, b₁₃⟩ := hS'
    obtain ⟨c₁, c₂, c₃, c₄, c₅, c₆, c₇, c₈, c₉, c₁₀, c₁₁, c₁₂⟩ := bank_ne hq'
    rw [g₆ q' hq']; subst hy₅; wram_simp
    rw [g₄ q' hq']; subst hy₃; wram_simp
    rw [g₂ q' hq']; subst hy₁; wram_simp
  have hthru' : ∀ q' : Fin 63, 36 ≤ q'.val → q' ≠ addr → q' ≠ qp → q' ≠ np → q' ≠ dp →
      q' ≠ qq → q' ≠ qi → q' ≠ frontier → y₆.regs q' = y.regs q' := by
    intro q' hq' b₁ b₂ b₃ b₄ b₅ b₆ b₇
    obtain ⟨c₁, c₂, c₃, c₄, c₅, c₆, c₇, c₈, c₉, c₁₀, c₁₁, c₁₂⟩ := bank_ne hq'
    rw [g₆ q' hq']; subst hy₅; wram_simp
    rw [g₄ q' hq']; subst hy₃; wram_simp
    rw [g₂ q' hq']; subst hy₁; wram_simp
  have k₆ : y₆.regs ii = i ∧ y₆.regs nc2 = n + m ∧ y₆.regs jj = jv ∧ y₆.regs tbase = f + 7 ∧
      y₆.regs one = 1 := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      rw [hthru' _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide)]
    exacts [hyi, hync2, hjv, hytb, hyone]
  obtain ⟨k₆ii, k₆nc2, k₆jj, k₆tb, k₆one⟩ := k₆
  have hmy₆ : ∀ a < Fy, y₆.mem a = y.mem a := fun a ha => by
    rw [hm₆' a (by omega), hm₄' a (by omega), hm₂' a ha]
  wram_exec [hres₆, hF₆e, k₆ii, k₆nc2, k₆jj, k₆tb, k₆one]
  have hcellF₀ : f + 7 + (i * (n + m) + jv) < f + 7 + m * (n + m) := by omega
  refine ⟨⟨fun q' hq' hS => ?_, by wram_simp [k₆ii], ?_, by wram_simp; omega, ?_,
    fun a ha => ?_, ?_, fun i' c' hc' hlex => ?_⟩, by wram_simp⟩
  · have hS' := hS
    simp only [loopRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hS'
    obtain ⟨b₁, b₂, b₃, b₄, b₅, b₆, b₇, b₈, b₉, b₁₀, b₁₁, b₁₂, b₁₃⟩ := hS'
    wram_simp
    rw [hthru q' hq' hS]
    exact hfz q' hq' hS
  · wram_simp
    rw [hthru' vp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), hyvp, hV]
  · wram_simp
    rw [min_eq_left (by omega : jv + 1 ≤ n)]
    omega
  · wram_simp
    rw [hmy₆ a (by omega), hyM a ha]
  · wram_simp
    exact hysh.of_eq fun a ha => by rw [Function.update_of_ne (by omega), hmy₆ a (by omega)]
  · wram_simp
    by_cases hcur : i' = i ∧ c' = jv
    · obtain ⟨rfl, rfl⟩ := hcur
      refine ⟨fun hi' hc'' => ?_, fun hn => absurd hn (by omega)⟩
      have hab : IntAbove w y₆.mem F₄ (famRows P ⟨i', hi'⟩ ⟨c', hc''⟩) (f + 7 + m * (n + m)) F₆ :=
        ⟨by omega, by rw [hval]; exact hint₆⟩
      rw [show f + 5 + 2 + (i' * (n + m) + c') = f + 7 + (i' * (n + m) + c') by omega,
        Function.update_self]
      exact hab.update_of_lt hcellF₀
    · have hlex' : i' < i ∨ i' = i ∧ c' < jv := by omega
      have hor : i ≠ i' ∨ jv ≠ c' := by
        by_cases h : i = i'
        · exact Or.inr fun h' => hcur ⟨h.symm, h'.symm⟩
        · exact Or.inl h
      have hne : f + 7 + (i * (n + m) + jv) ≠ f + 5 + 2 + (i' * (n + m) + c') := by
        have := rowMajor_ne (l := n + m) (i := i) (i' := i') (j := jv) (j' := c')
          (by omega) hc' hor
        omega
      have hlt : i' * (n + m) + c' < m * (n + m) := by
        rcases hlex' with h | ⟨rfl, h⟩
        · exact rowMajor_lt (by omega) hc'
        · exact rowMajor_lt hi hc'
      exact ((hdone i' c' hc' hlex').of_mem (by omega) (by omega) hmy₆).of_write hne hcellF₀

private theorem id_step {w : ℕ} {m n f pP i CA : ℕ} {P : Fin m → Vec n} {M₀ : ℕ → ℕ}
    {x₀ : Data 63} (hi : i < m) (hx₀one : x₀.regs one = 1) (hx₀nc2 : x₀.regs nc2 = n + m)
    (hx₀nn : x₀.regs nn = n) (hx₀tb : x₀.regs tbase = f + 7) (hx₀p0 : x₀.regs p0 = f)
    (hx₀p1 : x₀.regs p1 = f + 2) (hfit : Fits w (f + 7 + m * (n + m))) (y : Data 63)
    (hy : RowInv w m n f (f + 7 + m * (n + m)) CA pP i P M₀ x₀ (n + y.regs ll) y)
    (hl : y.regs ll < m) :
    ∃ z, ExecWithin w idBody y z 10 ∧
      RowInv w m n f (f + 7 + m * (n + m)) CA pP i P M₀ x₀ (n + (y.regs ll + 1)) z ∧
      z.regs ll = y.regs ll + 1 := by
  obtain ⟨hfz, hyi, hyvp, hF₀y, hyF, hyM, hysh, hdone⟩ := hy
  obtain ⟨lv, hlv⟩ : ∃ v, y.regs ll = v := ⟨_, rfl⟩
  rw [hlv] at hl hyF hdone ⊢
  have hfr : ∀ q : Fin 63, q ∉ loopRegs → 36 ≤ q.val → y.regs q = x₀.regs q :=
    fun q hq hq' => hfz q hq' hq
  have hyone : y.regs one = 1 := (hfr one (by decide) (by decide)).trans hx₀one
  have hync2 : y.regs nc2 = n + m := (hfr nc2 (by decide) (by decide)).trans hx₀nc2
  have hynn : y.regs nn = n := (hfr nn (by decide) (by decide)).trans hx₀nn
  have hytb : y.regs tbase = f + 7 := (hfr tbase (by decide) (by decide)).trans hx₀tb
  have hyp0 : y.regs p0 = f := (hfr p0 (by decide) (by decide)).trans hx₀p0
  have hyp1 : y.regs p1 = f + 2 := (hfr p1 (by decide) (by decide)).trans hx₀p1
  have hidx : i * (n + m) + (n + lv) < m * (n + m) := rowMajor_lt hi (by omega)
  have hf₁ : Fits w (i * (n + m)) := hfit.of_le (by omega)
  have hf₂ : Fits w (i * (n + m) + n) := hfit.of_le (by omega)
  have hf₃ : Fits w (i * (n + m) + n + lv) := hfit.of_le (by omega)
  have hf₄ : Fits w (f + 7 + (i * (n + m) + n + lv)) := hfit.of_le (by omega)
  have hf₅ : Fits w (lv + 1) := hfit.of_le (by omega)
  have hcellF₀ : f + 7 + (i * (n + m) + n + lv) < f + 7 + m * (n + m) := by omega
  have hmin : min (n + lv) n = min (n + (lv + 1)) n := by omega
  have hfinish : ∀ V : ℕ, V = (if i = lv then f + 2 else f) → ∀ y₁ : Data 63,
      (∀ q : Fin 63, q ≠ v → y₁.regs q = y.regs q) → y₁.mem = y.mem → y₁.regs v = V →
      ∃ z, ExecWithin w idStore y₁ z 6 ∧
        RowInv w m n f (f + 7 + m * (n + m)) CA pP i P M₀ x₀ (n + (lv + 1)) z ∧
        z.regs ll = lv + 1 := by
    intro V hV y₁ hr hm hv
    have e : y₁.regs ii = i ∧ y₁.regs nc2 = n + m ∧ y₁.regs nn = n ∧ y₁.regs ll = lv ∧
        y₁.regs tbase = f + 7 ∧ y₁.regs one = 1 := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [hr _ (by decide)]
      exacts [hyi, hync2, hynn, hlv, hytb, hyone]
    obtain ⟨e₁, e₂, e₃, e₄, e₅, e₆⟩ := e
    refine WP.exists_execWithin ?_
    unfold idStore
    wram_exec [e₁, e₂, e₃, e₄, e₅, e₆, hv]
    refine ⟨⟨fun q hq hS => ?_, by wram_simp [e₁], ?_, by wram_simp; rw [hr _ (by decide)]; exact hF₀y,
      by wram_simp; rw [hr _ (by decide), ← hmin]; exact hyF, fun a ha => ?_, ?_,
      fun i' c' hc' hlex => ?_⟩, by wram_simp⟩
    · have hS' := hS
      simp only [loopRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hS'
      obtain ⟨b₁, b₂, b₃, b₄, b₅, b₆, b₇, b₈, b₉, b₁₀, b₁₁, b₁₂, b₁₃⟩ := hS'
      wram_simp
      rw [hr q b₁₀]
      exact hfz q hq hS
    · wram_simp; rw [hr _ (by decide)]; exact hyvp
    · wram_simp; rw [hm]; exact hyM a ha
    · wram_simp; rw [hm]
      exact hysh.of_eq fun a ha => Function.update_of_ne (by omega) _ _
    · wram_simp
      rw [hm]
      by_cases hcur : i' = i ∧ c' = n + lv
      · obtain ⟨rfl, rfl⟩ := hcur
        refine ⟨fun hi' hc'' => absurd hc'' (by omega), fun _ => ?_⟩
        rw [show f + 5 + 2 + (i' * (n + m) + (n + lv)) = f + 7 + (i' * (n + m) + n + lv) by omega,
          Function.update_self, hV, show n + lv - n = lv by omega]
      · have hlex' : i' < i ∨ i' = i ∧ c' < n + lv := by omega
        have hor : i ≠ i' ∨ n + lv ≠ c' := by
          by_cases h : i = i'
          · exact Or.inr fun h' => hcur ⟨h.symm, h'.symm⟩
          · exact Or.inl h
        have hne : f + 7 + (i * (n + m) + n + lv) ≠ f + 5 + 2 + (i' * (n + m) + c') := by
          have := rowMajor_ne (l := n + m) (i := i) (i' := i') (j := n + lv) (j' := c')
            (by omega) hc' hor
          omega
        rw [hr frontier (by decide)]
        exact (hdone i' c' hc' hlex').of_write hne hcellF₀
  unfold idBody
  by_cases hil : lv = i
  · wram_exec [hlv, hyi, hil, hyp1]
    refine WP.name fun y₁ hy₁ => ?_
    wram_call (hfinish (f + 2) (by rw [ite_eq_left hil.symm]) y₁
      (fun q hq => by subst hy₁; wram_simp) (by subst hy₁; rfl) (by subst hy₁; wram_simp))
      with z ⟨hzI, hzl⟩
    exact ⟨by omega, hzI, hzl⟩
  · wram_exec [hlv, hyi, hil, hyp0]
    refine WP.name fun y₁ hy₁ => ?_
    wram_call (hfinish f (by rw [ite_eq_right (fun h => hil h.symm)]) y₁
      (fun q hq => by subst hy₁; wram_simp) (by subst hy₁; rfl) (by subst hy₁; wram_simp))
      with z ⟨hzI, hzl⟩
    exact ⟨by omega, hzI, hzl⟩

/-- The invariant of the loop over the rows. -/
def RowsInv (w m n f F₀ CA : ℕ) (P : Fin m → Vec n) (M₀ : ℕ → ℕ) (x₀ : Data 63) (i : ℕ)
    (y : Data 63) : Prop :=
  (∀ q : Fin 63, 36 ≤ q.val → q ∉ loopRegs → y.regs q = x₀.regs q) ∧ F₀ ≤ y.regs frontier ∧
    y.regs frontier ≤ F₀ + i * n * CA ∧ (∀ a < f, y.mem a = M₀ a) ∧ Shared w m n f y.mem ∧
    ∀ i' < i, ∀ c' < n + m, CellDone w m n (f + 5) F₀ f P y.mem (y.regs frontier) i' c'

private theorem row_step {w : ℕ} (hw : 2 ≤ w) {m n b f pP pD : ℕ} {P : Fin m → Vec n}
    {M₀ : ℕ → ℕ} {x₀ : Data 63} (hb : ∀ a c, (P a c).num.natAbs ≤ 2 ^ b ∧ (P a c).den ≤ 2 ^ b)
    (hP : VecListAt w M₀ pP P f) (hd : NatAt w M₀ pD (famDen P) f)
    (hx₀pv : x₀.regs pv = pP) (hx₀pd : x₀.regs pd = pD) (hx₀one : x₀.regs one = 1)
    (hx₀two : x₀.regs two = 2) (hx₀beta : x₀.regs beta = radix w)
    (hx₀half : x₀.regs half = w / 2) (hx₀nc2 : x₀.regs nc2 = n + m) (hx₀nn : x₀.regs nn = n)
    (hx₀mm : x₀.regs mm = m) (hx₀tb : x₀.regs tbase = f + 7) (hx₀p0 : x₀.regs p0 = f)
    (hx₀p1 : x₀.regs p1 = f + 2)
    (hfit : Fits w (f + 7 + m * (n + m) + m * n * cellAlloc (sizeL m n b))) (y : Data 63)
    (hy : RowsInv w m n f (f + 7 + m * (n + m)) (cellAlloc (sizeL m n b)) P M₀ x₀ (y.regs ii) y)
    (hi : y.regs ii < m) :
    ∃ z, ExecWithin w rowBody y z (n * (cellTime (sizeL m n b) + 2) + m * 12 + 12) ∧
      RowsInv w m n f (f + 7 + m * (n + m)) (cellAlloc (sizeL m n b)) P M₀ x₀ (y.regs ii + 1) z ∧
      z.regs ii = y.regs ii + 1 := by
  obtain ⟨hfz, hF₀y, hyF, hyM, hysh, hdone⟩ := hy
  obtain ⟨iv, hiv⟩ : ∃ v, y.regs ii = v := ⟨_, rfl⟩
  rw [hiv] at hi hyF hdone ⊢
  have hfr : ∀ q : Fin 63, q ∉ loopRegs → 36 ≤ q.val → y.regs q = x₀.regs q :=
    fun q hq hq' => hfz q hq' hq
  have hypv : y.regs pv = pP := (hfr pv (by decide) (by decide)).trans hx₀pv
  have hytwo : y.regs two = 2 := (hfr two (by decide) (by decide)).trans hx₀two
  have hyone : y.regs one = 1 := (hfr one (by decide) (by decide)).trans hx₀one
  have hP' := hP
  obtain ⟨hPsz, -, -, -⟩ := hP'
  have hrd : y.mem (pP + 2 + iv) = M₀ (pP + 2 + iv) := hyM _ (by omega)
  have h₁ : Fits w (pP + 2) := hfit.of_le (by omega)
  have h₂ : Fits w (pP + 2 + iv) := hfit.of_le (by omega)
  have h₃ : Fits w (iv + 1) := hfit.of_le (by
    have : iv + 1 ≤ m := hi
    have : m ≤ m * (n + m) := Nat.le_mul_of_pos_right _ (by omega)
    omega)
  unfold rowBody
  wram_exec [hypv, hytwo, hiv, hrd]
  refine WP.name fun y₁ hy₁ => ?_
  have hfr₁ : ∀ q : Fin 63, q ∉ loopRegs → 36 ≤ q.val → y₁.regs q = x₀.regs q := by
    intro q hq hq'
    have hq'' := hq
    simp only [loopRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hq''
    obtain ⟨b₁, b₂, b₃, b₄, b₅, b₆, b₇, b₈, b₉, b₁₀, b₁₁, b₁₂, b₁₃⟩ := hq''
    subst hy₁; wram_simp; exact hfr q hq hq'
  have hI : RowInv w m n f (f + 7 + m * (n + m)) (cellAlloc (sizeL m n b)) pP iv P M₀ x₀
      (y₁.regs jj) y₁ := by
    have hjj : y₁.regs jj = 0 := by subst hy₁; wram_simp
    rw [hjj]
    refine ⟨fun q hq hS => hfr₁ q hS hq, by subst hy₁; wram_simp [hiv], by subst hy₁; wram_simp,
      by subst hy₁; wram_simp; exact hF₀y, by subst hy₁; wram_simp; simpa using hyF,
      fun a ha => by subst hy₁; wram_simp; exact hyM a ha, by subst hy₁; wram_simp; exact hysh,
      fun i' c' hc' hlex => ?_⟩
    rcases hlex with h | ⟨-, h⟩
    · subst hy₁; wram_simp; exact hdone i' h c' hc'
    · omega
  have e₁ : y₁.regs jj = 0 ∧ y₁.regs nn = n := by
    refine ⟨by subst hy₁; wram_simp, ?_⟩
    rw [hfr₁ nn (by decide) (by decide)]; exact hx₀nn
  obtain ⟨e₁₁, e₁₂⟩ := e₁
  obtain ⟨z, hz, hzI, -⟩ := ExecWithin.loop_count (index := jj) (limit := nn) (N := n)
    (T := cellTime (sizeL m n b)) (body := cellBody)
    (fun j y => RowInv w m n f (f + 7 + m * (n + m)) (cellAlloc (sizeL m n b)) pP iv P M₀ x₀ j y)
    (fun y hy => (hy.1 nn (by decide) (by decide)).trans hx₀nn)
    (fun y hy hj => cell_step hw hi hb hP hd hx₀pd hx₀one hx₀beta hx₀half hx₀nc2 hx₀tb hfit y hy hj)
    (by omega) hI
  rw [e₁₁, Nat.sub_zero] at hz
  refine WP.of_execWithin hz ?_
  wram_exec
  refine WP.name fun z₁ hz₁ => ?_
  have hI₂ : RowInv w m n f (f + 7 + m * (n + m)) (cellAlloc (sizeL m n b)) pP iv P M₀ x₀
      (n + z₁.regs ll) z₁ := by
    have hll : z₁.regs ll = 0 := by subst hz₁; wram_simp
    rw [hll, Nat.add_zero]
    obtain ⟨hzfz, hzi, hzvp, hzF₀, hzF, hzM, hzsh, hzdone⟩ := hzI
    refine ⟨fun q hq hS => ?_, by subst hz₁; wram_simp [hzi], by subst hz₁; wram_simp [hzvp],
      by subst hz₁; wram_simp; exact hzF₀, by subst hz₁; wram_simp; exact hzF,
      fun a ha => by subst hz₁; wram_simp; exact hzM a ha, by subst hz₁; wram_simp; exact hzsh,
      fun i' c' hc' hlex => by subst hz₁; wram_simp; exact hzdone i' c' hc' hlex⟩
    have hS' := hS
    simp only [loopRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hS'
    obtain ⟨b₁, b₂, b₃, b₄, b₅, b₆, b₇, b₈, b₉, b₁₀, b₁₁, b₁₂, b₁₃⟩ := hS'
    subst hz₁; wram_simp; exact hzfz q hq hS
  have hz₁ll : z₁.regs ll = 0 := by subst hz₁; wram_simp
  have hz₁mm : z₁.regs mm = m := by
    rw [hI₂.1 mm (by decide) (by decide)]; exact hx₀mm
  obtain ⟨z₂, hz₂, hz₂I, -⟩ := ExecWithin.loop_count (index := ll) (limit := mm) (N := m)
    (T := 10) (body := idBody)
    (fun l y => RowInv w m n f (f + 7 + m * (n + m)) (cellAlloc (sizeL m n b)) pP iv P M₀ x₀
      (n + l) y)
    (fun y hy => (hy.1 mm (by decide) (by decide)).trans hx₀mm)
    (fun y hy hl => id_step hi hx₀one hx₀nc2 hx₀nn hx₀tb hx₀p0 hx₀p1 (hfit.of_le (by omega)) y hy hl)
    (by omega) hI₂
  rw [hz₁ll, Nat.sub_zero] at hz₂
  refine WP.of_execWithin hz₂ ?_
  obtain ⟨hzfz, hzi, -, hzF₀, hzF, hzM, hzsh, hzdone⟩ := hz₂I
  have hzone : z₂.regs one = 1 := by rw [hzfz one (by decide) (by decide)]; exact hx₀one
  wram_exec [hzi, hzone]
  refine ⟨⟨fun q hq hS => ?_, by wram_simp; exact hzF₀, ?_,
    fun a ha => by wram_simp; exact hzM a ha, by wram_simp; exact hzsh,
    fun i' hi' c' hc' => ?_⟩, by wram_simp⟩
  · have hS' := hS
    simp only [loopRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hS'
    obtain ⟨b₁, b₂, b₃, b₄, b₅, b₆, b₇, b₈, b₉, b₁₀, b₁₁, b₁₂, b₁₃⟩ := hS'
    wram_simp; exact hzfz q hq hS
  · wram_simp
    rw [min_eq_right (by omega)] at hzF
    rw [show (iv + 1) * n * cellAlloc (sizeL m n b) = (iv * n + n) * cellAlloc (sizeL m n b) by
      ring]
    exact hzF
  · wram_simp
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi' with h | rfl
    · exact hzdone i' c' hc' (Or.inl h)
    · exact hzdone i' c' hc' (Or.inr ⟨rfl, by omega⟩)

/-- The entries of `augmentId A` by the column index. -/
theorem augmentId_apply_lt {k m : ℕ} (A : Matrix (Fin k) (Fin m) ℤ) (i : Fin k) (c : Fin (m + k))
    (hc : (c : ℕ) < m) : augmentId A i c = A i ⟨c, hc⟩ :=
  augmentId_castAdd A i ⟨c, hc⟩

/-- The identity columns of `augmentId A` by the column index. -/
theorem augmentId_apply_ge {k m : ℕ} (A : Matrix (Fin k) (Fin m) ℤ) (i : Fin k) (c : Fin (m + k))
    (hc : m ≤ (c : ℕ)) :
    augmentId A i c = if (i : ℕ) = (c : ℕ) - m then 1 else 0 := by
  have hl : (c : ℕ) - m < k := by have := c.2; omega
  have heq : Fin.natAdd m ⟨(c : ℕ) - m, hl⟩ = c := Fin.ext (by simp; omega)
  calc augmentId A i c = augmentId A i (Fin.natAdd m ⟨(c : ℕ) - m, hl⟩) := by rw [heq]
    _ = _ := by
      rw [augmentId_natAdd, Matrix.one_apply]
      simp [Fin.ext_iff]

/-- **The augmented integer table on the word RAM.** For a list `P` of `m` vectors of length `n`
at `pv` (`VecListAt`) and the block of `famDen P` at `pd`, below the frontier `f`, with numerators
and denominators at most `2^b`, the program writes the table of `augmentId (famRows P)`
(`[famRows P | I]`, `m × (n + m)`) at `f + 5` (after the shared integers `0` and `1`), within
`time m n b` instructions and `alloc m n b` cells. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 63) {m n b f pD : ℕ} {P : Fin m → Vec n}
    (hb : ∀ a c, (P a c).num.natAbs ≤ 2 ^ b ∧ (P a c).den ≤ 2 ^ b)
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hP : VecListAt w x.mem (x.regs pv) P f) (hpd : x.regs pd = pD)
    (hd : NatAt w x.mem pD (famDen P) f) (hfit : Fits w (f + alloc m n b)) :
    ∃ y, ExecWithin w program x y (time m n b) ∧ y.regs res = f + 5 ∧
      IntMatTableAt w y.mem (f + 5) (augmentId (famRows P)) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc m n b ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs beta = radix w ∧ y.regs half = w / 2 ∧
      y.regs pv = x.regs pv ∧ y.regs pd = pD := by
  obtain ⟨pP, hpP⟩ : ∃ p, x.regs pv = p := ⟨_, rfl⟩
  rw [hpP] at hP ⊢
  have hP' := hP
  obtain ⟨hPsz, hPm, hPn, -⟩ := hP'
  unfold alloc at hfit ⊢
  unfold time
  have hk : m ≤ m * (n + m) := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · simp [h0]
    · exact Nat.le_mul_of_pos_right _ (by omega)
  have h1 : Fits w 1 := hfit.of_le (by omega)
  have h2 : Fits w 2 := hfit.of_le (by omega)
  have hfa : Fits w (pP + 1) := hfit.of_le (by omega)
  have hfnm : Fits w (n + m) := hfit.of_le (by omega)
  have hfs : ∀ t ≤ 7, Fits w (f + t) := fun t ht => hfit.of_le (by omega)
  have hf₁ := hfs 1 (by omega)
  have hf₂ := hfs 2 (by omega)
  have hf₃ : Fits w (f + 2 + 1) := hfit.of_le (by omega)
  have hf₄ : Fits w (f + 2 + 1 + 1) := hfit.of_le (by omega)
  have hf₅ : Fits w (f + 2 + 1 + 1 + 1) := hfit.of_le (by omega)
  have hf₆ : Fits w (f + 2 + 1 + 1 + 1 + 1) := hfit.of_le (by omega)
  have hf₇ : Fits w (f + 2 + 1 + 1 + 1 + 2) := hfit.of_le (by omega)
  have hf₈ : Fits w (m * (n + m)) := hfit.of_le (by omega)
  have hf₉ : Fits w (f + 2 + 1 + 1 + 1 + 2 + m * (n + m)) := hfit.of_le (by omega)
  unfold program
  wram_exec [hpP, hPm, hPn, hf]
  refine WP.name fun x₀ hx₀ => ?_
  have hm₀ : ∀ a < f, x₀.mem a = x.mem a := fun a ha => by subst hx₀; wram_simp
  have e : x₀.regs pv = pP ∧ x₀.regs pd = pD ∧ x₀.regs one = 1 ∧ x₀.regs two = 2 ∧
      x₀.regs beta = radix w ∧ x₀.regs half = w / 2 ∧ x₀.regs nc2 = n + m ∧ x₀.regs nn = n ∧
      x₀.regs mm = m ∧ x₀.regs tbase = f + 7 ∧ x₀.regs p0 = f ∧ x₀.regs p1 = f + 2 ∧
      x₀.regs ii = 0 ∧ x₀.regs res = f + 5 ∧ x₀.regs frontier = f + 7 + m * (n + m) := by
    subst hx₀
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      wram_simp [hpP, hpd, hbeta, hhalf, hPm, hPn, hf]
  obtain ⟨e₁, e₂, e₃, e₄, e₅, e₆, e₇, e₈, e₉, e₁₀, e₁₁, e₁₂, e₁₃, e₁₄, e₁₅⟩ := e
  have hd1 : digitLen w 1 = 1 := by simp [digitLen, digitsOf_one hw]
  have hsh : Shared w m n f x₀.mem := by
    refine ⟨⟨?_, ⟨?_, fun i hi => ?_⟩, ?_⟩, ⟨?_, ⟨?_, fun i hi => ?_⟩, ?_⟩, ?_, ?_⟩
    · subst hx₀; wram_simp; simp
    · subst hx₀; wram_simp; simp
    · simp at hi
    · simp [blockEnd]
    · subst hx₀; wram_simp; simp
    · rw [Int.natAbs_one, hd1]; subst hx₀; wram_simp
    · rw [Int.natAbs_one, hd1] at hi
      obtain rfl : i = 0 := by omega
      rw [Int.natAbs_one, digitsOf_one hw]; subst hx₀; wram_simp; rfl
    · simp [blockEnd, hd1]
    · subst hx₀; wram_simp [hPm]
    · subst hx₀; wram_simp [hPm, hPn]
  have hP₀ : VecListAt w x₀.mem pP P f := hP.mono_mem hm₀
  have hd₀ : NatAt w x₀.mem pD (famDen P) f := hd.mono_mem hm₀
  have hI : RowsInv w m n f (f + 7 + m * (n + m)) (cellAlloc (sizeL m n b)) P x₀.mem x₀
      (x₀.regs ii) x₀ := by
    rw [e₁₃]
    exact ⟨fun _ _ _ => rfl, by rw [e₁₅], by rw [e₁₅]; omega, fun _ _ => rfl, hsh,
      fun i' hi' => absurd hi' (by omega)⟩
  obtain ⟨y, hy, hyI, -⟩ := ExecWithin.loop_count (index := ii) (limit := mm) (N := m)
    (T := n * (cellTime (sizeL m n b) + 2) + m * 12 + 12) (body := rowBody)
    (fun i y => RowsInv w m n f (f + 7 + m * (n + m)) (cellAlloc (sizeL m n b)) P x₀.mem x₀ i y)
    (fun y hy => (hy.1 mm (by decide) (by decide)).trans e₉)
    (fun y hy hi => row_step hw hb hP₀ hd₀ e₁ e₂ e₃ e₄ e₅ e₆ e₇ e₈ e₉ e₁₀ e₁₁ e₁₂
      (hfit.of_le (by omega)) y hy hi) (by omega) hI
  rw [e₁₃, Nat.sub_zero] at hy
  refine WP.of_execWithin hy ?_
  obtain ⟨hyfz, hyF₀, hyF, hyM, hysh, hydone⟩ := hyI
  have k : y.regs res = f + 5 ∧ y.regs beta = radix w ∧ y.regs half = w / 2 ∧ y.regs pv = pP ∧
      y.regs pd = pD := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [hyfz _ (by decide) (by decide)]
    exacts [e₁₄, e₅, e₆, e₁, e₂]
  obtain ⟨k₁, k₂, k₃, k₄, k₅⟩ := k
  have ht : m * (n * (cellTime (sizeL m n b) + 2) + m * 12 + 12 + 2) =
      m * (n * (cellTime (sizeL m n b) + 2) + m * 12 + 14) := rfl
  refine ⟨by omega, k₁, ?_, by omega, by omega,
    fun a ha => by rw [hyM a ha, hm₀ a ha], k₂, k₃, k₄, k₅⟩
  refine intMatTableAt_iff.2 ⟨by omega, hysh.2.2.1, hysh.2.2.2, fun i c => ?_⟩
  have hdn := hydone i i.2 c c.2
  by_cases hc : (c : ℕ) < n
  · rw [augmentId_apply_lt _ i c hc]
    exact (hdn.1 i.2 hc).2
  · rw [not_lt] at hc
    rw [augmentId_apply_ge _ i c hc, hdn.2 hc]
    split_ifs
    · exact hysh.2.1.mono (by omega)
    · exact hysh.1.mono (by omega)

/-- `HNFAug.exec` on renamed registers. -/
theorem exec_rename {r w : ℕ} (g : Fin 63 → Fin r) (hg : g.Injective) (hw : 2 ≤ w) (x : Data r)
    {m n b f pD : ℕ} {P : Fin m → Vec n}
    (hb : ∀ a c, (P a c).num.natAbs ≤ 2 ^ b ∧ (P a c).den ≤ 2 ^ b)
    (hbeta : x.regs (g beta) = radix w) (hhalf : x.regs (g half) = w / 2)
    (hf : x.regs (g frontier) = f) (hP : VecListAt w x.mem (x.regs (g pv)) P f)
    (hpd : x.regs (g pd) = pD) (hd : NatAt w x.mem pD (famDen P) f)
    (hfit : Fits w (f + alloc m n b)) :
    ∃ y, ExecWithin w (program.rename g) x y (time m n b) ∧ y.regs (g res) = f + 5 ∧
      IntMatTableAt w y.mem (f + 5) (augmentId (famRows P)) (y.regs (g frontier)) ∧
      f ≤ y.regs (g frontier) ∧ y.regs (g frontier) ≤ f + alloc m n b ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs (g beta) = radix w ∧ y.regs (g half) = w / 2 ∧
      y.regs (g pv) = x.regs (g pv) ∧ y.regs (g pd) = pD ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hb hbeta hhalf hf hP hpd hd hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, hframe⟩

end HNFAug

end SingleExponentialLIP.WordRAM

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword Cslib.LinearAlgebra Algorithm
open scoped Matrix

/-! ### The rank and the basis vectors -/

namespace HNFOut

/-- The numerator of `RatMake`. -/
abbrev kPa : Fin 80 := 45
/-- The denominator of `RatMake`. -/
abbrev kPb : Fin 80 := 46
/-- The radix of `RatMake`. -/
abbrev kBeta : Fin 80 := 47
/-- The half width of `RatMake`. -/
abbrev kHalf : Fin 80 := 48
/-- The frontier of `RatMake`. -/
abbrev kFrontier : Fin 80 := 49
/-- The result of `RatMake`. -/
abbrev kRes : Fin 80 := 50
/-- Input: the address of the table of `H'` (preserved). -/
abbrev ph : Fin 80 := 57
/-- Input: the address of the block of the denominator `d` (preserved). -/
abbrev pd : Fin 80 := 58
/-- Input: the number `n` of leading columns (preserved). -/
abbrev nn : Fin 80 := 59
/-- The radix (preserved). -/
abbrev beta : Fin 80 := 60
/-- The half width (preserved). -/
abbrev half : Fin 80 := 61
/-- The frontier. -/
abbrev frontier : Fin 80 := 62
/-- Output: the address of the list of vectors. -/
abbrev res : Fin 80 := 63
/-- Output: the rank `r`. -/
abbrev cnt : Fin 80 := 64
/-- Constant one. -/
abbrev one : Fin 80 := 65
/-- Constant two. -/
abbrev two : Fin 80 := 66
/-- Constant zero. -/
abbrev zero : Fin 80 := 67
/-- The number `m` of rows. -/
abbrev mm : Fin 80 := 68
/-- The number of columns of the table. -/
abbrev nc2 : Fin 80 := 69
/-- The first pointer cell of the table. -/
abbrev hbase : Fin 80 := 70
/-- The row counter. -/
abbrev ii : Fin 80 := 71
/-- The column counter. -/
abbrev jj : Fin 80 := 72
/-- `1` if a nonzero entry was found. -/
abbrev fnd : Fin 80 := 73
/-- The pointer to an entry, then its digit count. -/
abbrev e : Fin 80 := 74
/-- Scratch. -/
abbrev tmp : Fin 80 := 75
/-- Address scratch. -/
abbrev addr : Fin 80 := 76
/-- The address of the current output vector. -/
abbrev vb : Fin 80 := 77
/-- The pointer to the entry of `H'`. -/
abbrev pz : Fin 80 := 78
/-- The address of the new rational. -/
abbrev v : Fin 80 := 79

/-- One column of the scan of row `i`: a nonzero digit count sets `fnd` and ends the scan. -/
def scanBody : Code .standard 80 := ram[
  tmp ← ii * nc2; tmp ← tmp + jj; tmp ← hbase + tmp; e ← *tmp; e ← e + one; e ← *e;
  if e = zero then [ jj ← jj + one ] else [ fnd ← one; jj ← nn ] ]

/-- The scan of the leading `n` columns of row `i`. -/
def scanLoop : Code .standard 80 := .loop (.lt jj nn) scanBody

/-- Row `i` of the count. -/
def cntBody : Code .standard 80 := ram[
  jj ← #0; fnd ← #0; ⟪scanLoop⟫; cnt ← cnt + fnd; ii ← ii + one ]

/-- The count of the rows with a nonzero leading part. -/
def cntLoop : Code .standard 80 := .loop (.lt ii mm) cntBody

/-- Entry `j` of output vector `i`: `H' i j / d` in lowest terms (`RatMake`). -/
def entryBody : Code .standard 80 := ram[
  tmp ← ii * nc2; tmp ← tmp + jj; tmp ← hbase + tmp; pz ← *tmp;
  kPa ← pz; kPb ← pd; kBeta ← beta; kHalf ← half; kFrontier ← frontier;
  ⟪RatMake.program.rename (natBank (by norm_num))⟫;
  v ← kRes; frontier ← kFrontier;
  addr ← vb + one; addr ← addr + jj; *addr ← v; jj ← jj + one ]

/-- The loop over the entries of a vector. -/
def entryLoop : Code .standard 80 := .loop (.lt jj nn) entryBody

/-- Output vector `i`: its header and pointer cells at the frontier, its pointer in the list, and
its entries. -/
def rowBody : Code .standard 80 := ram[
  vb ← frontier; *vb ← nn; tmp ← vb + one; frontier ← tmp + nn;
  addr ← res + two; addr ← addr + ii; *addr ← vb;
  jj ← #0; ⟪entryLoop⟫; ii ← ii + one ]

/-- The loop over the output vectors. -/
def rowsLoop : Code .standard 80 := .loop (.lt ii cnt) rowBody

/-- **The rank and the basis vectors**: the number `r` of rows of `H'` with a nonzero entry among
the first `n` columns, then the list of the vectors `(H' i j / d)_{j < n}` for `i < r`. -/
def program : Code .standard 80 := ram[
  one ← #1; two ← #2; zero ← #0; mm ← *ph; addr ← ph + one; nc2 ← *addr; hbase ← ph + two;
  cnt ← #0; ii ← #0; ⟪cntLoop⟫;
  res ← frontier; *res ← cnt; addr ← res + one; *addr ← nn; tmp ← res + two;
  frontier ← tmp + cnt;
  ii ← #0; ⟪rowsLoop⟫ ]

/-- Row `i` of `H'` has a nonzero entry among the first `n` columns. -/
def RowNZ {m n : ℕ} (H : Matrix (Fin m) (Fin (n + m)) ℤ) (i : Fin m) : Prop :=
  ∃ j : Fin n, H i (Fin.castAdd m j) ≠ 0

/-- Whether a row has a nonzero leading entry is decidable. -/
instance {m n : ℕ} (H : Matrix (Fin m) (Fin (n + m)) ℤ) : DecidablePred (RowNZ H) :=
  fun i => inferInstanceAs (Decidable (∃ j : Fin n, H i (Fin.castAdd m j) ≠ 0))

/-- The number of rows `i' < i` with a nonzero leading part. -/
def cntPrefix {m n : ℕ} (H : Matrix (Fin m) (Fin (n + m)) ℤ) (i : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin m)).filter fun i' : Fin m => i'.val < i ∧ RowNZ H i').card

/-- No rows before row `0`. -/
theorem cntPrefix_zero {m n : ℕ} (H : Matrix (Fin m) (Fin (n + m)) ℤ) : cntPrefix H 0 = 0 := by
  simp [cntPrefix]

/-- One more row. -/
theorem cntPrefix_succ {m n : ℕ} (H : Matrix (Fin m) (Fin (n + m)) ℤ) {i : ℕ} (hi : i < m) :
    cntPrefix H (i + 1) = cntPrefix H i + if RowNZ H ⟨i, hi⟩ then 1 else 0 := by
  unfold cntPrefix
  by_cases hP : RowNZ H ⟨i, hi⟩
  · rw [ite_eq_left hP]
    have hset : ((Finset.univ : Finset (Fin m)).filter fun i' : Fin m => i'.val < i + 1 ∧ RowNZ H i') =
        insert ⟨i, hi⟩ ((Finset.univ : Finset (Fin m)).filter
          fun i' : Fin m => i'.val < i ∧ RowNZ H i') := by
      ext i'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · rintro ⟨h1, h2⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp h1 with h | h
        · exact Or.inr ⟨h, h2⟩
        · exact Or.inl (Fin.ext h)
      · rintro (rfl | ⟨h1, h2⟩)
        · exact ⟨Nat.lt_succ_self _, hP⟩
        · exact ⟨by omega, h2⟩
    rw [hset, Finset.card_insert_of_notMem (by simp)]
  · rw [ite_eq_right hP, add_zero]
    apply congrArg Finset.card
    ext i'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp h1 with h | h
      · exact ⟨h, h2⟩
      · have hi' : i' = ⟨i, hi⟩ := Fin.ext h
        exact absurd (hi' ▸ h2) hP
    · rintro ⟨h1, h2⟩
      exact ⟨by omega, h2⟩

/-- All rows. -/
theorem cntPrefix_full {m n : ℕ} (H : Matrix (Fin m) (Fin (n + m)) ℤ) :
    cntPrefix H m = ((Finset.univ : Finset (Fin m)).filter (RowNZ H)).card := by
  unfold cntPrefix
  apply congrArg Finset.card
  ext i'
  simp

/-- The count is at most the number of rows. -/
theorem cntPrefix_le {m n : ℕ} (H : Matrix (Fin m) (Fin (n + m)) ℤ) (i : ℕ) :
    cntPrefix H i ≤ m := by
  unfold cntPrefix
  exact (Finset.card_filter_le _ _).trans (by simp)

/-- The registers written by the scan. -/
def scanRegs : List (Fin 80) := [jj, fnd, tmp, e]

/-- The invariant of the scan of row `i`. -/
def ScanInv {m n : ℕ} (H : Matrix (Fin m) (Fin (n + m)) ℤ) (i : Fin m) (x₀ y : Data 80) :
    Prop :=
  y.mem = x₀.mem ∧ (∀ q ∉ scanRegs, y.regs q = x₀.regs q) ∧ y.regs jj ≤ n ∧
    ((y.regs fnd = 0 ∧ ∀ j' : Fin n, (j' : ℕ) < y.regs jj → H i (Fin.castAdd m j') = 0) ∨
      (y.regs fnd = 1 ∧ y.regs jj = n ∧ RowNZ H i))

private theorem scan_step {w : ℕ} (hw : 2 ≤ w) {m n pH F : ℕ}
    {H : Matrix (Fin m) (Fin (n + m)) ℤ} (i : Fin m) {x₀ : Data 80}
    (hH : IntMatTableAt w x₀.mem pH H F) (hx₀ii : x₀.regs ii = i) (hx₀nc2 : x₀.regs nc2 = n + m)
    (hx₀hb : x₀.regs hbase = pH + 2) (hx₀nn : x₀.regs nn = n) (hx₀one : x₀.regs one = 1)
    (hx₀zero : x₀.regs zero = 0) (hfit : Fits w F) (y : Data 80) (hy : ScanInv H i x₀ y)
    (hc : (Cond.lt jj nn).Holds y) :
    ∃ z, ExecWithin w scanBody y z 12 ∧ ScanInv H i x₀ z ∧ n - z.regs jj < n - y.regs jj := by
  obtain ⟨hym, hfz, hyj, hcase⟩ := hy
  obtain ⟨jv, hjv⟩ : ∃ v, y.regs jj = v := ⟨_, rfl⟩
  have hynn : y.regs nn = n := (hfz nn (by decide)).trans hx₀nn
  have hyii : y.regs ii = i := (hfz ii (by decide)).trans hx₀ii
  have hync2 : y.regs nc2 = n + m := (hfz nc2 (by decide)).trans hx₀nc2
  have hyhb : y.regs hbase = pH + 2 := (hfz hbase (by decide)).trans hx₀hb
  have hyone : y.regs one = 1 := (hfz one (by decide)).trans hx₀one
  have hyzero : y.regs zero = 0 := (hfz zero (by decide)).trans hx₀zero
  rw [Cond.holds_lt, hjv, hynn] at hc
  rw [hjv] at hyj hcase
  have hpm : y.regs fnd = 0 ∧ ∀ j' : Fin n, (j' : ℕ) < jv → H i (Fin.castAdd m j') = 0 := by
    rcases hcase with h | h
    · exact h
    · omega
  obtain ⟨hHsz, -, -, hHcell⟩ := intMatTableAt_iff.1 hH
  have hidx : (i : ℕ) * (n + m) + jv < m * (n + m) := rowMajor_lt i.2 (by omega)
  have hint := hHcell i (Fin.castAdd m ⟨jv, hc⟩)
  simp only [Fin.val_castAdd] at hint
  obtain ⟨P, hP⟩ : ∃ P, x₀.mem (pH + 2 + ((i : ℕ) * (n + m) + jv)) = P := ⟨_, rfl⟩
  rw [hP] at hint
  have hP' : y.mem (pH + 2 + ((i : ℕ) * (n + m) + jv)) = P := by rw [hym, hP]
  have hlen : y.mem (P + 1) = digitLen w (H i (Fin.castAdd m ⟨jv, hc⟩)).natAbs := by
    rw [hym]; exact hint.2.1.1
  have hPF : P + 1 < F := by have := hint.2.2; unfold blockEnd at this; omega
  have h₁ : Fits w ((i : ℕ) * (n + m)) := hfit.of_le (by omega)
  have h₂ : Fits w ((i : ℕ) * (n + m) + jv) := hfit.of_le (by omega)
  have h₃ : Fits w (pH + 2 + ((i : ℕ) * (n + m) + jv)) := hfit.of_le (by omega)
  have h₄ : Fits w (P + 1) := hfit.of_le (by omega)
  have h₅ : Fits w (jv + 1) := hfit.of_le (by omega)
  unfold scanBody
  by_cases hz : H i (Fin.castAdd m ⟨jv, hc⟩) = 0
  · have hlen0 : y.mem (P + 1) = 0 := by rw [hlen, hz, Int.natAbs_zero, digitLen_zero]
    wram_exec [hyii, hync2, hjv, hyhb, hP', hlen0, hyone, hyzero]
    refine ⟨⟨by wram_simp [hym], fun q hq => ?_, by wram_simp; omega, Or.inl ⟨?_, fun j' hj' => ?_⟩⟩,
      by wram_simp; omega⟩
    · have hq' := hq
      simp only [scanRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hq'
      obtain ⟨b₁, b₂, b₃, b₄⟩ := hq'
      wram_simp
      exact hfz q hq
    · wram_simp [hpm.1]
    · rw [Data.set_regs, Function.update_self] at hj'
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj' with h | h
      · exact hpm.2 j' h
      · rw [show j' = ⟨jv, hc⟩ from Fin.ext h]; exact hz
  · have hpos : 0 < digitLen w (H i (Fin.castAdd m ⟨jv, hc⟩)).natAbs :=
      digitLen_pos hw (Int.natAbs_pos.mpr hz)
    obtain ⟨Lv, hLv⟩ : ∃ L, digitLen w (H i (Fin.castAdd m ⟨jv, hc⟩)).natAbs = L := ⟨_, rfl⟩
    rw [hLv] at hlen hpos
    wram_exec [hyii, hync2, hjv, hyhb, hP', hlen, hyone, hyzero, hynn]
    refine ⟨⟨by wram_simp [hym], fun q hq => ?_, by wram_simp [hynn]; omega,
      Or.inr ⟨by wram_simp, by wram_simp [hynn], ⟨⟨jv, hc⟩, hz⟩⟩⟩, by wram_simp [hynn]; omega⟩
    have hq' := hq
    simp only [scanRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hq'
    obtain ⟨b₁, b₂, b₃, b₄⟩ := hq'
    wram_simp
    exact hfz q hq

/-- The scan of row `i` leaves `1` in `fnd` exactly when the row has a nonzero leading entry. -/
theorem scan_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 80) {m n pH F : ℕ}
    {H : Matrix (Fin m) (Fin (n + m)) ℤ} (i : Fin m)
    (hH : IntMatTableAt w x.mem pH H F) (hii : x.regs ii = i) (hnc2 : x.regs nc2 = n + m)
    (hhb : x.regs hbase = pH + 2) (hnn : x.regs nn = n) (hone : x.regs one = 1)
    (hzero : x.regs zero = 0) (hjj : x.regs jj = 0) (hfnd : x.regs fnd = 0) (hfit : Fits w F) :
    ∃ y, ExecWithin w scanLoop x y (n * 14 + 2) ∧ y.mem = x.mem ∧
      (∀ q ∉ scanRegs, y.regs q = x.regs q) ∧ y.regs fnd = if RowNZ H i then 1 else 0 := by
  have hI : ScanInv H i x x :=
    ⟨rfl, fun _ _ => rfl, by omega, Or.inl ⟨hfnd, fun j' hj' => absurd hj' (by omega)⟩⟩
  obtain ⟨y, hy, hyI, hyc⟩ := ExecWithin.loop_invariant (cond := .lt jj nn) (body := scanBody)
    (ScanInv H i x) (fun y => n - y.regs jj)
    (fun y hy hcond => scan_step hw i hH hii hnc2 hhb hnn hone hzero hfit y hy hcond) hI
  obtain ⟨hym, hfz, hyj, hcase⟩ := hyI
  have hynn : y.regs nn = n := (hfz nn (by decide)).trans hnn
  rw [Cond.holds_lt, hynn] at hyc
  refine ⟨y, hy.mono (by rw [hjj]; omega), hym, hfz, ?_⟩
  rcases hcase with ⟨h₁, h₂⟩ | ⟨h₁, -, h₃⟩
  · rw [ite_eq_right fun ⟨j', hj'⟩ => hj' (h₂ j' (by omega)), h₁]
  · rw [ite_eq_left h₃, h₁]

/-- The registers written by the count. -/
def cntRegs : List (Fin 80) := [ii, jj, fnd, tmp, e, cnt]

/-- **The count** of the rows with a nonzero leading part: `cntPrefix H m` in `cnt`, memory
unchanged. -/
theorem count_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 80) {m n pH F : ℕ}
    {H : Matrix (Fin m) (Fin (n + m)) ℤ}
    (hH : IntMatTableAt w x.mem pH H F) (hnc2 : x.regs nc2 = n + m)
    (hhb : x.regs hbase = pH + 2) (hnn : x.regs nn = n) (hone : x.regs one = 1)
    (hzero : x.regs zero = 0) (hmm : x.regs mm = m) (hii : x.regs ii = 0) (hcnt : x.regs cnt = 0)
    (hfit : Fits w F) :
    ∃ y, ExecWithin w cntLoop x y (m * (n * 14 + 8) + 2) ∧ y.mem = x.mem ∧
      (∀ q ∉ cntRegs, y.regs q = x.regs q) ∧
      y.regs cnt = ((Finset.univ : Finset (Fin m)).filter (RowNZ H)).card := by
  have hm1 : m ≤ F := by
    obtain ⟨hHsz, -, -, -⟩ := intMatTableAt_iff.1 hH
    have : m ≤ m * (n + m) := by
      rcases Nat.eq_zero_or_pos m with h0 | h0
      · simp [h0]
      · exact Nat.le_mul_of_pos_right _ (by omega)
    omega
  obtain ⟨y, hy, hyI, -⟩ := ExecWithin.loop_count (w := w) (index := ii) (limit := mm) (N := m)
    (T := n * 14 + 6) (body := cntBody)
    (fun i y => y.mem = x.mem ∧ (∀ q ∉ cntRegs, y.regs q = x.regs q) ∧
      y.regs cnt = cntPrefix H i)
    (fun y hy => (hy.2.1 mm (by decide)).trans hmm)
    (fun y hy hi => by
      obtain ⟨hym, hfz, hyc⟩ := hy
      obtain ⟨iv, hiv⟩ : ∃ v, y.regs ii = v := ⟨_, rfl⟩
      rw [hiv] at hi hyc ⊢
      have hfr : ∀ q : Fin 80, q ∉ cntRegs → y.regs q = x.regs q := hfz
      have hyone : y.regs one = 1 := (hfr one (by decide)).trans hone
      have h₁ : Fits w (iv + 1) := hfit.of_le (by omega)
      unfold cntBody
      wram_exec
      refine WP.name fun y₁ hy₁ => ?_
      have e : y₁.regs ii = iv ∧ y₁.regs nc2 = n + m ∧ y₁.regs hbase = pH + 2 ∧
          y₁.regs nn = n ∧ y₁.regs one = 1 ∧ y₁.regs zero = 0 ∧ y₁.regs jj = 0 ∧
          y₁.regs fnd = 0 ∧ y₁.mem = x.mem := by
        subst hy₁
        refine ⟨by wram_simp [hiv], ?_, ?_, ?_, ?_, ?_, by wram_simp, by wram_simp, hym⟩ <;>
          (wram_simp; rw [hfr _ (by decide)])
        exacts [hnc2, hhb, hnn, hone, hzero]
      obtain ⟨e₁, e₂, e₃, e₄, e₅, e₆, e₇, e₈, e₉⟩ := e
      wram_call (scan_exec hw y₁ ⟨iv, hi⟩ (by rw [e₉]; exact hH) e₁ e₂ e₃ e₄ e₅ e₆ e₇ e₈ hfit)
        with y₂ ⟨hm₂, hr₂, hfnd₂⟩
      have k₂ : y₂.regs cnt = cntPrefix H iv ∧ y₂.regs ii = iv ∧ y₂.regs one = 1 := by
        refine ⟨?_, ?_, ?_⟩ <;> rw [hr₂ _ (by decide)]
        · subst hy₁; wram_simp [hyc]
        · exact e₁
        · exact e₅
      obtain ⟨k₂cnt, k₂ii, k₂one⟩ := k₂
      have h₂ : Fits w (cntPrefix H iv + if RowNZ H ⟨iv, hi⟩ then 1 else 0) :=
        hfit.of_le (by rw [← cntPrefix_succ H hi]; exact (cntPrefix_le H _).trans hm1)
      wram_exec [k₂cnt, hfnd₂, k₂ii, k₂one]
      refine ⟨⟨by wram_simp; rw [hm₂, e₉], fun q hq => ?_, ?_⟩, by wram_simp⟩
      · have hq' := hq
        simp only [cntRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hq'
        obtain ⟨b₁, b₂, b₃, b₄, b₅, b₆⟩ := hq'
        have hns : q ∉ scanRegs := by
          simp only [scanRegs, List.mem_cons, List.not_mem_nil, or_false, not_or]
          exact ⟨b₂, b₃, b₄, b₅⟩
        wram_simp
        rw [hr₂ q hns]; subst hy₁; wram_simp; exact hfr q hq
      · wram_simp
        rw [cntPrefix_succ H hi]) (by omega)
    ⟨rfl, fun _ _ => rfl, by rw [hii, hcnt, cntPrefix_zero]⟩
  rw [hii, Nat.sub_zero] at hy
  obtain ⟨hym, hfz, hyc⟩ := hyI
  have ht : m * (n * 14 + 6 + 2) = m * (n * 14 + 8) := rfl
  refine ⟨y, hy.mono (by omega), hym, hfz, by rw [hyc, cntPrefix_full]⟩

/-! #### The output vectors -/

/-- A vector at `p ≥ L` whose cells and rationals lie at or above `L` and `p + 1 + n`: it survives
writes below `L`. -/
def VecAbove (w : ℕ) (mem : ℕ → ℕ) (p : ℕ) {n : ℕ} (v : Fin n → ℚ) (L F : ℕ) : Prop :=
  L ≤ p ∧ p + n < F ∧ mem p = n ∧
    ∀ j : Fin n, RatAbove w mem (mem (p + 1 + j)) (v j) (p + 1 + n) F

/-- A write below `L` keeps a vector above `L`. -/
theorem VecAbove.update_of_lt {w : ℕ} {mem : ℕ → ℕ} {p n : ℕ} {v : Fin n → ℚ} {L F : ℕ}
    (h : VecAbove w mem p v L F) {a u : ℕ} (ha : a < L) :
    VecAbove w (Function.update mem a u) p v L F := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h
  refine ⟨h₁, h₂, by rw [Function.update_of_ne (by omega)]; exact h₃, fun j => ?_⟩
  rw [Function.update_of_ne (by omega)]
  exact (h₄ j).update_of_lt (by omega)

/-- **Frame.** -/
theorem VecAbove.mono_mem {w : ℕ} {mem mem' : ℕ → ℕ} {p n : ℕ} {v : Fin n → ℚ} {L F : ℕ}
    (h : VecAbove w mem p v L F) (hm : ∀ a < F, mem' a = mem a) : VecAbove w mem' p v L F := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h
  refine ⟨h₁, h₂, by rw [hm p (by omega)]; exact h₃, fun j => ?_⟩
  rw [hm _ (by have := j.2; omega)]
  exact (h₄ j).mono_mem hm

/-- Raising the bound. -/
theorem VecAbove.mono {w : ℕ} {mem : ℕ → ℕ} {p n : ℕ} {v : Fin n → ℚ} {L F F' : ℕ}
    (h : VecAbove w mem p v L F) (hF : F ≤ F') : VecAbove w mem p v L F' :=
  ⟨h.1, by have := h.2.1; omega, h.2.2.1, fun j => (h.2.2.2 j).mono hF⟩

/-- A vector above `L` is a vector. -/
theorem VecAbove.vecAt {w : ℕ} {mem : ℕ → ℕ} {p n : ℕ} {v : Fin n → ℚ} {L F : ℕ}
    (h : VecAbove w mem p v L F) : VecAt w mem p v F :=
  ⟨h.2.1, h.2.2.1, fun j => (h.2.2.2 j).2.2.2⟩

/-- The output vectors `(H i j / d)_{j < n}`. -/
def outVec {m n r : ℕ} (H : Matrix (Fin m) (Fin (n + m)) ℤ) (d : ℕ) (hr : r ≤ m) :
    Fin r → Fin n → ℚ :=
  fun i j => (H (Fin.castLE hr i) (Fin.castAdd m j) : ℚ) / (d : ℚ)

/-- The registers written by the entries of an output vector. -/
def entryRegs : List (Fin 80) := [jj, tmp, pz, v, addr, frontier]

/-- A register at or above the bank is none of the bank registers set by the output. -/
theorem bank_ne {q : Fin 80} (hq : 57 ≤ q.val) :
    q ≠ kPa ∧ q ≠ kPb ∧ q ≠ kBeta ∧ q ≠ kHalf ∧ q ≠ kFrontier := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (intro h; rw [h] at hq; exact absurd hq (by decide))

/-- The invariant of the loop over the entries of output vector `i` at `Vb`. -/
def EntryInv (w m n d Vb RA i : ℕ) (H : Matrix (Fin m) (Fin (n + m)) ℤ) {r : ℕ}
    (hr : r ≤ m) (M₁ : ℕ → ℕ) (x₀ : Data 80) (j : ℕ) (y : Data 80) : Prop :=
  (∀ q : Fin 80, 57 ≤ q.val → q ∉ entryRegs → y.regs q = x₀.regs q) ∧
    Vb + 1 + n ≤ y.regs frontier ∧ y.regs frontier ≤ Vb + 1 + n + j * RA ∧
    (∀ a < Vb, y.mem a = M₁ a) ∧ y.mem Vb = n ∧
    ∀ (hi : i < r) (j' : Fin n), (j' : ℕ) < j →
      RatAbove w y.mem (y.mem (Vb + 1 + j')) (outVec H d hr ⟨i, hi⟩ j') (Vb + 1 + n)
        (y.regs frontier)

/-- The bit-length parameter for values at most `Z`. -/
def sizeL (Z : ℕ) : ℕ := Nat.log 2 Z + 1

/-- The instruction bound of an output entry. -/
def entryTime (L : ℕ) : ℕ := RatMake.time (2 * L) (2 * L) + 20

/-- The cells allocated by an output entry. -/
def entryAlloc (L : ℕ) : ℕ := RatMake.alloc (2 * L) (2 * L)

private theorem entry_step {w : ℕ} (hw : 2 ≤ w) {m n pH pD d Vb Z i r : ℕ}
    {H : Matrix (Fin m) (Fin (n + m)) ℤ} (hr : r ≤ m) (hi : i < r) {M₁ : ℕ → ℕ}
    {x₀ : Data 80} (hH : IntMatTableAt w M₁ pH H Vb) (hd : NatAt w M₁ pD d Vb) (hd0 : 0 < d)
    (hZ : ∀ a b, (H a b).natAbs ≤ Z) (hdZ : d ≤ Z)
    (hx₀ii : x₀.regs ii = i) (hx₀nc2 : x₀.regs nc2 = n + m) (hx₀hb : x₀.regs hbase = pH + 2)
    (hx₀pd : x₀.regs pd = pD) (hx₀beta : x₀.regs beta = radix w) (hx₀half : x₀.regs half = w / 2)
    (hx₀vb : x₀.regs vb = Vb) (hx₀one : x₀.regs one = 1)
    (hfit : Fits w (Vb + 1 + n + n * entryAlloc (sizeL Z))) (y : Data 80)
    (hy : EntryInv w m n d Vb (entryAlloc (sizeL Z)) i H hr M₁ x₀ (y.regs jj) y)
    (hj : y.regs jj < n) :
    ∃ z, ExecWithin w entryBody y z (entryTime (sizeL Z)) ∧
      EntryInv w m n d Vb (entryAlloc (sizeL Z)) i H hr M₁ x₀ (y.regs jj + 1) z ∧
      z.regs jj = y.regs jj + 1 := by
  obtain ⟨hfz, hF₀y, hyF, hyM, hyvb, hdone⟩ := hy
  obtain ⟨L, hL⟩ : ∃ L, sizeL Z = L := ⟨_, rfl⟩
  rw [hL] at hfit hyF ⊢
  obtain ⟨jv, hjv⟩ : ∃ v, y.regs jj = v := ⟨_, rfl⟩
  rw [hjv] at hj hyF hdone ⊢
  have hfr : ∀ q : Fin 80, q ∉ entryRegs → 57 ≤ q.val → y.regs q = x₀.regs q :=
    fun q hq hq' => hfz q hq' hq
  have hyii : y.regs ii = i := (hfr ii (by decide) (by decide)).trans hx₀ii
  have hync2 : y.regs nc2 = n + m := (hfr nc2 (by decide) (by decide)).trans hx₀nc2
  have hyhb : y.regs hbase = pH + 2 := (hfr hbase (by decide) (by decide)).trans hx₀hb
  have hypd : y.regs pd = pD := (hfr pd (by decide) (by decide)).trans hx₀pd
  have hybeta : y.regs beta = radix w := (hfr beta (by decide) (by decide)).trans hx₀beta
  have hyhalf : y.regs half = w / 2 := (hfr half (by decide) (by decide)).trans hx₀half
  have hyvbr : y.regs vb = Vb := (hfr vb (by decide) (by decide)).trans hx₀vb
  have hyone : y.regs one = 1 := (hfr one (by decide) (by decide)).trans hx₀one
  obtain ⟨Fy, hFy⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
  rw [hFy] at hF₀y hyF hdone
  have him : i < m := by omega
  obtain ⟨hHsz, -, -, hHcell⟩ := intMatTableAt_iff.1 hH
  have hidx : i * (n + m) + jv < m * (n + m) := rowMajor_lt him (by omega)
  have hcell := hHcell ⟨i, him⟩ (Fin.castAdd m ⟨jv, hj⟩)
  simp only [Fin.val_castAdd] at hcell
  obtain ⟨Pz, hPz⟩ : ∃ P, M₁ (pH + 2 + (i * (n + m) + jv)) = P := ⟨_, rfl⟩
  rw [hPz] at hcell
  have hrd : y.mem (pH + 2 + (i * (n + m) + jv)) = Pz := by rw [hyM _ (by omega), hPz]
  obtain ⟨z, hz⟩ : ∃ z, H ⟨i, him⟩ (Fin.castAdd m ⟨jv, hj⟩) = z := ⟨_, rfl⟩
  rw [hz] at hcell
  have hzZ : z.natAbs ≤ Z := hz ▸ hZ ⟨i, him⟩ (Fin.castAdd m ⟨jv, hj⟩)
  have hLdef : sizeL Z = Nat.log 2 Z + 1 := rfl
  have zz : digitLen w z.natAbs ≤ L := hL ▸ hLdef ▸ digitLen_natAbs_le hw hzZ
  have zd : digitLen w d ≤ L :=
    hL ▸ hLdef ▸ (digitLen_le_log hw d).trans (Nat.succ_le_succ (Nat.log_mono_right hdZ))
  have lz : Nat.log 2 z.natAbs + 1 ≤ L := hL ▸ Nat.succ_le_succ (Nat.log_mono_right hzZ)
  have ld : Nat.log 2 d + 1 ≤ L := hL ▸ Nat.succ_le_succ (Nat.log_mono_right hdZ)
  have hn : Nat.log 2 z.natAbs + 1 + (Nat.log 2 d + 1) ≤ 2 * L := by omega
  have hl : digitLen w z.natAbs + digitLen w d ≤ 2 * L := by omega
  have hmkA := RatMake.alloc_mono hn hl
  have hmkT := RatMake.time_mono hn hl
  have hEA : entryAlloc L = RatMake.alloc (2 * L) (2 * L) := rfl
  have hnext : (jv + 1) * entryAlloc L ≤ n * entryAlloc L := Nat.mul_le_mul_right _ (by omega)
  have hstepA : (jv + 1) * entryAlloc L = jv * entryAlloc L + entryAlloc L := by ring
  have hf₁ : Fits w (i * (n + m)) := hfit.of_le (by omega)
  have hf₂ : Fits w (i * (n + m) + jv) := hfit.of_le (by omega)
  have hf₃ : Fits w (pH + 2 + (i * (n + m) + jv)) := hfit.of_le (by omega)
  have hf₄ : Fits w (Vb + 1) := hfit.of_le (by omega)
  have hf₅ : Fits w (Vb + 1 + jv) := hfit.of_le (by omega)
  have hf₆ : Fits w (jv + 1) := hfit.of_le (by omega)
  unfold entryBody
  wram_exec [hyii, hync2, hjv, hyhb, hrd, hypd, hybeta, hyhalf, hFy]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
  have hint : ∀ {P : ℕ} {u : ℤ}, IntAt w M₁ P u Vb → IntAt w y₁.mem P u Fy :=
    fun h => (h.mono_mem fun a ha => by rw [em₁, hyM a ha]).mono (by omega)
  wram_call (RatMake.exec hw (y₁.comap (natBank (k := 57) (n := 80) (by norm_num)))
    (z := z) (d := d) (f := Fy)
    (by show y₁.regs kBeta = radix w; subst hy₁; wram_simp [hybeta])
    (by show y₁.regs kHalf = w / 2; subst hy₁; wram_simp [hyhalf])
    (by show y₁.regs kFrontier = Fy; subst hy₁; wram_simp [hFy])
    (by show IntAt w y₁.mem (y₁.regs kPa) z Fy; subst hy₁; wram_simp; exact hint hcell)
    (by show NatAt w y₁.mem (y₁.regs kPb) d Fy; subst hy₁; wram_simp [hypd]
        exact (hd.mono_mem fun a ha => by rw [hyM a ha]).mono (by omega))
    hd0 (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₂ ⟨⟨hres₂, hrat₂, hp₀, hp₁, hhi₂, hm₂, -, -, -, -⟩, hout₂⟩
  obtain ⟨F₂, hF₂⟩ : ∃ F, y₂.regs kFrontier = F := ⟨_, rfl⟩
  replace hres₂ : y₂.regs kRes = Fy := hres₂
  replace hrat₂ : RatAt w y₂.mem Fy ((z : ℚ) / (d : ℚ)) F₂ := hF₂ ▸ hrat₂
  replace hhi₂ : F₂ ≤ Fy + RatMake.alloc (Nat.log 2 z.natAbs + 1 + (Nat.log 2 d + 1))
      (digitLen w z.natAbs + digitLen w d) := hF₂ ▸ hhi₂
  have hFyF₂ : Fy + 2 ≤ F₂ := by
    have := hrat₂.2.2.lt
    have := hp₁
    omega
  have g₂ : ∀ q : Fin 80, 57 ≤ q.val → y₂.regs q = y₁.regs q := fun q hq =>
    hout₂ q (natBank_ne _ hq)
  have hm₂' : ∀ a < Fy, y₂.mem a = y.mem a := fun a ha => by rw [hm₂ a ha, em₁]
  have k₂ : y₂.regs vb = Vb ∧ y₂.regs jj = jv ∧ y₂.regs one = 1 := by
    refine ⟨?_, ?_, ?_⟩ <;> (rw [g₂ _ (by decide)]; subst hy₁; wram_simp [hyvbr, hjv, hyone])
  obtain ⟨k₂vb, k₂jj, k₂one⟩ := k₂
  have hab : RatAbove w y₂.mem Fy (outVec H d hr ⟨i, hi⟩ ⟨jv, hj⟩) (Vb + 1 + n) F₂ := by
    refine ⟨by omega, by omega, by omega, ?_⟩
    unfold outVec
    have hcast : (Fin.castLE hr ⟨i, hi⟩ : Fin m) = ⟨i, him⟩ := rfl
    rw [hcast, hz]
    exact hrat₂
  have htime : RatMake.time (Nat.log 2 z.natAbs + 1 + (Nat.log 2 d + 1))
      (digitLen w z.natAbs + digitLen w d) + 20 ≤ entryTime L := by
    unfold entryTime; omega
  wram_exec [hres₂, hF₂, k₂vb, k₂jj, k₂one]
  have hcell' : Vb + 1 + jv < Vb + 1 + n := by omega
  refine ⟨⟨fun q hq hS => ?_, by wram_simp; omega, by wram_simp; omega, fun a ha => ?_, ?_,
    fun hi' j' hj' => ?_⟩, by wram_simp⟩
  · have hS' := hS
    simp only [entryRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hS'
    obtain ⟨b₁, b₂, b₃, b₄, b₅, b₆⟩ := hS'
    obtain ⟨c₁, c₂, c₃, c₄, c₅⟩ := bank_ne hq
    wram_simp
    rw [g₂ q hq]; subst hy₁; wram_simp; exact hfz q hq hS
  · wram_simp; rw [hm₂' a (by omega), hyM a ha]
  · wram_simp; rw [hm₂' Vb (by omega), hyvb]
  · have hj2 : (j' : ℕ) < jv + 1 := hj'
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj2 with h | h
    · have hne : Vb + 1 + jv ≠ Vb + 1 + j' := by omega
      have hold : RatAbove w y₂.mem (y₂.mem (Vb + 1 + j')) (outVec H d hr ⟨i, hi'⟩ j')
          (Vb + 1 + n) F₂ := by
        rw [hm₂' _ (by omega)]
        exact ((hdone hi' j' h).mono_mem hm₂').mono (by omega)
      wram_simp
      exact hold.update_of_lt (by omega)
    · have hj'' : j' = ⟨jv, hj⟩ := Fin.ext h
      subst hj''
      wram_simp
      exact hab.update_of_lt hcell'

/-- The entries of output vector `i`: `EntryInv` at `n`. -/
private theorem entries_exec {w : ℕ} (hw : 2 ≤ w) {m n pH pD d Vb Z i r : ℕ}
    {H : Matrix (Fin m) (Fin (n + m)) ℤ} (hr : r ≤ m) (hi : i < r) {M₁ : ℕ → ℕ}
    (x : Data 80) (hH : IntMatTableAt w M₁ pH H Vb) (hd : NatAt w M₁ pD d Vb) (hd0 : 0 < d)
    (hZ : ∀ a b, (H a b).natAbs ≤ Z) (hdZ : d ≤ Z)
    (hii : x.regs ii = i) (hnc2 : x.regs nc2 = n + m) (hhb : x.regs hbase = pH + 2)
    (hpd : x.regs pd = pD) (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hvb : x.regs vb = Vb) (hone : x.regs one = 1) (hnn : x.regs nn = n) (hjj : x.regs jj = 0)
    (hF : x.regs frontier = Vb + 1 + n) (hxM : ∀ a < Vb, x.mem a = M₁ a) (hxvb : x.mem Vb = n)
    (hfit : Fits w (Vb + 1 + n + n * entryAlloc (sizeL Z))) :
    ∃ y, ExecWithin w entryLoop x y (n * (entryTime (sizeL Z) + 2) + 2) ∧
      EntryInv w m n d Vb (entryAlloc (sizeL Z)) i H hr M₁ x n y := by
  obtain ⟨y, hy, hyI, -⟩ := ExecWithin.loop_count (w := w) (index := jj) (limit := nn) (N := n)
    (T := entryTime (sizeL Z)) (body := entryBody) (x := x)
    (fun j y => EntryInv w m n d Vb (entryAlloc (sizeL Z)) i H hr M₁ x j y)
    (fun y hy => (hy.1 nn (by decide) (by decide)).trans hnn)
    (fun y hy hj => entry_step hw hr hi hH hd hd0 hZ hdZ hii hnc2 hhb hpd hbeta hhalf hvb hone
      hfit y hy hj)
    (by omega)
    ⟨fun _ _ _ => rfl, by omega, by omega, hxM, hxvb, fun _ j' hj' => absurd hj' (by omega)⟩
  rw [hjj, Nat.sub_zero] at hy
  exact ⟨y, hy, hyI⟩

/-- The registers written by the loop over the output vectors. -/
def rowRegs : List (Fin 80) := [ii, jj, tmp, pz, v, addr, vb, frontier]

/-- The invariant of the loop over the output vectors: the list header at `f`, its first `i`
pointer cells pointing to the finished vectors. -/
def RowsInv (w m n f d RA : ℕ) (H : Matrix (Fin m) (Fin (n + m)) ℤ) {r : ℕ} (hr : r ≤ m)
    (M₀ : ℕ → ℕ) (x₀ : Data 80) (i : ℕ) (y : Data 80) : Prop :=
  (∀ q : Fin 80, 57 ≤ q.val → q ∉ rowRegs → y.regs q = x₀.regs q) ∧
    f + 2 + r ≤ y.regs frontier ∧ y.regs frontier ≤ f + 2 + r + i * RA ∧
    (∀ a < f, y.mem a = M₀ a) ∧ y.mem f = r ∧ y.mem (f + 1) = n ∧
    ∀ (i' : ℕ) (hi' : i' < r), i' < i →
      VecAbove w y.mem (y.mem (f + 2 + i')) (outVec H d hr ⟨i', hi'⟩) (f + 2 + r)
        (y.regs frontier)

private theorem row_step {w : ℕ} (hw : 2 ≤ w) {m n pH pD d f Z r : ℕ}
    {H : Matrix (Fin m) (Fin (n + m)) ℤ} (hr : r ≤ m) {M₀ : ℕ → ℕ} {x₀ : Data 80}
    (hH : IntMatTableAt w M₀ pH H f) (hd : NatAt w M₀ pD d f) (hd0 : 0 < d)
    (hZ : ∀ a b, (H a b).natAbs ≤ Z) (hdZ : d ≤ Z)
    (hx₀nc2 : x₀.regs nc2 = n + m) (hx₀hb : x₀.regs hbase = pH + 2)
    (hx₀pd : x₀.regs pd = pD) (hx₀beta : x₀.regs beta = radix w)
    (hx₀half : x₀.regs half = w / 2) (hx₀one : x₀.regs one = 1) (hx₀two : x₀.regs two = 2)
    (hx₀nn : x₀.regs nn = n) (hx₀res : x₀.regs res = f)
    (hfit : Fits w (f + 2 + r + r * (1 + n + n * entryAlloc (sizeL Z)))) (y : Data 80)
    (hy : RowsInv w m n f d (1 + n + n * entryAlloc (sizeL Z)) H hr M₀ x₀ (y.regs ii) y)
    (hi : y.regs ii < r) :
    ∃ z, ExecWithin w rowBody y z (n * (entryTime (sizeL Z) + 2) + 12) ∧
      RowsInv w m n f d (1 + n + n * entryAlloc (sizeL Z)) H hr M₀ x₀ (y.regs ii + 1) z ∧
      z.regs ii = y.regs ii + 1 := by
  obtain ⟨hfz, hF₀, hFle, hyM, hyf, hyf1, hdone⟩ := hy
  obtain ⟨iv, hiv⟩ : ∃ v, y.regs ii = v := ⟨_, rfl⟩
  rw [hiv] at hi hFle hdone ⊢
  have hRA1 : (iv + 1) * (1 + n + n * entryAlloc (sizeL Z)) ≤
      r * (1 + n + n * entryAlloc (sizeL Z)) := Nat.mul_le_mul_right _ (by omega)
  have hRA2 : (iv + 1) * (1 + n + n * entryAlloc (sizeL Z)) =
      iv * (1 + n + n * entryAlloc (sizeL Z)) + (1 + n + n * entryAlloc (sizeL Z)) :=
    Nat.succ_mul _ _
  have hfr : ∀ q : Fin 80, q ∉ rowRegs → 57 ≤ q.val → y.regs q = x₀.regs q :=
    fun q hq hq' => hfz q hq' hq
  have hync2 : y.regs nc2 = n + m := (hfr nc2 (by decide) (by decide)).trans hx₀nc2
  have hyhb : y.regs hbase = pH + 2 := (hfr hbase (by decide) (by decide)).trans hx₀hb
  have hypd : y.regs pd = pD := (hfr pd (by decide) (by decide)).trans hx₀pd
  have hybeta : y.regs beta = radix w := (hfr beta (by decide) (by decide)).trans hx₀beta
  have hyhalf : y.regs half = w / 2 := (hfr half (by decide) (by decide)).trans hx₀half
  have hyone : y.regs one = 1 := (hfr one (by decide) (by decide)).trans hx₀one
  have hytwo : y.regs two = 2 := (hfr two (by decide) (by decide)).trans hx₀two
  have hynn : y.regs nn = n := (hfr nn (by decide) (by decide)).trans hx₀nn
  have hyres : y.regs res = f := (hfr res (by decide) (by decide)).trans hx₀res
  obtain ⟨Fy, hFy⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
  rw [hFy] at hF₀ hFle hdone
  have h₁ : Fits w (Fy + 1) := hfit.of_le (by omega)
  have h₂ : Fits w (Fy + 1 + n) := hfit.of_le (by omega)
  have h₃ : Fits w (f + 2) := hfit.of_le (by omega)
  have h₄ : Fits w (f + 2 + iv) := hfit.of_le (by omega)
  have h₅ : Fits w (iv + 1) := hfit.of_le (by omega)
  have hne₁ : f + 2 + iv ≠ Fy := by omega
  unfold rowBody
  wram_exec [hFy, hynn, hyone, hyres, hytwo, hiv]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : ∀ a, a ≠ Fy → a ≠ f + 2 + iv → y₁.mem a = y.mem a := by
    intro a ha hb
    subst hy₁
    wram_simp
  have em₂ : y₁.mem Fy = n := by subst hy₁; wram_simp
  have em₃ : y₁.mem (f + 2 + iv) = Fy := by subst hy₁; wram_simp
  have e : y₁.regs ii = iv ∧ y₁.regs nc2 = n + m ∧ y₁.regs hbase = pH + 2 ∧
      y₁.regs pd = pD ∧ y₁.regs beta = radix w ∧ y₁.regs half = w / 2 ∧ y₁.regs vb = Fy ∧
      y₁.regs one = 1 ∧ y₁.regs nn = n ∧ y₁.regs jj = 0 ∧ y₁.regs frontier = Fy + 1 + n := by
    subst hy₁
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      wram_simp [hiv, hync2, hyhb, hypd, hybeta, hyhalf, hyone, hynn, hFy]
  obtain ⟨e₁, e₂, e₃, e₄, e₅, e₆, e₇, e₈, e₉, e₁₀, e₁₁⟩ := e
  have hH₁ : IntMatTableAt w y₁.mem pH H Fy :=
    (hH.mono_mem fun a ha => by rw [em₁ a (by omega) (by omega), hyM a ha]).mono (by omega)
  have hd₁ : NatAt w y₁.mem pD d Fy :=
    (hd.mono_mem fun a ha => by rw [em₁ a (by omega) (by omega), hyM a ha]).mono (by omega)
  wram_call (entries_exec hw hr hi y₁ hH₁ hd₁ hd0 hZ hdZ e₁ e₂ e₃ e₄ e₅ e₆ e₇ e₈ e₉ e₁₀ e₁₁
    (fun a _ => rfl) em₂ (hfit.of_le (by omega))) with y₂ hI₂
  obtain ⟨hfz₂, hF₂₁, hF₂₂, hM₂, hvb₂, hdone₂⟩ := hI₂
  have k₂ii : y₂.regs ii = iv := by rw [hfz₂ ii (by decide) (by decide), e₁]
  have k₂one : y₂.regs one = 1 := by rw [hfz₂ one (by decide) (by decide), e₈]
  wram_exec [k₂ii, k₂one]
  refine ⟨⟨fun q hq hS => ?_, by wram_simp; omega, by wram_simp; omega, fun a ha => ?_, ?_, ?_,
    fun i' hi' hlt => ?_⟩, by wram_simp⟩
  · have hS' := hS
    simp only [rowRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hS'
    obtain ⟨b₁, b₂, b₃, b₄, b₅, b₆, b₇, b₈⟩ := hS'
    have hE : q ∉ entryRegs := by
      simp only [entryRegs, List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨b₂, b₃, b₄, b₅, b₆, b₈⟩
    have h1 : y₁.regs q = y.regs q := by subst hy₁; wram_simp
    wram_simp
    rw [hfz₂ q hq hE, h1]
    exact hfz q hq hS
  · wram_simp
    rw [hM₂ a (by omega), em₁ a (by omega) (by omega), hyM a ha]
  · wram_simp
    rw [hM₂ f (by omega), em₁ f (by omega) (by omega), hyf]
  · wram_simp
    rw [hM₂ (f + 1) (by omega), em₁ (f + 1) (by omega) (by omega), hyf1]
  · have hlt' : i' < iv + 1 := hlt
    wram_simp
    rw [hM₂ (f + 2 + i') (by omega)]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hlt' with h | h
    · rw [em₁ _ (by omega) (by omega)]
      have hold := hdone i' hi' h
      have hA : VecAbove w (Function.update y.mem (f + 2 + iv) Fy) (y.mem (f + 2 + i'))
          (outVec H d hr ⟨i', hi'⟩) (f + 2 + r) Fy := hold.update_of_lt (by omega)
      have hB : VecAbove w y₁.mem (y.mem (f + 2 + i')) (outVec H d hr ⟨i', hi'⟩) (f + 2 + r)
          Fy := by
        refine hA.mono_mem fun a ha => ?_
        by_cases hb : a = f + 2 + iv
        · rw [hb, em₃, Function.update_self]
        · rw [em₁ a (by omega) hb, Function.update_of_ne hb]
      exact (hB.mono_mem hM₂).mono (by omega)
    · subst h
      rw [em₃]
      exact ⟨by omega, by omega, hvb₂, fun j => hdone₂ hi' j j.2⟩

/-- The loop over the output vectors. -/
private theorem rows_exec {w : ℕ} (hw : 2 ≤ w) {m n pH pD d f Z r : ℕ}
    {H : Matrix (Fin m) (Fin (n + m)) ℤ} (hr : r ≤ m) {M₀ : ℕ → ℕ} (x : Data 80)
    (hH : IntMatTableAt w M₀ pH H f) (hd : NatAt w M₀ pD d f) (hd0 : 0 < d)
    (hZ : ∀ a b, (H a b).natAbs ≤ Z) (hdZ : d ≤ Z)
    (hnc2 : x.regs nc2 = n + m) (hhb : x.regs hbase = pH + 2)
    (hpd : x.regs pd = pD) (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hone : x.regs one = 1) (htwo : x.regs two = 2) (hnn : x.regs nn = n)
    (hres : x.regs res = f) (hcnt : x.regs cnt = r) (hii : x.regs ii = 0)
    (hfit : Fits w (f + 2 + r + r * (1 + n + n * entryAlloc (sizeL Z))))
    (hx : RowsInv w m n f d (1 + n + n * entryAlloc (sizeL Z)) H hr M₀ x 0 x) :
    ∃ y, ExecWithin w rowsLoop x y (r * (n * (entryTime (sizeL Z) + 2) + 14) + 2) ∧
      RowsInv w m n f d (1 + n + n * entryAlloc (sizeL Z)) H hr M₀ x r y := by
  obtain ⟨y, hy, hyI, -⟩ := ExecWithin.loop_count (w := w) (index := ii) (limit := cnt) (N := r)
    (T := n * (entryTime (sizeL Z) + 2) + 12) (body := rowBody) (x := x)
    (fun i y => RowsInv w m n f d (1 + n + n * entryAlloc (sizeL Z)) H hr M₀ x i y)
    (fun y hy => (hy.1 cnt (by decide) (by decide)).trans hcnt)
    (fun y hy hi => row_step hw hr hH hd hd0 hZ hdZ hnc2 hhb hpd hbeta hhalf hone htwo hnn hres
      hfit y hy hi)
    (by omega) (by rw [hii]; exact hx)
  rw [hii, Nat.sub_zero] at hy
  have ht : n * (entryTime (sizeL Z) + 2) + 12 + 2 = n * (entryTime (sizeL Z) + 2) + 14 := rfl
  rw [ht] at hy
  exact ⟨y, hy, hyI⟩

/-- The rank of the output: the number of rows of `H` with a nonzero leading part. -/
def outRank {m n : ℕ} (H : Matrix (Fin m) (Fin (n + m)) ℤ) : ℕ :=
  ((Finset.univ : Finset (Fin m)).filter (RowNZ H)).card

/-- The rank of the output is at most the number of rows. -/
theorem outRank_le {m n : ℕ} (H : Matrix (Fin m) (Fin (n + m)) ℤ) : outRank H ≤ m :=
  (Finset.card_filter_le _ _).trans (by simp)

/-- The instruction bound of `program`. -/
def time (m n Z : ℕ) : ℕ :=
  m * (n * 14 + 8) + m * (n * (entryTime (sizeL Z) + 2) + 14) + 30

/-- The cells allocated by `program`. -/
def alloc (m n Z : ℕ) : ℕ := 2 + m + m * (1 + n + n * entryAlloc (sizeL Z))

/-- **The rank and the basis vectors on the word RAM.** For the table of an integer matrix
`H : m × (n + m)` at `ph` and the block of a natural number `d > 0` at `pd`, below the frontier
`f`, with the entries of `H` and `d` at most `Z` in absolute value, the program writes the list of
the `outRank H` vectors `(H i j / d)_{j < n}` (`outVec`, `VecListAt`) for the rows `i` of `H` before
the rank, within `time m n Z` instructions and `alloc m n Z` cells. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 80) {m n pD d f Z : ℕ}
    {H : Matrix (Fin m) (Fin (n + m)) ℤ} (hZ : ∀ a b, (H a b).natAbs ≤ Z) (hdZ : d ≤ Z)
    (hd0 : 0 < d) (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hf : x.regs frontier = f) (hH : IntMatTableAt w x.mem (x.regs ph) H f)
    (hpd : x.regs pd = pD) (hd : NatAt w x.mem pD d f) (hnn : x.regs nn = n)
    (hfit : Fits w (f + alloc m n Z)) :
    ∃ y, ExecWithin w program x y (time m n Z) ∧
      VecListAt w y.mem (y.regs res) (outVec H d (outRank_le H)) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc m n Z ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs beta = radix w ∧ y.regs half = w / 2 ∧
      y.regs ph = x.regs ph ∧ y.regs pd = pD ∧ y.regs nn = n := by
  obtain ⟨pH, hpH⟩ : ∃ p, x.regs ph = p := ⟨_, rfl⟩
  rw [hpH] at hH ⊢
  obtain ⟨hHsz, hHm, hHn, -⟩ := intMatTableAt_iff.1 hH
  have hrm := outRank_le H
  have hRA : outRank H * (1 + n + n * entryAlloc (sizeL Z)) ≤
      m * (1 + n + n * entryAlloc (sizeL Z)) := Nat.mul_le_mul_right _ hrm
  have hT : outRank H * (n * (entryTime (sizeL Z) + 2) + 14) ≤
      m * (n * (entryTime (sizeL Z) + 2) + 14) := Nat.mul_le_mul_right _ hrm
  unfold alloc at hfit ⊢
  unfold time
  have h₁ : Fits w (pH + 1) := hfit.of_le (by omega)
  have h₂ : Fits w (pH + 2) := hfit.of_le (by omega)
  have h₃ : Fits w (f + 1) := hfit.of_le (by omega)
  have h₄ : Fits w (f + 2) := hfit.of_le (by omega)
  have h₅ : Fits w (f + 2 + outRank H) := hfit.of_le (by omega)
  unfold program
  wram_exec [hpH, hHm, hHn]
  refine WP.name fun y₁ hy₁ => ?_
  have e : y₁.regs nc2 = n + m ∧ y₁.regs hbase = pH + 2 ∧ y₁.regs nn = n ∧ y₁.regs one = 1 ∧
      y₁.regs zero = 0 ∧ y₁.regs mm = m ∧ y₁.regs ii = 0 ∧ y₁.regs cnt = 0 ∧
      y₁.mem = x.mem := by
    subst hy₁
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩ <;> wram_simp [hpH, hHm, hHn, hnn]
  obtain ⟨e₁, e₂, e₃, e₄, e₅, e₆, e₇, e₈, e₉⟩ := e
  wram_call (count_exec hw y₁ (by rw [e₉]; exact hH) e₁ e₂ e₃ e₄ e₅ e₆ e₇ e₈
    (hfit.of_le (by omega))) with y₂ ⟨hm₂, hr₂, hcnt₂⟩
  replace hcnt₂ : y₂.regs cnt = outRank H := hcnt₂
  have k₂f : y₂.regs frontier = f := by
    rw [hr₂ _ (by decide)]; subst hy₁; wram_simp [hf]
  have k₂nn : y₂.regs nn = n := by rw [hr₂ _ (by decide)]; exact e₃
  have k₂one : y₂.regs one = 1 := by rw [hr₂ _ (by decide)]; exact e₄
  have k₂two : y₂.regs two = 2 := by rw [hr₂ _ (by decide)]; subst hy₁; wram_simp
  wram_exec [k₂f, k₂nn, k₂one, k₂two, hcnt₂]
  refine WP.name fun y₃ hy₃ => ?_
  have em₃ : ∀ a, a ≠ f → a ≠ f + 1 → y₃.mem a = x.mem a := by
    intro a ha hb
    subst hy₃
    wram_simp
    rw [hm₂, e₉]
  have em₄ : y₃.mem f = outRank H := by subst hy₃; wram_simp
  have em₅ : y₃.mem (f + 1) = n := by subst hy₃; wram_simp
  have hreg : ∀ q : Fin 80, q ∉ cntRegs → q ≠ res → q ≠ addr → q ≠ tmp → q ≠ frontier →
      q ≠ ii → y₃.regs q = y₁.regs q := by
    intro q hq c₁ c₂ c₃ c₄ c₅
    subst hy₃
    wram_simp
    exact hr₂ q hq
  have g₁ : y₃.regs nc2 = n + m := (hreg nc2 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)).trans e₁
  have g₂ : y₃.regs hbase = pH + 2 := (hreg hbase (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)).trans e₂
  have g₃ : y₃.regs pd = pD := by
    rw [hreg pd (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    subst hy₁; wram_simp [hpd]
  have g₄ : y₃.regs beta = radix w := by
    rw [hreg beta (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    subst hy₁; wram_simp [hbeta]
  have g₅ : y₃.regs half = w / 2 := by
    rw [hreg half (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    subst hy₁; wram_simp [hhalf]
  have g₆ : y₃.regs one = 1 := (hreg one (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)).trans e₄
  have g₇ : y₃.regs two = 2 := by
    rw [hreg two (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    subst hy₁; wram_simp
  have g₈ : y₃.regs nn = n := (hreg nn (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)).trans e₃
  have g₉ : y₃.regs res = f := by subst hy₃; wram_simp [k₂f]
  have g₁₀ : y₃.regs cnt = outRank H := by subst hy₃; wram_simp [hcnt₂]
  have g₁₁ : y₃.regs ii = 0 := by subst hy₃; wram_simp
  have g₁₂ : y₃.regs frontier = f + 2 + outRank H := by subst hy₃; wram_simp [k₂f, hcnt₂]
  have g₁₃ : y₃.regs ph = pH := by
    rw [hreg ph (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    subst hy₁; wram_simp [hpH]
  have hI₃ : RowsInv w m n f d (1 + n + n * entryAlloc (sizeL Z)) H (outRank_le H) x.mem y₃ 0
      y₃ := ⟨fun _ _ _ => rfl, by omega, by omega, fun a ha => em₃ a (by omega) (by omega), em₄,
        em₅, fun _ _ h => absurd h (Nat.not_lt_zero _)⟩
  wram_call (rows_exec hw (outRank_le H) y₃ hH hd hd0 hZ hdZ g₁ g₂ g₃ g₄ g₅ g₆ g₇ g₈ g₉ g₁₀ g₁₁
    (hfit.of_le (by omega)) hI₃) with y₄ hI₄
  obtain ⟨hfz₄, hF₄₁, hF₄₂, hM₄, hf₄, hf₄1, hdone₄⟩ := hI₄
  have k₄res : y₄.regs res = f := (hfz₄ res (by decide) (by decide)).trans g₉
  refine ⟨by omega, ?_, by omega, by omega, fun a ha => hM₄ a ha,
    (hfz₄ beta (by decide) (by decide)).trans g₄, (hfz₄ half (by decide) (by decide)).trans g₅,
    (hfz₄ ph (by decide) (by decide)).trans g₁₃, (hfz₄ pd (by decide) (by decide)).trans g₃,
    (hfz₄ nn (by decide) (by decide)).trans g₈⟩
  rw [k₄res]
  exact ⟨by omega, hf₄, hf₄1, fun j => (hdone₄ j j.2 j.2).vecAt⟩

/-- `HNFOut.exec` on renamed registers. -/
theorem exec_rename {r w : ℕ} (g : Fin 80 → Fin r) (hg : g.Injective) (hw : 2 ≤ w) (x : Data r)
    {m n pD d f Z : ℕ} {H : Matrix (Fin m) (Fin (n + m)) ℤ} (hZ : ∀ a b, (H a b).natAbs ≤ Z)
    (hdZ : d ≤ Z) (hd0 : 0 < d) (hbeta : x.regs (g beta) = radix w)
    (hhalf : x.regs (g half) = w / 2) (hf : x.regs (g frontier) = f)
    (hH : IntMatTableAt w x.mem (x.regs (g ph)) H f) (hpd : x.regs (g pd) = pD)
    (hd : NatAt w x.mem pD d f) (hnn : x.regs (g nn) = n) (hfit : Fits w (f + alloc m n Z)) :
    ∃ y, ExecWithin w (program.rename g) x y (time m n Z) ∧
      VecListAt w y.mem (y.regs (g res)) (outVec H d (outRank_le H)) (y.regs (g frontier)) ∧
      f ≤ y.regs (g frontier) ∧ y.regs (g frontier) ≤ f + alloc m n Z ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs (g beta) = radix w ∧ y.regs (g half) = w / 2 ∧
      y.regs (g ph) = x.regs (g ph) ∧ y.regs (g pd) = pD ∧ y.regs (g nn) = n ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hZ hdZ hd0 hbeta hhalf hf hH hpd hd hnn hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, hframe⟩

end HNFOut

end SingleExponentialLIP.WordRAM

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword Cslib.LinearAlgebra Algorithm
open scoped Matrix Nat

/-! ### Integral bases of integer spans: `SpanBasisW` -/

namespace SpanBasisW

/-! #### Level-F facts -/

/-- The rank of the output at the normal form of `[A | I]` is `hermiteRank A`. -/
theorem outRank_run_augmentId (O' : HNFOracle) {k m : ℕ} (A : Matrix (Fin k) (Fin m) ℤ) :
    HNFOut.outRank (O'.run (augmentId A)) = O'.hermiteRank A := rfl

/-- **`spanBasis` through the derived multiplier oracle**: the vectors `(H i j / d)_{j < n}` for the
rows `i` before the rank of `H = O'.run [intRows B | I]`, with `d = commonDen B`. -/
theorem spanBasis_toHermiteOracle (O' : HNFOracle) {n : ℕ} (B : List (Vec n)) :
    spanBasis O'.toHermiteOracle B =
      List.ofFn (HNFOut.outVec (O'.run (augmentId (intRows B))) (commonDen B)
        (HNFOut.outRank_le (O'.run (augmentId (intRows B))))) := by
  unfold spanBasis
  refine congrArg List.ofFn (funext fun i => funext fun j => ?_)
  show ((O'.hermiteMult (intRows B) * intRows B) (Fin.castLE (O'.hermiteRank_le _) i) j : ℚ) /
    commonDen B = _
  rw [HNFOracle.hermiteMult_mul_apply]
  rfl

/-- A list of vectors given by a function is the list of its values. -/
theorem vecListAt_ofFn {w : ℕ} {m : ℕ → ℕ} {p r k F : ℕ} {V : Fin r → Fin k → ℚ}
    (h : VecListAt w m p V F) : VecListAt w m p (List.ofFn V).get F := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h
  refine ⟨by rw [List.length_ofFn]; exact h₁, by rw [List.length_ofFn]; exact h₂, h₃,
    fun j => ?_⟩
  rw [List.get_ofFn]
  exact h₄ (Fin.cast (List.length_ofFn) j)

/-- Raising the bound keeps a list of vectors valid. -/
theorem vecListAt_mono {w : ℕ} {m : ℕ → ℕ} {p r k f f' : ℕ} {V : Fin r → Fin k → ℚ}
    (h : VecListAt w m p V f) (hf : f ≤ f') : VecListAt w m p V f' :=
  ⟨by have := h.1; omega, h.2.1, h.2.2.1, fun j => (h.2.2.2 j).mono hf⟩

/-- The size of a list of rational vectors of length `n`: the number of vectors, `n`, and the bit
lengths of the numerators and denominators of all entries (`ratBits`). -/
def ratVecListSize {n : ℕ} (B : List (Vec n)) : ℕ :=
  B.length + n + (B.map fun v => ∑ j, ratBits (v j)).sum

/-- An entry's `ratBits` is at most the size of the list. -/
theorem ratBits_le_ratVecListSize {n : ℕ} (B : List (Vec n)) (a : Fin B.length) (c : Fin n) :
    ratBits (B.get a c) ≤ ratVecListSize B := by
  unfold ratVecListSize
  have h1 : ratBits (B.get a c) ≤ ∑ j, ratBits (B.get a j) :=
    Finset.single_le_sum (f := fun j => ratBits (B.get a j)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ c)
  have h2 : ∑ j, ratBits (B.get a j) ≤ (B.map fun v => ∑ j, ratBits (v j)).sum :=
    List.le_sum_of_mem (List.mem_map.2 ⟨B.get a, List.get_mem B a, rfl⟩)
  omega

/-- The numerators and denominators of the entries are at most `2` to the size. -/
theorem bits_le_ratVecListSize {n : ℕ} (B : List (Vec n)) (a : Fin B.length) (c : Fin n) :
    (B.get a c).num.natAbs ≤ 2 ^ ratVecListSize B ∧ (B.get a c).den ≤ 2 ^ ratVecListSize B := by
  have h := ratBits_le_ratVecListSize B a c
  unfold ratBits at h
  constructor
  · exact (Nat.lt_pow_succ_log_self (by norm_num) _).le.trans
      (Nat.pow_le_pow_right (by norm_num) (by omega))
  · exact (Nat.lt_pow_succ_log_self (by norm_num) _).le.trans
      (Nat.pow_le_pow_right (by norm_num) (by omega))

/-- The bound on the entries of the normal form of `[famRows P | I]` and on `famDen P`, for `m`
vectors of length `n` with numerators and denominators at most `2^b`. -/
def zBound (m n b : ℕ) : ℕ := m * m ! * (2 ^ ((m * n + 1) * b)) ^ m + 2 ^ (m * n * b)

/-- **Heights of the normal form of `[famRows P | I]`** (via `HNFOracle.abs_run_le`). -/
theorem run_natAbs_le (O' : HNFOracle) {m n b : ℕ} {P : Fin m → Vec n}
    (hb : ∀ a c, (P a c).num.natAbs ≤ 2 ^ b ∧ (P a c).den ≤ 2 ^ b) (i : Fin m)
    (j : Fin (n + m)) : (O'.run (augmentId (famRows P)) i j).natAbs ≤ zBound m n b := by
  have hone : (1 : ℕ) ≤ 2 ^ ((m * n + 1) * b) := Nat.one_le_two_pow
  have hent : ∀ a c, |augmentId (famRows P) a c| ≤ ((2 ^ ((m * n + 1) * b) : ℕ) : ℤ) := by
    intro a c
    by_cases hc : (c : ℕ) < n
    · rw [HNFAug.augmentId_apply_lt _ _ _ hc, ← Int.natCast_natAbs]
      exact_mod_cast HNFAug.famRows_natAbs_le hb a ⟨c, hc⟩
    · rw [HNFAug.augmentId_apply_ge _ _ _ (by omega)]
      split_ifs
      · rw [abs_one]; exact_mod_cast hone
      · rw [abs_zero]; positivity
  have h := O'.abs_run_le (linearIndependent_augmentId (famRows P)) hent i j
  have h2 : ((O'.run (augmentId (famRows P)) i j).natAbs : ℤ) ≤
      ((m * m ! * (2 ^ ((m * n + 1) * b)) ^ m : ℕ) : ℤ) := by
    rw [Int.natCast_natAbs]; exact_mod_cast h
  have h3 := Int.ofNat_le.1 h2
  unfold zBound
  exact h3.trans (Nat.le_add_right _ _)

/-- The common denominator is at most `zBound`. -/
theorem famDen_le_zBound {m n b : ℕ} {P : Fin m → Vec n} (hb : ∀ a c, (P a c).den ≤ 2 ^ b) :
    famDen P ≤ zBound m n b :=
  (HNFAug.famDen_le hb).trans (Nat.le_add_left _ _)

/-! #### The program -/

variable {O : SquareHNFOracle}

/-- The bank of `HNFW.program C` (registers `0, …, C.r + 149`). -/
def gW (C : SquareHNFCode O) : Fin (C.r + 150) → Fin (C.r + 170) := Fin.castLE (by omega)
/-- The bank of `HNFDen.program` (registers `0, …, 50`). -/
def gD (C : SquareHNFCode O) : Fin 51 → Fin (C.r + 170) := Fin.castLE (by omega)
/-- The bank of `HNFAug.program` (registers `0, …, 62`). -/
def gA (C : SquareHNFCode O) : Fin 63 → Fin (C.r + 170) := Fin.castLE (by omega)
/-- The bank of `HNFOut.program` (registers `0, …, 79`). -/
def gO (C : SquareHNFCode O) : Fin 80 → Fin (C.r + 170) := Fin.castLE (by omega)
/-- Input: the address of the list `B` (preserved). -/
def pv (C : SquareHNFCode O) : Fin (C.r + 170) := ⟨C.r + 150, by omega⟩
/-- The radix (preserved). -/
def beta (C : SquareHNFCode O) : Fin (C.r + 170) := ⟨C.r + 151, by omega⟩
/-- The half width `w / 2` (preserved). -/
def half (C : SquareHNFCode O) : Fin (C.r + 170) := ⟨C.r + 152, by omega⟩
/-- The frontier. -/
def frontier (C : SquareHNFCode O) : Fin (C.r + 170) := ⟨C.r + 153, by omega⟩
/-- Output: the address of the list `spanBasis B`. -/
def res (C : SquareHNFCode O) : Fin (C.r + 170) := ⟨C.r + 154, by omega⟩
/-- Output: the address of the block of `commonDen B`. -/
def pd (C : SquareHNFCode O) : Fin (C.r + 170) := ⟨C.r + 155, by omega⟩
/-- Output: the address of the table of `[intRows B | I]`. -/
def pt (C : SquareHNFCode O) : Fin (C.r + 170) := ⟨C.r + 156, by omega⟩
/-- The address of the table of the Hermite normal form of `[intRows B | I]`. -/
def ph (C : SquareHNFCode O) : Fin (C.r + 170) := ⟨C.r + 157, by omega⟩
/-- The length `n` of the vectors. -/
def nn (C : SquareHNFCode O) : Fin (C.r + 170) := ⟨C.r + 158, by omega⟩
/-- Constant one. -/
def one (C : SquareHNFCode O) : Fin (C.r + 170) := ⟨C.r + 159, by omega⟩
/-- Address scratch. -/
def tmp (C : SquareHNFCode O) : Fin (C.r + 170) := ⟨C.r + 160, by omega⟩

/-- **An integral basis of the integer span on the word RAM** (`spanBasis` through
`toHermiteOracle` of `SquareHNFOracle.toHNFOracle O`): the common denominator (`HNFDen`), the
table of `[intRows B | I]` (`HNFAug`), its Hermite normal form (`HNFW`), and the rank and the
basis vectors (`HNFOut`). -/
def program (C : SquareHNFCode O) : Code .standard (C.r + 170) :=
  .seq (.op (.copy (gD C HNFDen.pv) (pv C))) <|
  .seq (.op (.copy (gD C HNFDen.beta) (beta C))) <|
  .seq (.op (.copy (gD C HNFDen.half) (half C))) <|
  .seq (.op (.copy (gD C HNFDen.frontier) (frontier C))) <|
  .seq (HNFDen.program.rename (gD C)) <|
  .seq (.op (.copy (pd C) (gD C HNFDen.res))) <|
  .seq (.op (.copy (frontier C) (gD C HNFDen.frontier))) <|
  .seq (.op (.copy (gA C HNFAug.pv) (pv C))) <|
  .seq (.op (.copy (gA C HNFAug.pd) (pd C))) <|
  .seq (.op (.copy (gA C HNFAug.beta) (beta C))) <|
  .seq (.op (.copy (gA C HNFAug.half) (half C))) <|
  .seq (.op (.copy (gA C HNFAug.frontier) (frontier C))) <|
  .seq (HNFAug.program.rename (gA C)) <|
  .seq (.op (.copy (pt C) (gA C HNFAug.res))) <|
  .seq (.op (.copy (frontier C) (gA C HNFAug.frontier))) <|
  .seq (.op (.copy (gW C (HNFW.pa C)) (pt C))) <|
  .seq (.op (.copy (gW C (HNFW.beta C)) (beta C))) <|
  .seq (.op (.copy (gW C (HNFW.half C)) (half C))) <|
  .seq (.op (.copy (gW C (HNFW.frontier C)) (frontier C))) <|
  .seq ((HNFW.program C).rename (gW C)) <|
  .seq (.op (.copy (ph C) (gW C (HNFW.res C)))) <|
  .seq (.op (.copy (frontier C) (gW C (HNFW.frontier C)))) <|
  .seq (.op (.const (one C) 1)) <|
  .seq (.op (Op.bin .add (tmp C) (pv C) (one C))) <|
  .seq (.op (.load (nn C) (tmp C))) <|
  .seq (.op (.copy (gO C HNFOut.ph) (ph C))) <|
  .seq (.op (.copy (gO C HNFOut.pd) (pd C))) <|
  .seq (.op (.copy (gO C HNFOut.nn) (nn C))) <|
  .seq (.op (.copy (gO C HNFOut.beta) (beta C))) <|
  .seq (.op (.copy (gO C HNFOut.half) (half C))) <|
  .seq (.op (.copy (gO C HNFOut.frontier) (frontier C))) <|
  .seq (HNFOut.program.rename (gO C)) <|
  .seq (.op (.copy (res C) (gO C HNFOut.res))) <|
  .op (.copy (frontier C) (gO C HNFOut.frontier))

/-- The polynomial part of the instruction bound, for `m` vectors of length `n` and size `S`. -/
def polyTime (m n S : ℕ) : ℕ :=
  HNFDen.time m n S + HNFAug.time m n S + HNFOut.time m n (zBound m n S) + 60

/-- The polynomial part of the allocation. -/
def polyAlloc (m n S : ℕ) : ℕ :=
  HNFDen.alloc m n S + HNFAug.alloc m n S + HNFOut.alloc m n (zBound m n S)

/-- The instruction bound: `HNFW.time` at the actual argument `[intRows B | I]` (the contract's
bound at the actual call argument of the cited program plus a polynomial in the size of
`[intRows B | I]`), plus a polynomial in the dimensions and the size of `B`. -/
def time (C : SquareHNFCode O) {n : ℕ} (B : List (Vec n)) : ℕ :=
  HNFW.time C (augmentId (intRows B)) + polyTime B.length n (ratVecListSize B)

/-- The cells allocated at the frontier. -/
def alloc (C : SquareHNFCode O) {n : ℕ} (B : List (Vec n)) : ℕ :=
  HNFW.alloc C (augmentId (intRows B)) + polyAlloc B.length n (ratVecListSize B)

/-- **An integral basis of the integer span on the word RAM.** For the cited program `C` of [KB79]
(`SquareHNFCode O`), a list `B` of rational vectors of length `n` at `pv` below the frontier `f`
(`VecListAt`), the radix in `beta`, `w / 2` in `half`, and the largest address `f + alloc C B`
fitting a word, the program leaves in `res` the address of the list
`spanBasis (SquareHNFOracle.toHNFOracle O).toHermiteOracle B`, in `pd` that of the block of
`commonDen B` and in `pt` that of the table of `[intRows B | I]`, within `time C B` instructions.
Memory below `f` and the registers `beta`, `half`, `pv` are unchanged. -/
theorem exec (C : SquareHNFCode O) {w : ℕ} (hw : 2 ≤ w) (x : Data (C.r + 170)) {n f : ℕ}
    {B : List (Vec n)} (hbeta : x.regs (beta C) = radix w) (hhalf : x.regs (half C) = w / 2)
    (hf : x.regs (frontier C) = f) (hB : VecListAt w x.mem (x.regs (pv C)) B.get f)
    (hfit : Fits w (f + alloc C B)) :
    ∃ y, ExecWithin w (program C) x y (time C B) ∧
      VecListAt w y.mem (y.regs (res C))
        (spanBasis (SquareHNFOracle.toHNFOracle O).toHermiteOracle B).get (y.regs (frontier C)) ∧
      NatAt w y.mem (y.regs (pd C)) (commonDen B) (y.regs (frontier C)) ∧
      IntMatTableAt w y.mem (y.regs (pt C)) (augmentId (intRows B)) (y.regs (frontier C)) ∧
      f ≤ y.regs (frontier C) ∧ y.regs (frontier C) ≤ f + alloc C B ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs (beta C) = radix w ∧ y.regs (half C) = w / 2 ∧
      y.regs (pv C) = x.regs (pv C) := by
  obtain ⟨S, hS⟩ : ∃ S, ratVecListSize B = S := ⟨_, rfl⟩
  have hal : alloc C B = HNFW.alloc C (augmentId (intRows B)) + polyAlloc B.length n S := by
    rw [alloc, hS]
  have hti : time C B = HNFW.time C (augmentId (intRows B)) + polyTime B.length n S := by
    rw [time, hS]
  rw [hal] at hfit ⊢
  rw [hti]
  obtain ⟨pV, hpV⟩ : ∃ p, x.regs (pv C) = p := ⟨_, rfl⟩
  rw [hpV] at hB ⊢
  have hBsz := hB.1
  have hBn := hB.2.2.1
  have hb : ∀ a c, (B.get a c).num.natAbs ≤ 2 ^ S ∧ (B.get a c).den ≤ 2 ^ S :=
    fun a c => hS ▸ bits_le_ratVecListSize B a c
  have hinjW : (gW C).Injective := Fin.castLE_injective _
  have hinjD : (gD C).Injective := Fin.castLE_injective _
  have hinjA : (gA C).Injective := Fin.castLE_injective _
  have hinjO : (gO C).Injective := Fin.castLE_injective _
  have sW : ∀ (i : Fin (C.r + 150)) (q : Fin (C.r + 170)), C.r + 150 ≤ (q : ℕ) → gW C i ≠ q :=
    fun i q hq h => by
      have : ((gW C i : Fin (C.r + 170)) : ℕ) < C.r + 150 := i.2
      rw [h] at this; omega
  have sD : ∀ (i : Fin 51) (q : Fin (C.r + 170)), C.r + 150 ≤ (q : ℕ) → gD C i ≠ q :=
    fun i q hq h => by
      have : ((gD C i : Fin (C.r + 170)) : ℕ) < 51 := i.2
      rw [h] at this; omega
  have sA : ∀ (i : Fin 63) (q : Fin (C.r + 170)), C.r + 150 ≤ (q : ℕ) → gA C i ≠ q :=
    fun i q hq h => by
      have : ((gA C i : Fin (C.r + 170)) : ℕ) < 63 := i.2
      rw [h] at this; omega
  have sO : ∀ (i : Fin 80) (q : Fin (C.r + 170)), C.r + 150 ≤ (q : ℕ) → gO C i ≠ q :=
    fun i q hq h => by
      have : ((gO C i : Fin (C.r + 170)) : ℕ) < 80 := i.2
      rw [h] at this; omega
  have sWpv := fun i => sW i (pv C) (le_refl _)
  have sWbeta := fun i => sW i (beta C) (by simp [beta])
  have sWhalf := fun i => sW i (half C) (by simp [half])
  have sWfrontier := fun i => sW i (frontier C) (by simp [frontier])
  have sWres := fun i => sW i (res C) (by simp [res])
  have sWpd := fun i => sW i (pd C) (by simp [pd])
  have sWpt := fun i => sW i (pt C) (by simp [pt])
  have sWph := fun i => sW i (ph C) (by simp [ph])
  have sWnn := fun i => sW i (nn C) (by simp [nn])
  have sWone := fun i => sW i (one C) (by simp [one])
  have sWtmp := fun i => sW i (tmp C) (by simp [tmp])
  have sDpv := fun i => sD i (pv C) (le_refl _)
  have sDbeta := fun i => sD i (beta C) (by simp [beta])
  have sDhalf := fun i => sD i (half C) (by simp [half])
  have sDfrontier := fun i => sD i (frontier C) (by simp [frontier])
  have sDres := fun i => sD i (res C) (by simp [res])
  have sDpd := fun i => sD i (pd C) (by simp [pd])
  have sDpt := fun i => sD i (pt C) (by simp [pt])
  have sDph := fun i => sD i (ph C) (by simp [ph])
  have sDnn := fun i => sD i (nn C) (by simp [nn])
  have sDone := fun i => sD i (one C) (by simp [one])
  have sDtmp := fun i => sD i (tmp C) (by simp [tmp])
  have sApv := fun i => sA i (pv C) (le_refl _)
  have sAbeta := fun i => sA i (beta C) (by simp [beta])
  have sAhalf := fun i => sA i (half C) (by simp [half])
  have sAfrontier := fun i => sA i (frontier C) (by simp [frontier])
  have sAres := fun i => sA i (res C) (by simp [res])
  have sApd := fun i => sA i (pd C) (by simp [pd])
  have sApt := fun i => sA i (pt C) (by simp [pt])
  have sAph := fun i => sA i (ph C) (by simp [ph])
  have sAnn := fun i => sA i (nn C) (by simp [nn])
  have sAone := fun i => sA i (one C) (by simp [one])
  have sAtmp := fun i => sA i (tmp C) (by simp [tmp])
  have sOpv := fun i => sO i (pv C) (le_refl _)
  have sObeta := fun i => sO i (beta C) (by simp [beta])
  have sOhalf := fun i => sO i (half C) (by simp [half])
  have sOfrontier := fun i => sO i (frontier C) (by simp [frontier])
  have sOres := fun i => sO i (res C) (by simp [res])
  have sOpd := fun i => sO i (pd C) (by simp [pd])
  have sOpt := fun i => sO i (pt C) (by simp [pt])
  have sOph := fun i => sO i (ph C) (by simp [ph])
  have sOnn := fun i => sO i (nn C) (by simp [nn])
  have sOone := fun i => sO i (one C) (by simp [one])
  have sOtmp := fun i => sO i (tmp C) (by simp [tmp])
  have hfits : ∀ v, v ≤ f + (HNFW.alloc C (augmentId (intRows B)) + polyAlloc B.length n S) →
      Fits w v := fun v hv => hfit.of_le hv
  have h1 : Fits w 1 := hfits 1 (by omega)
  have hpv1 : Fits w (pV + 1) := hfits _ (by omega)
  unfold program
  -- the common denominator
  wram_exec [hpV, hbeta, hhalf, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have a₁ : x₁.regs (gD C HNFDen.beta) = radix w := by subst hx₁; wram_simp [hbeta]
  have a₂ : x₁.regs (gD C HNFDen.half) = w / 2 := by subst hx₁; wram_simp [hhalf]
  have a₃ : x₁.regs (gD C HNFDen.frontier) = f := by subst hx₁; wram_simp [hf]
  have a₄ : VecListAt w x₁.mem (x₁.regs (gD C HNFDen.pv)) B.get f := by
    have e : x₁.regs (gD C HNFDen.pv) = pV := by subst hx₁; wram_simp [hpV]
    rw [em₁, e]; exact hB
  have hfD : Fits w (f + HNFDen.alloc B.length n S) := hfits _ (by unfold polyAlloc; omega)
  wram_call (HNFDen.exec hw (x₁.comap (gD C)) (fun a c => (hb a c).2) a₁ a₂ a₃ a₄ hfD)
    renamed hinjD with y₁ ⟨⟨hden₁, hF₁₁, hF₁₂, hm₁, -, -, -⟩, hout₁⟩
  obtain ⟨F₁, hF₁⟩ : ∃ F, y₁.regs (gD C HNFDen.frontier) = F := ⟨_, rfl⟩
  obtain ⟨PD, hPD⟩ : ∃ p, y₁.regs (gD C HNFDen.res) = p := ⟨_, rfl⟩
  rw [hF₁, hPD] at hden₁
  rw [hF₁] at hF₁₁ hF₁₂
  have hfr₁ : ∀ q : Fin (C.r + 170), C.r + 150 ≤ (q : ℕ) → y₁.regs q = x₁.regs q :=
    fun q hq => hout₁ q fun j => sD j q hq
  have k₁pv : y₁.regs (pv C) = pV := by
    rw [hfr₁ _ (le_refl _)]; subst hx₁; wram_simp [hpV]
  have k₁beta : y₁.regs (beta C) = radix w := by
    rw [hfr₁ _ (by simp [beta])]; subst hx₁; wram_simp [hbeta]
  have k₁half : y₁.regs (half C) = w / 2 := by
    rw [hfr₁ _ (by simp [half])]; subst hx₁; wram_simp [hhalf]
  have hmx₁ : ∀ a < f, y₁.mem a = x.mem a := fun a ha => by rw [hm₁ a ha, em₁]
  -- the table of `[intRows B | I]`
  wram_exec [hPD, hF₁, k₁pv, k₁beta, k₁half]
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
  have b₁ : x₂.regs (gA C HNFAug.beta) = radix w := by subst hx₂; wram_simp [k₁beta]
  have b₂ : x₂.regs (gA C HNFAug.half) = w / 2 := by subst hx₂; wram_simp [k₁half]
  have b₃ : x₂.regs (gA C HNFAug.frontier) = F₁ := by subst hx₂; wram_simp [hF₁]
  have b₄ : VecListAt w x₂.mem (x₂.regs (gA C HNFAug.pv)) B.get F₁ := by
    have e : x₂.regs (gA C HNFAug.pv) = pV := by subst hx₂; wram_simp [k₁pv]
    rw [em₂, e]; exact vecListAt_mono (hB.mono_mem hmx₁) hF₁₁
  have b₅ : x₂.regs (gA C HNFAug.pd) = PD := by subst hx₂; wram_simp [hPD]
  have b₆ : NatAt w x₂.mem PD (famDen B.get) F₁ := by rw [em₂]; exact hden₁
  have hfA : Fits w (F₁ + HNFAug.alloc B.length n S) := hfits _ (by unfold polyAlloc; omega)
  wram_call (HNFAug.exec hw (x₂.comap (gA C)) hb b₁ b₂ b₃ b₄ b₅ b₆ hfA)
    renamed hinjA with y₂ ⟨⟨hres₂, htab₂, hF₂₁, hF₂₂, hm₂, -, -, -, -⟩, hout₂⟩
  obtain ⟨F₂, hF₂⟩ : ∃ F, y₂.regs (gA C HNFAug.frontier) = F := ⟨_, rfl⟩
  rw [hF₂] at htab₂ hF₂₁ hF₂₂
  have hfr₂ : ∀ q : Fin (C.r + 170), C.r + 150 ≤ (q : ℕ) → y₂.regs q = x₂.regs q :=
    fun q hq => hout₂ q fun j => sA j q hq
  have k₂pv : y₂.regs (pv C) = pV := by
    rw [hfr₂ _ (le_refl _)]; subst hx₂; wram_simp [k₁pv]
  have k₂beta : y₂.regs (beta C) = radix w := by
    rw [hfr₂ _ (by simp [beta])]; subst hx₂; wram_simp [k₁beta]
  have k₂half : y₂.regs (half C) = w / 2 := by
    rw [hfr₂ _ (by simp [half])]; subst hx₂; wram_simp [k₁half]
  have k₂pd : y₂.regs (pd C) = PD := by
    rw [hfr₂ _ (by simp [pd])]; subst hx₂; wram_simp [hPD]
  have hmx₂ : ∀ a < F₁, y₂.mem a = y₁.mem a := fun a ha => by rw [hm₂ a ha, em₂]
  -- the Hermite normal form of `[intRows B | I]`
  wram_exec [hres₂, hF₂, k₂beta, k₂half]
  refine WP.name fun x₃ hx₃ => ?_
  have em₃ : x₃.mem = y₂.mem := by subst hx₃; rfl
  have c₁ : x₃.regs (gW C (HNFW.beta C)) = radix w := by subst hx₃; wram_simp [k₂beta]
  have c₂ : x₃.regs (gW C (HNFW.half C)) = w / 2 := by subst hx₃; wram_simp [k₂half]
  have c₃ : x₃.regs (gW C (HNFW.frontier C)) = F₂ := by subst hx₃; wram_simp [hF₂]
  have c₄ : IntMatTableAt w x₃.mem (x₃.regs (gW C (HNFW.pa C))) (augmentId (intRows B)) F₂ := by
    have e : x₃.regs (gW C (HNFW.pa C)) = F₁ + 5 := by subst hx₃; wram_simp [hres₂]
    rw [em₃, e]; exact htab₂
  have hfW : Fits w (F₂ + HNFW.alloc C (augmentId (intRows B))) := hfits _ (by
    unfold polyAlloc at *; omega)
  wram_call (HNFW.exec C hw (x₃.comap (gW C)) c₁ c₂ c₃ c₄ hfW)
    renamed hinjW with y₃ ⟨⟨hhnf₃, hF₃₁, hF₃₂, hm₃, -, -, -⟩, hout₃⟩
  obtain ⟨PH, hPH⟩ : ∃ p, y₃.regs (gW C (HNFW.res C)) = p := ⟨_, rfl⟩
  obtain ⟨F₃, hF₃⟩ : ∃ F, y₃.regs (gW C (HNFW.frontier C)) = F := ⟨_, rfl⟩
  rw [hPH, hF₃] at hhnf₃
  rw [hF₃] at hF₃₁ hF₃₂
  have hfr₃ : ∀ q : Fin (C.r + 170), C.r + 150 ≤ (q : ℕ) → y₃.regs q = x₃.regs q :=
    fun q hq => hout₃ q fun j => sW j q hq
  have k₃pv : y₃.regs (pv C) = pV := by
    rw [hfr₃ _ (le_refl _)]; subst hx₃; wram_simp [k₂pv]
  have k₃beta : y₃.regs (beta C) = radix w := by
    rw [hfr₃ _ (by simp [beta])]; subst hx₃; wram_simp [k₂beta]
  have k₃half : y₃.regs (half C) = w / 2 := by
    rw [hfr₃ _ (by simp [half])]; subst hx₃; wram_simp [k₂half]
  have k₃pd : y₃.regs (pd C) = PD := by
    rw [hfr₃ _ (by simp [pd])]; subst hx₃; wram_simp [k₂pd]
  have k₃pt : y₃.regs (pt C) = F₁ + 5 := by
    rw [hfr₃ _ (by simp [pt])]; subst hx₃; wram_simp [hres₂]
  have hmx₃ : ∀ a < F₂, y₃.mem a = y₂.mem a := fun a ha => by rw [hm₃ a ha, em₃]
  have hn₃ : y₃.mem (pV + 1) = n := by
    rw [hmx₃ _ (by omega), hmx₂ _ (by omega), hmx₁ _ (by omega)]; exact hBn
  -- the rank and the basis vectors
  wram_exec [hPH, hF₃, k₃pv, hn₃, k₃pd, k₃beta, k₃half]
  refine WP.name fun x₄ hx₄ => ?_
  have em₄ : x₄.mem = y₃.mem := by subst hx₄; rfl
  have d₁ : x₄.regs (gO C HNFOut.beta) = radix w := by subst hx₄; wram_simp [k₃beta]
  have d₂ : x₄.regs (gO C HNFOut.half) = w / 2 := by subst hx₄; wram_simp [k₃half]
  have d₃ : x₄.regs (gO C HNFOut.frontier) = F₃ := by subst hx₄; wram_simp [hF₃]
  have d₄ : IntMatTableAt w x₄.mem (x₄.regs (gO C HNFOut.ph))
      ((SquareHNFOracle.toHNFOracle O).run (augmentId (intRows B))) F₃ := by
    have e : x₄.regs (gO C HNFOut.ph) = PH := by subst hx₄; wram_simp [hPH]
    rw [em₄, e]; exact hhnf₃
  have d₅ : x₄.regs (gO C HNFOut.pd) = PD := by subst hx₄; wram_simp [k₃pd]
  have d₆ : NatAt w x₄.mem PD (famDen B.get) F₃ := by
    rw [em₄]
    exact (hden₁.mono_mem fun a ha => by rw [hmx₃ a (by omega), hmx₂ a ha]).mono (by omega)
  have d₇ : x₄.regs (gO C HNFOut.nn) = n := by subst hx₄; wram_simp [k₃pv, hn₃]
  have hZ := run_natAbs_le (SquareHNFOracle.toHNFOracle O) hb
  have hdZ : famDen B.get ≤ zBound B.length n S := famDen_le_zBound fun a c => (hb a c).2
  have hfO : Fits w (F₃ + HNFOut.alloc B.length n (zBound B.length n S)) := hfits _ (by
    unfold polyAlloc at *; omega)
  wram_call (HNFOut.exec hw (x₄.comap (gO C)) hZ hdZ (famDen_pos _) d₁ d₂ d₃ d₄ d₅ d₆ d₇ hfO)
    renamed hinjO with y₄ ⟨⟨hlist₄, hF₄₁, hF₄₂, hm₄, -, -, -, -, -⟩, hout₄⟩
  obtain ⟨PR, hPR⟩ : ∃ p, y₄.regs (gO C HNFOut.res) = p := ⟨_, rfl⟩
  obtain ⟨F₄, hF₄⟩ : ∃ F, y₄.regs (gO C HNFOut.frontier) = F := ⟨_, rfl⟩
  rw [hPR, hF₄] at hlist₄
  rw [hF₄] at hF₄₁ hF₄₂
  have hfr₄ : ∀ q : Fin (C.r + 170), C.r + 150 ≤ (q : ℕ) → y₄.regs q = x₄.regs q :=
    fun q hq => hout₄ q fun j => sO j q hq
  have k₄pv : y₄.regs (pv C) = pV := by
    rw [hfr₄ _ (le_refl _)]; subst hx₄; wram_simp [k₃pv]
  have k₄beta : y₄.regs (beta C) = radix w := by
    rw [hfr₄ _ (by simp [beta])]; subst hx₄; wram_simp [k₃beta]
  have k₄half : y₄.regs (half C) = w / 2 := by
    rw [hfr₄ _ (by simp [half])]; subst hx₄; wram_simp [k₃half]
  have k₄pd : y₄.regs (pd C) = PD := by
    rw [hfr₄ _ (by simp [pd])]; subst hx₄; wram_simp [k₃pd]
  have k₄pt : y₄.regs (pt C) = F₁ + 5 := by
    rw [hfr₄ _ (by simp [pt])]; subst hx₄; wram_simp [k₃pt]
  have hmx₄ : ∀ a < F₃, y₄.mem a = y₃.mem a := fun a ha => by rw [hm₄ a ha, em₄]
  wram_exec [hPR, hF₄]
  refine ⟨by unfold polyTime; omega, ?_, ?_, ?_, by wram_simp; omega,
    by wram_simp; unfold polyAlloc at *; omega, fun a ha => ?_, by wram_simp [k₄beta],
    by wram_simp [k₄half], by wram_simp [k₄pv]⟩
  · wram_simp
    rw [spanBasis_toHermiteOracle]
    exact vecListAt_ofFn hlist₄
  · wram_simp [k₄pd]
    exact (hden₁.mono_mem fun a ha => by
      rw [hmx₄ a (by omega), hmx₃ a (by omega), hmx₂ a ha]).mono (by omega)
  · wram_simp [k₄pt]
    exact (htab₂.mono_mem fun a ha => by rw [hmx₄ a (by omega), hmx₃ a ha]).mono (by omega)
  · wram_simp
    rw [hmx₄ a (by omega), hmx₃ a (by omega), hmx₂ a (by omega), hmx₁ a ha]

/-- `SpanBasisW.exec` on renamed registers. -/
theorem exec_rename (C : SquareHNFCode O) {r w : ℕ} (g : Fin (C.r + 170) → Fin r)
    (hg : g.Injective) (hw : 2 ≤ w) (x : Data r) {n f : ℕ} {B : List (Vec n)}
    (hbeta : x.regs (g (beta C)) = radix w) (hhalf : x.regs (g (half C)) = w / 2)
    (hf : x.regs (g (frontier C)) = f) (hB : VecListAt w x.mem (x.regs (g (pv C))) B.get f)
    (hfit : Fits w (f + alloc C B)) :
    ∃ y, ExecWithin w ((program C).rename g) x y (time C B) ∧
      VecListAt w y.mem (y.regs (g (res C)))
        (spanBasis (SquareHNFOracle.toHNFOracle O).toHermiteOracle B).get
        (y.regs (g (frontier C))) ∧
      NatAt w y.mem (y.regs (g (pd C))) (commonDen B) (y.regs (g (frontier C))) ∧
      IntMatTableAt w y.mem (y.regs (g (pt C))) (augmentId (intRows B))
        (y.regs (g (frontier C))) ∧
      f ≤ y.regs (g (frontier C)) ∧ y.regs (g (frontier C)) ≤ f + alloc C B ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs (g (beta C)) = radix w ∧
      y.regs (g (half C)) = w / 2 ∧ y.regs (g (pv C)) = x.regs (g (pv C)) ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec C hw (x.comap g) hbeta hhalf hf hB hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, hframe⟩

end SpanBasisW

end SingleExponentialLIP.WordRAM

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword Cslib.LinearAlgebra Algorithm
open scoped Matrix

/-! ### The leading columns of an integer table: `HNFPre` -/

namespace HNFPre

/-- Input: the address of the table (preserved). -/
abbrev pt : Fin 40 := 20
/-- Input: the number `n` of leading columns (preserved). -/
abbrev nn : Fin 40 := 21
/-- The frontier. -/
abbrev frontier : Fin 40 := 22
/-- Output: the address of the new table. -/
abbrev res : Fin 40 := 23
/-- Constant one. -/
abbrev one : Fin 40 := 24
/-- Constant two. -/
abbrev two : Fin 40 := 25
/-- The number `m` of rows. -/
abbrev mm : Fin 40 := 26
/-- The number of columns of the input table. -/
abbrev nc : Fin 40 := 27
/-- The row counter. -/
abbrev ii : Fin 40 := 28
/-- The column counter. -/
abbrev jj : Fin 40 := 29
/-- The first pointer cell of the new table. -/
abbrev tbase : Fin 40 := 30
/-- The first pointer cell of the input table. -/
abbrev sbase : Fin 40 := 31
/-- Scratch. -/
abbrev tmp : Fin 40 := 32
/-- Address scratch. -/
abbrev addr : Fin 40 := 33
/-- The pointer copied. -/
abbrev v : Fin 40 := 34

/-- Copy the pointer of entry `(i, j)`. -/
def cellBody : Code .standard 40 := ram[
  tmp ← ii * nc; tmp ← tmp + jj; addr ← sbase + tmp; v ← *addr;
  tmp ← ii * nn; tmp ← tmp + jj; addr ← tbase + tmp; *addr ← v; jj ← jj + one ]

/-- The loop over the leading columns of a row. -/
def cellLoop : Code .standard 40 := .loop (.lt jj nn) cellBody

/-- One row. -/
def rowBody : Code .standard 40 := ram[ jj ← #0; ⟪cellLoop⟫; ii ← ii + one ]

/-- The loop over the rows. -/
def rowsLoop : Code .standard 40 := .loop (.lt ii mm) rowBody

/-- **The leading columns of an integer table**: the header of an `m × n` table at the frontier,
then the pointers of the first `n` columns of each row of the input (the integers are shared). -/
def program : Code .standard 40 := ram[
  one ← #1; two ← #2; mm ← *pt; addr ← pt + one; nc ← *addr; sbase ← pt + two;
  res ← frontier; *res ← mm; addr ← res + one; *addr ← nn; tbase ← res + two;
  tmp ← mm * nn; frontier ← tbase + tmp; ii ← #0; ⟪rowsLoop⟫ ]

/-- The instruction bound of `program`. -/
def time (m n : ℕ) : ℕ := m * (n * 11 + 6) + 20

/-- The cells allocated by `program`. -/
def alloc (m n : ℕ) : ℕ := 2 + m * n

/-- The registers written by the loop over the columns. -/
def cellRegs : List (Fin 40) := [tmp, addr, v, jj]

/-- The invariant of the loop over the columns of row `i`. -/
def CellInv (m n pT f i : ℕ) (M₀ : ℕ → ℕ) (x₀ : Data 40) (j : ℕ) (y : Data 40) : Prop :=
  (∀ q : Fin 40, q ∉ cellRegs → y.regs q = x₀.regs q) ∧ (∀ a < f, y.mem a = M₀ a) ∧
    y.mem f = m ∧ y.mem (f + 1) = n ∧
    ∀ i' j', j' < n → (i' < i ∨ i' = i ∧ j' < j) →
      y.mem (f + 2 + (i' * n + j')) = M₀ (pT + 2 + (i' * (n + m) + j'))

private theorem cell_step {w m n pT f i : ℕ} {M₀ : ℕ → ℕ} {x₀ : Data 40} (hi : i < m)
    (hx₀ii : x₀.regs ii = i) (hx₀nc : x₀.regs nc = n + m) (hx₀nn : x₀.regs nn = n)
    (hx₀sb : x₀.regs sbase = pT + 2) (hx₀tb : x₀.regs tbase = f + 2) (hx₀one : x₀.regs one = 1)
    (hsz : pT + 2 + m * (n + m) ≤ f) (hfit : Fits w (f + 2 + m * n)) (y : Data 40)
    (hy : CellInv m n pT f i M₀ x₀ (y.regs jj) y) (hj : y.regs jj < n) :
    ∃ z, ExecWithin w cellBody y z 9 ∧ CellInv m n pT f i M₀ x₀ (y.regs jj + 1) z ∧
      z.regs jj = y.regs jj + 1 := by
  obtain ⟨hfz, hyM, hyf, hyf1, hdone⟩ := hy
  obtain ⟨jv, hjv⟩ : ∃ v, y.regs jj = v := ⟨_, rfl⟩
  rw [hjv] at hj hdone ⊢
  have hyii : y.regs ii = i := (hfz ii (by decide)).trans hx₀ii
  have hync : y.regs nc = n + m := (hfz nc (by decide)).trans hx₀nc
  have hynn : y.regs nn = n := (hfz nn (by decide)).trans hx₀nn
  have hysb : y.regs sbase = pT + 2 := (hfz sbase (by decide)).trans hx₀sb
  have hytb : y.regs tbase = f + 2 := (hfz tbase (by decide)).trans hx₀tb
  have hyone : y.regs one = 1 := (hfz one (by decide)).trans hx₀one
  have hs : i * (n + m) + jv < m * (n + m) := rowMajor_lt hi (by omega)
  have ht : i * n + jv < m * n := rowMajor_lt hi hj
  have hfit' : Fits w f := hfit.of_le (by omega)
  have h₁ : Fits w (i * (n + m)) := hfit'.of_le (by omega)
  have h₂ : Fits w (i * (n + m) + jv) := hfit'.of_le (by omega)
  have h₃ : Fits w (pT + 2 + (i * (n + m) + jv)) := hfit'.of_le (by omega)
  have h₄ : Fits w (i * n) := hfit.of_le (by omega)
  have h₅ : Fits w (i * n + jv) := hfit.of_le (by omega)
  have h₆ : Fits w (f + 2 + (i * n + jv)) := hfit.of_le (by omega)
  have h₇ : Fits w (jv + 1) := hfit.of_le (by omega)
  have hrd : y.mem (pT + 2 + (i * (n + m) + jv)) = M₀ (pT + 2 + (i * (n + m) + jv)) :=
    hyM _ (by omega)
  unfold cellBody
  wram_exec [hyii, hync, hjv, hysb, hrd, hynn, hytb, hyone]
  refine ⟨⟨fun q hq => ?_, fun a ha => ?_, ?_, ?_, fun i' j' hj' hlex => ?_⟩, by wram_simp⟩
  · have hq' := hq
    simp only [cellRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hq'
    obtain ⟨b₁, b₂, b₃, b₄⟩ := hq'
    wram_simp
    exact hfz q hq
  · wram_simp
    exact hyM a ha
  · wram_simp
    exact hyf
  · wram_simp
    exact hyf1
  · by_cases hcur : i' = i ∧ j' = jv
    · obtain ⟨h1, h2⟩ := hcur
      subst h1 h2
      wram_simp
    · have hor : i ≠ i' ∨ jv ≠ j' := by
        by_cases h : i = i'
        · exact Or.inr fun h' => hcur ⟨h.symm, h'.symm⟩
        · exact Or.inl h
      have hne : f + 2 + (i * n + jv) ≠ f + 2 + (i' * n + j') := by
        have := rowMajor_ne (l := n) (i := i) (i' := i') hj hj' hor
        omega
      have hlex' : i' < i ∨ i' = i ∧ j' < jv := by omega
      wram_simp
      exact hdone i' j' hj' hlex'

/-- The loop over the columns of row `i`. -/
private theorem cells_exec {w m n pT f i : ℕ} {M₀ : ℕ → ℕ} (x : Data 40) (hi : i < m)
    (hii : x.regs ii = i) (hnc : x.regs nc = n + m) (hnn : x.regs nn = n)
    (hsb : x.regs sbase = pT + 2) (htb : x.regs tbase = f + 2) (hone : x.regs one = 1)
    (hjj : x.regs jj = 0) (hsz : pT + 2 + m * (n + m) ≤ f) (hfit : Fits w (f + 2 + m * n))
    (hx : CellInv m n pT f i M₀ x 0 x) :
    ∃ y, ExecWithin w cellLoop x y (n * 11 + 2) ∧ CellInv m n pT f i M₀ x n y := by
  obtain ⟨y, hy, hyI, -⟩ := ExecWithin.loop_count (w := w) (index := jj) (limit := nn) (N := n)
    (T := 9) (body := cellBody) (x := x)
    (fun j y => CellInv m n pT f i M₀ x j y)
    (fun y hy => (hy.1 nn (by decide)).trans hnn)
    (fun y hy hj => cell_step hi hii hnc hnn hsb htb hone hsz hfit y hy hj)
    (by omega) (by rw [hjj]; exact hx)
  rw [hjj, Nat.sub_zero] at hy
  exact ⟨y, hy.mono (by omega), hyI⟩

/-- The registers written by the loop over the rows. -/
def rowRegs : List (Fin 40) := [tmp, addr, v, jj, ii]

/-- The invariant of the loop over the rows. -/
def RowsInv (m n pT f : ℕ) (M₀ : ℕ → ℕ) (x₀ : Data 40) (i : ℕ) (y : Data 40) : Prop :=
  (∀ q : Fin 40, q ∉ rowRegs → y.regs q = x₀.regs q) ∧ (∀ a < f, y.mem a = M₀ a) ∧
    y.mem f = m ∧ y.mem (f + 1) = n ∧
    ∀ i' j', j' < n → i' < i →
      y.mem (f + 2 + (i' * n + j')) = M₀ (pT + 2 + (i' * (n + m) + j'))

private theorem row_step {w m n pT f : ℕ} {M₀ : ℕ → ℕ} {x₀ : Data 40}
    (hx₀nc : x₀.regs nc = n + m) (hx₀nn : x₀.regs nn = n) (hx₀sb : x₀.regs sbase = pT + 2)
    (hx₀tb : x₀.regs tbase = f + 2) (hx₀one : x₀.regs one = 1)
    (hsz : pT + 2 + m * (n + m) ≤ f) (hfit : Fits w (f + 2 + m * n)) (y : Data 40)
    (hy : RowsInv m n pT f M₀ x₀ (y.regs ii) y) (hi : y.regs ii < m) :
    ∃ z, ExecWithin w rowBody y z (n * 11 + 4) ∧ RowsInv m n pT f M₀ x₀ (y.regs ii + 1) z ∧
      z.regs ii = y.regs ii + 1 := by
  obtain ⟨hfz, hyM, hyf, hyf1, hdone⟩ := hy
  obtain ⟨iv, hiv⟩ : ∃ v, y.regs ii = v := ⟨_, rfl⟩
  rw [hiv] at hi hdone ⊢
  have hync : y.regs nc = n + m := (hfz nc (by decide)).trans hx₀nc
  have hynn : y.regs nn = n := (hfz nn (by decide)).trans hx₀nn
  have hysb : y.regs sbase = pT + 2 := (hfz sbase (by decide)).trans hx₀sb
  have hytb : y.regs tbase = f + 2 := (hfz tbase (by decide)).trans hx₀tb
  have hyone : y.regs one = 1 := (hfz one (by decide)).trans hx₀one
  have hmm : m ≤ m * (n + m) := Nat.le_mul_of_pos_right _ (by omega)
  have h₁ : Fits w (iv + 1) := hfit.of_le (by omega)
  unfold rowBody
  wram_exec
  refine WP.name fun y₁ hy₁ => ?_
  have e : y₁.regs ii = iv ∧ y₁.regs nc = n + m ∧ y₁.regs nn = n ∧
      y₁.regs sbase = pT + 2 ∧ y₁.regs tbase = f + 2 ∧ y₁.regs one = 1 ∧ y₁.regs jj = 0 ∧
      y₁.mem = y.mem := by
    subst hy₁
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, by wram_simp, rfl⟩ <;>
      wram_simp [hiv, hync, hynn, hysb, hytb, hyone]
  obtain ⟨e₁, e₂, e₃, e₄, e₅, e₆, e₇, e₈⟩ := e
  have hI : CellInv m n pT f iv M₀ y₁ 0 y₁ :=
    ⟨fun _ _ => rfl, fun a ha => by rw [e₈]; exact hyM a ha, by rw [e₈]; exact hyf,
      by rw [e₈]; exact hyf1, fun i' j' hj' hlex => by rw [e₈]; exact hdone i' j' hj' (by omega)⟩
  wram_call (cells_exec y₁ hi e₁ e₂ e₃ e₄ e₅ e₆ e₇ hsz hfit hI) with y₂ hI₂
  obtain ⟨hfz₂, hM₂, hf₂, hf₂1, hdone₂⟩ := hI₂
  have k₂ii : y₂.regs ii = iv := (hfz₂ ii (by decide)).trans e₁
  have k₂one : y₂.regs one = 1 := (hfz₂ one (by decide)).trans e₆
  wram_exec [k₂ii, k₂one]
  refine ⟨⟨fun q hq => ?_, fun a ha => ?_, ?_, ?_, fun i' j' hj' hi' => ?_⟩, by wram_simp⟩
  · have hq' := hq
    simp only [rowRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hq'
    obtain ⟨b₁, b₂, b₃, b₄, b₅⟩ := hq'
    have hc : q ∉ cellRegs := by
      simp only [cellRegs, List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨b₁, b₂, b₃, b₄⟩
    have h1 : y₁.regs q = y.regs q := by subst hy₁; wram_simp
    wram_simp
    rw [hfz₂ q hc, h1]
    exact hfz q hq
  · wram_simp
    exact hM₂ a ha
  · wram_simp
    exact hf₂
  · wram_simp
    exact hf₂1
  · wram_simp
    exact hdone₂ i' j' hj' (by omega)

/-- The loop over the rows. -/
private theorem rows_exec {w m n pT f : ℕ} {M₀ : ℕ → ℕ} (x : Data 40)
    (hnc : x.regs nc = n + m) (hnn : x.regs nn = n) (hsb : x.regs sbase = pT + 2)
    (htb : x.regs tbase = f + 2) (hone : x.regs one = 1) (hmm : x.regs mm = m)
    (hii : x.regs ii = 0) (hsz : pT + 2 + m * (n + m) ≤ f) (hfit : Fits w (f + 2 + m * n))
    (hx : RowsInv m n pT f M₀ x 0 x) :
    ∃ y, ExecWithin w rowsLoop x y (m * (n * 11 + 6) + 2) ∧ RowsInv m n pT f M₀ x m y := by
  obtain ⟨y, hy, hyI, -⟩ := ExecWithin.loop_count (w := w) (index := ii) (limit := mm) (N := m)
    (T := n * 11 + 4) (body := rowBody) (x := x)
    (fun i y => RowsInv m n pT f M₀ x i y)
    (fun y hy => (hy.1 mm (by decide)).trans hmm)
    (fun y hy hi => row_step hnc hnn hsb htb hone hsz hfit y hy hi)
    (by omega) (by rw [hii]; exact hx)
  rw [hii, Nat.sub_zero] at hy
  have ht : n * 11 + 4 + 2 = n * 11 + 6 := rfl
  rw [ht] at hy
  exact ⟨y, hy, hyI⟩

/-- **The leading columns of an integer table on the word RAM.** For the table of an integer
matrix `M : m × (n + m)` at `pt` below the frontier `f` and `n` in `nn`, the program writes the
table of its first `n` columns at `f` (sharing the integers of `M`), within `time m n`
instructions, advancing the frontier by `alloc m n`. -/
theorem exec {w : ℕ} (x : Data 40) {m n f : ℕ} {M : Matrix (Fin m) (Fin (n + m)) ℤ}
    (hf : x.regs frontier = f) (hM : IntMatTableAt w x.mem (x.regs pt) M f)
    (hnn : x.regs nn = n) (hfit : Fits w (f + alloc m n)) :
    ∃ y, ExecWithin w program x y (time m n) ∧ y.regs res = f ∧
      IntMatTableAt w y.mem f (M.submatrix id (Fin.castAdd m)) (y.regs frontier) ∧
      y.regs frontier = f + alloc m n ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs pt = x.regs pt ∧ y.regs nn = n := by
  obtain ⟨pT, hpT⟩ : ∃ p, x.regs pt = p := ⟨_, rfl⟩
  rw [hpT] at hM ⊢
  obtain ⟨hMsz, hMm, hMn, hMcell⟩ := intMatTableAt_iff.1 hM
  unfold alloc at hfit ⊢
  unfold time
  have hfit' : Fits w (f + 2 + m * n) := hfit.of_le (by omega)
  have h₁ : Fits w (pT + 1) := hfit.of_le (by omega)
  have h₂ : Fits w (pT + 2) := hfit.of_le (by omega)
  have h₃ : Fits w (f + 1) := hfit.of_le (by omega)
  have h₄ : Fits w (f + 2) := hfit.of_le (by omega)
  have h₅ : Fits w (m * n) := hfit.of_le (by omega)
  unfold program
  wram_exec [hpT, hMm, hMn, hf, hnn]
  refine WP.name fun y₁ hy₁ => ?_
  have e : y₁.regs nc = n + m ∧ y₁.regs nn = n ∧ y₁.regs sbase = pT + 2 ∧
      y₁.regs tbase = f + 2 ∧ y₁.regs one = 1 ∧ y₁.regs mm = m ∧ y₁.regs ii = 0 ∧
      y₁.regs res = f ∧ y₁.regs frontier = f + 2 + m * n ∧ y₁.regs pt = pT := by
    subst hy₁
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> wram_simp [hpT, hMm, hMn, hf, hnn]
  obtain ⟨e₁, e₂, e₃, e₄, e₅, e₆, e₇, e₈, e₉, e₁₀⟩ := e
  have em : ∀ a < f, y₁.mem a = x.mem a := by
    intro a ha
    subst hy₁
    wram_simp
  have em₂ : y₁.mem f = m := by subst hy₁; wram_simp [hMm]
  have em₃ : y₁.mem (f + 1) = n := by subst hy₁; wram_simp [hnn]
  have hI : RowsInv m n pT f x.mem y₁ 0 y₁ :=
    ⟨fun _ _ => rfl, em, em₂, em₃, fun _ _ _ h => absurd h (Nat.not_lt_zero _)⟩
  wram_call (rows_exec y₁ e₁ e₂ e₃ e₄ e₅ e₆ e₇ hMsz hfit' hI) with y₂ hI₂
  obtain ⟨hfz₂, hM₂, hf₂, hf₂1, hdone₂⟩ := hI₂
  have k₂res : y₂.regs res = f := (hfz₂ res (by decide)).trans e₈
  have k₂fr : y₂.regs frontier = f + 2 + m * n := (hfz₂ frontier (by decide)).trans e₉
  have k₂pt : y₂.regs pt = pT := (hfz₂ pt (by decide)).trans e₁₀
  have k₂nn : y₂.regs nn = n := (hfz₂ nn (by decide)).trans e₂
  refine ⟨by omega, k₂res, ?_, by omega, hM₂, k₂pt, k₂nn⟩
  rw [intMatTableAt_iff, k₂fr]
  refine ⟨by omega, hf₂, hf₂1, fun i j => ?_⟩
  rw [hdone₂ i j j.2 i.2]
  have hc := hMcell i (Fin.castAdd m j)
  simp only [Fin.val_castAdd] at hc
  exact (hc.mono_mem hM₂).mono (by omega)

/-- `HNFPre.exec` on renamed registers. -/
theorem exec_rename {r w : ℕ} (g : Fin 40 → Fin r) (hg : g.Injective) (x : Data r)
    {m n f : ℕ} {M : Matrix (Fin m) (Fin (n + m)) ℤ} (hf : x.regs (g frontier) = f)
    (hM : IntMatTableAt w x.mem (x.regs (g pt)) M f) (hnn : x.regs (g nn) = n)
    (hfit : Fits w (f + alloc m n)) :
    ∃ y, ExecWithin w (program.rename g) x y (time m n) ∧ y.regs (g res) = f ∧
      IntMatTableAt w y.mem f (M.submatrix id (Fin.castAdd m)) (y.regs (g frontier)) ∧
      y.regs (g frontier) = f + alloc m n ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs (g pt) = x.regs (g pt) ∧ y.regs (g nn) = n ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec (x.comap g) hf hM hnn hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, hframe⟩

end HNFPre

/-! ### Clearing denominators on the word RAM: `IntRowsW` -/

namespace IntRowsW

/-- The bank of `HNFDen.program` (registers `0, …, 50`). -/
abbrev gD : Fin 51 → Fin 100 := natBank (by norm_num)
/-- The bank of `HNFAug.program` (registers `0, …, 62`). -/
abbrev gA : Fin 63 → Fin 100 := natBank (by norm_num)
/-- The bank of `HNFPre.program` (registers `0, …, 39`). -/
abbrev gP : Fin 40 → Fin 100 := natBank (by norm_num)
/-- Input: the address of the list `B` (preserved). -/
abbrev pv : Fin 100 := 70
/-- The radix (preserved). -/
abbrev beta : Fin 100 := 71
/-- The half width `w / 2` (preserved). -/
abbrev half : Fin 100 := 72
/-- The frontier. -/
abbrev frontier : Fin 100 := 73
/-- Output: the address of the table of `intRows B`. -/
abbrev res : Fin 100 := 74
/-- Output: the address of the block of `commonDen B`. -/
abbrev pd : Fin 100 := 75
/-- The address of the table of `[intRows B | I]`. -/
abbrev pt : Fin 100 := 76
/-- The length `n` of the vectors. -/
abbrev nn : Fin 100 := 77
/-- Constant one. -/
abbrev one : Fin 100 := 78
/-- Address scratch. -/
abbrev tmp : Fin 100 := 79

/-- **`commonDen` and `intRows` on the word RAM**: the common denominator (`HNFDen`), the table
of `[intRows B | I]` (`HNFAug`) and its first `n` columns (`HNFPre`). -/
def program : Code .standard 100 :=
  .seq (.op (.copy (gD HNFDen.pv) pv)) <|
  .seq (.op (.copy (gD HNFDen.beta) beta)) <|
  .seq (.op (.copy (gD HNFDen.half) half)) <|
  .seq (.op (.copy (gD HNFDen.frontier) frontier)) <|
  .seq (HNFDen.program.rename gD) <|
  .seq (.op (.copy pd (gD HNFDen.res))) <|
  .seq (.op (.copy frontier (gD HNFDen.frontier))) <|
  .seq (.op (.copy (gA HNFAug.pv) pv)) <|
  .seq (.op (.copy (gA HNFAug.pd) pd)) <|
  .seq (.op (.copy (gA HNFAug.beta) beta)) <|
  .seq (.op (.copy (gA HNFAug.half) half)) <|
  .seq (.op (.copy (gA HNFAug.frontier) frontier)) <|
  .seq (HNFAug.program.rename gA) <|
  .seq (.op (.copy pt (gA HNFAug.res))) <|
  .seq (.op (.copy frontier (gA HNFAug.frontier))) <|
  .seq (.op (.const one 1)) <|
  .seq (.op (Op.bin .add tmp pv one)) <|
  .seq (.op (.load nn tmp)) <|
  .seq (.op (.copy (gP HNFPre.pt) pt)) <|
  .seq (.op (.copy (gP HNFPre.nn) nn)) <|
  .seq (.op (.copy (gP HNFPre.frontier) frontier)) <|
  .seq (HNFPre.program.rename gP) <|
  .seq (.op (.copy res (gP HNFPre.res))) <|
  .op (.copy frontier (gP HNFPre.frontier))

/-- The instruction bound, for `m` vectors of length `n` and size `S`. -/
def time (m n S : ℕ) : ℕ := HNFDen.time m n S + HNFAug.time m n S + HNFPre.time m n + 30

/-- The cells allocated at the frontier. -/
def alloc (m n S : ℕ) : ℕ := HNFDen.alloc m n S + HNFAug.alloc m n S + HNFPre.alloc m n

/-- The first `m` columns of `[A | I]` are `A`. -/
theorem submatrix_augmentId {k m : ℕ} (A : Matrix (Fin k) (Fin m) ℤ) :
    (augmentId A).submatrix id (Fin.castAdd k) = A := by
  ext i j
  rw [Matrix.submatrix_apply, id, augmentId_castAdd]

/-- **`commonDen` on the word RAM**: `HNFDen.exec` for a list `B`, at its size. -/
theorem commonDen_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 51) {n f : ℕ} {B : List (Vec n)}
    (hbeta : x.regs HNFDen.beta = radix w) (hhalf : x.regs HNFDen.half = w / 2)
    (hf : x.regs HNFDen.frontier = f) (hB : VecListAt w x.mem (x.regs HNFDen.pv) B.get f)
    (hfit : Fits w (f + HNFDen.alloc B.length n (SpanBasisW.ratVecListSize B))) :
    ∃ y, ExecWithin w HNFDen.program x y
        (HNFDen.time B.length n (SpanBasisW.ratVecListSize B)) ∧
      NatAt w y.mem (y.regs HNFDen.res) (commonDen B) (y.regs HNFDen.frontier) ∧
      f ≤ y.regs HNFDen.frontier ∧
      y.regs HNFDen.frontier ≤ f + HNFDen.alloc B.length n (SpanBasisW.ratVecListSize B) ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs HNFDen.beta = radix w ∧
      y.regs HNFDen.half = w / 2 ∧ y.regs HNFDen.pv = x.regs HNFDen.pv :=
  HNFDen.exec hw x (fun a c => (SpanBasisW.bits_le_ratVecListSize B a c).2) hbeta hhalf hf hB
    hfit

/-- **`intRows` and `commonDen` on the word RAM.** For a list `B` of rational vectors of length
`n` at `pv` below the frontier `f` (`VecListAt`), the radix in `beta`, `w / 2` in `half`, and the
largest address `f + alloc m n S` fitting a word (`m = B.length`, `S = ratVecListSize B`), the
program leaves in `res` the address of the table of `intRows B` and in `pd` that of the block of
`commonDen B`, within `time m n S` instructions. Memory below `f` and the registers `beta`,
`half`, `pv` are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 100) {n f : ℕ} {B : List (Vec n)}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hB : VecListAt w x.mem (x.regs pv) B.get f)
    (hfit : Fits w (f + alloc B.length n (SpanBasisW.ratVecListSize B))) :
    ∃ y, ExecWithin w program x y (time B.length n (SpanBasisW.ratVecListSize B)) ∧
      IntMatTableAt w y.mem (y.regs res) (intRows B) (y.regs frontier) ∧
      NatAt w y.mem (y.regs pd) (commonDen B) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧
      y.regs frontier ≤ f + alloc B.length n (SpanBasisW.ratVecListSize B) ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs beta = radix w ∧ y.regs half = w / 2 ∧
      y.regs pv = x.regs pv := by
  obtain ⟨S, hS⟩ : ∃ S, SpanBasisW.ratVecListSize B = S := ⟨_, rfl⟩
  rw [hS] at hfit ⊢
  obtain ⟨pV, hpV⟩ : ∃ p, x.regs pv = p := ⟨_, rfl⟩
  rw [hpV] at hB ⊢
  have hBsz := hB.1
  have hBn := hB.2.2.1
  have hb : ∀ a c, (B.get a c).num.natAbs ≤ 2 ^ S ∧ (B.get a c).den ≤ 2 ^ S :=
    fun a c => hS ▸ SpanBasisW.bits_le_ratVecListSize B a c
  unfold alloc at hfit ⊢
  unfold time
  have hfits : ∀ v, v ≤ f + (HNFDen.alloc B.length n S + HNFAug.alloc B.length n S +
      HNFPre.alloc B.length n) → Fits w v := fun v hv => hfit.of_le hv
  have h1 : Fits w 1 := hfits 1 (by omega)
  have hpv1 : Fits w (pV + 1) := hfits _ (by omega)
  unfold program
  -- the common denominator
  wram_exec [hpV, hbeta, hhalf, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have a₁ : x₁.regs (gD HNFDen.beta) = radix w := by subst hx₁; wram_simp [hbeta]
  have a₂ : x₁.regs (gD HNFDen.half) = w / 2 := by subst hx₁; wram_simp [hhalf]
  have a₃ : x₁.regs (gD HNFDen.frontier) = f := by subst hx₁; wram_simp [hf]
  have a₄ : VecListAt w x₁.mem (x₁.regs (gD HNFDen.pv)) B.get f := by
    have e : x₁.regs (gD HNFDen.pv) = pV := by subst hx₁; wram_simp [hpV]
    rw [em₁, e]; exact hB
  have hfD : Fits w (f + HNFDen.alloc B.length n S) := hfits _ (by omega)
  wram_call (HNFDen.exec hw (x₁.comap gD) (fun a c => (hb a c).2) a₁ a₂ a₃ a₄ hfD)
    renamed (natBank_injective _) with y₁ ⟨⟨hden₁, hF₁₁, hF₁₂, hm₁, -, -, -⟩, hout₁⟩
  obtain ⟨F₁, hF₁⟩ : ∃ F, y₁.regs (gD HNFDen.frontier) = F := ⟨_, rfl⟩
  obtain ⟨PD, hPD⟩ : ∃ p, y₁.regs (gD HNFDen.res) = p := ⟨_, rfl⟩
  rw [hF₁, hPD] at hden₁
  rw [hF₁] at hF₁₁ hF₁₂
  have hfr₁ : ∀ q : Fin 100, 51 ≤ q.val → y₁.regs q = x₁.regs q :=
    fun q hq => hout₁ q (natBank_ne _ hq)
  have k₁pv : y₁.regs pv = pV := by
    rw [hfr₁ pv (by decide)]; subst hx₁; wram_simp [hpV]
  have k₁beta : y₁.regs beta = radix w := by
    rw [hfr₁ beta (by decide)]; subst hx₁; wram_simp [hbeta]
  have k₁half : y₁.regs half = w / 2 := by
    rw [hfr₁ half (by decide)]; subst hx₁; wram_simp [hhalf]
  have hmx₁ : ∀ a < f, y₁.mem a = x.mem a := fun a ha => by rw [hm₁ a ha, em₁]
  -- the table of `[intRows B | I]`
  wram_exec [hPD, hF₁, k₁pv, k₁beta, k₁half]
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
  have b₁ : x₂.regs (gA HNFAug.beta) = radix w := by subst hx₂; wram_simp [k₁beta]
  have b₂ : x₂.regs (gA HNFAug.half) = w / 2 := by subst hx₂; wram_simp [k₁half]
  have b₃ : x₂.regs (gA HNFAug.frontier) = F₁ := by subst hx₂; wram_simp [hF₁]
  have b₄ : VecListAt w x₂.mem (x₂.regs (gA HNFAug.pv)) B.get F₁ := by
    have e : x₂.regs (gA HNFAug.pv) = pV := by subst hx₂; wram_simp [k₁pv]
    rw [em₂, e]; exact SpanBasisW.vecListAt_mono (hB.mono_mem hmx₁) hF₁₁
  have b₅ : x₂.regs (gA HNFAug.pd) = PD := by subst hx₂; wram_simp [hPD]
  have b₆ : NatAt w x₂.mem PD (famDen B.get) F₁ := by rw [em₂]; exact hden₁
  have hfA : Fits w (F₁ + HNFAug.alloc B.length n S) := hfits _ (by omega)
  wram_call (HNFAug.exec hw (x₂.comap gA) hb b₁ b₂ b₃ b₄ b₅ b₆ hfA)
    renamed (natBank_injective _) with y₂ ⟨⟨hres₂, htab₂, hF₂₁, hF₂₂, hm₂, -, -, -, -⟩, hout₂⟩
  obtain ⟨F₂, hF₂⟩ : ∃ F, y₂.regs (gA HNFAug.frontier) = F := ⟨_, rfl⟩
  rw [hF₂] at htab₂ hF₂₁ hF₂₂
  have hfr₂ : ∀ q : Fin 100, 63 ≤ q.val → y₂.regs q = x₂.regs q :=
    fun q hq => hout₂ q (natBank_ne _ hq)
  have k₂pv : y₂.regs pv = pV := by
    rw [hfr₂ pv (by decide)]; subst hx₂; wram_simp [k₁pv]
  have k₂beta : y₂.regs beta = radix w := by
    rw [hfr₂ beta (by decide)]; subst hx₂; wram_simp [k₁beta]
  have k₂half : y₂.regs half = w / 2 := by
    rw [hfr₂ half (by decide)]; subst hx₂; wram_simp [k₁half]
  have k₂pd : y₂.regs pd = PD := by
    rw [hfr₂ pd (by decide)]; subst hx₂; wram_simp [hPD]
  have hmx₂ : ∀ a < F₁, y₂.mem a = y₁.mem a := fun a ha => by rw [hm₂ a ha, em₂]
  have hn₂ : y₂.mem (pV + 1) = n := by
    rw [hmx₂ _ (by omega), hmx₁ _ (by omega)]; exact hBn
  -- the first `n` columns
  wram_exec [hres₂, hF₂, k₂pv, hn₂]
  refine WP.name fun x₃ hx₃ => ?_
  have em₃ : x₃.mem = y₂.mem := by subst hx₃; rfl
  have c₁ : x₃.regs (gP HNFPre.frontier) = F₂ := by subst hx₃; wram_simp [hF₂]
  have c₂ : IntMatTableAt w x₃.mem (x₃.regs (gP HNFPre.pt)) (augmentId (famRows B.get)) F₂ := by
    have e : x₃.regs (gP HNFPre.pt) = F₁ + 5 := by subst hx₃; wram_simp [hres₂]
    rw [em₃, e]; exact htab₂
  have c₃ : x₃.regs (gP HNFPre.nn) = n := by subst hx₃; wram_simp [k₂pv, hn₂]
  have hfP : Fits w (F₂ + HNFPre.alloc B.length n) := hfits _ (by omega)
  wram_call (HNFPre.exec (x₃.comap gP) c₁ c₂ c₃ hfP)
    renamed (natBank_injective _) with y₃ ⟨⟨hres₃, htab₃, hF₃, hm₃, -, -⟩, hout₃⟩
  rw [hF₃, submatrix_augmentId] at htab₃
  have hfr₃ : ∀ q : Fin 100, 40 ≤ q.val → y₃.regs q = x₃.regs q :=
    fun q hq => hout₃ q (natBank_ne _ hq)
  have k₃pv : y₃.regs pv = pV := by
    rw [hfr₃ pv (by decide)]; subst hx₃; wram_simp [k₂pv]
  have k₃beta : y₃.regs beta = radix w := by
    rw [hfr₃ beta (by decide)]; subst hx₃; wram_simp [k₂beta]
  have k₃half : y₃.regs half = w / 2 := by
    rw [hfr₃ half (by decide)]; subst hx₃; wram_simp [k₂half]
  have k₃pd : y₃.regs pd = PD := by
    rw [hfr₃ pd (by decide)]; subst hx₃; wram_simp [k₂pd]
  have hmx₃ : ∀ a < F₂, y₃.mem a = y₂.mem a := fun a ha => by rw [hm₃ a ha, em₃]
  wram_exec [hres₃, hF₃]
  refine ⟨?_, ?_, by wram_simp; omega, by wram_simp; omega, fun a ha => ?_,
    by wram_simp [k₃beta], by wram_simp [k₃half], by wram_simp [k₃pv]⟩
  · wram_simp
    exact htab₃
  · wram_simp [k₃pd]
    exact (hden₁.mono_mem fun a ha => by rw [hmx₃ a (by omega), hmx₂ a ha]).mono (by omega)
  · wram_simp
    rw [hmx₃ a (by omega), hmx₂ a (by omega), hmx₁ a ha]

/-- `IntRowsW.exec` on renamed registers. -/
theorem exec_rename {r w : ℕ} (g : Fin 100 → Fin r) (hg : g.Injective) (hw : 2 ≤ w)
    (x : Data r) {n f : ℕ} {B : List (Vec n)} (hbeta : x.regs (g beta) = radix w)
    (hhalf : x.regs (g half) = w / 2) (hf : x.regs (g frontier) = f)
    (hB : VecListAt w x.mem (x.regs (g pv)) B.get f)
    (hfit : Fits w (f + alloc B.length n (SpanBasisW.ratVecListSize B))) :
    ∃ y, ExecWithin w (program.rename g) x y (time B.length n (SpanBasisW.ratVecListSize B)) ∧
      IntMatTableAt w y.mem (y.regs (g res)) (intRows B) (y.regs (g frontier)) ∧
      NatAt w y.mem (y.regs (g pd)) (commonDen B) (y.regs (g frontier)) ∧
      f ≤ y.regs (g frontier) ∧
      y.regs (g frontier) ≤ f + alloc B.length n (SpanBasisW.ratVecListSize B) ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs (g beta) = radix w ∧ y.regs (g half) = w / 2 ∧
      y.regs (g pv) = x.regs (g pv) ∧ ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hbeta hhalf hf hB hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, hframe⟩

end IntRowsW

/-! ### The bounds of `SpanBasisW` at the input size -/

namespace SpanBasisW

variable {O : SquareHNFOracle}

/-- The entries of `[famRows P | I]` are at most `2^((m n + 1) b)`. -/
theorem augmentId_famRows_natAbs_le {m n b : ℕ} {P : Fin m → Vec n}
    (hb : ∀ a c, (P a c).num.natAbs ≤ 2 ^ b ∧ (P a c).den ≤ 2 ^ b) (a : Fin m)
    (c : Fin (n + m)) : (augmentId (famRows P) a c).natAbs ≤ 2 ^ ((m * n + 1) * b) := by
  by_cases hc : (c : ℕ) < n
  · rw [HNFAug.augmentId_apply_lt _ _ _ hc]
    exact HNFAug.famRows_natAbs_le hb a ⟨c, hc⟩
  · rw [HNFAug.augmentId_apply_ge _ _ _ (by omega)]
    split_ifs
    · exact Nat.one_le_two_pow
    · exact Nat.zero_le _

/-- The size bound of `[intRows B | I]`, for `m` vectors of length `n` and size `S`. -/
def augSize (m n S : ℕ) : ℕ := m + (n + m) + m * ((n + m) * ((m * n + 1) * S + 1))

/-- **The size of the call argument** `[intRows B | I]` is at most `augSize m n S`, a polynomial
in the dimensions and the size `S = ratVecListSize B`. -/
theorem intMatSize_augmentId_intRows_le {n : ℕ} (B : List (Vec n)) :
    intMatSize (augmentId (intRows B)) ≤ augSize B.length n (ratVecListSize B) := by
  have hent : ∀ a c, intBitSize (augmentId (intRows B) a c) ≤
      (B.length * n + 1) * ratVecListSize B + 1 := by
    intro a c
    have h := augmentId_famRows_natAbs_le (P := B.get)
      (fun a c => bits_le_ratVecListSize B a c) a c
    have h2 := Nat.log_mono_right (b := 2) h
    rw [Nat.log_pow (by norm_num)] at h2
    unfold intBitSize
    exact Nat.succ_le_succ h2
  unfold intMatSize augSize
  have hrow : ∀ a, ∑ c, intBitSize (augmentId (intRows B) a c) ≤
      (n + B.length) * ((B.length * n + 1) * ratVecListSize B + 1) := fun a =>
    (Finset.sum_le_sum fun c _ => hent a c).trans (by simp)
  have hall : ∑ a, ∑ c, intBitSize (augmentId (intRows B) a c) ≤
      B.length * ((n + B.length) * ((B.length * n + 1) * ratVecListSize B + 1)) :=
    (Finset.sum_le_sum fun a _ => hrow a).trans (by simp)
  omega

/-- **The instruction bound at the input size**: the contract's bound at `augSize m n S`, plus
the polynomial part of `HNFW` at the size of `[intRows B | I]` (itself at most `augSize m n S`),
plus the polynomial part `polyTime m n S`, for `m = B.length` and `S = ratVecListSize B`. -/
theorem time_le (C : SquareHNFCode O) {n : ℕ} (B : List (Vec n)) :
    time C B ≤ citedPolyBound C.c (augSize B.length n (ratVecListSize B)) +
      HNFW.polyTime B.length (n + B.length) (intMatSize (augmentId (intRows B))) +
      polyTime B.length n (ratVecListSize B) := by
  unfold time
  have h1 := HNFW.time_le C (augmentId (intRows B))
  have h2 := HNFW.citedPolyBound_mono C.c (intMatSize_augmentId_intRows_le B)
  omega

/-- **The allocation at the input size**. -/
theorem alloc_le (C : SquareHNFCode O) {n : ℕ} (B : List (Vec n)) :
    alloc C B ≤ citedPolyBound C.c (augSize B.length n (ratVecListSize B)) +
      HNFW.polyAlloc B.length (n + B.length) (intMatSize (augmentId (intRows B))) +
      polyAlloc B.length n (ratVecListSize B) := by
  unfold alloc
  have h1 := HNFW.alloc_le C (augmentId (intRows B))
  have h2 := HNFW.citedPolyBound_mono C.c (intMatSize_augmentId_intRows_le B)
  omega

end SpanBasisW

end SingleExponentialLIP.WordRAM
