import ShortestVectorLIP.WordRAM.Lattice.HNFModW3

/-!
# The Hermite normal form modulo the determinant on the word RAM, IV: phase 1

The fourth part of the word-RAM implementation of `Algorithm.hnfModOracle` (the cited oracle
[KB79] of Lemma 1 of the paper): phase 1, `Algorithm.hnfModPhase1 d A k`. It proves no numbered
lemma of the paper.

## Programs

* `HNFModInitColW.program` (60 registers; `IntDiv` in the bank `0, …, 44`): column `j` of the
  start `Algorithm.hnfModInit d A`, the entries `A r j mod d` (the remainders of `IntDiv`) of the
  integer matrix `A` in its table (`IntMatTableAt`), as new integers above the `k` pointer cells.
* `HNFModUnitW.program` (10 registers): the column `d e_s` (`Algorithm.hnfModUnit`): pointer cells
  to the integers `d` and `0`, which lie below the frontier.
* `HNFModPhase1W.program` (117 registers; `HNFModCombineW`, `HNFModInitColW`, `HNFModUnitW` and
  `HNFModAppendW` in the bank `0, …, 104`): the explicit columns `hnfModInit d A`, column by
  column; then, for `s = 0, …, k − 1`, the accumulator `d e_s`, the Euclid pass
  (`HNFModCombineW`), the pivot appended to the array of pivots, and the outputs as the new
  explicit columns. This is `Algorithm.hnfModPhase1_succ`; the explicit columns of each level are
  reduced (`Algorithm.hnfModPhase1_red`), as the Euclid pass requires.

## Costs

For entries of `A` at most `B` in absolute value, `L = ⌊log₂ B⌋ + 1` and `K = ⌊log₂ d⌋ + 1`, an
entry `A r j mod d` costs at most `HNFModInitColW.cellTime L K = 200 (L + K + 1)²` instructions and
`HNFModInitColW.cellAlloc L K = 10 (L + K + 1)²` cells, and phase 1 at most
`HNFModPhase1W.time k L K` instructions and `HNFModPhase1W.alloc k L K` cells (explicit
polynomials in `k`, `L`, `K` and the costs of the routines above).

## Main results

* `HNFModInitColW.exec`, `HNFModUnitW.exec`.
* `HNFModPhase1W.exec`, `HNFModPhase1W.exec_rename`: phase 1 on the word RAM, the array of the
  `k` pivots `(Algorithm.hnfModPhase1 d A k).1`.
-/

namespace ShortestVectorLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword

variable {k : ℕ}

/-! ### A column of the start -/

namespace HNFModInitColW

/-- The dividend of `IntDiv` (bank register `IntDiv.pa`). -/
abbrev dPa : Fin 60 := 27
/-- The divisor of `IntDiv` (bank register `IntDiv.pb`). -/
abbrev dPb : Fin 60 := 28
/-- The radix of `IntDiv` (bank register `IntDiv.beta`). -/
abbrev dBeta : Fin 60 := 29
/-- The half width of `IntDiv` (bank register `IntDiv.half`). -/
abbrev dHalf : Fin 60 := 30
/-- The frontier of `IntDiv` (bank register `IntDiv.frontier`). -/
abbrev dFrontier : Fin 60 := 31
/-- The quotient of `IntDiv` (bank register `IntDiv.resq`). -/
abbrev dResq : Fin 60 := 32
/-- The remainder of `IntDiv` (bank register `IntDiv.resr`). -/
abbrev dResr : Fin 60 := 33
/-- Input: the table of `A` (preserved). -/
abbrev pa : Fin 60 := 45
/-- Input: the column `j` (preserved). -/
abbrev jj : Fin 60 := 46
/-- Input: the dimension `k` (preserved). -/
abbrev kk : Fin 60 := 47
/-- Input: the modulus `d` (preserved). -/
abbrev pd : Fin 60 := 48
/-- The radix (preserved). -/
abbrev beta : Fin 60 := 49
/-- The half width `w / 2` (preserved). -/
abbrev half : Fin 60 := 50
/-- The frontier. -/
abbrev frontier : Fin 60 := 51
/-- Output: the new column. -/
abbrev res : Fin 60 := 52
/-- Constant one. -/
abbrev one : Fin 60 := 53
/-- Constant two. -/
abbrev two : Fin 60 := 54
/-- The row counter `r`. -/
abbrev rr : Fin 60 := 55
/-- Address scratch. -/
abbrev addr : Fin 60 := 56
/-- Scratch. -/
abbrev tmp : Fin 60 := 57
/-- The pointer to `A r j`. -/
abbrev pent : Fin 60 := 58
/-- The pointer to the new entry. -/
abbrev val : Fin 60 := 59

/-- Row `r`: the remainder of `A r j` modulo `d` (`IntDiv`) and its pointer cell. -/
def cellBody : Code .standard 60 := ram[
  tmp ← rr * kk; tmp ← tmp + jj; addr ← pa + two; addr ← addr + tmp; pent ← *addr;
  dPa ← pent; dPb ← pd; dBeta ← beta; dHalf ← half; dFrontier ← frontier;
  ⟪IntDiv.program.rename (natBank (by norm_num))⟫;
  val ← dResr; frontier ← dFrontier;
  addr ← res + rr; *addr ← val; rr ← rr + one ]

/-- The loop over the rows. -/
def rowsLoop : Code .standard 60 := .loop (.lt rr kk) cellBody

/-- **Column `j` of the start**: the entries `A r j mod d`. -/
def program : Code .standard 60 := ram[
  one ← #1; two ← #2; res ← frontier; frontier ← frontier + kk; rr ← #0; ⟪rowsLoop⟫ ]

/-- The instruction bound of one entry, for entries of `A` of bit length at most `L` and
`K = ⌊log₂ d⌋ + 1`. -/
def cellTime (L K : ℕ) : ℕ := 200 * (L + K + 1) ^ 2

/-- The cells allocated by one entry. -/
def cellAlloc (L K : ℕ) : ℕ := 10 * (L + K + 1) ^ 2

/-- The instruction bound of a column of the start. -/
def time (k L K : ℕ) : ℕ := k * (cellTime L K + 2) + 10

/-- The cells allocated by a column of the start. -/
def alloc (k L K : ℕ) : ℕ := k + k * cellAlloc L K

/-- The division fits `cellTime`. -/
theorem cell_time_le {L K nb la lb : ℕ} (hnb : nb ≤ L) (hla : la ≤ L) (hlb : lb ≤ K) :
    IntDiv.time nb la lb + 20 ≤ cellTime L K := by
  unfold IntDiv.time cellTime
  have e₁ : nb * (70 * (la + lb) + 160) ≤ L * (70 * (L + K) + 160) :=
    Nat.mul_le_mul hnb (by omega)
  have e₂ : L * (70 * (L + K) + 160) = 70 * (L * L) + 70 * (L * K) + 160 * L := by ring
  have e₃ : 200 * (L + K + 1) ^ 2 =
      200 * (L * L) + 200 * (K * K) + 400 * (L * K) + 400 * L + 400 * K + 200 := by ring
  omega

/-- The division fits `cellAlloc`. -/
theorem cell_alloc_le {L K nb la lb : ℕ} (hnb : nb ≤ L) (hla : la ≤ L) (hlb : lb ≤ K) :
    IntDiv.alloc nb la lb ≤ cellAlloc L K := by
  unfold IntDiv.alloc cellAlloc
  have e₁ : nb * (la + 2 * lb + 6) ≤ L * (L + 2 * K + 6) := Nat.mul_le_mul hnb (by omega)
  have e₂ : L * (L + 2 * K + 6) = L * L + 2 * (L * K) + 6 * L := by ring
  have e₃ : 10 * (L + K + 1) ^ 2 =
      10 * (L * L) + 10 * (K * K) + 20 * (L * K) + 20 * L + 20 * K + 10 := by ring
  omega

/-- The registers written by the loop. -/
def loopRegs : List (Fin 60) := [frontier, rr, addr, tmp, pent, val]

/-- The registers at or above the bank, other than those of `loopRegs`, are those of `x₀`. -/
def Frozen (x₀ y : Data 60) : Prop :=
  ∀ q : Fin 60, 45 ≤ q.val → q ∉ loopRegs → y.regs q = x₀.regs q

/-- The invariant of the loop over the rows, as for `HNFModColOpW.RowsInv`. -/
def RowsInv (w : ℕ) (col : Vector ℤ k) (R E : ℕ) (M₀ : ℕ → ℕ) (x₀ : Data 60) (n : ℕ)
    (y : Data 60) : Prop :=
  Frozen x₀ y ∧ R + k ≤ y.regs frontier ∧ y.regs frontier ≤ R + k + n * E ∧
    (∀ a < R, y.mem a = M₀ a) ∧
    ∀ (s : ℕ) (hs : s < k), s < n →
      IntAbove w y.mem (y.mem (R + s)) col[s] (R + k) (y.regs frontier)

/-- A register at or above the bank is none of the bank registers set by the program. -/
theorem bank_ne {q : Fin 60} (hq : 45 ≤ q.val) :
    q ≠ dPa ∧ q ≠ dPb ∧ q ≠ dBeta ∧ q ≠ dHalf ∧ q ≠ dFrontier := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (intro h; rw [h] at hq; exact absurd hq (by decide))

/-- **One row of a column of the start.** -/
private theorem cell_step {w : ℕ} (hw : 2 ≤ w) {d K L B R j : ℕ} (hd0 : 0 < d)
    (hK : Nat.log 2 d + 1 = K) (hL : Nat.log 2 B + 1 = L) (hj : j < k)
    {A : Matrix (Fin k) (Fin k) ℤ} (hB : ∀ r c, (A r c).natAbs ≤ B) {M₀ : ℕ → ℕ}
    {x₀ : Data 60} (hx₀jj : x₀.regs jj = j) (hx₀kk : x₀.regs kk = k) (hx₀res : x₀.regs res = R)
    (hx₀one : x₀.regs one = 1) (hx₀two : x₀.regs two = 2) (hx₀beta : x₀.regs beta = radix w)
    (hx₀half : x₀.regs half = w / 2) (hA : IntMatTableAt w M₀ (x₀.regs pa) A R)
    (hdd : IntAt w M₀ (x₀.regs pd) (d : ℤ) R) (hfit : Fits w (R + k + k * cellAlloc L K))
    (y : Data 60)
    (hy : RowsInv w (Vector.ofFn fun r : Fin k => A r ⟨j, hj⟩ % (d : ℤ)) R (cellAlloc L K) M₀
      x₀ (y.regs rr) y) (hn : y.regs rr < k) :
    ∃ z, ExecWithin w cellBody y z (cellTime L K) ∧
      RowsInv w (Vector.ofFn fun r : Fin k => A r ⟨j, hj⟩ % (d : ℤ)) R (cellAlloc L K) M₀ x₀
        (y.regs rr + 1) z ∧ z.regs rr = y.regs rr + 1 := by
  obtain ⟨hfz, hRk, hyF, hyM, hdone⟩ := hy
  obtain ⟨n, hnv⟩ : ∃ n, y.regs rr = n := ⟨_, rfl⟩
  rw [hnv] at hn hyF hdone ⊢
  obtain ⟨Fy, hFy⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
  rw [hFy] at hRk hyF hdone
  obtain ⟨Pa, hPa⟩ : ∃ p, x₀.regs pa = p := ⟨_, rfl⟩
  obtain ⟨Pd, hPd⟩ : ∃ p, x₀.regs pd = p := ⟨_, rfl⟩
  rw [hPa] at hA
  rw [hPd] at hdd
  obtain ⟨hAsz, -, -, hAcell⟩ := intMatTableAt_iff.1 hA
  have hyjj : y.regs jj = j := (hfz jj (by decide) (by decide)).trans hx₀jj
  have hykk : y.regs kk = k := (hfz kk (by decide) (by decide)).trans hx₀kk
  have hyres : y.regs res = R := (hfz res (by decide) (by decide)).trans hx₀res
  have hyone : y.regs one = 1 := (hfz one (by decide) (by decide)).trans hx₀one
  have hytwo : y.regs two = 2 := (hfz two (by decide) (by decide)).trans hx₀two
  have hybeta : y.regs beta = radix w := (hfz beta (by decide) (by decide)).trans hx₀beta
  have hyhalf : y.regs half = w / 2 := (hfz half (by decide) (by decide)).trans hx₀half
  have hypa : y.regs pa = Pa := (hfz pa (by decide) (by decide)).trans hPa
  have hypd : y.regs pd = Pd := (hfz pd (by decide) (by decide)).trans hPd
  have hidx := rowMajor_lt hn hj
  have hRF : R ≤ Fy := by omega
  obtain ⟨Pe, hPe⟩ : ∃ p, M₀ (Pa + 2 + (n * k + j)) = p := ⟨_, rfl⟩
  have hcell := hAcell ⟨n, hn⟩ ⟨j, hj⟩
  simp only at hcell
  rw [hPe] at hcell
  have hrd : y.mem (Pa + 2 + (n * k + j)) = Pe := by rw [hyM _ (by omega), hPe]
  set z := A ⟨n, hn⟩ ⟨j, hj⟩ with hz
  have hzB : z.natAbs ≤ B := hB _ _
  have hnb : Nat.log 2 z.natAbs + 1 ≤ L := by
    rw [← hL]; exact Nat.succ_le_succ (Nat.log_mono_right hzB)
  have hla : digitLen w z.natAbs ≤ L := hL ▸ digitLen_natAbs_le hw hzB
  have hld : digitLen w (d : ℤ).natAbs ≤ K := hK ▸ digitLen_natAbs_le hw (by simp)
  have hT := cell_time_le hnb hla hld
  have hAl := cell_alloc_le hnb hla hld
  have hnext : (n + 1) * cellAlloc L K ≤ k * cellAlloc L K := Nat.mul_le_mul_right _ hn
  have hstep : (n + 1) * cellAlloc L K = n * cellAlloc L K + cellAlloc L K := by ring
  have hf₁ : Fits w (n * k) := hfit.of_le (by omega)
  have hf₂ : Fits w (n * k + j) := hfit.of_le (by omega)
  have hf₃ : Fits w (Pa + 2) := hfit.of_le (by omega)
  have hf₄ : Fits w (Pa + 2 + (n * k + j)) := hfit.of_le (by omega)
  have hf₅ : Fits w (R + n) := hfit.of_le (by omega)
  have hf₆ : Fits w (n + 1) := hfit.of_le (by omega)
  unfold cellBody
  wram_exec [hnv, hykk, hyjj, hypa, hytwo, hrd, hypd, hybeta, hyhalf, hFy]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
  wram_call (IntDiv.exec hw (y₁.comap (natBank (k := 45) (n := 60) (by norm_num)))
    (z := z) (d := (d : ℤ)) (f := Fy)
    (by show y₁.regs dBeta = radix w; subst hy₁; wram_simp [hybeta])
    (by show y₁.regs dHalf = w / 2; subst hy₁; wram_simp [hyhalf])
    (by show y₁.regs dFrontier = Fy; subst hy₁; wram_simp [hFy])
    (by show IntAt w y₁.mem (y₁.regs dPa) z Fy; rw [em₁]; subst hy₁; wram_simp
        exact (hcell.mono_mem hyM).mono hRF)
    (by show IntAt w y₁.mem (y₁.regs dPb) (d : ℤ) Fy; rw [em₁]; subst hy₁; wram_simp [hypd]
        exact (hdd.mono_mem hyM).mono hRF)
    (by exact_mod_cast hd0.ne') (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₂ ⟨⟨hr₂, hR₂, hQ₂, hF₂, hm₂, -, -, -, -⟩, hout₂⟩
  obtain ⟨R₂, hR₂e⟩ : ∃ p, y₂.regs dResr = p := ⟨_, rfl⟩
  obtain ⟨Q₂, hQ₂e⟩ : ∃ p, y₂.regs dResq = p := ⟨_, rfl⟩
  obtain ⟨F₂, hF₂e⟩ : ∃ F', y₂.regs dFrontier = F' := ⟨_, rfl⟩
  replace hr₂ : Fy ≤ R₂ := hR₂e ▸ hr₂
  replace hR₂ : IntAt w y₂.mem R₂ (z % (d : ℤ)) Q₂ := hR₂e ▸ hQ₂e ▸ hR₂
  replace hQ₂ : IntAt w y₂.mem Q₂ (z / (d : ℤ)) F₂ := hQ₂e ▸ hF₂e ▸ hQ₂
  replace hF₂ : F₂ ≤ Fy + IntDiv.alloc (Nat.log 2 z.natAbs + 1) (digitLen w z.natAbs)
      (digitLen w (d : ℤ).natAbs) := hF₂e ▸ hF₂
  have hRQ : R₂ < Q₂ := hR₂.lt
  have hQF : Q₂ < F₂ := hQ₂.lt
  have hm₂' : ∀ a < Fy, y₂.mem a = y.mem a := fun a ha => by rw [hm₂ a ha, em₁]
  have g₂ : ∀ q : Fin 60, 45 ≤ q.val → y₂.regs q = y₁.regs q := fun q hq =>
    hout₂ q (natBank_ne _ hq)
  have k₂ : ∀ q : Fin 60, 45 ≤ q.val → q ≠ tmp → q ≠ addr → q ≠ pent → y₂.regs q = y.regs q := by
    intro q hq b₁ b₂ b₃
    obtain ⟨c₁, c₂, c₃, c₄, c₅⟩ := bank_ne hq
    rw [g₂ q hq]
    subst hy₁
    wram_simp
  have k₂res : y₂.regs res = R := by
    rw [k₂ res (by decide) (by decide) (by decide) (by decide), hyres]
  have k₂rr : y₂.regs rr = n := by
    rw [k₂ rr (by decide) (by decide) (by decide) (by decide), hnv]
  have k₂one : y₂.regs one = 1 := by
    rw [k₂ one (by decide) (by decide) (by decide) (by decide), hyone]
  have hval : (Vector.ofFn fun r : Fin k => A r ⟨j, hj⟩ % (d : ℤ))[n] = z % (d : ℤ) := by
    rw [Vector.getElem_ofFn]
  wram_exec [hR₂e, hF₂e, k₂res, k₂rr, k₂one]
  refine ⟨⟨fun q hq hS => ?_, by wram_simp; omega, by wram_simp; omega, fun a ha => ?_,
    fun s hs hsn => ?_⟩, by wram_simp⟩
  · have hS' := hS
    simp only [loopRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hS'
    obtain ⟨b₁, b₂, b₃, b₄, b₅, b₆⟩ := hS'
    wram_simp
    rw [k₂ q hq b₄ b₃ b₅, hfz q hq hS]
  · wram_simp
    rw [hm₂' a (by omega), hyM a ha]
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hsn with hlt | rfl
    · have h := hdone s hs hlt
      rw [← hm₂' (R + s) (by omega)] at h
      have h' := ((h.mono_mem fun a ha => hm₂' a ha).mono (by omega : Fy ≤ F₂)).update_of_lt
        (a := R + n) (v := R₂) (by omega)
      wram_simp
      exact h'
    · have h' : IntAbove w (Function.update y₂.mem (R + s) R₂) R₂
          (Vector.ofFn fun r : Fin k => A r ⟨j, hj⟩ % (d : ℤ))[s] (R + k) F₂ :=
        IntAbove.update_of_lt ⟨by omega, by rw [hval]; exact hR₂.mono hQF.le⟩ (by omega)
      wram_simp
      exact h'

/-- **Column `j` of the start on the word RAM.** For an integer `k × k` matrix `A` at `pa`
(`IntMatTableAt`) with entries at most `B` in absolute value, a column `j < k` in `jj` and the
modulus `d > 0` at `pd`, all below the frontier `f`, the program writes the column
`(A r j mod d)_r` at `f`, within `time k L K` instructions and `alloc k L K` cells,
`L = ⌊log₂ B⌋ + 1`, `K = ⌊log₂ d⌋ + 1`. Memory below `f` and the input registers are
unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 60) {d f B j : ℕ} {A : Matrix (Fin k) (Fin k) ℤ}
    (hj : j < k) (hd0 : 0 < d) (hB : ∀ r c, (A r c).natAbs ≤ B)
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hk : x.regs kk = k) (hjj : x.regs jj = j) (hA : IntMatTableAt w x.mem (x.regs pa) A f)
    (hdd : IntAt w x.mem (x.regs pd) (d : ℤ) f)
    (hfit : Fits w (f + alloc k (Nat.log 2 B + 1) (Nat.log 2 d + 1))) :
    ∃ y, ExecWithin w program x y (time k (Nat.log 2 B + 1) (Nat.log 2 d + 1)) ∧
      y.regs res = f ∧
      HnfModColAt w y.mem f (Vector.ofFn fun r : Fin k => A r ⟨j, hj⟩ % (d : ℤ))
        (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc k (Nat.log 2 B + 1) (Nat.log 2 d + 1) ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs beta = radix w ∧ y.regs half = w / 2 ∧
      y.regs kk = k ∧ y.regs jj = j ∧ y.regs pa = x.regs pa ∧ y.regs pd = x.regs pd := by
  obtain ⟨K, hK⟩ : ∃ K, Nat.log 2 d + 1 = K := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L, Nat.log 2 B + 1 = L := ⟨_, rfl⟩
  rw [hK, hL] at hfit ⊢
  unfold alloc at hfit ⊢
  have hAsz := (intMatTableAt_iff.1 hA).1
  have h1 : Fits w 1 := fits_one (by omega)
  have h2 : Fits w 2 := hfit.of_le (by omega)
  have hfk : Fits w (f + k) := hfit.of_le (by omega)
  unfold program
  wram_exec [hf, hk]
  refine WP.name fun x₀ hx₀ => ?_
  have e : x₀.regs one = 1 ∧ x₀.regs two = 2 ∧ x₀.regs res = f ∧ x₀.regs frontier = f + k ∧
      x₀.regs rr = 0 ∧ x₀.regs jj = j ∧ x₀.regs kk = k ∧ x₀.regs beta = radix w ∧
      x₀.regs half = w / 2 ∧ x₀.regs pa = x.regs pa ∧ x₀.regs pd = x.regs pd := by
    subst hx₀
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> wram_simp [hf, hk, hjj, hbeta, hhalf]
  obtain ⟨e₁, e₂, e₃, e₄, e₅, e₆, e₇, e₈, e₉, e₁₀, e₁₁⟩ := e
  have em₀ : x₀.mem = x.mem := by subst hx₀; rfl
  have hI : RowsInv w (Vector.ofFn fun r : Fin k => A r ⟨j, hj⟩ % (d : ℤ)) f (cellAlloc L K)
      x.mem x₀ (x₀.regs rr) x₀ := by
    rw [e₅]
    refine ⟨fun _ _ _ => rfl, by rw [e₄], by rw [e₄]; omega, fun a _ => by rw [em₀],
      fun s _ hs => absurd hs (Nat.not_lt_zero _)⟩
  obtain ⟨y, hy, hyI, -⟩ := ExecWithin.loop_count (index := rr) (limit := kk) (N := k)
    (T := cellTime L K) (body := cellBody)
    (fun n y => RowsInv w (Vector.ofFn fun r : Fin k => A r ⟨j, hj⟩ % (d : ℤ)) f (cellAlloc L K)
      x.mem x₀ n y)
    (fun y hy => (hy.1 kk (by decide) (by decide)).trans e₇)
    (fun y hy hn => cell_step hw hd0 hK hL hj hB e₆ e₇ e₃ e₁ e₂ e₈ e₉ (by rw [e₁₀]; exact hA)
      (by rw [e₁₁]; exact hdd) (hfit.of_le (by omega)) y hy hn)
    (by omega) hI
  rw [e₅, Nat.sub_zero] at hy
  refine WP.of_execWithin hy ?_
  obtain ⟨hyfz, hyRk, hyF, hyM, hydone⟩ := hyI
  have k' : y.regs res = f ∧ y.regs beta = radix w ∧ y.regs half = w / 2 ∧ y.regs kk = k ∧
      y.regs jj = j ∧ y.regs pa = x.regs pa ∧ y.regs pd = x.regs pd := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [hyfz _ (by decide) (by decide)]
    exacts [e₃, e₈, e₉, e₇, e₆, e₁₀, e₁₁]
  obtain ⟨k₁, k₂, k₃, k₄, k₅, k₆, k₇⟩ := k'
  refine ⟨by unfold time; omega, k₁, ⟨hyRk, fun s hs => (hydone s hs hs).2⟩, by omega,
    by omega, hyM, k₂, k₃, k₄, k₅, k₆, k₇⟩

/-- `HNFModInitColW.exec` on renamed registers. -/
theorem exec_rename {r' w : ℕ} (g : Fin 60 → Fin r') (hg : g.Injective) (hw : 2 ≤ w)
    (x : Data r') {d f B j : ℕ} {A : Matrix (Fin k) (Fin k) ℤ} (hj : j < k) (hd0 : 0 < d)
    (hB : ∀ r c, (A r c).natAbs ≤ B) (hbeta : x.regs (g beta) = radix w)
    (hhalf : x.regs (g half) = w / 2) (hf : x.regs (g frontier) = f) (hk : x.regs (g kk) = k)
    (hjj : x.regs (g jj) = j) (hA : IntMatTableAt w x.mem (x.regs (g pa)) A f)
    (hdd : IntAt w x.mem (x.regs (g pd)) (d : ℤ) f)
    (hfit : Fits w (f + alloc k (Nat.log 2 B + 1) (Nat.log 2 d + 1))) :
    ∃ y, ExecWithin w (program.rename g) x y (time k (Nat.log 2 B + 1) (Nat.log 2 d + 1)) ∧
      y.regs (g res) = f ∧
      HnfModColAt w y.mem f (Vector.ofFn fun r : Fin k => A r ⟨j, hj⟩ % (d : ℤ))
        (y.regs (g frontier)) ∧
      f ≤ y.regs (g frontier) ∧
      y.regs (g frontier) ≤ f + alloc k (Nat.log 2 B + 1) (Nat.log 2 d + 1) ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs (g beta) = radix w ∧ y.regs (g half) = w / 2 ∧
      y.regs (g kk) = k ∧ y.regs (g jj) = j ∧ y.regs (g pa) = x.regs (g pa) ∧
      y.regs (g pd) = x.regs (g pd) ∧ ∀ i, (∀ i', g i' ≠ i) → y.regs i = x.regs i := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hj hd0 hB hbeta hhalf hf hk hjj hA hdd hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, hframe⟩

end HNFModInitColW

/-! ### The column `d e_s` -/

namespace HNFModUnitW

/-- Input: the row `s` (preserved). -/
abbrev ss : Fin 10 := 0
/-- Input: the number `k` of rows (preserved). -/
abbrev kk : Fin 10 := 1
/-- Input: the integer `d` (preserved). -/
abbrev pd : Fin 10 := 2
/-- Input: the integer `0` (preserved). -/
abbrev pz : Fin 10 := 3
/-- The frontier. -/
abbrev frontier : Fin 10 := 4
/-- Output: the new column. -/
abbrev res : Fin 10 := 5
/-- Constant one. -/
abbrev one : Fin 10 := 6
/-- The row counter `r`. -/
abbrev rr : Fin 10 := 7
/-- Address scratch. -/
abbrev addr : Fin 10 := 8
/-- The pointer of row `r`. -/
abbrev val : Fin 10 := 9

/-- Row `r`: a pointer to `d` if `r = s`, and to `0` otherwise. -/
def body : Code .standard 10 := ram[
  if rr = ss then [ val ← pd ] else [ val ← pz ]; addr ← res + rr; *addr ← val; rr ← rr + one ]

/-- The loop over the rows. -/
def loop : Code .standard 10 := .loop (.lt rr kk) body

/-- **The column `d e_s`** (`Algorithm.hnfModUnit`): `k` pointer cells at the frontier. -/
def program : Code .standard 10 := ram[
  one ← #1; res ← frontier; frontier ← frontier + kk; rr ← #0; ⟪loop⟫ ]

/-- The instruction bound. -/
def time (k : ℕ) : ℕ := 8 * k + 10

/-- The invariant of the loop: after `n` rows, the cells `f + r`, `r < n`, hold the pointers. -/
def LoopInv (s kv Pd Pz f : ℕ) (M₀ : ℕ → ℕ) (n : ℕ) (y : Data 10) : Prop :=
  y.regs ss = s ∧ y.regs kk = kv ∧ y.regs pd = Pd ∧ y.regs pz = Pz ∧ y.regs res = f ∧
    y.regs one = 1 ∧ y.regs frontier = f + kv ∧ (∀ a < f, y.mem a = M₀ a) ∧
    ∀ r < n, y.mem (f + r) = if r = s then Pd else Pz

/-- **One row.** -/
private theorem body_step {w : ℕ} {s kv Pd Pz f : ℕ} {M₀ : ℕ → ℕ} (hfit : Fits w (f + kv))
    (y : Data 10) (hy : LoopInv s kv Pd Pz f M₀ (y.regs rr) y) (hn : y.regs rr < kv) :
    ∃ z, ExecWithin w body y z 6 ∧ LoopInv s kv Pd Pz f M₀ (y.regs rr + 1) z ∧
      z.regs rr = y.regs rr + 1 := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, hM, hcells⟩ := hy
  obtain ⟨n, hnv⟩ : ∃ n, y.regs rr = n := ⟨_, rfl⟩
  rw [hnv] at hn ⊢
  rw [hnv] at hcells
  have hf₁ : Fits w (f + n) := hfit.of_le (by omega)
  have hf₂ : Fits w (n + 1) := hfit.of_le (by omega)
  unfold body
  by_cases hns : n = s
  · subst hns
    wram_exec [hnv, h₁, h₃, h₅, h₆]
    refine ⟨⟨by wram_simp [h₁], by wram_simp [h₂], by wram_simp [h₃], by wram_simp [h₄],
      by wram_simp [h₅], by wram_simp [h₆], by wram_simp [h₇], fun a ha => ?_,
      fun r hr => ?_⟩, by wram_simp⟩
    · wram_simp
      exact hM a ha
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | rfl
      · wram_simp
        exact hcells r hlt
      · wram_simp
  · wram_exec [hnv, h₁, hns, h₄, h₅, h₆]
    refine ⟨⟨by wram_simp [h₁], by wram_simp [h₂], by wram_simp [h₃], by wram_simp [h₄],
      by wram_simp [h₅], by wram_simp [h₆], by wram_simp [h₇], fun a ha => ?_,
      fun r hr => ?_⟩, by wram_simp⟩
    · wram_simp
      exact hM a ha
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | rfl
      · wram_simp
        exact hcells r hlt
      · wram_simp
        rw [ite_eq_right hns]

/-- **The column `d e_s` on the word RAM.** For integers `d` at `pd` and `0` at `pz` below the
frontier `f` and a row `s < k` in `ss`, the program writes the column `Algorithm.hnfModUnit d s` at
`f` (pointer cells only), within `8 k + 10` instructions, and sets the frontier to `f + k`. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 10) {d f s : ℕ} (hs : s < k)
    (hss : x.regs ss = s) (hk : x.regs kk = k) (hf : x.regs frontier = f)
    (hpd : IntAt w x.mem (x.regs pd) (d : ℤ) f) (hpz : IntAt w x.mem (x.regs pz) 0 f)
    (hfit : Fits w (f + k)) :
    ∃ y, ExecWithin w program x y (time k) ∧ y.regs res = f ∧ y.regs frontier = f + k ∧
      HnfModColAt w y.mem f (Algorithm.hnfModUnit d ⟨s, hs⟩) (f + k) ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs ss = s ∧ y.regs kk = k ∧
      y.regs pd = x.regs pd ∧ y.regs pz = x.regs pz := by
  have h1 : Fits w 1 := fits_one (by omega)
  obtain ⟨Pd, hPd⟩ : ∃ p, x.regs pd = p := ⟨_, rfl⟩
  obtain ⟨Pz, hPz⟩ : ∃ p, x.regs pz = p := ⟨_, rfl⟩
  rw [hPd] at hpd ⊢
  rw [hPz] at hpz ⊢
  unfold program
  wram_exec [hf, hk]
  refine WP.name fun x₀ hx₀ => ?_
  have hrr : x₀.regs rr = 0 := by subst hx₀; wram_simp
  have hI : LoopInv s k Pd Pz f x.mem (x₀.regs rr) x₀ := by
    rw [hrr]
    subst hx₀
    refine ⟨by wram_simp [hss], by wram_simp [hk], by wram_simp [hPd], by wram_simp [hPz],
      by wram_simp [hf], by wram_simp, by wram_simp [hf, hk], fun a _ => by wram_simp,
      fun r hr => absurd hr (Nat.not_lt_zero _)⟩
  obtain ⟨y, hy, hyI, -⟩ := ExecWithin.loop_count (index := rr) (limit := kk) (N := k) (T := 6)
    (body := body) (LoopInv s k Pd Pz f x.mem) (fun y hy => hy.2.1)
    (fun y hy hn => body_step hfit y hy hn) (by omega) hI
  rw [hrr, Nat.sub_zero] at hy
  refine WP.of_execWithin hy ?_
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, hM, hcells⟩ := hyI
  refine ⟨by unfold time; omega, h₅, h₇, ⟨le_refl _, fun r hr => ?_⟩, hM, h₁, h₂, h₃, h₄⟩
  rw [hcells r hr]
  have hget : (Algorithm.hnfModUnit d ⟨s, hs⟩)[r] = if r = s then (d : ℤ) else 0 := by
    simp [Algorithm.hnfModUnit]
  rw [hget]
  by_cases hrs : r = s
  · rw [ite_eq_left hrs, ite_eq_left hrs]
    exact (hpd.mono_mem hM).mono (by omega)
  · rw [ite_eq_right hrs, ite_eq_right hrs]
    exact (hpz.mono_mem hM).mono (by omega)

/-- `HNFModUnitW.exec` on renamed registers. -/
theorem exec_rename {r' w : ℕ} (g : Fin 10 → Fin r') (hg : g.Injective) (hw : 2 ≤ w)
    (x : Data r') {d f s : ℕ} (hs : s < k) (hss : x.regs (g ss) = s) (hk : x.regs (g kk) = k)
    (hf : x.regs (g frontier) = f) (hpd : IntAt w x.mem (x.regs (g pd)) (d : ℤ) f)
    (hpz : IntAt w x.mem (x.regs (g pz)) 0 f) (hfit : Fits w (f + k)) :
    ∃ y, ExecWithin w (program.rename g) x y (time k) ∧ y.regs (g res) = f ∧
      y.regs (g frontier) = f + k ∧
      HnfModColAt w y.mem f (Algorithm.hnfModUnit d ⟨s, hs⟩) (f + k) ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs (g ss) = s ∧ y.regs (g kk) = k ∧
      y.regs (g pd) = x.regs (g pd) ∧ y.regs (g pz) = x.regs (g pz) ∧
      ∀ i, (∀ i', g i' ≠ i) → y.regs i = x.regs i := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hs hss hk hf hpd hpz hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, hframe⟩

end HNFModUnitW

/-! ### Phase 1 on the word RAM -/

namespace HNFModPhase1W

/-- The accumulator of `HNFModCombineW` (bank register `HNFModCombineW.pacc`). -/
abbrev cPacc : Fin 117 := 92
/-- The explicit columns of `HNFModCombineW` (bank register `HNFModCombineW.pC`). -/
abbrev cPC : Fin 117 := 93
/-- The row of `HNFModCombineW` (bank register `HNFModCombineW.ii`). -/
abbrev cIi : Fin 117 := 94
/-- The dimension of `HNFModCombineW` (bank register `HNFModCombineW.kk`). -/
abbrev cKk : Fin 117 := 95
/-- The modulus of `HNFModCombineW` (bank register `HNFModCombineW.pd`). -/
abbrev cPd : Fin 117 := 96
/-- The radix of `HNFModCombineW` (bank register `HNFModCombineW.beta`). -/
abbrev cBeta : Fin 117 := 97
/-- The half width of `HNFModCombineW` (bank register `HNFModCombineW.half`). -/
abbrev cHalf : Fin 117 := 98
/-- The frontier of `HNFModCombineW` (bank register `HNFModCombineW.frontier`). -/
abbrev cFrontier : Fin 117 := 99
/-- The outputs of `HNFModCombineW` (bank register `HNFModCombineW.pout`). -/
abbrev cPout : Fin 117 := 100
/-- The table of `HNFModInitColW` (bank register `HNFModInitColW.pa`). -/
abbrev iPa : Fin 117 := 45
/-- The column of `HNFModInitColW` (bank register `HNFModInitColW.jj`). -/
abbrev iJj : Fin 117 := 46
/-- The dimension of `HNFModInitColW` (bank register `HNFModInitColW.kk`). -/
abbrev iKk : Fin 117 := 47
/-- The modulus of `HNFModInitColW` (bank register `HNFModInitColW.pd`). -/
abbrev iPd : Fin 117 := 48
/-- The radix of `HNFModInitColW` (bank register `HNFModInitColW.beta`). -/
abbrev iBeta : Fin 117 := 49
/-- The half width of `HNFModInitColW` (bank register `HNFModInitColW.half`). -/
abbrev iHalf : Fin 117 := 50
/-- The frontier of `HNFModInitColW` (bank register `HNFModInitColW.frontier`). -/
abbrev iFrontier : Fin 117 := 51
/-- The new column of `HNFModInitColW` (bank register `HNFModInitColW.res`). -/
abbrev iRes : Fin 117 := 52
/-- The row of `HNFModUnitW` (bank register `HNFModUnitW.ss`). -/
abbrev uSs : Fin 117 := 0
/-- The dimension of `HNFModUnitW` (bank register `HNFModUnitW.kk`). -/
abbrev uKk : Fin 117 := 1
/-- The integer `d` of `HNFModUnitW` (bank register `HNFModUnitW.pd`). -/
abbrev uPd : Fin 117 := 2
/-- The integer `0` of `HNFModUnitW` (bank register `HNFModUnitW.pz`). -/
abbrev uPz : Fin 117 := 3
/-- The frontier of `HNFModUnitW` (bank register `HNFModUnitW.frontier`). -/
abbrev uFrontier : Fin 117 := 4
/-- The new column of `HNFModUnitW` (bank register `HNFModUnitW.res`). -/
abbrev uRes : Fin 117 := 5
/-- The array of `HNFModAppendW` (bank register `HNFModAppendW.src`). -/
abbrev aSrc : Fin 117 := 7
/-- The length of `HNFModAppendW` (bank register `HNFModAppendW.len`). -/
abbrev aLen : Fin 117 := 8
/-- The word of `HNFModAppendW` (bank register `HNFModAppendW.val`). -/
abbrev aVal : Fin 117 := 9
/-- The frontier of `HNFModAppendW` (bank register `HNFModAppendW.frontier`). -/
abbrev aFrontier : Fin 117 := 10
/-- The new array of `HNFModAppendW` (bank register `HNFModAppendW.res`). -/
abbrev aRes : Fin 117 := 11
/-- Input: the table of `A` (preserved). -/
abbrev pa : Fin 117 := 105
/-- Input: the dimension `k` (preserved). -/
abbrev kk : Fin 117 := 106
/-- Input: the integer `d` (preserved). -/
abbrev pd : Fin 117 := 107
/-- Input: the integer `0` (preserved). -/
abbrev pz : Fin 117 := 108
/-- The radix (preserved). -/
abbrev beta : Fin 117 := 109
/-- The half width `w / 2` (preserved). -/
abbrev half : Fin 117 := 110
/-- The frontier. -/
abbrev frontier : Fin 117 := 111
/-- The explicit columns. -/
abbrev pC : Fin 117 := 112
/-- Output: the pivots. -/
abbrev pH : Fin 117 := 113
/-- The counter (column `j`, then level `s`). -/
abbrev jj : Fin 117 := 114
/-- Constant one. -/
abbrev one : Fin 117 := 115
/-- Scratch. -/
abbrev tmp : Fin 117 := 116

/-- Column `j` of the start, appended to the explicit columns. -/
def initBody : Code .standard 117 := ram[
  iPa ← pa; iJj ← jj; iKk ← kk; iPd ← pd; iBeta ← beta; iHalf ← half; iFrontier ← frontier;
  ⟪HNFModInitColW.program.rename (natBank (by norm_num))⟫;
  tmp ← iRes; frontier ← iFrontier;
  aSrc ← pC; aLen ← jj; aVal ← tmp; aFrontier ← frontier;
  ⟪HNFModAppendW.program.rename (natBank (by norm_num))⟫;
  pC ← aRes; frontier ← aFrontier; jj ← jj + one ]

/-- The loop building the start. -/
def initLoop : Code .standard 117 := .loop (.lt jj kk) initBody

/-- Level `s`: the accumulator `d e_s`, the Euclid pass, the pivot appended to the pivots, and the
outputs as the new explicit columns. -/
def levelBody : Code .standard 117 := ram[
  uSs ← jj; uKk ← kk; uPd ← pd; uPz ← pz; uFrontier ← frontier;
  ⟪HNFModUnitW.program.rename (natBank (by norm_num))⟫;
  tmp ← uRes; frontier ← uFrontier;
  cPacc ← tmp; cPC ← pC; cIi ← jj; cKk ← kk; cPd ← pd; cBeta ← beta; cHalf ← half;
  cFrontier ← frontier;
  ⟪HNFModCombineW.program.rename (natBank (by norm_num))⟫;
  tmp ← cPacc; pC ← cPout; frontier ← cFrontier;
  aSrc ← pH; aLen ← jj; aVal ← tmp; aFrontier ← frontier;
  ⟪HNFModAppendW.program.rename (natBank (by norm_num))⟫;
  pH ← aRes; frontier ← aFrontier; jj ← jj + one ]

/-- The loop over the levels. -/
def levelLoop : Code .standard 117 := .loop (.lt jj kk) levelBody

/-- **Phase 1** (`Algorithm.hnfModPhase1 d A k`): the start, then the `k` levels. -/
def program : Code .standard 117 := ram[
  one ← #1; pC ← frontier; jj ← #0; ⟪initLoop⟫; pH ← frontier; jj ← #0; ⟪levelLoop⟫ ]

/-! #### Costs -/

/-- The instruction bound of one column of the start. -/
def initStep (k L K : ℕ) : ℕ := HNFModInitColW.time k L K + 7 * k + 30

/-- The instruction bound of one level. -/
def levelStep (k K : ℕ) : ℕ := HNFModUnitW.time k + HNFModCombineW.time k K + 7 * k + 40

/-- The instruction bound of phase 1, for entries of `A` of bit length at most `L` and
`K = ⌊log₂ d⌋ + 1`. -/
def time (k L K : ℕ) : ℕ := k * (initStep k L K + 2) + k * (levelStep k K + 2) + 20

/-- The cells allocated by one column of the start. -/
def initAlloc (k L K : ℕ) : ℕ := HNFModInitColW.alloc k L K + k + 1

/-- The cells allocated by one level. -/
def levelAlloc (k K : ℕ) : ℕ := k + HNFModCombineW.alloc k K + k + 1

/-- The cells allocated by phase 1. -/
def alloc (k L K : ℕ) : ℕ := k * initAlloc k L K + k * levelAlloc k K

/-! #### Invariants -/

/-- A register at or above the bank is none of the bank registers set by the program. -/
theorem bank_ne {q : Fin 117} (hq : 105 ≤ q.val) :
    q ≠ cPacc ∧ q ≠ cPC ∧ q ≠ cIi ∧ q ≠ cKk ∧ q ≠ cPd ∧ q ≠ cBeta ∧ q ≠ cHalf ∧
      q ≠ cFrontier ∧ q ≠ iPa ∧ q ≠ iJj ∧ q ≠ iKk ∧ q ≠ iPd ∧ q ≠ iBeta ∧ q ≠ iHalf ∧
      q ≠ iFrontier ∧ q ≠ uSs ∧ q ≠ uKk ∧ q ≠ uPd ∧ q ≠ uPz ∧ q ≠ uFrontier ∧ q ≠ aSrc ∧
      q ≠ aLen ∧ q ≠ aVal ∧ q ≠ aFrontier := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩ <;> (intro h; rw [h] at hq; exact absurd hq (by decide))

/-- The registers written by the loops. -/
def loopRegs : List (Fin 117) := [frontier, pC, pH, jj, tmp]

/-- The registers at or above the bank, other than those of `loopRegs`, are those of `x₀`. -/
def Frozen (x₀ y : Data 117) : Prop :=
  ∀ q : Fin 117, 105 ≤ q.val → q ∉ loopRegs → y.regs q = x₀.regs q

/-- The invariant of the start: after `n` columns, the first `n` columns of
`Algorithm.hnfModInit d A`. -/
def InitInv (w d : ℕ) (A : Matrix (Fin k) (Fin k) ℤ) (f E : ℕ) (M₀ : ℕ → ℕ) (x₀ : Data 117)
    (n : ℕ) (y : Data 117) : Prop :=
  Frozen x₀ y ∧
    HnfModColListAt w y.mem (y.regs pC) ((Algorithm.hnfModInit d A).take n) (y.regs frontier) ∧
    f ≤ y.regs frontier ∧ y.regs frontier ≤ f + n * E ∧ (∀ a < f, y.mem a = M₀ a)

/-- The invariant of the levels: after `n` levels, the explicit columns and the `n` pivots of
`Algorithm.hnfModPhase1 d A n`. -/
def LevelInv (w d : ℕ) (A : Matrix (Fin k) (Fin k) ℤ) (f F E : ℕ) (M₀ : ℕ → ℕ)
    (x₀ : Data 117) (n : ℕ) (y : Data 117) : Prop :=
  Frozen x₀ y ∧
    HnfModColListAt w y.mem (y.regs pC) (Algorithm.hnfModPhase1 d A n).2 (y.regs frontier) ∧
    HnfModColPrefixAt w y.mem (y.regs pH) (Algorithm.hnfModPhase1 d A n).1 n (y.regs frontier) ∧
    F ≤ y.regs frontier ∧ y.regs frontier ≤ F + n * E ∧ (∀ a < f, y.mem a = M₀ a)

/-- The start has `k` columns. -/
theorem hnfModInit_length (d : ℕ) (A : Matrix (Fin k) (Fin k) ℤ) :
    (Algorithm.hnfModInit d A).length = k := by
  simp [Algorithm.hnfModInit]

/-- The first `n + 1` columns of the start. -/
theorem hnfModInit_take_succ (d : ℕ) (A : Matrix (Fin k) (Fin k) ℤ) {n : ℕ} (hn : n < k) :
    (Algorithm.hnfModInit d A).take (n + 1) = (Algorithm.hnfModInit d A).take n ++
      [Vector.ofFn fun r : Fin k => A r ⟨n, hn⟩ % (d : ℤ)] := by
  rw [List.take_add_one, List.getElem?_eq_getElem (by rw [hnfModInit_length]; exact hn),
    Option.toList_some]
  simp [Algorithm.hnfModInit]

/-! #### The start -/

/-- **One column of the start.** -/
private theorem init_step {w : ℕ} (hw : 2 ≤ w) {d K L B f : ℕ} (hd0 : 0 < d)
    (hK : Nat.log 2 d + 1 = K) (hL : Nat.log 2 B + 1 = L) {A : Matrix (Fin k) (Fin k) ℤ}
    (hB : ∀ r c, (A r c).natAbs ≤ B) {M₀ : ℕ → ℕ} {x₀ : Data 117} (hx₀kk : x₀.regs kk = k)
    (hx₀one : x₀.regs one = 1) (hx₀beta : x₀.regs beta = radix w)
    (hx₀half : x₀.regs half = w / 2) (hA : IntMatTableAt w M₀ (x₀.regs pa) A f)
    (hdd : IntAt w M₀ (x₀.regs pd) (d : ℤ) f) (hfit : Fits w (f + k * initAlloc k L K))
    (y : Data 117) (hy : InitInv w d A f (initAlloc k L K) M₀ x₀ (y.regs jj) y)
    (hn : y.regs jj < k) :
    ∃ z, ExecWithin w initBody y z (initStep k L K) ∧
      InitInv w d A f (initAlloc k L K) M₀ x₀ (y.regs jj + 1) z ∧ z.regs jj = y.regs jj + 1 := by
  obtain ⟨hfz, hpC, hfF, hFf, hM⟩ := hy
  obtain ⟨n, hnv⟩ : ∃ n, y.regs jj = n := ⟨_, rfl⟩
  rw [hnv] at hn hpC hFf ⊢
  obtain ⟨Fy, hFy⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
  rw [hFy] at hpC hfF hFf
  obtain ⟨PC, hPC⟩ : ∃ p, y.regs pC = p := ⟨_, rfl⟩
  rw [hPC] at hpC
  have hykk : y.regs kk = k := (hfz kk (by decide) (by decide)).trans hx₀kk
  have hyone : y.regs one = 1 := (hfz one (by decide) (by decide)).trans hx₀one
  have hybeta : y.regs beta = radix w := (hfz beta (by decide) (by decide)).trans hx₀beta
  have hyhalf : y.regs half = w / 2 := (hfz half (by decide) (by decide)).trans hx₀half
  have hypa : y.regs pa = x₀.regs pa := hfz pa (by decide) (by decide)
  have hypd : y.regs pd = x₀.regs pd := hfz pd (by decide) (by decide)
  have hlen : ((Algorithm.hnfModInit d A).take n).length = n := by
    rw [List.length_take, hnfModInit_length]; omega
  have hnext : (n + 1) * initAlloc k L K ≤ k * initAlloc k L K := Nat.mul_le_mul_right _ hn
  have hstepE : (n + 1) * initAlloc k L K = n * initAlloc k L K + initAlloc k L K := by ring
  have hIA : initAlloc k L K = HNFModInitColW.alloc k L K + k + 1 := rfl
  have hIA1 : n + 1 ≤ (n + 1) * initAlloc k L K := Nat.le_mul_of_pos_right _ (by omega)
  have hfn : Fits w (n + 1) := hfit.of_le (by omega)
  unfold initStep initBody
  wram_exec [hypa, hnv, hykk, hypd, hybeta, hyhalf, hFy]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
  have hic := HNFModInitColW.exec hw (y₁.comap (natBank (k := 60) (n := 117) (by norm_num)))
    (d := d) (f := Fy) (B := B) (j := n) (A := A) hn hd0 hB
    (by show y₁.regs iBeta = radix w; subst hy₁; wram_simp [hybeta])
    (by show y₁.regs iHalf = w / 2; subst hy₁; wram_simp [hyhalf])
    (by show y₁.regs iFrontier = Fy; subst hy₁; wram_simp [hFy])
    (by show y₁.regs iKk = k; subst hy₁; wram_simp [hykk])
    (by show y₁.regs iJj = n; subst hy₁; wram_simp [hnv])
    (by show IntMatTableAt w y₁.mem (y₁.regs iPa) A Fy; rw [em₁]; subst hy₁; wram_simp [hypa]
        exact (hA.mono_mem hM).mono hfF)
    (by show IntAt w y₁.mem (y₁.regs iPd) _ Fy; rw [em₁]; subst hy₁; wram_simp [hypd]
        exact (hdd.mono_mem hM).mono hfF)
    (by rw [hK, hL]; exact hfit.of_le (by omega))
  rw [hK, hL] at hic
  wram_call hic renamed (natBank_injective _) with y₂
    ⟨⟨hres₂, hcol₂, hF₂, hF₂', hm₂, -, -, -, -, -, -⟩, hout₂⟩
  obtain ⟨F₂, hF₂e⟩ : ∃ F', y₂.regs iFrontier = F' := ⟨_, rfl⟩
  replace hres₂ : y₂.regs iRes = Fy := hres₂
  replace hcol₂ : HnfModColAt w y₂.mem Fy (Vector.ofFn fun r : Fin k => A r ⟨n, hn⟩ % (d : ℤ))
      F₂ := hF₂e ▸ hcol₂
  replace hF₂ : Fy ≤ F₂ := hF₂e ▸ hF₂
  replace hF₂' : F₂ ≤ Fy + HNFModInitColW.alloc k L K := hF₂e ▸ hF₂'
  have hm₂' : ∀ a < Fy, y₂.mem a = y.mem a := fun a ha => by rw [hm₂ a ha, em₁]
  have g₂ : ∀ q : Fin 117, 105 ≤ q.val → y₂.regs q = y₁.regs q := fun q hq =>
    hout₂ q (natBank_ne _ (le_trans (by norm_num) hq))
  have k₂ : ∀ q : Fin 117, 105 ≤ q.val → y₂.regs q = y.regs q := by
    intro q hq
    obtain ⟨-, -, -, -, -, -, -, -, c₁, c₂, c₃, c₄, c₅, c₆, c₇, -⟩ := bank_ne hq
    rw [g₂ q hq]
    subst hy₁
    wram_simp
  have k₂pC : y₂.regs pC = PC := by rw [k₂ pC (by decide), hPC]
  have k₂jj : y₂.regs jj = n := by rw [k₂ jj (by decide), hnv]
  have hpC₂ : HnfModColListAt w y₂.mem PC ((Algorithm.hnfModInit d A).take n) F₂ :=
    (hpC.mono_mem hm₂').mono hF₂
  have hPCF : PC + n ≤ F₂ := by have := hpC₂.1; rw [hlen] at this; exact this
  wram_exec [hres₂, hF₂e, k₂pC, k₂jj]
  refine WP.name fun y₃ hy₃ => ?_
  have em₃ : y₃.mem = y₂.mem := by subst hy₃; rfl
  have hap := HNFModAppendW.exec (w := w)
    (y₃.comap (natBank (k := 14) (n := 117) (by norm_num))) (s := PC) (n := n) (v := Fy)
    (F := F₂) hw
    (by show y₃.regs aSrc = PC; subst hy₃; wram_simp [k₂pC])
    (by show y₃.regs aLen = n; subst hy₃; wram_simp [k₂jj])
    (by show y₃.regs aVal = Fy; subst hy₃; wram_simp)
    (by show y₃.regs aFrontier = F₂; subst hy₃; wram_simp) hPCF (hfit.of_le (by omega))
  wram_call hap renamed (natBank_injective _) with y₄ ⟨⟨hres₄, hF₄, hm₄, -, -, -⟩, hout₄⟩
  replace hres₄ : y₄.regs aRes = F₂ := hres₄
  replace hF₄ : y₄.regs aFrontier = F₂ + n + 1 := hF₄
  have hm₄' : y₄.mem = Function.update (ArrayCopy.copyPrefix y₂.mem PC F₂ n) (F₂ + n) Fy := by
    rw [hm₄, em₃]
  have g₄ : ∀ q : Fin 117, 105 ≤ q.val → y₄.regs q = y₃.regs q := fun q hq =>
    hout₄ q (natBank_ne _ (le_trans (by norm_num) hq))
  have k₄ : ∀ q : Fin 117, 105 ≤ q.val → q ≠ tmp → q ≠ frontier → y₄.regs q = y.regs q := by
    intro q hq b₁ b₂
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, c₁, c₂, c₃, c₄⟩ :=
      bank_ne hq
    rw [g₄ q hq]
    subst hy₃
    wram_simp
    exact k₂ q hq
  have k₄one : y₄.regs one = 1 := by rw [k₄ one (by decide) (by decide) (by decide), hyone]
  have k₄jj : y₄.regs jj = n := by rw [k₄ jj (by decide) (by decide) (by decide), hnv]
  have hnew : HnfModColListAt w y₄.mem F₂ ((Algorithm.hnfModInit d A).take (n + 1))
      (F₂ + n + 1) := by
    rw [hnfModInit_take_succ d A hn, hm₄']
    have h := hpC₂.append hcol₂
    rw [hlen] at h
    exact h
  have hm₄F : ∀ a < F₂, y₄.mem a = y₂.mem a := fun a ha => by
    rw [hm₄', Function.update_of_ne (by omega), ArrayCopy.copyPrefix_outside (by omega)]
  wram_exec [hres₄, hF₄, k₄jj, k₄one]
  refine ⟨⟨fun q hq hS => ?_, by wram_simp; exact hnew, by wram_simp; omega, by wram_simp; omega,
    fun a ha => ?_⟩, by wram_simp⟩
  · have hS' := hS
    simp only [loopRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hS'
    obtain ⟨b₁, b₂, b₃, b₄, b₅⟩ := hS'
    wram_simp
    rw [k₄ q hq b₅ b₁, hfz q hq hS]
  · wram_simp
    rw [hm₄F a (by omega), hm₂' a (by omega), hM a ha]

/-! #### The levels -/

/-- **One level of phase 1.** -/
private theorem level_step {w : ℕ} (hw : 2 ≤ w) {d K f F : ℕ} (hd0 : 0 < d)
    (hK : Nat.log 2 d + 1 = K) {A : Matrix (Fin k) (Fin k) ℤ} {M₀ : ℕ → ℕ} {x₀ : Data 117}
    (hx₀kk : x₀.regs kk = k) (hx₀one : x₀.regs one = 1) (hx₀beta : x₀.regs beta = radix w)
    (hx₀half : x₀.regs half = w / 2) (hdd : IntAt w M₀ (x₀.regs pd) (d : ℤ) f)
    (hz : IntAt w M₀ (x₀.regs pz) 0 f) (hfF : f ≤ F)
    (hfit : Fits w (F + k * levelAlloc k K)) (y : Data 117)
    (hy : LevelInv w d A f F (levelAlloc k K) M₀ x₀ (y.regs jj) y) (hn : y.regs jj < k) :
    ∃ z, ExecWithin w levelBody y z (levelStep k K) ∧
      LevelInv w d A f F (levelAlloc k K) M₀ x₀ (y.regs jj + 1) z ∧
      z.regs jj = y.regs jj + 1 := by
  obtain ⟨hfz, hpC, hpH, hFF, hFE, hM⟩ := hy
  obtain ⟨s, hsv⟩ : ∃ s, y.regs jj = s := ⟨_, rfl⟩
  rw [hsv] at hn hpC hpH hFE ⊢
  obtain ⟨Fy, hFy⟩ : ∃ F', y.regs frontier = F' := ⟨_, rfl⟩
  rw [hFy] at hpC hpH hFF hFE
  obtain ⟨PC, hPC⟩ : ∃ p, y.regs pC = p := ⟨_, rfl⟩
  obtain ⟨PH, hPH⟩ : ∃ p, y.regs pH = p := ⟨_, rfl⟩
  rw [hPC] at hpC
  rw [hPH] at hpH
  have hykk : y.regs kk = k := (hfz kk (by decide) (by decide)).trans hx₀kk
  have hyone : y.regs one = 1 := (hfz one (by decide) (by decide)).trans hx₀one
  have hybeta : y.regs beta = radix w := (hfz beta (by decide) (by decide)).trans hx₀beta
  have hyhalf : y.regs half = w / 2 := (hfz half (by decide) (by decide)).trans hx₀half
  have hypd : y.regs pd = x₀.regs pd := hfz pd (by decide) (by decide)
  have hypz : y.regs pz = x₀.regs pz := hfz pz (by decide) (by decide)
  have hfFy : f ≤ Fy := le_trans hfF hFF
  have hred := Algorithm.hnfModPhase1_red hd0 A s hn.le
  have hCk : (Algorithm.hnfModPhase1 d A s).2.length = k := hred.2.2.2
  have hnext : (s + 1) * levelAlloc k K ≤ k * levelAlloc k K := Nat.mul_le_mul_right _ hn
  have hstepE : (s + 1) * levelAlloc k K = s * levelAlloc k K + levelAlloc k K := by ring
  have hLA : levelAlloc k K = k + HNFModCombineW.alloc k K + k + 1 := rfl
  have hLA1 : s + 1 ≤ (s + 1) * levelAlloc k K := Nat.le_mul_of_pos_right _ (by omega)
  have hfs : Fits w (s + 1) := hfit.of_le (by omega)
  unfold levelStep levelBody
  wram_exec [hsv, hykk, hypd, hypz, hFy]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
  have hun := HNFModUnitW.exec hw (y₁.comap (natBank (k := 10) (n := 117) (by norm_num)))
    (k := k) (d := d) (f := Fy) (s := s) hn
    (by show y₁.regs uSs = s; subst hy₁; wram_simp [hsv])
    (by show y₁.regs uKk = k; subst hy₁; wram_simp [hykk])
    (by show y₁.regs uFrontier = Fy; subst hy₁; wram_simp [hFy])
    (by show IntAt w y₁.mem (y₁.regs uPd) _ Fy; rw [em₁]; subst hy₁; wram_simp [hypd]
        exact (hdd.mono_mem hM).mono hfFy)
    (by show IntAt w y₁.mem (y₁.regs uPz) _ Fy; rw [em₁]; subst hy₁; wram_simp [hypz]
        exact (hz.mono_mem hM).mono hfFy)
    (hfit.of_le (by omega))
  wram_call hun renamed (natBank_injective _) with y₂
    ⟨⟨hres₂, hF₂, hcol₂, hm₂, -, -, -, -⟩, hout₂⟩
  replace hres₂ : y₂.regs uRes = Fy := hres₂
  replace hF₂ : y₂.regs uFrontier = Fy + k := hF₂
  have hm₂' : ∀ a < Fy, y₂.mem a = y.mem a := fun a ha => by rw [hm₂ a ha, em₁]
  have g₂ : ∀ q : Fin 117, 105 ≤ q.val → y₂.regs q = y₁.regs q := fun q hq =>
    hout₂ q (natBank_ne _ (le_trans (by norm_num) hq))
  have k₂ : ∀ q : Fin 117, 105 ≤ q.val → y₂.regs q = y.regs q := by
    intro q hq
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, c₁, c₂, c₃, c₄, c₅, -⟩ := bank_ne hq
    rw [g₂ q hq]
    subst hy₁
    wram_simp
  have k₂pC : y₂.regs pC = PC := by rw [k₂ pC (by decide), hPC]
  have k₂jj : y₂.regs jj = s := by rw [k₂ jj (by decide), hsv]
  have k₂kk : y₂.regs kk = k := by rw [k₂ kk (by decide), hykk]
  have k₂pd : y₂.regs pd = x₀.regs pd := by rw [k₂ pd (by decide), hypd]
  have k₂beta : y₂.regs beta = radix w := by rw [k₂ beta (by decide), hybeta]
  have k₂half : y₂.regs half = w / 2 := by rw [k₂ half (by decide), hyhalf]
  wram_exec [hres₂, hF₂, k₂pC, k₂jj, k₂kk, k₂pd, k₂beta, k₂half]
  refine WP.name fun y₃ hy₃ => ?_
  have em₃ : y₃.mem = y₂.mem := by subst hy₃; rfl
  have hpos : 0 < (Algorithm.hnfModUnit d ⟨s, hn⟩)[(⟨s, hn⟩ : Fin k)] := by
    rw [Algorithm.hnfModUnit_get, ite_eq_left rfl]; exact_mod_cast hd0
  have hcb := HNFModCombineW.exec hw (y₃.comap (natBank (k := 105) (n := 117) (by norm_num)))
    (d := d) (f := Fy + k) (i := ⟨s, hn⟩) (acc := Algorithm.hnfModUnit d ⟨s, hn⟩)
    (C := (Algorithm.hnfModPhase1 d A s).2) hd0 (Algorithm.hnfModRed_unit hd0 ⟨s, hn⟩) hpos
    hred.2.2.1 hCk
    (by show y₃.regs cBeta = radix w; subst hy₃; wram_simp [k₂beta])
    (by show y₃.regs cHalf = w / 2; subst hy₃; wram_simp [k₂half])
    (by show y₃.regs cFrontier = Fy + k; subst hy₃; wram_simp)
    (by show y₃.regs cKk = k; subst hy₃; wram_simp [k₂kk])
    (by show y₃.regs cIi = s; subst hy₃; wram_simp [k₂jj])
    (by show HnfModColAt w y₃.mem (y₃.regs cPacc) _ (Fy + k); rw [em₃]; subst hy₃; wram_simp
        exact hcol₂)
    (by show HnfModColListAt w y₃.mem (y₃.regs cPC) _ (Fy + k); rw [em₃]; subst hy₃
        wram_simp [k₂pC]
        exact (hpC.mono_mem hm₂').mono (by omega))
    (by show IntAt w y₃.mem (y₃.regs cPd) _ (Fy + k); rw [em₃]; subst hy₃; wram_simp [k₂pd]
        exact ((hdd.mono_mem hM).mono hfFy |>.mono_mem hm₂').mono (by omega))
    (by rw [hK]; exact hfit.of_le (by omega))
  rw [hK] at hcb
  wram_call hcb renamed (natBank_injective _) with y₄
    ⟨⟨hacc₄, hout₄', hF₄, hF₄', hm₄, -, -, -, -, -, -⟩, hout₄⟩
  set comb := Algorithm.hnfModCombine d ⟨s, hn⟩ (Algorithm.hnfModUnit d ⟨s, hn⟩)
    (Algorithm.hnfModPhase1 d A s).2 with hcomb
  obtain ⟨U₄, hU₄⟩ : ∃ p, y₄.regs cPacc = p := ⟨_, rfl⟩
  obtain ⟨O₄, hO₄⟩ : ∃ p, y₄.regs cPout = p := ⟨_, rfl⟩
  obtain ⟨F₄, hF₄e⟩ : ∃ F', y₄.regs cFrontier = F' := ⟨_, rfl⟩
  replace hacc₄ : HnfModColAt w y₄.mem U₄ comb.1 F₄ := by rw [← hU₄, ← hF₄e]; exact hacc₄
  replace hout₄' : HnfModColListAt w y₄.mem O₄ comb.2 F₄ := by rw [← hO₄, ← hF₄e]; exact hout₄'
  replace hF₄ : Fy + k ≤ F₄ := hF₄e ▸ hF₄
  replace hF₄' : F₄ ≤ Fy + k + HNFModCombineW.alloc k K := hF₄e ▸ hF₄'
  have hm₄' : ∀ a < Fy + k, y₄.mem a = y₂.mem a := fun a ha => by rw [hm₄ a ha, em₃]
  have g₄ : ∀ q : Fin 117, 105 ≤ q.val → y₄.regs q = y₃.regs q := fun q hq =>
    hout₄ q (natBank_ne _ (le_trans (by norm_num) hq))
  have k₄ : ∀ q : Fin 117, 105 ≤ q.val → q ≠ tmp → q ≠ frontier → y₄.regs q = y.regs q := by
    intro q hq b₁ b₂
    obtain ⟨c₁, c₂, c₃, c₄, c₅, c₆, c₇, c₈, -⟩ := bank_ne hq
    rw [g₄ q hq]
    subst hy₃
    wram_simp
    exact k₂ q hq
  have k₄pH : y₄.regs pH = PH := by rw [k₄ pH (by decide) (by decide) (by decide), hPH]
  have k₄jj : y₄.regs jj = s := by rw [k₄ jj (by decide) (by decide) (by decide), hsv]
  have hpH₄ : HnfModColPrefixAt w y₄.mem PH (Algorithm.hnfModPhase1 d A s).1 s F₄ :=
    ((hpH.mono_mem hm₂').mono (by omega) |>.mono_mem hm₄').mono (by omega)
  have hPHF : PH + s ≤ F₄ := hpH₄.1
  wram_exec [hU₄, hO₄, hF₄e, k₄pH, k₄jj]
  refine WP.name fun y₅ hy₅ => ?_
  have em₅ : y₅.mem = y₄.mem := by subst hy₅; rfl
  have hap := HNFModAppendW.exec (w := w)
    (y₅.comap (natBank (k := 14) (n := 117) (by norm_num))) (s := PH) (n := s) (v := U₄)
    (F := F₄) hw
    (by show y₅.regs aSrc = PH; subst hy₅; wram_simp [k₄pH])
    (by show y₅.regs aLen = s; subst hy₅; wram_simp [k₄jj])
    (by show y₅.regs aVal = U₄; subst hy₅; wram_simp)
    (by show y₅.regs aFrontier = F₄; subst hy₅; wram_simp) hPHF (hfit.of_le (by omega))
  wram_call hap renamed (natBank_injective _) with y₆ ⟨⟨hres₆, hF₆, hm₆, -, -, -⟩, hout₆⟩
  replace hres₆ : y₆.regs aRes = F₄ := hres₆
  replace hF₆ : y₆.regs aFrontier = F₄ + s + 1 := hF₆
  have hm₆' : y₆.mem = Function.update (ArrayCopy.copyPrefix y₄.mem PH F₄ s) (F₄ + s) U₄ := by
    rw [hm₆, em₅]
  have hm₆F : ∀ a < F₄, y₆.mem a = y₄.mem a := fun a ha => by
    rw [hm₆', Function.update_of_ne (by omega), ArrayCopy.copyPrefix_outside (by omega)]
  have g₆ : ∀ q : Fin 117, 105 ≤ q.val → y₆.regs q = y₅.regs q := fun q hq =>
    hout₆ q (natBank_ne _ (le_trans (by norm_num) hq))
  have k₆ : ∀ q : Fin 117, 105 ≤ q.val → q ≠ tmp → q ≠ frontier → q ≠ pC →
      y₆.regs q = y.regs q := by
    intro q hq b₁ b₂ b₃
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, c₁, c₂, c₃, c₄⟩ :=
      bank_ne hq
    rw [g₆ q hq]
    subst hy₅
    wram_simp
    exact k₄ q hq b₁ b₂
  have k₆one : y₆.regs one = 1 := by
    rw [k₆ one (by decide) (by decide) (by decide) (by decide), hyone]
  have k₆jj : y₆.regs jj = s := by
    rw [k₆ jj (by decide) (by decide) (by decide) (by decide), hsv]
  have k₆pC : y₆.regs pC = O₄ := by
    rw [g₆ _ (by decide)]; subst hy₅; wram_simp
  have hsucc := Algorithm.hnfModPhase1_succ d A hn
  have hH's : (Algorithm.hnfModPhase1 d A (s + 1)).1[s] = comb.1 := by
    rw [hsucc]; simp [hcomb]
  have hH'j : ∀ (j : ℕ) (hj : j < k), j < s →
      (Algorithm.hnfModPhase1 d A (s + 1)).1[j] = (Algorithm.hnfModPhase1 d A s).1[j] := by
    intro j hj hjs
    rw [hsucc]
    simp only [Vector.getElem_set_ne _ _ (show s ≠ j by omega)]
  have hC' : (Algorithm.hnfModPhase1 d A (s + 1)).2 = comb.2 := by rw [hsucc]
  have hnewH : HnfModColPrefixAt w y₆.mem F₄ (Algorithm.hnfModPhase1 d A (s + 1)).1 (s + 1)
      (F₄ + s + 1) := by
    rw [hm₆']
    exact hpH₄.append hn (by rw [hH's]; exact hacc₄) hH'j
  have hnewC : HnfModColListAt w y₆.mem O₄ (Algorithm.hnfModPhase1 d A (s + 1)).2
      (F₄ + s + 1) := by
    rw [hC']; exact (hout₄'.mono_mem hm₆F).mono (by omega)
  wram_exec [hres₆, hF₆, k₆jj, k₆one]
  refine ⟨⟨fun q hq hS => ?_, ?_, by wram_simp; exact hnewH, by wram_simp; omega,
    by wram_simp; omega, fun a ha => ?_⟩, by wram_simp⟩
  · have hS' := hS
    simp only [loopRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hS'
    obtain ⟨b₁, b₂, b₃, b₄, b₅⟩ := hS'
    wram_simp
    rw [k₆ q hq b₅ b₁ b₂, hfz q hq hS]
  · wram_simp
    rw [k₆pC]
    exact hnewC
  · wram_simp
    rw [hm₆F a (by omega), hm₄' a (by omega), hm₂' a (by omega), hM a ha]

/-! #### Phase 1 -/

/-- **Phase 1 on the word RAM.** For an integer `k × k` matrix `A` at `pa` (`IntMatTableAt`) with
entries at most `B` in absolute value, the integers `d > 0` at `pd` and `0` at `pz`, all below the
frontier `f`, the program leaves in `pH` the array of the `k` pivots
`(Algorithm.hnfModPhase1 d A k).1`, within `time k L K` instructions and `alloc k L K` cells,
`L = ⌊log₂ B⌋ + 1` and `K = ⌊log₂ d⌋ + 1`. Memory below `f` and the input registers are
unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 117) {d f B : ℕ} {A : Matrix (Fin k) (Fin k) ℤ}
    (hd0 : 0 < d) (hB : ∀ r c, (A r c).natAbs ≤ B) (hbeta : x.regs beta = radix w)
    (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f) (hk : x.regs kk = k)
    (hA : IntMatTableAt w x.mem (x.regs pa) A f) (hdd : IntAt w x.mem (x.regs pd) (d : ℤ) f)
    (hz : IntAt w x.mem (x.regs pz) 0 f)
    (hfit : Fits w (f + alloc k (Nat.log 2 B + 1) (Nat.log 2 d + 1))) :
    ∃ y, ExecWithin w program x y (time k (Nat.log 2 B + 1) (Nat.log 2 d + 1)) ∧
      HnfModColPrefixAt w y.mem (y.regs pH) (Algorithm.hnfModPhase1 d A k).1 k
        (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc k (Nat.log 2 B + 1) (Nat.log 2 d + 1) ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs beta = radix w ∧ y.regs half = w / 2 ∧
      y.regs kk = k ∧ y.regs pa = x.regs pa ∧ y.regs pd = x.regs pd ∧
      y.regs pz = x.regs pz := by
  obtain ⟨K, hK⟩ : ∃ K, Nat.log 2 d + 1 = K := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L, Nat.log 2 B + 1 = L := ⟨_, rfl⟩
  rw [hK, hL] at hfit ⊢
  unfold alloc at hfit ⊢
  unfold time
  have h1 : Fits w 1 := fits_one (by omega)
  have hff : Fits w f := hfit.of_le (by omega)
  unfold program
  wram_exec [hf]
  refine WP.name fun x₀ hx₀ => ?_
  have em₀ : x₀.mem = x.mem := by subst hx₀; rfl
  have e : x₀.regs one = 1 ∧ x₀.regs pC = f ∧ x₀.regs jj = 0 ∧ x₀.regs frontier = f ∧
      x₀.regs kk = k ∧ x₀.regs beta = radix w ∧ x₀.regs half = w / 2 ∧
      x₀.regs pa = x.regs pa ∧ x₀.regs pd = x.regs pd ∧ x₀.regs pz = x.regs pz := by
    subst hx₀
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> wram_simp [hf, hk, hbeta, hhalf]
  obtain ⟨e₁, e₂, e₃, e₄, e₅, e₆, e₇, e₈, e₉, e₁₀⟩ := e
  have hI : InitInv w d A f (initAlloc k L K) x.mem x₀ (x₀.regs jj) x₀ := by
    rw [e₃]
    refine ⟨fun _ _ _ => rfl, ?_, by rw [e₄], by rw [e₄]; omega, fun a _ => by rw [em₀]⟩
    rw [e₂, e₄, List.take_zero]
    exact HnfModColListAt.nil (le_refl f)
  obtain ⟨x₁, hx₁, hx₁I, -⟩ := ExecWithin.loop_count (index := jj) (limit := kk) (N := k)
    (T := initStep k L K) (body := initBody)
    (fun n y => InitInv w d A f (initAlloc k L K) x.mem x₀ n y)
    (fun y hy => (hy.1 kk (by decide) (by decide)).trans e₅)
    (fun y hy hn => init_step hw hd0 hK hL hB e₅ e₁ e₆ e₇ (by rw [e₈]; exact hA)
      (by rw [e₉]; exact hdd) (hfit.of_le (by omega)) y hy hn)
    (by omega) hI
  rw [e₃, Nat.sub_zero] at hx₁
  refine WP.of_execWithin hx₁ ?_
  obtain ⟨hx₁fz, hx₁C, hx₁f, hx₁F, hx₁M⟩ := hx₁I
  rw [List.take_of_length_le (le_of_eq (hnfModInit_length d A))] at hx₁C
  obtain ⟨F₁, hF₁⟩ : ∃ F, x₁.regs frontier = F := ⟨_, rfl⟩
  rw [hF₁] at hx₁C hx₁f hx₁F
  have hff₁ : Fits w F₁ := hfit.of_le (by omega)
  wram_exec [hF₁]
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : x₂.mem = x₁.mem := by subst hx₂; rfl
  have g : ∀ q : Fin 117, 105 ≤ q.val → q ∉ loopRegs → x₂.regs q = x₀.regs q := by
    intro q hq hS
    have hS' := hS
    simp only [loopRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hS'
    obtain ⟨b₁, b₂, b₃, b₄, b₅⟩ := hS'
    subst hx₂
    wram_simp
    exact hx₁fz q hq hS
  have f₁ : x₂.regs jj = 0 ∧ x₂.regs pH = F₁ ∧ x₂.regs pC = x₁.regs pC ∧
      x₂.regs frontier = F₁ := by
    subst hx₂
    refine ⟨?_, ?_, ?_, ?_⟩ <;> wram_simp [hF₁]
  obtain ⟨f₁jj, f₁pH, f₁pC, f₁fr⟩ := f₁
  have hJ : LevelInv w d A f F₁ (levelAlloc k K) x.mem x₂ (x₂.regs jj) x₂ := by
    rw [f₁jj]
    refine ⟨fun _ _ _ => rfl, ?_, ?_, by rw [f₁fr], by rw [f₁fr]; omega,
      fun a ha => by rw [em₂, hx₁M a ha]⟩
    · rw [f₁pC, f₁fr, em₂]
      simpa [Algorithm.hnfModPhase1] using hx₁C
    · rw [f₁pH, f₁fr]
      exact HnfModColPrefixAt.zero (le_refl F₁)
  have g₂ : ∀ q : Fin 117, 105 ≤ q.val → q ∉ loopRegs → q ≠ one → x₂.regs q = x.regs q := by
    intro q hq hS hone
    have hS' := hS
    simp only [loopRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hS'
    obtain ⟨b₁, b₂, b₃, b₄, b₅⟩ := hS'
    rw [g q hq hS]
    subst hx₀
    wram_simp
  obtain ⟨y, hy, hyI, -⟩ := ExecWithin.loop_count (index := jj) (limit := kk) (N := k)
    (T := levelStep k K) (body := levelBody)
    (fun n y => LevelInv w d A f F₁ (levelAlloc k K) x.mem x₂ n y)
    (fun y hy => (hy.1 kk (by decide) (by decide)).trans (by rw [g kk (by decide) (by decide), e₅]))
    (fun y hy hn => level_step hw hd0 hK (f := f) (F := F₁)
      (by rw [g kk (by decide) (by decide), e₅]) (by rw [g one (by decide) (by decide), e₁])
      (by rw [g beta (by decide) (by decide), e₆]) (by rw [g half (by decide) (by decide), e₇])
      (by rw [g₂ pd (by decide) (by decide) (by decide)]; exact hdd)
      (by rw [g₂ pz (by decide) (by decide) (by decide)]; exact hz) hx₁f (hfit.of_le (by omega)) y hy hn)
    (by omega) hJ
  rw [f₁jj, Nat.sub_zero] at hy
  refine WP.of_execWithin hy ?_
  obtain ⟨hyfz, -, hyH, hyF, hyF', hyM⟩ := hyI
  have hreg : ∀ q : Fin 117, 105 ≤ q.val → q ∉ loopRegs → q ≠ one → y.regs q = x.regs q :=
    fun q hq hS hone => by rw [hyfz q hq hS, g₂ q hq hS hone]
  refine ⟨by omega, hyH, by omega, by omega, hyM, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hreg beta (by decide) (by decide) (by decide), hbeta]
  · rw [hreg half (by decide) (by decide) (by decide), hhalf]
  · rw [hreg kk (by decide) (by decide) (by decide), hk]
  · rw [hreg pa (by decide) (by decide) (by decide)]
  · rw [hreg pd (by decide) (by decide) (by decide)]
  · rw [hreg pz (by decide) (by decide) (by decide)]

/-- `HNFModPhase1W.exec` on renamed registers. -/
theorem exec_rename {r' w : ℕ} (g : Fin 117 → Fin r') (hg : g.Injective) (hw : 2 ≤ w)
    (x : Data r') {d f B : ℕ} {A : Matrix (Fin k) (Fin k) ℤ} (hd0 : 0 < d)
    (hB : ∀ r c, (A r c).natAbs ≤ B) (hbeta : x.regs (g beta) = radix w)
    (hhalf : x.regs (g half) = w / 2) (hf : x.regs (g frontier) = f) (hk : x.regs (g kk) = k)
    (hA : IntMatTableAt w x.mem (x.regs (g pa)) A f)
    (hdd : IntAt w x.mem (x.regs (g pd)) (d : ℤ) f) (hz : IntAt w x.mem (x.regs (g pz)) 0 f)
    (hfit : Fits w (f + alloc k (Nat.log 2 B + 1) (Nat.log 2 d + 1))) :
    ∃ y, ExecWithin w (program.rename g) x y (time k (Nat.log 2 B + 1) (Nat.log 2 d + 1)) ∧
      HnfModColPrefixAt w y.mem (y.regs (g pH)) (Algorithm.hnfModPhase1 d A k).1 k
        (y.regs (g frontier)) ∧
      f ≤ y.regs (g frontier) ∧
      y.regs (g frontier) ≤ f + alloc k (Nat.log 2 B + 1) (Nat.log 2 d + 1) ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs (g beta) = radix w ∧ y.regs (g half) = w / 2 ∧
      y.regs (g kk) = k ∧ y.regs (g pa) = x.regs (g pa) ∧ y.regs (g pd) = x.regs (g pd) ∧
      y.regs (g pz) = x.regs (g pz) ∧ ∀ i, (∀ i', g i' ≠ i) → y.regs i = x.regs i := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hd0 hB hbeta hhalf hf hk hA hdd hz hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, hframe⟩

end HNFModPhase1W

end ShortestVectorLIP.WordRAM
