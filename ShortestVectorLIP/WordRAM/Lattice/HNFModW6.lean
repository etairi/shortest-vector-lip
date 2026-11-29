import ShortestVectorLIP.WordRAM.Lattice.HNFModW5

/-!
# The Hermite normal form modulo the determinant on the word RAM, VI: the code of [KB79]

The last part of the word-RAM implementation of `Algorithm.hnfModOracle`, the Hermite normal form
modulo the determinant that implements the cited oracle [KB79] of Lemma 1 of the paper
(`SquareHNFOracle`). It assembles the program and proves the contract
`SquareHNFCode Algorithm.hnfModOracle` of `WordRAM/OracleContracts.lean` (`hnfModCode`), which
replaces the hypothesis [KB79] by a proof. It proves no numbered lemma of the paper.

## Programs

* `HNFModOutW.program` (13 registers): the output table (`IntMatTableAt`) of
  `Algorithm.hnfModMat H` from the array of the columns of `H`: the header `k, k`, then for every
  index `t < k²` the pointer to the entry `H[t mod k][t div k]`, which is entry `(t div k, t mod k)`
  of the matrix (row-major order). The integers are shared with the columns.
* `HNFModW.program` (135 registers; `BareissElimColsW`, `IntOfNat`, `HNFModPhase1W`,
  `HNFModPhase2W` and `HNFModOutW` in the bank `0, …, 116`): Bareiss elimination of the input
  table (`BareissElimColsW` on its `k` columns); if fewer than `k` pivots are found, the result is
  the input itself (then `Algorithm.hnfModDet A = 0` and `Algorithm.hnfModRun A = A`); otherwise
  the modulus `d = |pivotDet| = |det A|` (`Algorithm.hnfMod_bareiss_natAbs`, `IntOfNat` on the
  magnitude block), the integer `0`, phase 1, phase 2 and the output table, which is
  `Algorithm.hnfModRun A` (`Algorithm.hnfModRun_eq`).

## Costs and the contract

`HNFModW.time A` and `HNFModW.alloc A` are the costs of Bareiss elimination for entries at most
`2^s`, `s = intMatSize A`, plus, only when `Algorithm.hnfModDet A ≠ 0`, those of the main part in
`k`, `L = s + 1` and `K = ⌊log₂ d⌋ + 1`. All parameters are at most `N = 4 (s + 1)²`
(`HNFModW.params_le`: `k ≤ s`, `K ≤ k (s + ⌊log₂ k⌋ + 1) + 1` by
`Algorithm.hnfModDet_log_le_of_bitLength`, and the bit length of Hadamard's bound of the
elimination), and every cost is a polynomial in them of degree at most `6`, so both are at most
`citedPolyBound 12 s = (12 (s + 1))^12` (`HNFModW.time_le`, `HNFModW.alloc_le`). The output entries
are at most `|det A|` in absolute value (`Algorithm.hnfModRun_abs_le`), which gives `run_size`.

## Main results

* `HNFModOutW.exec`, `HNFModW.exec`: the output table and the whole program.
* `hnfModCode : SquareHNFCode Algorithm.hnfModOracle`, with the constant `c = 12`.
-/

namespace ShortestVectorLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword Cslib.LinearAlgebra

variable {k : ℕ}

/-- The row of a row-major index. -/
theorem hnfMod_rowMajor_div {i j : ℕ} (hj : j < k) : (i * k + j) / k = i := by
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hj, Nat.zero_add]

/-- The column of a row-major index. -/
theorem hnfMod_rowMajor_mod {i j : ℕ} (hj : j < k) : (i * k + j) % k = j := by
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]

/-! ### The output table -/

namespace HNFModOutW

/-- Input: the array of the columns (preserved). -/
abbrev pcols : Fin 13 := 0
/-- Input: the dimension `k` (preserved). -/
abbrev kk : Fin 13 := 1
/-- The frontier. -/
abbrev frontier : Fin 13 := 2
/-- Output: the table. -/
abbrev res : Fin 13 := 3
/-- Constant one. -/
abbrev one : Fin 13 := 4
/-- Constant two. -/
abbrev two : Fin 13 := 5
/-- The index `t` of the entry. -/
abbrev tt : Fin 13 := 6
/-- The number `k²` of entries. -/
abbrev nn : Fin 13 := 7
/-- The row `t div k`. -/
abbrev rr : Fin 13 := 8
/-- The column `t mod k`. -/
abbrev cc : Fin 13 := 9
/-- Address scratch. -/
abbrev addr : Fin 13 := 10
/-- The pointer to the column. -/
abbrev tmp : Fin 13 := 11
/-- The pointer to the entry. -/
abbrev val : Fin 13 := 12

/-- Entry `t`: the pointer to row `t div k` of column `t mod k`, in cell `t` of the table. -/
def body : Code .standard 13 := ram[
  rr ← tt / kk; cc ← tt % kk; addr ← pcols + cc; tmp ← *addr; addr ← tmp + rr; val ← *addr;
  addr ← res + two; addr ← addr + tt; *addr ← val; tt ← tt + one ]

/-- The loop over the entries. -/
def loop : Code .standard 13 := .loop (.lt tt nn) body

/-- **The output table** of the matrix with the given columns: the header, then the entries in
row-major order. -/
def program : Code .standard 13 := ram[
  one ← #1; two ← #2; res ← frontier; *res ← kk; addr ← res + one; *addr ← kk;
  nn ← kk * kk; frontier ← res + two; frontier ← frontier + nn; tt ← #0; ⟪loop⟫ ]

/-- The instruction bound. -/
def time (k : ℕ) : ℕ := k * k * 12 + 20

/-- The invariant of the loop: after `n` entries, the cells `f + 2 + t`, `t < n`, hold the
pointers to the entries `(t div k, t mod k)`. -/
def LoopInv (kv Pc f : ℕ) (M₀ : ℕ → ℕ) (n : ℕ) (y : Data 13) : Prop :=
  y.regs pcols = Pc ∧ y.regs kk = kv ∧ y.regs res = f ∧ y.regs one = 1 ∧ y.regs two = 2 ∧
    y.regs nn = kv * kv ∧ y.regs frontier = f + 2 + kv * kv ∧ y.mem f = kv ∧
    y.mem (f + 1) = kv ∧ (∀ a < f, y.mem a = M₀ a) ∧
    ∀ t < n, y.mem (f + 2 + t) = M₀ (M₀ (Pc + t % kv) + t / kv)

/-- **One entry.** -/
private theorem body_step {w : ℕ} {kv Pc f : ℕ} {M₀ : ℕ → ℕ}
    (hcol : ∀ j < kv, Pc + j < f ∧ M₀ (Pc + j) + kv ≤ f) (hfit : Fits w (f + 2 + kv * kv))
    (y : Data 13) (hy : LoopInv kv Pc f M₀ (y.regs tt) y) (hn : y.regs tt < kv * kv) :
    ∃ z, ExecWithin w body y z 10 ∧ LoopInv kv Pc f M₀ (y.regs tt + 1) z ∧
      z.regs tt = y.regs tt + 1 := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, hM, hcells⟩ := hy
  obtain ⟨n, hnv⟩ : ∃ n, y.regs tt = n := ⟨_, rfl⟩
  rw [hnv] at hn hcells ⊢
  have hk0 : 0 < kv := by
    rcases Nat.eq_zero_or_pos kv with h | h
    · rw [h] at hn; omega
    · exact h
  have hmod : n % kv < kv := Nat.mod_lt _ hk0
  have hdiv : n / kv < kv := (Nat.div_lt_iff_lt_mul hk0).2 hn
  obtain ⟨hc₁, hc₂⟩ := hcol (n % kv) hmod
  obtain ⟨Q, hQ⟩ : ∃ q, M₀ (Pc + n % kv) = q := ⟨_, rfl⟩
  rw [hQ] at hc₂
  have hrd₁ : y.mem (Pc + n % kv) = Q := by rw [hM _ hc₁, hQ]
  have hrd₂ : y.mem (Q + n / kv) = M₀ (Q + n / kv) := hM _ (by omega)
  have hf₁ : Fits w (n / kv) := hfit.of_le (by have := Nat.div_le_self n kv; omega)
  have hf₂ : Fits w (n % kv) := hfit.of_le (by omega)
  have hf₃ : Fits w (Pc + n % kv) := hfit.of_le (by omega)
  have hf₄ : Fits w (Q + n / kv) := hfit.of_le (by omega)
  have hf₅ : Fits w (f + 2) := hfit.of_le (by omega)
  have hf₆ : Fits w (f + 2 + n) := hfit.of_le (by omega)
  have hf₇ : Fits w (n + 1) := hfit.of_le (by omega)
  unfold body
  wram_exec [hnv, h₂, h₁, hrd₁, hrd₂, h₃, h₅, h₄]
  refine ⟨⟨by wram_simp [h₁], by wram_simp [h₂], by wram_simp [h₃], by wram_simp [h₄],
    by wram_simp [h₅], by wram_simp [h₆], by wram_simp [h₇], by wram_simp; exact h₈,
    by wram_simp; exact h₉, fun a ha => by wram_simp; exact hM a ha, fun t ht => ?_⟩,
    by wram_simp⟩
  rcases Nat.lt_succ_iff_lt_or_eq.mp ht with hlt | rfl
  · wram_simp
    exact hcells t hlt
  · wram_simp
    rw [hQ]

/-- **The output table on the word RAM.** For the array of the columns of `H` at `pcols`
(`HnfModColPrefixAt` with all `k` columns) below the frontier `f`, the program writes the table of
`Algorithm.hnfModMat H` at `f` (`IntMatTableAt`), sharing the integers of the columns, within
`12 k² + 20` instructions, and sets the frontier to `f + 2 + k²`. -/
theorem exec {w : ℕ} (x : Data 13) {f : ℕ} {H : Vector (Vector ℤ k) k} (hw : 2 ≤ w)
    (hk : x.regs kk = k) (hf : x.regs frontier = f)
    (hcols : HnfModColPrefixAt w x.mem (x.regs pcols) H k f)
    (hfit : Fits w (f + 2 + k * k)) :
    ∃ y, ExecWithin w program x y (time k) ∧ y.regs res = f ∧
      y.regs frontier = f + 2 + k * k ∧
      IntMatTableAt w y.mem f (Algorithm.hnfModMat H) (f + 2 + k * k) ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs pcols = x.regs pcols ∧ y.regs kk = k := by
  obtain ⟨Pc, hPc⟩ : ∃ p, x.regs pcols = p := ⟨_, rfl⟩
  rw [hPc] at hcols ⊢
  have hcol : ∀ j < k, Pc + j < f ∧ x.mem (Pc + j) + k ≤ f := fun j hj =>
    ⟨by have := hcols.1; omega, (hcols.2 j hj hj).1⟩
  have h1 : Fits w 1 := fits_one (by omega)
  have h2 : Fits w 2 := by
    unfold Fits
    calc (2 : ℕ) < 2 ^ 2 := by norm_num
      _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw
  have hf₁ : Fits w (f + 1) := hfit.of_le (by omega)
  have hf₂ : Fits w (f + 2) := hfit.of_le (by omega)
  have hf₃ : Fits w (k * k) := hfit.of_le (by omega)
  unfold program
  wram_exec [hf, hk]
  refine WP.name fun x₀ hx₀ => ?_
  have hI : LoopInv k Pc f x.mem (x₀.regs tt) x₀ := by
    have htt : x₀.regs tt = 0 := by subst hx₀; wram_simp
    rw [htt]
    subst hx₀
    refine ⟨by wram_simp [hPc], by wram_simp [hk], by wram_simp [hf], by wram_simp,
      by wram_simp, by wram_simp [hk], by wram_simp [hf, hk], by wram_simp [hf, hk],
      by wram_simp [hf, hk], fun a ha => by wram_simp, fun t ht => absurd ht (Nat.not_lt_zero _)⟩
  have htt : x₀.regs tt = 0 := by subst hx₀; wram_simp
  obtain ⟨y, hy, hyI, -⟩ := ExecWithin.loop_count (index := tt) (limit := nn) (N := k * k)
    (T := 10) (body := body) (LoopInv k Pc f x.mem) (fun y hy => hy.2.2.2.2.2.1)
    (fun y hy hn => body_step hcol hfit y hy hn) (by omega) hI
  rw [htt, Nat.sub_zero] at hy
  refine WP.of_execWithin hy ?_
  obtain ⟨h₁, h₂, h₃, -, -, -, h₇, h₈, h₉, hM, hcells⟩ := hyI
  refine ⟨by unfold time; omega, h₃, h₇, ?_, hM, h₁, h₂⟩
  refine intMatTableAt_iff.2 ⟨le_refl _, h₈, h₉, fun i j => ?_⟩
  have hidx := rowMajor_lt i.isLt j.isLt
  rw [hcells _ hidx, hnfMod_rowMajor_div j.isLt, hnfMod_rowMajor_mod j.isLt,
    Algorithm.hnfModMat_apply]
  have hc := (hcols.2 j j.isLt j.isLt).2 i i.isLt
  simp only [Fin.getElem_fin]
  exact (hc.mono_mem hM).mono (by omega)

/-- `HNFModOutW.exec` on renamed registers. -/
theorem exec_rename {r' w : ℕ} (g : Fin 13 → Fin r') (hg : g.Injective) (x : Data r') {f : ℕ}
    {H : Vector (Vector ℤ k) k} (hw : 2 ≤ w) (hk : x.regs (g kk) = k)
    (hf : x.regs (g frontier) = f)
    (hcols : HnfModColPrefixAt w x.mem (x.regs (g pcols)) H k f)
    (hfit : Fits w (f + 2 + k * k)) :
    ∃ y, ExecWithin w (program.rename g) x y (time k) ∧ y.regs (g res) = f ∧
      y.regs (g frontier) = f + 2 + k * k ∧
      IntMatTableAt w y.mem f (Algorithm.hnfModMat H) (f + 2 + k * k) ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs (g pcols) = x.regs (g pcols) ∧
      y.regs (g kk) = k ∧ ∀ i, (∀ i', g i' ≠ i) → y.regs i = x.regs i := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec (x.comap g) hw hk hf hcols hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, hframe⟩

end HNFModOutW

/-- The integer `0`: two zero cells. -/
theorem hnfMod_intAt_zero {w : ℕ} {m : ℕ → ℕ} {p : ℕ} (h0 : m p = 0) (h1 : m (p + 1) = 0) :
    IntAt w m p 0 (p + 2) := by
  refine ⟨by rw [h0]; simp, ?_, ?_⟩
  · rw [Int.natAbs_zero]; exact holds_zero h1
  · rw [Int.natAbs_zero]; unfold blockEnd; simp

/-! ### The program -/

namespace HNFModW

/-- The table of `BareissElimColsW` (bank register `BareissElimColsW.ptab`). -/
abbrev bPtab : Fin 135 := 95
/-- The column limit of `BareissElimColsW` (bank register `BareissElimColsW.lim`). -/
abbrev bLim : Fin 135 := 96
/-- The radix of `BareissElimColsW` (bank register `BareissElimColsW.beta`). -/
abbrev bBeta : Fin 135 := 97
/-- The half width of `BareissElimColsW` (bank register `BareissElimColsW.half`). -/
abbrev bHalf : Fin 135 := 98
/-- The frontier of `BareissElimColsW` (bank register `BareissElimColsW.frontier`). -/
abbrev bFrontier : Fin 135 := 99
/-- The final state of `BareissElimColsW` (bank register `BareissElimColsW.res`). -/
abbrev bRes : Fin 135 := 100
/-- The block of `IntOfNat` (bank register `IntOfNat.pa`). -/
abbrev oPa : Fin 135 := 11
/-- The radix of `IntOfNat` (bank register `IntOfNat.beta`). -/
abbrev oBeta : Fin 135 := 12
/-- The frontier of `IntOfNat` (bank register `IntOfNat.frontier`). -/
abbrev oFrontier : Fin 135 := 13
/-- The integer of `IntOfNat` (bank register `IntOfNat.res`). -/
abbrev oRes : Fin 135 := 14
/-- The table of `HNFModPhase1W` (bank register `HNFModPhase1W.pa`). -/
abbrev p1Pa : Fin 135 := 105
/-- The dimension of `HNFModPhase1W` (bank register `HNFModPhase1W.kk`). -/
abbrev p1Kk : Fin 135 := 106
/-- The modulus of `HNFModPhase1W` (bank register `HNFModPhase1W.pd`). -/
abbrev p1Pd : Fin 135 := 107
/-- The integer `0` of `HNFModPhase1W` (bank register `HNFModPhase1W.pz`). -/
abbrev p1Pz : Fin 135 := 108
/-- The radix of `HNFModPhase1W` (bank register `HNFModPhase1W.beta`). -/
abbrev p1Beta : Fin 135 := 109
/-- The half width of `HNFModPhase1W` (bank register `HNFModPhase1W.half`). -/
abbrev p1Half : Fin 135 := 110
/-- The frontier of `HNFModPhase1W` (bank register `HNFModPhase1W.frontier`). -/
abbrev p1Frontier : Fin 135 := 111
/-- The pivots of `HNFModPhase1W` (bank register `HNFModPhase1W.pH`). -/
abbrev p1PH : Fin 135 := 113
/-- The columns of `HNFModPhase2W` (bank register `HNFModPhase2W.pH`). -/
abbrev p2PH : Fin 135 := 90
/-- The dimension of `HNFModPhase2W` (bank register `HNFModPhase2W.kk`). -/
abbrev p2Kk : Fin 135 := 91
/-- The modulus of `HNFModPhase2W` (bank register `HNFModPhase2W.pd`). -/
abbrev p2Pd : Fin 135 := 92
/-- The radix of `HNFModPhase2W` (bank register `HNFModPhase2W.beta`). -/
abbrev p2Beta : Fin 135 := 93
/-- The half width of `HNFModPhase2W` (bank register `HNFModPhase2W.half`). -/
abbrev p2Half : Fin 135 := 94
/-- The frontier of `HNFModPhase2W` (bank register `HNFModPhase2W.frontier`). -/
abbrev p2Frontier : Fin 135 := 95
/-- The result of `HNFModPhase2W` (bank register `HNFModPhase2W.pout`). -/
abbrev p2Pout : Fin 135 := 96
/-- The columns of `HNFModOutW` (bank register `HNFModOutW.pcols`). -/
abbrev tPcols : Fin 135 := 0
/-- The dimension of `HNFModOutW` (bank register `HNFModOutW.kk`). -/
abbrev tKk : Fin 135 := 1
/-- The frontier of `HNFModOutW` (bank register `HNFModOutW.frontier`). -/
abbrev tFrontier : Fin 135 := 2
/-- The table of `HNFModOutW` (bank register `HNFModOutW.res`). -/
abbrev tRes : Fin 135 := 3
/-- Input: the table of `A` (preserved). -/
abbrev pa : Fin 135 := 117
/-- The radix (preserved). -/
abbrev beta : Fin 135 := 118
/-- The half width `w / 2` (preserved). -/
abbrev half : Fin 135 := 119
/-- The frontier. -/
abbrev frontier : Fin 135 := 120
/-- Output: the table of the normal form. -/
abbrev res : Fin 135 := 121
/-- Constant one. -/
abbrev one : Fin 135 := 122
/-- Constant two. -/
abbrev two : Fin 135 := 123
/-- Constant zero. -/
abbrev zero : Fin 135 := 124
/-- The dimension `k`. -/
abbrev kr : Fin 135 := 125
/-- The final state of the elimination. -/
abbrev qst : Fin 135 := 126
/-- The number of pivots. -/
abbrev cnt : Fin 135 := 127
/-- Address scratch. -/
abbrev addr : Fin 135 := 128
/-- The pointer to the pivot determinant. -/
abbrev pdet : Fin 135 := 129
/-- Scratch. -/
abbrev tmp : Fin 135 := 130
/-- The integer `d`. -/
abbrev pd : Fin 135 := 131
/-- The integer `0`. -/
abbrev pz : Fin 135 := 132
/-- The pivots of phase 1. -/
abbrev pH : Fin 135 := 133
/-- The columns of the normal form. -/
abbrev pcols : Fin 135 := 134

/-- The main part, for `k` pivots: the modulus `d = |pivotDet|` (`IntOfNat` on the magnitude
block), the integer `0`, phase 1, phase 2 and the output table. -/
def mainPart : Code .standard 135 := ram[
  addr ← qst + one; pdet ← *addr; tmp ← pdet + one;
  oPa ← tmp; oBeta ← beta; oFrontier ← frontier;
  ⟪IntOfNat.program.rename (natBank (by norm_num))⟫;
  pd ← oRes; frontier ← oFrontier;
  pz ← frontier; *pz ← zero; addr ← pz + one; *addr ← zero; frontier ← pz + two;
  p1Pa ← pa; p1Kk ← kr; p1Pd ← pd; p1Pz ← pz; p1Beta ← beta; p1Half ← half;
  p1Frontier ← frontier;
  ⟪HNFModPhase1W.program.rename (natBank (by norm_num))⟫;
  pH ← p1PH; frontier ← p1Frontier;
  p2PH ← pH; p2Kk ← kr; p2Pd ← pd; p2Beta ← beta; p2Half ← half; p2Frontier ← frontier;
  ⟪HNFModPhase2W.program.rename (natBank (by norm_num))⟫;
  pcols ← p2Pout; frontier ← p2Frontier;
  tPcols ← pcols; tKk ← kr; tFrontier ← frontier;
  ⟪HNFModOutW.program.rename (natBank (by norm_num))⟫;
  res ← tRes; frontier ← tFrontier ]

/-- **The Hermite normal form modulo the determinant on the word RAM**
(`Algorithm.hnfModRun`): Bareiss elimination of the input table; with `k` pivots, the main part;
otherwise the input itself. -/
def program : Code .standard 135 := ram[
  one ← #1; two ← #2; zero ← #0; kr ← *pa;
  bPtab ← pa; bLim ← kr; bBeta ← beta; bHalf ← half; bFrontier ← frontier;
  ⟪BareissElimColsW.program.rename (natBank (by norm_num))⟫;
  qst ← bRes; frontier ← bFrontier; addr ← qst + two; cnt ← *addr;
  if cnt = kr then [ ⟪mainPart⟫ ] else [ res ← pa ] ]

/-! #### Costs -/

/-- The instruction bound of the main part, in `k`, the bit length `L` of the entries and
`K = ⌊log₂ d⌋ + 1`. -/
def mainTime (k L K : ℕ) : ℕ :=
  IntOfNat.time K + HNFModPhase1W.time k L K + HNFModPhase2W.time k K + HNFModOutW.time k + 60

/-- The cells allocated by the main part. -/
def mainAlloc (k L K : ℕ) : ℕ :=
  IntOfNat.alloc K + 2 + HNFModPhase1W.alloc k L K + HNFModPhase2W.alloc k K + (2 + k * k)

/-- **The instruction bound of the program** on `A`, `s = intMatSize A`: the elimination of the
input table with entries at most `2^s`, and the main part, charged only when
`Algorithm.hnfModDet A ≠ 0`. -/
def time (A : Matrix (Fin k) (Fin k) ℤ) : ℕ :=
  BareissElimColsW.time k k k (Nat.log 2 (stageEntryBound k k (2 ^ intMatSize A)) + 1) + 30 +
    if Algorithm.hnfModDet A = 0 then 0
    else mainTime k (intMatSize A + 1) (Nat.log 2 (Algorithm.hnfModDet A) + 1)

/-- **The cells allocated by the program** on `A`. -/
def alloc (A : Matrix (Fin k) (Fin k) ℤ) : ℕ :=
  BareissElimColsW.alloc k k k (Nat.log 2 (stageEntryBound k k (2 ^ intMatSize A)) + 1) +
    if Algorithm.hnfModDet A = 0 then 0
    else mainAlloc k (intMatSize A + 1) (Nat.log 2 (Algorithm.hnfModDet A) + 1)

/-! #### Polynomial bounds on the costs, for all parameters at most `N` -/

section Bounds

variable {kv Kv Lv Ev N : ℕ}

/-- Powers of `N + 1` are monotone in the exponent. -/
theorem pow_mono {N a b : ℕ} (h : a ≤ b) : (N + 1) ^ a ≤ (N + 1) ^ b :=
  Nat.pow_le_pow_right (by omega) h

/-- Powers of `N + 1` are at least `1`. -/
theorem one_le_pow' {N a : ℕ} : 1 ≤ (N + 1) ^ a := Nat.one_le_pow _ _ (by omega)

theorem colOp_time_le (hk : kv ≤ N) (hK : Kv ≤ N) :
    HNFModColOpW.time kv Kv ≤ 1015 * (N + 1) ^ 3 := by
  unfold HNFModColOpW.time HNFModColOpW.cellTime
  have h1 : (Kv + 1) ^ 2 ≤ (N + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have h2 : kv * (1000 * (Kv + 1) ^ 2 + 5) ≤ (N + 1) * (1000 * (N + 1) ^ 2 + 5) :=
    Nat.mul_le_mul (by omega) (by omega)
  have h3 : (N + 1) * (1000 * (N + 1) ^ 2 + 5) = 1000 * (N + 1) ^ 3 + 5 * (N + 1) ^ 1 := by ring
  have h4 := pow_mono (N := N) (show 1 ≤ 3 by norm_num)
  have h5 := one_le_pow' (N := N) (a := 3)
  omega

theorem step_time_le (hk : kv ≤ N) (hK : Kv ≤ N) :
    HNFModStepW.time kv Kv ≤ 1345 * (N + 1) ^ 3 := by
  unfold HNFModStepW.time HNFModStepW.quotTime
  have h0 := colOp_time_le hk hK
  have h1 : (Kv + 1) ^ 2 ≤ (N + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have h2 := pow_mono (N := N) (show 2 ≤ 3 by norm_num)
  have h3 := one_le_pow' (N := N) (a := 3)
  omega

theorem euclid_time_le (hk : kv ≤ N) (hK : Kv ≤ N) :
    HNFModEuclidW.time kv Kv ≤ 2740 * (N + 1) ^ 4 := by
  unfold HNFModEuclidW.time
  have h0 := step_time_le hk hK
  have h1 : 2 * Kv * (HNFModStepW.time kv Kv + 20) ≤ 2 * (N + 1) * (1345 * (N + 1) ^ 3 + 20) :=
    Nat.mul_le_mul (by omega) (by omega)
  have h2 : 2 * (N + 1) * (1345 * (N + 1) ^ 3 + 20) = 2690 * (N + 1) ^ 4 + 40 * (N + 1) ^ 1 := by
    ring
  have h3 := pow_mono (N := N) (show 1 ≤ 4 by norm_num)
  have h4 := one_le_pow' (N := N) (a := 4)
  omega

theorem combine_time_le (hk : kv ≤ N) (hK : Kv ≤ N) :
    HNFModCombineW.time kv Kv ≤ 2797 * (N + 1) ^ 5 := by
  unfold HNFModCombineW.time
  have h0 := euclid_time_le hk hK
  have h1 : kv * (HNFModEuclidW.time kv Kv + 7 * kv + 40) ≤
      (N + 1) * (2740 * (N + 1) ^ 4 + 47 * (N + 1) ^ 1) := Nat.mul_le_mul (by omega) (by
        have := pow_mono (N := N) (show 1 ≤ 1 by norm_num); simp only [pow_one] at *; omega)
  have h2 : (N + 1) * (2740 * (N + 1) ^ 4 + 47 * (N + 1) ^ 1) =
      2740 * (N + 1) ^ 5 + 47 * (N + 1) ^ 2 := by ring
  have h3 := pow_mono (N := N) (show 2 ≤ 5 by norm_num)
  have h4 := one_le_pow' (N := N) (a := 5)
  omega

theorem unit_time_le (hk : kv ≤ N) : HNFModUnitW.time kv ≤ 18 * (N + 1) ^ 1 := by
  unfold HNFModUnitW.time; simp only [pow_one]; omega

theorem initCol_time_le (hk : kv ≤ N) (hL : Lv ≤ N) (hK : Kv ≤ N) :
    HNFModInitColW.time kv Lv Kv ≤ 812 * (N + 1) ^ 3 := by
  unfold HNFModInitColW.time HNFModInitColW.cellTime
  have h1 : (Lv + Kv + 1) ^ 2 ≤ (2 * (N + 1)) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have h1' : (2 * (N + 1)) ^ 2 = 4 * (N + 1) ^ 2 := by ring
  have h2 : kv * (200 * (Lv + Kv + 1) ^ 2 + 2) ≤ (N + 1) * (800 * (N + 1) ^ 2 + 2) :=
    Nat.mul_le_mul (by omega) (by omega)
  have h3 : (N + 1) * (800 * (N + 1) ^ 2 + 2) = 800 * (N + 1) ^ 3 + 2 * (N + 1) ^ 1 := by ring
  have h4 := pow_mono (N := N) (show 1 ≤ 3 by norm_num)
  have h5 := one_le_pow' (N := N) (a := 3)
  omega

theorem phase1_time_le (hk : kv ≤ N) (hL : Lv ≤ N) (hK : Kv ≤ N) :
    HNFModPhase1W.time kv Lv Kv ≤ 3735 * (N + 1) ^ 6 := by
  unfold HNFModPhase1W.time HNFModPhase1W.initStep HNFModPhase1W.levelStep
  have h0 := initCol_time_le hk hL hK
  have h0' := unit_time_le hk
  have h0'' := combine_time_le hk hK
  have hp1 := pow_mono (N := N) (show 1 ≤ 3 by norm_num)
  have hp2 := pow_mono (N := N) (show 1 ≤ 5 by norm_num)
  have hq1 := one_le_pow' (N := N) (a := 3)
  have hq2 := one_le_pow' (N := N) (a := 5)
  have hN1 : (N + 1) ^ 1 = N + 1 := pow_one _
  have h1 : kv * (HNFModInitColW.time kv Lv Kv + 7 * kv + 30 + 2) ≤
      (N + 1) * (849 * (N + 1) ^ 3) := Nat.mul_le_mul (by omega) (by omega)
  have h2 : kv * (HNFModUnitW.time kv + HNFModCombineW.time kv Kv + 7 * kv + 40 + 2) ≤
      (N + 1) * (2864 * (N + 1) ^ 5) := Nat.mul_le_mul (by omega) (by omega)
  have h3 : (N + 1) * (849 * (N + 1) ^ 3) = 849 * (N + 1) ^ 4 := by ring
  have h4 : (N + 1) * (2864 * (N + 1) ^ 5) = 2864 * (N + 1) ^ 6 := by ring
  have h5 := pow_mono (N := N) (show 4 ≤ 6 by norm_num)
  have h6 := one_le_pow' (N := N) (a := 6)
  omega

theorem redCol_time_le (hk : kv ≤ N) (hK : Kv ≤ N) :
    HNFModRedColW.time kv Kv ≤ 1373 * (N + 1) ^ 4 := by
  unfold HNFModRedColW.time
  have h0 := step_time_le hk hK
  have hq := one_le_pow' (N := N) (a := 3)
  have h1 : kv * (HNFModStepW.time kv Kv + 18) ≤ (N + 1) * (1363 * (N + 1) ^ 3) :=
    Nat.mul_le_mul (by omega) (by omega)
  have h2 : (N + 1) * (1363 * (N + 1) ^ 3) = 1363 * (N + 1) ^ 4 := by ring
  have h3 := one_le_pow' (N := N) (a := 4)
  omega

theorem phase2_time_le (hk : kv ≤ N) (hK : Kv ≤ N) :
    HNFModPhase2W.time kv Kv ≤ 1420 * (N + 1) ^ 5 := by
  unfold HNFModPhase2W.time
  have h0 := redCol_time_le hk hK
  have hp := pow_mono (N := N) (show 1 ≤ 4 by norm_num)
  have hq := one_le_pow' (N := N) (a := 4)
  have hN1 : (N + 1) ^ 1 = N + 1 := pow_one _
  have h1 : kv * (HNFModRedColW.time kv Kv + 7 * kv + 30) ≤ (N + 1) * (1410 * (N + 1) ^ 4) :=
    Nat.mul_le_mul (by omega) (by omega)
  have h2 : (N + 1) * (1410 * (N + 1) ^ 4) = 1410 * (N + 1) ^ 5 := by ring
  have h3 := one_le_pow' (N := N) (a := 5)
  omega

theorem out_time_le (hk : kv ≤ N) : HNFModOutW.time kv ≤ 32 * (N + 1) ^ 2 := by
  unfold HNFModOutW.time
  have h1 : kv * kv ≤ (N + 1) ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul (by omega) (by omega)
  have h2 := one_le_pow' (N := N) (a := 2)
  omega

theorem main_time_le (hk : kv ≤ N) (hL : Lv ≤ N) (hK : Kv ≤ N) :
    mainTime kv Lv Kv ≤ 5272 * (N + 1) ^ 6 := by
  unfold mainTime IntOfNat.time
  have h1 := phase1_time_le hk hL hK
  have h2 := phase2_time_le hk hK
  have h3 := out_time_le hk
  have hp1 := pow_mono (N := N) (show 1 ≤ 6 by norm_num)
  have hp2 := pow_mono (N := N) (show 2 ≤ 6 by norm_num)
  have hp5 := pow_mono (N := N) (show 5 ≤ 6 by norm_num)
  have hq := one_le_pow' (N := N) (a := 6)
  have hN1 : (N + 1) ^ 1 = N + 1 := pow_one _
  omega

theorem bareiss_time_le (hk : kv ≤ N) (hE : Ev ≤ N) :
    BareissElimColsW.time kv kv kv Ev ≤ 926 * (N + 1) ^ 5 := by
  unfold BareissElimColsW.time BareissStepW.time BareissEntry.time
  have h1 : (Ev + 1) ^ 2 ≤ (N + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have h2 : kv * kv ≤ (N + 1) ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul (by omega) (by omega)
  have h3 : kv * kv * (700 * (Ev + 1) ^ 2 + 22) ≤ (N + 1) ^ 2 * (722 * (N + 1) ^ 2) := by
    have := one_le_pow' (N := N) (a := 2)
    exact Nat.mul_le_mul h2 (by omega)
  have h4 : (N + 1) ^ 2 * (722 * (N + 1) ^ 2) = 722 * (N + 1) ^ 4 := by ring
  have hp := pow_mono (N := N) (show 1 ≤ 4 by norm_num)
  have hq := one_le_pow' (N := N) (a := 4)
  have hN1 : (N + 1) ^ 1 = N + 1 := pow_one _
  have h5 : kv * (kv * kv * (700 * (Ev + 1) ^ 2 + 22) + 50 * kv + 100 + 10) ≤
      (N + 1) * (882 * (N + 1) ^ 4) := Nat.mul_le_mul (by omega) (by omega)
  have h6 : (N + 1) * (882 * (N + 1) ^ 4) = 882 * (N + 1) ^ 5 := by ring
  have hp' := pow_mono (N := N) (show 1 ≤ 5 by norm_num)
  omega

theorem colOp_alloc_le (hk : kv ≤ N) (hK : Kv ≤ N) :
    HNFModColOpW.alloc kv Kv ≤ 26 * (N + 1) ^ 3 := by
  unfold HNFModColOpW.alloc HNFModColOpW.cellAlloc
  have h1 : (Kv + 1) ^ 2 ≤ (N + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have h2 : kv * (25 * (Kv + 1) ^ 2) ≤ (N + 1) * (25 * (N + 1) ^ 2) :=
    Nat.mul_le_mul (by omega) (by omega)
  have h3 : (N + 1) * (25 * (N + 1) ^ 2) = 25 * (N + 1) ^ 3 := by ring
  have h4 := pow_mono (N := N) (show 1 ≤ 3 by norm_num)
  have hN1 : (N + 1) ^ 1 = N + 1 := pow_one _
  omega

theorem step_alloc_le (hk : kv ≤ N) (hK : Kv ≤ N) :
    HNFModStepW.alloc kv Kv ≤ 40 * (N + 1) ^ 3 := by
  unfold HNFModStepW.alloc HNFModStepW.quotAlloc
  have h0 := colOp_alloc_le hk hK
  have h1 : (Kv + 1) ^ 2 ≤ (N + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have h2 := pow_mono (N := N) (show 2 ≤ 3 by norm_num)
  omega

theorem euclid_alloc_le (hk : kv ≤ N) (hK : Kv ≤ N) :
    HNFModEuclidW.alloc kv Kv ≤ 80 * (N + 1) ^ 4 := by
  unfold HNFModEuclidW.alloc
  have h0 := step_alloc_le hk hK
  have h1 : 2 * Kv * HNFModStepW.alloc kv Kv ≤ 2 * (N + 1) * (40 * (N + 1) ^ 3) :=
    Nat.mul_le_mul (by omega) h0
  have h2 : 2 * (N + 1) * (40 * (N + 1) ^ 3) = 80 * (N + 1) ^ 4 := by ring
  omega

theorem combine_alloc_le (hk : kv ≤ N) (hK : Kv ≤ N) :
    HNFModCombineW.alloc kv Kv ≤ 81 * (N + 1) ^ 5 := by
  unfold HNFModCombineW.alloc
  have h0 := euclid_alloc_le hk hK
  have hp := pow_mono (N := N) (show 1 ≤ 4 by norm_num)
  have hN1 : (N + 1) ^ 1 = N + 1 := pow_one _
  have h1 : kv * (HNFModEuclidW.alloc kv Kv + kv + 1) ≤ (N + 1) * (81 * (N + 1) ^ 4) :=
    Nat.mul_le_mul (by omega) (by omega)
  have h2 : (N + 1) * (81 * (N + 1) ^ 4) = 81 * (N + 1) ^ 5 := by ring
  omega

theorem initCol_alloc_le (hk : kv ≤ N) (hL : Lv ≤ N) (hK : Kv ≤ N) :
    HNFModInitColW.alloc kv Lv Kv ≤ 41 * (N + 1) ^ 3 := by
  unfold HNFModInitColW.alloc HNFModInitColW.cellAlloc
  have h1 : (Lv + Kv + 1) ^ 2 ≤ (2 * (N + 1)) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have h1' : (2 * (N + 1)) ^ 2 = 4 * (N + 1) ^ 2 := by ring
  have h2 : kv * (10 * (Lv + Kv + 1) ^ 2) ≤ (N + 1) * (40 * (N + 1) ^ 2) :=
    Nat.mul_le_mul (by omega) (by omega)
  have h3 : (N + 1) * (40 * (N + 1) ^ 2) = 40 * (N + 1) ^ 3 := by ring
  have h4 := pow_mono (N := N) (show 1 ≤ 3 by norm_num)
  have hN1 : (N + 1) ^ 1 = N + 1 := pow_one _
  omega

theorem phase1_alloc_le (hk : kv ≤ N) (hL : Lv ≤ N) (hK : Kv ≤ N) :
    HNFModPhase1W.alloc kv Lv Kv ≤ 125 * (N + 1) ^ 6 := by
  unfold HNFModPhase1W.alloc HNFModPhase1W.initAlloc HNFModPhase1W.levelAlloc
  have h0 := initCol_alloc_le hk hL hK
  have h0' := combine_alloc_le hk hK
  have hp1 := pow_mono (N := N) (show 1 ≤ 3 by norm_num)
  have hp2 := pow_mono (N := N) (show 1 ≤ 5 by norm_num)
  have hN1 : (N + 1) ^ 1 = N + 1 := pow_one _
  have h1 : kv * (HNFModInitColW.alloc kv Lv Kv + kv + 1) ≤ (N + 1) * (42 * (N + 1) ^ 3) :=
    Nat.mul_le_mul (by omega) (by omega)
  have h2 : kv * (kv + HNFModCombineW.alloc kv Kv + kv + 1) ≤ (N + 1) * (83 * (N + 1) ^ 5) :=
    Nat.mul_le_mul (by omega) (by omega)
  have h3 : (N + 1) * (42 * (N + 1) ^ 3) = 42 * (N + 1) ^ 4 := by ring
  have h4 : (N + 1) * (83 * (N + 1) ^ 5) = 83 * (N + 1) ^ 6 := by ring
  have h5 := pow_mono (N := N) (show 4 ≤ 6 by norm_num)
  omega

theorem redCol_alloc_le (hk : kv ≤ N) (hK : Kv ≤ N) :
    HNFModRedColW.alloc kv Kv ≤ 40 * (N + 1) ^ 4 := by
  unfold HNFModRedColW.alloc
  have h0 := step_alloc_le hk hK
  have h1 : kv * HNFModStepW.alloc kv Kv ≤ (N + 1) * (40 * (N + 1) ^ 3) :=
    Nat.mul_le_mul (by omega) h0
  have h2 : (N + 1) * (40 * (N + 1) ^ 3) = 40 * (N + 1) ^ 4 := by ring
  omega

theorem phase2_alloc_le (hk : kv ≤ N) (hK : Kv ≤ N) :
    HNFModPhase2W.alloc kv Kv ≤ 41 * (N + 1) ^ 5 := by
  unfold HNFModPhase2W.alloc
  have h0 := redCol_alloc_le hk hK
  have hp := pow_mono (N := N) (show 1 ≤ 4 by norm_num)
  have hN1 : (N + 1) ^ 1 = N + 1 := pow_one _
  have h1 : kv * (HNFModRedColW.alloc kv Kv + kv + 1) ≤ (N + 1) * (41 * (N + 1) ^ 4) :=
    Nat.mul_le_mul (by omega) (by omega)
  have h2 : (N + 1) * (41 * (N + 1) ^ 4) = 41 * (N + 1) ^ 5 := by ring
  omega

theorem main_alloc_le (hk : kv ≤ N) (hL : Lv ≤ N) (hK : Kv ≤ N) :
    mainAlloc kv Lv Kv ≤ 180 * (N + 1) ^ 6 := by
  unfold mainAlloc IntOfNat.alloc
  have h1 := phase1_alloc_le hk hL hK
  have h2 := phase2_alloc_le hk hK
  have h3 : kv * kv ≤ (N + 1) ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul (by omega) (by omega)
  have hp1 := pow_mono (N := N) (show 1 ≤ 6 by norm_num)
  have hp2 := pow_mono (N := N) (show 2 ≤ 6 by norm_num)
  have hp5 := pow_mono (N := N) (show 5 ≤ 6 by norm_num)
  have hq := one_le_pow' (N := N) (a := 6)
  have hN1 : (N + 1) ^ 1 = N + 1 := pow_one _
  omega

theorem bareiss_alloc_le (hk : kv ≤ N) (hE : Ev ≤ N) :
    BareissElimColsW.alloc kv kv kv Ev ≤ 49 * (N + 1) ^ 5 := by
  unfold BareissElimColsW.alloc BareissStepW.alloc BareissEntry.alloc
  have h1 : (Ev + 1) ^ 2 ≤ (N + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have h2 : kv * kv ≤ (N + 1) ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul (by omega) (by omega)
  have hq2 := one_le_pow' (N := N) (a := 2)
  have h3 : kv * kv * (25 * (Ev + 1) ^ 2 + 1) ≤ (N + 1) ^ 2 * (26 * (N + 1) ^ 2) :=
    Nat.mul_le_mul h2 (by omega)
  have h4 : (N + 1) ^ 2 * (26 * (N + 1) ^ 2) = 26 * (N + 1) ^ 4 := by ring
  have hp := pow_mono (N := N) (show 1 ≤ 4 by norm_num)
  have hN1 : (N + 1) ^ 1 = N + 1 := pow_one _
  have h5 : kv * (kv * kv * (25 * (Ev + 1) ^ 2 + 1) + 3 * kv + 10) ≤
      (N + 1) * (39 * (N + 1) ^ 4) := Nat.mul_le_mul (by omega) (by omega)
  have h6 : (N + 1) * (39 * (N + 1) ^ 4) = 39 * (N + 1) ^ 5 := by ring
  have hp' := pow_mono (N := N) (show 1 ≤ 5 by norm_num)
  have hq5 := one_le_pow' (N := N) (a := 5)
  omega

end Bounds

/-! #### The parameters, and the closed form -/

/-- **The parameters are at most `N = 4 (s + 1)²`**, `s = intMatSize A`: the dimension, the bit
length `s + 1` of the entries, `K = ⌊log₂ d⌋ + 1 ≤ k (s + ⌊log₂ k⌋ + 1) + 1`
(`Algorithm.hnfModDet_log_le_of_bitLength`), and the bit length of the elimination bound
`stageEntryBound k k 2^s ≤ 2^{2 (s + 1) (k + 1)}`. -/
theorem params_le (A : Matrix (Fin k) (Fin k) ℤ) :
    k ≤ 4 * (intMatSize A + 1) ^ 2 ∧ intMatSize A + 1 ≤ 4 * (intMatSize A + 1) ^ 2 ∧
      Nat.log 2 (Algorithm.hnfModDet A) + 1 ≤ 4 * (intMatSize A + 1) ^ 2 ∧
      Nat.log 2 (stageEntryBound k k (2 ^ intMatSize A)) + 1 ≤ 4 * (intMatSize A + 1) ^ 2 := by
  obtain ⟨s, hs⟩ : ∃ s, intMatSize A = s := ⟨_, rfl⟩
  rw [hs]
  have hks : k ≤ s := by rw [← hs]; unfold intMatSize; omega
  have hsq : (s + 1) ^ 2 = s * s + 2 * s + 1 := by ring
  refine ⟨by omega, by omega, ?_, ?_⟩
  · have h := Algorithm.hnfModDet_log_le_of_bitLength (A := A) (s := s) (fun i j => by
      have := HNFW.intBitSize_le_intMatSize A i j
      rw [hs] at this
      exact this)
    have hlk : Nat.log 2 k ≤ k := Nat.log_le_self 2 k
    have h2 : k * (s + Nat.log 2 k + 1) ≤ s * (2 * s + 1) := Nat.mul_le_mul hks (by omega)
    have h3 : s * (2 * s + 1) = 2 * (s * s) + s := by ring
    omega
  · have h1 : stageEntryBound k k (2 ^ s) ≤ 2 ^ (2 * ((s + 1) * (k + 1))) := by
      unfold stageEntryBound
      rw [min_self]
      have hf : (k + 1).factorial ≤ (k + 1) ^ (k + 1) := Nat.factorial_le_pow _
      have hk1 : k + 1 ≤ 2 ^ (s + 1) := le_trans (by omega) (Nat.lt_two_pow_self).le
      have hB : 2 ^ s + 1 ≤ 2 ^ (s + 1) := by
        rw [pow_succ]; have := Nat.one_le_pow s 2 (by norm_num); omega
      calc (k + 1).factorial * (2 ^ s + 1) ^ (k + 1)
          ≤ (2 ^ (s + 1)) ^ (k + 1) * (2 ^ (s + 1)) ^ (k + 1) :=
            Nat.mul_le_mul (hf.trans (Nat.pow_le_pow_left hk1 _)) (Nat.pow_le_pow_left hB _)
        _ = 2 ^ (2 * ((s + 1) * (k + 1))) := by rw [← pow_mul, ← pow_add]; ring_nf
    have h2 : Nat.log 2 (stageEntryBound k k (2 ^ s)) ≤ 2 * ((s + 1) * (k + 1)) :=
      (Nat.log_mono_right h1).trans (le_of_eq (Nat.log_pow (by norm_num) _))
    have h3 : (s + 1) * (k + 1) ≤ (s + 1) * (s + 1) := Nat.mul_le_mul_left _ (by omega)
    have h4 : (s + 1) * (s + 1) = s * s + 2 * s + 1 := by ring
    omega

/-- The constant of the time bound. -/
def constC : ℕ := 12

/-- `6300 Z⁶ ≤ (12 (s + 1))^12` for `Z ≤ 5 (s + 1)²`. -/
theorem poly_le {s Z : ℕ} (hZ : Z ≤ 5 * (s + 1) ^ 2) : 6300 * Z ^ 6 ≤ citedPolyBound constC s := by
  unfold citedPolyBound constC
  have h1 : Z ^ 6 ≤ (5 * (s + 1) ^ 2) ^ 6 := Nat.pow_le_pow_left hZ 6
  have h2 : (5 * (s + 1) ^ 2) ^ 6 = 15625 * (s + 1) ^ 12 := by ring
  have h3 : (12 * (s + 1)) ^ 12 = 8916100448256 * (s + 1) ^ 12 := by ring
  rw [h3]
  omega

/-- `N + 1 ≤ 5 (s + 1)²` for `N = 4 (s + 1)²`. -/
theorem succ_N_le (s : ℕ) : 4 * (s + 1) ^ 2 + 1 ≤ 5 * (s + 1) ^ 2 := by
  have := one_le_pow' (N := s) (a := 2)
  omega

/-- **The time bound in closed form**: `time A ≤ (12 (s + 1))^12`, `s = intMatSize A`. -/
theorem time_le (A : Matrix (Fin k) (Fin k) ℤ) : time A ≤ citedPolyBound constC (intMatSize A) := by
  obtain ⟨hk, hL, hK, hE⟩ := params_le A
  have hb := bareiss_time_le hk hE
  have hm := main_time_le hk hL hK
  have hp5 := pow_mono (N := 4 * (intMatSize A + 1) ^ 2) (show 5 ≤ 6 by norm_num)
  have hq := one_le_pow' (N := 4 * (intMatSize A + 1) ^ 2) (a := 6)
  have hfin := poly_le (succ_N_le (intMatSize A))
  unfold time
  split_ifs <;> omega

/-- **The allocation bound in closed form**: `alloc A ≤ (12 (s + 1))^12`. -/
theorem alloc_le (A : Matrix (Fin k) (Fin k) ℤ) :
    alloc A ≤ citedPolyBound constC (intMatSize A) := by
  obtain ⟨hk, hL, hK, hE⟩ := params_le A
  have hb := bareiss_alloc_le hk hE
  have hm := main_alloc_le hk hL hK
  have hp5 := pow_mono (N := 4 * (intMatSize A + 1) ^ 2) (show 5 ≤ 6 by norm_num)
  have hq := one_le_pow' (N := 4 * (intMatSize A + 1) ^ 2) (a := 6)
  have hfin := poly_le (succ_N_le (intMatSize A))
  unfold alloc
  split_ifs <;> omega

/-- **The size of the output**: at most `(12 (s + 1))^12`. For singular `A` the output is `A`;
otherwise its entries are at most `|det A| = d` (`Algorithm.hnfModRun_abs_le`), so their bit
lengths are at most `K ≤ N`. -/
theorem run_size (A : Matrix (Fin k) (Fin k) ℤ) :
    intMatSize (Algorithm.hnfModOracle.run A) ≤ citedPolyBound constC (intMatSize A) := by
  show intMatSize (Algorithm.hnfModRun A) ≤ _
  have hs1 : intMatSize A ≤ citedPolyBound constC (intMatSize A) := by
    unfold citedPolyBound constC
    calc intMatSize A ≤ 12 * (intMatSize A + 1) := by omega
      _ ≤ (12 * (intMatSize A + 1)) ^ 12 := Nat.le_self_pow (by norm_num) _
  by_cases hdet : A.det = 0
  · rw [Algorithm.hnfModRun_of_det_eq_zero hdet]
    exact hs1
  · obtain ⟨hk, -, hK, -⟩ := params_le A
    obtain ⟨N, hN⟩ : ∃ N, 4 * (intMatSize A + 1) ^ 2 = N := ⟨_, rfl⟩
    rw [hN] at hk hK
    have hent : ∀ r j, intBitSize (Algorithm.hnfModRun A r j) ≤ N := by
      intro r j
      have h := Algorithm.hnfModRun_abs_le hdet r j
      have h' : (Algorithm.hnfModRun A r j).natAbs ≤ Algorithm.hnfModDet A := by
        rw [Algorithm.hnfModDet_eq]
        rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs] at h
        exact_mod_cast h
      unfold intBitSize
      exact (Nat.succ_le_succ (Nat.log_mono_right h')).trans hK
    have hsum : ∑ i, ∑ j, intBitSize (Algorithm.hnfModRun A i j) ≤ k * (k * N) := by
      calc ∑ i, ∑ j, intBitSize (Algorithm.hnfModRun A i j) ≤ ∑ _i : Fin k, ∑ _j : Fin k, N :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hent i j
        _ = k * (k * N) := by simp
    have hsz : intMatSize (Algorithm.hnfModRun A) =
        k + k + ∑ i, ∑ j, intBitSize (Algorithm.hnfModRun A i j) := rfl
    have h1 : k * (k * N) ≤ N * (N * N) := Nat.mul_le_mul hk (Nat.mul_le_mul hk le_rfl)
    have h2 : N * (N * N) ≤ (N + 1) ^ 6 := by
      calc N * (N * N) ≤ (N + 1) ^ 3 := by
            rw [pow_three]; exact Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (by omega))
        _ ≤ (N + 1) ^ 6 := pow_mono (show 3 ≤ 6 by norm_num)
    have hp1 := pow_mono (N := N) (show 1 ≤ 6 by norm_num)
    have hN1 : (N + 1) ^ 1 = N + 1 := pow_one _
    have hfin := poly_le (s := intMatSize A) (Z := N + 1) (by rw [← hN]; exact succ_N_le _)
    omega

/-! #### Correctness -/

/-- A register at or above the bank is none of the bank registers set by the program. -/
theorem bank_ne {q : Fin 135} (hq : 117 ≤ q.val) :
    q ≠ bPtab ∧ q ≠ bLim ∧ q ≠ bBeta ∧ q ≠ bHalf ∧ q ≠ bFrontier ∧ q ≠ oPa ∧ q ≠ oBeta ∧
      q ≠ oFrontier ∧ q ≠ p1Pa ∧ q ≠ p1Kk ∧ q ≠ p1Pd ∧ q ≠ p1Pz ∧ q ≠ p1Beta ∧ q ≠ p1Half ∧
      q ≠ p1Frontier ∧ q ≠ p2PH ∧ q ≠ p2Kk ∧ q ≠ p2Pd ∧ q ≠ p2Beta ∧ q ≠ p2Half ∧
      q ≠ p2Frontier ∧ q ≠ tPcols ∧ q ≠ tKk ∧ q ≠ tFrontier := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩ <;> (intro h; rw [h] at hq; exact absurd hq (by decide))

/-- **The main part**, for `k` pivots with pivot determinant `z ≠ 0`, `|z| = Algorithm.hnfModDet A`:
the table of `Algorithm.hnfModRun A`. -/
private theorem main_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 135) {f : ℕ}
    {A : Matrix (Fin k) (Fin k) ℤ} {z : ℤ} (hz0 : z ≠ 0)
    (hdet : Algorithm.hnfModDet A = z.natAbs) (hbeta : x.regs beta = radix w)
    (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f) (hkr : x.regs kr = k)
    (hone : x.regs one = 1) (htwo : x.regs two = 2) (hzero : x.regs zero = 0)
    (hA : IntMatTableAt w x.mem (x.regs pa) A f) (hq : x.regs qst + 1 < f)
    (hpd : IntAt w x.mem (x.mem (x.regs qst + 1)) z f)
    (hfit : Fits w (f + mainAlloc k (intMatSize A + 1) (Nat.log 2 z.natAbs + 1))) :
    ∃ y, ExecWithin w mainPart x y (mainTime k (intMatSize A + 1) (Nat.log 2 z.natAbs + 1)) ∧
      IntMatTableAt w y.mem (y.regs res) (Algorithm.hnfModRun A) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧
      y.regs frontier ≤ f + mainAlloc k (intMatSize A + 1) (Nat.log 2 z.natAbs + 1) ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs pa = x.regs pa ∧ y.regs beta = radix w ∧
      y.regs half = w / 2 := by
  obtain ⟨d, hd⟩ : ∃ d, z.natAbs = d := ⟨_, rfl⟩
  rw [hd] at hdet hfit ⊢
  have hd0 : 0 < d := by rw [← hd]; exact Int.natAbs_pos.2 hz0
  obtain ⟨K, hK⟩ : ∃ K, Nat.log 2 d + 1 = K := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, intMatSize A = s := ⟨_, rfl⟩
  rw [hK, hs] at hfit ⊢
  unfold mainAlloc at hfit ⊢
  unfold mainTime
  obtain ⟨Q, hQ⟩ : ∃ q, x.regs qst = q := ⟨_, rfl⟩
  rw [hQ] at hq hpd
  obtain ⟨P, hP⟩ : ∃ p, x.mem (Q + 1) = p := ⟨_, rfl⟩
  rw [hP] at hpd
  obtain ⟨Pa, hPa⟩ : ∃ p, x.regs pa = p := ⟨_, rfl⟩
  rw [hPa] at hA ⊢
  have hnat : NatAt w x.mem (P + 1) d f := by rw [← hd]; exact hpd.2
  have hP1 : P + 1 < f := hnat.lt
  have hld : digitLen w d ≤ K := hK ▸ digitLen_le_log hw d
  have hIT : IntOfNat.time (digitLen w d) ≤ IntOfNat.time K := by unfold IntOfNat.time; omega
  have hIA : IntOfNat.alloc (digitLen w d) ≤ IntOfNat.alloc K := by
    unfold IntOfNat.alloc; omega
  have hIA' : IntOfNat.alloc K = K + 2 := rfl
  have hfq : Fits w (Q + 1) := hfit.of_le (by omega)
  have hfp : Fits w (P + 1) := hfit.of_le (by omega)
  unfold mainPart
  wram_exec [hQ, hone, hP, hbeta, hf]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = x.mem := by subst hy₁; rfl
  have hio := IntOfNat.exec hw (y₁.comap (natBank (k := 17) (n := 135) (by norm_num)))
    (A := d) (f := f)
    (by show y₁.regs oBeta = radix w; subst hy₁; wram_simp [hbeta])
    (by show y₁.regs oFrontier = f; subst hy₁; wram_simp [hf])
    (by show NatAt w y₁.mem (y₁.regs oPa) d f; rw [em₁]; subst hy₁; wram_simp; exact hnat)
    (hfit.of_le (by omega))
  wram_call hio renamed (natBank_injective _) with y₂ ⟨⟨hres₂, hint₂, hF₂, hm₂, -, -⟩, hout₂⟩
  obtain ⟨F₂, hF₂e⟩ : ∃ F', y₂.regs oFrontier = F' := ⟨_, rfl⟩
  replace hres₂ : y₂.regs oRes = f := hres₂
  replace hint₂ : IntAt w y₂.mem f (d : ℤ) F₂ := hF₂e ▸ hint₂
  replace hF₂ : F₂ ≤ f + IntOfNat.alloc (digitLen w d) := hF₂e ▸ hF₂
  have hfF₂ : f < F₂ := hint₂.lt
  have hm₂' : ∀ a < f, y₂.mem a = x.mem a := fun a ha => by rw [hm₂ a ha, em₁]
  have g₂ : ∀ q : Fin 135, 117 ≤ q.val → y₂.regs q = y₁.regs q := fun q hq =>
    hout₂ q (natBank_ne _ (le_trans (by norm_num) hq))
  have k₂ : ∀ q : Fin 135, 117 ≤ q.val → q ≠ addr → q ≠ pdet → q ≠ tmp →
      y₂.regs q = x.regs q := by
    intro q hq b₁ b₂ b₃
    obtain ⟨-, -, -, -, -, c₁, c₂, c₃, -⟩ := bank_ne hq
    rw [g₂ q hq]
    subst hy₁
    wram_simp
  have k₂zero : y₂.regs zero = 0 := by
    rw [k₂ zero (by decide) (by decide) (by decide) (by decide), hzero]
  have k₂one : y₂.regs one = 1 := by
    rw [k₂ one (by decide) (by decide) (by decide) (by decide), hone]
  have k₂two : y₂.regs two = 2 := by
    rw [k₂ two (by decide) (by decide) (by decide) (by decide), htwo]
  have k₂pa : y₂.regs pa = Pa := by
    rw [k₂ pa (by decide) (by decide) (by decide) (by decide), hPa]
  have k₂kr : y₂.regs kr = k := by
    rw [k₂ kr (by decide) (by decide) (by decide) (by decide), hkr]
  have k₂beta : y₂.regs beta = radix w := by
    rw [k₂ beta (by decide) (by decide) (by decide) (by decide), hbeta]
  have k₂half : y₂.regs half = w / 2 := by
    rw [k₂ half (by decide) (by decide) (by decide) (by decide), hhalf]
  have hf₃ : Fits w (F₂ + 1) := hfit.of_le (by omega)
  have hf₄ : Fits w (F₂ + 2) := hfit.of_le (by omega)
  wram_exec [hres₂, hF₂e, k₂zero, k₂one, k₂two, k₂pa, k₂kr, k₂beta, k₂half]
  refine WP.name fun y₃ hy₃ => ?_
  have em₃ : ∀ a < F₂, y₃.mem a = y₂.mem a := fun a ha => by subst hy₃; wram_simp
  have hz₃ : IntAt w y₃.mem F₂ 0 (F₂ + 2) :=
    hnfMod_intAt_zero (by subst hy₃; wram_simp) (by subst hy₃; wram_simp)
  have hm₃ : ∀ a < f, y₃.mem a = x.mem a := fun a ha => by rw [em₃ a (by omega), hm₂' a ha]
  have hp1 := HNFModPhase1W.exec hw (y₃.comap (natBank (k := 117) (n := 135) (by norm_num)))
    (d := d) (f := F₂ + 2) (B := 2 ^ s) (A := A) hd0
    (fun r c => by rw [← hs]; exact HNFW.natAbs_le_two_pow_intMatSize A r c)
    (by show y₃.regs p1Beta = radix w; subst hy₃; wram_simp [k₂beta])
    (by show y₃.regs p1Half = w / 2; subst hy₃; wram_simp [k₂half])
    (by show y₃.regs p1Frontier = F₂ + 2; subst hy₃; wram_simp)
    (by show y₃.regs p1Kk = k; subst hy₃; wram_simp [k₂kr])
    (by show IntMatTableAt w y₃.mem (y₃.regs p1Pa) A (F₂ + 2)
        have h : y₃.regs p1Pa = Pa := by subst hy₃; wram_simp [k₂pa]
        rw [h]
        exact (hA.mono_mem hm₃).mono (by omega))
    (by show IntAt w y₃.mem (y₃.regs p1Pd) (d : ℤ) (F₂ + 2)
        have h : y₃.regs p1Pd = f := by subst hy₃; wram_simp
        rw [h]
        exact (hint₂.mono_mem fun a ha => em₃ a ha).mono (by omega))
    (by show IntAt w y₃.mem (y₃.regs p1Pz) 0 (F₂ + 2)
        have h : y₃.regs p1Pz = F₂ := by subst hy₃; wram_simp
        rw [h]
        exact hz₃)
    (by rw [Nat.log_pow (by norm_num), hK]; exact hfit.of_le (by omega))
  rw [Nat.log_pow (by norm_num), hK] at hp1
  wram_call hp1 renamed (natBank_injective _) with y₄
    ⟨⟨hH₄, hF₄, hF₄', hm₄, -, -, -, -, -, -⟩, hout₄⟩
  obtain ⟨PH, hPH⟩ : ∃ p, y₄.regs p1PH = p := ⟨_, rfl⟩
  obtain ⟨F₄, hF₄e⟩ : ∃ F', y₄.regs p1Frontier = F' := ⟨_, rfl⟩
  replace hH₄ : HnfModColPrefixAt w y₄.mem PH (Algorithm.hnfModPhase1 d A k).1 k F₄ := by
    rw [← hPH, ← hF₄e]; exact hH₄
  replace hF₄ : F₂ + 2 ≤ F₄ := hF₄e ▸ hF₄
  replace hF₄' : F₄ ≤ F₂ + 2 + HNFModPhase1W.alloc k (s + 1) K := hF₄e ▸ hF₄'
  have hm₄' : ∀ a < F₂ + 2, y₄.mem a = y₃.mem a := hm₄
  have g₄ : ∀ q : Fin 135, 117 ≤ q.val → y₄.regs q = y₃.regs q := fun q hq =>
    hout₄ q (natBank_ne _ hq)
  have k₄ : ∀ q : Fin 135, 117 ≤ q.val → q ≠ addr → q ≠ pdet → q ≠ tmp → q ≠ pd → q ≠ pz →
      q ≠ frontier → y₄.regs q = x.regs q := by
    intro q hq b₁ b₂ b₃ b₄ b₅ b₆
    obtain ⟨-, -, -, -, -, -, -, -, c₁, c₂, c₃, c₄, c₅, c₆, c₇, -⟩ := bank_ne hq
    rw [g₄ q hq]
    subst hy₃
    wram_simp
    exact k₂ q hq b₁ b₂ b₃
  have k₄pd : y₄.regs pd = f := by rw [g₄ pd (by decide)]; subst hy₃; wram_simp
  have k₄kr : y₄.regs kr = k := by
    rw [k₄ kr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), hkr]
  have k₄beta : y₄.regs beta = radix w := by
    rw [k₄ beta (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), hbeta]
  have k₄half : y₄.regs half = w / 2 := by
    rw [k₄ half (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), hhalf]
  have hm₄x : ∀ a < f, y₄.mem a = x.mem a := fun a ha => by rw [hm₄' a (by omega), hm₃ a ha]
  have hint₄ : IntAt w y₄.mem f (d : ℤ) F₄ :=
    ((hint₂.mono_mem fun a ha => em₃ a ha).mono (by omega) |>.mono_mem hm₄').mono (by omega)
  wram_exec [hPH, hF₄e, k₄kr, k₄pd, k₄beta, k₄half]
  refine WP.name fun y₅ hy₅ => ?_
  have em₅ : y₅.mem = y₄.mem := by subst hy₅; rfl
  have hp2 := HNFModPhase2W.exec hw (y₅.comap (natBank (k := 100) (n := 135) (by norm_num)))
    (d := d) (f := F₄) (H := (Algorithm.hnfModPhase1 d A k).1) hd0
    (Algorithm.hnfModPhase1_pivots hd0 A)
    (by show y₅.regs p2Beta = radix w; subst hy₅; wram_simp [k₄beta])
    (by show y₅.regs p2Half = w / 2; subst hy₅; wram_simp [k₄half])
    (by show y₅.regs p2Frontier = F₄; subst hy₅; wram_simp)
    (by show y₅.regs p2Kk = k; subst hy₅; wram_simp [k₄kr])
    (by show HnfModColPrefixAt w y₅.mem (y₅.regs p2PH) _ k F₄; rw [em₅]; subst hy₅; wram_simp
        exact hH₄)
    (by show IntAt w y₅.mem (y₅.regs p2Pd) (d : ℤ) F₄; rw [em₅]; subst hy₅; wram_simp [k₄pd]
        exact hint₄)
    (by rw [hK]; exact hfit.of_le (by omega))
  rw [hK] at hp2
  wram_call hp2 renamed (natBank_injective _) with y₆
    ⟨⟨hC₆, hF₆, hF₆', hm₆, -, -, -, -, -⟩, hout₆⟩
  obtain ⟨PO, hPO⟩ : ∃ p, y₆.regs p2Pout = p := ⟨_, rfl⟩
  obtain ⟨F₆, hF₆e⟩ : ∃ F', y₆.regs p2Frontier = F' := ⟨_, rfl⟩
  replace hC₆ : HnfModColPrefixAt w y₆.mem PO
      (Algorithm.hnfModPhase2 d (Algorithm.hnfModPhase1 d A k).1) k F₆ := by
    rw [← hPO, ← hF₆e]; exact hC₆
  replace hF₆ : F₄ ≤ F₆ := hF₆e ▸ hF₆
  replace hF₆' : F₆ ≤ F₄ + HNFModPhase2W.alloc k K := hF₆e ▸ hF₆'
  have hm₆' : ∀ a < F₄, y₆.mem a = y₄.mem a := fun a ha => by rw [hm₆ a ha, em₅]
  have g₆ : ∀ q : Fin 135, 117 ≤ q.val → y₆.regs q = y₅.regs q := fun q hq =>
    hout₆ q (natBank_ne _ (le_trans (by norm_num) hq))
  have k₆ : ∀ q : Fin 135, 117 ≤ q.val → q ≠ addr → q ≠ pdet → q ≠ tmp → q ≠ pd → q ≠ pz →
      q ≠ frontier → q ≠ pH → y₆.regs q = x.regs q := by
    intro q hq b₁ b₂ b₃ b₄ b₅ b₆ b₇
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, c₁, c₂, c₃, c₄, c₅, c₆, -⟩ := bank_ne hq
    rw [g₆ q hq]
    subst hy₅
    wram_simp
    exact k₄ q hq b₁ b₂ b₃ b₄ b₅ b₆
  have k₆kr : y₆.regs kr = k := by
    rw [k₆ kr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), hkr]
  wram_exec [hPO, hF₆e, k₆kr]
  refine WP.name fun y₇ hy₇ => ?_
  have em₇ : y₇.mem = y₆.mem := by subst hy₇; rfl
  have hot := HNFModOutW.exec (y₇.comap (natBank (k := 13) (n := 135) (by norm_num)))
    (f := F₆) (H := Algorithm.hnfModPhase2 d (Algorithm.hnfModPhase1 d A k).1) hw
    (by show y₇.regs tKk = k; subst hy₇; wram_simp [k₆kr])
    (by show y₇.regs tFrontier = F₆; subst hy₇; wram_simp)
    (by show HnfModColPrefixAt w y₇.mem (y₇.regs tPcols) _ k F₆; rw [em₇]; subst hy₇
        wram_simp
        exact hC₆)
    (hfit.of_le (by omega))
  wram_call hot renamed (natBank_injective _) with y₈ ⟨⟨hres₈, hF₈, htab₈, hm₈, -, -⟩, hout₈⟩
  replace hres₈ : y₈.regs tRes = F₆ := hres₈
  replace hF₈ : y₈.regs tFrontier = F₆ + 2 + k * k := hF₈
  have hm₈' : ∀ a < F₆, y₈.mem a = y₆.mem a := fun a ha => by rw [hm₈ a ha, em₇]
  have g₈ : ∀ q : Fin 135, 117 ≤ q.val → y₈.regs q = y₇.regs q := fun q hq =>
    hout₈ q (natBank_ne _ (le_trans (by norm_num) hq))
  have k₈ : ∀ q : Fin 135, 117 ≤ q.val → q ≠ addr → q ≠ pdet → q ≠ tmp → q ≠ pd → q ≠ pz →
      q ≠ frontier → q ≠ pH → q ≠ pcols → y₈.regs q = x.regs q := by
    intro q hq b₁ b₂ b₃ b₄ b₅ b₆ b₇ b₈
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, c₁, c₂, c₃⟩ :=
      bank_ne hq
    rw [g₈ q hq]
    subst hy₇
    wram_simp
    exact k₆ q hq b₁ b₂ b₃ b₄ b₅ b₆ b₇
  have hrun : Algorithm.hnfModRun A =
      Algorithm.hnfModMat (Algorithm.hnfModPhase2 d (Algorithm.hnfModPhase1 d A k).1) := by
    rw [Algorithm.hnfModRun_eq (by rw [hdet]; exact hd0.ne')]
    simp only [Algorithm.hnfModCols, hdet]
  wram_exec [hres₈, hF₈]
  refine ⟨by wram_simp; rw [hrun]; exact htab₈, by wram_simp; omega, by wram_simp; omega,
    fun a ha => ?_, ?_, ?_, ?_⟩
  · wram_simp
    rw [hm₈' a (by omega), hm₆' a (by omega), hm₄x a ha]
  all_goals wram_simp
  all_goals rw [k₈ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)]
  exacts [hPa, hbeta, hhalf]

/-- **The program on the word RAM.** For an integer `k × k` matrix `A` at `pa`
(`IntMatTableAt`) below the frontier `f`, the program leaves in `res` the table of
`Algorithm.hnfModRun A`, within `time A` instructions and `alloc A` cells. Memory below `f` and
the registers `pa`, `beta`, `half` are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 135) {f : ℕ} {A : Matrix (Fin k) (Fin k) ℤ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hA : IntMatTableAt w x.mem (x.regs pa) A f) (hfit : Fits w (f + alloc A)) :
    ∃ y, ExecWithin w program x y (time A) ∧
      IntMatTableAt w y.mem (y.regs res) (Algorithm.hnfModRun A) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc A ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs pa = x.regs pa ∧ y.regs beta = radix w ∧ y.regs half = w / 2 := by
  obtain ⟨Pa, hPa⟩ : ∃ p, x.regs pa = p := ⟨_, rfl⟩
  rw [hPa] at hA ⊢
  obtain ⟨T, hT, hTr, hTc, hTe⟩ := hA
  have hA' : IntMatTableAt w x.mem Pa A f := ⟨T, hT, hTr, hTc, hTe⟩
  obtain ⟨s, hs⟩ : ∃ s, intMatSize A = s := ⟨_, rfl⟩
  have hmk : x.mem Pa = k := hT.2.2.1.trans hTr
  have hAsz := (intMatTableAt_iff.1 hA').1
  have hB : ∀ i : Fin T.numRows, ∀ j : Fin T.numCols, |T.toMatrix i j| ≤ ((2 ^ s : ℕ) : ℤ) := by
    intro i j
    rw [IntTable.toMatrix_apply]
    have hi : (i : ℕ) < k := hTr ▸ i.isLt
    have hj : (j : ℕ) < k := hTc ▸ j.isLt
    have h := hTe ⟨i, hi⟩ ⟨j, hj⟩
    simp only at h
    rw [h, ← hs]
    exact HNFW.abs_le_two_pow_intMatSize A _ _
  unfold time alloc at *
  rw [hs] at hfit ⊢
  have h1 : Fits w 1 := fits_one (by omega)
  have h2 : Fits w 2 := hfit.of_le (by omega)
  unfold program
  wram_exec [hPa, hmk, hbeta, hhalf, hf]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = x.mem := by subst hy₁; rfl
  have hba := BareissElimColsW.exec hw (y₁.comap (natBank (k := 111) (n := 135) (by norm_num)))
    (T := T) (colLimit := k) (B := 2 ^ s) (f := f) (by omega) hB
    (by show y₁.regs bBeta = radix w; subst hy₁; wram_simp [hbeta])
    (by show y₁.regs bHalf = w / 2; subst hy₁; wram_simp [hhalf])
    (by show y₁.regs bFrontier = f; subst hy₁; wram_simp [hf])
    (by show y₁.regs bLim = k; subst hy₁; wram_simp [hPa, hmk])
    (by show IntTableAt w y₁.mem (y₁.regs bPtab) T f; rw [em₁]; subst hy₁; wram_simp [hPa]
        exact hT)
    (by rw [hTr, hTc]; exact hfit.of_le (by omega))
  rw [hTr, hTc] at hba
  wram_call hba renamed (natBank_injective _) with y₂
    ⟨⟨hst₂, hF₂, hF₂', hm₂, -, -, -, -⟩, hout₂⟩
  obtain ⟨Q, hQ⟩ : ∃ q, y₂.regs bRes = q := ⟨_, rfl⟩
  obtain ⟨F₂, hF₂e⟩ : ∃ F', y₂.regs bFrontier = F' := ⟨_, rfl⟩
  have helim : bareissElimCols T k = bareissElim T := by rw [← hTc]; rfl
  replace hst₂ : BareissStateAt w y₂.mem Q (bareissElim T) F₂ := by
    rw [← helim, ← hQ, ← hF₂e]; exact hst₂
  replace hF₂ : f ≤ F₂ := hF₂e ▸ hF₂
  replace hF₂' : F₂ ≤ f + BareissElimColsW.alloc k k k
      (Nat.log 2 (stageEntryBound k k (2 ^ s)) + 1) := hF₂e ▸ hF₂'
  have hm₂' : ∀ a < f, y₂.mem a = x.mem a := fun a ha => by rw [hm₂ a ha, em₁]
  have g₂ : ∀ q : Fin 135, 117 ≤ q.val → y₂.regs q = y₁.regs q := fun q hq =>
    hout₂ q (natBank_ne _ (le_trans (by norm_num) hq))
  have k₂ : ∀ q : Fin 135, 117 ≤ q.val → y₂.regs q = y₁.regs q := g₂
  have k₂one : y₂.regs one = 1 := by rw [k₂ one (by decide)]; subst hy₁; wram_simp
  have k₂two : y₂.regs two = 2 := by rw [k₂ two (by decide)]; subst hy₁; wram_simp
  have k₂zero : y₂.regs zero = 0 := by rw [k₂ zero (by decide)]; subst hy₁; wram_simp
  have k₂kr : y₂.regs kr = k := by rw [k₂ kr (by decide)]; subst hy₁; wram_simp [hPa, hmk]
  have k₂pa : y₂.regs pa = Pa := by rw [k₂ pa (by decide)]; subst hy₁; wram_simp [hPa]
  have k₂beta : y₂.regs beta = radix w := by
    rw [k₂ beta (by decide)]; subst hy₁; wram_simp [hbeta]
  have k₂half : y₂.regs half = w / 2 := by
    rw [k₂ half (by decide)]; subst hy₁; wram_simp [hhalf]
  obtain ⟨hQ6, -, hpdet, hcnt, -⟩ := hst₂
  have hfQ : Fits w (Q + 2) := hfit.of_le (by omega)
  by_cases hpiv : (bareissElim T).pivotRows.length = k
  · have hdetA : Algorithm.hnfModDet A = (bareissElim T).pivotDet.natAbs := by
      rw [Algorithm.hnfModDet_eq, ← Algorithm.hnfMod_bareiss_natAbs hT.1 hTr hTc hTe,
        ite_eq_left hpiv]
    have hz0 := (bareissElim_inv hT.1).pivotDet_ne_zero
    have hdet0 : Algorithm.hnfModDet A ≠ 0 := by rw [hdetA]; exact Int.natAbs_ne_zero.2 hz0
    simp only [ite_eq_right hdet0] at hfit ⊢
    rw [hdetA] at hfit ⊢
    wram_exec [hQ, hF₂e, k₂two, hcnt, hpiv, k₂kr]
    refine WP.name fun y₃ hy₃ => ?_
    have em₃ : y₃.mem = y₂.mem := by subst hy₃; rfl
    have hmain := main_exec hw y₃ (f := F₂) (A := A) hz0 hdetA
      (by subst hy₃; wram_simp [k₂beta]) (by subst hy₃; wram_simp [k₂half])
      (by subst hy₃; wram_simp [hF₂e]) (by subst hy₃; wram_simp [k₂kr])
      (by subst hy₃; wram_simp [k₂one]) (by subst hy₃; wram_simp [k₂two])
      (by subst hy₃; wram_simp [k₂zero])
      (by rw [em₃]
          have h : y₃.regs pa = Pa := by subst hy₃; wram_simp [k₂pa]
          rw [h]
          exact (hA'.mono_mem hm₂').mono hF₂)
      (by have h : y₃.regs qst = Q := by subst hy₃; wram_simp [hQ]
          rw [h]; omega)
      (by have h : y₃.regs qst = Q := by subst hy₃; wram_simp [hQ]
          rw [h, em₃]; exact hpdet)
      (by rw [hs]; exact hfit.of_le (by omega))
    rw [hs] at hmain
    wram_call hmain with y₄ ⟨hy₄, hF₄, hF₄', hm₄, hpa₄, hbeta₄, hhalf₄⟩
    refine ⟨by omega, hy₄, by omega, by omega, fun a ha => ?_, ?_, hbeta₄, hhalf₄⟩
    · rw [hm₄ a (by omega), em₃, hm₂' a ha]
    · rw [hpa₄]; subst hy₃; wram_simp [k₂pa]
  · have hdetA : Algorithm.hnfModDet A = 0 := by
      rw [Algorithm.hnfModDet_eq, ← Algorithm.hnfMod_bareiss_natAbs hT.1 hTr hTc hTe,
        ite_eq_right hpiv]
    simp only [ite_eq_left hdetA] at hfit ⊢
    wram_exec [hQ, hF₂e, k₂two, hcnt, hpiv, k₂kr, k₂pa]
    refine ⟨?_, by wram_simp; omega, by wram_simp; omega, fun a ha => by wram_simp; exact hm₂' a ha,
      by wram_simp [k₂pa], by wram_simp [k₂beta], by wram_simp [k₂half]⟩
    wram_simp
    rw [Algorithm.hnfModRun_of_hnfModDet_eq_zero hdetA]
    exact (hA'.mono_mem hm₂').mono hF₂

/-- **The contract** `SquareHNFCode.exec`: `CitedRun` within `(12 (s + 1))^12` instructions. -/
theorem citedRun {w : ℕ} (x : Data 135) {f : ℕ} {A : Matrix (Fin k) (Fin k) ℤ} (hw : 2 ≤ w)
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hA : IntMatTableAt w x.mem (x.regs pa) A f)
    (hfit : Fits w (f + citedPolyBound constC (intMatSize A))) :
    CitedRun w program x frontier [pa, beta, half] f (citedPolyBound constC (intMatSize A))
      fun y => IntMatTableAt w y.mem (y.regs res) (Algorithm.hnfModOracle.run A)
        (y.regs frontier) := by
  have hal := alloc_le A
  have hti := time_le A
  obtain ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ :=
    exec hw x hbeta hhalf hf hA (hfit.of_le (by omega))
  refine ⟨y, hy.mono hti, h₁, h₂, by omega, h₄, fun i hi => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl
  · exact h₅
  · rw [h₆, hbeta]
  · rw [h₇, hhalf]

end HNFModW

/-! ### The code of [KB79] -/

/-- **[KB79] on the word RAM, implemented**: `HNFModW.program` computes
`Algorithm.hnfModOracle.run` (the Hermite normal form modulo the determinant) within
`citedPolyBound 12 (intMatSize A)` instructions. -/
def hnfModCode : SquareHNFCode Algorithm.hnfModOracle where
  r := 135
  code := HNFModW.program
  pa := HNFModW.pa
  beta := HNFModW.beta
  half := HNFModW.half
  frontier := HNFModW.frontier
  res := HNFModW.res
  roles_nodup := by decide
  c := HNFModW.constC
  run_size := fun A => HNFModW.run_size A
  exec := fun x _ _ _ hw hbeta hhalf hf hA hfit => HNFModW.citedRun x hw hbeta hhalf hf hA hfit

end ShortestVectorLIP.WordRAM
