import ShortestVectorLIP.WordRAM.Lattice.HNFModW4

/-!
# The Hermite normal form modulo the determinant on the word RAM, V: phase 2

The fifth part of the word-RAM implementation of `Algorithm.hnfModOracle` (the cited oracle
[KB79] of Lemma 1 of the paper): phase 2, `Algorithm.hnfModPhase2 d H`, in which column `j` of the
phase-1 matrix `H` is reduced against the columns `r = j + 1, …, k − 1` of `H`, in order
(`Algorithm.hnfModRedCol`), each step `Algorithm.hnfModRedStep` being the step of `HNFModStepW` with
the multiplier `⌈v_r / H_rr⌉`. It proves no numbered lemma of the paper.

## Programs

* `HNFModRedColW.program` (90 registers; `HNFModStepW` in the bank `0, …, 77`): column `j`,
  then the steps at the rows `r = j + 1, …, k − 1`. After `t` steps the column is
  `Algorithm.hnfModRedCol d H j t`; the steps from `t = k − j − 1` on change nothing
  (`hnfModRedCol_stable`), so the result is `Algorithm.hnfModRedCol d H j k`. Every state
  satisfies `Algorithm.HnfModColInv` (`Algorithm.hnfModRedCol_inv`): its entries are at most `d` in
  absolute value and its row-`r` entry is in `[0, d)` before the step at row `r`, as `HNFModStepW`
  requires.
* `HNFModPhase2W.program` (100 registers; `HNFModRedColW` in the bank `0, …, 89`,
  `HNFModAppendW` in the bank `0, …, 13`): the columns `j = 0, …, k − 1`, appended to the array of
  the result.

## Costs

`HNFModRedColW.time k K = k (HNFModStepW.time k K + 18) + 10` instructions and
`HNFModRedColW.alloc k K = k HNFModStepW.alloc k K` cells; `HNFModPhase2W.time k K =
k (HNFModRedColW.time k K + 7 k + 30) + 10` instructions and `HNFModPhase2W.alloc k K =
k (HNFModRedColW.alloc k K + k + 1)` cells, for `K = ⌊log₂ d⌋ + 1`.

## Main results

* `HNFModRedColW.exec`, `HNFModPhase2W.exec`, `HNFModPhase2W.exec_rename`.
-/

namespace ShortestVectorLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword

variable {k : ℕ}

/-- The reduction of column `j` is stationary from `k − j − 1` steps on. -/
theorem hnfModRedCol_stable (d : ℕ) (H : Vector (Vector ℤ k) k) (j : Fin k) :
    ∀ m, Algorithm.hnfModRedCol d H j (k - (j + 1) + m) =
      Algorithm.hnfModRedCol d H j (k - (j + 1))
  | 0 => rfl
  | m + 1 => by
    rw [show k - (j + 1) + (m + 1) = (k - (j + 1) + m) + 1 by omega,
      Algorithm.hnfModRedCol_succ_of_le d H j (by omega)]
    exact hnfModRedCol_stable d H j m

/-- The reduction of column `j` after `k` steps is the one after `k − j − 1` steps. -/
theorem hnfModRedCol_k (d : ℕ) (H : Vector (Vector ℤ k) k) (j : Fin k) :
    Algorithm.hnfModRedCol d H j k = Algorithm.hnfModRedCol d H j (k - (j + 1)) := by
  have h := hnfModRedCol_stable d H j (j + 1)
  rw [show k - (j + 1) + (j + 1) = k by have := j.isLt; omega] at h
  exact h

/-! ### The reduction of one column -/

namespace HNFModRedColW

/-- The column `v` of `HNFModStepW` (bank register `HNFModStepW.pv`). -/
abbrev sPv : Fin 90 := 62
/-- The column `w` of `HNFModStepW` (bank register `HNFModStepW.pw`). -/
abbrev sPw : Fin 90 := 63
/-- The modulus of `HNFModStepW` (bank register `HNFModStepW.pd`). -/
abbrev sPd : Fin 90 := 64
/-- The row of `HNFModStepW` (bank register `HNFModStepW.rr`). -/
abbrev sRr : Fin 90 := 65
/-- The number of rows of `HNFModStepW` (bank register `HNFModStepW.kk`). -/
abbrev sKk : Fin 90 := 66
/-- The flag of `HNFModStepW` (bank register `HNFModStepW.flag`). -/
abbrev sFlag : Fin 90 := 67
/-- The radix of `HNFModStepW` (bank register `HNFModStepW.beta`). -/
abbrev sBeta : Fin 90 := 68
/-- The half width of `HNFModStepW` (bank register `HNFModStepW.half`). -/
abbrev sHalf : Fin 90 := 69
/-- The frontier of `HNFModStepW` (bank register `HNFModStepW.frontier`). -/
abbrev sFrontier : Fin 90 := 70
/-- The new column of `HNFModStepW` (bank register `HNFModStepW.res`). -/
abbrev sRes : Fin 90 := 71
/-- Input: the array of the columns of `H` (preserved). -/
abbrev pH : Fin 90 := 78
/-- Input: the column `j` (preserved). -/
abbrev jj : Fin 90 := 79
/-- Input: the dimension `k` (preserved). -/
abbrev kk : Fin 90 := 80
/-- Input: the modulus `d` (preserved). -/
abbrev pd : Fin 90 := 81
/-- The radix (preserved). -/
abbrev beta : Fin 90 := 82
/-- The half width `w / 2` (preserved). -/
abbrev half : Fin 90 := 83
/-- The frontier. -/
abbrev frontier : Fin 90 := 84
/-- Output: the reduced column. -/
abbrev pv : Fin 90 := 85
/-- The row `r` of the next step. -/
abbrev rho : Fin 90 := 86
/-- Constant one, also the flag of the reduction step. -/
abbrev one : Fin 90 := 87
/-- Address scratch. -/
abbrev addr : Fin 90 := 88
/-- Scratch. -/
abbrev tmp : Fin 90 := 89

/-- The step at row `r`: `HNFModStepW` with the flag `1` on the column and column `r` of `H`. -/
def body : Code .standard 90 := ram[
  addr ← pH + rho; tmp ← *addr;
  sPv ← pv; sPw ← tmp; sPd ← pd; sRr ← rho; sKk ← kk; sFlag ← one; sBeta ← beta; sHalf ← half;
  sFrontier ← frontier;
  ⟪HNFModStepW.program.rename (natBank (by norm_num))⟫;
  pv ← sRes; frontier ← sFrontier; rho ← rho + one ]

/-- The loop over the rows `r = j + 1, …, k − 1`. -/
def loop : Code .standard 90 := .loop (.lt rho kk) body

/-- **The reduction of column `j`** (`Algorithm.hnfModRedCol d H j k`). -/
def program : Code .standard 90 := ram[
  one ← #1; addr ← pH + jj; pv ← *addr; rho ← jj + one; ⟪loop⟫ ]

/-- The instruction bound. -/
def time (k K : ℕ) : ℕ := k * (HNFModStepW.time k K + 18) + 10

/-- The cells allocated. -/
def alloc (k K : ℕ) : ℕ := k * HNFModStepW.alloc k K

/-- A register at or above the bank is none of the bank registers set by the program. -/
theorem bank_ne {q : Fin 90} (hq : 78 ≤ q.val) :
    q ≠ sPv ∧ q ≠ sPw ∧ q ≠ sPd ∧ q ≠ sRr ∧ q ≠ sKk ∧ q ≠ sFlag ∧ q ≠ sBeta ∧ q ≠ sHalf ∧
      q ≠ sFrontier := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (intro h; rw [h] at hq; exact absurd hq (by decide))

/-- The registers written by the loop. -/
def loopRegs : List (Fin 90) := [frontier, pv, rho, addr, tmp]

/-- The registers at or above the bank, other than those of `loopRegs`, are those of `x₀`. -/
def Frozen (x₀ y : Data 90) : Prop :=
  ∀ q : Fin 90, 78 ≤ q.val → q ∉ loopRegs → y.regs q = x₀.regs q

/-- The invariant of the loop: before the step at row `n`, the column after `n − j − 1` steps. -/
def LoopInv (w d : ℕ) (H : Vector (Vector ℤ k) k) (j : Fin k) (f E : ℕ) (M₀ : ℕ → ℕ)
    (x₀ : Data 90) (n : ℕ) (y : Data 90) : Prop :=
  Frozen x₀ y ∧ (j : ℕ) + 1 ≤ n ∧
    HnfModColAt w y.mem (y.regs pv) (Algorithm.hnfModRedCol d H j (n - (j + 1)))
      (y.regs frontier) ∧
    f ≤ y.regs frontier ∧ y.regs frontier ≤ f + (n - (j + 1)) * E ∧ (∀ a < f, y.mem a = M₀ a)

/-- **One step of the reduction.** -/
private theorem body_step {w : ℕ} (hw : 2 ≤ w) {d f K : ℕ} (hK : Nat.log 2 d + 1 = K)
    {H : Vector (Vector ℤ k) k} {j : Fin k} {M₀ : ℕ → ℕ} {x₀ : Data 90} (hd0 : 0 < d)
    (hH : ∀ i : Fin k, Algorithm.HnfModRed d i H[i] ∧ 0 < H[i][i])
    (hx₀kk : x₀.regs kk = k) (hx₀one : x₀.regs one = 1) (hx₀beta : x₀.regs beta = radix w)
    (hx₀half : x₀.regs half = w / 2) (hpH : HnfModColPrefixAt w M₀ (x₀.regs pH) H k f)
    (hdd : IntAt w M₀ (x₀.regs pd) (d : ℤ) f)
    (hfit : Fits w (f + k * HNFModStepW.alloc k K)) (y : Data 90)
    (hy : LoopInv w d H j f (HNFModStepW.alloc k K) M₀ x₀ (y.regs rho) y)
    (hn : y.regs rho < k) :
    ∃ z, ExecWithin w body y z (HNFModStepW.time k K + 16) ∧
      LoopInv w d H j f (HNFModStepW.alloc k K) M₀ x₀ (y.regs rho + 1) z ∧
      z.regs rho = y.regs rho + 1 := by
  obtain ⟨hfz, hjn, hpv, hfF, hFf, hM⟩ := hy
  obtain ⟨n, hnv⟩ : ∃ n, y.regs rho = n := ⟨_, rfl⟩
  rw [hnv] at hn hjn hpv hFf ⊢
  obtain ⟨t, rfl⟩ : ∃ t, n = (j : ℕ) + 1 + t := ⟨n - (j + 1), by omega⟩
  have ht : (j : ℕ) + 1 + t - (j + 1) = t := by omega
  have ht' : (j : ℕ) + 1 + t + 1 - (j + 1) = t + 1 := by omega
  rw [ht] at hpv hFf
  obtain ⟨Fy, hFy⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
  rw [hFy] at hpv hfF hFf
  obtain ⟨Pv, hPv⟩ : ∃ p, y.regs pv = p := ⟨_, rfl⟩
  rw [hPv] at hpv
  obtain ⟨PH, hPH⟩ : ∃ p, x₀.regs pH = p := ⟨_, rfl⟩
  rw [hPH] at hpH
  have hypH : y.regs pH = PH := (hfz pH (by decide) (by decide)).trans hPH
  have hykk : y.regs kk = k := (hfz kk (by decide) (by decide)).trans hx₀kk
  have hyone : y.regs one = 1 := (hfz one (by decide) (by decide)).trans hx₀one
  have hybeta : y.regs beta = radix w := (hfz beta (by decide) (by decide)).trans hx₀beta
  have hyhalf : y.regs half = w / 2 := (hfz half (by decide) (by decide)).trans hx₀half
  have hypd : y.regs pd = x₀.regs pd := hfz pd (by decide) (by decide)
  set n := (j : ℕ) + 1 + t with hn_def
  -- the column `n` of `H`
  have hcolH := hpH.2 n hn hn
  have hcell : PH + n < f := by have := hpH.1; omega
  obtain ⟨Pw, hPw⟩ : ∃ p, M₀ (PH + n) = p := ⟨_, rfl⟩
  rw [hPw] at hcolH
  have hrd : y.mem (PH + n) = Pw := by rw [hM _ hcell, hPw]
  have hfa : Fits w (PH + n) := hfit.of_le (by omega)
  -- the invariant of the reduction
  have hinv := Algorithm.hnfModRedCol_inv hd0 hH j t
  set v := Algorithm.hnfModRedCol d H j t with hv
  have hvD : ∀ (s : ℕ) (hs : s < k), v[s].natAbs ≤ d := fun s hs =>
    hnfMod_natAbs_le_of_abs_le (hinv.abs_le hH ⟨s, hs⟩)
  have huD : ∀ (s : ℕ) (hs : s < k), H[n][s].natAbs ≤ d := fun s hs =>
    hnfMod_natAbs_le_of_abs_le ((hH ⟨n, hn⟩).1.abs_le ⟨s, hs⟩)
  have hvr : 0 ≤ v[(⟨n, hn⟩ : Fin k)] := ((hinv ⟨n, hn⟩).2.2.2 (by simp only [hn_def]; omega)).1
  have hur : 0 < H[n][(⟨n, hn⟩ : Fin k)] := (hH ⟨n, hn⟩).2
  have hE1 : 0 < HNFModStepW.alloc k K := by
    unfold HNFModStepW.alloc HNFModStepW.quotAlloc; positivity
  have hnext : (t + 1) * HNFModStepW.alloc k K ≤ k * HNFModStepW.alloc k K :=
    Nat.mul_le_mul_right _ (by omega)
  have hstepE : (t + 1) * HNFModStepW.alloc k K = t * HNFModStepW.alloc k K +
      HNFModStepW.alloc k K := by ring
  have hkE : k ≤ k * HNFModStepW.alloc k K := Nat.le_mul_of_pos_right _ hE1
  have hfn : Fits w (n + 1) := hfit.of_le (by omega)
  unfold body
  wram_exec [hypH, hnv, hrd, hPv, hypd, hykk, hyone, hybeta, hyhalf, hFy]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
  have hst := HNFModStepW.exec hw (y₁.comap (natBank (k := 78) (n := 90) (by norm_num)))
    (d := d) (f := Fy) (flg := 1) (r := ⟨n, hn⟩) (v := v) (u := H[n]) hd0
    (by show y₁.regs sBeta = radix w; subst hy₁; wram_simp [hybeta])
    (by show y₁.regs sHalf = w / 2; subst hy₁; wram_simp [hyhalf])
    (by show y₁.regs sFrontier = Fy; subst hy₁; wram_simp [hFy])
    (by show y₁.regs sKk = k; subst hy₁; wram_simp [hykk])
    (by show y₁.regs sRr = n; subst hy₁; wram_simp [hnv])
    (by show y₁.regs sFlag = 1; subst hy₁; wram_simp [hyone])
    (by show HnfModColAt w y₁.mem (y₁.regs sPv) v Fy; rw [em₁]; subst hy₁; wram_simp [hPv]
        exact hpv)
    (by show HnfModColAt w y₁.mem (y₁.regs sPw) H[n] Fy; rw [em₁]; subst hy₁; wram_simp
        exact (hcolH.mono_mem hM).mono hfF)
    (by show IntAt w y₁.mem (y₁.regs sPd) (d : ℤ) Fy; rw [em₁]; subst hy₁; wram_simp [hypd]
        exact (hdd.mono_mem hM).mono hfF)
    hvD huD hvr hur (by rw [hK]; exact hfit.of_le (by omega))
  rw [hK] at hst
  wram_call hst renamed (natBank_injective _) with y₂
    ⟨⟨hcol₂, hF₂, hF₂', hm₂, -, -, -, -, -, -, -, -⟩, hout₂⟩
  obtain ⟨R₂, hR₂⟩ : ∃ p, y₂.regs sRes = p := ⟨_, rfl⟩
  obtain ⟨F₂, hF₂e⟩ : ∃ F', y₂.regs sFrontier = F' := ⟨_, rfl⟩
  have hstep : Algorithm.hnfModColOp d ⟨n, hn⟩
      (hnfModStepQuot 1 v[(⟨n, hn⟩ : Fin k)] H[n][(⟨n, hn⟩ : Fin k)]) v H[n] =
      Algorithm.hnfModRedCol d H j (t + 1) := by
    rw [Algorithm.hnfModRedCol_succ_of_lt d H j hn, ← hnfModRedStep_eq_colOp]
  replace hcol₂ : HnfModColAt w y₂.mem R₂ (Algorithm.hnfModRedCol d H j (t + 1)) F₂ := by
    rw [← hstep, ← hR₂, ← hF₂e]; exact hcol₂
  replace hF₂ : Fy ≤ F₂ := hF₂e ▸ hF₂
  replace hF₂' : F₂ ≤ Fy + HNFModStepW.alloc k K := hF₂e ▸ hF₂'
  have hm₂' : ∀ a < Fy, y₂.mem a = y.mem a := fun a ha => by rw [hm₂ a ha, em₁]
  have g₂ : ∀ q : Fin 90, 78 ≤ q.val → y₂.regs q = y₁.regs q := fun q hq =>
    hout₂ q (natBank_ne _ hq)
  have k₂ : ∀ q : Fin 90, 78 ≤ q.val → q ≠ addr → q ≠ tmp → y₂.regs q = y.regs q := by
    intro q hq b₁ b₂
    obtain ⟨c₁, c₂, c₃, c₄, c₅, c₆, c₇, c₈, c₉⟩ := bank_ne hq
    rw [g₂ q hq]
    subst hy₁
    wram_simp
  have k₂rho : y₂.regs rho = n := by rw [k₂ rho (by decide) (by decide) (by decide), hnv]
  have k₂one : y₂.regs one = 1 := by rw [k₂ one (by decide) (by decide) (by decide), hyone]
  wram_exec [hR₂, hF₂e, k₂rho, k₂one]
  refine ⟨⟨fun q hq hS => ?_, by omega, by wram_simp; rw [ht']; exact hcol₂, by wram_simp; omega,
    by wram_simp; rw [ht']; omega, fun a ha => by wram_simp; rw [hm₂' a (by omega), hM a ha]⟩,
    by wram_simp⟩
  have hS' := hS
  simp only [loopRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hS'
  obtain ⟨b₁, b₂, b₃, b₄, b₅⟩ := hS'
  wram_simp
  rw [k₂ q hq b₄ b₅, hfz q hq hS]

/-- **The reduction of column `j` on the word RAM.** For the array of the columns of `H` at `pH`
(`HnfModColPrefixAt` with all `k` columns), whose columns `i` are reduced at level `i` with
positive diagonal entry, the modulus `d > 0` at `pd`, below the frontier `f`, and a column `j` in
`jj`, the program leaves in `pv` the column `Algorithm.hnfModRedCol d H j k`, within `time k K`
instructions and `alloc k K` cells, `K = ⌊log₂ d⌋ + 1`. Memory below `f` and the input registers
are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 90) {d f : ℕ} {H : Vector (Vector ℤ k) k}
    {j : Fin k} (hd0 : 0 < d) (hH : ∀ i : Fin k, Algorithm.HnfModRed d i H[i] ∧ 0 < H[i][i])
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hk : x.regs kk = k) (hjj : x.regs jj = j)
    (hpH : HnfModColPrefixAt w x.mem (x.regs pH) H k f)
    (hdd : IntAt w x.mem (x.regs pd) (d : ℤ) f)
    (hfit : Fits w (f + alloc k (Nat.log 2 d + 1))) :
    ∃ y, ExecWithin w program x y (time k (Nat.log 2 d + 1)) ∧
      HnfModColAt w y.mem (y.regs pv) (Algorithm.hnfModRedCol d H j k) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc k (Nat.log 2 d + 1) ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs beta = radix w ∧ y.regs half = w / 2 ∧
      y.regs kk = k ∧ y.regs jj = j ∧ y.regs pH = x.regs pH ∧ y.regs pd = x.regs pd := by
  obtain ⟨K, hK⟩ : ∃ K, Nat.log 2 d + 1 = K := ⟨_, rfl⟩
  rw [hK] at hfit ⊢
  unfold alloc at hfit ⊢
  unfold time
  have hE1 : 0 < HNFModStepW.alloc k K := by
    unfold HNFModStepW.alloc HNFModStepW.quotAlloc; positivity
  have hkE : k ≤ k * HNFModStepW.alloc k K := Nat.le_mul_of_pos_right _ hE1
  have hjk := j.isLt
  have h1 : Fits w 1 := fits_one (by omega)
  obtain ⟨PH, hPH⟩ : ∃ p, x.regs pH = p := ⟨_, rfl⟩
  rw [hPH] at hpH
  have hcolj := hpH.2 j hjk hjk
  have hcell : PH + j < f := by have := hpH.1; omega
  have hfa : Fits w (PH + j) := hfit.of_le (by omega)
  have hfj : Fits w (j + 1) := hfit.of_le (by omega)
  unfold program
  wram_exec [hPH, hjj]
  refine WP.name fun x₀ hx₀ => ?_
  have em₀ : x₀.mem = x.mem := by subst hx₀; rfl
  have e : x₀.regs one = 1 ∧ x₀.regs pv = x.mem (PH + j) ∧ x₀.regs rho = j + 1 ∧
      x₀.regs frontier = f ∧ x₀.regs kk = k ∧ x₀.regs beta = radix w ∧ x₀.regs half = w / 2 ∧
      x₀.regs pH = PH ∧ x₀.regs pd = x.regs pd ∧ x₀.regs jj = j := by
    subst hx₀
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> wram_simp [hPH, hjj, hf, hk, hbeta, hhalf]
  obtain ⟨e₁, e₂, e₃, e₄, e₅, e₆, e₇, e₈, e₉, e₁₀⟩ := e
  have hI : LoopInv w d H j f (HNFModStepW.alloc k K) x.mem x₀ (x₀.regs rho) x₀ := by
    rw [e₃]
    refine ⟨fun _ _ _ => rfl, le_refl _, ?_, by rw [e₄], by rw [e₄]; omega,
      fun a _ => by rw [em₀]⟩
    rw [e₂, e₄, Nat.sub_self, em₀]
    simpa [Algorithm.hnfModRedCol] using hcolj
  obtain ⟨y, hy, hyI, hyrho⟩ := ExecWithin.loop_count (index := rho) (limit := kk) (N := k)
    (T := HNFModStepW.time k K + 16) (body := body)
    (fun n y => LoopInv w d H j f (HNFModStepW.alloc k K) x.mem x₀ n y)
    (fun y hy => (hy.1 kk (by decide) (by decide)).trans e₅)
    (fun y hy hn => body_step hw hK hd0 hH e₅ e₁ e₆ e₇ (by rw [e₈]; exact hpH)
      (by rw [e₉]; exact hdd) (hfit.of_le (by omega)) y hy hn)
    (by omega) hI
  rw [e₃] at hy
  refine WP.of_execWithin hy ?_
  obtain ⟨hyfz, -, hypv, hyf, hyF, hyM⟩ := hyI
  rw [← hnfModRedCol_k] at hypv
  have hT : (k - (j + 1)) * (HNFModStepW.time k K + 16 + 2) ≤
      k * (HNFModStepW.time k K + 18) := Nat.mul_le_mul (Nat.sub_le _ _) (le_of_eq rfl)
  have hA : (k - (j + 1)) * HNFModStepW.alloc k K ≤ k * HNFModStepW.alloc k K :=
    Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  refine ⟨by omega, hypv, hyf, by omega, hyM, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hyfz beta (by decide) (by decide), e₆]
  · rw [hyfz half (by decide) (by decide), e₇]
  · rw [hyfz kk (by decide) (by decide), e₅]
  · rw [hyfz jj (by decide) (by decide), e₁₀]
  · rw [hyfz pH (by decide) (by decide), e₈, hPH]
  · rw [hyfz pd (by decide) (by decide), e₉]

/-- `HNFModRedColW.exec` on renamed registers. -/
theorem exec_rename {r' w : ℕ} (g : Fin 90 → Fin r') (hg : g.Injective) (hw : 2 ≤ w)
    (x : Data r') {d f : ℕ} {H : Vector (Vector ℤ k) k} {j : Fin k} (hd0 : 0 < d)
    (hH : ∀ i : Fin k, Algorithm.HnfModRed d i H[i] ∧ 0 < H[i][i])
    (hbeta : x.regs (g beta) = radix w) (hhalf : x.regs (g half) = w / 2)
    (hf : x.regs (g frontier) = f) (hk : x.regs (g kk) = k) (hjj : x.regs (g jj) = j)
    (hpH : HnfModColPrefixAt w x.mem (x.regs (g pH)) H k f)
    (hdd : IntAt w x.mem (x.regs (g pd)) (d : ℤ) f)
    (hfit : Fits w (f + alloc k (Nat.log 2 d + 1))) :
    ∃ y, ExecWithin w (program.rename g) x y (time k (Nat.log 2 d + 1)) ∧
      HnfModColAt w y.mem (y.regs (g pv)) (Algorithm.hnfModRedCol d H j k)
        (y.regs (g frontier)) ∧
      f ≤ y.regs (g frontier) ∧ y.regs (g frontier) ≤ f + alloc k (Nat.log 2 d + 1) ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs (g beta) = radix w ∧ y.regs (g half) = w / 2 ∧
      y.regs (g kk) = k ∧ y.regs (g jj) = j ∧ y.regs (g pH) = x.regs (g pH) ∧
      y.regs (g pd) = x.regs (g pd) ∧ ∀ i, (∀ i', g i' ≠ i) → y.regs i = x.regs i := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hd0 hH hbeta hhalf hf hk hjj hpH hdd hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, hframe⟩

end HNFModRedColW

/-! ### Phase 2 on the word RAM -/

namespace HNFModPhase2W

/-- The columns of `HNFModRedColW` (bank register `HNFModRedColW.pH`). -/
abbrev rPH : Fin 100 := 78
/-- The column of `HNFModRedColW` (bank register `HNFModRedColW.jj`). -/
abbrev rJj : Fin 100 := 79
/-- The dimension of `HNFModRedColW` (bank register `HNFModRedColW.kk`). -/
abbrev rKk : Fin 100 := 80
/-- The modulus of `HNFModRedColW` (bank register `HNFModRedColW.pd`). -/
abbrev rPd : Fin 100 := 81
/-- The radix of `HNFModRedColW` (bank register `HNFModRedColW.beta`). -/
abbrev rBeta : Fin 100 := 82
/-- The half width of `HNFModRedColW` (bank register `HNFModRedColW.half`). -/
abbrev rHalf : Fin 100 := 83
/-- The frontier of `HNFModRedColW` (bank register `HNFModRedColW.frontier`). -/
abbrev rFrontier : Fin 100 := 84
/-- The reduced column of `HNFModRedColW` (bank register `HNFModRedColW.pv`). -/
abbrev rPv : Fin 100 := 85
/-- The array of `HNFModAppendW` (bank register `HNFModAppendW.src`). -/
abbrev aSrc : Fin 100 := 7
/-- The length of `HNFModAppendW` (bank register `HNFModAppendW.len`). -/
abbrev aLen : Fin 100 := 8
/-- The word of `HNFModAppendW` (bank register `HNFModAppendW.val`). -/
abbrev aVal : Fin 100 := 9
/-- The frontier of `HNFModAppendW` (bank register `HNFModAppendW.frontier`). -/
abbrev aFrontier : Fin 100 := 10
/-- The new array of `HNFModAppendW` (bank register `HNFModAppendW.res`). -/
abbrev aRes : Fin 100 := 11
/-- Input: the array of the columns of `H` (preserved). -/
abbrev pH : Fin 100 := 90
/-- Input: the dimension `k` (preserved). -/
abbrev kk : Fin 100 := 91
/-- Input: the modulus `d` (preserved). -/
abbrev pd : Fin 100 := 92
/-- The radix (preserved). -/
abbrev beta : Fin 100 := 93
/-- The half width `w / 2` (preserved). -/
abbrev half : Fin 100 := 94
/-- The frontier. -/
abbrev frontier : Fin 100 := 95
/-- Output: the array of the reduced columns. -/
abbrev pout : Fin 100 := 96
/-- The column counter `j`. -/
abbrev jj : Fin 100 := 97
/-- Constant one. -/
abbrev one : Fin 100 := 98
/-- Scratch. -/
abbrev tmp : Fin 100 := 99

/-- Column `j`: its reduction, appended to the result. -/
def body : Code .standard 100 := ram[
  rPH ← pH; rJj ← jj; rKk ← kk; rPd ← pd; rBeta ← beta; rHalf ← half; rFrontier ← frontier;
  ⟪HNFModRedColW.program.rename (natBank (by norm_num))⟫;
  tmp ← rPv; frontier ← rFrontier;
  aSrc ← pout; aLen ← jj; aVal ← tmp; aFrontier ← frontier;
  ⟪HNFModAppendW.program.rename (natBank (by norm_num))⟫;
  pout ← aRes; frontier ← aFrontier; jj ← jj + one ]

/-- The loop over the columns. -/
def loop : Code .standard 100 := .loop (.lt jj kk) body

/-- **Phase 2** (`Algorithm.hnfModPhase2 d H`). -/
def program : Code .standard 100 := ram[ one ← #1; pout ← frontier; jj ← #0; ⟪loop⟫ ]

/-- The instruction bound. -/
def time (k K : ℕ) : ℕ := k * (HNFModRedColW.time k K + 7 * k + 30) + 10

/-- The cells allocated. -/
def alloc (k K : ℕ) : ℕ := k * (HNFModRedColW.alloc k K + k + 1)

/-- A register at or above the bank is none of the bank registers set by the program. -/
theorem bank_ne {q : Fin 100} (hq : 90 ≤ q.val) :
    q ≠ rPH ∧ q ≠ rJj ∧ q ≠ rKk ∧ q ≠ rPd ∧ q ≠ rBeta ∧ q ≠ rHalf ∧ q ≠ rFrontier ∧
      q ≠ aSrc ∧ q ≠ aLen ∧ q ≠ aVal ∧ q ≠ aFrontier := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (intro h; rw [h] at hq; exact absurd hq (by decide))

/-- The registers written by the loop. -/
def loopRegs : List (Fin 100) := [frontier, pout, jj, tmp]

/-- The registers at or above the bank, other than those of `loopRegs`, are those of `x₀`. -/
def Frozen (x₀ y : Data 100) : Prop :=
  ∀ q : Fin 100, 90 ≤ q.val → q ∉ loopRegs → y.regs q = x₀.regs q

/-- The invariant of the loop: after `n` columns, the first `n` columns of the result. -/
def LoopInv (w d : ℕ) (H : Vector (Vector ℤ k) k) (f E : ℕ) (M₀ : ℕ → ℕ) (x₀ : Data 100)
    (n : ℕ) (y : Data 100) : Prop :=
  Frozen x₀ y ∧
    HnfModColPrefixAt w y.mem (y.regs pout) (Algorithm.hnfModPhase2 d H) n (y.regs frontier) ∧
    f ≤ y.regs frontier ∧ y.regs frontier ≤ f + n * E ∧ (∀ a < f, y.mem a = M₀ a)

/-- **One column of phase 2.** -/
private theorem body_step {w : ℕ} (hw : 2 ≤ w) {d f K : ℕ} (hK : Nat.log 2 d + 1 = K)
    {H : Vector (Vector ℤ k) k} {M₀ : ℕ → ℕ} {x₀ : Data 100} (hd0 : 0 < d)
    (hH : ∀ i : Fin k, Algorithm.HnfModRed d i H[i] ∧ 0 < H[i][i])
    (hx₀kk : x₀.regs kk = k) (hx₀one : x₀.regs one = 1) (hx₀beta : x₀.regs beta = radix w)
    (hx₀half : x₀.regs half = w / 2) (hpH : HnfModColPrefixAt w M₀ (x₀.regs pH) H k f)
    (hdd : IntAt w M₀ (x₀.regs pd) (d : ℤ) f)
    (hfit : Fits w (f + k * (HNFModRedColW.alloc k K + k + 1))) (y : Data 100)
    (hy : LoopInv w d H f (HNFModRedColW.alloc k K + k + 1) M₀ x₀ (y.regs jj) y)
    (hn : y.regs jj < k) :
    ∃ z, ExecWithin w body y z (HNFModRedColW.time k K + 7 * k + 28) ∧
      LoopInv w d H f (HNFModRedColW.alloc k K + k + 1) M₀ x₀ (y.regs jj + 1) z ∧
      z.regs jj = y.regs jj + 1 := by
  obtain ⟨hfz, hpout, hfF, hFf, hM⟩ := hy
  obtain ⟨n, hnv⟩ : ∃ n, y.regs jj = n := ⟨_, rfl⟩
  rw [hnv] at hn hpout hFf ⊢
  obtain ⟨Fy, hFy⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
  rw [hFy] at hpout hfF hFf
  obtain ⟨Po, hPo⟩ : ∃ p, y.regs pout = p := ⟨_, rfl⟩
  rw [hPo] at hpout
  have hykk : y.regs kk = k := (hfz kk (by decide) (by decide)).trans hx₀kk
  have hyone : y.regs one = 1 := (hfz one (by decide) (by decide)).trans hx₀one
  have hybeta : y.regs beta = radix w := (hfz beta (by decide) (by decide)).trans hx₀beta
  have hyhalf : y.regs half = w / 2 := (hfz half (by decide) (by decide)).trans hx₀half
  have hypH : y.regs pH = x₀.regs pH := hfz pH (by decide) (by decide)
  have hypd : y.regs pd = x₀.regs pd := hfz pd (by decide) (by decide)
  have hnext : (n + 1) * (HNFModRedColW.alloc k K + k + 1) ≤
      k * (HNFModRedColW.alloc k K + k + 1) := Nat.mul_le_mul_right _ hn
  have hstepE : (n + 1) * (HNFModRedColW.alloc k K + k + 1) =
      n * (HNFModRedColW.alloc k K + k + 1) + (HNFModRedColW.alloc k K + k + 1) := by ring
  have hE1 : n + 1 ≤ (n + 1) * (HNFModRedColW.alloc k K + k + 1) :=
    Nat.le_mul_of_pos_right _ (by omega)
  have hfn : Fits w (n + 1) := hfit.of_le (by omega)
  unfold body
  wram_exec [hypH, hnv, hykk, hypd, hybeta, hyhalf, hFy]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
  have hrc := HNFModRedColW.exec hw (y₁.comap (natBank (k := 90) (n := 100) (by norm_num)))
    (d := d) (f := Fy) (H := H) (j := ⟨n, hn⟩) hd0 hH
    (by show y₁.regs rBeta = radix w; subst hy₁; wram_simp [hybeta])
    (by show y₁.regs rHalf = w / 2; subst hy₁; wram_simp [hyhalf])
    (by show y₁.regs rFrontier = Fy; subst hy₁; wram_simp [hFy])
    (by show y₁.regs rKk = k; subst hy₁; wram_simp [hykk])
    (by show y₁.regs rJj = n; subst hy₁; wram_simp [hnv])
    (by show HnfModColPrefixAt w y₁.mem (y₁.regs rPH) H k Fy; rw [em₁]; subst hy₁
        wram_simp [hypH]
        exact (hpH.mono_mem hM).mono hfF)
    (by show IntAt w y₁.mem (y₁.regs rPd) (d : ℤ) Fy; rw [em₁]; subst hy₁; wram_simp [hypd]
        exact (hdd.mono_mem hM).mono hfF)
    (by rw [hK]; exact hfit.of_le (by omega))
  rw [hK] at hrc
  wram_call hrc renamed (natBank_injective _) with y₂
    ⟨⟨hcol₂, hF₂, hF₂', hm₂, -, -, -, -, -, -⟩, hout₂⟩
  obtain ⟨V₂, hV₂⟩ : ∃ p, y₂.regs rPv = p := ⟨_, rfl⟩
  obtain ⟨F₂, hF₂e⟩ : ∃ F', y₂.regs rFrontier = F' := ⟨_, rfl⟩
  have hget : (Algorithm.hnfModPhase2 d H)[n] = Algorithm.hnfModRedCol d H ⟨n, hn⟩ k := by
    simp [Algorithm.hnfModPhase2]
  replace hcol₂ : HnfModColAt w y₂.mem V₂ (Algorithm.hnfModPhase2 d H)[n] F₂ := by
    rw [hget, ← hV₂, ← hF₂e]; exact hcol₂
  replace hF₂ : Fy ≤ F₂ := hF₂e ▸ hF₂
  replace hF₂' : F₂ ≤ Fy + HNFModRedColW.alloc k K := hF₂e ▸ hF₂'
  have hm₂' : ∀ a < Fy, y₂.mem a = y.mem a := fun a ha => by rw [hm₂ a ha, em₁]
  have g₂ : ∀ q : Fin 100, 90 ≤ q.val → y₂.regs q = y₁.regs q := fun q hq =>
    hout₂ q (natBank_ne _ hq)
  have k₂ : ∀ q : Fin 100, 90 ≤ q.val → y₂.regs q = y.regs q := by
    intro q hq
    obtain ⟨c₁, c₂, c₃, c₄, c₅, c₆, c₇, -⟩ := bank_ne hq
    rw [g₂ q hq]
    subst hy₁
    wram_simp
  have k₂pout : y₂.regs pout = Po := by rw [k₂ pout (by decide), hPo]
  have k₂jj : y₂.regs jj = n := by rw [k₂ jj (by decide), hnv]
  have hpout₂ : HnfModColPrefixAt w y₂.mem Po (Algorithm.hnfModPhase2 d H) n F₂ :=
    (hpout.mono_mem hm₂').mono hF₂
  have hPoF : Po + n ≤ F₂ := hpout₂.1
  wram_exec [hV₂, hF₂e, k₂pout, k₂jj]
  refine WP.name fun y₃ hy₃ => ?_
  have em₃ : y₃.mem = y₂.mem := by subst hy₃; rfl
  have hap := HNFModAppendW.exec (w := w)
    (y₃.comap (natBank (k := 14) (n := 100) (by norm_num))) (s := Po) (n := n) (v := V₂)
    (F := F₂) hw
    (by show y₃.regs aSrc = Po; subst hy₃; wram_simp [k₂pout])
    (by show y₃.regs aLen = n; subst hy₃; wram_simp [k₂jj])
    (by show y₃.regs aVal = V₂; subst hy₃; wram_simp)
    (by show y₃.regs aFrontier = F₂; subst hy₃; wram_simp) hPoF (hfit.of_le (by omega))
  wram_call hap renamed (natBank_injective _) with y₄ ⟨⟨hres₄, hF₄, hm₄, -, -, -⟩, hout₄⟩
  replace hres₄ : y₄.regs aRes = F₂ := hres₄
  replace hF₄ : y₄.regs aFrontier = F₂ + n + 1 := hF₄
  have hm₄' : y₄.mem = Function.update (ArrayCopy.copyPrefix y₂.mem Po F₂ n) (F₂ + n) V₂ := by
    rw [hm₄, em₃]
  have hm₄F : ∀ a < F₂, y₄.mem a = y₂.mem a := fun a ha => by
    rw [hm₄', Function.update_of_ne (by omega), ArrayCopy.copyPrefix_outside (by omega)]
  have g₄ : ∀ q : Fin 100, 90 ≤ q.val → y₄.regs q = y₃.regs q := fun q hq =>
    hout₄ q (natBank_ne _ (le_trans (by norm_num) hq))
  have k₄ : ∀ q : Fin 100, 90 ≤ q.val → q ≠ tmp → q ≠ frontier → y₄.regs q = y.regs q := by
    intro q hq b₁ b₂
    obtain ⟨-, -, -, -, -, -, -, c₁, c₂, c₃, c₄⟩ := bank_ne hq
    rw [g₄ q hq]
    subst hy₃
    wram_simp
    exact k₂ q hq
  have k₄one : y₄.regs one = 1 := by rw [k₄ one (by decide) (by decide) (by decide), hyone]
  have k₄jj : y₄.regs jj = n := by rw [k₄ jj (by decide) (by decide) (by decide), hnv]
  have hnew : HnfModColPrefixAt w y₄.mem F₂ (Algorithm.hnfModPhase2 d H) (n + 1)
      (F₂ + n + 1) := by
    rw [hm₄']
    exact hpout₂.append hn hcol₂ (fun _ _ _ => rfl)
  wram_exec [hres₄, hF₄, k₄jj, k₄one]
  refine ⟨⟨fun q hq hS => ?_, by wram_simp; exact hnew, by wram_simp; omega, by wram_simp; omega,
    fun a ha => ?_⟩, by wram_simp⟩
  · have hS' := hS
    simp only [loopRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hS'
    obtain ⟨b₁, b₂, b₃, b₄⟩ := hS'
    wram_simp
    rw [k₄ q hq b₄ b₁, hfz q hq hS]
  · wram_simp
    rw [hm₄F a (by omega), hm₂' a (by omega), hM a ha]

/-- **Phase 2 on the word RAM.** For the array of the columns of `H` at `pH`, whose columns `i`
are reduced at level `i` with positive diagonal entry, and the modulus `d > 0` at `pd`, below the
frontier `f`, the program leaves in `pout` the array of the `k` columns of
`Algorithm.hnfModPhase2 d H`, within `time k K` instructions and `alloc k K` cells,
`K = ⌊log₂ d⌋ + 1`. Memory below `f` and the input registers are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 100) {d f : ℕ} {H : Vector (Vector ℤ k) k}
    (hd0 : 0 < d) (hH : ∀ i : Fin k, Algorithm.HnfModRed d i H[i] ∧ 0 < H[i][i])
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hk : x.regs kk = k) (hpH : HnfModColPrefixAt w x.mem (x.regs pH) H k f)
    (hdd : IntAt w x.mem (x.regs pd) (d : ℤ) f)
    (hfit : Fits w (f + alloc k (Nat.log 2 d + 1))) :
    ∃ y, ExecWithin w program x y (time k (Nat.log 2 d + 1)) ∧
      HnfModColPrefixAt w y.mem (y.regs pout) (Algorithm.hnfModPhase2 d H) k
        (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc k (Nat.log 2 d + 1) ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs beta = radix w ∧ y.regs half = w / 2 ∧
      y.regs kk = k ∧ y.regs pH = x.regs pH ∧ y.regs pd = x.regs pd := by
  obtain ⟨K, hK⟩ : ∃ K, Nat.log 2 d + 1 = K := ⟨_, rfl⟩
  rw [hK] at hfit ⊢
  unfold alloc at hfit ⊢
  unfold time
  have h1 : Fits w 1 := fits_one (by omega)
  have hff : Fits w f := hfit.of_le (by omega)
  unfold program
  wram_exec [hf]
  refine WP.name fun x₀ hx₀ => ?_
  have em₀ : x₀.mem = x.mem := by subst hx₀; rfl
  have e : x₀.regs one = 1 ∧ x₀.regs pout = f ∧ x₀.regs jj = 0 ∧ x₀.regs frontier = f ∧
      x₀.regs kk = k ∧ x₀.regs beta = radix w ∧ x₀.regs half = w / 2 ∧
      x₀.regs pH = x.regs pH ∧ x₀.regs pd = x.regs pd := by
    subst hx₀
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> wram_simp [hf, hk, hbeta, hhalf]
  obtain ⟨e₁, e₂, e₃, e₄, e₅, e₆, e₇, e₈, e₉⟩ := e
  have hI : LoopInv w d H f (HNFModRedColW.alloc k K + k + 1) x.mem x₀ (x₀.regs jj) x₀ := by
    rw [e₃]
    refine ⟨fun _ _ _ => rfl, ?_, by rw [e₄], by rw [e₄]; omega, fun a _ => by rw [em₀]⟩
    rw [e₂, e₄]
    exact HnfModColPrefixAt.zero (le_refl f)
  obtain ⟨y, hy, hyI, -⟩ := ExecWithin.loop_count (index := jj) (limit := kk) (N := k)
    (T := HNFModRedColW.time k K + 7 * k + 28) (body := body)
    (fun n y => LoopInv w d H f (HNFModRedColW.alloc k K + k + 1) x.mem x₀ n y)
    (fun y hy => (hy.1 kk (by decide) (by decide)).trans e₅)
    (fun y hy hn => body_step hw hK hd0 hH e₅ e₁ e₆ e₇ (by rw [e₈]; exact hpH)
      (by rw [e₉]; exact hdd) hfit y hy hn)
    (by omega) hI
  rw [e₃, Nat.sub_zero] at hy
  refine WP.of_execWithin hy ?_
  obtain ⟨hyfz, hyout, hyf, hyF, hyM⟩ := hyI
  have hT : k * (HNFModRedColW.time k K + 7 * k + 28 + 2) =
      k * (HNFModRedColW.time k K + 7 * k + 30) := by ring
  refine ⟨by omega, hyout, hyf, by omega, hyM, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hyfz beta (by decide) (by decide), e₆]
  · rw [hyfz half (by decide) (by decide), e₇]
  · rw [hyfz kk (by decide) (by decide), e₅]
  · rw [hyfz pH (by decide) (by decide), e₈]
  · rw [hyfz pd (by decide) (by decide), e₉]

/-- `HNFModPhase2W.exec` on renamed registers. -/
theorem exec_rename {r' w : ℕ} (g : Fin 100 → Fin r') (hg : g.Injective) (hw : 2 ≤ w)
    (x : Data r') {d f : ℕ} {H : Vector (Vector ℤ k) k} (hd0 : 0 < d)
    (hH : ∀ i : Fin k, Algorithm.HnfModRed d i H[i] ∧ 0 < H[i][i])
    (hbeta : x.regs (g beta) = radix w) (hhalf : x.regs (g half) = w / 2)
    (hf : x.regs (g frontier) = f) (hk : x.regs (g kk) = k)
    (hpH : HnfModColPrefixAt w x.mem (x.regs (g pH)) H k f)
    (hdd : IntAt w x.mem (x.regs (g pd)) (d : ℤ) f)
    (hfit : Fits w (f + alloc k (Nat.log 2 d + 1))) :
    ∃ y, ExecWithin w (program.rename g) x y (time k (Nat.log 2 d + 1)) ∧
      HnfModColPrefixAt w y.mem (y.regs (g pout)) (Algorithm.hnfModPhase2 d H) k
        (y.regs (g frontier)) ∧
      f ≤ y.regs (g frontier) ∧ y.regs (g frontier) ≤ f + alloc k (Nat.log 2 d + 1) ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs (g beta) = radix w ∧ y.regs (g half) = w / 2 ∧
      y.regs (g kk) = k ∧ y.regs (g pH) = x.regs (g pH) ∧ y.regs (g pd) = x.regs (g pd) ∧
      ∀ i, (∀ i', g i' ≠ i) → y.regs i = x.regs i := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hd0 hH hbeta hhalf hf hk hpH hdd hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, hframe⟩

end HNFModPhase2W

end ShortestVectorLIP.WordRAM
