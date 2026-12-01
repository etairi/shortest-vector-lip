import ShortestVectorLIP.WordRAM.IQS.Data
import ShortestVectorLIP.WordRAM.LinAlg.GramRealize

/-!
# [IQS18] on the word RAM, III: constant matrices and families

Zero and identity matrices and the zero family for the word-RAM implementation of the [IQS18]-based shrunk-subspace
oracle (`Algorithm.iqsShrunkRun`): the unreachable branches of the oracle output the zero matrix, the main loop starts
from the zero family `0 : Fin p → Matrix (Fin 1) (Fin 1) ℚ` (`ShrunkSubspace.ncCertificate`), and the projector of
the last step is computed column by column from the identity. It proves no numbered lemma of the paper.

## Programs (24 registers, one register file)

* `ConstMatW.core`: for two rationals `c₁` (at `dp`) and `c₀` (at `zp`) below the frontier `f`, the `k × l` matrix
  `diagConst k l c₁ c₀` (entry `c₁` where `i = j`, `c₀` elsewhere) at `f`: the header `k, l` and `k l` entry pointers,
  all pointing to the two given rationals. One counted loop over `e < k l`, with `i = e / l`, `j = e % l`.
* `ConstMatW.consts`: the rationals `0` (six cells at `f`, `RatVec.ratAt_zero`) and `1` (five cells at `f + 6`,
  `GramRealizeW`-style layout).
* `ConstMatW.zeroProgram`: `consts`, then `core` with both pointers at `0`: the zero matrix.
* `ConstMatW.idProgram`: `consts`, then `core` with `1` on the diagonal: for `k = l = n` the identity matrix.
* `ConstMatW.famProgram`: the zero `d × d` matrix, then a family header `p, d, d` and `p` pointers to it: the zero
  family `fun _ : Fin p => 0`.

All entries share the rationals `0` and `1`, so the costs depend on the dimensions only.

## Costs

* `core`: `coreTime k l = 9 k l + 10` instructions, `k l + 2` cells.
* `zeroProgram`, `idProgram`: `matTime k l = 9 k l + 45` instructions, `matAlloc k l = k l + 13` cells.
* `famProgram`: `famTime p d = 9 d d + 5 p + 60` instructions, `famAlloc p d = d d + p + 16` cells.

## Main results

* `diagConst_zero`, `diagConst_one`: `diagConst k l 0 0 = 0` and `diagConst n n 1 0 = 1`.
* `ConstMatW.core_exec`, `ConstMatW.zeroExec`, `ConstMatW.idExec`, `ConstMatW.famExec`, with `*_rename` forms.
-/

namespace ShortestVectorLIP.WordRAM.IqsW

open Cslib.WordRAM

/-! ### The matrices -/

/-- The `k × l` matrix with `a` on the diagonal `i = j` and `b` elsewhere. -/
def diagConst (k l : ℕ) (a b : ℚ) : Matrix (Fin k) (Fin l) ℚ := fun i j => if (i : ℕ) = j then a else b

/-- The zero matrix. -/
theorem diagConst_zero (k l : ℕ) : diagConst k l 0 0 = 0 := by
  funext i j
  simp [diagConst]

/-- The identity matrix. -/
theorem diagConst_one (n : ℕ) : diagConst n n 1 0 = 1 := by
  funext i j
  simp only [diagConst, Matrix.one_apply, Fin.val_inj]

namespace ConstMatW

/-- Input: the number `k` of rows (preserved by `core`). -/
abbrev pk : Fin 24 := 0
/-- Input: the number `l` of columns (preserved by `core`). -/
abbrev pl : Fin 24 := 1
/-- The frontier. -/
abbrev frontier : Fin 24 := 2
/-- Output: the matrix (or the family). -/
abbrev res : Fin 24 := 3
/-- Constant one. -/
abbrev one : Fin 24 := 4
/-- Constant two. -/
abbrev two : Fin 24 := 5
/-- Constant zero. -/
abbrev zero : Fin 24 := 6
/-- The off-diagonal rational. -/
abbrev zp : Fin 24 := 7
/-- The diagonal rational. -/
abbrev dp : Fin 24 := 8
/-- `k l`. -/
abbrev rc : Fin 24 := 9
/-- The entry pointer cells. -/
abbrev mb : Fin 24 := 10
/-- The entry index `e`. -/
abbrev ix : Fin 24 := 11
/-- The row `e / l`. -/
abbrev ii : Fin 24 := 12
/-- The column `e % l`. -/
abbrev jj : Fin 24 := 13
/-- Scratch. -/
abbrev t : Fin 24 := 14
/-- The entry pointer cell. -/
abbrev cell : Fin 24 := 15
/-- Input of `famProgram`: the number `p` of matrices (preserved). -/
abbrev np : Fin 24 := 16
/-- The family. -/
abbrev fam : Fin 24 := 17
/-- The matrix index. -/
abbrev gi : Fin 24 := 18
/-- Scratch. -/
abbrev s : Fin 24 := 19
/-- The family pointer cells. -/
abbrev fb : Fin 24 := 20

/-- One entry `e`, with `i = e / l`, `j = e % l`: the pointer to the diagonal rational if `i = j`, to the
off-diagonal one otherwise. -/
def cellBody : Code .standard 24 := ram[
  ii ← ix / pl; jj ← ix % pl; cell ← mb + ix;
  if ii = jj then [ *cell ← dp ] else [ *cell ← zp ];
  ix ← ix + one ]

/-- **The matrix `diagConst k l c₁ c₀`** at the frontier, for `c₁` at `dp` and `c₀` at `zp`. -/
def core : Code .standard 24 := ram[
  res ← frontier; *res ← pk; t ← res + one; *t ← pl;
  rc ← pk * pl; mb ← res + two; frontier ← mb + rc;
  ix ← #0;
  while ix < rc do [ ⟪cellBody⟫ ] ]

/-- The rationals `0` at `f` (`[f + 2, f + 4, 0, 0, 1, 1]`) and `1` at `f + 6` (`[f + 8, f + 9, 0, 1, 1]`), the
constants, and the frontier at `f + 11`. -/
def consts : Code .standard 24 := ram[
  one ← #1; two ← #2; zero ← #0;
  zp ← frontier; t ← zp + two; *zp ← t; s ← t + two; t ← zp + one; *t ← s;
  t ← zp + two; *t ← zero; t ← t + one; *t ← zero; t ← t + one; *t ← one; t ← t + one; *t ← one;
  dp ← t + one; t ← dp + two; *dp ← t; t ← t + one; s ← dp + one; *s ← t;
  t ← dp + two; *t ← zero; t ← t + one; *t ← one; t ← t + one; *t ← one;
  frontier ← t + one ]

/-- **The zero matrix** `0 : Matrix (Fin k) (Fin l) ℚ`. -/
def zeroProgram : Code .standard 24 := ram[ ⟪consts⟫; dp ← zp; ⟪core⟫ ]

/-- **The identity pattern** `diagConst k l 1 0` (the identity matrix for `k = l`). -/
def idProgram : Code .standard 24 := ram[ ⟪consts⟫; ⟪core⟫ ]

/-- One family pointer cell. -/
def famBody : Code .standard 24 := ram[ s ← fb + gi; *s ← res; gi ← gi + one ]

/-- **The zero family** `fun _ : Fin p => (0 : Matrix (Fin d) (Fin d) ℚ)`, for `d` in `pk` and `p` in `np`: one zero
matrix, then the family header `p, d, d` and `p` pointers to it. -/
def famProgram : Code .standard 24 := ram[
  ⟪consts⟫; dp ← zp; pl ← pk; ⟪core⟫;
  fam ← frontier; *fam ← np; t ← fam + one; *t ← pk; t ← t + one; *t ← pk;
  fb ← t + one; frontier ← fb + np;
  gi ← #0;
  while gi < np do [ ⟪famBody⟫ ];
  res ← fam ]

/-- The instruction bound of `core`. -/
def coreTime (k l : ℕ) : ℕ := 9 * (k * l) + 10

/-- The instruction bound of `zeroProgram` and `idProgram`. -/
def matTime (k l : ℕ) : ℕ := 9 * (k * l) + 45

/-- The cells allocated by `zeroProgram` and `idProgram`. -/
def matAlloc (k l : ℕ) : ℕ := k * l + 13

/-- The instruction bound of `famProgram`. -/
def famTime (p d : ℕ) : ℕ := 9 * (d * d) + 5 * p + 60

/-- The cells allocated by `famProgram`. -/
def famAlloc (p d : ℕ) : ℕ := d * d + p + 16

/-- `matTime` is monotone. -/
theorem matTime_mono {k k' l l' : ℕ} (hk : k ≤ k') (hl : l ≤ l') : matTime k l ≤ matTime k' l' := by
  unfold matTime
  have := Nat.mul_le_mul hk hl
  omega

/-- `matAlloc` is monotone. -/
theorem matAlloc_mono {k k' l l' : ℕ} (hk : k ≤ k') (hl : l ≤ l') : matAlloc k l ≤ matAlloc k' l' := by
  unfold matAlloc
  have := Nat.mul_le_mul hk hl
  omega

/-- `famTime` is monotone. -/
theorem famTime_mono {p p' d d' : ℕ} (hp : p ≤ p') (hd : d ≤ d') : famTime p d ≤ famTime p' d' := by
  unfold famTime
  have := Nat.mul_le_mul hd hd
  omega

/-- `famAlloc` is monotone. -/
theorem famAlloc_mono {p p' d d' : ℕ} (hp : p ≤ p') (hd : d ≤ d') : famAlloc p d ≤ famAlloc p' d' := by
  unfold famAlloc
  have := Nat.mul_le_mul hd hd
  omega

/-! #### The core -/

/-- The registers written by `cellBody`. -/
def cellRegs : List (Fin 24) := [ii, jj, cell, ix]

/-- The value of the entry pointer cell `e`. -/
def cellVal (l D Z e : ℕ) : ℕ := if e / l = e % l then D else Z

/-- The invariant of the loop over the entries after `e` rounds, from the data `y₀` at its start. -/
def CellInv (y₀ : Data 24) (Mb l D Z : ℕ) (e : ℕ) (y : Data 24) : Prop :=
  (∀ q : Fin 24, q ∉ cellRegs → y.regs q = y₀.regs q) ∧ (∀ a < Mb, y.mem a = y₀.mem a) ∧
    ∀ e' < e, y.mem (Mb + e') = cellVal l D Z e'

/-- **One entry.** -/
theorem cellBody_exec {w : ℕ} (y₀ : Data 24) {Mb l D Z RC : ℕ} (hpl : y₀.regs pl = l) (hmb : y₀.regs mb = Mb)
    (hdp : y₀.regs dp = D) (hzp : y₀.regs zp = Z) (hone : y₀.regs one = 1) (hl : RC ≤ RC * l)
    (hfit : Fits w (Mb + RC)) (y : Data 24) (hy : CellInv y₀ Mb l D Z (y.regs ix) y) (hlt : y.regs ix < RC) :
    ∃ z, ExecWithin w cellBody y z 7 ∧ CellInv y₀ Mb l D Z (y.regs ix + 1) z ∧ z.regs ix = y.regs ix + 1 := by
  obtain ⟨e, he⟩ : ∃ e, y.regs ix = e := ⟨_, rfl⟩
  rw [he] at hy hlt ⊢
  obtain ⟨hregs, hmem, hcells⟩ := hy
  have hlpos : 0 < l := by
    rcases Nat.eq_zero_or_pos l with h0 | h0
    · rw [h0, Nat.mul_zero] at hl; omega
    · exact h0
  have rg : ∀ q : Fin 24, q ∉ cellRegs → y.regs q = y₀.regs q := hregs
  have r_pl : y.regs pl = l := by rw [rg pl (by decide), hpl]
  have r_mb : y.regs mb = Mb := by rw [rg mb (by decide), hmb]
  have r_dp : y.regs dp = D := by rw [rg dp (by decide), hdp]
  have r_zp : y.regs zp = Z := by rw [rg zp (by decide), hzp]
  have r_one : y.regs one = 1 := by rw [rg one (by decide), hone]
  have hdiv : e / l ≤ e := Nat.div_le_self e l
  have hmod : e % l ≤ e := Nat.mod_le e l
  have hf₁ : Fits w (e / l) := hfit.of_le (by omega)
  have hf₂ : Fits w (e % l) := hfit.of_le (by omega)
  have hf₃ : Fits w (Mb + e) := hfit.of_le (by omega)
  have hf₄ : Fits w (e + 1) := hfit.of_le (by omega)
  have hregs' : ∀ q : Fin 24, q ∉ cellRegs → q ≠ ii ∧ q ≠ jj ∧ q ≠ cell ∧ q ≠ ix := by
    intro q hq
    simp only [cellRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
    exact hq
  unfold cellBody
  by_cases hd : e / l = e % l
  · wram_exec [he, r_pl, r_mb, r_dp, r_zp, r_one, hd]
    refine ⟨⟨fun q hq => ?_, fun a ha => ?_, fun e' he' => ?_⟩, by wram_simp⟩
    · obtain ⟨n₁, n₂, n₃, n₄⟩ := hregs' q hq
      wram_simp
      exact hregs q hq
    · wram_simp
      exact hmem a ha
    · rcases Nat.lt_succ_iff_lt_or_eq.mp he' with he'' | rfl
      · wram_simp
        exact hcells e' he''
      · wram_simp
        rw [cellVal, ite_eq_left hd]
  · wram_exec [he, r_pl, r_mb, r_dp, r_zp, r_one, hd]
    refine ⟨⟨fun q hq => ?_, fun a ha => ?_, fun e' he' => ?_⟩, by wram_simp⟩
    · obtain ⟨n₁, n₂, n₃, n₄⟩ := hregs' q hq
      wram_simp
      exact hregs q hq
    · wram_simp
      exact hmem a ha
    · rcases Nat.lt_succ_iff_lt_or_eq.mp he' with he'' | rfl
      · wram_simp
        exact hcells e' he''
      · wram_simp
        rw [cellVal, ite_eq_right hd]

/-- The registers written by `core`. -/
def coreRegs : List (Fin 24) := [res, t, rc, mb, frontier, ii, jj, cell, ix]

/-- **The matrix `diagConst k l c₁ c₀` on the word RAM.** For `k`, `l` in `pk`, `pl`, the rationals `c₁` at `dp` and
`c₀` at `zp` below the frontier `f`, and `1`, `2` in `one`, `two`, the program writes `diagConst k l c₁ c₀` (`MatAt`)
at `f`, whose entries point to the two rationals, leaves `f` in `res` and advances the frontier to `f + k l + 2`,
within `coreTime k l` instructions. Memory below `f` and the registers outside `coreRegs` are unchanged. -/
theorem core_exec {w : ℕ} (x : Data 24) {k l f D Z : ℕ} {c₀ c₁ : ℚ} (hf : x.regs frontier = f)
    (hk : x.regs pk = k) (hl : x.regs pl = l) (hone : x.regs one = 1) (htwo : x.regs two = 2)
    (hdp : x.regs dp = D) (hzp : x.regs zp = Z) (hD : RatAt w x.mem D c₁ f) (hZ : RatAt w x.mem Z c₀ f)
    (hfit : Fits w (f + (k * l + 2))) :
    ∃ y, ExecWithin w core x y (coreTime k l) ∧ y.regs res = f ∧
      MatAt w y.mem f (diagConst k l c₁ c₀) (y.regs frontier) ∧ y.regs frontier = f + (k * l + 2) ∧
      (∀ a < f, y.mem a = x.mem a) ∧ ∀ q : Fin 24, q ∉ coreRegs → y.regs q = x.regs q := by
  obtain ⟨RC, hRC⟩ : ∃ v, k * l = v := ⟨_, rfl⟩
  rw [hRC] at hfit ⊢
  have h1 : Fits w 1 := hfit.of_le (by omega)
  have hf₁ : Fits w (f + 1) := hfit.of_le (by omega)
  have hf₂ : Fits w RC := hfit.of_le (by omega)
  have hf₃ : Fits w (f + 2) := hfit.of_le (by omega)
  have hf₄ : Fits w (f + 2 + RC) := hfit.of_le (by omega)
  unfold core
  wram_exec [hf, hk, hl, hone, htwo, hRC]
  refine WP.name fun y₁ hy₁ => ?_
  have g₁ : ∀ q : Fin 24, q ∉ coreRegs → y₁.regs q = x.regs q := by
    intro q hq
    simp only [coreRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
    obtain ⟨n₁, n₂, n₃, n₄, n₅, -, -, -, n₉⟩ := hq
    subst hy₁; wram_simp
  have g₂ : y₁.regs pl = l := by rw [g₁ pl (by decide), hl]
  have g₃ : y₁.regs mb = f + 2 := by subst hy₁; wram_simp [hf]
  have g₄ : y₁.regs dp = D := by rw [g₁ dp (by decide), hdp]
  have g₅ : y₁.regs zp = Z := by rw [g₁ zp (by decide), hzp]
  have g₆ : y₁.regs one = 1 := by rw [g₁ one (by decide), hone]
  have g₇ : y₁.regs ix = 0 := by subst hy₁; wram_simp
  have g₈ : y₁.regs rc = RC := by subst hy₁; wram_simp [hk, hl, hRC]
  have g₉ : y₁.regs res = f := by subst hy₁; wram_simp [hf]
  have g₁₀ : y₁.regs frontier = f + 2 + RC := by subst hy₁; wram_simp [hf, hk, hl, hRC]
  have m₁ : y₁.mem f = k ∧ y₁.mem (f + 1) = l := by
    subst hy₁; constructor <;> wram_simp [hf, hk, hl]
  have m₂ : ∀ a < f, y₁.mem a = x.mem a := fun a ha => by subst hy₁; wram_simp
  have hRCl : RC ≤ RC * l := by
    rcases Nat.eq_zero_or_pos l with h0 | h0
    · rw [h0, Nat.mul_zero] at hRC; rw [← hRC]; omega
    · exact Nat.le_mul_of_pos_right RC h0
  obtain ⟨y, hrun, ⟨hregs, hmem, hcells⟩, -⟩ := ExecWithin.loop_count (index := ix) (limit := rc) (N := RC)
    (T := 7) (body := cellBody) (CellInv y₁ (f + 2) l D Z)
    (fun y' hy' => by rw [hy'.1 rc (by decide), g₈])
    (cellBody_exec y₁ g₂ g₃ g₄ g₅ g₆ hRCl (hfit.of_le (by omega))) (by omega)
    ⟨fun _ _ => rfl, fun _ _ => rfl, fun e' he' => by rw [g₇] at he'; omega⟩
  rw [g₇, Nat.sub_zero] at hrun
  refine WP.of_execWithin hrun ?_
  have r_fr : y.regs frontier = f + 2 + RC := by rw [hregs frontier (by decide), g₁₀]
  have hmy : ∀ a < f, y.mem a = x.mem a := fun a ha => by rw [hmem a (by omega), m₂ a ha]
  refine ⟨by unfold coreTime; rw [hRC]; omega, by rw [hregs res (by decide), g₉], ?_, by rw [r_fr]; omega,
    hmy, fun q hq => ?_⟩
  · rw [r_fr]
    refine ⟨by omega, by rw [hmem f (by omega), m₁.1], by rw [hmem (f + 1) (by omega), m₁.2], fun i j => ?_⟩
    have he' : (i : ℕ) * l + j < RC := hRC ▸ idx_lt i.2 j.2
    have hlpos : 0 < l := by have := j.2; omega
    have hdm : ((i : ℕ) * l + j) / l = i ∧ ((i : ℕ) * l + j) % l = j :=
      ⟨by rw [Nat.add_comm, Nat.add_mul_div_right _ _ hlpos, Nat.div_eq_of_lt j.2, Nat.zero_add],
        by rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.2]⟩
    have hc := hcells _ he'
    rw [show f + 2 + ((i : ℕ) * l + j) = f + 2 + (i * l + j) from rfl] at hc
    rw [hc, cellVal, hdm.1, hdm.2]
    by_cases hij : (i : ℕ) = j
    · rw [ite_eq_left hij, show diagConst k l c₁ c₀ i j = c₁ from ite_eq_left hij]
      exact (hD.mono_mem hmy).mono (by omega)
    · rw [ite_eq_right hij, show diagConst k l c₁ c₀ i j = c₀ from ite_eq_right hij]
      exact (hZ.mono_mem hmy).mono (by omega)
  · have hqc : q ∉ cellRegs := fun h => hq (by
      simp only [cellRegs, List.mem_cons, List.not_mem_nil, or_false] at h
      simp only [coreRegs, List.mem_cons, List.not_mem_nil, or_false]
      rcases h with h | h | h | h <;> simp [h])
    rw [hregs q hqc, g₁ q hq]

/-! #### The rationals `0` and `1` -/

/-- The registers written by `consts`. -/
def constsRegs : List (Fin 24) := [one, two, zero, zp, t, s, dp, frontier]

/-- **The rationals `0` and `1`** at `f` and `f + 6`, with the frontier at `f + 11`. -/
theorem consts_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 24) {f : ℕ} (hf : x.regs frontier = f)
    (hfit : Fits w (f + 11)) :
    ∃ y, ExecWithin w consts x y 30 ∧ y.regs one = 1 ∧ y.regs two = 2 ∧ y.regs zero = 0 ∧ y.regs zp = f ∧
      y.regs dp = f + 6 ∧ y.regs frontier = f + 11 ∧ RatAt w y.mem f 0 (f + 11) ∧
      RatAt w y.mem (f + 6) 1 (f + 11) ∧ (∀ a < f, y.mem a = x.mem a) ∧
      ∀ q : Fin 24, q ∉ constsRegs → y.regs q = x.regs q := by
  have h1 : Fits w 1 := fits_one (by omega)
  have h2 : Fits w 2 := (fits_self w).of_le hw
  have hfs : ∀ c ≤ 11, Fits w (f + c) := fun c hc => hfit.of_le (by omega)
  have hf₁ := hfs 1 (by omega)
  have hf₂ := hfs 2 (by omega)
  have hf₄ : Fits w (f + 2 + 2) := hfit.of_le (by omega)
  have hf₃ : Fits w (f + 2 + 1) := hfit.of_le (by omega)
  have hf₅ : Fits w (f + 2 + 1 + 1) := hfit.of_le (by omega)
  have hf₆ : Fits w (f + 2 + 1 + 1 + 1) := hfit.of_le (by omega)
  have hf₇ : Fits w (f + 2 + 1 + 1 + 1 + 1) := hfit.of_le (by omega)
  have hf₈ : Fits w (f + 2 + 1 + 1 + 1 + 1 + 2) := hfit.of_le (by omega)
  have hf₉ : Fits w (f + 2 + 1 + 1 + 1 + 1 + 2 + 1) := hfit.of_le (by omega)
  have hf₁₀ : Fits w (f + 2 + 1 + 1 + 1 + 1 + 1) := hfit.of_le (by omega)
  have hf₁₁ : Fits w (f + 2 + 1 + 1 + 1 + 1 + 2 + 1 + 1) := hfit.of_le (by omega)
  have hf₁₂ : Fits w (f + 2 + 1 + 1 + 1 + 1 + 2 + 1 + 1 + 1) := hfit.of_le (by omega)
  unfold consts
  wram_exec [hf]
  refine ⟨by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp, ?_, ?_,
    fun a ha => by wram_simp, fun q hq => ?_⟩
  · refine RatVec.ratAt_zero hw ?_ ?_ ?_ ?_ ?_ ?_ (by omega) <;> wram_simp
  · refine GramRealizeW.ratAt_one hw ?_ ?_ ?_ ?_ ?_ (by omega) <;> wram_simp
  · simp only [constsRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
    obtain ⟨n₁, n₂, n₃, n₄, n₅, n₆, n₇, n₈⟩ := hq
    wram_simp

/-! #### The zero and identity matrices -/

/-- **The zero matrix on the word RAM.** For `k`, `l` in `pk`, `pl` and the frontier `f`, the program writes the zero
matrix `0 : Matrix (Fin k) (Fin l) ℚ` (`MatAt`) and leaves its address in `res`, within `matTime k l` instructions and
`matAlloc k l` cells; all entries point to one rational `0`. Memory below `f`, `pk` and `pl` are unchanged. -/
theorem zeroExec {w : ℕ} (hw : 2 ≤ w) (x : Data 24) {k l f : ℕ} (hf : x.regs frontier = f)
    (hk : x.regs pk = k) (hl : x.regs pl = l) (hfit : Fits w (f + matAlloc k l)) :
    ∃ y, ExecWithin w zeroProgram x y (matTime k l) ∧
      MatAt w y.mem (y.regs res) (0 : Matrix (Fin k) (Fin l) ℚ) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + matAlloc k l ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs pk = k ∧ y.regs pl = l := by
  unfold matAlloc at hfit
  unfold zeroProgram
  refine WP.exists_execWithin (WP.seq ?_)
  wram_call (consts_exec hw x hf (hfit.of_le (by omega))) with y₁ ⟨c₁, c₂, -, c₄, -, c₆, hz, -, hm₁, hr₁⟩
  wram_exec [c₄]
  refine WP.name fun y₂ hy₂ => ?_
  have d₁ : ∀ q : Fin 24, q ≠ dp → y₂.regs q = y₁.regs q := fun q hq => by subst hy₂; wram_simp
  have d₂ : y₂.regs dp = f := by subst hy₂; wram_simp [c₄]
  have d₃ : y₂.mem = y₁.mem := by subst hy₂; rfl
  have hz₂ : RatAt w y₂.mem f 0 (f + 11) := by rw [d₃]; exact hz
  wram_call (core_exec y₂ (k := k) (l := l) (by rw [d₁ frontier (by decide), c₆])
    (by rw [d₁ pk (by decide), hr₁ pk (by decide), hk]) (by rw [d₁ pl (by decide), hr₁ pl (by decide), hl])
    (by rw [d₁ one (by decide), c₁]) (by rw [d₁ two (by decide), c₂]) d₂
    (by rw [d₁ zp (by decide), c₄]) hz₂ hz₂ (hfit.of_le (by omega))) with y ⟨k₁, k₂, k₃, k₄, k₅⟩
  rw [diagConst_zero] at k₂
  refine ⟨by unfold matTime coreTime; omega, by rw [k₁]; exact k₂, by omega, by unfold matAlloc; omega,
    fun a ha => by rw [k₄ a (by omega), d₃, hm₁ a ha], ?_, ?_⟩
  · rw [k₅ pk (by decide), d₁ pk (by decide), hr₁ pk (by decide), hk]
  · rw [k₅ pl (by decide), d₁ pl (by decide), hr₁ pl (by decide), hl]

/-- **The identity matrix on the word RAM.** For `n` in both `pk` and `pl` and the frontier `f`, the program writes
the identity matrix `1 : Matrix (Fin n) (Fin n) ℚ` (`MatAt`) and leaves its address in `res`, within `matTime n n`
instructions and `matAlloc n n` cells; all entries point to one rational `0` or one rational `1`. Memory below `f`,
`pk` and `pl` are unchanged. -/
theorem idExec {w : ℕ} (hw : 2 ≤ w) (x : Data 24) {n f : ℕ} (hf : x.regs frontier = f)
    (hk : x.regs pk = n) (hl : x.regs pl = n) (hfit : Fits w (f + matAlloc n n)) :
    ∃ y, ExecWithin w idProgram x y (matTime n n) ∧
      MatAt w y.mem (y.regs res) (1 : Matrix (Fin n) (Fin n) ℚ) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + matAlloc n n ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs pk = n ∧ y.regs pl = n := by
  unfold matAlloc at hfit
  unfold idProgram
  refine WP.exists_execWithin (WP.seq ?_)
  wram_call (consts_exec hw x hf (hfit.of_le (by omega))) with y₁ ⟨c₁, c₂, -, c₄, c₅, c₆, hz, ho, hm₁, hr₁⟩
  wram_call (core_exec y₁ (k := n) (l := n) c₆ (by rw [hr₁ pk (by decide), hk])
    (by rw [hr₁ pl (by decide), hl]) c₁ c₂ c₅ c₄ ho hz (hfit.of_le (by omega))) with y ⟨k₁, k₂, k₃, k₄, k₅⟩
  rw [diagConst_one] at k₂
  refine ⟨by unfold matTime coreTime; omega, by rw [k₁]; exact k₂, by omega, by unfold matAlloc; omega,
    fun a ha => by rw [k₄ a (by omega), hm₁ a ha], ?_, ?_⟩
  · rw [k₅ pk (by decide), hr₁ pk (by decide), hk]
  · rw [k₅ pl (by decide), hr₁ pl (by decide), hl]

/-! #### The zero family -/

/-- The invariant of the loop of family pointer cells after `j` rounds, from the data `y₀` at its start. -/
def FamInv (y₀ : Data 24) (d Z : ℕ) (j : ℕ) (y : Data 24) : Prop :=
  (∀ q : Fin 24, q ≠ s → q ≠ gi → y.regs q = y₀.regs q) ∧ (∀ i < j, y.mem (d + i) = Z) ∧
    ∀ a, ¬(d ≤ a ∧ a < d + j) → y.mem a = y₀.mem a

/-- One family pointer cell. -/
theorem famBody_exec {w : ℕ} (y₀ : Data 24) {d Z p : ℕ} (hfb : y₀.regs fb = d) (hres : y₀.regs res = Z)
    (hone : y₀.regs one = 1) (hfit : Fits w (d + p)) (y : Data 24) (hy : FamInv y₀ d Z (y.regs gi) y)
    (hlt : y.regs gi < p) :
    ∃ z, ExecWithin w famBody y z 3 ∧ FamInv y₀ d Z (y.regs gi + 1) z ∧ z.regs gi = y.regs gi + 1 := by
  obtain ⟨j, hj⟩ : ∃ j, y.regs gi = j := ⟨_, rfl⟩
  rw [hj] at hy hlt ⊢
  obtain ⟨hregs, hpre, hrest⟩ := hy
  have r_fb : y.regs fb = d := by rw [hregs fb (by decide) (by decide), hfb]
  have r_res : y.regs res = Z := by rw [hregs res (by decide) (by decide), hres]
  have r_one : y.regs one = 1 := by rw [hregs one (by decide) (by decide), hone]
  have hf₁ : Fits w (d + j) := hfit.of_le (by omega)
  have hf₂ : Fits w (j + 1) := hfit.of_le (by omega)
  obtain ⟨hc', hr'⟩ := prefix_write_step (e := fun _ => Z) hpre hrest rfl
  unfold famBody
  wram_exec [r_fb, hj, r_res, r_one]
  refine ⟨⟨fun q h₁ h₂ => ?_, hc', hr'⟩, by wram_simp⟩
  wram_simp
  exact hregs q h₁ h₂

/-- **The zero family on the word RAM.** For `d` in `pk`, `p` in `np` and the frontier `f`, the program writes the
family `fun _ : Fin p => (0 : Matrix (Fin d) (Fin d) ℚ)` (`RatFamAt`), whose `p` pointers share one zero matrix, and
leaves its address in `res`, within `famTime p d` instructions and `famAlloc p d` cells. Memory below `f`, `pk` and
`np` are unchanged. -/
theorem famExec {w : ℕ} (hw : 2 ≤ w) (x : Data 24) {p d f : ℕ} (hf : x.regs frontier = f)
    (hk : x.regs pk = d) (hp : x.regs np = p) (hfit : Fits w (f + famAlloc p d)) :
    ∃ y, ExecWithin w famProgram x y (famTime p d) ∧
      RatFamAt w y.mem (y.regs res) (fun _ : Fin p => (0 : Matrix (Fin d) (Fin d) ℚ)) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + famAlloc p d ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs pk = d ∧ y.regs np = p := by
  obtain ⟨dd, hdd⟩ : ∃ v, d * d = v := ⟨_, rfl⟩
  have hal : famAlloc p d = dd + p + 16 := by rw [famAlloc, hdd]
  rw [hal] at hfit
  unfold famProgram
  refine WP.exists_execWithin (WP.seq ?_)
  wram_call (consts_exec hw x hf (hfit.of_le (by omega))) with y₁ ⟨c₁, c₂, -, c₄, -, c₆, hz, -, hm₁, hr₁⟩
  wram_exec [c₄, hr₁ pk (by decide), hk]
  refine WP.name fun y₂ hy₂ => ?_
  have d₁ : ∀ q : Fin 24, q ≠ dp → q ≠ pl → y₂.regs q = y₁.regs q := fun q h₁ h₂ => by subst hy₂; wram_simp
  have d₂ : y₂.regs dp = f := by subst hy₂; wram_simp [c₄]
  have d₂' : y₂.regs pl = d := by subst hy₂; wram_simp [hr₁ pk (by decide), hk]
  have d₃ : y₂.mem = y₁.mem := by subst hy₂; rfl
  have hz₂ : RatAt w y₂.mem f 0 (f + 11) := by rw [d₃]; exact hz
  have hk₂ : y₂.regs pk = d := by rw [d₁ pk (by decide) (by decide), hr₁ pk (by decide), hk]
  have hp₂ : y₂.regs np = p := by rw [d₁ np (by decide) (by decide), hr₁ np (by decide), hp]
  wram_call (core_exec y₂ (k := d) (l := d) (by rw [d₁ frontier (by decide) (by decide), c₆]) hk₂ d₂'
    (by rw [d₁ one (by decide) (by decide), c₁]) (by rw [d₁ two (by decide) (by decide), c₂]) d₂
    (by rw [d₁ zp (by decide) (by decide), c₄]) hz₂ hz₂ (by rw [hdd]; exact hfit.of_le (by omega)))
    with y₃ ⟨k₁, k₂, k₃, k₄, k₅⟩
  rw [diagConst_zero] at k₂
  rw [hdd] at k₃
  have q₁ : y₃.regs np = p := by rw [k₅ np (by decide), hp₂]
  have q₂ : y₃.regs pk = d := by rw [k₅ pk (by decide), hk₂]
  have q₃ : y₃.regs one = 1 := by rw [k₅ one (by decide), d₁ one (by decide) (by decide), c₁]
  have hF₃ : Fits w (f + 11 + (dd + 2) + 1) := hfit.of_le (by omega)
  have hF₄ : Fits w (f + 11 + (dd + 2) + 1 + 1) := hfit.of_le (by omega)
  have hF₅ : Fits w (f + 11 + (dd + 2) + 1 + 1 + 1) := hfit.of_le (by omega)
  have hF₆ : Fits w (f + 11 + (dd + 2) + 1 + 1 + 1 + p) := hfit.of_le (by omega)
  wram_exec [k₃, q₁, q₂, q₃]
  refine WP.name fun y₄ hy₄ => ?_
  obtain ⟨F₁, hF₁⟩ : ∃ v, f + 11 + (dd + 2) = v := ⟨_, rfl⟩
  have e₁ : y₄.regs fb = F₁ + 3 := by subst hy₄; wram_simp [k₃]; omega
  have e₂ : y₄.regs res = f + 11 := by subst hy₄; wram_simp [k₁]
  have e₃ : y₄.regs one = 1 := by subst hy₄; wram_simp [q₃]
  have e₄ : y₄.regs gi = 0 := by subst hy₄; wram_simp
  have e₅ : y₄.regs np = p := by subst hy₄; wram_simp [q₁]
  have e₆ : y₄.regs fam = F₁ := by subst hy₄; wram_simp [k₃]; omega
  have e₇ : y₄.regs frontier = F₁ + 3 + p := by subst hy₄; wram_simp [k₃, q₁]; omega
  have e₈ : y₄.regs pk = d := by subst hy₄; wram_simp [q₂]
  have m₁ : y₄.mem F₁ = p ∧ y₄.mem (F₁ + 1) = d ∧ y₄.mem (F₁ + 2) = d := by
    subst hy₄; rw [← hF₁]; refine ⟨?_, ?_, ?_⟩ <;> wram_simp [k₃, q₁, q₂]
  have m₂ : ∀ a < F₁, y₄.mem a = y₃.mem a := fun a ha => by subst hy₄; rw [← hF₁] at ha; wram_simp [k₃]
  obtain ⟨y, hrun, ⟨hregs, hpre, hrest⟩, -⟩ := ExecWithin.loop_count (index := gi) (limit := np) (N := p)
    (T := 3) (body := famBody) (FamInv y₄ (F₁ + 3) (f + 11))
    (fun y' hy' => by rw [hy'.1 np (by decide) (by decide), e₅])
    (famBody_exec y₄ e₁ e₂ e₃ (hfit.of_le (by omega))) (by omega)
    ⟨fun _ _ _ => rfl, fun i hi => by rw [e₄] at hi; omega, fun a _ => rfl⟩
  rw [e₄, Nat.sub_zero] at hrun
  refine WP.of_execWithin hrun ?_
  have r₁ : y.regs fam = F₁ := by rw [hregs fam (by decide) (by decide), e₆]
  wram_exec [r₁]
  have r_fr : y.regs frontier = F₁ + 3 + p := by rw [hregs frontier (by decide) (by decide), e₇]
  have hmy : ∀ a < F₁, y.mem a = y₃.mem a := fun a ha => by rw [hrest a (by omega), m₂ a ha]
  refine ⟨by unfold famTime coreTime; rw [hdd]; omega, ?_, by wram_simp [r_fr]; omega,
    by wram_simp [r_fr]; unfold famAlloc; rw [hdd]; omega,
    fun a ha => by wram_simp; rw [hmy a (by omega), k₄ a (by omega), d₃, hm₁ a ha],
    by wram_simp; rw [hregs pk (by decide) (by decide), e₈],
    by wram_simp; rw [hregs np (by decide) (by decide), e₅]⟩
  wram_simp [r_fr]
  refine ⟨by omega, by rw [hrest _ (by omega), m₁.1], by rw [hrest _ (by omega), m₁.2.1],
    by rw [hrest _ (by omega), m₁.2.2], fun g => ?_⟩
  have e9 : F₁ + 3 + (g : ℕ) = F₁ + 3 + g := rfl
  rw [e9, hpre g g.2]
  exact RatVec.matAt_mono (k₂.mono_mem fun a ha => hmy a (by omega)) (by omega)

/-! #### Closed forms and renamed registers -/

/-- `coreTime` is monotone. -/
theorem coreTime_mono {k k' l l' : ℕ} (hk : k ≤ k') (hl : l ≤ l') : coreTime k l ≤ coreTime k' l' := by
  unfold coreTime
  have := Nat.mul_le_mul hk hl
  omega

/-- **Closed form** of `matTime`. -/
theorem matTime_le (k l : ℕ) : matTime k l ≤ 45 * ((k + 1) * (l + 1)) := by
  unfold matTime
  have : k * l + 1 ≤ (k + 1) * (l + 1) := by nlinarith
  omega

/-- **Closed form** of `matAlloc`. -/
theorem matAlloc_le (k l : ℕ) : matAlloc k l ≤ 13 * ((k + 1) * (l + 1)) := by
  unfold matAlloc
  have : k * l + 1 ≤ (k + 1) * (l + 1) := by nlinarith
  omega

/-- **Closed form** of `famTime`. -/
theorem famTime_le (p d : ℕ) : famTime p d ≤ 60 * ((p + 1) * (d + 1) ^ 2) := by
  unfold famTime
  have h1 : d * d + 1 ≤ (d + 1) ^ 2 := by nlinarith
  have h2 : (d + 1) ^ 2 ≤ (p + 1) * (d + 1) ^ 2 := Nat.le_mul_of_pos_left _ (by omega)
  have h3 : p + 1 ≤ (p + 1) * (d + 1) ^ 2 := Nat.le_mul_of_pos_right _ (by positivity)
  omega

/-- **Closed form** of `famAlloc`. -/
theorem famAlloc_le (p d : ℕ) : famAlloc p d ≤ 16 * ((p + 1) * (d + 1) ^ 2) := by
  unfold famAlloc
  have h1 : d * d + 1 ≤ (d + 1) ^ 2 := by nlinarith
  have h2 : (d + 1) ^ 2 ≤ (p + 1) * (d + 1) ^ 2 := Nat.le_mul_of_pos_left _ (by omega)
  have h3 : p + 1 ≤ (p + 1) * (d + 1) ^ 2 := Nat.le_mul_of_pos_right _ (by positivity)
  omega

/-- `ConstMatW.core_exec` on renamed registers. -/
theorem core_exec_rename {r w : ℕ} (g : Fin 24 → Fin r) (hg : g.Injective) (x : Data r) {k l f D Z : ℕ}
    {c₀ c₁ : ℚ} (hf : x.regs (g frontier) = f) (hk : x.regs (g pk) = k) (hl : x.regs (g pl) = l)
    (hone : x.regs (g one) = 1) (htwo : x.regs (g two) = 2) (hdp : x.regs (g dp) = D) (hzp : x.regs (g zp) = Z)
    (hD : RatAt w x.mem D c₁ f) (hZ : RatAt w x.mem Z c₀ f) (hfit : Fits w (f + (k * l + 2))) :
    ∃ y, ExecWithin w (core.rename g) x y (coreTime k l) ∧ y.regs (g res) = f ∧
      MatAt w y.mem f (diagConst k l c₁ c₀) (y.regs (g frontier)) ∧ y.regs (g frontier) = f + (k * l + 2) ∧
      (∀ a < f, y.mem a = x.mem a) ∧ (∀ q : Fin 24, q ∉ coreRegs → y.regs (g q) = x.regs (g q)) ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅⟩, hframe⟩ :=
    ExecWithin.rename_post hg (core_exec (x.comap g) hf hk hl hone htwo hdp hzp hD hZ hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, hframe⟩

/-- `ConstMatW.zeroExec` on renamed registers. -/
theorem zeroExec_rename {r w : ℕ} (g : Fin 24 → Fin r) (hg : g.Injective) (hw : 2 ≤ w) (x : Data r)
    {k l f : ℕ} (hf : x.regs (g frontier) = f) (hk : x.regs (g pk) = k) (hl : x.regs (g pl) = l)
    (hfit : Fits w (f + matAlloc k l)) :
    ∃ y, ExecWithin w (zeroProgram.rename g) x y (matTime k l) ∧
      MatAt w y.mem (y.regs (g res)) (0 : Matrix (Fin k) (Fin l) ℚ) (y.regs (g frontier)) ∧
      f ≤ y.regs (g frontier) ∧ y.regs (g frontier) ≤ f + matAlloc k l ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs (g pk) = k ∧ y.regs (g pl) = l ∧ ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩, hframe⟩ :=
    ExecWithin.rename_post hg (zeroExec hw (x.comap g) hf hk hl hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, hframe⟩

/-- `ConstMatW.idExec` on renamed registers. -/
theorem idExec_rename {r w : ℕ} (g : Fin 24 → Fin r) (hg : g.Injective) (hw : 2 ≤ w) (x : Data r)
    {n f : ℕ} (hf : x.regs (g frontier) = f) (hk : x.regs (g pk) = n) (hl : x.regs (g pl) = n)
    (hfit : Fits w (f + matAlloc n n)) :
    ∃ y, ExecWithin w (idProgram.rename g) x y (matTime n n) ∧
      MatAt w y.mem (y.regs (g res)) (1 : Matrix (Fin n) (Fin n) ℚ) (y.regs (g frontier)) ∧
      f ≤ y.regs (g frontier) ∧ y.regs (g frontier) ≤ f + matAlloc n n ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs (g pk) = n ∧ y.regs (g pl) = n ∧ ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩, hframe⟩ :=
    ExecWithin.rename_post hg (idExec hw (x.comap g) hf hk hl hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, hframe⟩

/-- `ConstMatW.famExec` on renamed registers. -/
theorem famExec_rename {r w : ℕ} (g : Fin 24 → Fin r) (hg : g.Injective) (hw : 2 ≤ w) (x : Data r)
    {p d f : ℕ} (hf : x.regs (g frontier) = f) (hk : x.regs (g pk) = d) (hp : x.regs (g np) = p)
    (hfit : Fits w (f + famAlloc p d)) :
    ∃ y, ExecWithin w (famProgram.rename g) x y (famTime p d) ∧
      RatFamAt w y.mem (y.regs (g res)) (fun _ : Fin p => (0 : Matrix (Fin d) (Fin d) ℚ)) (y.regs (g frontier)) ∧
      f ≤ y.regs (g frontier) ∧ y.regs (g frontier) ≤ f + famAlloc p d ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs (g pk) = d ∧ y.regs (g np) = p ∧ ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩, hframe⟩ :=
    ExecWithin.rename_post hg (famExec hw (x.comap g) hf hk hp hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, hframe⟩

end ConstMatW

end ShortestVectorLIP.WordRAM.IqsW
