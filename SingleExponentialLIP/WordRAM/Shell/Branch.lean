import SingleExponentialLIP.Algorithm.BranchF
import SingleExponentialLIP.WordRAM.Shell.ShellData
import SingleExponentialLIP.WordRAM.Shell.Dichotomy

/-!
# Steps 1–2 of `Shell_D` on the word RAM: the stars, Lemma 7 on the stars, and the branch

Word-RAM refinements of the Level-F branch selection of `Algorithm/BranchF.lean` (Steps 1–2 of the
finite comparison `Shell_D(X, X')`, §3.3 of *Lattice Isomorphism in Single-Exponential Time via the
Geometry of Shortest Vectors*, with Lemma 7 (*Subspace dichotomy*) for the cut). Every program
computes exactly the Level-F function (same values, same list orders). The cited algorithm of
[FSG23] is a hypothesis: a `ShrunkSubspaceCode O` (`WordRAM/OracleContracts.lean`), run through
`DichotomyW` (`WordRAM/Shell/Dichotomy.lean`) renamed into a register bank. No numbered statement of
the paper is proved here, and no Level-F function had to be changed.

## Programs

* `StarListsW` (120 registers; `starListsF G X rho2 s`): the quota (`ShellQuotaW`); for every point
  its neighbor count (`NeighborCountW`) and, for an eligible pivot, its star (`StarW`) in a block of
  `|X| + 3` cells from the frontier; then the array of the list (`VecListListAt`) after the stars.
* `CutCoreW` (`16 + (186 + C.r)` registers): `basisF (dichotomyF O BV (starListsF G X rho2 s))` from
  the point list, its correlation table, a threshold `s` and a list `BV`: `StarListsW`, `DichotomyW`
  (Lemma 7, calling the cited program), and `DichotomyW.Block.front` (Bareiss elimination and the
  pivot rows, that is `basisF`) on the one-element list of lists `[L]` written at the frontier after
  the cited call.
* `StarCutW` (`16 + (16 + (186 + C.r))` registers; `starCutF O H G X rho2`): `CorrTableW`,
  `ThresholdW` and `CutCoreW`, for the basis `BV = spanBasis H X` given as input (any Hermite oracle
  `H`; with `H = (SquareHNFOracle.toHNFOracle O').toHermiteOracle` it is computed by `SpanBasisW`).
* `SelectBranchW` (16 registers; `selectBranchF d W W'`): the tag from the lengths (`tagCode`,
  `tagOf_selectBranchF`; `d < 3 e` is tested as `⌊d / 3⌋ < e`), and the record (`writeCode`).
* `GateW` (12 registers): the window test `window |X| < largeShellCutoff D` of Step 1 (halving and
  doubling loops as in `ShellQuotaW`; `clogLoop_exec` for `⌈log₂ 2D⌉`; the cube compared through
  two divisions, `lt_cube_iff_div_div_lt`, so that no product can overflow).
* `BranchW` (`32 + (16 + (186 + C.r))` registers; `branchF O H D G G' X X' rho2 rho2'`): the tests
  of Step 1 in the order of Level F (cardinalities, `|X| ≤ 1`, the dimensions read from the given
  bases `spanBasis H X`, `spanBasis H X'`, the squared radii by `RatCmp`, the window by `GateW`),
  then `mid` (the correlation tables and thresholds of both sides and their comparison by `RatCmp`)
  and `tail` (`CutCoreW` on both sides and `SelectBranchW`). Each outcome writes one record.

## The branch in memory

`BranchAt w m p b f`: three cells at `p`, the tag `tagOf b` (`0` reject, `1` trivial, `2` gramGraph,
`3` cut3, `4` cut4, `5` stars) and two pointer cells, which for `cut3 W W'` and `cut4 W W'` point to
the cut bases `W` and `W'` (`VecListAt`; `CutsAt`); frames `BranchAt.mono_mem`, `BranchAt.mono`,
constructor `branchAt_of_cells`.

## Conventions, and the hazard of shared cited outputs

The allocation discipline of `docs/BIGNUM_BRIEF.md`: nothing below the initial frontier `f` is
written and memory below `f` is unchanged; the input registers are preserved (for `BranchW`, all
registers below `11`). As for `DichotomyW`, results are not moved down to `f`: the cut bases and the
branch record lie in `[f, frontier)`, at the address in `res`. Cited outputs may share any cell
below the call's frontier, including reserved cells (HAZARD, 2026-11-24). Here every write after a
cited call is at or above the current frontier (the list `[L]` and all of `front` in `CutCoreW`, the
second side and the selection in `BranchW`, the branch record), so the output arrays are allocated
after the cited calls; `StarListsW` (no cited call) writes its array after the stars. Every program
has `exec` and `exec_rename`.

## Costs

Write `A = |X|`, `d = |BV|`, `s = |starListsF …|` (at most `A`), `β` for a bound on `ratBits` of the
entries of `G`, `X`, `ρ²` and `BV`, `ℓ` for a bound on `ratDigits` of those of `G`, `X`, `ρ²`,
`L = corrDigits n ℓ`, and `c = O.c` for the constant of the denominator bound of [FSG23].
* `StarListsW.time n A ℓ L = A (NeighborCountW.time n A ℓ L + StarW.time n A ℓ L + 22) + 7 A +
  ShellQuotaW.time A + 30`, `StarListsW.alloc A ℓ L = A (A + 3) + A + 1 + StarW.alloc A ℓ L`;
* `CutCoreW.time c n A d s β ℓ L = StarListsW.time n A ℓ L + DichotomyW.time c n d s (A + 1) β +
  frontTime n (noutBound n d s) (cutBits c n d s β) + 40`, `cutBits c n d s β =
  4 (projBits c n d s β + β) n + 3` (`ratBits_dichotomyF_le`); `CutCoreW.exec` runs within
  `citedPolyBound C.c (intMatFamilySize (dichotomyMatrices BV Us)) + CutCoreW.time …`, the cited
  bound at the actual call argument plus the fixed part;
* `StarCutW.time c n A d s β ℓ = CorrTableW.time n A β ℓ + ThresholdW.time n A ℓ L +
  CutCoreW.time c n A d s β ℓ L + 30`, plus the cited bound;
* `SelectBranchW.time = 39`, `GateW.time A D = 4 log₂ A + 8 log₂ log₂ A + 4 ⌈log₂ 2D⌉ + 40`;
* `BranchW.time c n n' A d s s' β ℓ D = RatCmp.time (2 ℓ) + GateW.time A D + midTime … + 60`
  (`midTime`: two correlation tables and thresholds, `RatCmp`, and `tailTime`: two `CutCoreW` and
  `SelectBranchW`), plus the two cited bounds `T₁ + T₂` of [FSG23] at the actual integer matrices
  of Lemma 7 on the stars of `X` and of `X'`.

The fixed parts are monotone in `d` and `s` (`dichotomyW_time_mono`, `frontTime_mono`,
`cutCoreW_time_mono`, and the `alloc` versions), and `d ≤ n` (`length_spanBasis_le`), `s ≤ A`
(`length_starListsF_le'`): `StarCutW.time_le`, `StarCutW.alloc_le`, `BranchW.time_le`,
`BranchW.alloc_le` bound them by their values at `d = n`, `s = A`, `s' = A'`, explicit
polynomials in `A`, `A'`, `n`, `n'`, `β`, `ℓ`, `log₂ D` and `c` (the size parameters `coordBits`,
`elimBits`, `projBits` inside are polynomial by `DichotomyW.coordBits_le`,
`DichotomyW.elimBits_le`). The word size enters only through `2 ≤ w` and the `Fits` hypotheses
on the largest address (and `4 D + 8` for `GateW`).

## Main results

* `StarListsW.exec`, `CutCoreW.exec`, `StarCutW.exec`, `SelectBranchW.exec`, `GateW.exec`,
  `BranchW.exec`, each with `exec_rename`; the parts `BranchW.writeTag_exec`, `BranchW.tail_exec`,
  `BranchW.mid_exec`, `SelectBranchW.tagCode_exec`, `SelectBranchW.writeCode_exec`.
* Level F: `mem_of_mem_starListsF`, `length_le_of_mem_starListsF`, `length_starListsF_le'`,
  `length_dichotomyF_le`, `tagOf_selectBranchF`, `eq_of_selectBranchF_eq_cut`,
  `length_spanBasis_le`.
-/

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword Cslib.LinearAlgebra
open scoped Matrix

namespace ShellBranchW

open ShellW RatVec

/-! ### The stars of the eligible pivots (`starListsF`) -/

namespace StarListsW

/-- The length of `ShellQuotaW` (bank register `ShellQuotaW.len`). -/
abbrev qLen : Fin 120 := 0
/-- The result of `ShellQuotaW` (bank register `ShellQuotaW.res`). -/
abbrev qRes : Fin 120 := 1
/-- The point list of the filters (bank register `FilterW.pv`). -/
abbrev nPv : Fin 120 := 87
/-- The correlation table of the filters (bank register `FilterW.pt`). -/
abbrev nPt : Fin 120 := 88
/-- The comparand of the filters (bank register `FilterW.pa`). -/
abbrev nPa : Fin 120 := 89
/-- The pivot index of the filters (bank register `FilterW.piv`). -/
abbrev nPiv : Fin 120 := 90
/-- The radix of the filters (bank register `FilterW.beta`). -/
abbrev nBeta : Fin 120 := 92
/-- The frontier of the filters (bank register `FilterW.frontier`). -/
abbrev nFrontier : Fin 120 := 93
/-- The count of `NeighborCountW` (bank register `FilterW.cnt`). -/
abbrev nCnt : Fin 120 := 99
/-- Address of the point list `X` (preserved). -/
abbrev pv : Fin 120 := 104
/-- Address of the correlation table of `X` (preserved). -/
abbrev pt : Fin 120 := 105
/-- Address of the threshold `s` (preserved). -/
abbrev ps : Fin 120 := 106
/-- The radix (preserved). -/
abbrev beta : Fin 120 := 107
/-- The frontier. -/
abbrev frontier : Fin 120 := 108
/-- The result: the address of the list of stars. -/
abbrev res : Fin 120 := 109
/-- Constant one. -/
abbrev one : Fin 120 := 110
/-- The initial frontier `f`, where the first star is written. -/
abbrev base : Fin 120 := 111
/-- The number `A` of points. -/
abbrev dim : Fin 120 := 112
/-- The loop index. -/
abbrev idx : Fin 120 := 113
/-- The number of stars written so far. -/
abbrev cnt : Fin 120 := 114
/-- The neighbor quota `B = shellQuotaF X`. -/
abbrev quota : Fin 120 := 115
/-- The size `A + 3` of the block of a star. -/
abbrev stride : Fin 120 := 116
/-- The address of the next star, in the second loop. -/
abbrev q : Fin 120 := 117
/-- Scratch. -/
abbrev t : Fin 120 := 118
/-- Scratch. -/
abbrev s : Fin 120 := 119

/-- One round of the first loop, for the point `X[j]`: its neighbor count (`NeighborCountW`), and,
if it reaches the quota, its star (`StarW`) at the frontier. -/
def body : Code .standard 120 := ram[
  nPv ← pv; nPt ← pt; nPa ← ps; nPiv ← idx; nBeta ← beta; nFrontier ← frontier;
  ⟪NeighborCountW.program.rename (natBank (by norm_num))⟫;
  t ← nCnt;
  if t < quota then [ t ← t ] else [
    nPv ← pv; nPt ← pt; nPa ← ps; nPiv ← idx; nBeta ← beta; nFrontier ← frontier;
    ⟪StarW.program.rename (natBank (by norm_num))⟫;
    frontier ← nFrontier; cnt ← cnt + one ];
  idx ← idx + one ]

/-- One round of the second loop: the pointer to the star of index `i`. -/
def body2 : Code .standard 120 := ram[
  t ← res + one; t ← t + idx; *t ← q; q ← q + stride; idx ← idx + one ]

/-- **The stars of the eligible pivots**: the quota (`ShellQuotaW`); the stars of the eligible
points in blocks of `A + 3` cells from the frontier `f` (first loop); then the array of the list of
stars (`VecListListAt`) after them (second loop). -/
def program : Code .standard 120 := ram[
  one ← #1; dim ← *pv; base ← frontier;
  qLen ← dim;
  ⟪ShellQuotaW.program.rename (natBank (by norm_num))⟫;
  quota ← qRes; cnt ← #0; idx ← #0;
  while idx < dim do [ ⟪body⟫ ];
  res ← frontier; *res ← cnt;
  t ← #3; stride ← dim + t; q ← base; idx ← #0;
  while idx < cnt do [ ⟪body2⟫ ];
  t ← cnt + one; frontier ← res + t ]

/-- The instruction bound of one round of the first loop. -/
def bodyTime (n k ℓ L : ℕ) : ℕ := NeighborCountW.time n k ℓ L + StarW.time n k ℓ L + 20

/-- The instruction bound, for dimension `n`, `k` points, entries of at most `ℓ` digits and
correlations and threshold of at most `L` digits. -/
def time (n k ℓ L : ℕ) : ℕ := k * (bodyTime n k ℓ L + 2) + 7 * k + ShellQuotaW.time k + 30

/-- The cells used at the frontier: at most `k` stars of `k + 3` cells, the array of the list, and
the scratch of a star. -/
def alloc (k ℓ L : ℕ) : ℕ := k * (k + 3) + k + 1 + StarW.alloc k ℓ L

/-- The eligible points among the first `j` points. -/
abbrev pivs {n : ℕ} (G : Matrix (Fin n) (Fin n) ℚ) (X : List (Algorithm.Vec n)) (rho2 s' : ℚ)
    (j : ℕ) : List (Algorithm.Vec n) :=
  (X.take j).filter (EligibleW.elig G X rho2 s')

/-- The invariant of the first loop after `j` rounds: the stars of the eligible points among the
first `j` points, in blocks of `A + 3` cells from `f`. -/
def Inv (w : ℕ) (x : Data 120) {n : ℕ} (G : Matrix (Fin n) (Fin n) ℚ)
    (X : List (Algorithm.Vec n)) (rho2 s' : ℚ) (f pV pT j : ℕ) (y : Data 120) : Prop :=
  y.regs pv = pV ∧ y.regs pt = pT ∧ y.regs ps = x.regs ps ∧ y.regs beta = radix w ∧
    y.regs base = f ∧ y.regs one = 1 ∧ y.regs dim = X.length ∧
    y.regs quota = Algorithm.shellQuotaF X ∧ y.regs cnt = (pivs G X rho2 s' j).length ∧
    y.regs frontier = f + (pivs G X rho2 s' j).length * (X.length + 3) ∧
    (∀ c (hc : c < (pivs G X rho2 s' j).length),
      VecListAt w y.mem (f + c * (X.length + 3))
        (Algorithm.starF G X rho2 s' (pivs G X rho2 s' j)[c]).get (y.regs frontier)) ∧
    (∀ a < f, y.mem a = x.mem a)

/-- A round that writes no star preserves the invariant. -/
theorem inv_skip {w : ℕ} {x : Data 120} {n : ℕ} {G : Matrix (Fin n) (Fin n) ℚ}
    {X : List (Algorithm.Vec n)} {rho2 s' : ℚ} {f pV pT j : ℕ}
    (hj : j < X.length) {y y' : Data 120} (hy : Inv w x G X rho2 s' f pV pT j y)
    (hkeep : EligibleW.elig G X rho2 s' X[j] = false)
    (hregs : ∀ r : Fin 120, 104 ≤ r.val → r ≠ t → r ≠ idx → y'.regs r = y.regs r)
    (hmem : ∀ a < y.regs frontier, y'.mem a = y.mem a) :
    Inv w x G X rho2 s' f pV pT (j + 1) y' := by
  obtain ⟨g_pv, g_pt, g_ps, g_beta, g_base, g_one, g_dim, g_q, g_cnt, g_fr, g_stars,
    g_mem⟩ := hy
  have hL : pivs G X rho2 s' (j + 1) = pivs G X rho2 s' j := by
    rw [pivs, filter_take_succ _ X hj, hkeep]
    simp
  have e_fr : y'.regs frontier = y.regs frontier := hregs frontier (by decide) (by decide)
    (by decide)
  have hfF : f ≤ y.regs frontier := by rw [g_fr]; omega
  rw [Inv, hL]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun c hc => ?_, fun a ha => ?_⟩
  · rw [hregs pv (by decide) (by decide) (by decide), g_pv]
  · rw [hregs pt (by decide) (by decide) (by decide), g_pt]
  · rw [hregs ps (by decide) (by decide) (by decide), g_ps]
  · rw [hregs beta (by decide) (by decide) (by decide), g_beta]
  · rw [hregs base (by decide) (by decide) (by decide), g_base]
  · rw [hregs one (by decide) (by decide) (by decide), g_one]
  · rw [hregs dim (by decide) (by decide) (by decide), g_dim]
  · rw [hregs quota (by decide) (by decide) (by decide), g_q]
  · rw [hregs cnt (by decide) (by decide) (by decide), g_cnt]
  · rw [e_fr, g_fr]
  · rw [e_fr]
    exact (g_stars c hc).mono_mem hmem
  · rw [hmem a (by omega), g_mem a ha]

/-- A round that writes the star of `X[j]` at the frontier preserves the invariant. -/
theorem inv_keep {w : ℕ} {x : Data 120} {n : ℕ} {G : Matrix (Fin n) (Fin n) ℚ}
    {X : List (Algorithm.Vec n)} {rho2 s' : ℚ} {f pV pT j : ℕ}
    (hj : j < X.length) {y y' : Data 120} (hy : Inv w x G X rho2 s' f pV pT j y)
    (hkeep : EligibleW.elig G X rho2 s' X[j] = true)
    (hregs : ∀ r : Fin 120, 104 ≤ r.val → r ≠ t → r ≠ idx → r ≠ cnt → r ≠ frontier →
      y'.regs r = y.regs r)
    (hcnt : y'.regs cnt = y.regs cnt + 1)
    (hfr : y'.regs frontier = y.regs frontier + (X.length + 3))
    (hmem : ∀ a < y.regs frontier, y'.mem a = y.mem a)
    (hstar : VecListAt w y'.mem (y.regs frontier) (Algorithm.starF G X rho2 s' X[j]).get
      (y.regs frontier + (X.length + 3))) :
    Inv w x G X rho2 s' f pV pT (j + 1) y' := by
  obtain ⟨g_pv, g_pt, g_ps, g_beta, g_base, g_one, g_dim, g_q, g_cnt, g_fr, g_stars,
    g_mem⟩ := hy
  have hL : pivs G X rho2 s' (j + 1) = pivs G X rho2 s' j ++ [X[j]] := by
    rw [pivs, filter_take_succ _ X hj, hkeep]
    simp
  have hfF : f ≤ y.regs frontier := by rw [g_fr]; omega
  have hsucc : ((pivs G X rho2 s' j).length + 1) * (X.length + 3) =
      (pivs G X rho2 s' j).length * (X.length + 3) + (X.length + 3) := Nat.succ_mul _ _
  rw [Inv, hL]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun c hc => ?_, fun a ha => ?_⟩
  · rw [hregs pv (by decide) (by decide) (by decide) (by decide) (by decide), g_pv]
  · rw [hregs pt (by decide) (by decide) (by decide) (by decide) (by decide), g_pt]
  · rw [hregs ps (by decide) (by decide) (by decide) (by decide) (by decide), g_ps]
  · rw [hregs beta (by decide) (by decide) (by decide) (by decide) (by decide), g_beta]
  · rw [hregs base (by decide) (by decide) (by decide) (by decide) (by decide), g_base]
  · rw [hregs one (by decide) (by decide) (by decide) (by decide) (by decide), g_one]
  · rw [hregs dim (by decide) (by decide) (by decide) (by decide) (by decide), g_dim]
  · rw [hregs quota (by decide) (by decide) (by decide) (by decide) (by decide), g_q]
  · rw [hcnt, g_cnt, List.length_append, List.length_singleton]
  · rw [hfr, g_fr, List.length_append, List.length_singleton, hsucc]
    omega
  · rw [List.length_append, List.length_singleton] at hc
    rw [hfr]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hc with hc' | hc'
    · rw [List.getElem_append_left hc']
      exact Proj.vecListAt_mono ((g_stars c hc').mono_mem hmem) (by omega)
    · subst hc'
      have e : (pivs G X rho2 s' j ++ [X[j]])[(pivs G X rho2 s' j).length] = X[j] := by simp
      rw [e, ← g_fr]
      exact hstar
  · rw [hmem a (by omega), g_mem a ha]

/-- **One round** of the first loop. -/
theorem body_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 120) {n : ℕ} {G : Matrix (Fin n) (Fin n) ℚ}
    {X : List (Algorithm.Vec n)} {rho2 s' : ℚ} {f pV pT ℓ L : ℕ}
    (hpv : VecListAt w x.mem pV X.get f)
    (hpt : RatTableAt w x.mem pT (corrTable G X rho2) f)
    (hps : RatAt w x.mem (x.regs ps) s' f)
    (hXd : ∀ v ∈ X, ∀ k, ratDigits w (v k) ≤ ℓ)
    (hsd : ratDigits w s' ≤ L)
    (hTd : ∀ z ∈ X, ∀ x' ∈ X, ratDigits w (Algorithm.corrF G rho2 z x') ≤ L)
    (hfit : Fits w (f + alloc X.length ℓ L)) (y : Data 120)
    (hy : Inv w x G X rho2 s' f pV pT (y.regs idx) y) (hlt : y.regs idx < X.length) :
    ∃ y', ExecWithin w body y y' (bodyTime n X.length ℓ L) ∧
      Inv w x G X rho2 s' f pV pT (y.regs idx + 1) y' ∧ y'.regs idx = y.regs idx + 1 := by
  obtain ⟨j, hj⟩ : ∃ j, y.regs idx = j := ⟨_, rfl⟩
  rw [hj] at hy hlt ⊢
  have hy' := hy
  obtain ⟨g_pv, g_pt, g_ps, g_beta, g_base, g_one, g_dim, g_q, g_cnt, g_fr, g_stars,
    g_mem⟩ := hy'
  obtain ⟨F, hF⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
  have hcj : (pivs G X rho2 s' j).length ≤ j :=
    (List.length_filter_le _ _).trans (List.length_take_le j X)
  have hmulc : ((pivs G X rho2 s' j).length + 1) * (X.length + 3) ≤ X.length * (X.length + 3) :=
    Nat.mul_le_mul_right _ (by omega)
  have hsucc : ((pivs G X rho2 s' j).length + 1) * (X.length + 3) =
      (pivs G X rho2 s' j).length * (X.length + 3) + (X.length + 3) := Nat.succ_mul _ _
  have hFv : F = f + (pivs G X rho2 s' j).length * (X.length + 3) := by rw [← hF, g_fr]
  have hal : alloc X.length ℓ L = X.length * (X.length + 3) + X.length + 1 +
      StarW.alloc X.length ℓ L := rfl
  have hsal : StarW.alloc X.length ℓ L = FilterW.alloc X.length ℓ L + 1 := rfl
  have hbt : bodyTime n X.length ℓ L =
      NeighborCountW.time n X.length ℓ L + StarW.time n X.length ℓ L + 20 := rfl
  have hfF : f ≤ F := by omega
  have hFfit : F + StarW.alloc X.length ℓ L ≤ f + alloc X.length ℓ L := by omega
  have h1 : Fits w 1 := fits_one (by omega)
  have hpvF : VecListAt w y.mem pV X.get F := Proj.vecListAt_mono (hpv.mono_mem g_mem) hfF
  have hptF : RatTableAt w y.mem pT (corrTable G X rho2) F := (hpt.mono_mem g_mem).mono hfF
  have hpsF : RatAt w y.mem (x.regs ps) s' F := (hps.mono_mem g_mem).mono hfF
  unfold body
  wram_exec [g_pv, g_pt, g_ps, hj, g_beta, hF]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = y.mem := by subst hx₁; rfl
  have g₁ : ∀ r : Fin 120, 104 ≤ r.val → x₁.regs r = y.regs r := by
    intro r hr
    have n₁ : r ≠ nPv := fin_ne_of_lt hr (by decide)
    have n₂ : r ≠ nPt := fin_ne_of_lt hr (by decide)
    have n₃ : r ≠ nPa := fin_ne_of_lt hr (by decide)
    have n₄ : r ≠ nPiv := fin_ne_of_lt hr (by decide)
    have n₅ : r ≠ nBeta := fin_ne_of_lt hr (by decide)
    have n₆ : r ≠ nFrontier := fin_ne_of_lt hr (by decide)
    subst hx₁; wram_simp
  wram_call (NeighborCountW.exec hw (x₁.comap (natBank (k := 104) (n := 120) (by norm_num)))
    (G := G) (X := X) (rho2 := rho2) (s := s') (i := j) (f := F) (ℓ := ℓ) (L := L)
    hlt (by show x₁.regs nBeta = radix w; subst hx₁; wram_simp)
    (by show x₁.regs nFrontier = F; subst hx₁; wram_simp)
    (by show x₁.regs nPiv = j; subst hx₁; wram_simp)
    (by show VecListAt w x₁.mem (x₁.regs nPv) X.get _
        rw [em₁, show x₁.regs nPv = pV by subst hx₁; wram_simp]
        exact hpvF)
    (by show RatTableAt w x₁.mem (x₁.regs nPt) _ _
        rw [em₁, show x₁.regs nPt = pT by subst hx₁; wram_simp]
        exact hptF)
    (by show RatAt w x₁.mem (x₁.regs nPa) s' _
        rw [em₁, show x₁.regs nPa = x.regs ps by subst hx₁; wram_simp]
        exact hpsF)
    hXd hsd (hTd _ (List.getElem_mem hlt)) (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₁ ⟨⟨hcnt₁, -, hmem₁, -, -, -, -, -⟩, hout₁⟩
  have hc₁ : y₁.regs nCnt = Algorithm.neighborCountF G X rho2 X[j] s' := hcnt₁
  have k₁ : ∀ r : Fin 120, 104 ≤ r.val → y₁.regs r = y.regs r :=
    fun r hr => by rw [hout₁ r (natBank_ne _ hr), g₁ r hr]
  have hm₁ : ∀ a < F, y₁.mem a = y.mem a := fun a ha => by rw [hmem₁ a ha, em₁]
  have y₁q : y₁.regs quota = Algorithm.shellQuotaF X := by rw [k₁ quota (by decide), g_q]
  have y₁one : y₁.regs one = 1 := by rw [k₁ one (by decide), g_one]
  have y₁idx : y₁.regs idx = j := by rw [k₁ idx (by decide), hj]
  have y₁pv : y₁.regs pv = pV := by rw [k₁ pv (by decide), g_pv]
  have y₁pt : y₁.regs pt = pT := by rw [k₁ pt (by decide), g_pt]
  have y₁ps : y₁.regs ps = x.regs ps := by rw [k₁ ps (by decide), g_ps]
  have y₁beta : y₁.regs beta = radix w := by rw [k₁ beta (by decide), g_beta]
  have y₁fr : y₁.regs frontier = F := by rw [k₁ frontier (by decide), hF]
  have y₁cnt : y₁.regs cnt = y.regs cnt := k₁ cnt (by decide)
  by_cases hq : Algorithm.neighborCountF G X rho2 X[j] s' < Algorithm.shellQuotaF X
  · have hkeep : EligibleW.elig G X rho2 s' X[j] = false := by
      unfold EligibleW.elig
      exact decide_eq_false (not_le.2 hq)
    wram_exec [hc₁, y₁q, hq, y₁idx, y₁one]
    refine ⟨inv_skip hlt hy hkeep (fun r hr h₃ h₄ => ?_) (fun a ha => ?_), by wram_simp⟩
    · wram_simp; exact k₁ r hr
    · wram_simp; rw [hF] at ha; exact hm₁ a ha
  · have hkeep : EligibleW.elig G X rho2 s' X[j] = true := by
      unfold EligibleW.elig
      exact decide_eq_true (not_lt.1 hq)
    wram_exec [hc₁, y₁q, hq, y₁pv, y₁pt, y₁ps, y₁idx, y₁beta, y₁fr]
    refine WP.name fun x₂ hx₂ => ?_
    have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
    have g₂ : ∀ r : Fin 120, 104 ≤ r.val → r ≠ t → x₂.regs r = y₁.regs r := by
      intro r hr hrt
      have n₁ : r ≠ nPv := fin_ne_of_lt hr (by decide)
      have n₂ : r ≠ nPt := fin_ne_of_lt hr (by decide)
      have n₃ : r ≠ nPa := fin_ne_of_lt hr (by decide)
      have n₄ : r ≠ nPiv := fin_ne_of_lt hr (by decide)
      have n₅ : r ≠ nBeta := fin_ne_of_lt hr (by decide)
      have n₆ : r ≠ nFrontier := fin_ne_of_lt hr (by decide)
      subst hx₂; wram_simp
    wram_call (StarW.exec hw (x₂.comap (natBank (k := 104) (n := 120) (by norm_num)))
      (G := G) (X := X) (rho2 := rho2) (s := s') (i := j) (f := F) (ℓ := ℓ) (L := L)
      hlt (by show x₂.regs nBeta = radix w; subst hx₂; wram_simp [y₁beta])
      (by show x₂.regs nFrontier = F; subst hx₂; wram_simp [y₁fr])
      (by show x₂.regs nPiv = j; subst hx₂; wram_simp [y₁idx])
      (by show VecListAt w x₂.mem (x₂.regs nPv) X.get _
          rw [em₂, show x₂.regs nPv = pV by subst hx₂; wram_simp [y₁pv]]
          exact hpvF.mono_mem hm₁)
      (by show RatTableAt w x₂.mem (x₂.regs nPt) _ _
          rw [em₂, show x₂.regs nPt = pT by subst hx₂; wram_simp [y₁pt]]
          exact hptF.mono_mem hm₁)
      (by show RatAt w x₂.mem (x₂.regs nPa) s' _
          rw [em₂, show x₂.regs nPa = x.regs ps by subst hx₂; wram_simp [y₁ps]]
          exact hpsF.mono_mem hm₁)
      hXd hsd (hTd _ (List.getElem_mem hlt)) (hfit.of_le (by omega)))
      renamed (natBank_injective _) with y₂ ⟨⟨hres₂, hV₂, -, hfr₂, hmem₂, -, -, -, -, -⟩, hout₂⟩
    have hfr₂' : y₂.regs nFrontier = F + X.length + 3 := hfr₂
    have k₂ : ∀ r : Fin 120, 104 ≤ r.val → r ≠ t → y₂.regs r = y.regs r :=
      fun r hr hrt => by rw [hout₂ r (natBank_ne _ hr), g₂ r hr hrt, k₁ r hr]
    have hm₂ : ∀ a < F, y₂.mem a = y.mem a := fun a ha => by
      rw [hmem₂ a ha, em₂, hm₁ a ha]
    have y₂cnt : y₂.regs cnt = y.regs cnt := k₂ cnt (by decide) (by decide)
    have y₂one : y₂.regs one = 1 := by rw [k₂ one (by decide) (by decide), g_one]
    have y₂idx : y₂.regs idx = j := by rw [k₂ idx (by decide) (by decide), hj]
    have hc1 : Fits w (y.regs cnt + 1) := hfit.of_le (by rw [g_cnt]; omega)
    have hj1 : Fits w (j + 1) := hfit.of_le (by omega)
    wram_exec [hfr₂', y₂cnt, y₂one, y₂idx]
    refine ⟨inv_keep hlt hy hkeep (fun r hr h₃ h₄ h₅ h₆ => ?_) ?_ ?_ (fun a ha => ?_) ?_,
      by wram_simp⟩
    · wram_simp; exact k₂ r hr h₃
    · wram_simp
    · wram_simp [hF]; omega
    · wram_simp; rw [hF] at ha; exact hm₂ a ha
    · wram_simp
      rw [hF]
      have hV₂' := hV₂
      rw [hfr₂] at hV₂'
      exact Proj.vecListAt_mono hV₂' (by omega)

/-- The invariant of the second loop after `i` rounds: the count of the list at `FE` and the
pointers to the first `i` stars after it; memory below `FE` as after the first loop (`yE`). -/
def Inv2 (yE : Data 120) (FE C f S i : ℕ) (y : Data 120) : Prop :=
  y.regs res = FE ∧ y.regs cnt = C ∧ y.regs q = f + i * S ∧ y.regs stride = S ∧
    y.regs one = 1 ∧ y.regs pv = yE.regs pv ∧ y.regs pt = yE.regs pt ∧ y.regs ps = yE.regs ps ∧
    y.regs beta = yE.regs beta ∧ y.mem FE = C ∧
    (∀ i' < i, y.mem (FE + 1 + i') = f + i' * S) ∧ (∀ a < FE, y.mem a = yE.mem a)

/-- **One round** of the second loop. -/
theorem body2_exec {w : ℕ} (yE : Data 120) {FE C f S : ℕ} (hfit : Fits w (FE + 1 + C))
    (hq : Fits w (f + C * S)) (y : Data 120) (hy : Inv2 yE FE C f S (y.regs idx) y)
    (hlt : y.regs idx < C) :
    ∃ y', ExecWithin w body2 y y' 5 ∧ Inv2 yE FE C f S (y.regs idx + 1) y' ∧
      y'.regs idx = y.regs idx + 1 := by
  obtain ⟨i, hi⟩ : ∃ i, y.regs idx = i := ⟨_, rfl⟩
  rw [hi] at hy hlt ⊢
  obtain ⟨g_res, g_cnt, g_q, g_stride, g_one, g_pv, g_pt, g_ps, g_beta, g_FE, g_ptrs,
    g_mem⟩ := hy
  have hsucc : (i + 1) * S = i * S + S := Nat.succ_mul _ _
  have hiS : (i + 1) * S ≤ C * S := Nat.mul_le_mul_right _ hlt
  have h1 : Fits w (FE + 1) := hfit.of_le (by omega)
  have h2 : Fits w (FE + 1 + i) := hfit.of_le (by omega)
  have h3 : Fits w (f + i * S + S) := hq.of_le (by omega)
  have h4 : Fits w (i + 1) := hfit.of_le (by omega)
  unfold body2
  wram_exec [g_res, g_one, hi, g_q, g_stride]
  refine ⟨⟨by wram_simp [g_res], by wram_simp [g_cnt], by wram_simp; rw [hsucc]; omega,
    by wram_simp [g_stride], by wram_simp [g_one], by wram_simp [g_pv], by wram_simp [g_pt],
    by wram_simp [g_ps], by wram_simp [g_beta], ?_, fun i' hi' => ?_, fun a ha => ?_⟩,
    by wram_simp⟩
  · wram_simp
    exact g_FE
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hi' with hi'' | hi''
    · wram_simp
      exact g_ptrs i' hi''
    · subst hi''
      wram_simp
  · wram_simp
    exact g_mem a ha

/-- **The stars of the eligible pivots (§3.1, Step 2).** For `w ≥ 2`, the point list `X` at `pv`
(`VecListAt`), its correlation table at `pt` (`RatTableAt`) and a threshold `s` at `ps` below the
frontier `f`, digits bounded by `ℓ` (points) and `L` (correlations and threshold), and
`f + alloc k ℓ L` fitting a word (`k = |X|`), the program writes the list
`starListsF G X rho2 s` (`VecListListAt`; each star shares the vectors of `X`) at the address in
`res`, at or above `f`, within `time n k ℓ L` instructions. Memory below `f` is unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 120) {n : ℕ} {G : Matrix (Fin n) (Fin n) ℚ}
    {X : List (Algorithm.Vec n)} {rho2 s' : ℚ} {f ℓ L : ℕ}
    (hbeta : x.regs beta = radix w) (hf : x.regs frontier = f)
    (hpv : VecListAt w x.mem (x.regs pv) X.get f)
    (hpt : RatTableAt w x.mem (x.regs pt) (corrTable G X rho2) f)
    (hps : RatAt w x.mem (x.regs ps) s' f)
    (hXd : ∀ v ∈ X, ∀ k, ratDigits w (v k) ≤ ℓ)
    (hsd : ratDigits w s' ≤ L)
    (hTd : ∀ z ∈ X, ∀ x' ∈ X, ratDigits w (Algorithm.corrF G rho2 z x') ≤ L)
    (hfit : Fits w (f + alloc X.length ℓ L)) :
    ∃ y, ExecWithin w program x y (time n X.length ℓ L) ∧
      f ≤ y.regs res ∧
      DichotomyW.VecListListAt w y.mem (y.regs res) (Algorithm.starListsF G X rho2 s')
        (y.regs frontier) ∧
      y.regs frontier ≤ f + alloc X.length ℓ L ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs beta = radix w ∧ y.regs pv = x.regs pv ∧ y.regs pt = x.regs pt ∧
      y.regs ps = x.regs ps := by
  obtain ⟨pV, hpV⟩ : ∃ p, x.regs pv = p := ⟨_, rfl⟩
  obtain ⟨pT, hpT⟩ : ∃ p, x.regs pt = p := ⟨_, rfl⟩
  rw [hpV] at hpv
  rw [hpT] at hpt
  have hpv' := hpv
  obtain ⟨hpvf, hA, hn, -⟩ := hpv'
  have hal : alloc X.length ℓ L = X.length * (X.length + 3) + X.length + 1 +
      StarW.alloc X.length ℓ L := rfl
  have h1 : Fits w 1 := fits_one (by omega)
  have hA1 : Fits w (X.length + 1) := hfit.of_le (by omega)
  unfold program
  wram_exec [hpV, hA, hf]
  refine WP.name fun x₁ hx₁ => ?_
  wram_call (ShellQuotaW.exec hw (x₁.comap (natBank (k := 9) (n := 120) (by norm_num)))
    (A := X.length) (by show x₁.regs qLen = X.length; subst hx₁; wram_simp) hA1)
    renamed (natBank_injective _) with y₁ ⟨⟨hq₁, hm₁, -⟩, hout₁⟩
  have hq₁' : y₁.regs qRes = Algorithm.shellQuotaF X := hq₁
  have k₁ : ∀ r : Fin 120, 9 ≤ r.val → y₁.regs r = x₁.regs r :=
    fun r hr => hout₁ r (natBank_ne _ hr)
  have hm₁' : y₁.mem = x₁.mem := hm₁
  wram_exec [hq₁']
  refine WP.name fun x₀ hx₀ => ?_
  have hx₀i : x₀.regs idx = 0 := by subst hx₀; wram_simp
  have hx₀P : Inv w x G X rho2 s' f pV pT (x₀.regs idx) x₀ := by
    rw [hx₀i]
    unfold Inv
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, by subst hx₀; wram_simp,
      by subst hx₀; wram_simp; simp [pivs], ?_, fun c hc => by simp [pivs] at hc, fun a ha => ?_⟩
    · subst hx₀; wram_simp; rw [k₁ pv (by decide)]; subst hx₁; wram_simp [hpV]
    · subst hx₀; wram_simp; rw [k₁ pt (by decide)]; subst hx₁; wram_simp [hpT]
    · subst hx₀; wram_simp; rw [k₁ ps (by decide)]; subst hx₁; wram_simp
    · subst hx₀; wram_simp; rw [k₁ beta (by decide)]; subst hx₁; wram_simp [hbeta]
    · subst hx₀; wram_simp; rw [k₁ base (by decide)]; subst hx₁; wram_simp [hf]
    · subst hx₀; wram_simp; rw [k₁ one (by decide)]; subst hx₁; wram_simp
    · subst hx₀; wram_simp; rw [k₁ dim (by decide)]; subst hx₁; wram_simp
    · subst hx₀; wram_simp; rw [k₁ frontier (by decide)]; subst hx₁; wram_simp [hf]; simp [pivs]
    · subst hx₀; wram_simp; rw [hm₁']; subst hx₁; wram_simp
  obtain ⟨y, hrun, hPy, -⟩ := ExecWithin.loop_count (index := idx) (limit := dim)
    (N := X.length) (body := body) (Inv w x G X rho2 s' f pV pT)
    (fun y hy => hy.2.2.2.2.2.2.1)
    (body_exec hw x hpv hpt hps hXd hsd hTd hfit) (by omega) hx₀P
  rw [hx₀i, Nat.sub_zero] at hrun
  obtain ⟨g_pv, g_pt, g_ps, g_beta, g_base, g_one, g_dim, -, g_cnt, g_fr, g_stars, g_mem⟩ := hPy
  refine WP.of_execWithin hrun ?_
  -- the second loop
  obtain ⟨C, hC⟩ : ∃ C, (pivs G X rho2 s' X.length).length = C := ⟨_, rfl⟩
  have hCA : C ≤ X.length := hC ▸ (List.length_filter_le _ _).trans (List.length_take_le _ _)
  have hCS : C * (X.length + 3) ≤ X.length * (X.length + 3) := Nat.mul_le_mul_right _ hCA
  rw [hC] at g_cnt g_fr
  have hFE : Fits w (f + C * (X.length + 3)) := hfit.of_le (by omega)
  have hFE1 : Fits w (f + C * (X.length + 3) + 1 + C) := hfit.of_le (by omega)
  have hA3 : Fits w (X.length + 3) := hfit.of_le (by omega)
  have h3 : Fits w 3 := hfit.of_le (by omega)
  wram_exec [g_fr, g_cnt, g_dim, g_base]
  refine WP.name fun x₂ hx₂ => ?_
  have hx₂i : x₂.regs idx = 0 := by subst hx₂; wram_simp
  have hx₂P : Inv2 y (f + C * (X.length + 3)) C f (X.length + 3) (x₂.regs idx) x₂ := by
    rw [hx₂i]
    refine ⟨by subst hx₂; wram_simp [g_fr], by subst hx₂; wram_simp [g_cnt],
      by subst hx₂; wram_simp [g_base]; simp, by subst hx₂; wram_simp [g_dim],
      by subst hx₂; wram_simp [g_one], by subst hx₂; wram_simp, by subst hx₂; wram_simp,
      by subst hx₂; wram_simp, by subst hx₂; wram_simp, ?_, fun i' hi' => absurd hi' (by omega),
      fun a ha => ?_⟩
    · subst hx₂; wram_simp [g_fr, g_cnt]
    · subst hx₂; wram_simp [g_fr]
  obtain ⟨y₂, hrun₂, hP₂, -⟩ := ExecWithin.loop_count (index := idx) (limit := cnt) (N := C)
    (body := body2) (Inv2 y (f + C * (X.length + 3)) C f (X.length + 3))
    (fun y hy => hy.2.1) (body2_exec y hFE1 hFE) (by omega) hx₂P
  rw [hx₂i, Nat.sub_zero] at hrun₂
  obtain ⟨g₂res, g₂cnt, -, -, g₂one, g₂pv, g₂pt, g₂ps, g₂beta, g₂FE, g₂ptrs, g₂mem⟩ := hP₂
  refine WP.of_execWithin hrun₂ ?_
  have hC1 : Fits w (C + 1) := hfit.of_le (by omega)
  wram_exec [g₂res, g₂cnt, g₂one]
  have hbt : time n X.length ℓ L =
      X.length * (bodyTime n X.length ℓ L + 2) + 7 * X.length + ShellQuotaW.time X.length + 30 :=
    rfl
  refine ⟨by omega, by wram_simp [g₂res]; omega, ?_, by wram_simp [g₂res]; omega,
    fun a ha => ?_, by wram_simp [g₂beta, g_beta], by wram_simp [g₂pv, g_pv, hpV],
    by wram_simp [g₂pt, g_pt, hpT], by wram_simp [g₂ps, g_ps]⟩
  · wram_simp [g₂res]
    have hlen : (Algorithm.starListsF G X rho2 s').length = C := by
      rw [Algorithm.starListsF, List.length_map, ← EligibleW.filter_elig, ← hC, pivs,
        List.take_length]
    refine ⟨by rw [hlen]; omega, by rw [hlen, g₂FE], fun i hi => ?_⟩
    have hi' : i < C := hlen ▸ hi
    rw [g₂ptrs i hi']
    have hi2 : i < (pivs G X rho2 s' X.length).length := by rw [hC]; exact hi'
    have hget : (Algorithm.starListsF G X rho2 s').get ⟨i, hi⟩ =
        Algorithm.starF G X rho2 s' (pivs G X rho2 s' X.length)[i] := by
      simp only [Algorithm.starListsF, List.get_eq_getElem, List.getElem_map]
      congr 1
      simp only [pivs, List.take_length, EligibleW.filter_elig]
    rw [hget]
    have hS := g_stars i hi2
    rw [g_fr] at hS
    exact Proj.vecListAt_mono (hS.mono_mem g₂mem) (by omega)
  · wram_simp
    rw [g₂mem a (by omega), g_mem a ha]

/-- **The stars of the eligible pivots on renamed registers.** `StarListsW.exec` for the program
run on the registers chosen by an injective `g`; the registers outside the image of `g` are
unchanged. -/
theorem exec_rename {r w : ℕ} (g : Fin 120 → Fin r) (hg : g.Injective) (hw : 2 ≤ w)
    (x : Data r) {n : ℕ} {G : Matrix (Fin n) (Fin n) ℚ}
    {X : List (Algorithm.Vec n)} {rho2 s' : ℚ} {f ℓ L : ℕ}
    (hbeta : x.regs (g beta) = radix w) (hf : x.regs (g frontier) = f)
    (hpv : VecListAt w x.mem (x.regs (g pv)) X.get f)
    (hpt : RatTableAt w x.mem (x.regs (g pt)) (corrTable G X rho2) f)
    (hps : RatAt w x.mem (x.regs (g ps)) s' f)
    (hXd : ∀ v ∈ X, ∀ k, ratDigits w (v k) ≤ ℓ)
    (hsd : ratDigits w s' ≤ L)
    (hTd : ∀ z ∈ X, ∀ x' ∈ X, ratDigits w (Algorithm.corrF G rho2 z x') ≤ L)
    (hfit : Fits w (f + alloc X.length ℓ L)) :
    ∃ y, ExecWithin w (program.rename g) x y (time n X.length ℓ L) ∧
      f ≤ y.regs (g res) ∧
      DichotomyW.VecListListAt w y.mem (y.regs (g res)) (Algorithm.starListsF G X rho2 s')
        (y.regs (g frontier)) ∧
      y.regs (g frontier) ≤ f + alloc X.length ℓ L ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs (g beta) = radix w ∧ y.regs (g pv) = x.regs (g pv) ∧
      y.regs (g pt) = x.regs (g pt) ∧ y.regs (g ps) = x.regs (g ps) ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hbeta hf hpv hpt hps hXd hsd hTd hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, hframe⟩

end StarListsW

/-! ### Level F: facts on the stars -/

/-- The points of the stars lie in the configuration. -/
theorem mem_of_mem_starListsF {n : ℕ} {G : Matrix (Fin n) (Fin n) ℚ} {X : List (Algorithm.Vec n)}
    {rho2 s : ℚ} {U : List (Algorithm.Vec n)} (hU : U ∈ Algorithm.starListsF G X rho2 s)
    {v : Algorithm.Vec n} (hv : v ∈ U) : v ∈ X := by
  obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hU
  rcases List.mem_cons.1 hv with rfl | hv
  · exact List.mem_of_mem_filter hz
  · exact (Algorithm.mem_neighborsF.1 hv).1

/-- A star has at most `|X| + 1` points. -/
theorem length_le_of_mem_starListsF {n : ℕ} {G : Matrix (Fin n) (Fin n) ℚ}
    {X : List (Algorithm.Vec n)} {rho2 s : ℚ} {U : List (Algorithm.Vec n)}
    (hU : U ∈ Algorithm.starListsF G X rho2 s) : U.length ≤ X.length + 1 := by
  obtain ⟨z, -, rfl⟩ := List.mem_map.1 hU
  simp only [Algorithm.starF, List.length_cons]
  exact Nat.succ_le_succ (List.length_filter_le _ _)

/-- There are at most `|X|` stars. -/
theorem length_starListsF_le' {n : ℕ} (G : Matrix (Fin n) (Fin n) ℚ) (X : List (Algorithm.Vec n))
    (rho2 s : ℚ) : (Algorithm.starListsF G X rho2 s).length ≤ X.length := by
  rw [Algorithm.starListsF, List.length_map]
  exact List.length_filter_le _ _

/-- The output of `dichotomyF` has at most `d (s n) (s d)` vectors (`noutBound`). -/
theorem length_dichotomyF_le {n : ℕ} (F : Algorithm.ShrunkSubspaceOracle)
    (BV : List (Algorithm.Vec n)) (Us : List (List (Algorithm.Vec n))) :
    (Algorithm.dichotomyF F BV Us).length ≤
      DichotomyW.PhaseB.noutBound n BV.length Us.length := by
  rw [Algorithm.length_dichotomyF, DichotomyW.PhaseB.noutBound]
  have h := DichotomyW.rankSum_le_mul (Us := Us)
  have := Nat.mul_le_mul_left BV.length h
  exact Nat.mul_le_mul_right _ this

/-! ### The cut basis from the stars: `basisF (dichotomyF O BV (starListsF G X rho2 s))` -/

namespace CutCoreW

variable {O : Algorithm.ShrunkSubspaceOracle}

/-- The bank of `StarListsW` (registers `16, …, 135`). -/
def slB (C : ShrunkSubspaceCode O) : Fin 120 → Fin (16 + (186 + C.r)) :=
  fun i => ⟨16 + i.val, by have := i.isLt; omega⟩
/-- The bank of `DichotomyW.Block.front` (registers `16, …, 185`). -/
def frB (C : ShrunkSubspaceCode O) : Fin 170 → Fin (16 + (186 + C.r)) :=
  fun i => ⟨16 + i.val, by have := i.isLt; omega⟩
/-- The bank of `DichotomyW` (registers `16, …`). -/
def dB (C : ShrunkSubspaceCode O) : Fin (186 + C.r) → Fin (16 + (186 + C.r)) := Fin.natAdd 16

/-- The bank `slB` is injective. -/
theorem slB_injective (C : ShrunkSubspaceCode O) : (slB C).Injective := fun a b h => by
  have := congrArg Fin.val h
  simp only [slB] at this
  exact Fin.ext (by omega)

/-- The bank `frB` is injective. -/
theorem frB_injective (C : ShrunkSubspaceCode O) : (frB C).Injective := fun a b h => by
  have := congrArg Fin.val h
  simp only [frB] at this
  exact Fin.ext (by omega)

/-- The bank `dB` is injective. -/
theorem dB_injective (C : ShrunkSubspaceCode O) : (dB C).Injective := Fin.natAdd_injective _ _

/-- The registers below `16` are outside the bank of `StarListsW`. -/
theorem slB_ne (C : ShrunkSubspaceCode O) {j : Fin (16 + (186 + C.r))} (hj : j.val < 16)
    (k : Fin 120) : slB C k ≠ j := fun h => by
  have := congrArg Fin.val h
  simp only [slB] at this
  omega

/-- The registers below `16` are outside the bank of `front`. -/
theorem frB_ne (C : ShrunkSubspaceCode O) {j : Fin (16 + (186 + C.r))} (hj : j.val < 16)
    (k : Fin 170) : frB C k ≠ j := fun h => by
  have := congrArg Fin.val h
  simp only [frB] at this
  omega

/-- The registers below `16` are outside the bank of `DichotomyW`. -/
theorem dB_ne (C : ShrunkSubspaceCode O) {j : Fin (16 + (186 + C.r))} (hj : j.val < 16)
    (k : Fin (186 + C.r)) : dB C k ≠ j := fun h => by
  have := congrArg Fin.val h
  simp only [dB, Fin.val_natAdd] at this
  omega

/-- Input: the address of the point list `X` (preserved). -/
def pv (C : ShrunkSubspaceCode O) : Fin (16 + (186 + C.r)) := ⟨0, by omega⟩
/-- Input: the address of the correlation table of `X` (preserved). -/
def pt (C : ShrunkSubspaceCode O) : Fin (16 + (186 + C.r)) := ⟨1, by omega⟩
/-- Input: the address of the threshold `s` (preserved). -/
def ps (C : ShrunkSubspaceCode O) : Fin (16 + (186 + C.r)) := ⟨2, by omega⟩
/-- Input: the address of the basis `BV` of `⟨X⟩` (preserved). -/
def pb (C : ShrunkSubspaceCode O) : Fin (16 + (186 + C.r)) := ⟨3, by omega⟩
/-- The radix (preserved). -/
def beta (C : ShrunkSubspaceCode O) : Fin (16 + (186 + C.r)) := ⟨4, by omega⟩
/-- The half width `w / 2` (preserved). -/
def half (C : ShrunkSubspaceCode O) : Fin (16 + (186 + C.r)) := ⟨5, by omega⟩
/-- The frontier. -/
def frontier (C : ShrunkSubspaceCode O) : Fin (16 + (186 + C.r)) := ⟨6, by omega⟩
/-- Output: the address of the cut basis. -/
def res (C : ShrunkSubspaceCode O) : Fin (16 + (186 + C.r)) := ⟨7, by omega⟩
/-- The dimension `n`. -/
def nn (C : ShrunkSubspaceCode O) : Fin (16 + (186 + C.r)) := ⟨8, by omega⟩
/-- Constant one. -/
def one (C : ShrunkSubspaceCode O) : Fin (16 + (186 + C.r)) := ⟨9, by omega⟩
/-- Constant two. -/
def two (C : ShrunkSubspaceCode O) : Fin (16 + (186 + C.r)) := ⟨10, by omega⟩
/-- Constant zero. -/
def zero (C : ShrunkSubspaceCode O) : Fin (16 + (186 + C.r)) := ⟨11, by omega⟩
/-- The address of the list of stars. -/
def us (C : ShrunkSubspaceCode O) : Fin (16 + (186 + C.r)) := ⟨12, by omega⟩
/-- The address of the output of `dichotomyF`. -/
def lst (C : ShrunkSubspaceCode O) : Fin (16 + (186 + C.r)) := ⟨13, by omega⟩
/-- Scratch. -/
def t (C : ShrunkSubspaceCode O) : Fin (16 + (186 + C.r)) := ⟨14, by omega⟩

/-- **The cut basis from the stars**: the stars of the eligible pivots (`StarListsW`), Lemma 7 on
them with the basis `BV` (`DichotomyW`, calling the cited program of [FSG23]), and independent
vectors chosen among its output (`basisF`, by `DichotomyW.Block.front` on the one-element list of
lists `[L]` written at the frontier after the cited call). -/
def program (C : ShrunkSubspaceCode O) : Code .standard (16 + (186 + C.r)) :=
  .seq (.op (.copy (slB C StarListsW.pv) (pv C))) <|
  .seq (.op (.copy (slB C StarListsW.pt) (pt C))) <|
  .seq (.op (.copy (slB C StarListsW.ps) (ps C))) <|
  .seq (.op (.copy (slB C StarListsW.beta) (beta C))) <|
  .seq (.op (.copy (slB C StarListsW.frontier) (frontier C))) <|
  .seq (StarListsW.program.rename (slB C)) <|
  .seq (.op (.copy (us C) (slB C StarListsW.res))) <|
  .seq (.op (.copy (frontier C) (slB C StarListsW.frontier))) <|
  .seq (.op (.copy (dB C (DichotomyW.fx C DichotomyW.PhaseA.pBV)) (pb C))) <|
  .seq (.op (.copy (dB C (DichotomyW.fx C DichotomyW.PhaseA.pUs)) (us C))) <|
  .seq (.op (.copy (dB C (DichotomyW.fx C DichotomyW.PhaseA.beta)) (beta C))) <|
  .seq (.op (.copy (dB C (DichotomyW.fx C DichotomyW.PhaseA.half)) (half C))) <|
  .seq (.op (.copy (dB C (DichotomyW.fx C DichotomyW.PhaseA.frontier)) (frontier C))) <|
  .seq ((DichotomyW.program C).rename (dB C)) <|
  .seq (.op (.copy (lst C) (dB C (DichotomyW.bB C DichotomyW.PhaseB.out)))) <|
  .seq (.op (.copy (frontier C) (dB C (DichotomyW.bB C DichotomyW.PhaseB.frontier)))) <|
  .seq (.op (.const (one C) 1)) <|
  .seq (.op (.const (two C) 2)) <|
  .seq (.op (.const (zero C) 0)) <|
  .seq (.op (.store (frontier C) (one C))) <|
  .seq (.op (Op.bin .add (t C) (frontier C) (one C))) <|
  .seq (.op (.store (t C) (lst C))) <|
  .seq (.op (Op.bin .add (t C) (pv C) (one C))) <|
  .seq (.op (.load (nn C) (t C))) <|
  .seq (.op (.copy (frB C DichotomyW.Block.pUs) (frontier C))) <|
  .seq (.op (Op.bin .add (frB C DichotomyW.Block.frontier) (frontier C) (two C))) <|
  .seq (.op (.copy (frB C DichotomyW.Block.bi) (zero C))) <|
  .seq (.op (.copy (frB C DichotomyW.Block.nn) (nn C))) <|
  .seq (.op (.copy (frB C DichotomyW.Block.one) (one C))) <|
  .seq (.op (.copy (frB C DichotomyW.Block.two) (two C))) <|
  .seq (.op (.copy (frB C DichotomyW.Block.zero) (zero C))) <|
  .seq (.op (.copy (frB C DichotomyW.Block.beta) (beta C))) <|
  .seq (.op (.copy (frB C DichotomyW.Block.half) (half C))) <|
  .seq (DichotomyW.Block.front.rename (frB C)) <|
  .seq (.op (.copy (res C) (frB C DichotomyW.Block.bbp))) <|
  .op (.copy (frontier C) (frB C DichotomyW.Block.frontier))

/-- The bit bound on the entries of the output of `dichotomyF` (`ratBits_dichotomyF_le`). -/
def cutBits (c n d s β : ℕ) : ℕ := 4 * (DichotomyW.projBits c n d s β + β) * n + 3

/-- The instruction bound of the fixed part (without the cited program), for dimension `n`, `k`
points, a basis of `d` vectors, `s` stars, entries of at most `β` bits, point digits at most `ℓ`,
correlation and threshold digits at most `L`, and the constant `c` of [FSG23]. -/
def time (c n k d s β ℓ L : ℕ) : ℕ :=
  StarListsW.time n k ℓ L + DichotomyW.time c n d s (k + 1) β +
    DichotomyW.Block.frontTime n (DichotomyW.PhaseB.noutBound n d s) (cutBits c n d s β) + 40

/-- The cells allocated by the fixed part. -/
def alloc (c n k d s β ℓ L : ℕ) : ℕ :=
  StarListsW.alloc k ℓ L + DichotomyW.alloc c n d s (k + 1) β +
    DichotomyW.Block.frontAlloc n (DichotomyW.PhaseB.noutBound n d s) (cutBits c n d s β) + 3

set_option maxHeartbeats 4000000 in
/-- **The cut basis from the stars.** For `w ≥ 2`, the point list `X` at `pv` (`VecListAt`), its
correlation table at `pt`, a threshold `s` at `ps` and a list `BV` at `pb` below the frontier `f`,
entries of `X` and `BV` of at most `β` bits, digits bounded by `ℓ` (points) and `L`
(correlations and threshold), and `f + T + alloc …` fitting a word, where `T` is the cited bound of
[FSG23] at the integer matrices of `dichotomyF O BV Us`, `Us = starListsF G X rho2 s`, the program
writes the list `basisF (dichotomyF O BV Us)` (`VecListAt`) at the address in `res`, within
`T + time …` instructions. Memory below `f` and the input registers are unchanged. -/
theorem exec (C : ShrunkSubspaceCode O) {w : ℕ} (hw : 2 ≤ w) (x : Data (16 + (186 + C.r)))
    {n : ℕ} {G : Matrix (Fin n) (Fin n) ℚ} {X BV : List (Algorithm.Vec n)} {rho2 s' : ℚ}
    {f β ℓ L : ℕ}
    (hbeta : x.regs (beta C) = radix w) (hhalf : x.regs (half C) = w / 2)
    (hf : x.regs (frontier C) = f)
    (hpv : VecListAt w x.mem (x.regs (pv C)) X.get f)
    (hpt : RatTableAt w x.mem (x.regs (pt C)) (corrTable G X rho2) f)
    (hps : RatAt w x.mem (x.regs (ps C)) s' f)
    (hpb : VecListAt w x.mem (x.regs (pb C)) BV.get f)
    (hXb : ∀ v ∈ X, ∀ j, ratBits (v j) ≤ β) (hBb : ∀ v ∈ BV, ∀ j, ratBits (v j) ≤ β)
    (hXd : ∀ v ∈ X, ∀ k, ratDigits w (v k) ≤ ℓ) (hsd : ratDigits w s' ≤ L)
    (hTd : ∀ z ∈ X, ∀ x' ∈ X, ratDigits w (Algorithm.corrF G rho2 z x') ≤ L)
    (hfit : Fits w (f + citedPolyBound C.c (intMatFamilySize
      (Algorithm.dichotomyMatrices BV (Algorithm.starListsF G X rho2 s'))) +
      alloc O.c n X.length BV.length (Algorithm.starListsF G X rho2 s').length β ℓ L)) :
    ∃ y, ExecWithin w (program C) x y
        (citedPolyBound C.c (intMatFamilySize
          (Algorithm.dichotomyMatrices BV (Algorithm.starListsF G X rho2 s'))) +
          time O.c n X.length BV.length (Algorithm.starListsF G X rho2 s').length β ℓ L) ∧
      VecListAt w y.mem (y.regs (res C))
        (Algorithm.basisF (Algorithm.dichotomyF O BV (Algorithm.starListsF G X rho2 s'))).get
        (y.regs (frontier C)) ∧
      f ≤ y.regs (frontier C) ∧
      y.regs (frontier C) ≤ f + citedPolyBound C.c (intMatFamilySize
        (Algorithm.dichotomyMatrices BV (Algorithm.starListsF G X rho2 s'))) +
        alloc O.c n X.length BV.length (Algorithm.starListsF G X rho2 s').length β ℓ L ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      y.regs (beta C) = radix w ∧ y.regs (half C) = w / 2 ∧
      y.regs (pv C) = x.regs (pv C) ∧ y.regs (pt C) = x.regs (pt C) ∧
      y.regs (ps C) = x.regs (ps C) ∧ y.regs (pb C) = x.regs (pb C) := by
  obtain ⟨Us, hUs⟩ : ∃ Us, Algorithm.starListsF G X rho2 s' = Us := ⟨_, rfl⟩
  rw [hUs] at hfit ⊢
  obtain ⟨T, hT⟩ : ∃ T,
      citedPolyBound C.c (intMatFamilySize (Algorithm.dichotomyMatrices BV Us)) = T := ⟨_, rfl⟩
  rw [hT] at hfit ⊢
  obtain ⟨pV, hpV⟩ : ∃ p, x.regs (pv C) = p := ⟨_, rfl⟩
  obtain ⟨pT, hpT⟩ : ∃ p, x.regs (pt C) = p := ⟨_, rfl⟩
  obtain ⟨pS, hpS⟩ : ∃ p, x.regs (ps C) = p := ⟨_, rfl⟩
  obtain ⟨pB, hpB⟩ : ∃ p, x.regs (pb C) = p := ⟨_, rfl⟩
  rw [hpV] at hpv
  rw [hpT] at hpt
  rw [hpS] at hps
  rw [hpB] at hpb
  have hpvn : x.mem (pV + 1) = n := hpv.2.2.1
  have hpvf : pV + 1 + X.length < f := hpv.1
  have hal : alloc O.c n X.length BV.length Us.length β ℓ L =
      StarListsW.alloc X.length ℓ L + DichotomyW.alloc O.c n BV.length Us.length (X.length + 1) β +
        DichotomyW.Block.frontAlloc n (DichotomyW.PhaseB.noutBound n BV.length Us.length)
          (cutBits O.c n BV.length Us.length β) + 3 := rfl
  have htm : time O.c n X.length BV.length Us.length β ℓ L =
      StarListsW.time n X.length ℓ L + DichotomyW.time O.c n BV.length Us.length (X.length + 1) β +
        DichotomyW.Block.frontTime n (DichotomyW.PhaseB.noutBound n BV.length Us.length)
          (cutBits O.c n BV.length Us.length β) + 40 := rfl
  have i₁ := slB_injective C
  have i₂ := frB_injective C
  have i₃ := dB_injective C
  have i₄ := DichotomyW.fx_injective C
  have h1 : Fits w 1 := fits_one (by omega)
  have h2 : Fits w 2 := (fits_self w).of_le hw
  have hUsX : ∀ U ∈ Us, ∀ v ∈ U, v ∈ X := fun U hU v hv =>
    mem_of_mem_starListsF (hUs ▸ hU) hv
  -- 1. the stars
  unfold program
  wram_exec [hpV, hpT, hpS, hbeta, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  wram_call (StarListsW.exec_rename (slB C) i₁ hw x₁ (G := G) (X := X) (rho2 := rho2)
    (s' := s') (f := f) (ℓ := ℓ) (L := L)
    (by subst hx₁; wram_simp) (by subst hx₁; wram_simp)
    (by rw [em₁, show x₁.regs (slB C StarListsW.pv) = pV by subst hx₁; wram_simp]; exact hpv)
    (by rw [em₁, show x₁.regs (slB C StarListsW.pt) = pT by subst hx₁; wram_simp]; exact hpt)
    (by rw [em₁, show x₁.regs (slB C StarListsW.ps) = pS by subst hx₁; wram_simp]; exact hps)
    hXd hsd hTd (hfit.of_le (by omega))) with
    y₁ ⟨hlo₁, hUs₁, hhi₁, hmem₁, -, -, -, -, hout₁⟩
  rw [hUs] at hUs₁
  obtain ⟨F₁, hF₁⟩ : ∃ F, y₁.regs (slB C StarListsW.frontier) = F := ⟨_, rfl⟩
  obtain ⟨U₁, hU₁⟩ : ∃ p, y₁.regs (slB C StarListsW.res) = p := ⟨_, rfl⟩
  rw [hF₁] at hhi₁ hUs₁
  rw [hU₁] at hUs₁ hlo₁
  have hfF₁ : f ≤ F₁ := by have := hUs₁.1; omega
  have k₁ : ∀ j : Fin (16 + (186 + C.r)), j.val < 16 → y₁.regs j = x₁.regs j :=
    fun j hj => hout₁ j (slB_ne C hj)
  have y₁pB : y₁.regs (pb C) = pB := by
    rw [k₁ _ (by simp [pb])]; subst hx₁; wram_simp [hpB]
  have y₁beta : y₁.regs (beta C) = radix w := by
    rw [k₁ _ (by simp [beta])]; subst hx₁; wram_simp [hbeta]
  have y₁half : y₁.regs (half C) = w / 2 := by
    rw [k₁ _ (by simp [half])]; subst hx₁; wram_simp [hhalf]
  have hm₁ : ∀ a < f, y₁.mem a = x.mem a := fun a ha => by rw [hmem₁ a ha, em₁]
  -- 2. Lemma 7 on the stars
  wram_exec [hU₁, hF₁, y₁pB, y₁beta, y₁half]
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
  have hBVF : VecListAt w x₂.mem pB BV.get F₁ := by
    rw [em₂]; exact Proj.vecListAt_mono (hpb.mono_mem hm₁) hfF₁
  have hUsF : DichotomyW.VecListListAt w x₂.mem U₁ Us F₁ := by rw [em₂]; exact hUs₁
  wram_call (DichotomyW.exec_rename C i₃ hw x₂ (BV := BV) (Us := Us) (N := X.length + 1) (β := β)
    (f := F₁) (pB := pB) (pU := U₁) hBVF hUsF
    (fun U hU => by rw [← hUs] at hU; exact length_le_of_mem_starListsF hU) hBb
    (fun U hU v hv j => hXb v (hUsX U hU v hv) j)
    (by subst hx₂; wram_simp) (by subst hx₂; wram_simp) (by subst hx₂; wram_simp)
    (by subst hx₂; wram_simp) (by subst hx₂; wram_simp)
    (by rw [hT]; exact hfit.of_le (by omega))) with
    y₂ ⟨hlo₂, hV₂, hhi₂, hmem₂, hout₂⟩
  rw [hT] at hhi₂
  obtain ⟨F₂, hF₂⟩ : ∃ F, y₂.regs (dB C (DichotomyW.bB C DichotomyW.PhaseB.frontier)) = F :=
    ⟨_, rfl⟩
  obtain ⟨PL, hPL⟩ : ∃ p, y₂.regs (dB C (DichotomyW.bB C DichotomyW.PhaseB.out)) = p := ⟨_, rfl⟩
  rw [hF₂] at hV₂ hhi₂
  rw [hPL] at hV₂ hlo₂
  have k₂ : ∀ j : Fin (16 + (186 + C.r)), j.val < 16 → y₂.regs j = x₂.regs j :=
    fun j hj => hout₂ j (dB_ne C hj)
  have hm₂ : ∀ a < F₁, y₂.mem a = y₁.mem a := fun a ha => by rw [hmem₂ a ha, em₂]
  have hF₁₂ : F₁ ≤ F₂ := by
    have := hV₂.1
    omega
  have y₂pV : y₂.regs (pv C) = pV := by
    rw [k₂ _ (by simp [pv])]; subst hx₂; wram_simp; rw [k₁ _ (by simp [pv])]; subst hx₁
    wram_simp [hpV]
  have y₂beta : y₂.regs (beta C) = radix w := by
    rw [k₂ _ (by simp [beta])]; subst hx₂; wram_simp [y₁beta]
  have y₂half : y₂.regs (half C) = w / 2 := by
    rw [k₂ _ (by simp [half])]; subst hx₂; wram_simp [y₁half]
  have y₂n : y₂.mem (pV + 1) = n := by
    rw [hm₂ _ (by omega), hm₁ _ (by omega), hpvn]
  -- 3. the basis of the span of the output, through `front` on `[L]`
  have hF₂f : Fits w (F₂ + 2) := hfit.of_le (by omega)
  have hpv1 : Fits w (pV + 1) := hfit.of_le (by omega)
  wram_exec [hPL, hF₂, y₂pV, y₂beta, y₂half, y₂n]
  refine WP.name fun x₃ hx₃ => ?_
  set Lc := Algorithm.dichotomyF O BV Us with hLc
  have hlist : DichotomyW.VecListListAt w x₃.mem F₂ [Lc] (F₂ + 2) := by
    refine ⟨by simp, by subst hx₃; wram_simp; simp, fun i hi => ?_⟩
    have hi0 : i = 0 := by simpa using hi
    subst hi0
    have e : x₃.mem (F₂ + 1 + 0) = PL := by subst hx₃; wram_simp
    rw [e]
    refine Proj.vecListAt_mono (hV₂.mono_mem fun a ha => ?_) (by omega)
    subst hx₃; wram_simp
  have hLb : ∀ L' ∈ [Lc], ∀ v ∈ L', ∀ j, ratBits (v j) ≤ cutBits O.c n BV.length Us.length β := by
    intro L' hL' v hv j
    rw [List.mem_singleton] at hL'
    subst hL'
    exact DichotomyW.ratBits_dichotomyF_le O hBb (fun U hU v hv j => hXb v (hUsX U hU v hv) j) hv j
  have hLN : ∀ L' ∈ [Lc], L'.length ≤ DichotomyW.PhaseB.noutBound n BV.length Us.length := by
    intro L' hL'
    rw [List.mem_singleton] at hL'
    subst hL'
    exact length_dichotomyF_le O BV Us
  wram_call (DichotomyW.Block.front_exec hw (x₃.comap (frB C)) (Us := [Lc]) (i := 0)
    (N := DichotomyW.PhaseB.noutBound n BV.length Us.length)
    (β := cutBits O.c n BV.length Us.length β) (pU := F₂) (f := F₂ + 2) (F := F₂ + 2)
    (by simp) hlist le_rfl hLN hLb
    (by show x₃.regs (frB C DichotomyW.Block.pUs) = F₂; subst hx₃; wram_simp)
    (by show x₃.regs (frB C DichotomyW.Block.bi) = 0; subst hx₃; wram_simp)
    (by show x₃.regs (frB C DichotomyW.Block.nn) = n; subst hx₃; wram_simp)
    (by show x₃.regs (frB C DichotomyW.Block.one) = 1; subst hx₃; wram_simp)
    (by show x₃.regs (frB C DichotomyW.Block.two) = 2; subst hx₃; wram_simp)
    (by show x₃.regs (frB C DichotomyW.Block.zero) = 0; subst hx₃; wram_simp)
    (by show x₃.regs (frB C DichotomyW.Block.beta) = radix w; subst hx₃; wram_simp)
    (by show x₃.regs (frB C DichotomyW.Block.half) = w / 2; subst hx₃; wram_simp)
    (by show x₃.regs (frB C DichotomyW.Block.frontier) = F₂ + 2; subst hx₃; wram_simp)
    (hfit.of_le (by omega)))
    renamed i₂ with y₃ ⟨⟨hV₃, -, hlo₃, hhi₃, hmem₃, -⟩, hout₃⟩
  obtain ⟨F₃, hF₃⟩ : ∃ F, y₃.regs (frB C DichotomyW.Block.frontier) = F := ⟨_, rfl⟩
  obtain ⟨PW, hPW⟩ : ∃ p, y₃.regs (frB C DichotomyW.Block.bbp) = p := ⟨_, rfl⟩
  rw [hF₃] at hV₃ hlo₃ hhi₃
  rw [hPW] at hV₃
  have k₃ : ∀ j : Fin (16 + (186 + C.r)), j.val < 16 → y₃.regs j = x₃.regs j :=
    fun j hj => hout₃ j (frB_ne C hj)
  have hm₃ : ∀ a < F₂ + 2, y₃.mem a = x₃.mem a := hmem₃
  wram_exec [hPW, hF₃]
  refine ⟨?_, by wram_simp; omega, by wram_simp; omega, fun a ha => ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · wram_simp
    exact hV₃
  · wram_simp
    rw [hm₃ a (by omega)]
    subst hx₃; wram_simp
    rw [hm₂ a (by omega), hm₁ a ha]
  · wram_simp; rw [k₃ _ (by simp [beta])]; subst hx₃; wram_simp [y₂beta]
  · wram_simp; rw [k₃ _ (by simp [half])]; subst hx₃; wram_simp [y₂half]
  · wram_simp; rw [k₃ _ (by simp [pv])]; subst hx₃; wram_simp [y₂pV, hpV]
  · wram_simp; rw [k₃ _ (by simp [pt])]; subst hx₃; wram_simp; rw [k₂ _ (by simp [pt])]
    subst hx₂; wram_simp; rw [k₁ _ (by simp [pt])]; subst hx₁; wram_simp
  · wram_simp; rw [k₃ _ (by simp [ps])]; subst hx₃; wram_simp; rw [k₂ _ (by simp [ps])]
    subst hx₂; wram_simp; rw [k₁ _ (by simp [ps])]; subst hx₁; wram_simp
  · wram_simp; rw [k₃ _ (by simp [pb])]; subst hx₃; wram_simp; rw [k₂ _ (by simp [pb])]
    subst hx₂; wram_simp [y₁pB, hpB]

/-- **The cut basis from the stars, on renamed registers.** `CutCoreW.exec` for the program run on
the registers chosen by an injective `g`; the registers outside the image of `g` are unchanged. -/
theorem exec_rename (C : ShrunkSubspaceCode O) {r' : ℕ} {g : Fin (16 + (186 + C.r)) → Fin r'}
    (hg : g.Injective) {w : ℕ} (hw : 2 ≤ w) (x : Data r')
    {n : ℕ} {G : Matrix (Fin n) (Fin n) ℚ} {X BV : List (Algorithm.Vec n)} {rho2 s' : ℚ}
    {f β ℓ L : ℕ}
    (hbeta : x.regs (g (beta C)) = radix w) (hhalf : x.regs (g (half C)) = w / 2)
    (hf : x.regs (g (frontier C)) = f)
    (hpv : VecListAt w x.mem (x.regs (g (pv C))) X.get f)
    (hpt : RatTableAt w x.mem (x.regs (g (pt C))) (corrTable G X rho2) f)
    (hps : RatAt w x.mem (x.regs (g (ps C))) s' f)
    (hpb : VecListAt w x.mem (x.regs (g (pb C))) BV.get f)
    (hXb : ∀ v ∈ X, ∀ j, ratBits (v j) ≤ β) (hBb : ∀ v ∈ BV, ∀ j, ratBits (v j) ≤ β)
    (hXd : ∀ v ∈ X, ∀ k, ratDigits w (v k) ≤ ℓ) (hsd : ratDigits w s' ≤ L)
    (hTd : ∀ z ∈ X, ∀ x' ∈ X, ratDigits w (Algorithm.corrF G rho2 z x') ≤ L)
    (hfit : Fits w (f + citedPolyBound C.c (intMatFamilySize
      (Algorithm.dichotomyMatrices BV (Algorithm.starListsF G X rho2 s'))) +
      alloc O.c n X.length BV.length (Algorithm.starListsF G X rho2 s').length β ℓ L)) :
    ∃ y, ExecWithin w ((program C).rename g) x y
        (citedPolyBound C.c (intMatFamilySize
          (Algorithm.dichotomyMatrices BV (Algorithm.starListsF G X rho2 s'))) +
          time O.c n X.length BV.length (Algorithm.starListsF G X rho2 s').length β ℓ L) ∧
      VecListAt w y.mem (y.regs (g (res C)))
        (Algorithm.basisF (Algorithm.dichotomyF O BV (Algorithm.starListsF G X rho2 s'))).get
        (y.regs (g (frontier C))) ∧
      f ≤ y.regs (g (frontier C)) ∧
      y.regs (g (frontier C)) ≤ f + citedPolyBound C.c (intMatFamilySize
        (Algorithm.dichotomyMatrices BV (Algorithm.starListsF G X rho2 s'))) +
        alloc O.c n X.length BV.length (Algorithm.starListsF G X rho2 s').length β ℓ L ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      y.regs (g (beta C)) = radix w ∧ y.regs (g (half C)) = w / 2 ∧
      y.regs (g (pv C)) = x.regs (g (pv C)) ∧ y.regs (g (pt C)) = x.regs (g (pt C)) ∧
      y.regs (g (ps C)) = x.regs (g (ps C)) ∧ y.regs (g (pb C)) = x.regs (g (pb C)) ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀⟩, hframe⟩ := ExecWithin.rename_post hg
    (exec C hw (x.comap g) hbeta hhalf hf hpv hpt hps hpb hXb hBb hXd hsd hTd hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, hframe⟩

end CutCoreW

/-! ### Lemma 7 on the stars of a configuration: `starCutF` -/

namespace StarCutW

variable {O : Algorithm.ShrunkSubspaceOracle}

/-- The bank of `CorrTableW` (registers `16, …, 155`). -/
def ctB (C : ShrunkSubspaceCode O) : Fin 140 → Fin (16 + (16 + (186 + C.r))) :=
  fun i => ⟨16 + i.val, by have := i.isLt; omega⟩
/-- The bank of `ThresholdW` (registers `16, …, 137`). -/
def thB (C : ShrunkSubspaceCode O) : Fin 122 → Fin (16 + (16 + (186 + C.r))) :=
  fun i => ⟨16 + i.val, by have := i.isLt; omega⟩
/-- The bank of `CutCoreW` (registers `16, …`). -/
def ccB (C : ShrunkSubspaceCode O) : Fin (16 + (186 + C.r)) → Fin (16 + (16 + (186 + C.r))) :=
  Fin.natAdd 16

/-- The bank `ctB` is injective. -/
theorem ctB_injective (C : ShrunkSubspaceCode O) : (ctB C).Injective := fun a b h => by
  have := congrArg Fin.val h
  simp only [ctB] at this
  exact Fin.ext (by omega)

/-- The bank `thB` is injective. -/
theorem thB_injective (C : ShrunkSubspaceCode O) : (thB C).Injective := fun a b h => by
  have := congrArg Fin.val h
  simp only [thB] at this
  exact Fin.ext (by omega)

/-- The bank `ccB` is injective. -/
theorem ccB_injective (C : ShrunkSubspaceCode O) : (ccB C).Injective := Fin.natAdd_injective _ _

/-- The registers of the program (below the bank) are outside the bank `ctB`. -/
theorem ctB_ne (C : ShrunkSubspaceCode O) {j : Fin (16 + (16 + (186 + C.r)))} (hj : j.val < 16)
    (k : Fin 140) :
    ctB C k ≠ j := fun h => by
  have := congrArg Fin.val h
  simp only [ctB] at this
  omega

/-- The registers of the program (below the bank) are outside the bank `thB`. -/
theorem thB_ne (C : ShrunkSubspaceCode O) {j : Fin (16 + (16 + (186 + C.r)))} (hj : j.val < 16)
    (k : Fin 122) :
    thB C k ≠ j := fun h => by
  have := congrArg Fin.val h
  simp only [thB] at this
  omega

/-- The registers of the program (below the bank) are outside the bank `ccB`. -/
theorem ccB_ne (C : ShrunkSubspaceCode O) {j : Fin (16 + (16 + (186 + C.r)))} (hj : j.val < 16)
    (k : Fin (16 + (186 + C.r))) : ccB C k ≠ j := fun h => by
  have := congrArg Fin.val h
  simp only [ccB, Fin.val_natAdd] at this
  omega

/-- Input: the address of the Gram matrix `G` (preserved). -/
def pg (C : ShrunkSubspaceCode O) : Fin (16 + (16 + (186 + C.r))) := ⟨0, by omega⟩
/-- Input: the address of the point list `X` (preserved). -/
def pv (C : ShrunkSubspaceCode O) : Fin (16 + (16 + (186 + C.r))) := ⟨1, by omega⟩
/-- Input: the address of the squared radius `ρ²` (preserved). -/
def pr (C : ShrunkSubspaceCode O) : Fin (16 + (16 + (186 + C.r))) := ⟨2, by omega⟩
/-- Input: the address of the basis `BV = spanBasis H X` of `⟨X⟩` (preserved). -/
def pb (C : ShrunkSubspaceCode O) : Fin (16 + (16 + (186 + C.r))) := ⟨3, by omega⟩
/-- The radix (preserved). -/
def beta (C : ShrunkSubspaceCode O) : Fin (16 + (16 + (186 + C.r))) := ⟨4, by omega⟩
/-- The half width `w / 2` (preserved). -/
def half (C : ShrunkSubspaceCode O) : Fin (16 + (16 + (186 + C.r))) := ⟨5, by omega⟩
/-- The frontier. -/
def frontier (C : ShrunkSubspaceCode O) : Fin (16 + (16 + (186 + C.r))) := ⟨6, by omega⟩
/-- Output: the address of the cut basis. -/
def res (C : ShrunkSubspaceCode O) : Fin (16 + (16 + (186 + C.r))) := ⟨7, by omega⟩
/-- The address of the correlation table. -/
def ptab (C : ShrunkSubspaceCode O) : Fin (16 + (16 + (186 + C.r))) := ⟨8, by omega⟩
/-- The address of the threshold. -/
def pthr (C : ShrunkSubspaceCode O) : Fin (16 + (16 + (186 + C.r))) := ⟨9, by omega⟩

/-- **Lemma 7 on the stars (`starCutF`)**: the correlation table (`CorrTableW`), the threshold
`s_h(X)` (`ThresholdW`), and the cut basis from the stars (`CutCoreW`, calling the cited program
of [FSG23]), for the basis `BV` of `⟨X⟩` given as input. -/
def program (C : ShrunkSubspaceCode O) : Code .standard (16 + (16 + (186 + C.r))) :=
  .seq (.op (.copy (ctB C CorrTableW.pg) (pg C))) <|
  .seq (.op (.copy (ctB C CorrTableW.pv) (pv C))) <|
  .seq (.op (.copy (ctB C CorrTableW.pr) (pr C))) <|
  .seq (.op (.copy (ctB C CorrTableW.beta) (beta C))) <|
  .seq (.op (.copy (ctB C CorrTableW.half) (half C))) <|
  .seq (.op (.copy (ctB C CorrTableW.frontier) (frontier C))) <|
  .seq (CorrTableW.program.rename (ctB C)) <|
  .seq (.op (.copy (ptab C) (ctB C CorrTableW.res))) <|
  .seq (.op (.copy (frontier C) (ctB C CorrTableW.frontier))) <|
  .seq (.op (.copy (thB C ThresholdW.pv) (pv C))) <|
  .seq (.op (.copy (thB C ThresholdW.pt) (ptab C))) <|
  .seq (.op (.copy (thB C ThresholdW.beta) (beta C))) <|
  .seq (.op (.copy (thB C ThresholdW.frontier) (frontier C))) <|
  .seq (ThresholdW.program.rename (thB C)) <|
  .seq (.op (.copy (pthr C) (thB C ThresholdW.res))) <|
  .seq (.op (.copy (frontier C) (thB C ThresholdW.frontier))) <|
  .seq (.op (.copy (ccB C (CutCoreW.pv C)) (pv C))) <|
  .seq (.op (.copy (ccB C (CutCoreW.pt C)) (ptab C))) <|
  .seq (.op (.copy (ccB C (CutCoreW.ps C)) (pthr C))) <|
  .seq (.op (.copy (ccB C (CutCoreW.pb C)) (pb C))) <|
  .seq (.op (.copy (ccB C (CutCoreW.beta C)) (beta C))) <|
  .seq (.op (.copy (ccB C (CutCoreW.half C)) (half C))) <|
  .seq (.op (.copy (ccB C (CutCoreW.frontier C)) (frontier C))) <|
  .seq ((CutCoreW.program C).rename (ccB C)) <|
  .seq (.op (.copy (res C) (ccB C (CutCoreW.res C)))) <|
  .op (.copy (frontier C) (ccB C (CutCoreW.frontier C)))

/-- The instruction bound of the fixed part (without the cited program), for dimension `n`, `k`
points, a basis of `d` vectors, `s` stars, entries of at most `β` bits and `ℓ` digits, and the
constant `c` of [FSG23]. -/
def time (c n k d s β ℓ : ℕ) : ℕ :=
  CorrTableW.time n k β ℓ + ThresholdW.time n k ℓ (corrDigits n ℓ) +
    CutCoreW.time c n k d s β ℓ (corrDigits n ℓ) + 30

/-- The cells allocated by the fixed part. -/
def alloc (c n k d s β ℓ : ℕ) : ℕ :=
  CorrTableW.alloc n k β ℓ + ThresholdW.alloc k ℓ (corrDigits n ℓ) +
    CutCoreW.alloc c n k d s β ℓ (corrDigits n ℓ)

set_option maxHeartbeats 4000000 in
/-- **Lemma 7 on the stars of a configuration (Step 2), on the word RAM.** For `w ≥ 2`, the Gram
matrix `G` at `pg` (`MatAt`), the point list `X` at `pv` (`VecListAt`), the squared radius `ρ²` at
`pr` (`RatAt`) and the integral basis `BV = spanBasis H X` at `pb` (`VecListAt`, for any Hermite
oracle `H`) below the frontier `f`, entries of `G`, `X`, `ρ²` and `BV` of at most `β` bits, entries
of `G`, `X`, `ρ²` of at most `ℓ` digits, and `f + T + alloc …` fitting a word, where `T` is the
cited bound of [FSG23] at the integer matrices of
`dichotomyF O BV (starListsF G X rho2 (thresholdF G X rho2))`, the program writes the cut basis
`starCutF O H G X rho2` (`VecListAt`) at the address in `res`, within `T + time …` instructions.
Memory below `f` and the input registers are unchanged. -/
theorem exec (C : ShrunkSubspaceCode O) (H : Algorithm.HermiteOracle) {w : ℕ} (hw : 2 ≤ w)
    (x : Data (16 + (16 + (186 + C.r)))) {n : ℕ} {G : Matrix (Fin n) (Fin n) ℚ}
    {X : List (Algorithm.Vec n)} {rho2 : ℚ} {f β ℓ : ℕ}
    (hbeta : x.regs (beta C) = radix w) (hhalf : x.regs (half C) = w / 2)
    (hf : x.regs (frontier C) = f)
    (hpg : MatAt w x.mem (x.regs (pg C)) G f)
    (hpv : VecListAt w x.mem (x.regs (pv C)) X.get f)
    (hpr : RatAt w x.mem (x.regs (pr C)) rho2 f)
    (hpb : VecListAt w x.mem (x.regs (pb C)) (Algorithm.spanBasis H X).get f)
    (hGb : ∀ i j, ratBits (G i j) ≤ β) (hGd : ∀ i j, ratDigits w (G i j) ≤ ℓ)
    (hXb : ∀ v ∈ X, ∀ i, ratBits (v i) ≤ β) (hXd : ∀ v ∈ X, ∀ i, ratDigits w (v i) ≤ ℓ)
    (hrb : ratBits rho2 ≤ β) (hrd : ratDigits w rho2 ≤ ℓ)
    (hBb : ∀ v ∈ Algorithm.spanBasis H X, ∀ j, ratBits (v j) ≤ β)
    (hfit : Fits w (f + citedPolyBound C.c (intMatFamilySize (Algorithm.dichotomyMatrices
      (Algorithm.spanBasis H X)
          (Algorithm.starListsF G X rho2 (Algorithm.thresholdF G X rho2)))) +
      alloc O.c n X.length (Algorithm.spanBasis H X).length
        (Algorithm.starListsF G X rho2 (Algorithm.thresholdF G X rho2)).length β ℓ)) :
    ∃ y, ExecWithin w (program C) x y
        (citedPolyBound C.c (intMatFamilySize (Algorithm.dichotomyMatrices
          (Algorithm.spanBasis H X)
          (Algorithm.starListsF G X rho2 (Algorithm.thresholdF G X rho2)))) +
          time O.c n X.length (Algorithm.spanBasis H X).length
            (Algorithm.starListsF G X rho2 (Algorithm.thresholdF G X rho2)).length β ℓ) ∧
      VecListAt w y.mem (y.regs (res C)) (Algorithm.starCutF O H G X rho2).get
        (y.regs (frontier C)) ∧
      f ≤ y.regs (frontier C) ∧
      y.regs (frontier C) ≤ f + citedPolyBound C.c (intMatFamilySize (Algorithm.dichotomyMatrices
        (Algorithm.spanBasis H X)
          (Algorithm.starListsF G X rho2 (Algorithm.thresholdF G X rho2)))) +
        alloc O.c n X.length (Algorithm.spanBasis H X).length
          (Algorithm.starListsF G X rho2 (Algorithm.thresholdF G X rho2)).length β ℓ ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      y.regs (beta C) = radix w ∧ y.regs (half C) = w / 2 ∧
      y.regs (pg C) = x.regs (pg C) ∧ y.regs (pv C) = x.regs (pv C) ∧
      y.regs (pr C) = x.regs (pr C) ∧ y.regs (pb C) = x.regs (pb C) := by
  obtain ⟨BV, hBV⟩ : ∃ BV, Algorithm.spanBasis H X = BV := ⟨_, rfl⟩
  obtain ⟨Us, hUs⟩ : ∃ Us,
      Algorithm.starListsF G X rho2 (Algorithm.thresholdF G X rho2) = Us := ⟨_, rfl⟩
  have hcut : Algorithm.starCutF O H G X rho2 = Algorithm.basisF (Algorithm.dichotomyF O BV
      (Algorithm.starListsF G X rho2 (Algorithm.thresholdF G X rho2))) := by
    rw [← hBV]; rfl
  rw [hcut]
  rw [hBV] at hpb hBb hfit ⊢
  obtain ⟨T, hT⟩ : ∃ T,
      citedPolyBound C.c (intMatFamilySize (Algorithm.dichotomyMatrices BV
        (Algorithm.starListsF G X rho2 (Algorithm.thresholdF G X rho2)))) = T := ⟨_, rfl⟩
  rw [hT] at hfit ⊢
  obtain ⟨pG, hpG⟩ : ∃ p, x.regs (pg C) = p := ⟨_, rfl⟩
  obtain ⟨pV, hpV⟩ : ∃ p, x.regs (pv C) = p := ⟨_, rfl⟩
  obtain ⟨pR, hpR⟩ : ∃ p, x.regs (pr C) = p := ⟨_, rfl⟩
  obtain ⟨pB, hpB⟩ : ∃ p, x.regs (pb C) = p := ⟨_, rfl⟩
  rw [hpG] at hpg
  rw [hpV] at hpv
  rw [hpR] at hpr
  rw [hpB] at hpb
  have hal : alloc O.c n X.length BV.length Us.length β ℓ =
      CorrTableW.alloc n X.length β ℓ + ThresholdW.alloc X.length ℓ (corrDigits n ℓ) +
        CutCoreW.alloc O.c n X.length BV.length Us.length β ℓ (corrDigits n ℓ) := rfl
  have htm : time O.c n X.length BV.length Us.length β ℓ =
      CorrTableW.time n X.length β ℓ + ThresholdW.time n X.length ℓ (corrDigits n ℓ) +
        CutCoreW.time O.c n X.length BV.length Us.length β ℓ (corrDigits n ℓ) + 30 := rfl
  rw [hUs] at hfit ⊢
  have i₁ := ctB_injective C
  have i₂ := thB_injective C
  have i₃ := ccB_injective C
  have hTd := corrDigits_le hw hGb hGd hXb hXd hrb hrd
  have hsz := sizes_thresholdF hw hGb hGd hXb hXd hrb hrd
  have h6 : 6 ≤ ThresholdW.alloc X.length ℓ (corrDigits n ℓ) := by
    unfold ThresholdW.alloc; omega
  -- 1. the correlation table
  unfold program
  wram_exec [hpG, hpV, hpR, hbeta, hhalf, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  wram_call (CorrTableW.exec_rename (ctB C) i₁ hw x₁ (G := G) (X := X) (rho2 := rho2) (f := f)
    (β := β) (ℓ := ℓ) (by subst hx₁; wram_simp) (by subst hx₁; wram_simp)
    (by subst hx₁; wram_simp)
    (by rw [em₁, show x₁.regs (ctB C CorrTableW.pg) = pG by subst hx₁; wram_simp]; exact hpg)
    (by rw [em₁, show x₁.regs (ctB C CorrTableW.pv) = pV by subst hx₁; wram_simp]; exact hpv)
    (by rw [em₁, show x₁.regs (ctB C CorrTableW.pr) = pR by subst hx₁; wram_simp]; exact hpr)
    hGb hGd hXb hXd hrb hrd (hfit.of_le (by omega))) with
    y₁ ⟨hres₁, hT₁, hhi₁, hmem₁, -, -, -, -, -, hout₁⟩
  obtain ⟨F₁, hF₁⟩ : ∃ F, y₁.regs (ctB C CorrTableW.frontier) = F := ⟨_, rfl⟩
  rw [hF₁] at hT₁ hhi₁
  have hfF₁ : f ≤ F₁ := by have := hT₁.2.1; omega
  have k₁ : ∀ j : Fin (16 + (16 + (186 + C.r))), j.val < 16 → y₁.regs j = x₁.regs j :=
    fun j hj => hout₁ j (ctB_ne C hj)
  have hm₁ : ∀ a < f, y₁.mem a = x.mem a := fun a ha => by rw [hmem₁ a ha, em₁]
  have y₁pV : y₁.regs (pv C) = pV := by rw [k₁ _ (by simp [pv])]; subst hx₁; wram_simp [hpV]
  have y₁beta : y₁.regs (beta C) = radix w := by
    rw [k₁ _ (by simp [beta])]; subst hx₁; wram_simp [hbeta]
  -- 2. the threshold
  wram_exec [hres₁, hF₁, y₁pV, y₁beta]
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
  wram_call (ThresholdW.exec_rename (thB C) i₂ hw x₂ (G := G) (X := X) (rho2 := rho2) (f := F₁)
    (ℓ := ℓ) (L := corrDigits n ℓ) (by subst hx₂; wram_simp) (by subst hx₂; wram_simp)
    (by rw [em₂, show x₂.regs (thB C ThresholdW.pv) = pV by subst hx₂; wram_simp]
        exact Proj.vecListAt_mono (hpv.mono_mem hm₁) hfF₁)
    (by rw [em₂, show x₂.regs (thB C ThresholdW.pt) = f by subst hx₂; wram_simp]; exact hT₁)
    hXd hTd (hfit.of_le (by omega))) with
    y₂ ⟨hres₂, hR₂, hhi₂, hmem₂, -, -, -, hout₂⟩
  obtain ⟨F₂, hF₂⟩ : ∃ F, y₂.regs (thB C ThresholdW.frontier) = F := ⟨_, rfl⟩
  rw [hF₂] at hR₂ hhi₂
  have hF₁₂ : F₁ ≤ F₂ := by have := hR₂.1; omega
  have k₂ : ∀ j : Fin (16 + (16 + (186 + C.r))), j.val < 16 → y₂.regs j = x₂.regs j :=
    fun j hj => hout₂ j (thB_ne C hj)
  have hm₂ : ∀ a < F₁, y₂.mem a = y₁.mem a := fun a ha => by rw [hmem₂ a ha, em₂]
  have y₂pV : y₂.regs (pv C) = pV := by rw [k₂ _ (by simp [pv])]; subst hx₂; wram_simp [y₁pV]
  have y₂beta : y₂.regs (beta C) = radix w := by
    rw [k₂ _ (by simp [beta])]; subst hx₂; wram_simp [y₁beta]
  have y₂tab : y₂.regs (ptab C) = f := by
    rw [k₂ _ (by simp [ptab])]; subst hx₂; wram_simp [hres₁]
  have y₂pB : y₂.regs (pb C) = pB := by
    rw [k₂ _ (by simp [pb])]; subst hx₂; wram_simp; rw [k₁ _ (by simp [pb])]; subst hx₁
    wram_simp [hpB]
  have y₂half : y₂.regs (half C) = w / 2 := by
    rw [k₂ _ (by simp [half])]; subst hx₂; wram_simp; rw [k₁ _ (by simp [half])]; subst hx₁
    wram_simp [hhalf]
  -- 3. the cut basis from the stars
  wram_exec [hres₂, hF₂, y₂pV, y₂tab, y₂pB, y₂beta, y₂half]
  refine WP.name fun x₃ hx₃ => ?_
  have em₃ : x₃.mem = y₂.mem := by subst hx₃; rfl
  wram_call (CutCoreW.exec_rename C i₃ hw x₃ (G := G) (X := X) (BV := BV) (rho2 := rho2)
    (s' := Algorithm.thresholdF G X rho2) (f := F₂) (β := β) (ℓ := ℓ) (L := corrDigits n ℓ)
    (by subst hx₃; wram_simp) (by subst hx₃; wram_simp) (by subst hx₃; wram_simp)
    (by rw [em₃, show x₃.regs (ccB C (CutCoreW.pv C)) = pV by subst hx₃; wram_simp]
        exact Proj.vecListAt_mono ((hpv.mono_mem hm₁).mono_mem fun a ha => hm₂ a (by omega))
          (by omega))
    (by rw [em₃, show x₃.regs (ccB C (CutCoreW.pt C)) = f by subst hx₃; wram_simp]
        exact (hT₁.mono_mem hm₂).mono hF₁₂)
    (by rw [em₃, show x₃.regs (ccB C (CutCoreW.ps C)) = F₁ by subst hx₃; wram_simp]
        exact hR₂)
    (by rw [em₃, show x₃.regs (ccB C (CutCoreW.pb C)) = pB by subst hx₃; wram_simp]
        exact Proj.vecListAt_mono ((hpb.mono_mem hm₁).mono_mem fun a ha => hm₂ a (by omega))
          (by omega))
    hXb hBb hXd hsz.2 hTd (by rw [hT, hUs]; exact hfit.of_le (by omega))) with
    y₃ ⟨hV₃, hlo₃, hhi₃, hmem₃, -, -, -, -, -, -, hout₃⟩
  rw [hT, hUs] at hhi₃
  obtain ⟨F₃, hF₃⟩ : ∃ F, y₃.regs (ccB C (CutCoreW.frontier C)) = F := ⟨_, rfl⟩
  obtain ⟨PW, hPW⟩ : ∃ p, y₃.regs (ccB C (CutCoreW.res C)) = p := ⟨_, rfl⟩
  rw [hF₃] at hV₃ hlo₃ hhi₃
  rw [hPW] at hV₃
  have k₃ : ∀ j : Fin (16 + (16 + (186 + C.r))), j.val < 16 → y₃.regs j = x₃.regs j :=
    fun j hj => hout₃ j (ccB_ne C hj)
  have hm₃ : ∀ a < F₂, y₃.mem a = y₂.mem a := fun a ha => by rw [hmem₃ a ha, em₃]
  wram_exec [hPW, hF₃]
  refine ⟨by rw [hT, hUs]; omega, ?_, by wram_simp; omega, by wram_simp; omega, fun a ha => ?_,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · wram_simp
    rw [← hUs]
    exact hV₃
  · wram_simp
    rw [hm₃ a (by omega), hm₂ a (by omega), hm₁ a ha]
  · wram_simp; rw [k₃ _ (by simp [beta])]; subst hx₃; wram_simp [y₂beta]
  · wram_simp; rw [k₃ _ (by simp [half])]; subst hx₃; wram_simp [y₂half]
  · wram_simp; rw [k₃ _ (by simp [pg])]; subst hx₃; wram_simp; rw [k₂ _ (by simp [pg])]
    subst hx₂; wram_simp; rw [k₁ _ (by simp [pg])]; subst hx₁; wram_simp
  · wram_simp; rw [k₃ _ (by simp [pv])]; subst hx₃; wram_simp [y₂pV, hpV]
  · wram_simp; rw [k₃ _ (by simp [pr])]; subst hx₃; wram_simp; rw [k₂ _ (by simp [pr])]
    subst hx₂; wram_simp; rw [k₁ _ (by simp [pr])]; subst hx₁; wram_simp
  · wram_simp; rw [k₃ _ (by simp [pb])]; subst hx₃; wram_simp [y₂pB, hpB]

/-- **Lemma 7 on the stars of a configuration, on renamed registers.** `StarCutW.exec` for the
program run on the registers chosen by an injective `g`; the registers outside the image of `g` are
unchanged. -/
theorem exec_rename (C : ShrunkSubspaceCode O) (H : Algorithm.HermiteOracle) {r' : ℕ}
    {g : Fin (16 + (16 + (186 + C.r))) → Fin r'} (hg : g.Injective) {w : ℕ} (hw : 2 ≤ w)
    (x : Data r') {n : ℕ} {G : Matrix (Fin n) (Fin n) ℚ}
    {X : List (Algorithm.Vec n)} {rho2 : ℚ} {f β ℓ : ℕ}
    (hbeta : x.regs (g (beta C)) = radix w) (hhalf : x.regs (g (half C)) = w / 2)
    (hf : x.regs (g (frontier C)) = f)
    (hpg : MatAt w x.mem (x.regs (g (pg C))) G f)
    (hpv : VecListAt w x.mem (x.regs (g (pv C))) X.get f)
    (hpr : RatAt w x.mem (x.regs (g (pr C))) rho2 f)
    (hpb : VecListAt w x.mem (x.regs (g (pb C))) (Algorithm.spanBasis H X).get f)
    (hGb : ∀ i j, ratBits (G i j) ≤ β) (hGd : ∀ i j, ratDigits w (G i j) ≤ ℓ)
    (hXb : ∀ v ∈ X, ∀ i, ratBits (v i) ≤ β) (hXd : ∀ v ∈ X, ∀ i, ratDigits w (v i) ≤ ℓ)
    (hrb : ratBits rho2 ≤ β) (hrd : ratDigits w rho2 ≤ ℓ)
    (hBb : ∀ v ∈ Algorithm.spanBasis H X, ∀ j, ratBits (v j) ≤ β)
    (hfit : Fits w (f + citedPolyBound C.c (intMatFamilySize (Algorithm.dichotomyMatrices
      (Algorithm.spanBasis H X)
          (Algorithm.starListsF G X rho2 (Algorithm.thresholdF G X rho2)))) +
      alloc O.c n X.length (Algorithm.spanBasis H X).length
        (Algorithm.starListsF G X rho2 (Algorithm.thresholdF G X rho2)).length β ℓ)) :
    ∃ y, ExecWithin w ((program C).rename g) x y
        (citedPolyBound C.c (intMatFamilySize (Algorithm.dichotomyMatrices
          (Algorithm.spanBasis H X)
          (Algorithm.starListsF G X rho2 (Algorithm.thresholdF G X rho2)))) +
          time O.c n X.length (Algorithm.spanBasis H X).length
            (Algorithm.starListsF G X rho2 (Algorithm.thresholdF G X rho2)).length β ℓ) ∧
      VecListAt w y.mem (y.regs (g (res C))) (Algorithm.starCutF O H G X rho2).get
        (y.regs (g (frontier C))) ∧
      f ≤ y.regs (g (frontier C)) ∧
      y.regs (g (frontier C)) ≤ f + citedPolyBound C.c (intMatFamilySize
        (Algorithm.dichotomyMatrices (Algorithm.spanBasis H X)
          (Algorithm.starListsF G X rho2 (Algorithm.thresholdF G X rho2)))) +
        alloc O.c n X.length (Algorithm.spanBasis H X).length
          (Algorithm.starListsF G X rho2 (Algorithm.thresholdF G X rho2)).length β ℓ ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      y.regs (g (beta C)) = radix w ∧ y.regs (g (half C)) = w / 2 ∧
      y.regs (g (pg C)) = x.regs (g (pg C)) ∧ y.regs (g (pv C)) = x.regs (g (pv C)) ∧
      y.regs (g (pr C)) = x.regs (g (pr C)) ∧ y.regs (g (pb C)) = x.regs (g (pb C)) ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀⟩, hframe⟩ := ExecWithin.rename_post hg
    (exec C H hw (x.comap g) hbeta hhalf hf hpg hpv hpr hpb hGb hGd hXb hXd hrb hrd hBb hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, hframe⟩

end StarCutW

/-! ### The branch in memory -/

/-- The tag of a branch: `0` for `reject`, `1` for `trivial`, `2` for `gramGraph`, `3` for
`cut3`, `4` for `cut4`, `5` for `stars`. -/
def tagOf {n n' : ℕ} : Algorithm.Branch n n' → ℕ
  | .reject => 0
  | .trivial => 1
  | .gramGraph => 2
  | .cut3 _ _ => 3
  | .cut4 _ _ => 4
  | .stars => 5

/-- The cut bases of a branch at the record `p`: for `cut3 W W'` and `cut4 W W'`, the cells
`p + 1`, `p + 2` point to the lists `W` and `W'` (`VecListAt`); nothing for the other branches. -/
def CutsAt {n n' : ℕ} (w : ℕ) (m : ℕ → ℕ) (p : ℕ) : Algorithm.Branch n n' → ℕ → Prop
  | .cut3 W W', f => VecListAt w m (m (p + 1)) W.get f ∧ VecListAt w m (m (p + 2)) W'.get f
  | .cut4 W W', f => VecListAt w m (m (p + 1)) W.get f ∧ VecListAt w m (m (p + 2)) W'.get f
  | .reject, _ => True
  | .trivial, _ => True
  | .gramGraph, _ => True
  | .stars, _ => True

/-- **A branch in memory**: the record of three cells at `p`, the tag (`tagOf`) and two pointer
cells, which point to the cut bases `W`, `W'` in Steps 3 and 4 (`CutsAt`); all below `f`. -/
def BranchAt {n n' : ℕ} (w : ℕ) (m : ℕ → ℕ) (p : ℕ) (b : Algorithm.Branch n n') (f : ℕ) : Prop :=
  p + 2 < f ∧ m p = tagOf b ∧ CutsAt w m p b f

/-- The tag determines the branch up to the cut bases. -/
theorem tagOf_inj_of_not_cut {n n' : ℕ} {b b' : Algorithm.Branch n n'} (h : tagOf b = tagOf b')
    (hb : ¬b.IsCut) : b = b' := by
  cases b <;> cases b' <;> simp_all [tagOf, Algorithm.Branch.IsCut]

/-- **Frame.** A branch record below `f` stays valid when memory below `f` is unchanged. -/
theorem BranchAt.mono_mem {n n' w : ℕ} {m m' : ℕ → ℕ} {p f : ℕ} {b : Algorithm.Branch n n'}
    (h : BranchAt w m p b f) (hm : ∀ a < f, m' a = m a) : BranchAt w m' p b f := by
  obtain ⟨hp, ht, hc⟩ := h
  refine ⟨hp, by rw [hm p (by omega), ht], ?_⟩
  cases b with
  | cut3 W W' =>
    obtain ⟨h₁, h₂⟩ := hc
    exact ⟨by rw [hm (p + 1) (by omega)]; exact h₁.mono_mem hm,
      by rw [hm (p + 2) (by omega)]; exact h₂.mono_mem hm⟩
  | cut4 W W' =>
    obtain ⟨h₁, h₂⟩ := hc
    exact ⟨by rw [hm (p + 1) (by omega)]; exact h₁.mono_mem hm,
      by rw [hm (p + 2) (by omega)]; exact h₂.mono_mem hm⟩
  | reject => trivial
  | trivial => trivial
  | gramGraph => trivial
  | stars => trivial

/-- Raising the bound keeps a branch record valid. -/
theorem BranchAt.mono {n n' w : ℕ} {m : ℕ → ℕ} {p f f' : ℕ} {b : Algorithm.Branch n n'}
    (h : BranchAt w m p b f) (hf : f ≤ f') : BranchAt w m p b f' := by
  obtain ⟨hp, ht, hc⟩ := h
  refine ⟨by omega, ht, ?_⟩
  cases b with
  | cut3 W W' => exact ⟨Proj.vecListAt_mono hc.1 hf, Proj.vecListAt_mono hc.2 hf⟩
  | cut4 W W' => exact ⟨Proj.vecListAt_mono hc.1 hf, Proj.vecListAt_mono hc.2 hf⟩
  | reject => trivial
  | trivial => trivial
  | gramGraph => trivial
  | stars => trivial

/-- A branch record is valid for any bound equal to a valid one. -/
theorem BranchAt.of_frontier_eq {n n' w : ℕ} {m : ℕ → ℕ} {p f f' : ℕ}
    {b : Algorithm.Branch n n'} (h : BranchAt w m p b f) (hf : f = f') : BranchAt w m p b f' :=
  hf ▸ h

/-- **The record of a branch.** If the cells `f`, `f + 1`, `f + 2` of `m'` hold the tag of `b` and
two pointers, which for the cut branches `cut3 W W'`, `cut4 W W'` point to lists `W`, `W'` valid in
`m` below `f`, and `m'` agrees with `m` below `f`, then `m'` holds the branch `b` at `f`. -/
theorem branchAt_of_cells {n n' w : ℕ} {m m' : ℕ → ℕ} {f pW pW' : ℕ} {b : Algorithm.Branch n n'}
    (h0 : m' f = tagOf b) (h1 : m' (f + 1) = pW) (h2 : m' (f + 2) = pW')
    (hm : ∀ a < f, m' a = m a)
    (hcut : ∀ W W', (b = .cut3 W W' ∨ b = .cut4 W W') →
      VecListAt w m pW W.get f ∧ VecListAt w m pW' W'.get f) :
    BranchAt w m' f b (f + 3) := by
  refine ⟨by omega, h0, ?_⟩
  cases b with
  | cut3 W W' =>
    obtain ⟨k₁, k₂⟩ := hcut W W' (Or.inl rfl)
    exact ⟨by rw [h1]; exact Proj.vecListAt_mono (k₁.mono_mem hm) (by omega),
      by rw [h2]; exact Proj.vecListAt_mono (k₂.mono_mem hm) (by omega)⟩
  | cut4 W W' =>
    obtain ⟨k₁, k₂⟩ := hcut W W' (Or.inr rfl)
    exact ⟨by rw [h1]; exact Proj.vecListAt_mono (k₁.mono_mem hm) (by omega),
      by rw [h2]; exact Proj.vecListAt_mono (k₂.mono_mem hm) (by omega)⟩
  | reject => trivial
  | trivial => trivial
  | gramGraph => trivial
  | stars => trivial

/-- **The tag of `selectBranchF`**, from the lengths: reject a mismatch of the alternatives; Step 5
if both cuts vanish; reject a mismatch of the cut ranks; Step 3 if `⌊d/3⌋ < min(|W|, d − |W|)`
(that is, `d < 3 min(|W|, d − |W|)`), and Step 4 otherwise. -/
theorem tagOf_selectBranchF {n n' : ℕ} (d : ℕ) (W : List (Algorithm.Vec n))
    (W' : List (Algorithm.Vec n')) :
    tagOf (Algorithm.selectBranchF d W W') =
      if (0 < W.length ↔ 0 < W'.length) then
        (if W.length = 0 then 5 else if W.length = W'.length then
          (if d / 3 < min W.length (d - W.length) then 3 else 4) else 0)
      else 0 := by
  unfold Algorithm.selectBranchF
  have key : d < 3 * min W.length (d - W.length) ↔ d / 3 < min W.length (d - W.length) := by
    rw [Nat.div_lt_iff_lt_mul (by norm_num), Nat.mul_comm]
  by_cases h1 : (0 < W.length ↔ 0 < W'.length)
  · rw [ite_eq_left h1, ite_eq_right (not_not.2 h1)]
    by_cases h2 : W.length = 0
    · rw [ite_eq_left h2, ite_eq_left h2]; rfl
    · rw [ite_eq_right h2, ite_eq_right h2]
      by_cases h3 : W.length = W'.length
      · rw [ite_eq_left h3, ite_eq_right (not_not.2 h3)]
        by_cases h4 : d / 3 < min W.length (d - W.length)
        · rw [ite_eq_left h4, ite_eq_left (key.2 h4)]; rfl
        · rw [ite_eq_right h4, ite_eq_right (fun h => h4 (key.1 h))]; rfl
      · rw [ite_eq_right h3, ite_eq_left h3]; rfl
  · rw [ite_eq_right h1, ite_eq_left h1]; rfl

/-- In the cut branches, `selectBranchF` returns its arguments. -/
theorem eq_of_selectBranchF_eq_cut {n n' : ℕ} {d : ℕ} {W V : List (Algorithm.Vec n)}
    {W' V' : List (Algorithm.Vec n')}
    (h : Algorithm.selectBranchF d W W' = .cut3 V V' ∨
      Algorithm.selectBranchF d W W' = .cut4 V V') : V = W ∧ V' = W' := by
  rcases h with h | h
  · exact Algorithm.eq_of_selectBranchF_eq_cut3 h
  · exact Algorithm.eq_of_selectBranchF_eq_cut4 h

/-! ### The selection of Step 2: `selectBranchF` -/

namespace SelectBranchW

/-- The dimension `d` (preserved). -/
abbrev dd : Fin 16 := 0
/-- The address of the list `W` (preserved). -/
abbrev pw : Fin 16 := 1
/-- The address of the list `W'` (preserved). -/
abbrev pw' : Fin 16 := 2
/-- The frontier. -/
abbrev frontier : Fin 16 := 3
/-- The result: the address of the branch record, the initial frontier. -/
abbrev res : Fin 16 := 4
/-- Constant zero. -/
abbrev zero : Fin 16 := 5
/-- Constant one. -/
abbrev one : Fin 16 := 6
/-- Constant three. -/
abbrev three : Fin 16 := 7
/-- The length `|W|`. -/
abbrev a : Fin 16 := 8
/-- The length `|W'|`. -/
abbrev b : Fin 16 := 9
/-- `1` if `0 < |W|`, else `0`. -/
abbrev ta : Fin 16 := 10
/-- `1` if `0 < |W'|`, else `0`. -/
abbrev tb : Fin 16 := 11
/-- `min(|W|, d − |W|)`. -/
abbrev e : Fin 16 := 12
/-- The tag of the branch. -/
abbrev tag : Fin 16 := 13
/-- Scratch. -/
abbrev t : Fin 16 := 14
/-- `⌊d / 3⌋`. -/
abbrev q : Fin 16 := 15

/-- The tag of `selectBranchF d W W'`, from the lengths `|W| = *pw` and `|W'| = *pw'`. -/
def tagCode : Code .standard 16 := ram[
  zero ← #0; one ← #1; three ← #3; a ← *pw; b ← *pw';
  if zero < a then [ ta ← #1 ] else [ ta ← #0 ];
  if zero < b then [ tb ← #1 ] else [ tb ← #0 ];
  if ta = tb then [
    if a = zero then [ tag ← #5 ] else [
      if a = b then [
        e ← dd - a;
        if a < e then [ e ← a ] else [ e ← e ];
        q ← dd / three;
        if q < e then [ tag ← #3 ] else [ tag ← #4 ] ]
      else [ tag ← #0 ] ] ]
  else [ tag ← #0 ] ]

/-- The record `tag, pw, pw'` of the branch at the frontier. -/
def writeCode : Code .standard 16 := ram[
  one ← #1; res ← frontier; *res ← tag; t ← res + one; *t ← pw; t ← t + one; *t ← pw';
  t ← t + one; frontier ← t ]

/-- **The selection of Step 2** (`selectBranchF`): the tag from the lengths, then the record. -/
def program : Code .standard 16 := ram[ ⟪tagCode⟫; ⟪writeCode⟫ ]

/-- **The record of a branch.** With `tag = tagOf b` and, for the cut branches `cut3 W W'`,
`cut4 W W'`, the lists `W`, `W'` at `pw`, `pw'` below the frontier `f`, `writeCode` writes the
branch `b` at `f` (`BranchAt`) and advances the frontier to `f + 3`. -/
theorem writeCode_exec {w : ℕ} (x : Data 16) {n n' : ℕ} {β : Algorithm.Branch n n'} {f : ℕ}
    (htag : x.regs tag = tagOf β) (hf : x.regs frontier = f)
    (hcut : ∀ W W', (β = .cut3 W W' ∨ β = .cut4 W W') →
      VecListAt w x.mem (x.regs pw) W.get f ∧ VecListAt w x.mem (x.regs pw') W'.get f)
    (hfit : Fits w (f + 3)) :
    ∃ y, ExecWithin w writeCode x y 9 ∧ y.regs res = f ∧ BranchAt w y.mem f β (y.regs frontier) ∧
      y.regs frontier = f + 3 ∧ (∀ a < f, y.mem a = x.mem a) ∧
      ∀ r : Fin 16, r ≠ one → r ≠ res → r ≠ t → r ≠ frontier → y.regs r = x.regs r := by
  have h1 : Fits w 1 := hfit.of_le (by omega)
  have hf1 : Fits w (f + 1) := hfit.of_le (by omega)
  have hf2 : Fits w (f + 1 + 1) := hfit.of_le (by omega)
  have hf3 : Fits w (f + 1 + 1 + 1) := hfit.of_le (by omega)
  unfold writeCode
  wram_exec [hf]
  refine ⟨by wram_simp, BranchAt.of_frontier_eq (f := f + 3) ?_ (by wram_simp),
    by wram_simp, fun a ha => by wram_simp, fun r h₁ h₂ h₃ h₄ => by wram_simp⟩
  refine branchAt_of_cells (m := x.mem) (pW := x.regs pw) (pW' := x.regs pw') ?_ ?_ ?_
    (fun a ha => by wram_simp) hcut
  · wram_simp; exact htag
  · wram_simp
  · wram_simp

/-- The instruction bound of `tagCode`. -/
def tagTime : ℕ := 30

/-- **The tag of the selection.** With `d` in `dd` and lists `W`, `W'` at `pw`, `pw'` below the
frontier, `tagCode` leaves `tagOf (selectBranchF d W W')` in `tag`; memory is unchanged. -/
theorem tagCode_exec {w : ℕ} (x : Data 16) {n n' : ℕ} {W : List (Algorithm.Vec n)}
    {W' : List (Algorithm.Vec n')} {d f : ℕ} (hd : x.regs dd = d)
    (hW : VecListAt w x.mem (x.regs pw) W.get f) (hW' : VecListAt w x.mem (x.regs pw') W'.get f)
    (hfit : Fits w (d + 5)) :
    ∃ y, ExecWithin w tagCode x y tagTime ∧
      y.regs tag = tagOf (Algorithm.selectBranchF d W W') ∧ y.mem = x.mem ∧
      y.regs dd = d ∧ y.regs pw = x.regs pw ∧ y.regs pw' = x.regs pw' ∧
      y.regs frontier = x.regs frontier := by
  have hA : x.mem (x.regs pw) = W.length := hW.2.1
  have hB : x.mem (x.regs pw') = W'.length := hW'.2.1
  have h1 : Fits w 1 := hfit.of_le (by omega)
  have h3 : Fits w 3 := hfit.of_le (by omega)
  have h4 : Fits w 4 := hfit.of_le (by omega)
  have h5 : Fits w 5 := hfit.of_le (by omega)
  have hd3 : Fits w (d / 3) := hfit.of_le (by omega)
  have hda : Fits w (d - W.length) := hfit.of_le (by omega)
  rw [tagOf_selectBranchF]
  unfold tagCode
  by_cases c1 : 0 < W.length <;> by_cases c2 : 0 < W'.length
  · -- both cuts nonzero
    have hiff : (0 < W.length ↔ 0 < W'.length) := ⟨fun _ => c2, fun _ => c1⟩
    have c3 : W.length ≠ 0 := by omega
    rw [ite_eq_left hiff, ite_eq_right c3]
    by_cases c4 : W.length = W'.length
    · rw [ite_eq_left c4]
      by_cases c5 : W.length < d - W.length
      · rw [show min W.length (d - W.length) = W.length by omega]
        by_cases c6 : d / 3 < W.length
        · rw [ite_eq_left c6]
          wram_exec [hA, hB, c1, c2, c3, c4, c5, c6, hd]
          exact ⟨by wram_simp, by wram_simp, by wram_simp [hd], by wram_simp, by wram_simp,
            by wram_simp⟩
        · rw [ite_eq_right c6]
          wram_exec [hA, hB, c1, c2, c3, c4, c5, c6, hd]
          exact ⟨by wram_simp, by wram_simp, by wram_simp [hd], by wram_simp, by wram_simp,
            by wram_simp⟩
      · rw [show min W.length (d - W.length) = d - W.length by omega]
        by_cases c6 : d / 3 < d - W.length
        · rw [ite_eq_left c6]
          wram_exec [hA, hB, c1, c2, c3, c4, c5, c6, hd]
          exact ⟨by wram_simp, by wram_simp, by wram_simp [hd], by wram_simp, by wram_simp,
            by wram_simp⟩
        · rw [ite_eq_right c6]
          wram_exec [hA, hB, c1, c2, c3, c4, c5, c6, hd]
          exact ⟨by wram_simp, by wram_simp, by wram_simp [hd], by wram_simp, by wram_simp,
            by wram_simp⟩
    · rw [ite_eq_right c4]
      wram_exec [hA, hB, c1, c2, c3, c4, hd]
      exact ⟨by wram_simp, by wram_simp, by wram_simp [hd], by wram_simp, by wram_simp,
        by wram_simp⟩
  · -- only `W` nonzero: a mismatch of the alternatives
    have hiff : ¬(0 < W.length ↔ 0 < W'.length) := fun h => c2 (h.1 c1)
    rw [ite_eq_right hiff]
    wram_exec [hA, hB, c1, c2, hd]
    exact ⟨by wram_simp, by wram_simp, by wram_simp [hd], by wram_simp, by wram_simp, by wram_simp⟩
  · -- only `W'` nonzero: a mismatch of the alternatives
    have hiff : ¬(0 < W.length ↔ 0 < W'.length) := fun h => c1 (h.2 c2)
    rw [ite_eq_right hiff]
    wram_exec [hA, hB, c1, c2, hd]
    exact ⟨by wram_simp, by wram_simp, by wram_simp [hd], by wram_simp, by wram_simp, by wram_simp⟩
  · -- both cuts vanish: Step 5
    have hiff : (0 < W.length ↔ 0 < W'.length) := ⟨fun h => absurd h c1, fun h => absurd h c2⟩
    have c3 : W.length = 0 := by omega
    rw [ite_eq_left hiff, ite_eq_left c3]
    wram_exec [hA, hB, c1, c2, c3, hd]
    exact ⟨by wram_simp, by wram_simp, by wram_simp [hd], by wram_simp, by wram_simp, by wram_simp⟩

/-- The instruction bound of the selection. -/
def time : ℕ := tagTime + 9

/-- **The selection of Step 2 on the word RAM** (`selectBranchF`). With `d` in `dd` and the lists
`W`, `W'` at `pw`, `pw'` below the frontier `f`, and `f + 3`, `d + 5` fitting a word, the program
writes the branch `selectBranchF d W W'` at `f` (`BranchAt`: the tag, and in Steps 3 and 4 the
pointers to `W` and `W'`) and advances the frontier to `f + 3`, within `time` instructions. -/
theorem exec {w : ℕ} (x : Data 16) {n n' : ℕ} {W : List (Algorithm.Vec n)}
    {W' : List (Algorithm.Vec n')} {d f : ℕ} (hd : x.regs dd = d) (hf : x.regs frontier = f)
    (hW : VecListAt w x.mem (x.regs pw) W.get f) (hW' : VecListAt w x.mem (x.regs pw') W'.get f)
    (hfit : Fits w (f + 3)) (hd5 : Fits w (d + 5)) :
    ∃ y, ExecWithin w program x y time ∧ y.regs res = f ∧
      BranchAt w y.mem f (Algorithm.selectBranchF d W W') (y.regs frontier) ∧
      y.regs frontier = f + 3 ∧ (∀ a < f, y.mem a = x.mem a) ∧ y.regs dd = d ∧
      y.regs pw = x.regs pw ∧ y.regs pw' = x.regs pw' := by
  unfold program
  refine WP.exists_execWithin (WP.seq ?_)
  wram_call (tagCode_exec x hd hW hW' hd5) with
    y₁ ⟨htag₁, hmem₁, hd₁, hpw₁, hpw'₁, hfr₁⟩
  wram_call (writeCode_exec y₁ (β := Algorithm.selectBranchF d W W') (f := f) htag₁
    (by rw [hfr₁, hf])
    (fun V V' hV => by
      obtain ⟨rfl, rfl⟩ := eq_of_selectBranchF_eq_cut hV
      rw [hmem₁, hpw₁, hpw'₁]
      exact ⟨hW, hW'⟩)
    (hfit.of_le (by omega))) with
    y₂ ⟨hres₂, hB₂, hfr₂, hmem₂, hregs₂⟩
  refine ⟨by unfold time; omega, hres₂, hB₂, hfr₂, fun a ha => by rw [hmem₂ a ha, hmem₁], ?_, ?_,
    ?_⟩
  · rw [hregs₂ dd (by decide) (by decide) (by decide) (by decide), hd₁]
  · rw [hregs₂ pw (by decide) (by decide) (by decide) (by decide), hpw₁]
  · rw [hregs₂ pw' (by decide) (by decide) (by decide) (by decide), hpw'₁]

/-- **The selection of Step 2 on renamed registers.** -/
theorem exec_rename {r w : ℕ} (g : Fin 16 → Fin r) (hg : g.Injective) (x : Data r) {n n' : ℕ}
    {W : List (Algorithm.Vec n)} {W' : List (Algorithm.Vec n')} {d f : ℕ}
    (hd : x.regs (g dd) = d) (hf : x.regs (g frontier) = f)
    (hW : VecListAt w x.mem (x.regs (g pw)) W.get f)
    (hW' : VecListAt w x.mem (x.regs (g pw')) W'.get f)
    (hfit : Fits w (f + 3)) (hd5 : Fits w (d + 5)) :
    ∃ y, ExecWithin w (program.rename g) x y time ∧ y.regs (g res) = f ∧
      BranchAt w y.mem f (Algorithm.selectBranchF d W W') (y.regs (g frontier)) ∧
      y.regs (g frontier) = f + 3 ∧ (∀ a < f, y.mem a = x.mem a) ∧ y.regs (g dd) = d ∧
      y.regs (g pw) = x.regs (g pw) ∧ y.regs (g pw') = x.regs (g pw') ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec (x.comap g) hd hf hW hW' hfit hd5)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, hframe⟩

/-- **The record of a branch on renamed registers** (`writeCode_exec`). -/
theorem writeCode_exec_rename {r w : ℕ} (g : Fin 16 → Fin r) (hg : g.Injective) (x : Data r)
    {n n' : ℕ} {β : Algorithm.Branch n n'} {f : ℕ}
    (htag : x.regs (g tag) = tagOf β) (hf : x.regs (g frontier) = f)
    (hcut : ∀ W W', (β = .cut3 W W' ∨ β = .cut4 W W') →
      VecListAt w x.mem (x.regs (g pw)) W.get f ∧ VecListAt w x.mem (x.regs (g pw')) W'.get f)
    (hfit : Fits w (f + 3)) :
    ∃ y, ExecWithin w (writeCode.rename g) x y 9 ∧ y.regs (g res) = f ∧
      BranchAt w y.mem f β (y.regs (g frontier)) ∧ y.regs (g frontier) = f + 3 ∧
      (∀ a < f, y.mem a = x.mem a) ∧ ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, -⟩, hframe⟩ :=
    ExecWithin.rename_post hg (writeCode_exec (x.comap g) htag hf hcut hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, hframe⟩

end SelectBranchW

/-! ### The window test of Step 1: `window |X| < largeShellCutoff D` -/

/-- **Ceiling-logarithm loop.** On distinct registers, from `e = 1`, `k = 0` and `t = T`, the loop
`while e < t do [e ← e + e; k ← k + one]` leaves `k = ⌈log₂ T⌉` (`Nat.clog 2 T`) within
`4 ⌈log₂ T⌉ + 2` instructions; memory and the other registers are unchanged. -/
theorem clogLoop_exec {r w : ℕ} {one e k t : Fin r} (h1e : one ≠ e) (h1k : one ≠ k)
    (hek : e ≠ k) (hte : t ≠ e) (htk : t ≠ k) {x : Data r} {T : ℕ}
    (hone : x.regs one = 1) (he : x.regs e = 1) (hk : x.regs k = 0) (ht : x.regs t = T)
    (hT : Fits w (2 * T + 1)) :
    ∃ y, ExecWithin w (.loop (.lt e t) ram[ e ← e + e; k ← k + one ]) x y
        (4 * Nat.clog 2 T + 2) ∧
      y.regs k = Nat.clog 2 T ∧ y.mem = x.mem ∧ ∀ q, q ≠ e → q ≠ k → y.regs q = x.regs q := by
  obtain ⟨y, hy, ⟨g1, gt, ge, gk, gm, gq⟩, hc⟩ := ExecWithin.loop_invariant (w := w)
    (cond := .lt e t) (body := ram[ e ← e + e; k ← k + one ])
    (fun y => y.regs one = 1 ∧ y.regs t = T ∧ y.regs e = 2 ^ y.regs k ∧
      y.regs k ≤ Nat.clog 2 T ∧ y.mem = x.mem ∧ ∀ q, q ≠ e → q ≠ k → y.regs q = x.regs q)
    (fun y => Nat.clog 2 T - y.regs k) (T := 2)
    (by
      intro y ⟨g1, gt, ge, gk, gm, gq⟩ hcond
      have hlt : 2 ^ y.regs k < T := by simpa [Cond.holds_lt, ge, gt] using hcond
      have hkc : y.regs k < Nat.clog 2 T := (Nat.lt_clog_iff_pow_lt (by norm_num)).2 hlt
      have hkT : y.regs k < 2 ^ y.regs k := Nat.lt_two_pow_self
      have hpow : 2 ^ y.regs k + 2 ^ y.regs k = 2 ^ (y.regs k + 1) := by rw [pow_succ]; ring
      have hfe : Fits w (2 ^ y.regs k + 2 ^ y.regs k) := hT.of_le (by omega)
      have hfk : Fits w (y.regs k + 1) := hT.of_le (by omega)
      refine WP.exists_execWithin ?_
      wram_exec [ge, g1]
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, fun q h₁ h₂ => ?_⟩, ?_⟩
      · wram_simp; exact g1
      · wram_simp; exact gt
      · wram_simp; exact hpow
      · wram_simp; omega
      · wram_simp; exact gm
      · wram_simp; exact gq q h₁ h₂
      · wram_simp; omega)
    ⟨hone, ht, by rw [he, hk, pow_zero], by rw [hk]; omega, rfl, fun _ _ _ => rfl⟩
  have hle : T ≤ 2 ^ y.regs k := by
    simp only [Cond.holds_lt, ge, gt, not_lt] at hc
    exact hc
  have hk' : y.regs k = Nat.clog 2 T := le_antisymm gk (Nat.clog_le_of_le_pow hle)
  refine ⟨y, hy.mono (by rw [hk]; omega), hk', gm, gq⟩

/-- `b < k³` exactly when `⌊⌊b / k⌋ / k⌋ < k` (both fail for `k = 0`). -/
theorem lt_cube_iff_div_div_lt (b k : ℕ) : b < k ^ 3 ↔ b / k / k < k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · rw [Nat.div_lt_iff_lt_mul hk, Nat.div_lt_iff_lt_mul hk]
    constructor <;> intro h <;> nlinarith [h]

namespace GateW

/-- The number `A` of points (preserved). -/
abbrev len : Fin 12 := 0
/-- The block parameter `D` (preserved). -/
abbrev dd : Fin 12 := 1
/-- The result: `1` if `window A < largeShellCutoff D`, else `0`. -/
abbrev res : Fin 12 := 2
/-- Constant one. -/
abbrev one : Fin 12 := 3
/-- Constant two. -/
abbrev two : Fin 12 := 4
/-- The quotient being halved. -/
abbrev v : Fin 12 := 5
/-- The logarithm being counted. -/
abbrev l : Fin 12 := 6
/-- The counter of the doubling loops. -/
abbrev k : Fin 12 := 7
/-- The window `2^{⌊log₂ ⌊log₂ A⌋⌋}`. -/
abbrev b : Fin 12 := 8
/-- Constant eight. -/
abbrev c : Fin 12 := 9
/-- `2 D`, then scratch. -/
abbrev t : Fin 12 := 10
/-- The running power of two. -/
abbrev e : Fin 12 := 11

/-- **The window test** `window A < largeShellCutoff D = max(8, ⌈log₂ 2D⌉³)` of Step 1: the window
by two halving loops and a doubling loop (as in `ShellQuotaW`), `⌈log₂ 2D⌉` by a doubling loop,
and the comparison with the cube through two divisions (`lt_cube_iff_div_div_lt`). -/
def program : Code .standard 12 := ram[
  one ← #1; two ← #2; v ← len; l ← #0;
  while one < v do [ v ← v / two; l ← l + one ];
  v ← l; l ← #0;
  while one < v do [ v ← v / two; l ← l + one ];
  b ← #1; k ← #0;
  while k < l do [ b ← b + b; k ← k + one ];
  t ← dd + dd; e ← #1; k ← #0;
  while e < t do [ e ← e + e; k ← k + one ];
  c ← #8;
  if b < c then [ res ← #1 ] else [
    t ← b / k; t ← t / k;
    if t < k then [ res ← #1 ] else [ res ← #0 ] ] ]

/-- The instruction bound, for `A` points and the block parameter `D`. -/
def time (A D : ℕ) : ℕ :=
  4 * Nat.log 2 A + 8 * Nat.log 2 (Nat.log 2 A) + 4 * Nat.clog 2 (2 * D) + 40

/-- **The window test.** From `A` in `len` and `D` in `dd`, the program leaves `1` in `res` if
`window A < largeShellCutoff D` and `0` otherwise; memory and `len`, `dd` are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 12) {A D : ℕ} (hlen : x.regs len = A)
    (hd : x.regs dd = D) (hA : Fits w (A + 1)) (hD : Fits w (4 * D + 8)) :
    ∃ y, ExecWithin w program x y (time A D) ∧
      y.regs res = (if window A < largeShellCutoff D then 1 else 0) ∧ y.mem = x.mem ∧
      y.regs len = A ∧ y.regs dd = D := by
  have h1 : Fits w 1 := fits_one (by omega)
  have h2 : Fits w 2 := (fits_self w).of_le hw
  have h8 : Fits w 8 := hD.of_le (by omega)
  have hD2 : Fits w (D + D) := hD.of_le (by omega)
  have hL1 : Nat.log 2 A ≤ A := by
    rcases Nat.eq_zero_or_pos A with h | h
    · simp [h]
    · exact (Nat.log_lt_self 2 h.ne').le
  have hH : 2 ^ Nat.log 2 (Nat.log 2 A) ≤ A + 1 := by
    rcases Nat.eq_zero_or_pos (Nat.log 2 A) with h | h
    · rw [h]; simp
    · exact (Nat.pow_log_le_self 2 h.ne').trans (by omega)
  have hfH : Fits w (2 ^ Nat.log 2 (Nat.log 2 A)) := hA.of_le hH
  unfold program
  wram_exec [hlen]
  refine WP.name fun x₁ hx₁ => ?_
  obtain ⟨y₁, hrun₁, hl₁, hm₁, hq₁⟩ := ShellW.log2Loop_exec (w := w) (x := x₁) (one := one)
    (two := two) (v := v) (l := l) (A := A) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by subst hx₁; wram_simp) (by subst hx₁; wram_simp)
    (by subst hx₁; wram_simp [hlen]) (by subst hx₁; wram_simp) hA
  refine WP.of_execWithin hrun₁ ?_
  have y₁one : y₁.regs one = 1 := by
    rw [hq₁ one (by decide) (by decide)]; subst hx₁; wram_simp
  have y₁two : y₁.regs two = 2 := by
    rw [hq₁ two (by decide) (by decide)]; subst hx₁; wram_simp
  have y₁len : y₁.regs len = A := by
    rw [hq₁ len (by decide) (by decide)]; subst hx₁; wram_simp [hlen]
  have y₁dd : y₁.regs dd = D := by
    rw [hq₁ dd (by decide) (by decide)]; subst hx₁; wram_simp [hd]
  wram_exec [hl₁]
  refine WP.name fun x₂ hx₂ => ?_
  obtain ⟨y₂, hrun₂, hl₂, hm₂, hq₂⟩ := ShellW.log2Loop_exec (w := w) (x := x₂) (one := one)
    (two := two) (v := v) (l := l) (A := Nat.log 2 A) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by subst hx₂; wram_simp [y₁one]) (by subst hx₂; wram_simp [y₁two])
    (by subst hx₂; wram_simp) (by subst hx₂; wram_simp) (hA.of_le (by omega))
  refine WP.of_execWithin hrun₂ ?_
  have y₂one : y₂.regs one = 1 := by
    rw [hq₂ one (by decide) (by decide)]; subst hx₂; wram_simp [y₁one]
  have y₂len : y₂.regs len = A := by
    rw [hq₂ len (by decide) (by decide)]; subst hx₂; wram_simp [y₁len]
  have y₂dd : y₂.regs dd = D := by
    rw [hq₂ dd (by decide) (by decide)]; subst hx₂; wram_simp [y₁dd]
  wram_exec []
  refine WP.name fun x₃ hx₃ => ?_
  obtain ⟨y₃, hrun₃, hb₃, hm₃, hq₃⟩ := ShellW.pow2Loop_exec (w := w) (x := x₃) (one := one)
    (k := k) (e := l) (b := b) (E := Nat.log 2 (Nat.log 2 A)) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by subst hx₃; wram_simp [y₂one])
    (by subst hx₃; wram_simp) (by subst hx₃; wram_simp [hl₂]) (by subst hx₃; wram_simp) hfH
  refine WP.of_execWithin hrun₃ ?_
  have y₃one : y₃.regs one = 1 := by
    rw [hq₃ one (by decide) (by decide)]; subst hx₃; wram_simp [y₂one]
  have y₃len : y₃.regs len = A := by
    rw [hq₃ len (by decide) (by decide)]; subst hx₃; wram_simp [y₂len]
  have y₃dd : y₃.regs dd = D := by
    rw [hq₃ dd (by decide) (by decide)]; subst hx₃; wram_simp [y₂dd]
  wram_exec [y₃dd]
  refine WP.name fun x₄ hx₄ => ?_
  obtain ⟨y₄, hrun₄, hk₄, hm₄, hq₄⟩ := clogLoop_exec (w := w) (x := x₄) (one := one) (e := e)
    (k := k) (t := t) (T := D + D) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by subst hx₄; wram_simp [y₃one]) (by subst hx₄; wram_simp) (by subst hx₄; wram_simp)
    (by subst hx₄; wram_simp) (hD.of_le (by omega))
  refine WP.of_execWithin hrun₄ ?_
  have y₄b : y₄.regs b = window A := by
    rw [hq₄ b (by decide) (by decide)]; subst hx₄; wram_simp [hb₃]; rfl
  have y₄len : y₄.regs len = A := by
    rw [hq₄ len (by decide) (by decide)]; subst hx₄; wram_simp [y₃len]
  have y₄dd : y₄.regs dd = D := by
    rw [hq₄ dd (by decide) (by decide)]; subst hx₄; wram_simp [y₃dd]
  have hK : Nat.clog 2 (D + D) = Nat.clog 2 (2 * D) := by rw [two_mul]
  rw [hK] at hk₄
  have hcut : largeShellCutoff D = max 8 (Nat.clog 2 (2 * D) ^ 3) := rfl
  have hT : time A D = 4 * Nat.log 2 A + 8 * Nat.log 2 (Nat.log 2 A) +
      4 * Nat.clog 2 (2 * D) + 40 := rfl
  have hwA : window A ≤ A + 1 := hH
  have hdiv : window A / Nat.clog 2 (2 * D) ≤ A + 1 := (Nat.div_le_self _ _).trans hwA
  have hdiv2 : window A / Nat.clog 2 (2 * D) / Nat.clog 2 (2 * D) ≤ A + 1 :=
    (Nat.div_le_self _ _).trans hdiv
  have hf₁ : Fits w (window A / Nat.clog 2 (2 * D)) := hA.of_le hdiv
  have hf₂ : Fits w (window A / Nat.clog 2 (2 * D) / Nat.clog 2 (2 * D)) := hA.of_le hdiv2
  by_cases g1 : window A < 8
  · have hlt : window A < largeShellCutoff D := by rw [hcut]; exact lt_max_of_lt_left g1
    rw [ite_eq_left hlt]
    wram_exec [y₄b, g1]
    refine ⟨by wram_simp, ?_, by wram_simp [y₄len], by wram_simp [y₄dd]⟩
    simp only [Data.set_mem]
    rw [hm₄, hx₄]; simp only [Data.set_mem]
    rw [hm₃, hx₃]; simp only [Data.set_mem]
    rw [hm₂, hx₂]; simp only [Data.set_mem]
    rw [hm₁, hx₁]; simp only [Data.set_mem]
  · by_cases g2 : window A / Nat.clog 2 (2 * D) / Nat.clog 2 (2 * D) < Nat.clog 2 (2 * D)
    · have hlt : window A < largeShellCutoff D := by
        rw [hcut]; exact lt_max_of_lt_right ((lt_cube_iff_div_div_lt _ _).2 g2)
      rw [ite_eq_left hlt]
      wram_exec [y₄b, g1, hk₄, g2]
      refine ⟨by wram_simp, ?_, by wram_simp [y₄len], by wram_simp [y₄dd]⟩
      simp only [Data.set_mem]
      rw [hm₄, hx₄]; simp only [Data.set_mem]
      rw [hm₃, hx₃]; simp only [Data.set_mem]
      rw [hm₂, hx₂]; simp only [Data.set_mem]
      rw [hm₁, hx₁]; simp only [Data.set_mem]
    · have hlt : ¬window A < largeShellCutoff D := by
        rw [hcut, lt_max_iff]
        exact fun h => h.elim g1 fun h' => g2 ((lt_cube_iff_div_div_lt _ _).1 h')
      rw [ite_eq_right hlt]
      wram_exec [y₄b, g1, hk₄, g2]
      refine ⟨by wram_simp, ?_, by wram_simp [y₄len], by wram_simp [y₄dd]⟩
      simp only [Data.set_mem]
      rw [hm₄, hx₄]; simp only [Data.set_mem]
      rw [hm₃, hx₃]; simp only [Data.set_mem]
      rw [hm₂, hx₂]; simp only [Data.set_mem]
      rw [hm₁, hx₁]; simp only [Data.set_mem]

/-- **The window test on renamed registers.** -/
theorem exec_rename {r w : ℕ} (g : Fin 12 → Fin r) (hg : g.Injective) (hw : 2 ≤ w)
    (x : Data r) {A D : ℕ} (hlen : x.regs (g len) = A) (hd : x.regs (g dd) = D)
    (hA : Fits w (A + 1)) (hD : Fits w (4 * D + 8)) :
    ∃ y, ExecWithin w (program.rename g) x y (time A D) ∧
      y.regs (g res) = (if window A < largeShellCutoff D then 1 else 0) ∧ y.mem = x.mem ∧
      y.regs (g len) = A ∧ y.regs (g dd) = D ∧ ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hlen hd hA hD)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, hframe⟩

end GateW

/-! ### Steps 1–2 of `Shell_D`: `branchF` -/

namespace BranchW

variable {O : Algorithm.ShrunkSubspaceOracle}

/-- The bank of `CorrTableW` (registers `32, …, 171`). -/
def ctB (C : ShrunkSubspaceCode O) : Fin 140 → Fin (32 + (16 + (186 + C.r))) :=
  fun i => ⟨32 + i.val, by have := i.isLt; omega⟩

/-- The bank `ctB` is injective. -/
theorem ctB_injective (C : ShrunkSubspaceCode O) : (ctB C).Injective := fun a b h => by
  have := congrArg Fin.val h
  simp only [ctB] at this
  exact Fin.ext (by omega)

/-- The registers of the program (below the bank) are outside the bank `ctB`. -/
theorem ctB_ne (C : ShrunkSubspaceCode O) {j : Fin (32 + (16 + (186 + C.r)))} (hj : j.val < 32)
    (k : Fin 140) :
    ctB C k ≠ j := fun h => by
  have := congrArg Fin.val h
  simp only [ctB] at this
  omega

/-- The bank of `ThresholdW` (registers `32, …, 153`). -/
def thB (C : ShrunkSubspaceCode O) : Fin 122 → Fin (32 + (16 + (186 + C.r))) :=
  fun i => ⟨32 + i.val, by have := i.isLt; omega⟩

/-- The bank `thB` is injective. -/
theorem thB_injective (C : ShrunkSubspaceCode O) : (thB C).Injective := fun a b h => by
  have := congrArg Fin.val h
  simp only [thB] at this
  exact Fin.ext (by omega)

/-- The registers of the program (below the bank) are outside the bank `thB`. -/
theorem thB_ne (C : ShrunkSubspaceCode O) {j : Fin (32 + (16 + (186 + C.r)))} (hj : j.val < 32)
    (k : Fin 122) :
    thB C k ≠ j := fun h => by
  have := congrArg Fin.val h
  simp only [thB] at this
  omega

/-- The bank of `RatCmp` (registers `32, …, 108`). -/
def rcB (C : ShrunkSubspaceCode O) : Fin 77 → Fin (32 + (16 + (186 + C.r))) :=
  fun i => ⟨32 + i.val, by have := i.isLt; omega⟩

/-- The bank `rcB` is injective. -/
theorem rcB_injective (C : ShrunkSubspaceCode O) : (rcB C).Injective := fun a b h => by
  have := congrArg Fin.val h
  simp only [rcB] at this
  exact Fin.ext (by omega)

/-- The registers of the program (below the bank) are outside the bank `rcB`. -/
theorem rcB_ne (C : ShrunkSubspaceCode O) {j : Fin (32 + (16 + (186 + C.r)))} (hj : j.val < 32)
    (k : Fin 77) :
    rcB C k ≠ j := fun h => by
  have := congrArg Fin.val h
  simp only [rcB] at this
  omega

/-- The bank of `GateW` (registers `32, …, 43`). -/
def gtB (C : ShrunkSubspaceCode O) : Fin 12 → Fin (32 + (16 + (186 + C.r))) :=
  fun i => ⟨32 + i.val, by have := i.isLt; omega⟩

/-- The bank `gtB` is injective. -/
theorem gtB_injective (C : ShrunkSubspaceCode O) : (gtB C).Injective := fun a b h => by
  have := congrArg Fin.val h
  simp only [gtB] at this
  exact Fin.ext (by omega)

/-- The registers of the program (below the bank) are outside the bank `gtB`. -/
theorem gtB_ne (C : ShrunkSubspaceCode O) {j : Fin (32 + (16 + (186 + C.r)))} (hj : j.val < 32)
    (k : Fin 12) :
    gtB C k ≠ j := fun h => by
  have := congrArg Fin.val h
  simp only [gtB] at this
  omega

/-- The bank of `SelectBranchW` (registers `32, …, 47`). -/
def sbB (C : ShrunkSubspaceCode O) : Fin 16 → Fin (32 + (16 + (186 + C.r))) :=
  fun i => ⟨32 + i.val, by have := i.isLt; omega⟩

/-- The bank `sbB` is injective. -/
theorem sbB_injective (C : ShrunkSubspaceCode O) : (sbB C).Injective := fun a b h => by
  have := congrArg Fin.val h
  simp only [sbB] at this
  exact Fin.ext (by omega)

/-- The registers of the program (below the bank) are outside the bank `sbB`. -/
theorem sbB_ne (C : ShrunkSubspaceCode O) {j : Fin (32 + (16 + (186 + C.r)))} (hj : j.val < 32)
    (k : Fin 16) :
    sbB C k ≠ j := fun h => by
  have := congrArg Fin.val h
  simp only [sbB] at this
  omega

/-- The bank of `CutCoreW` (registers `32, …`). -/
def ccB (C : ShrunkSubspaceCode O) : Fin (16 + (186 + C.r)) → Fin (32 + (16 + (186 + C.r))) :=
  Fin.natAdd 32

/-- The bank `ccB` is injective. -/
theorem ccB_injective (C : ShrunkSubspaceCode O) : (ccB C).Injective := Fin.natAdd_injective _ _

/-- The registers of the program (below the bank) are outside the bank `ccB`. -/
theorem ccB_ne (C : ShrunkSubspaceCode O) {j : Fin (32 + (16 + (186 + C.r)))} (hj : j.val < 32)
    (k : Fin (16 + (186 + C.r))) : ccB C k ≠ j := fun h => by
  have := congrArg Fin.val h
  simp only [ccB, Fin.val_natAdd] at this
  omega

/-- Input: the block parameter `D` (preserved). -/
def dd (C : ShrunkSubspaceCode O) : Fin (32 + (16 + (186 + C.r))) := ⟨0, by omega⟩
/-- Input: the address of the Gram matrix `G` (preserved). -/
def pg (C : ShrunkSubspaceCode O) : Fin (32 + (16 + (186 + C.r))) := ⟨1, by omega⟩
/-- Input: the address of the Gram matrix `G'` (preserved). -/
def pg' (C : ShrunkSubspaceCode O) : Fin (32 + (16 + (186 + C.r))) := ⟨2, by omega⟩
/-- Input: the address of the point list `X` (preserved). -/
def pv (C : ShrunkSubspaceCode O) : Fin (32 + (16 + (186 + C.r))) := ⟨3, by omega⟩
/-- Input: the address of the point list `X'` (preserved). -/
def pv' (C : ShrunkSubspaceCode O) : Fin (32 + (16 + (186 + C.r))) := ⟨4, by omega⟩
/-- Input: the address of the squared radius `ρ²` (preserved). -/
def pr (C : ShrunkSubspaceCode O) : Fin (32 + (16 + (186 + C.r))) := ⟨5, by omega⟩
/-- Input: the address of the squared radius `ρ'²` (preserved). -/
def pr' (C : ShrunkSubspaceCode O) : Fin (32 + (16 + (186 + C.r))) := ⟨6, by omega⟩
/-- Input: the address of the integral basis `spanBasis H X` (preserved). -/
def pb (C : ShrunkSubspaceCode O) : Fin (32 + (16 + (186 + C.r))) := ⟨7, by omega⟩
/-- Input: the address of the integral basis `spanBasis H X'` (preserved). -/
def pb' (C : ShrunkSubspaceCode O) : Fin (32 + (16 + (186 + C.r))) := ⟨8, by omega⟩
/-- The radix (preserved). -/
def beta (C : ShrunkSubspaceCode O) : Fin (32 + (16 + (186 + C.r))) := ⟨9, by omega⟩
/-- The half width `w / 2` (preserved). -/
def half (C : ShrunkSubspaceCode O) : Fin (32 + (16 + (186 + C.r))) := ⟨10, by omega⟩
/-- The frontier. -/
def frontier (C : ShrunkSubspaceCode O) : Fin (32 + (16 + (186 + C.r))) := ⟨11, by omega⟩
/-- Output: the address of the branch record. -/
def res (C : ShrunkSubspaceCode O) : Fin (32 + (16 + (186 + C.r))) := ⟨12, by omega⟩
/-- Constant one. -/
def one (C : ShrunkSubspaceCode O) : Fin (32 + (16 + (186 + C.r))) := ⟨13, by omega⟩
/-- Constant two. -/
def two (C : ShrunkSubspaceCode O) : Fin (32 + (16 + (186 + C.r))) := ⟨14, by omega⟩
/-- The number `|X|` of points. -/
def aA (C : ShrunkSubspaceCode O) : Fin (32 + (16 + (186 + C.r))) := ⟨15, by omega⟩
/-- The number `|X'|` of points. -/
def aA' (C : ShrunkSubspaceCode O) : Fin (32 + (16 + (186 + C.r))) := ⟨16, by omega⟩
/-- The dimension `|spanBasis H X|`. -/
def dl (C : ShrunkSubspaceCode O) : Fin (32 + (16 + (186 + C.r))) := ⟨17, by omega⟩
/-- The dimension `|spanBasis H X'|`. -/
def dl' (C : ShrunkSubspaceCode O) : Fin (32 + (16 + (186 + C.r))) := ⟨18, by omega⟩
/-- The address of the correlation table of `X`. -/
def ptab (C : ShrunkSubspaceCode O) : Fin (32 + (16 + (186 + C.r))) := ⟨19, by omega⟩
/-- The address of the threshold of `X`. -/
def pthr (C : ShrunkSubspaceCode O) : Fin (32 + (16 + (186 + C.r))) := ⟨20, by omega⟩
/-- The address of the correlation table of `X'`. -/
def ptab' (C : ShrunkSubspaceCode O) : Fin (32 + (16 + (186 + C.r))) := ⟨21, by omega⟩
/-- The address of the threshold of `X'`. -/
def pthr' (C : ShrunkSubspaceCode O) : Fin (32 + (16 + (186 + C.r))) := ⟨22, by omega⟩
/-- The address of the cut basis `W`. -/
def pw (C : ShrunkSubspaceCode O) : Fin (32 + (16 + (186 + C.r))) := ⟨23, by omega⟩
/-- The address of the cut basis `W'`. -/
def pw' (C : ShrunkSubspaceCode O) : Fin (32 + (16 + (186 + C.r))) := ⟨24, by omega⟩
/-- Scratch: the result of a comparison. -/
def t (C : ShrunkSubspaceCode O) : Fin (32 + (16 + (186 + C.r))) := ⟨25, by omega⟩

/-- The record of a branch with a constant tag `k` at the frontier (`SelectBranchW.writeCode`). -/
def writeTag (C : ShrunkSubspaceCode O) (k : ℕ) : Code .standard (32 + (16 + (186 + C.r))) :=
  .seq (.op (.const (sbB C SelectBranchW.tag) k)) <|
  .seq (.op (.copy (sbB C SelectBranchW.frontier) (frontier C))) <|
  .seq (SelectBranchW.writeCode.rename (sbB C)) <|
  .seq (.op (.copy (res C) (sbB C SelectBranchW.res))) <|
  .op (.copy (frontier C) (sbB C SelectBranchW.frontier))

/-- The selection of Step 2 at the frontier (`SelectBranchW.program`) on `d`, `W`, `W'`. -/
def selectCode (C : ShrunkSubspaceCode O) : Code .standard (32 + (16 + (186 + C.r))) :=
  .seq (.op (.copy (sbB C SelectBranchW.dd) (dl C))) <|
  .seq (.op (.copy (sbB C SelectBranchW.pw) (pw C))) <|
  .seq (.op (.copy (sbB C SelectBranchW.pw') (pw' C))) <|
  .seq (.op (.copy (sbB C SelectBranchW.frontier) (frontier C))) <|
  .seq (SelectBranchW.program.rename (sbB C)) <|
  .seq (.op (.copy (res C) (sbB C SelectBranchW.res))) <|
  .op (.copy (frontier C) (sbB C SelectBranchW.frontier))

/-- Lemma 7 on both sides (`CutCoreW`, calling the cited program of [FSG23] twice), then the
selection of Step 2. -/
def tail (C : ShrunkSubspaceCode O) : Code .standard (32 + (16 + (186 + C.r))) :=
  .seq (.op (.copy (ccB C (CutCoreW.pv C)) (pv C))) <|
  .seq (.op (.copy (ccB C (CutCoreW.pt C)) (ptab C))) <|
  .seq (.op (.copy (ccB C (CutCoreW.ps C)) (pthr C))) <|
  .seq (.op (.copy (ccB C (CutCoreW.pb C)) (pb C))) <|
  .seq (.op (.copy (ccB C (CutCoreW.beta C)) (beta C))) <|
  .seq (.op (.copy (ccB C (CutCoreW.half C)) (half C))) <|
  .seq (.op (.copy (ccB C (CutCoreW.frontier C)) (frontier C))) <|
  .seq ((CutCoreW.program C).rename (ccB C)) <|
  .seq (.op (.copy (pw C) (ccB C (CutCoreW.res C)))) <|
  .seq (.op (.copy (frontier C) (ccB C (CutCoreW.frontier C)))) <|
  .seq (.op (.copy (ccB C (CutCoreW.pv C)) (pv' C))) <|
  .seq (.op (.copy (ccB C (CutCoreW.pt C)) (ptab' C))) <|
  .seq (.op (.copy (ccB C (CutCoreW.ps C)) (pthr' C))) <|
  .seq (.op (.copy (ccB C (CutCoreW.pb C)) (pb' C))) <|
  .seq (.op (.copy (ccB C (CutCoreW.beta C)) (beta C))) <|
  .seq (.op (.copy (ccB C (CutCoreW.half C)) (half C))) <|
  .seq (.op (.copy (ccB C (CutCoreW.frontier C)) (frontier C))) <|
  .seq ((CutCoreW.program C).rename (ccB C)) <|
  .seq (.op (.copy (pw' C) (ccB C (CutCoreW.res C)))) <|
  .seq (.op (.copy (frontier C) (ccB C (CutCoreW.frontier C)))) <|
  selectCode C

/-- The correlation tables and thresholds of both sides, their comparison, and then `tail` or a
rejection. -/
def mid (C : ShrunkSubspaceCode O) : Code .standard (32 + (16 + (186 + C.r))) :=
  .seq (.op (.copy (ctB C CorrTableW.pg) (pg C))) <|
  .seq (.op (.copy (ctB C CorrTableW.pv) (pv C))) <|
  .seq (.op (.copy (ctB C CorrTableW.pr) (pr C))) <|
  .seq (.op (.copy (ctB C CorrTableW.beta) (beta C))) <|
  .seq (.op (.copy (ctB C CorrTableW.half) (half C))) <|
  .seq (.op (.copy (ctB C CorrTableW.frontier) (frontier C))) <|
  .seq (CorrTableW.program.rename (ctB C)) <|
  .seq (.op (.copy (ptab C) (ctB C CorrTableW.res))) <|
  .seq (.op (.copy (frontier C) (ctB C CorrTableW.frontier))) <|
  .seq (.op (.copy (thB C ThresholdW.pv) (pv C))) <|
  .seq (.op (.copy (thB C ThresholdW.pt) (ptab C))) <|
  .seq (.op (.copy (thB C ThresholdW.beta) (beta C))) <|
  .seq (.op (.copy (thB C ThresholdW.frontier) (frontier C))) <|
  .seq (ThresholdW.program.rename (thB C)) <|
  .seq (.op (.copy (pthr C) (thB C ThresholdW.res))) <|
  .seq (.op (.copy (frontier C) (thB C ThresholdW.frontier))) <|
  .seq (.op (.copy (ctB C CorrTableW.pg) (pg' C))) <|
  .seq (.op (.copy (ctB C CorrTableW.pv) (pv' C))) <|
  .seq (.op (.copy (ctB C CorrTableW.pr) (pr' C))) <|
  .seq (.op (.copy (ctB C CorrTableW.beta) (beta C))) <|
  .seq (.op (.copy (ctB C CorrTableW.half) (half C))) <|
  .seq (.op (.copy (ctB C CorrTableW.frontier) (frontier C))) <|
  .seq (CorrTableW.program.rename (ctB C)) <|
  .seq (.op (.copy (ptab' C) (ctB C CorrTableW.res))) <|
  .seq (.op (.copy (frontier C) (ctB C CorrTableW.frontier))) <|
  .seq (.op (.copy (thB C ThresholdW.pv) (pv' C))) <|
  .seq (.op (.copy (thB C ThresholdW.pt) (ptab' C))) <|
  .seq (.op (.copy (thB C ThresholdW.beta) (beta C))) <|
  .seq (.op (.copy (thB C ThresholdW.frontier) (frontier C))) <|
  .seq (ThresholdW.program.rename (thB C)) <|
  .seq (.op (.copy (pthr' C) (thB C ThresholdW.res))) <|
  .seq (.op (.copy (frontier C) (thB C ThresholdW.frontier))) <|
  .seq (.op (.copy (rcB C RatArith.pa) (pthr C))) <|
  .seq (.op (.copy (rcB C RatArith.pb) (pthr' C))) <|
  .seq (.op (.copy (rcB C RatArith.beta) (beta C))) <|
  .seq (.op (.copy (rcB C RatArith.frontier) (frontier C))) <|
  .seq (RatCmp.program.rename (rcB C)) <|
  .seq (.op (.copy (t C) (rcB C RatArith.ord))) <|
  .branch (.eq (t C) (one C)) (tail C) (writeTag C 0)

/-- **Steps 1–2 of `Shell_D(X, X')`** (`branchF`), in the order of the tests of Level F: the
cardinalities (reject, or `trivial` for `|X| ≤ 1`), the dimensions `|spanBasis H X|`, the squared
radii (`RatCmp`), the window test (`GateW`; `gramGraph`), then `mid`: the thresholds and, if they
agree, Lemma 7 on both sides and the selection of Step 2. Each outcome writes a branch record. -/
def program (C : ShrunkSubspaceCode O) : Code .standard (32 + (16 + (186 + C.r))) :=
  .seq (.op (.const (one C) 1)) <|
  .seq (.op (.const (two C) 2)) <|
  .seq (.op (.load (aA C) (pv C))) <|
  .seq (.op (.load (aA' C) (pv' C))) <|
  .branch (.eq (aA C) (aA' C))
    (.branch (.lt (aA C) (two C)) (writeTag C 1)
      (.seq (.op (.load (dl C) (pb C))) <|
       .seq (.op (.load (dl' C) (pb' C))) <|
       .branch (.eq (dl C) (dl' C))
         (.seq (.op (.copy (rcB C RatArith.pa) (pr C))) <|
          .seq (.op (.copy (rcB C RatArith.pb) (pr' C))) <|
          .seq (.op (.copy (rcB C RatArith.beta) (beta C))) <|
          .seq (.op (.copy (rcB C RatArith.frontier) (frontier C))) <|
          .seq (RatCmp.program.rename (rcB C)) <|
          .seq (.op (.copy (t C) (rcB C RatArith.ord))) <|
          .branch (.eq (t C) (one C))
            (.seq (.op (.copy (gtB C GateW.len) (aA C))) <|
             .seq (.op (.copy (gtB C GateW.dd) (dd C))) <|
             .seq (GateW.program.rename (gtB C)) <|
             .seq (.op (.copy (t C) (gtB C GateW.res))) <|
             .branch (.eq (t C) (one C)) (writeTag C 2) (mid C))
            (writeTag C 0))
         (writeTag C 0)))
    (writeTag C 0)

/-- The instruction bound of `tail`, for dimensions `n`, `n'`, `A` points, cut dimension `d`,
`s`, `s'` stars, entries of at most `β` bits and `ℓ` digits, and the constant `c` of [FSG23]. -/
def tailTime (c n n' A d s s' β ℓ : ℕ) : ℕ :=
  CutCoreW.time c n A d s β ℓ (corrDigits n ℓ) + CutCoreW.time c n' A d s' β ℓ (corrDigits n' ℓ) +
    SelectBranchW.time + 40

/-- The cells allocated by `tail`. -/
def tailAlloc (c n n' A d s s' β ℓ : ℕ) : ℕ :=
  CutCoreW.alloc c n A d s β ℓ (corrDigits n ℓ) +
    CutCoreW.alloc c n' A d s' β ℓ (corrDigits n' ℓ) + 5

/-- The instruction bound of `mid`. -/
def midTime (c n n' A d s s' β ℓ : ℕ) : ℕ :=
  CorrTableW.time n A β ℓ + ThresholdW.time n A ℓ (corrDigits n ℓ) +
    CorrTableW.time n' A β ℓ + ThresholdW.time n' A ℓ (corrDigits n' ℓ) +
    RatCmp.time (corrDigits n ℓ + corrDigits n' ℓ) + tailTime c n n' A d s s' β ℓ + 60

/-- The cells allocated by `mid`. -/
def midAlloc (c n n' A d s s' β ℓ : ℕ) : ℕ :=
  CorrTableW.alloc n A β ℓ + ThresholdW.alloc A ℓ (corrDigits n ℓ) +
    CorrTableW.alloc n' A β ℓ + ThresholdW.alloc A ℓ (corrDigits n' ℓ) +
    RatCmp.alloc (corrDigits n ℓ + corrDigits n' ℓ) + tailAlloc c n n' A d s s' β ℓ

/-- The instruction bound of the fixed part (without the two cited calls). -/
def time (c n n' A d s s' β ℓ D : ℕ) : ℕ :=
  RatCmp.time (2 * ℓ) + GateW.time A D + midTime c n n' A d s s' β ℓ + 60

/-- The cells allocated by the fixed part. -/
def alloc (c n n' A d s s' β ℓ : ℕ) : ℕ :=
  RatCmp.alloc (2 * ℓ) + midAlloc c n n' A d s s' β ℓ

/-- **A record with a constant tag.** For a branch `β` that is not a cut (`reject`, `trivial`,
`gramGraph`, `stars`), `writeTag C (tagOf β)` writes `β` at the frontier `f` (`BranchAt`), in
`res`, and advances the frontier to `f + 3`. -/
theorem writeTag_exec (C : ShrunkSubspaceCode O) {w : ℕ} (x : Data (32 + (16 + (186 + C.r))))
    {n n' : ℕ} {β : Algorithm.Branch n n'} {f : ℕ} (hβ : ¬β.IsCut)
    (hf : x.regs (frontier C) = f) (hfit : Fits w (f + 3)) (hk : Fits w (tagOf β)) :
    ∃ y, ExecWithin w (writeTag C (tagOf β)) x y 13 ∧
      BranchAt w y.mem (y.regs (res C)) β (y.regs (frontier C)) ∧
      y.regs (frontier C) = f + 3 ∧ y.regs (res C) = f ∧ (∀ a < f, y.mem a = x.mem a) ∧
      ∀ j : Fin (32 + (16 + (186 + C.r))), j.val < 32 → j ≠ res C → j ≠ frontier C →
        y.regs j = x.regs j := by
  have i₅ := sbB_injective C
  unfold writeTag
  wram_exec [hf]
  refine WP.name fun x₁ hx₁ => ?_
  wram_call (SelectBranchW.writeCode_exec_rename (sbB C) i₅ x₁ (β := β) (f := f)
    (by subst hx₁; wram_simp) (by subst hx₁; wram_simp)
    (fun W W' h => absurd (by rcases h with rfl | rfl <;> trivial) hβ) hfit) with
    y₁ ⟨hres₁, hB₁, hfr₁, hmem₁, hout₁⟩
  rw [hfr₁] at hB₁
  wram_exec [hres₁, hfr₁]
  refine ⟨by wram_simp; exact hB₁, by wram_simp, by wram_simp, fun a ha => by
    wram_simp; rw [hmem₁ a ha]; subst hx₁; wram_simp, fun j hj h₁ h₂ => ?_⟩
  wram_simp
  rw [hout₁ j (sbB_ne C hj)]
  subst hx₁
  have n₁ : j ≠ sbB C SelectBranchW.tag := Ne.symm (sbB_ne C hj _)
  have n₂ : j ≠ sbB C SelectBranchW.frontier := Ne.symm (sbB_ne C hj _)
  wram_simp

set_option maxHeartbeats 4000000 in
/-- **Lemma 7 on both sides, then the selection of Step 2.** With the point lists, correlation
tables, thresholds and integral bases of both sides at `pv`, `ptab`, `pthr`, `pb` (and primed)
below the frontier `f`, equal cardinalities and dimensions, and the dimension `d = |spanBasis H X|`
in `dl`, `tail` writes the branch
`selectBranchF d (starCutF O H G X rho2) (starCutF O H G' X' rho2')` at the address in `res`, within
the cited bounds of [FSG23] at the actual integer matrices of both sides plus `tailTime`. -/
theorem tail_exec (C : ShrunkSubspaceCode O) (H : Algorithm.HermiteOracle) {w : ℕ} (hw : 2 ≤ w)
    (x : Data (32 + (16 + (186 + C.r)))) {n n' : ℕ} {G : Matrix (Fin n) (Fin n) ℚ}
    {G' : Matrix (Fin n') (Fin n') ℚ} {X : List (Algorithm.Vec n)} {X' : List (Algorithm.Vec n')}
    {rho2 rho2' : ℚ} {f β ℓ : ℕ}
    (hbeta : x.regs (beta C) = radix w) (hhalf : x.regs (half C) = w / 2)
    (hf : x.regs (frontier C) = f)
    (hpv : VecListAt w x.mem (x.regs (pv C)) X.get f)
    (hpv' : VecListAt w x.mem (x.regs (pv' C)) X'.get f)
    (hpt : RatTableAt w x.mem (x.regs (ptab C)) (corrTable G X rho2) f)
    (hpt' : RatTableAt w x.mem (x.regs (ptab' C)) (corrTable G' X' rho2') f)
    (hps : RatAt w x.mem (x.regs (pthr C)) (Algorithm.thresholdF G X rho2) f)
    (hps' : RatAt w x.mem (x.regs (pthr' C)) (Algorithm.thresholdF G' X' rho2') f)
    (hpb : VecListAt w x.mem (x.regs (pb C)) (Algorithm.spanBasis H X).get f)
    (hpb' : VecListAt w x.mem (x.regs (pb' C)) (Algorithm.spanBasis H X').get f)
    (hd : x.regs (dl C) = (Algorithm.spanBasis H X).length)
    (hA : X'.length = X.length)
    (hD : (Algorithm.spanBasis H X').length = (Algorithm.spanBasis H X).length)
    (hXb : ∀ v ∈ X, ∀ j, ratBits (v j) ≤ β) (hXb' : ∀ v ∈ X', ∀ j, ratBits (v j) ≤ β)
    (hBb : ∀ v ∈ Algorithm.spanBasis H X, ∀ j, ratBits (v j) ≤ β)
    (hBb' : ∀ v ∈ Algorithm.spanBasis H X', ∀ j, ratBits (v j) ≤ β)
    (hXd : ∀ v ∈ X, ∀ k, ratDigits w (v k) ≤ ℓ) (hXd' : ∀ v ∈ X', ∀ k, ratDigits w (v k) ≤ ℓ)
    (hsd : ratDigits w (Algorithm.thresholdF G X rho2) ≤ corrDigits n ℓ)
    (hsd' : ratDigits w (Algorithm.thresholdF G' X' rho2') ≤ corrDigits n' ℓ)
    (hTd : ∀ z ∈ X, ∀ x' ∈ X, ratDigits w (Algorithm.corrF G rho2 z x') ≤ corrDigits n ℓ)
    (hTd' : ∀ z ∈ X', ∀ x' ∈ X', ratDigits w (Algorithm.corrF G' rho2' z x') ≤ corrDigits n' ℓ)
    (hfit : Fits w (f +
      citedPolyBound C.c (intMatFamilySize
        (Algorithm.dichotomyMatrices (Algorithm.spanBasis H X)
        (Algorithm.starListsF G X rho2 (Algorithm.thresholdF G X rho2)))) +
      citedPolyBound C.c (intMatFamilySize
        (Algorithm.dichotomyMatrices (Algorithm.spanBasis H X')
        (Algorithm.starListsF G' X' rho2' (Algorithm.thresholdF G' X' rho2')))) +
      tailAlloc O.c n n' X.length (Algorithm.spanBasis H X).length
        (Algorithm.starListsF G X rho2 (Algorithm.thresholdF G X rho2)).length
        (Algorithm.starListsF G' X' rho2' (Algorithm.thresholdF G' X' rho2')).length β ℓ)) :
    ∃ y, ExecWithin w (tail C) x y
        (citedPolyBound C.c (intMatFamilySize
        (Algorithm.dichotomyMatrices (Algorithm.spanBasis H X)
          (Algorithm.starListsF G X rho2 (Algorithm.thresholdF G X rho2)))) +
        citedPolyBound C.c (intMatFamilySize
        (Algorithm.dichotomyMatrices (Algorithm.spanBasis H X')
          (Algorithm.starListsF G' X' rho2' (Algorithm.thresholdF G' X' rho2')))) +
        tailTime O.c n n' X.length (Algorithm.spanBasis H X).length
          (Algorithm.starListsF G X rho2 (Algorithm.thresholdF G X rho2)).length
          (Algorithm.starListsF G' X' rho2' (Algorithm.thresholdF G' X' rho2')).length β ℓ) ∧
      BranchAt w y.mem (y.regs (res C))
        (Algorithm.selectBranchF (Algorithm.spanBasis H X).length
          (Algorithm.starCutF O H G X rho2) (Algorithm.starCutF O H G' X' rho2'))
        (y.regs (frontier C)) ∧
      f ≤ y.regs (frontier C) ∧
      y.regs (frontier C) ≤ f +
        citedPolyBound C.c (intMatFamilySize
        (Algorithm.dichotomyMatrices (Algorithm.spanBasis H X)
          (Algorithm.starListsF G X rho2 (Algorithm.thresholdF G X rho2)))) +
        citedPolyBound C.c (intMatFamilySize
        (Algorithm.dichotomyMatrices (Algorithm.spanBasis H X')
          (Algorithm.starListsF G' X' rho2' (Algorithm.thresholdF G' X' rho2')))) +
        tailAlloc O.c n n' X.length (Algorithm.spanBasis H X).length
          (Algorithm.starListsF G X rho2 (Algorithm.thresholdF G X rho2)).length
          (Algorithm.starListsF G' X' rho2' (Algorithm.thresholdF G' X' rho2')).length β ℓ ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      ∀ j : Fin (32 + (16 + (186 + C.r))), j.val < 32 → j ≠ res C → j ≠ frontier C →
        j ≠ pw C → j ≠ pw' C → y.regs j = x.regs j := by
  obtain ⟨T₁, hT₁⟩ : ∃ T, citedPolyBound C.c (intMatFamilySize (Algorithm.dichotomyMatrices
      (Algorithm.spanBasis H X) (Algorithm.starListsF G X rho2 (Algorithm.thresholdF G X rho2)))) =
      T := ⟨_, rfl⟩
  obtain ⟨T₂, hT₂⟩ : ∃ T, citedPolyBound C.c (intMatFamilySize (Algorithm.dichotomyMatrices
      (Algorithm.spanBasis H X') (Algorithm.starListsF G' X' rho2'
        (Algorithm.thresholdF G' X' rho2')))) = T := ⟨_, rfl⟩
  rw [hT₁, hT₂] at hfit ⊢
  have hal : tailAlloc O.c n n' X.length (Algorithm.spanBasis H X).length
      (Algorithm.starListsF G X rho2 (Algorithm.thresholdF G X rho2)).length
      (Algorithm.starListsF G' X' rho2' (Algorithm.thresholdF G' X' rho2')).length β ℓ =
      CutCoreW.alloc O.c n X.length (Algorithm.spanBasis H X).length
        (Algorithm.starListsF G X rho2 (Algorithm.thresholdF G X rho2)).length β ℓ
        (corrDigits n ℓ) +
      CutCoreW.alloc O.c n' X'.length (Algorithm.spanBasis H X').length
        (Algorithm.starListsF G' X' rho2' (Algorithm.thresholdF G' X' rho2')).length β ℓ
        (corrDigits n' ℓ) + 5 := by
    rw [hA, hD]; rfl
  have htm : tailTime O.c n n' X.length (Algorithm.spanBasis H X).length
      (Algorithm.starListsF G X rho2 (Algorithm.thresholdF G X rho2)).length
      (Algorithm.starListsF G' X' rho2' (Algorithm.thresholdF G' X' rho2')).length β ℓ =
      CutCoreW.time O.c n X.length (Algorithm.spanBasis H X).length
        (Algorithm.starListsF G X rho2 (Algorithm.thresholdF G X rho2)).length β ℓ
        (corrDigits n ℓ) +
      CutCoreW.time O.c n' X'.length (Algorithm.spanBasis H X').length
        (Algorithm.starListsF G' X' rho2' (Algorithm.thresholdF G' X' rho2')).length β ℓ
        (corrDigits n' ℓ) + SelectBranchW.time + 40 := by
    rw [hA, hD]; rfl
  have hBVf : (Algorithm.spanBasis H X).length < f := by have := hpb.1; omega
  have i₅ := sbB_injective C
  have i₆ := ccB_injective C
  -- 1. the cut basis of `X`
  unfold tail selectCode
  wram_exec [hbeta, hhalf, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  wram_call (CutCoreW.exec_rename C i₆ hw x₁ (G := G) (X := X) (BV := Algorithm.spanBasis H X)
    (rho2 := rho2) (s' := Algorithm.thresholdF G X rho2) (f := f) (β := β) (ℓ := ℓ)
    (L := corrDigits n ℓ)
    (by subst hx₁; wram_simp) (by subst hx₁; wram_simp) (by subst hx₁; wram_simp)
    (by rw [em₁, show x₁.regs (ccB C (CutCoreW.pv C)) = x.regs (pv C) by subst hx₁; wram_simp]
        exact hpv)
    (by rw [em₁, show x₁.regs (ccB C (CutCoreW.pt C)) = x.regs (ptab C) by subst hx₁; wram_simp]
        exact hpt)
    (by rw [em₁, show x₁.regs (ccB C (CutCoreW.ps C)) = x.regs (pthr C) by subst hx₁; wram_simp]
        exact hps)
    (by rw [em₁, show x₁.regs (ccB C (CutCoreW.pb C)) = x.regs (pb C) by subst hx₁; wram_simp]
        exact hpb)
    hXb hBb hXd hsd hTd (by rw [hT₁]; exact hfit.of_le (by omega))) with
    y₁ ⟨hV₁, hlo₁, hhi₁, hmem₁, -, -, -, -, -, -, hout₁⟩
  rw [hT₁] at hhi₁
  obtain ⟨F₁, hF₁⟩ : ∃ F, y₁.regs (ccB C (CutCoreW.frontier C)) = F := ⟨_, rfl⟩
  obtain ⟨P₁, hP₁⟩ : ∃ p, y₁.regs (ccB C (CutCoreW.res C)) = p := ⟨_, rfl⟩
  rw [hF₁] at hV₁ hlo₁ hhi₁
  rw [hP₁] at hV₁
  have k₁ : ∀ j : Fin (32 + (16 + (186 + C.r))), j.val < 32 → y₁.regs j = x₁.regs j :=
    fun j hj => hout₁ j (ccB_ne C hj)
  have hm₁ : ∀ a < f, y₁.mem a = x.mem a := fun a ha => by rw [hmem₁ a ha, em₁]
  have hreg₁ : ∀ j : Fin (32 + (16 + (186 + C.r))), j.val < 32 → y₁.regs j = x.regs j := by
    intro j hj
    rw [k₁ j hj]
    subst hx₁
    have n₁ := Ne.symm (ccB_ne C hj (CutCoreW.pv C))
    have n₂ := Ne.symm (ccB_ne C hj (CutCoreW.pt C))
    have n₃ := Ne.symm (ccB_ne C hj (CutCoreW.ps C))
    have n₄ := Ne.symm (ccB_ne C hj (CutCoreW.pb C))
    have n₅ := Ne.symm (ccB_ne C hj (CutCoreW.beta C))
    have n₆ := Ne.symm (ccB_ne C hj (CutCoreW.half C))
    have n₇ := Ne.symm (ccB_ne C hj (CutCoreW.frontier C))
    wram_simp
  have y₁pv' := hreg₁ (pv' C) (by simp [pv'])
  have y₁pt' := hreg₁ (ptab' C) (by simp [ptab'])
  have y₁ps' := hreg₁ (pthr' C) (by simp [pthr'])
  have y₁pb' := hreg₁ (pb' C) (by simp [pb'])
  have y₁beta := hreg₁ (beta C) (by simp [beta])
  have y₁half := hreg₁ (half C) (by simp [half])
  have y₁dl := hreg₁ (dl C) (by simp [dl])
  -- 2. the cut basis of `X'`
  wram_exec [hP₁, hF₁, y₁pv', y₁pt', y₁ps', y₁pb', y₁beta, y₁half, hbeta, hhalf]
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
  have hm₁' : ∀ a < f, x₂.mem a = x.mem a := fun a ha => by rw [em₂, hm₁ a ha]
  wram_call (CutCoreW.exec_rename C i₆ hw x₂ (G := G') (X := X') (BV := Algorithm.spanBasis H X')
    (rho2 := rho2') (s' := Algorithm.thresholdF G' X' rho2') (f := F₁) (β := β) (ℓ := ℓ)
    (L := corrDigits n' ℓ)
    (by subst hx₂; wram_simp) (by subst hx₂; wram_simp) (by subst hx₂; wram_simp)
    (by rw [show x₂.regs (ccB C (CutCoreW.pv C)) = x.regs (pv' C) by subst hx₂; wram_simp]
        exact Proj.vecListAt_mono (hpv'.mono_mem hm₁') hlo₁)
    (by rw [show x₂.regs (ccB C (CutCoreW.pt C)) = x.regs (ptab' C) by subst hx₂; wram_simp]
        exact (hpt'.mono_mem hm₁').mono hlo₁)
    (by rw [show x₂.regs (ccB C (CutCoreW.ps C)) = x.regs (pthr' C) by subst hx₂; wram_simp]
        exact (hps'.mono_mem hm₁').mono hlo₁)
    (by rw [show x₂.regs (ccB C (CutCoreW.pb C)) = x.regs (pb' C) by subst hx₂; wram_simp]
        exact Proj.vecListAt_mono (hpb'.mono_mem hm₁') hlo₁)
    hXb' hBb' hXd' hsd' hTd' (by rw [hT₂]; exact hfit.of_le (by omega))) with
    y₂ ⟨hV₂, hlo₂, hhi₂, hmem₂, -, -, -, -, -, -, hout₂⟩
  rw [hT₂] at hhi₂
  obtain ⟨F₂, hF₂⟩ : ∃ F, y₂.regs (ccB C (CutCoreW.frontier C)) = F := ⟨_, rfl⟩
  obtain ⟨P₂, hP₂⟩ : ∃ p, y₂.regs (ccB C (CutCoreW.res C)) = p := ⟨_, rfl⟩
  rw [hF₂] at hV₂ hlo₂ hhi₂
  rw [hP₂] at hV₂
  have k₂ : ∀ j : Fin (32 + (16 + (186 + C.r))), j.val < 32 → y₂.regs j = x₂.regs j :=
    fun j hj => hout₂ j (ccB_ne C hj)
  have hm₂ : ∀ a < F₁, y₂.mem a = y₁.mem a := fun a ha => by rw [hmem₂ a ha, em₂]
  have y₂pw : y₂.regs (pw C) = P₁ := by
    rw [k₂ _ (by simp [pw])]; subst hx₂; wram_simp
  have y₂dl : y₂.regs (dl C) = (Algorithm.spanBasis H X).length := by
    rw [k₂ _ (by simp [dl])]; subst hx₂; wram_simp [y₁dl, hd]
  -- 3. the selection
  have hF₂5 : Fits w (F₂ + 3) := hfit.of_le (by omega)
  have hd5 : Fits w ((Algorithm.spanBasis H X).length + 5) := hfit.of_le (by omega)
  wram_exec [y₂dl, y₂pw, hP₂, hF₂]
  refine WP.name fun x₃ hx₃ => ?_
  have em₃ : x₃.mem = y₂.mem := by subst hx₃; rfl
  wram_call (SelectBranchW.exec_rename (sbB C) i₅ x₃ (W := Algorithm.starCutF O H G X rho2)
    (W' := Algorithm.starCutF O H G' X' rho2') (d := (Algorithm.spanBasis H X).length) (f := F₂)
    (by subst hx₃; wram_simp) (by subst hx₃; wram_simp)
    (by rw [em₃, show x₃.regs (sbB C SelectBranchW.pw) = P₁ by subst hx₃; wram_simp]
        exact Proj.vecListAt_mono (hV₁.mono_mem hm₂) hlo₂)
    (by rw [em₃, show x₃.regs (sbB C SelectBranchW.pw') = P₂ by subst hx₃; wram_simp]
        exact hV₂)
    hF₂5 hd5) with
    y₃ ⟨hres₃, hB₃, hfr₃, hmem₃, -, -, -, hout₃⟩
  have k₃ : ∀ j : Fin (32 + (16 + (186 + C.r))), j.val < 32 → y₃.regs j = x₃.regs j :=
    fun j hj => hout₃ j (sbB_ne C hj)
  rw [hfr₃] at hB₃
  wram_exec [hres₃, hfr₃]
  refine ⟨?_, by wram_simp; omega, by wram_simp; omega, fun a ha => ?_, fun j hj h₁ h₂ h₃ h₄ => ?_⟩
  · wram_simp
    exact hB₃
  · wram_simp
    rw [hmem₃ a (by omega), em₃, hm₂ a (by omega), hm₁ a ha]
  · wram_simp
    rw [k₃ j hj]
    subst hx₃
    have n₁ := Ne.symm (sbB_ne C hj SelectBranchW.dd)
    have n₂ := Ne.symm (sbB_ne C hj SelectBranchW.pw)
    have n₃ := Ne.symm (sbB_ne C hj SelectBranchW.pw')
    have n₄ := Ne.symm (sbB_ne C hj SelectBranchW.frontier)
    wram_simp
    rw [k₂ j hj]
    subst hx₂
    have m₁ := Ne.symm (ccB_ne C hj (CutCoreW.pv C))
    have m₂ := Ne.symm (ccB_ne C hj (CutCoreW.pt C))
    have m₃ := Ne.symm (ccB_ne C hj (CutCoreW.ps C))
    have m₄ := Ne.symm (ccB_ne C hj (CutCoreW.pb C))
    have m₅ := Ne.symm (ccB_ne C hj (CutCoreW.beta C))
    have m₆ := Ne.symm (ccB_ne C hj (CutCoreW.half C))
    have m₇ := Ne.symm (ccB_ne C hj (CutCoreW.frontier C))
    wram_simp
    exact hreg₁ j hj

set_option maxHeartbeats 4000000 in
/-- **The thresholds and the cuts.** With the Gram matrices, point lists, squared radii and
integral bases of both sides below the frontier `f`, equal cardinalities and dimensions, `mid`
writes the branch `if s_h(X) ≠ s_h(X') then reject else selectBranchF …` (the last two tests of
`branchF`) at the address in `res`. -/
theorem mid_exec (C : ShrunkSubspaceCode O) (H : Algorithm.HermiteOracle) {w : ℕ} (hw : 2 ≤ w)
    (x : Data (32 + (16 + (186 + C.r)))) {n n' : ℕ} {G : Matrix (Fin n) (Fin n) ℚ}
    {G' : Matrix (Fin n') (Fin n') ℚ} {X : List (Algorithm.Vec n)} {X' : List (Algorithm.Vec n')}
    {rho2 rho2' : ℚ} {f β ℓ : ℕ}
    (hbeta : x.regs (beta C) = radix w) (hhalf : x.regs (half C) = w / 2)
    (hf : x.regs (frontier C) = f) (hone : x.regs (one C) = 1)
    (hpg : MatAt w x.mem (x.regs (pg C)) G f) (hpg' : MatAt w x.mem (x.regs (pg' C)) G' f)
    (hpv : VecListAt w x.mem (x.regs (pv C)) X.get f)
    (hpv' : VecListAt w x.mem (x.regs (pv' C)) X'.get f)
    (hpr : RatAt w x.mem (x.regs (pr C)) rho2 f) (hpr' : RatAt w x.mem (x.regs (pr' C)) rho2' f)
    (hpb : VecListAt w x.mem (x.regs (pb C)) (Algorithm.spanBasis H X).get f)
    (hpb' : VecListAt w x.mem (x.regs (pb' C)) (Algorithm.spanBasis H X').get f)
    (hd : x.regs (dl C) = (Algorithm.spanBasis H X).length)
    (hA : X'.length = X.length)
    (hD : (Algorithm.spanBasis H X').length = (Algorithm.spanBasis H X).length)
    (hGb : ∀ i j, ratBits (G i j) ≤ β) (hGd : ∀ i j, ratDigits w (G i j) ≤ ℓ)
    (hXb : ∀ v ∈ X, ∀ i, ratBits (v i) ≤ β) (hXd : ∀ v ∈ X, ∀ i, ratDigits w (v i) ≤ ℓ)
    (hrb : ratBits rho2 ≤ β) (hrd : ratDigits w rho2 ≤ ℓ)
    (hBb : ∀ v ∈ Algorithm.spanBasis H X, ∀ j, ratBits (v j) ≤ β)
    (hGb' : ∀ i j, ratBits (G' i j) ≤ β) (hGd' : ∀ i j, ratDigits w (G' i j) ≤ ℓ)
    (hXb' : ∀ v ∈ X', ∀ i, ratBits (v i) ≤ β) (hXd' : ∀ v ∈ X', ∀ i, ratDigits w (v i) ≤ ℓ)
    (hrb' : ratBits rho2' ≤ β) (hrd' : ratDigits w rho2' ≤ ℓ)
    (hBb' : ∀ v ∈ Algorithm.spanBasis H X', ∀ j, ratBits (v j) ≤ β)
    (hfit : Fits w (f + citedPolyBound C.c (intMatFamilySize
        (Algorithm.dichotomyMatrices (Algorithm.spanBasis H X)
        (Algorithm.starListsF G X rho2 (Algorithm.thresholdF G X rho2)))) +
      citedPolyBound C.c (intMatFamilySize
        (Algorithm.dichotomyMatrices (Algorithm.spanBasis H X')
        (Algorithm.starListsF G' X' rho2' (Algorithm.thresholdF G' X' rho2')))) +
      midAlloc O.c n n' X.length (Algorithm.spanBasis H X).length
        (Algorithm.starListsF G X rho2 (Algorithm.thresholdF G X rho2)).length
        (Algorithm.starListsF G' X' rho2' (Algorithm.thresholdF G' X' rho2')).length β ℓ)) :
    ∃ y, ExecWithin w (mid C) x y
        (citedPolyBound C.c (intMatFamilySize
        (Algorithm.dichotomyMatrices (Algorithm.spanBasis H X)
        (Algorithm.starListsF G X rho2 (Algorithm.thresholdF G X rho2)))) +
        citedPolyBound C.c (intMatFamilySize
        (Algorithm.dichotomyMatrices (Algorithm.spanBasis H X')
        (Algorithm.starListsF G' X' rho2' (Algorithm.thresholdF G' X' rho2')))) +
        midTime O.c n n' X.length (Algorithm.spanBasis H X).length
        (Algorithm.starListsF G X rho2 (Algorithm.thresholdF G X rho2)).length
        (Algorithm.starListsF G' X' rho2' (Algorithm.thresholdF G' X' rho2')).length β ℓ) ∧
      BranchAt w y.mem (y.regs (res C))
        (if Algorithm.thresholdF G X rho2 ≠ Algorithm.thresholdF G' X' rho2' then .reject
          else Algorithm.selectBranchF (Algorithm.spanBasis H X).length
            (Algorithm.starCutF O H G X rho2) (Algorithm.starCutF O H G' X' rho2'))
        (y.regs (frontier C)) ∧
      f ≤ y.regs (frontier C) ∧
      y.regs (frontier C) ≤ f + citedPolyBound C.c (intMatFamilySize
        (Algorithm.dichotomyMatrices (Algorithm.spanBasis H X)
        (Algorithm.starListsF G X rho2 (Algorithm.thresholdF G X rho2)))) +
        citedPolyBound C.c (intMatFamilySize
        (Algorithm.dichotomyMatrices (Algorithm.spanBasis H X')
        (Algorithm.starListsF G' X' rho2' (Algorithm.thresholdF G' X' rho2')))) +
        midAlloc O.c n n' X.length (Algorithm.spanBasis H X).length
        (Algorithm.starListsF G X rho2 (Algorithm.thresholdF G X rho2)).length
        (Algorithm.starListsF G' X' rho2' (Algorithm.thresholdF G' X' rho2')).length β ℓ ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      ∀ j : Fin (32 + (16 + (186 + C.r))), j.val < 11 → y.regs j = x.regs j := by
  obtain ⟨T₁, hT₁⟩ : ∃ T, citedPolyBound C.c (intMatFamilySize
        (Algorithm.dichotomyMatrices (Algorithm.spanBasis H X)
        (Algorithm.starListsF G X rho2 (Algorithm.thresholdF G X rho2)))) = T := ⟨_, rfl⟩
  obtain ⟨T₂, hT₂⟩ : ∃ T, citedPolyBound C.c (intMatFamilySize
        (Algorithm.dichotomyMatrices (Algorithm.spanBasis H X')
        (Algorithm.starListsF G' X' rho2' (Algorithm.thresholdF G' X' rho2')))) = T := ⟨_, rfl⟩
  obtain ⟨S₁, hS₁⟩ : ∃ S, (Algorithm.starListsF G X rho2 (Algorithm.thresholdF G X rho2)).length =
    S := ⟨_, rfl⟩
  obtain ⟨S₂, hS₂⟩ : ∃ S, (Algorithm.starListsF G' X' rho2'
    (Algorithm.thresholdF G' X' rho2')).length = S := ⟨_, rfl⟩
  rw [hT₁, hT₂, hS₁, hS₂] at hfit ⊢
  have hal : midAlloc O.c n n' X.length (Algorithm.spanBasis H X).length S₁ S₂ β ℓ =
      CorrTableW.alloc n X.length β ℓ + ThresholdW.alloc X.length ℓ (corrDigits n ℓ) +
      CorrTableW.alloc n' X.length β ℓ + ThresholdW.alloc X.length ℓ (corrDigits n' ℓ) +
      RatCmp.alloc (corrDigits n ℓ + corrDigits n' ℓ) +
      tailAlloc O.c n n' X.length (Algorithm.spanBasis H X).length S₁ S₂ β ℓ := rfl
  have htm : midTime O.c n n' X.length (Algorithm.spanBasis H X).length S₁ S₂ β ℓ =
      CorrTableW.time n X.length β ℓ + ThresholdW.time n X.length ℓ (corrDigits n ℓ) +
      CorrTableW.time n' X.length β ℓ + ThresholdW.time n' X.length ℓ (corrDigits n' ℓ) +
      RatCmp.time (corrDigits n ℓ + corrDigits n' ℓ) +
      tailTime O.c n n' X.length (Algorithm.spanBasis H X).length S₁ S₂ β ℓ + 60 := rfl
  have h6 : 6 ≤ ThresholdW.alloc X.length ℓ (corrDigits n ℓ) := by unfold ThresholdW.alloc; omega
  have h6' : 6 ≤ ThresholdW.alloc X.length ℓ (corrDigits n' ℓ) := by
    unfold ThresholdW.alloc; omega
  have hTd := corrDigits_le hw hGb hGd hXb hXd hrb hrd
  have hsz := sizes_thresholdF hw hGb hGd hXb hXd hrb hrd
  have hTd' := corrDigits_le hw hGb' hGd' hXb' hXd' hrb' hrd'
  have hsz' := sizes_thresholdF hw hGb' hGd' hXb' hXd' hrb' hrd'
  have i₁ := ctB_injective C
  have i₂ := thB_injective C
  have i₃ := rcB_injective C
  -- the registers below `11` are never written
  have frame : ∀ (y z : Data (32 + (16 + (186 + C.r)))), (∀ j : Fin (32 + (16 + (186 + C.r))),
      j.val < 11 → y.regs j = x.regs j) → (∀ j : Fin (32 + (16 + (186 + C.r))), j.val < 11 →
      z.regs j = y.regs j) → ∀ j : Fin (32 + (16 + (186 + C.r))), j.val < 11 →
      z.regs j = x.regs j := fun y z h₁ h₂ j hj => by rw [h₂ j hj, h₁ j hj]
  -- 1. the correlation table of `X`
  unfold mid
  wram_exec [hbeta, hhalf, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  wram_call (CorrTableW.exec_rename (ctB C) i₁ hw x₁ (G := G) (X := X) (rho2 := rho2) (f := f)
    (β := β) (ℓ := ℓ) (by subst hx₁; wram_simp) (by subst hx₁; wram_simp)
    (by subst hx₁; wram_simp)
    (by rw [em₁, show x₁.regs (ctB C CorrTableW.pg) = x.regs (pg C) by subst hx₁; wram_simp]
        exact hpg)
    (by rw [em₁, show x₁.regs (ctB C CorrTableW.pv) = x.regs (pv C) by subst hx₁; wram_simp]
        exact hpv)
    (by rw [em₁, show x₁.regs (ctB C CorrTableW.pr) = x.regs (pr C) by subst hx₁; wram_simp]
        exact hpr)
    hGb hGd hXb hXd hrb hrd (hfit.of_le (by omega))) with
    y₁ ⟨hres₁, hT₁t, hhi₁, hmem₁, -, -, -, -, -, hout₁⟩
  obtain ⟨F₁, hF₁⟩ : ∃ F, y₁.regs (ctB C CorrTableW.frontier) = F := ⟨_, rfl⟩
  rw [hF₁] at hT₁t hhi₁
  have hfF₁ : f ≤ F₁ := by have := hT₁t.2.1; omega
  have hm₁ : ∀ a < f, y₁.mem a = x.mem a := fun a ha => by rw [hmem₁ a ha, em₁]
  have r₁ : ∀ j : Fin (32 + (16 + (186 + C.r))), j.val < 32 → y₁.regs j = x₁.regs j :=
    fun j hj => hout₁ j (ctB_ne C hj)
  have f₁ : ∀ j : Fin (32 + (16 + (186 + C.r))), j.val < 32 → x₁.regs j = x.regs j := by
    intro j hj
    have n₁ := Ne.symm (ctB_ne C hj CorrTableW.pg)
    have n₂ := Ne.symm (ctB_ne C hj CorrTableW.pv)
    have n₃ := Ne.symm (ctB_ne C hj CorrTableW.pr)
    have n₄ := Ne.symm (ctB_ne C hj CorrTableW.beta)
    have n₅ := Ne.symm (ctB_ne C hj CorrTableW.half)
    have n₆ := Ne.symm (ctB_ne C hj CorrTableW.frontier)
    subst hx₁; wram_simp
  have g₁ : ∀ j : Fin (32 + (16 + (186 + C.r))), j.val < 32 → y₁.regs j = x.regs j :=
    fun j hj => by rw [r₁ j hj, f₁ j hj]
  -- 2. the threshold of `X`
  wram_exec [hres₁, hF₁, g₁ (pv C) (by simp [pv]), g₁ (beta C) (by simp [beta]), hbeta]
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
  wram_call (ThresholdW.exec_rename (thB C) i₂ hw x₂ (G := G) (X := X) (rho2 := rho2) (f := F₁)
    (ℓ := ℓ) (L := corrDigits n ℓ) (by subst hx₂; wram_simp) (by subst hx₂; wram_simp)
    (by rw [em₂, show x₂.regs (thB C ThresholdW.pv) = x.regs (pv C) by subst hx₂; wram_simp]
        exact Proj.vecListAt_mono (hpv.mono_mem hm₁) hfF₁)
    (by rw [em₂, show x₂.regs (thB C ThresholdW.pt) = f by subst hx₂; wram_simp]; exact hT₁t)
    hXd hTd (hfit.of_le (by omega))) with
    y₂ ⟨hres₂, hR₂, hhi₂, hmem₂, -, -, -, hout₂⟩
  obtain ⟨F₂, hF₂⟩ : ∃ F, y₂.regs (thB C ThresholdW.frontier) = F := ⟨_, rfl⟩
  rw [hF₂] at hR₂ hhi₂
  have hF₁₂ : F₁ ≤ F₂ := by have := hR₂.1; omega
  have hm₂ : ∀ a < F₁, y₂.mem a = y₁.mem a := fun a ha => by rw [hmem₂ a ha, em₂]
  have g₂ : ∀ j : Fin (32 + (16 + (186 + C.r))), j.val < 19 → j ≠ frontier C →
      y₂.regs j = x.regs j := by
    intro j hj' hjf
    have hj : j.val < 32 := by omega
    rw [hout₂ j (thB_ne C hj)]
    have n₁ := Ne.symm (thB_ne C hj ThresholdW.pv)
    have n₂ := Ne.symm (thB_ne C hj ThresholdW.pt)
    have n₃ := Ne.symm (thB_ne C hj ThresholdW.beta)
    have n₄ := Ne.symm (thB_ne C hj ThresholdW.frontier)
    subst hx₂; wram_simp
    exact g₁ j hj
  have y₂tab : y₂.regs (ptab C) = f := by
    rw [hout₂ _ (thB_ne C (by simp [ptab]))]; subst hx₂; wram_simp [hres₁]
  -- 3. the correlation table of `X'`
  wram_exec [hres₂, hF₂, g₂ (pg' C) (by simp [pg']) (by simp [pg', frontier]),
    g₂ (pv' C) (by simp [pv']) (by simp [pv', frontier]),
    g₂ (pr' C) (by simp [pr']) (by simp [pr', frontier]),
    g₂ (beta C) (by simp [beta]) (by simp [beta, frontier]),
    g₂ (half C) (by simp [half]) (by simp [half, frontier]), hbeta, hhalf]
  refine WP.name fun x₃ hx₃ => ?_
  have em₃ : x₃.mem = y₂.mem := by subst hx₃; rfl
  have hm₂' : ∀ a < f, x₃.mem a = x.mem a := fun a ha => by
    rw [em₃, hm₂ a (by omega), hm₁ a ha]
  wram_call (CorrTableW.exec_rename (ctB C) i₁ hw x₃ (G := G') (X := X') (rho2 := rho2')
    (f := F₂) (β := β) (ℓ := ℓ) (by subst hx₃; wram_simp) (by subst hx₃; wram_simp)
    (by subst hx₃; wram_simp)
    (by rw [show x₃.regs (ctB C CorrTableW.pg) = x.regs (pg' C) by subst hx₃; wram_simp]
        exact matAt_mono (hpg'.mono_mem hm₂') (by omega))
    (by rw [show x₃.regs (ctB C CorrTableW.pv) = x.regs (pv' C) by subst hx₃; wram_simp]
        exact Proj.vecListAt_mono (hpv'.mono_mem hm₂') (by omega))
    (by rw [show x₃.regs (ctB C CorrTableW.pr) = x.regs (pr' C) by subst hx₃; wram_simp]
        exact (hpr'.mono_mem hm₂').mono (by omega))
    hGb' hGd' hXb' hXd' hrb' hrd' (by rw [hA]; exact hfit.of_le (by omega))) with
    y₃ ⟨hres₃, hT₃t, hhi₃, hmem₃, -, -, -, -, -, hout₃⟩
  rw [hA] at hhi₃
  obtain ⟨F₃, hF₃⟩ : ∃ F, y₃.regs (ctB C CorrTableW.frontier) = F := ⟨_, rfl⟩
  rw [hF₃] at hT₃t hhi₃
  have hF₂₃ : F₂ ≤ F₃ := by have := hT₃t.2.1; omega
  have hm₃ : ∀ a < F₂, y₃.mem a = y₂.mem a := fun a ha => by rw [hmem₃ a ha, em₃]
  have g₃ : ∀ j : Fin (32 + (16 + (186 + C.r))), j.val < 19 → j ≠ frontier C →
      y₃.regs j = x.regs j := by
    intro j hj' hjf
    have hj : j.val < 32 := by omega
    rw [hout₃ j (ctB_ne C hj)]
    have n₁ := Ne.symm (ctB_ne C hj CorrTableW.pg)
    have n₂ := Ne.symm (ctB_ne C hj CorrTableW.pv)
    have n₃ := Ne.symm (ctB_ne C hj CorrTableW.pr)
    have n₄ := Ne.symm (ctB_ne C hj CorrTableW.beta)
    have n₅ := Ne.symm (ctB_ne C hj CorrTableW.half)
    have n₆ := Ne.symm (ctB_ne C hj CorrTableW.frontier)
    subst hx₃; wram_simp
    exact g₂ j hj' hjf
  have y₃tab : y₃.regs (ptab C) = f := by
    rw [hout₃ _ (ctB_ne C (by simp [ptab]))]; subst hx₃; wram_simp [y₂tab]
  have y₃thr : y₃.regs (pthr C) = F₁ := by
    rw [hout₃ _ (ctB_ne C (by simp [pthr]))]; subst hx₃; wram_simp
  -- 4. the threshold of `X'`
  wram_exec [hres₃, hF₃, g₃ (pv' C) (by simp [pv']) (by simp [pv', frontier]),
    g₃ (beta C) (by simp [beta]) (by simp [beta, frontier]), hbeta]
  refine WP.name fun x₄ hx₄ => ?_
  have em₄ : x₄.mem = y₃.mem := by subst hx₄; rfl
  have hm₃' : ∀ a < f, x₄.mem a = x.mem a := fun a ha => by
    rw [em₄, hm₃ a (by omega), hm₂ a (by omega), hm₁ a ha]
  wram_call (ThresholdW.exec_rename (thB C) i₂ hw x₄ (G := G') (X := X') (rho2 := rho2')
    (f := F₃) (ℓ := ℓ) (L := corrDigits n' ℓ) (by subst hx₄; wram_simp) (by subst hx₄; wram_simp)
    (by rw [show x₄.regs (thB C ThresholdW.pv) = x.regs (pv' C) by subst hx₄; wram_simp]
        exact Proj.vecListAt_mono (hpv'.mono_mem hm₃') (by omega))
    (by rw [em₄, show x₄.regs (thB C ThresholdW.pt) = F₂ by subst hx₄; wram_simp]; exact hT₃t)
    hXd' hTd' (by rw [hA]; exact hfit.of_le (by omega))) with
    y₄ ⟨hres₄, hR₄, hhi₄, hmem₄, -, -, -, hout₄⟩
  obtain ⟨F₄, hF₄⟩ : ∃ F, y₄.regs (thB C ThresholdW.frontier) = F := ⟨_, rfl⟩
  rw [hF₄] at hR₄ hhi₄
  have hF₃₄ : F₃ ≤ F₄ := by have := hR₄.1; omega
  have hm₄ : ∀ a < F₃, y₄.mem a = y₃.mem a := fun a ha => by rw [hmem₄ a ha, em₄]
  have g₄ : ∀ j : Fin (32 + (16 + (186 + C.r))), j.val < 19 → j ≠ frontier C →
      y₄.regs j = x.regs j := by
    intro j hj' hjf
    have hj : j.val < 32 := by omega
    rw [hout₄ j (thB_ne C hj)]
    have n₁ := Ne.symm (thB_ne C hj ThresholdW.pv)
    have n₂ := Ne.symm (thB_ne C hj ThresholdW.pt)
    have n₃ := Ne.symm (thB_ne C hj ThresholdW.beta)
    have n₄ := Ne.symm (thB_ne C hj ThresholdW.frontier)
    subst hx₄; wram_simp
    exact g₃ j hj' hjf
  have y₄tab : y₄.regs (ptab C) = f := by
    rw [hout₄ _ (thB_ne C (by simp [ptab]))]; subst hx₄; wram_simp [y₃tab]
  have y₄thr : y₄.regs (pthr C) = F₁ := by
    rw [hout₄ _ (thB_ne C (by simp [pthr]))]; subst hx₄; wram_simp [y₃thr]
  have y₄tab' : y₄.regs (ptab' C) = F₂ := by
    rw [hout₄ _ (thB_ne C (by simp [ptab']))]; subst hx₄; wram_simp [hres₃]
  -- 5. the comparison of the thresholds
  have hdig : ratDigits w (Algorithm.thresholdF G X rho2) +
      ratDigits w (Algorithm.thresholdF G' X' rho2') ≤ corrDigits n ℓ + corrDigits n' ℓ := by
    have := hsz.2; have := hsz'.2; omega
  have hrcT := ShellW.ratCmp_time_mono hdig
  have hrcA := ShellW.ratCmp_alloc_mono hdig
  wram_exec [y₄thr, hres₄, g₄ (beta C) (by simp [beta]) (by simp [beta, frontier]), hF₄, hbeta]
  refine WP.name fun x₅ hx₅ => ?_
  have em₅ : x₅.mem = y₄.mem := by subst hx₅; rfl
  wram_call (RatCmp.exec_rename (rcB C) i₃ hw x₅ (q₁ := Algorithm.thresholdF G X rho2)
    (q₂ := Algorithm.thresholdF G' X' rho2') (f := F₄) (by subst hx₅; wram_simp)
    (by subst hx₅; wram_simp)
    (by rw [em₅, show x₅.regs (rcB C RatArith.pa) = F₁ by subst hx₅; wram_simp]
        exact ((hR₂.mono_mem fun a ha => by rw [hm₄ a (by omega), hm₃ a (by omega)]).mono
          (by omega)))
    (by rw [em₅, show x₅.regs (rcB C RatArith.pb) = F₃ by subst hx₅; wram_simp]; exact hR₄)
    (hfit.of_le (by omega))) with
    y₅ ⟨hord₅, hfr₅, hmem₅, -, -, -, hout₅⟩
  have hm₅ : ∀ a < F₄, y₅.mem a = y₄.mem a := fun a ha => by rw [hmem₅ a ha, em₅]
  have g₅ : ∀ j : Fin (32 + (16 + (186 + C.r))), j.val < 19 → j ≠ frontier C →
      y₅.regs j = x.regs j := by
    intro j hj' hjf
    have hj : j.val < 32 := by omega
    rw [hout₅ j (rcB_ne C hj)]
    have n₁ := Ne.symm (rcB_ne C hj RatArith.pa)
    have n₂ := Ne.symm (rcB_ne C hj RatArith.pb)
    have n₃ := Ne.symm (rcB_ne C hj RatArith.beta)
    have n₄ := Ne.symm (rcB_ne C hj RatArith.frontier)
    subst hx₅; wram_simp
    exact g₄ j hj' hjf
  have y₅one : y₅.regs (one C) = 1 := by
    rw [g₅ _ (by simp [one]) (by simp [one, frontier]), hone]
  have y₅fr : y₅.regs (frontier C) = F₄ := by
    rw [hout₅ _ (rcB_ne C (by simp [frontier]))]; subst hx₅; wram_simp
  have y₅tab : y₅.regs (ptab C) = f := by
    rw [hout₅ _ (rcB_ne C (by simp [ptab]))]; subst hx₅; wram_simp [y₄tab]
  have y₅thr : y₅.regs (pthr C) = F₁ := by
    rw [hout₅ _ (rcB_ne C (by simp [pthr]))]; subst hx₅; wram_simp [y₄thr]
  have y₅tab' : y₅.regs (ptab' C) = F₂ := by
    rw [hout₅ _ (rcB_ne C (by simp [ptab']))]; subst hx₅; wram_simp [y₄tab']
  have y₅thr' : y₅.regs (pthr' C) = F₃ := by
    rw [hout₅ _ (rcB_ne C (by simp [pthr']))]; subst hx₅; wram_simp
  have hc₀ : ∀ a < f, y₅.mem a = x.mem a := fun a ha => by
    rw [hm₅ a (by omega), hm₄ a (by omega), hm₃ a (by omega), hm₂ a (by omega), hm₁ a ha]
  have hc₁ : ∀ a < F₁, y₅.mem a = y₁.mem a := fun a ha => by
    rw [hm₅ a (by omega), hm₄ a (by omega), hm₃ a (by omega), hm₂ a ha]
  have hc₂ : ∀ a < F₂, y₅.mem a = y₂.mem a := fun a ha => by
    rw [hm₅ a (by omega), hm₄ a (by omega), hm₃ a ha]
  have hc₃ : ∀ a < F₃, y₅.mem a = y₃.mem a := fun a ha => by
    rw [hm₅ a (by omega), hm₄ a ha]
  have hF₄f : F₄ ≤ f + CorrTableW.alloc n X.length β ℓ +
      ThresholdW.alloc X.length ℓ (corrDigits n ℓ) +
      CorrTableW.alloc n' X.length β ℓ + ThresholdW.alloc X.length ℓ (corrDigits n' ℓ) := by
    omega
  have h5 : 5 ≤ tailAlloc O.c n n' X.length (Algorithm.spanBasis H X).length S₁ S₂ β ℓ := by
    unfold tailAlloc; omega
  by_cases heq : Algorithm.thresholdF G X rho2 = Algorithm.thresholdF G' X' rho2'
  · -- equal thresholds: Lemma 7 on both sides and the selection
    have hord1 : y₅.regs (rcB C RatArith.ord) = 1 := by rw [hord₅, heq]; simp
    rw [ite_eq_right (not_not.2 heq)]
    wram_exec [hord1, y₅one]
    refine WP.name fun x₆ hx₆ => ?_
    have em₆ : x₆.mem = y₅.mem := by subst hx₆; rfl
    have g₆ : ∀ j : Fin (32 + (16 + (186 + C.r))), j.val < 19 → j ≠ frontier C →
        x₆.regs j = x.regs j := by
      intro j hj hjf
      subst hx₆; wram_simp
      exact g₅ j hj hjf
    wram_call (tail_exec C H hw x₆ (G := G) (G' := G') (X := X) (X' := X') (rho2 := rho2)
      (rho2' := rho2') (f := F₄) (β := β) (ℓ := ℓ)
      (by rw [g₆ _ (by simp [beta]) (by simp [beta, frontier]), hbeta])
      (by rw [g₆ _ (by simp [half]) (by simp [half, frontier]), hhalf])
      (by subst hx₆; wram_simp [y₅fr])
      (by rw [em₆, g₆ _ (by simp [pv]) (by simp [pv, frontier])]
          exact Proj.vecListAt_mono (hpv.mono_mem hc₀) (by omega))
      (by rw [em₆, g₆ _ (by simp [pv']) (by simp [pv', frontier])]
          exact Proj.vecListAt_mono (hpv'.mono_mem hc₀) (by omega))
      (by rw [em₆, show x₆.regs (ptab C) = f by subst hx₆; wram_simp [y₅tab]]
          exact (hT₁t.mono_mem hc₁).mono (by omega))
      (by rw [em₆, show x₆.regs (ptab' C) = F₂ by subst hx₆; wram_simp [y₅tab']]
          exact (hT₃t.mono_mem hc₃).mono (by omega))
      (by rw [em₆, show x₆.regs (pthr C) = F₁ by subst hx₆; wram_simp [y₅thr]]
          exact (hR₂.mono_mem hc₂).mono (by omega))
      (by rw [em₆, show x₆.regs (pthr' C) = F₃ by subst hx₆; wram_simp [y₅thr']]
          exact hR₄.mono_mem hm₅)
      (by rw [em₆, g₆ _ (by simp [pb]) (by simp [pb, frontier])]
          exact Proj.vecListAt_mono (hpb.mono_mem hc₀) (by omega))
      (by rw [em₆, g₆ _ (by simp [pb']) (by simp [pb', frontier])]
          exact Proj.vecListAt_mono (hpb'.mono_mem hc₀) (by omega))
      (by rw [g₆ _ (by simp [dl]) (by simp [dl, frontier]), hd]) hA hD
      (fun v hv j => hXb v hv j) (fun v hv j => hXb' v hv j) hBb hBb' hXd hXd' hsz.2 hsz'.2
      hTd hTd' (by rw [hT₁, hT₂, hS₁, hS₂]; exact hfit.of_le (by omega))) with
      y₆ ⟨hB₆, hlo₆, hhi₆, hmem₆, hout₆⟩
    rw [hT₁, hT₂, hS₁, hS₂] at hhi₆
    refine ⟨by simp only [hT₁, hT₂, hS₁, hS₂, hA]; omega, hB₆, by omega, by omega, fun a ha => ?_,
      fun j hj => ?_⟩
    · rw [hmem₆ a (by omega), em₆, hc₀ a ha]
    · rw [hout₆ j (by omega) (by simp [res]; intro h; rw [h] at hj; simp at hj)
        (by simp [frontier]; intro h; rw [h] at hj; simp at hj)
        (by simp [pw]; intro h; rw [h] at hj; simp at hj)
        (by simp [pw']; intro h; rw [h] at hj; simp at hj)]
      exact g₆ j (by omega) (by simp [frontier]; intro h; rw [h] at hj; simp at hj)
  · -- different thresholds: reject
    have hord1 : y₅.regs (rcB C RatArith.ord) ≠ 1 := by
      rw [hord₅]
      split_ifs <;> simp_all
    rw [ite_eq_left heq]
    wram_exec [hord1, y₅one]
    refine WP.name fun x₆ hx₆ => ?_
    have em₆ : x₆.mem = y₅.mem := by subst hx₆; rfl
    have hfr₆ : x₆.regs (frontier C) = F₄ := by subst hx₆; wram_simp [y₅fr]
    wram_call (writeTag_exec C x₆ (β := (Algorithm.Branch.reject : Algorithm.Branch n n'))
      (by simp [Algorithm.Branch.IsCut]) hfr₆ (hfit.of_le (by omega)) (fits_zero w)) with
      y₆ ⟨hB₆, hfr₆', hres₆, hmem₆, hout₆⟩
    refine ⟨by simp only [hA]; omega, hB₆, by omega, by omega, fun a ha => ?_,
      fun j hj => ?_⟩
    · rw [hmem₆ a (by omega), em₆, hc₀ a ha]
    · rw [hout₆ j (by omega) (by simp [res]; intro h; rw [h] at hj; simp at hj)
        (by simp [frontier]; intro h; rw [h] at hj; simp at hj)]
      subst hx₆; wram_simp
      exact g₅ j (by omega) (by simp [frontier]; intro h; rw [h] at hj; simp at hj)

set_option maxHeartbeats 4000000 in
/-- **Steps 1–2 of `Shell_D(X, X')` on the word RAM** (`branchF`). For `w ≥ 2`, the block parameter
`D` in `dd`, the Gram matrices `G`, `G'` (`MatAt`), the point lists `X`, `X'` (`VecListAt`), the
squared radii `ρ²`, `ρ'²` (`RatAt`) and the integral bases `spanBasis H X`, `spanBasis H X'`
(`VecListAt`, for any Hermite oracle `H`) below the frontier `f`, entries of at most `β` bits (and,
for `G`, `X`, `ρ²`, at most `ℓ` digits), `4 D + 8` and `f + T₁ + T₂ + alloc …` fitting a word, where
`T₁`, `T₂` are the cited bounds of [FSG23] at the integer matrices of Lemma 7 on the stars of `X`
and of `X'`, the program writes the branch `branchF O H D G G' X X' rho2 rho2'` (`BranchAt`: tag and
cut-basis pointers) at the address in `res`, within `T₁ + T₂ + time …` instructions. Memory below
`f` and the input registers are unchanged. -/
theorem exec (C : ShrunkSubspaceCode O) (H : Algorithm.HermiteOracle) {w : ℕ} (hw : 2 ≤ w)
    (x : Data (32 + (16 + (186 + C.r)))) {n n' : ℕ} {G : Matrix (Fin n) (Fin n) ℚ}
    {G' : Matrix (Fin n') (Fin n') ℚ} {X : List (Algorithm.Vec n)} {X' : List (Algorithm.Vec n')}
    {rho2 rho2' : ℚ} {D f β ℓ : ℕ}
    (hbeta : x.regs (beta C) = radix w) (hhalf : x.regs (half C) = w / 2)
    (hf : x.regs (frontier C) = f) (hdd : x.regs (dd C) = D)
    (hpg : MatAt w x.mem (x.regs (pg C)) G f) (hpg' : MatAt w x.mem (x.regs (pg' C)) G' f)
    (hpv : VecListAt w x.mem (x.regs (pv C)) X.get f)
    (hpv' : VecListAt w x.mem (x.regs (pv' C)) X'.get f)
    (hpr : RatAt w x.mem (x.regs (pr C)) rho2 f) (hpr' : RatAt w x.mem (x.regs (pr' C)) rho2' f)
    (hpb : VecListAt w x.mem (x.regs (pb C)) (Algorithm.spanBasis H X).get f)
    (hpb' : VecListAt w x.mem (x.regs (pb' C)) (Algorithm.spanBasis H X').get f)
    (hGb : ∀ i j, ratBits (G i j) ≤ β) (hGd : ∀ i j, ratDigits w (G i j) ≤ ℓ)
    (hXb : ∀ v ∈ X, ∀ i, ratBits (v i) ≤ β) (hXd : ∀ v ∈ X, ∀ i, ratDigits w (v i) ≤ ℓ)
    (hrb : ratBits rho2 ≤ β) (hrd : ratDigits w rho2 ≤ ℓ)
    (hBb : ∀ v ∈ Algorithm.spanBasis H X, ∀ j, ratBits (v j) ≤ β)
    (hGb' : ∀ i j, ratBits (G' i j) ≤ β) (hGd' : ∀ i j, ratDigits w (G' i j) ≤ ℓ)
    (hXb' : ∀ v ∈ X', ∀ i, ratBits (v i) ≤ β) (hXd' : ∀ v ∈ X', ∀ i, ratDigits w (v i) ≤ ℓ)
    (hrb' : ratBits rho2' ≤ β) (hrd' : ratDigits w rho2' ≤ ℓ)
    (hBb' : ∀ v ∈ Algorithm.spanBasis H X', ∀ j, ratBits (v j) ≤ β)
    (hD : Fits w (4 * D + 8))
    (hfit : Fits w (f + citedPolyBound C.c (intMatFamilySize
        (Algorithm.dichotomyMatrices (Algorithm.spanBasis H X)
        (Algorithm.starListsF G X rho2 (Algorithm.thresholdF G X rho2)))) +
      citedPolyBound C.c (intMatFamilySize
        (Algorithm.dichotomyMatrices (Algorithm.spanBasis H X')
        (Algorithm.starListsF G' X' rho2' (Algorithm.thresholdF G' X' rho2')))) +
      alloc O.c n n' X.length (Algorithm.spanBasis H X).length
        (Algorithm.starListsF G X rho2 (Algorithm.thresholdF G X rho2)).length
        (Algorithm.starListsF G' X' rho2' (Algorithm.thresholdF G' X' rho2')).length β ℓ)) :
    ∃ y, ExecWithin w (program C) x y
        (citedPolyBound C.c (intMatFamilySize
        (Algorithm.dichotomyMatrices (Algorithm.spanBasis H X)
        (Algorithm.starListsF G X rho2 (Algorithm.thresholdF G X rho2)))) +
        citedPolyBound C.c (intMatFamilySize
        (Algorithm.dichotomyMatrices (Algorithm.spanBasis H X')
        (Algorithm.starListsF G' X' rho2' (Algorithm.thresholdF G' X' rho2')))) +
        time O.c n n' X.length (Algorithm.spanBasis H X).length
        (Algorithm.starListsF G X rho2 (Algorithm.thresholdF G X rho2)).length
        (Algorithm.starListsF G' X' rho2' (Algorithm.thresholdF G' X' rho2')).length β ℓ D) ∧
      BranchAt w y.mem (y.regs (res C)) (Algorithm.branchF O H D G G' X X' rho2 rho2')
        (y.regs (frontier C)) ∧
      f ≤ y.regs (frontier C) ∧
      y.regs (frontier C) ≤ f + citedPolyBound C.c (intMatFamilySize
        (Algorithm.dichotomyMatrices (Algorithm.spanBasis H X)
        (Algorithm.starListsF G X rho2 (Algorithm.thresholdF G X rho2)))) +
        citedPolyBound C.c (intMatFamilySize
        (Algorithm.dichotomyMatrices (Algorithm.spanBasis H X')
        (Algorithm.starListsF G' X' rho2' (Algorithm.thresholdF G' X' rho2')))) +
        alloc O.c n n' X.length (Algorithm.spanBasis H X).length
        (Algorithm.starListsF G X rho2 (Algorithm.thresholdF G X rho2)).length
        (Algorithm.starListsF G' X' rho2' (Algorithm.thresholdF G' X' rho2')).length β ℓ ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      ∀ j : Fin (32 + (16 + (186 + C.r))), j.val < 11 → y.regs j = x.regs j := by
  obtain ⟨T₁, hT₁⟩ : ∃ T, citedPolyBound C.c (intMatFamilySize
        (Algorithm.dichotomyMatrices (Algorithm.spanBasis H X)
        (Algorithm.starListsF G X rho2 (Algorithm.thresholdF G X rho2)))) = T := ⟨_, rfl⟩
  obtain ⟨T₂, hT₂⟩ : ∃ T, citedPolyBound C.c (intMatFamilySize
        (Algorithm.dichotomyMatrices (Algorithm.spanBasis H X')
        (Algorithm.starListsF G' X' rho2' (Algorithm.thresholdF G' X' rho2')))) = T := ⟨_, rfl⟩
  obtain ⟨S₁, hS₁⟩ : ∃ S, (Algorithm.starListsF G X rho2 (Algorithm.thresholdF G X rho2)).length =
    S := ⟨_, rfl⟩
  obtain ⟨S₂, hS₂⟩ : ∃ S, (Algorithm.starListsF G' X' rho2'
    (Algorithm.thresholdF G' X' rho2')).length = S := ⟨_, rfl⟩
  rw [hT₁, hT₂, hS₁, hS₂] at hfit ⊢
  have hal : alloc O.c n n' X.length (Algorithm.spanBasis H X).length S₁ S₂ β ℓ =
      RatCmp.alloc (2 * ℓ) +
        midAlloc O.c n n' X.length (Algorithm.spanBasis H X).length S₁ S₂ β ℓ := rfl
  have htm : time O.c n n' X.length (Algorithm.spanBasis H X).length S₁ S₂ β ℓ D =
      RatCmp.time (2 * ℓ) + GateW.time X.length D +
        midTime O.c n n' X.length (Algorithm.spanBasis H X).length S₁ S₂ β ℓ + 60 := rfl
  have h5 : 5 ≤ midAlloc O.c n n' X.length (Algorithm.spanBasis H X).length S₁ S₂ β ℓ := by
    unfold midAlloc tailAlloc; omega
  have hA0 : x.mem (x.regs (pv C)) = X.length := hpv.2.1
  have hA0' : x.mem (x.regs (pv' C)) = X'.length := hpv'.2.1
  have hB0 : x.mem (x.regs (pb C)) = (Algorithm.spanBasis H X).length := hpb.2.1
  have hB0' : x.mem (x.regs (pb' C)) = (Algorithm.spanBasis H X').length := hpb'.2.1
  have hAf : X.length + 1 ≤ f := by have := hpv.1; omega
  have hf3 : Fits w (f + 3) := hfit.of_le (by omega)
  have h1 : Fits w 1 := hfit.of_le (by omega)
  have h2 : Fits w 2 := (fits_self w).of_le hw
  have hfit0 : Fits w 0 := fits_zero w
  have i₃ := rcB_injective C
  have i₄ := gtB_injective C
  unfold program
  by_cases c1 : X.length = X'.length
  · by_cases c2 : X.length < 2
    · -- `|X| = |X'| ≤ 1`: the trivial base case
      have hbr : Algorithm.branchF O H D G G' X X' rho2 rho2' = .trivial :=
        Algorithm.branchF_eq_trivial c1 (by omega)
      rw [hbr]
      wram_exec [hA0, hA0', c1, c2]
      refine WP.name fun x₁ hx₁ => ?_
      wram_call (writeTag_exec C x₁ (β := (Algorithm.Branch.trivial : Algorithm.Branch n n'))
        (by simp [Algorithm.Branch.IsCut]) (by subst hx₁; wram_simp [hf]) hf3 h1) with
        y₁ ⟨hB₁, hfr₁, hres₁, hmem₁, hout₁⟩
      refine ⟨by omega, hB₁, by omega, by omega, fun a ha => ?_, fun j hj => ?_⟩
      · rw [hmem₁ a ha]; subst hx₁; wram_simp
      · rw [hout₁ j (by omega) (by simp [res]; intro h; rw [h] at hj; simp at hj)
          (by simp [frontier]; intro h; rw [h] at hj; simp at hj)]
        subst hx₁; wram_simp
    · by_cases c3 : (Algorithm.spanBasis H X).length = (Algorithm.spanBasis H X').length
      · -- the squared radii
        have hdig : ratDigits w rho2 + ratDigits w rho2' ≤ 2 * ℓ := by omega
        have hrcT := ShellW.ratCmp_time_mono hdig
        have hrcA := ShellW.ratCmp_alloc_mono hdig
        wram_exec [hA0, hA0', c1, c2, hB0, hB0', c3, hbeta, hf]
        refine WP.name fun x₁ hx₁ => ?_
        have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
        wram_call (RatCmp.exec_rename (rcB C) i₃ hw x₁ (q₁ := rho2) (q₂ := rho2') (f := f)
          (by subst hx₁; wram_simp) (by subst hx₁; wram_simp)
          (by rw [em₁, show x₁.regs (rcB C RatArith.pa) = x.regs (pr C) by subst hx₁; wram_simp]
              exact hpr)
          (by rw [em₁, show x₁.regs (rcB C RatArith.pb) = x.regs (pr' C) by subst hx₁; wram_simp]
              exact hpr')
          (hfit.of_le (by omega))) with
          y₁ ⟨hord₁, -, hmem₁, -, -, -, hout₁⟩
        have hm₁ : ∀ a < f, y₁.mem a = x.mem a := fun a ha => by rw [hmem₁ a ha, em₁]
        have g₁ : ∀ j : Fin (32 + (16 + (186 + C.r))), j.val < 32 → y₁.regs j = x₁.regs j :=
          fun j hj => hout₁ j (rcB_ne C hj)
        have y₁one : y₁.regs (one C) = 1 := by rw [g₁ _ (by simp [one])]; subst hx₁; wram_simp
        have f₁ : ∀ j : Fin (32 + (16 + (186 + C.r))), j.val < 11 → y₁.regs j = x.regs j := by
          intro j hj
          rw [g₁ j (by omega)]
          have n₁ := Ne.symm (rcB_ne C (j := j) (by omega) RatArith.pa)
          have n₂ := Ne.symm (rcB_ne C (j := j) (by omega) RatArith.pb)
          have n₃ := Ne.symm (rcB_ne C (j := j) (by omega) RatArith.beta)
          have n₄ := Ne.symm (rcB_ne C (j := j) (by omega) RatArith.frontier)
          subst hx₁; wram_simp
        by_cases c4 : rho2 = rho2'
        · have hord : y₁.regs (rcB C RatArith.ord) = 1 := by rw [hord₁, c4]; simp
          -- the window test
          have hAD : Fits w (X.length + 1) := hfit.of_le (by omega)
          wram_exec [hord, y₁one, g₁ (aA C) (by simp [aA]), f₁ (dd C) (by simp [dd]), hdd]
          refine WP.name fun x₂ hx₂ => ?_
          wram_call (GateW.exec_rename (gtB C) i₄ hw x₂ (A := X.length) (D := D)
            (by subst hx₂; wram_simp; subst hx₁; wram_simp [hA0]; omega)
            (by subst hx₂; wram_simp) hAD hD) with
            y₂ ⟨hg₂, hmem₂, -, -, hout₂⟩
          have g₂ : ∀ j : Fin (32 + (16 + (186 + C.r))), j.val < 32 → y₂.regs j = x₂.regs j :=
            fun j hj => hout₂ j (gtB_ne C hj)
          have y₂one : y₂.regs (one C) = 1 := by
            rw [g₂ _ (by simp [one])]; subst hx₂; wram_simp [y₁one]
          have f₂ : ∀ j : Fin (32 + (16 + (186 + C.r))), j.val < 11 → y₂.regs j = x.regs j := by
            intro j hj
            rw [g₂ j (by omega)]
            have n₁ := Ne.symm (gtB_ne C (j := j) (by omega) GateW.len)
            have n₂ := Ne.symm (gtB_ne C (j := j) (by omega) GateW.dd)
            subst hx₂; wram_simp
            exact f₁ j hj
          by_cases c5 : window X.length < largeShellCutoff D
          · -- a small window: the Gram-graph base case
            have hbr : Algorithm.branchF O H D G G' X X' rho2 rho2' = .gramGraph :=
              Algorithm.branchF_eq_gramGraph c1 (by omega) c3 c4 c5
            rw [hbr]
            have hg : y₂.regs (gtB C GateW.res) = 1 := by rw [hg₂, ite_eq_left c5]
            wram_exec [hg, y₂one]
            refine WP.name fun x₃ hx₃ => ?_
            wram_call (writeTag_exec C x₃
              (β := (Algorithm.Branch.gramGraph : Algorithm.Branch n n'))
              (by simp [Algorithm.Branch.IsCut])
              (by subst hx₃; wram_simp; rw [g₂ _ (by simp [frontier])]; subst hx₂; wram_simp
                  rw [g₁ _ (by simp [frontier])]; subst hx₁; wram_simp [hf]) hf3 h2) with
              y₃ ⟨hB₃, hfr₃, hres₃, hmem₃, hout₃⟩
            refine ⟨by omega, hB₃, by omega, by omega, fun a ha => ?_, fun j hj => ?_⟩
            · rw [hmem₃ a ha]; subst hx₃; wram_simp; rw [hmem₂]; subst hx₂; wram_simp
              exact hm₁ a ha
            · rw [hout₃ j (by omega) (by simp [res]; intro h; rw [h] at hj; simp at hj)
                (by simp [frontier]; intro h; rw [h] at hj; simp at hj)]
              subst hx₃; wram_simp
              exact f₂ j hj
          · -- a large window: the thresholds, Lemma 7 and the selection
            have hbr : Algorithm.branchF O H D G G' X X' rho2 rho2' =
                if Algorithm.thresholdF G X rho2 ≠ Algorithm.thresholdF G' X' rho2' then .reject
                else Algorithm.selectBranchF (Algorithm.spanBasis H X).length
                  (Algorithm.starCutF O H G X rho2) (Algorithm.starCutF O H G' X' rho2') := by
              unfold Algorithm.branchF
              rw [ite_eq_right (not_not.2 c1), ite_eq_right (by omega), ite_eq_right (not_not.2 c3),
                ite_eq_right (not_not.2 c4), ite_eq_right c5]
            rw [hbr]
            have hg : y₂.regs (gtB C GateW.res) ≠ 1 := by rw [hg₂, ite_eq_right c5]; simp
            wram_exec [hg, y₂one]
            refine WP.name fun x₃ hx₃ => ?_
            have em₃ : x₃.mem = y₂.mem := by subst hx₃; rfl
            have hm₃ : ∀ a < f, x₃.mem a = x.mem a := fun a ha => by
              rw [em₃, hmem₂, show x₂.mem = y₁.mem by subst hx₂; rfl, hm₁ a ha]
            have f₃ : ∀ j : Fin (32 + (16 + (186 + C.r))), j.val < 11 → x₃.regs j = x.regs j := by
              intro j hj
              subst hx₃; wram_simp
              exact f₂ j hj
            wram_call (mid_exec C H hw x₃ (G := G) (G' := G') (X := X) (X' := X') (rho2 := rho2)
              (rho2' := rho2') (f := f) (β := β) (ℓ := ℓ)
              (by rw [f₃ _ (by simp [beta]), hbeta]) (by rw [f₃ _ (by simp [half]), hhalf])
              (by subst hx₃; wram_simp; rw [g₂ _ (by simp [frontier])]; subst hx₂; wram_simp
                  rw [g₁ _ (by simp [frontier])]; subst hx₁; wram_simp [hf])
              (by subst hx₃; wram_simp [y₂one])
              (by rw [f₃ _ (by simp [pg])]; exact hpg.mono_mem hm₃)
              (by rw [f₃ _ (by simp [pg'])]; exact hpg'.mono_mem hm₃)
              (by rw [f₃ _ (by simp [pv])]; exact hpv.mono_mem hm₃)
              (by rw [f₃ _ (by simp [pv'])]; exact hpv'.mono_mem hm₃)
              (by rw [f₃ _ (by simp [pr])]; exact hpr.mono_mem hm₃)
              (by rw [f₃ _ (by simp [pr'])]; exact hpr'.mono_mem hm₃)
              (by rw [f₃ _ (by simp [pb])]; exact hpb.mono_mem hm₃)
              (by rw [f₃ _ (by simp [pb'])]; exact hpb'.mono_mem hm₃)
              (by subst hx₃; wram_simp; rw [g₂ _ (by simp [dl])]; subst hx₂; wram_simp
                  rw [g₁ _ (by simp [dl])]; subst hx₁; wram_simp [hB0]; omega)
              c1.symm c3.symm hGb hGd hXb hXd hrb hrd hBb hGb' hGd' hXb' hXd' hrb' hrd' hBb'
              (by rw [hT₁, hT₂, hS₁, hS₂]; exact hfit.of_le (by omega))) with
              y₃ ⟨hB₃, hlo₃, hhi₃, hmem₃, hout₃⟩
            rw [hT₁, hT₂, hS₁, hS₂] at hhi₃
            refine ⟨by simp only [hT₁, hT₂, hS₁, hS₂]; omega, hB₃, by omega, by omega,
              fun a ha => by rw [hmem₃ a ha, hm₃ a ha], fun j hj => by rw [hout₃ j hj, f₃ j hj]⟩
        · -- different squared radii: reject
          have hbr : Algorithm.branchF O H D G G' X X' rho2 rho2' = .reject := by
            unfold Algorithm.branchF
            rw [ite_eq_right (not_not.2 c1), ite_eq_right (by omega), ite_eq_right (not_not.2 c3),
              ite_eq_left c4]
          rw [hbr]
          have hord : y₁.regs (rcB C RatArith.ord) ≠ 1 := by
            rw [hord₁]
            split_ifs <;> simp_all
          wram_exec [hord, y₁one]
          refine WP.name fun x₂ hx₂ => ?_
          wram_call (writeTag_exec C x₂ (β := (Algorithm.Branch.reject : Algorithm.Branch n n'))
            (by simp [Algorithm.Branch.IsCut])
            (by subst hx₂; wram_simp; rw [g₁ _ (by simp [frontier])]; subst hx₁; wram_simp [hf])
            hf3 hfit0) with
            y₂ ⟨hB₂, hfr₂, hres₂, hmem₂, hout₂⟩
          refine ⟨by omega, hB₂, by omega, by omega, fun a ha => ?_, fun j hj => ?_⟩
          · rw [hmem₂ a ha]; subst hx₂; wram_simp; exact hm₁ a ha
          · rw [hout₂ j (by omega) (by simp [res]; intro h; rw [h] at hj; simp at hj)
              (by simp [frontier]; intro h; rw [h] at hj; simp at hj)]
            subst hx₂; wram_simp
            exact f₁ j hj
      · -- different dimensions: reject
        have hbr : Algorithm.branchF O H D G G' X X' rho2 rho2' = .reject := by
          unfold Algorithm.branchF
          rw [ite_eq_right (not_not.2 c1), ite_eq_right (by omega), ite_eq_left c3]
        rw [hbr]
        wram_exec [hA0, hA0', c1, c2, hB0, hB0', c3]
        refine WP.name fun x₁ hx₁ => ?_
        wram_call (writeTag_exec C x₁ (β := (Algorithm.Branch.reject : Algorithm.Branch n n'))
          (by simp [Algorithm.Branch.IsCut]) (by subst hx₁; wram_simp [hf]) hf3 hfit0) with
          y₁ ⟨hB₁, hfr₁, hres₁, hmem₁, hout₁⟩
        refine ⟨by omega, hB₁, by omega, by omega, fun a ha => ?_, fun j hj => ?_⟩
        · rw [hmem₁ a ha]; subst hx₁; wram_simp
        · rw [hout₁ j (by omega) (by simp [res]; intro h; rw [h] at hj; simp at hj)
            (by simp [frontier]; intro h; rw [h] at hj; simp at hj)]
          subst hx₁; wram_simp
  · -- different cardinalities: reject
    have hbr : Algorithm.branchF O H D G G' X X' rho2 rho2' = .reject := by
      unfold Algorithm.branchF
      rw [ite_eq_left c1]
    rw [hbr]
    wram_exec [hA0, hA0', c1]
    refine WP.name fun x₁ hx₁ => ?_
    wram_call (writeTag_exec C x₁ (β := (Algorithm.Branch.reject : Algorithm.Branch n n'))
      (by simp [Algorithm.Branch.IsCut]) (by subst hx₁; wram_simp [hf]) hf3 hfit0) with
      y₁ ⟨hB₁, hfr₁, hres₁, hmem₁, hout₁⟩
    refine ⟨by omega, hB₁, by omega, by omega, fun a ha => ?_, fun j hj => ?_⟩
    · rw [hmem₁ a ha]; subst hx₁; wram_simp
    · rw [hout₁ j (by omega) (by simp [res]; intro h; rw [h] at hj; simp at hj)
        (by simp [frontier]; intro h; rw [h] at hj; simp at hj)]
      subst hx₁; wram_simp

/-- **Steps 1–2 of `Shell_D` on renamed registers.** `BranchW.exec` for the program run on the
registers chosen by an injective `g`; the registers outside the image of `g` are unchanged. -/
theorem exec_rename (C : ShrunkSubspaceCode O) (H : Algorithm.HermiteOracle) {r' : ℕ}
    {g : Fin (32 + (16 + (186 + C.r))) → Fin r'} (hg : g.Injective) {w : ℕ} (hw : 2 ≤ w)
    (x : Data r') {n n' : ℕ} {G : Matrix (Fin n) (Fin n) ℚ}
    {G' : Matrix (Fin n') (Fin n') ℚ} {X : List (Algorithm.Vec n)} {X' : List (Algorithm.Vec n')}
    {rho2 rho2' : ℚ} {D f β ℓ : ℕ}
    (hbeta : x.regs (g (beta C)) = radix w) (hhalf : x.regs (g (half C)) = w / 2)
    (hf : x.regs (g (frontier C)) = f) (hdd : x.regs (g (dd C)) = D)
    (hpg : MatAt w x.mem (x.regs (g (pg C))) G f) (hpg' : MatAt w x.mem (x.regs (g (pg' C))) G' f)
    (hpv : VecListAt w x.mem (x.regs (g (pv C))) X.get f)
    (hpv' : VecListAt w x.mem (x.regs (g (pv' C))) X'.get f)
    (hpr : RatAt w x.mem (x.regs (g (pr C))) rho2 f)
    (hpr' : RatAt w x.mem (x.regs (g (pr' C))) rho2' f)
    (hpb : VecListAt w x.mem (x.regs (g (pb C))) (Algorithm.spanBasis H X).get f)
    (hpb' : VecListAt w x.mem (x.regs (g (pb' C))) (Algorithm.spanBasis H X').get f)
    (hGb : ∀ i j, ratBits (G i j) ≤ β) (hGd : ∀ i j, ratDigits w (G i j) ≤ ℓ)
    (hXb : ∀ v ∈ X, ∀ i, ratBits (v i) ≤ β) (hXd : ∀ v ∈ X, ∀ i, ratDigits w (v i) ≤ ℓ)
    (hrb : ratBits rho2 ≤ β) (hrd : ratDigits w rho2 ≤ ℓ)
    (hBb : ∀ v ∈ Algorithm.spanBasis H X, ∀ j, ratBits (v j) ≤ β)
    (hGb' : ∀ i j, ratBits (G' i j) ≤ β) (hGd' : ∀ i j, ratDigits w (G' i j) ≤ ℓ)
    (hXb' : ∀ v ∈ X', ∀ i, ratBits (v i) ≤ β) (hXd' : ∀ v ∈ X', ∀ i, ratDigits w (v i) ≤ ℓ)
    (hrb' : ratBits rho2' ≤ β) (hrd' : ratDigits w rho2' ≤ ℓ)
    (hBb' : ∀ v ∈ Algorithm.spanBasis H X', ∀ j, ratBits (v j) ≤ β)
    (hD : Fits w (4 * D + 8))
    (hfit : Fits w (f + citedPolyBound C.c (intMatFamilySize
        (Algorithm.dichotomyMatrices (Algorithm.spanBasis H X)
        (Algorithm.starListsF G X rho2 (Algorithm.thresholdF G X rho2)))) +
      citedPolyBound C.c (intMatFamilySize
        (Algorithm.dichotomyMatrices (Algorithm.spanBasis H X')
        (Algorithm.starListsF G' X' rho2' (Algorithm.thresholdF G' X' rho2')))) +
      alloc O.c n n' X.length (Algorithm.spanBasis H X).length
        (Algorithm.starListsF G X rho2 (Algorithm.thresholdF G X rho2)).length
        (Algorithm.starListsF G' X' rho2' (Algorithm.thresholdF G' X' rho2')).length β ℓ)) :
    ∃ y, ExecWithin w ((program C).rename g) x y
        (citedPolyBound C.c (intMatFamilySize
        (Algorithm.dichotomyMatrices (Algorithm.spanBasis H X)
        (Algorithm.starListsF G X rho2 (Algorithm.thresholdF G X rho2)))) +
        citedPolyBound C.c (intMatFamilySize
        (Algorithm.dichotomyMatrices (Algorithm.spanBasis H X')
        (Algorithm.starListsF G' X' rho2' (Algorithm.thresholdF G' X' rho2')))) +
        time O.c n n' X.length (Algorithm.spanBasis H X).length
        (Algorithm.starListsF G X rho2 (Algorithm.thresholdF G X rho2)).length
        (Algorithm.starListsF G' X' rho2' (Algorithm.thresholdF G' X' rho2')).length β ℓ D) ∧
      BranchAt w y.mem (y.regs (g (res C))) (Algorithm.branchF O H D G G' X X' rho2 rho2')
        (y.regs (g (frontier C))) ∧
      f ≤ y.regs (g (frontier C)) ∧
      y.regs (g (frontier C)) ≤ f + citedPolyBound C.c (intMatFamilySize
        (Algorithm.dichotomyMatrices (Algorithm.spanBasis H X)
        (Algorithm.starListsF G X rho2 (Algorithm.thresholdF G X rho2)))) +
        citedPolyBound C.c (intMatFamilySize
        (Algorithm.dichotomyMatrices (Algorithm.spanBasis H X')
        (Algorithm.starListsF G' X' rho2' (Algorithm.thresholdF G' X' rho2')))) +
        alloc O.c n n' X.length (Algorithm.spanBasis H X).length
        (Algorithm.starListsF G X rho2 (Algorithm.thresholdF G X rho2)).length
        (Algorithm.starListsF G' X' rho2' (Algorithm.thresholdF G' X' rho2')).length β ℓ ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      (∀ j : Fin (32 + (16 + (186 + C.r))), j.val < 11 → y.regs (g j) = x.regs (g j)) ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅⟩, hframe⟩ := ExecWithin.rename_post hg
    (exec C H hw (x.comap g) hbeta hhalf hf hdd hpg hpg' hpv hpv' hpr hpr' hpb hpb' hGb hGd hXb
      hXd hrb hrd hBb hGb' hGd' hXb' hXd' hrb' hrd' hBb' hD hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, hframe⟩

end BranchW

/-! ### Monotonicity of the costs in the dimension of `⟨X⟩` and the number of stars -/

section Mono

/-- `coordBits` is monotone. -/
theorem coordBits_mono {n d d' β β' : ℕ} (hd : d ≤ d') (hβ : β ≤ β') :
    DichotomyW.coordBits n d β ≤ DichotomyW.coordBits n d' β' := by
  unfold DichotomyW.coordBits
  have h := DichotomyW.stageEntryBound_mono' (m := n) (m' := n) (k := d + 1) (k' := d' + 1)
    (B := 2 ^ ((d + 2) * β)) (B' := 2 ^ ((d' + 2) * β')) le_rfl (by omega)
    (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul (by omega) hβ))
  exact Nat.succ_le_succ (Nat.log_mono_right h)

/-- `elimBits` is monotone. -/
theorem elimBits_mono {n N N' β β' : ℕ} (hN : N ≤ N') (hβ : β ≤ β') :
    DichotomyW.Block.elimBits n N β ≤ DichotomyW.Block.elimBits n N' β' := by
  unfold DichotomyW.Block.elimBits
  have h := DichotomyW.stageEntryBound_mono' (m := N) (m' := N') (k := n) (k' := n)
    (B := 2 ^ ((n + 1) * β)) (B' := 2 ^ ((n + 1) * β')) hN le_rfl
    (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul le_rfl hβ))
  exact Nat.succ_le_succ (Nat.log_mono_right h)

/-- `projBits` is monotone. -/
theorem projBits_mono {c n d d' s s' β β' : ℕ} (hd : d ≤ d') (hs : s ≤ s') (hβ : β ≤ β') :
    DichotomyW.projBits c n d s β ≤ DichotomyW.projBits c n d' s' β' := by
  have h := coordBits_mono (n := n) hd hβ
  unfold DichotomyW.projBits
  gcongr

/-- `RatSolveTail.time` is monotone. -/
theorem ratSolveTail_time_mono {m n n' K K' : ℕ} (hn : n ≤ n') (hK : K ≤ K') :
    RatSolveTail.time m n K ≤ RatSolveTail.time m n' K' := by
  unfold RatSolveTail.time RatSolveTail.colTime RatSolveTail.pivotTime RatMake.time
  gcongr

/-- `RatSolveW.time` is monotone. -/
theorem ratSolveW_time_mono {m n n' b b' K K' : ℕ} (hn : n ≤ n') (hb : b ≤ b') (hK : K ≤ K') :
    RatSolveW.time m n b K ≤ RatSolveW.time m n' b' K' := by
  unfold RatSolveW.time AugmentW.time
  have h₁ := DichotomyW.clearDenomsW_time_mono (m := m) (m' := m) (k := n + 1) (k' := n' + 1)
    le_rfl (by omega) hb
  have h₂ := DichotomyW.bareissElimColsW_time_mono (m := m) (m' := m) (k := n + 1)
    (k' := n' + 1) le_rfl (by omega) hn hK
  have h₃ := ratSolveTail_time_mono (m := m) hn hK
  have h₄ : m * (7 * n + 18) ≤ m * (7 * n' + 18) := by gcongr
  omega

/-- `DichotomyW.time` is monotone in the dimension `d` of `⟨BV⟩` and the number `s` of lists. -/
theorem dichotomyW_time_mono {c n d d' s s' N β : ℕ} (hd : d ≤ d') (hs : s ≤ s') :
    DichotomyW.time c n d s N β ≤ DichotomyW.time c n d' s' N β := by
  have hc := coordBits_mono (n := n) (β := β) (β' := β) hd le_rfl
  have hr := ratSolveW_time_mono (m := n) (b := β) (b' := β) hd le_rfl hc
  have hcd := DichotomyW.clearDenomsW_time_mono (m := 1) (m' := 1) le_rfl
    (Nat.mul_le_mul_right n hd) hc
  have hp := projBits_mono (c := c) (n := n) (β := β) (β' := β) hd hs le_rfl
  unfold DichotomyW.time DichotomyW.PhaseA.time DichotomyW.PhaseB.time DichotomyW.Block.time
    DichotomyW.Block.blockTime DichotomyW.Block.midTime DichotomyW.Block.backTime
    DichotomyW.Coord.time DichotomyW.Coord.bodyTime DichotomyW.PhaseB.bodyTime
    DichotomyW.PhaseB.outBits DichotomyW.PhaseB.noutBound DichotomyW.Family.time
    DichotomyW.Gather.time DichotomyW.ChainToArray.time ZeroVecW.time
  gcongr

/-- `DichotomyW.Block.frontTime` is monotone. -/
theorem frontTime_mono {n N N' β β' : ℕ} (hN : N ≤ N') (hβ : β ≤ β') :
    DichotomyW.Block.frontTime n N β ≤ DichotomyW.Block.frontTime n N' β' := by
  unfold DichotomyW.Block.frontTime DichotomyW.Gather.time
  have h₁ := DichotomyW.clearDenomsW_time_mono (k := n) (k' := n) hN le_rfl hβ
  have h₂ := DichotomyW.bareissElimColsW_time_mono (k := n) (k' := n) (c := n) (c' := n) hN
    le_rfl le_rfl (elimBits_mono (n := n) hN hβ)
  have h₃ : N * n * 14 ≤ N' * n * 14 := by gcongr
  omega

/-- `RatSolveTail.alloc` is monotone. -/
theorem ratSolveTail_alloc_mono {n n' K K' : ℕ} (hn : n ≤ n') (hK : K ≤ K') :
    RatSolveTail.alloc n K ≤ RatSolveTail.alloc n' K' := by
  unfold RatSolveTail.alloc RatSolveTail.colAlloc RatMake.alloc
  gcongr

/-- `RatSolveW.alloc` is monotone. -/
theorem ratSolveW_alloc_mono {m n n' b b' K K' : ℕ} (hn : n ≤ n') (hb : b ≤ b') (hK : K ≤ K') :
    RatSolveW.alloc m n b K ≤ RatSolveW.alloc m n' b' K' := by
  unfold RatSolveW.alloc AugmentW.alloc
  have h₁ := DichotomyW.clearDenomsW_alloc_mono (m := m) (m' := m) (k := n + 1) (k' := n' + 1)
    le_rfl (by omega) hb
  have h₂ := DichotomyW.bareissElimColsW_alloc_mono (m := m) (m' := m) (k := n + 1)
    (k' := n' + 1) le_rfl (by omega) hn hK
  have h₃ := ratSolveTail_alloc_mono hn hK
  have h₄ : m * (n + 1) ≤ m * (n' + 1) := by gcongr
  omega

/-- `DichotomyW.alloc` is monotone in the dimension `d` of `⟨BV⟩` and the number `s` of lists. -/
theorem dichotomyW_alloc_mono {c n d d' s s' N β : ℕ} (hd : d ≤ d') (hs : s ≤ s') :
    DichotomyW.alloc c n d s N β ≤ DichotomyW.alloc c n d' s' N β := by
  have hc := coordBits_mono (n := n) (β := β) (β' := β) hd le_rfl
  have hr := ratSolveW_alloc_mono (m := n) (b := β) (b' := β) hd le_rfl hc
  have hcd := DichotomyW.clearDenomsW_alloc_mono (m := 1) (m' := 1) le_rfl
    (Nat.mul_le_mul_right n hd) hc
  have hp := projBits_mono (c := c) (n := n) (β := β) (β' := β) hd hs le_rfl
  unfold DichotomyW.alloc DichotomyW.PhaseA.alloc DichotomyW.PhaseB.alloc DichotomyW.Block.alloc
    DichotomyW.Block.blockAlloc DichotomyW.Block.midAlloc DichotomyW.Block.backAlloc
    DichotomyW.Coord.alloc DichotomyW.Coord.bodyAlloc DichotomyW.PhaseB.bodyAlloc
    DichotomyW.PhaseB.outBits DichotomyW.PhaseB.noutBound DichotomyW.Family.alloc ZeroVecW.alloc
  gcongr

/-- `DichotomyW.Block.frontAlloc` is monotone. -/
theorem frontAlloc_mono {n N N' β β' : ℕ} (hN : N ≤ N') (hβ : β ≤ β') :
    DichotomyW.Block.frontAlloc n N β ≤ DichotomyW.Block.frontAlloc n N' β' := by
  unfold DichotomyW.Block.frontAlloc
  have h₁ := DichotomyW.clearDenomsW_alloc_mono (k := n) (k' := n) hN le_rfl hβ
  have h₂ := DichotomyW.bareissElimColsW_alloc_mono (k := n) (k' := n) (c := n) (c' := n) hN
    le_rfl le_rfl (elimBits_mono (n := n) hN hβ)
  have h₃ : N * n ≤ N' * n := by gcongr
  omega

/-- `noutBound` is monotone. -/
theorem noutBound_mono {n d d' s s' : ℕ} (hd : d ≤ d') (hs : s ≤ s') :
    DichotomyW.PhaseB.noutBound n d s ≤ DichotomyW.PhaseB.noutBound n d' s' := by
  unfold DichotomyW.PhaseB.noutBound
  gcongr

/-- `cutBits` is monotone. -/
theorem cutBits_mono {c n d d' s s' β : ℕ} (hd : d ≤ d') (hs : s ≤ s') :
    CutCoreW.cutBits c n d s β ≤ CutCoreW.cutBits c n d' s' β := by
  have := projBits_mono (c := c) (n := n) (β := β) (β' := β) hd hs le_rfl
  unfold CutCoreW.cutBits
  gcongr

/-- `CutCoreW.time` is monotone in `d` and `s`. -/
theorem cutCoreW_time_mono {c n k d d' s s' β ℓ L : ℕ} (hd : d ≤ d') (hs : s ≤ s') :
    CutCoreW.time c n k d s β ℓ L ≤ CutCoreW.time c n k d' s' β ℓ L := by
  unfold CutCoreW.time
  have h₁ := dichotomyW_time_mono (c := c) (n := n) (N := k + 1) (β := β) hd hs
  have h₂ := frontTime_mono (n := n) (noutBound_mono (n := n) hd hs)
    (cutBits_mono (c := c) (n := n) (β := β) hd hs)
  omega

/-- `CutCoreW.alloc` is monotone in `d` and `s`. -/
theorem cutCoreW_alloc_mono {c n k d d' s s' β ℓ L : ℕ} (hd : d ≤ d') (hs : s ≤ s') :
    CutCoreW.alloc c n k d s β ℓ L ≤ CutCoreW.alloc c n k d' s' β ℓ L := by
  unfold CutCoreW.alloc
  have h₁ := dichotomyW_alloc_mono (c := c) (n := n) (N := k + 1) (β := β) hd hs
  have h₂ := frontAlloc_mono (n := n) (noutBound_mono (n := n) hd hs)
    (cutBits_mono (c := c) (n := n) (β := β) hd hs)
  omega

end Mono

/-! ### The costs at the input sizes -/

/-- An integral basis of `⟨X⟩` has at most `n` vectors (it is linearly independent). -/
theorem length_spanBasis_le (H : Algorithm.HermiteOracle) {n : ℕ} (X : List (Algorithm.Vec n)) :
    (Algorithm.spanBasis H X).length ≤ n := by
  have h := (Algorithm.linearIndependent_spanBasis H X).fintype_card_le_finrank
  simpa using h

/-- **The cost of `StarCutW` at the input sizes**: the fixed part at the actual call is at most
`StarCutW.time c n A n A β ℓ`, an explicit polynomial in the number `A = |X|` of points, the
dimension `n`, the input heights `β`, `ℓ` and the constant `c` of [FSG23] (the size parameters
`coordBits`, `elimBits`, `projBits` inside are polynomial by `DichotomyW.coordBits_le` and
`DichotomyW.elimBits_le`). -/
theorem StarCutW.time_le (c : ℕ) (H : Algorithm.HermiteOracle) {n : ℕ}
    (G : Matrix (Fin n) (Fin n) ℚ) (X : List (Algorithm.Vec n)) (rho2 : ℚ) (β ℓ : ℕ) :
    StarCutW.time c n X.length (Algorithm.spanBasis H X).length
        (Algorithm.starListsF G X rho2 (Algorithm.thresholdF G X rho2)).length β ℓ ≤
      StarCutW.time c n X.length n X.length β ℓ := by
  unfold StarCutW.time
  have := cutCoreW_time_mono (c := c) (n := n) (k := X.length) (β := β) (ℓ := ℓ)
    (L := corrDigits n ℓ) (length_spanBasis_le H X)
    (length_starListsF_le' G X rho2 (Algorithm.thresholdF G X rho2))
  omega

/-- **The allocation of `StarCutW` at the input sizes.** -/
theorem StarCutW.alloc_le (c : ℕ) (H : Algorithm.HermiteOracle) {n : ℕ}
    (G : Matrix (Fin n) (Fin n) ℚ) (X : List (Algorithm.Vec n)) (rho2 : ℚ) (β ℓ : ℕ) :
    StarCutW.alloc c n X.length (Algorithm.spanBasis H X).length
        (Algorithm.starListsF G X rho2 (Algorithm.thresholdF G X rho2)).length β ℓ ≤
      StarCutW.alloc c n X.length n X.length β ℓ := by
  unfold StarCutW.alloc
  have := cutCoreW_alloc_mono (c := c) (n := n) (k := X.length) (β := β) (ℓ := ℓ)
    (L := corrDigits n ℓ) (length_spanBasis_le H X)
    (length_starListsF_le' G X rho2 (Algorithm.thresholdF G X rho2))
  omega

/-- `BranchW.tailTime` is monotone in the cut dimension and the numbers of stars. -/
theorem BranchW.tailTime_mono {c n n' A d d' s s₁ s' s₁' β ℓ : ℕ} (hd : d ≤ d') (hs : s ≤ s₁)
    (hs' : s' ≤ s₁') :
    BranchW.tailTime c n n' A d s s' β ℓ ≤ BranchW.tailTime c n n' A d' s₁ s₁' β ℓ := by
  unfold BranchW.tailTime
  have h₁ := cutCoreW_time_mono (c := c) (n := n) (k := A) (β := β) (ℓ := ℓ)
    (L := corrDigits n ℓ) hd hs
  have h₂ := cutCoreW_time_mono (c := c) (n := n') (k := A) (β := β) (ℓ := ℓ)
    (L := corrDigits n' ℓ) hd hs'
  omega

/-- `BranchW.tailAlloc` is monotone in the cut dimension and the numbers of stars. -/
theorem BranchW.tailAlloc_mono {c n n' A d d' s s₁ s' s₁' β ℓ : ℕ} (hd : d ≤ d') (hs : s ≤ s₁)
    (hs' : s' ≤ s₁') :
    BranchW.tailAlloc c n n' A d s s' β ℓ ≤ BranchW.tailAlloc c n n' A d' s₁ s₁' β ℓ := by
  unfold BranchW.tailAlloc
  have h₁ := cutCoreW_alloc_mono (c := c) (n := n) (k := A) (β := β) (ℓ := ℓ)
    (L := corrDigits n ℓ) hd hs
  have h₂ := cutCoreW_alloc_mono (c := c) (n := n') (k := A) (β := β) (ℓ := ℓ)
    (L := corrDigits n' ℓ) hd hs'
  omega

/-- **The cost of `BranchW` at the input sizes**: the fixed part at the actual call is at most
`BranchW.time c n n' A n A A' β ℓ D`, an explicit polynomial in the numbers `A = |X|`, `A' = |X'|`
of points, the dimensions `n`, `n'`, the input heights `β`, `ℓ`, `log₂ D` and the constant `c` of
[FSG23]. -/
theorem BranchW.time_le (c : ℕ) (H : Algorithm.HermiteOracle) {n n' : ℕ}
    (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ) (X : List (Algorithm.Vec n))
    (X' : List (Algorithm.Vec n')) (rho2 rho2' : ℚ) (β ℓ D : ℕ) :
    BranchW.time c n n' X.length (Algorithm.spanBasis H X).length
        (Algorithm.starListsF G X rho2 (Algorithm.thresholdF G X rho2)).length
        (Algorithm.starListsF G' X' rho2' (Algorithm.thresholdF G' X' rho2')).length β ℓ D ≤
      BranchW.time c n n' X.length n X.length X'.length β ℓ D := by
  unfold BranchW.time BranchW.midTime
  have := BranchW.tailTime_mono (c := c) (n := n) (n' := n') (A := X.length) (β := β) (ℓ := ℓ)
    (length_spanBasis_le H X) (length_starListsF_le' G X rho2 (Algorithm.thresholdF G X rho2))
    (length_starListsF_le' G' X' rho2' (Algorithm.thresholdF G' X' rho2'))
  omega

/-- **The allocation of `BranchW` at the input sizes.** -/
theorem BranchW.alloc_le (c : ℕ) (H : Algorithm.HermiteOracle) {n n' : ℕ}
    (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ) (X : List (Algorithm.Vec n))
    (X' : List (Algorithm.Vec n')) (rho2 rho2' : ℚ) (β ℓ : ℕ) :
    BranchW.alloc c n n' X.length (Algorithm.spanBasis H X).length
        (Algorithm.starListsF G X rho2 (Algorithm.thresholdF G X rho2)).length
        (Algorithm.starListsF G' X' rho2' (Algorithm.thresholdF G' X' rho2')).length β ℓ ≤
      BranchW.alloc c n n' X.length n X.length X'.length β ℓ := by
  unfold BranchW.alloc BranchW.midAlloc
  have := BranchW.tailAlloc_mono (c := c) (n := n) (n' := n') (A := X.length) (β := β) (ℓ := ℓ)
    (length_spanBasis_le H X) (length_starListsF_le' G X rho2 (Algorithm.thresholdF G X rho2))
    (length_starListsF_le' G' X' rho2' (Algorithm.thresholdF G' X' rho2'))
  omega

end ShellBranchW

end SingleExponentialLIP.WordRAM
