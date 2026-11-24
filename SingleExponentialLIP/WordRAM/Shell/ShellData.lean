import SingleExponentialLIP.WordRAM.LinAlg.Proj
import SingleExponentialLIP.Algorithm.ShellData

/-!
# The shell data of `Shell_D` on the word RAM

Word-RAM refinements of the Level-F shell data of `Algorithm/ShellData.lean` (§3.1 of *Lattice
Isomorphism in Single-Exponential Time via the Geometry of Shortest Vectors*: the correlation
`t(x, y) = xᵀ G y / ρ²`, the neighbors `N_z` and counts `n_z(a)`, the quota `B = 2^{h/4}`, the
threshold `s_h(X)` of Eq. (6), the eligible pivots `Z` and the stars of Steps 2 and 5, the exact
levels of Lemma 6 and Step 5, and the centering of Lemma 4). Every program computes exactly the
Level-F function (same values, same list orders); no numbered statement of the paper is proved here.

## Representations

* A point list `X : List (Vec n)` is a `VecListAt` (`LinAlg/RatVec.lean`): the cells `p`, `p + 1`
  hold `X.length` and `n`, the cell `p + 2 + j` a pointer to the vector `X[j]` (`VecAt`). The Gram
  matrix is a `MatAt` (a rational table: dimensions, then row-major pointers to `RatAt` entries),
  as for `Form` and `ProjW`.
* `corrTable G X rho2` is the rational table (`RatTableAt`) whose entry `(i, j)` is
  `corrF G rho2 X[i] X[j]`. The routines on a pivot take the index `i` of `z = X[i]`, read the
  correlations from row `i`, and test `x ≠ z` by comparing vectors (`VecEqW`), so no hypothesis
  `X.Nodup` is needed. Output lists of points share the vectors of `X` (every pointer cell is a copy
  of a pointer of `X`, stated in the `exec` theorems); `levelValuesF` and `thresholdF` point to
  entries of the table.

## Programs

* `CorrW` (`corrF`: `Form`, then `RatDiv`, or the rational `0` when `ρ² = 0`), `CorrTableW`.
* `VecEqW` (equality of vectors), `FilterW` (the filter `X.filter (keep G rho2 c md X[i])`, mode
  `md = 0` for `c ≤ t(z, x)` and `md = 1` for `t(z, x) = c`), and on it `NeighborsW`
  (`neighborsF`), `LevelW` (`levelF`), `NeighborCountW` (`neighborCountF`), `StarW` (`starF`).
* `ShellQuotaW` (`neighborQuota (window A)` = `shellQuotaF X`, by halving and doubling loops),
  `EligibleW` (`eligibleF`), `ThresholdW` (`thresholdF`: a running maximum of the candidates over
  all pairs, characterized through `MaxState`, `thresholdF_of_forall_not`,
  `thresholdF_of_greatest`).
* `MemQW` (membership of a rational), `LevelValuesW` (`levelValuesF`: the points in decreasing
  order, each new value put in front, matching `List.dedup`, which keeps last occurrences;
  `dedup_drop_skip`, `dedup_drop_cons`).
* `MapSubW` (`L.map (· - c)`), `CenterW` (`centerF`, through
  `centerF G F = projAwayF G (F.map (· - F[0])) F[0]` and `ProjAwayW`), `CenteredW` (`centeredF`),
  `CenteredRho2W` (`centeredRho2F`).

## Sizes and costs

With `β` and `ℓ` bounding `ratBits` and `ratDigits` of the entries of `G`, of the points and of
`ρ²`: a correlation has at most `corrBits n β` bits and `corrDigits n ℓ` digits (`sizes_corrF`,
via `sizes_rat_div`), so does the threshold (`sizes_thresholdF`), and the center has at most
`centerBits n k β` bits and `centerDigits n k β ℓ` digits (`sizes_centerF`, via `sizes_rat_sub`,
`sizes_map_sub` and `Proj.sizes_projF`); the centered configuration is bounded again
(`sizes_centeredF`, `sizes_centeredRho2F`), so recursive calls on it have explicit size bounds.
The routines on a pivot take a bound `L` on the digits of the table entries and of the comparand
(`corrDigits_le` gives `L = corrDigits n ℓ`). Every `time`
and `alloc` is an explicit sum of products of the cost polynomials of the routines called
(`Form`, `RatDiv`, `RatCmp`, `RatSub`, `VecSubW`, `ProjAwayW`, …), at these size parameters, with
the number of points `A` and the dimension `n` as loop counts, for instance
`CorrTableW.time n A β ℓ = A² (CorrW.time n β ℓ + 21) + 13`,
`FilterW.time n A ℓ L = A (VecEqW.time n ℓ + RatCmp.time (2 L) + 30) + 21` and
`ThresholdW.time n A ℓ L = A² (ThresholdW.bodyTime n A ℓ L + 2) + ShellQuotaW.time A + 40`;
so they are polynomials in `A`, `n`, `β`, `ℓ` (no closed-form monomial bound is stated). The word
size enters only through `2 ≤ w` and one `Fits` hypothesis on the largest address.

## Conventions

The allocation discipline of `docs/BIGNUM_BRIEF.md`: results at the initial frontier `f`
(`res = f`; results computed higher up are moved down with `ArrayCopy`), all writes at or above
`f`, memory below `f` unchanged, scratch above the frontier released by `VecEqW`, `RatCmp`,
`MemQW` and `NeighborCountW`. Every routine has `exec` and `exec_rename`.
-/

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword Cslib.LinearAlgebra
open scoped Matrix

namespace ShellW

open RatVec

/-- The numerator of an inverse: `|num q⁻¹| = den q` for `q ≠ 0`. -/
theorem natAbs_num_inv {q : ℚ} (hq : q ≠ 0) : (q⁻¹).num.natAbs = q.den := by
  have h := natAbs_num_eq q⁻¹
  rw [Rat.den_inv_of_ne_zero hq, natAbs_num_eq q, abs_inv] at h
  have hq' : |q| ≠ 0 := abs_ne_zero.2 hq
  have h' : ((q⁻¹.num.natAbs : ℕ) : ℚ) = (q.den : ℚ) := by
    rw [h, ← mul_assoc, inv_mul_cancel₀ hq', one_mul]
  exact_mod_cast h'

/-- **Sizes of a quotient.** `ratBits (x / y) ≤ ratBits x + ratBits y`, and likewise for the
digit counts (also for `y = 0`, where `x / y = 0`). -/
theorem sizes_rat_div {w : ℕ} (hw : 2 ≤ w) (x y : ℚ) :
    ratBits (x / y) ≤ ratBits x + ratBits y ∧
      ratDigits w (x / y) ≤ ratDigits w x + ratDigits w y := by
  by_cases hy : y = 0
  · subst hy
    rw [div_zero]
    obtain ⟨h₁, h₂⟩ := Proj.sizes_zero (w := w) hw
    have hx₁ : 2 ≤ ratBits x := by unfold ratBits; omega
    have hx₂ : 1 ≤ ratDigits w x := by
      have := digitLen_pos hw x.den_pos
      unfold ratDigits; omega
    constructor <;> omega
  · have hb : ratBits y⁻¹ = ratBits y := by
      unfold ratBits; rw [natAbs_num_inv hy, Rat.den_inv_of_ne_zero hy]; omega
    have hd : ratDigits w y⁻¹ = ratDigits w y := by
      unfold ratDigits; rw [natAbs_num_inv hy, Rat.den_inv_of_ne_zero hy]; omega
    rw [div_eq_mul_inv, ← hb, ← hd]
    exact sizes_rat_mul hw x y⁻¹

/-- **Sizes of a difference.** `ratBits (x - y) ≤ 2 (ratBits x + ratBits y)` and
`ratDigits w (x - y) ≤ 2 (ratDigits w x + ratDigits w y) + 1` (`sizes_add`). -/
theorem sizes_rat_sub {w : ℕ} (hw : 2 ≤ w) (x y : ℚ) :
    ratBits (x - y) ≤ 2 * (ratBits x + ratBits y) ∧
      ratDigits w (x - y) ≤ 2 * (ratDigits w x + ratDigits w y) + 1 := by
  have hden : (x - y).den ≤ x.den * y.den := by
    refine Nat.le_of_dvd (Nat.mul_pos x.den_pos y.den_pos) ?_
    have := Rat.add_den_dvd x (-y)
    rwa [← sub_eq_add_neg, Rat.den_neg_eq_den] at this
  have hS : (x.num * y.den - y.num * x.den).natAbs ≤
      x.num.natAbs * y.den + y.num.natAbs * x.den := by
    have := Int.natAbs_sub_le (x.num * y.den) (y.num * x.den)
    rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast] at this
    exact this
  have hnum : (x - y).num.natAbs ≤ (x.num * y.den - y.num * x.den).natAbs := by
    have e := rat_sub_eq x y
    have hd' : (((x - y).den : ℕ) : ℚ) ≤ ((x.den * y.den : ℕ) : ℚ) := by exact_mod_cast hden
    have hpos : (0 : ℚ) < ((x.den * y.den : ℕ) : ℚ) := by positivity
    have key : (((x - y).num.natAbs : ℕ) : ℚ) ≤
        (((x.num * y.den - y.num * x.den).natAbs : ℕ) : ℚ) := by
      rw [natAbs_num_eq]
      calc |x - y| * ((x - y).den : ℚ) ≤ |x - y| * ((x.den * y.den : ℕ) : ℚ) :=
            mul_le_mul_of_nonneg_left hd' (abs_nonneg _)
        _ = (((x.num * y.den - y.num * x.den).natAbs : ℕ) : ℚ) := by
            rw [← e, abs_div, abs_of_pos hpos, div_mul_cancel₀ _ hpos.ne', Nat.cast_natAbs,
              Int.cast_abs]
    exact_mod_cast key
  obtain ⟨b, d⟩ := sizes_add hw hS
  have b₁ := Nat.log_mono_right (b := 2) hnum
  have b₂ := Nat.log_mono_right (b := 2) hden
  have d₁ : digitLen w (x - y).num.natAbs ≤ digitLen w (x.num * y.den - y.num * x.den).natAbs :=
    digitLen_mono hnum
  have d₂ : digitLen w (x - y).den ≤ digitLen w (x.den * y.den) := digitLen_mono hden
  unfold ratBits ratDigits
  constructor <;> omega

/-- `RatDiv.time` is monotone. -/
theorem ratDiv_time_mono {n n' l l' : ℕ} (hn : n ≤ n') (hl : l ≤ l') :
    RatDiv.time n l ≤ RatDiv.time n' l' := by
  unfold RatDiv.time
  gcongr

/-- `RatDiv.alloc` is monotone. -/
theorem ratDiv_alloc_mono {n n' l l' : ℕ} (hn : n ≤ n') (hl : l ≤ l') :
    RatDiv.alloc n l ≤ RatDiv.alloc n' l' := by
  unfold RatDiv.alloc
  gcongr

/-- `RatCmp.time` is monotone. -/
theorem ratCmp_time_mono {l l' : ℕ} (hl : l ≤ l') : RatCmp.time l ≤ RatCmp.time l' := by
  unfold RatCmp.time
  gcongr

/-- `RatCmp.alloc` is monotone. -/
theorem ratCmp_alloc_mono {l l' : ℕ} (hl : l ≤ l') : RatCmp.alloc l ≤ RatCmp.alloc l' := by
  unfold RatCmp.alloc
  gcongr

/-- The bound `formBits n β + β` on the bits of a correlation `t(u, v)`. -/
def corrBits (n β : ℕ) : ℕ := Proj.formBits n β + β

/-- The bound `formDigits n ℓ + ℓ` on the digits of a correlation `t(u, v)`. -/
def corrDigits (n ℓ : ℕ) : ℕ := Proj.formDigits n ℓ + ℓ

/-- **Sizes of a correlation.** If the entries of `G`, `u`, `v` and `ρ²` have at most `β` bits
and `ℓ` digits, then `corrF G rho2 u v` has at most `corrBits n β` bits and `corrDigits n ℓ`
digits. -/
theorem sizes_corrF {w : ℕ} (hw : 2 ≤ w) {n : ℕ} {G : Matrix (Fin n) (Fin n) ℚ}
    {u v : Fin n → ℚ} {rho2 : ℚ} {β ℓ : ℕ}
    (hGb : ∀ i j, ratBits (G i j) ≤ β) (hGd : ∀ i j, ratDigits w (G i j) ≤ ℓ)
    (hub : ∀ i, ratBits (u i) ≤ β) (hud : ∀ i, ratDigits w (u i) ≤ ℓ)
    (hvb : ∀ i, ratBits (v i) ≤ β) (hvd : ∀ i, ratDigits w (v i) ≤ ℓ)
    (hrb : ratBits rho2 ≤ β) (hrd : ratDigits w rho2 ≤ ℓ) :
    ratBits (Algorithm.corrF G rho2 u v) ≤ corrBits n β ∧
      ratDigits w (Algorithm.corrF G rho2 u v) ≤ corrDigits n ℓ := by
  obtain ⟨h₁, h₂⟩ := Proj.sizes_form hw hGb hGd hub hud hvb hvd
  obtain ⟨k₁, k₂⟩ := sizes_rat_div hw (Algorithm.form G u v) rho2
  unfold Algorithm.corrF corrBits corrDigits
  constructor <;> omega

namespace CorrW

/-- The first operand of `RatDiv` (bank register `RatArith.pa`). -/
abbrev dPa : Fin 125 := 57
/-- The second operand of `RatDiv` (bank register `RatArith.pb`). -/
abbrev dPb : Fin 125 := 58
/-- The radix of `RatDiv` (bank register `RatArith.beta`). -/
abbrev dBeta : Fin 125 := 59
/-- The half width of `RatDiv` (bank register `RatArith.half`). -/
abbrev dHalf : Fin 125 := 60
/-- The frontier of `RatDiv` (bank register `RatArith.frontier`). -/
abbrev dFrontier : Fin 125 := 61
/-- The result of `RatDiv` (bank register `RatArith.res`). -/
abbrev dRes : Fin 125 := 62
/-- The Gram matrix of `Form` (bank register `Form.pg`). -/
abbrev fPg : Fin 125 := 103
/-- The left vector of `Form` (bank register `Form.px`). -/
abbrev fPx : Fin 125 := 104
/-- The right vector of `Form` (bank register `Form.py`). -/
abbrev fPy : Fin 125 := 105
/-- The radix of `Form` (bank register `Form.beta`). -/
abbrev fBeta : Fin 125 := 106
/-- The half width of `Form` (bank register `Form.half`). -/
abbrev fHalf : Fin 125 := 107
/-- The frontier of `Form` (bank register `Form.frontier`). -/
abbrev fFrontier : Fin 125 := 108
/-- The result of `Form` (bank register `Form.res`). -/
abbrev fRes : Fin 125 := 109
/-- Address of the Gram matrix `G` (preserved). -/
abbrev pg : Fin 125 := 113
/-- Address of the left vector `u` (preserved). -/
abbrev px : Fin 125 := 114
/-- Address of the right vector `v` (preserved). -/
abbrev py : Fin 125 := 115
/-- Address of the squared radius `ρ²` (preserved). -/
abbrev pr : Fin 125 := 116
/-- The radix (preserved). -/
abbrev beta : Fin 125 := 117
/-- The half width `w / 2` (preserved). -/
abbrev half : Fin 125 := 118
/-- The frontier. -/
abbrev frontier : Fin 125 := 119
/-- The result: the address of the output, the initial frontier. -/
abbrev res : Fin 125 := 120
/-- Constant one. -/
abbrev one : Fin 125 := 121
/-- Constant zero. -/
abbrev zero : Fin 125 := 122
/-- Scratch. -/
abbrev t : Fin 125 := 123
/-- Scratch. -/
abbrev s : Fin 125 := 124

/-- **The correlation** `t(u, v) = uᵀ G v / ρ²`: if the numerator of `ρ²` is `0` (so `ρ² = 0`
and `t(u, v) = 0` in Lean), the rational `0` in six cells at the frontier; otherwise the form
`uᵀ G v` at the frontier (`Form`), the quotient (`RatDiv`) above it, and its two pointer cells
copied into the cells of the form. -/
def program : Code .standard 125 := ram[
  one ← #1; zero ← #0; res ← frontier; t ← *pr; t ← t + one; t ← *t;
  if t = zero then [
    t ← res + one; s ← t + one; *res ← s; s ← s + one; s ← s + one; *t ← s;
    t ← t + one; *t ← zero; t ← t + one; *t ← zero; t ← t + one; *t ← one;
    t ← t + one; *t ← one; t ← t + one; frontier ← t ]
  else [
    fPg ← pg; fPx ← px; fPy ← py; fBeta ← beta; fHalf ← half; fFrontier ← frontier;
    ⟪Form.program.rename (natBank (by norm_num))⟫;
    frontier ← fFrontier;
    dPa ← res; dPb ← pr; dBeta ← beta; dHalf ← half; dFrontier ← frontier;
    ⟪RatDiv.program.rename (natBank (by norm_num))⟫;
    t ← dRes; frontier ← dFrontier;
    s ← *t; *res ← s; t ← t + one; s ← *t; t ← res + one; *t ← s ] ]

/-- The instruction bound, for dimension `n` and entries of at most `β` bits and `ℓ` digits. -/
def time (n β ℓ : ℕ) : ℕ :=
  Form.time n β ℓ + RatDiv.time (corrBits n β) (corrDigits n ℓ) + 30

/-- The cells allocated at the frontier. -/
def alloc (n β ℓ : ℕ) : ℕ :=
  Form.alloc n β ℓ + RatDiv.alloc (corrBits n β) (corrDigits n ℓ) + 6

/-- **Correlation (§3.1).** For `w ≥ 2`, a Gram matrix `G` at `pg` (`MatAt`), vectors `u, v` at
`px`, `py` (`VecAt`) and the rational `ρ²` at `pr` (`RatAt`), all below the frontier `f`, entries of
at most `β` bits and `ℓ` digits, and `f + alloc n β ℓ` fitting a word, the program writes
`corrF G rho2 u v` at `f` (two pointer cells, pointing at or above `f + 2`), within
`time n β ℓ` instructions. Memory below `f` and the input registers are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 125) {n : ℕ} {G : Matrix (Fin n) (Fin n) ℚ}
    {u v : Fin n → ℚ} {rho2 : ℚ} {f β ℓ : ℕ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hpg : MatAt w x.mem (x.regs pg) G f) (hpx : VecAt w x.mem (x.regs px) u f)
    (hpy : VecAt w x.mem (x.regs py) v f) (hpr : RatAt w x.mem (x.regs pr) rho2 f)
    (hGb : ∀ i j, ratBits (G i j) ≤ β) (hGd : ∀ i j, ratDigits w (G i j) ≤ ℓ)
    (hub : ∀ i, ratBits (u i) ≤ β) (hud : ∀ i, ratDigits w (u i) ≤ ℓ)
    (hvb : ∀ i, ratBits (v i) ≤ β) (hvd : ∀ i, ratDigits w (v i) ≤ ℓ)
    (hrb : ratBits rho2 ≤ β) (hrd : ratDigits w rho2 ≤ ℓ)
    (hfit : Fits w (f + alloc n β ℓ)) :
    ∃ y, ExecWithin w program x y (time n β ℓ) ∧
      y.regs res = f ∧ RatAt w y.mem f (Algorithm.corrF G rho2 u v) (y.regs frontier) ∧
      f + 2 ≤ y.mem f ∧ f + 2 ≤ y.mem (f + 1) ∧
      y.regs frontier ≤ f + alloc n β ℓ ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs beta = radix w ∧ y.regs half = w / 2 ∧ y.regs pg = x.regs pg ∧
      y.regs px = x.regs px ∧ y.regs py = x.regs py ∧ y.regs pr = x.regs pr := by
  obtain ⟨pR, hpR⟩ : ∃ p, x.regs pr = p := ⟨_, rfl⟩
  have hpr' := hpr
  rw [hpR] at hpr'
  obtain ⟨hpR1, hnumR, hdenR⟩ := hpr'
  have hcell : x.mem (x.mem pR + 1) = digitLen w rho2.num.natAbs := hnumR.2.1.1
  have hNl : x.mem pR < f := hnumR.lt
  have hal : alloc n β ℓ = Form.alloc n β ℓ +
      RatDiv.alloc (corrBits n β) (corrDigits n ℓ) + 6 := rfl
  have h1 : Fits w 1 := fits_one (by omega)
  have hN1 : Fits w (x.mem pR + 1) := hfit.of_le (by omega)
  unfold program
  by_cases h0 : rho2 = 0
  · have hz : x.mem (x.mem pR + 1) = 0 := by rw [hcell, h0]; simp
    have hf6 : Fits w (f + 6) := hfit.of_le (by omega)
    wram_exec [hf, hpR, hz]
    refine ⟨by unfold time; omega, by wram_simp, ?_, by wram_simp; omega, by wram_simp; omega,
      by wram_simp; omega, fun a ha => by wram_simp, by wram_simp [hbeta], by wram_simp [hhalf],
      by wram_simp, by wram_simp, by wram_simp, by wram_simp [hpR]⟩
    rw [Algorithm.corrF, h0, div_zero]
    refine RatVec.ratAt_zero hw ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals wram_simp
    omega
  · have hnz : x.mem (x.mem pR + 1) ≠ 0 := by
      rw [hcell]
      intro h
      exact h0 (Rat.num_eq_zero.1 (Int.natAbs_eq_zero.1 ((digitLen_eq_zero_iff hw).1 h)))
    obtain ⟨hFb, hFd⟩ := Proj.sizes_form hw hGb hGd hub hud hvb hvd
    have htm := ratDiv_time_mono
      (show ratBits (Algorithm.form G u v) + ratBits rho2 ≤ corrBits n β by
        unfold corrBits; omega)
      (show ratDigits w (Algorithm.form G u v) + ratDigits w rho2 ≤ corrDigits n ℓ by
        unfold corrDigits; omega)
    have ham := ratDiv_alloc_mono
      (show ratBits (Algorithm.form G u v) + ratBits rho2 ≤ corrBits n β by
        unfold corrBits; omega)
      (show ratDigits w (Algorithm.form G u v) + ratDigits w rho2 ≤ corrDigits n ℓ by
        unfold corrDigits; omega)
    wram_exec [hf, hpR, hnz, hbeta, hhalf]
    refine WP.name fun x₁ hx₁ => ?_
    -- 1. the form `uᵀ G v` at `f`
    have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
    have e₁ : x₁.regs fPg = x.regs pg := by subst hx₁; wram_simp
    have e₂ : x₁.regs fPx = x.regs px := by subst hx₁; wram_simp
    have e₃ : x₁.regs fPy = x.regs py := by subst hx₁; wram_simp
    have e₄ : x₁.regs fBeta = radix w := by subst hx₁; wram_simp
    have e₅ : x₁.regs fHalf = w / 2 := by subst hx₁; wram_simp
    have e₆ : x₁.regs fFrontier = f := by subst hx₁; wram_simp
    have g₁ : ∀ r : Fin 125, 113 ≤ r.val → r ≠ one → r ≠ zero → r ≠ res → r ≠ t →
        x₁.regs r = x.regs r := by
      intro r hr h₁ h₂ h₃ h₄
      have n₁ : r ≠ fPg := fin_ne_of_lt hr (by decide)
      have n₂ : r ≠ fPx := fin_ne_of_lt hr (by decide)
      have n₃ : r ≠ fPy := fin_ne_of_lt hr (by decide)
      have n₄ : r ≠ fBeta := fin_ne_of_lt hr (by decide)
      have n₅ : r ≠ fHalf := fin_ne_of_lt hr (by decide)
      have n₆ : r ≠ fFrontier := fin_ne_of_lt hr (by decide)
      subst hx₁; wram_simp
    have x₁one : x₁.regs one = 1 := by subst hx₁; wram_simp
    have x₁res : x₁.regs res = f := by subst hx₁; wram_simp
    wram_call (Form.exec hw (x₁.comap (natBank (k := 113) (n := 125) (by norm_num)))
      (G := G) (u := u) (v := v) (f := f) (β := β) (ℓ := ℓ) e₄ e₅ e₆
      (by show MatAt w x₁.mem (x₁.regs fPg) G f; rw [e₁, em₁]; exact hpg)
      (by show VecAt w x₁.mem (x₁.regs fPx) u f; rw [e₂, em₁]; exact hpx)
      (by show VecAt w x₁.mem (x₁.regs fPy) v f; rw [e₃, em₁]; exact hpy)
      hGb hGd hub hud hvb hvd (hfit.of_le (by omega)))
      renamed (natBank_injective _) with y₁ ⟨⟨hres₁, hR₁, -, -, hhi₁, hmem₁, -, -, -, -, -⟩, hout₁⟩
    obtain ⟨F₁, hF₁⟩ : ∃ F', y₁.regs fFrontier = F' := ⟨_, rfl⟩
    have hR₁' : RatAt w y₁.mem f (Algorithm.form G u v) F₁ := hF₁ ▸ hR₁
    have hhi₁' : F₁ ≤ f + Form.alloc n β ℓ := hF₁ ▸ hhi₁
    have hfF₁ : f + 1 < F₁ := hR₁'.1
    have k₁ : ∀ r : Fin 125, 113 ≤ r.val → y₁.regs r = x₁.regs r :=
      fun r hr => hout₁ r (natBank_ne _ hr)
    have y₁res : y₁.regs res = f := by rw [k₁ res (by decide), x₁res]
    have y₁pr : y₁.regs pr = pR := by
      rw [k₁ pr (by decide), g₁ pr (by decide) (by decide) (by decide) (by decide) (by decide),
        hpR]
    have y₁beta : y₁.regs beta = radix w := by
      rw [k₁ beta (by decide),
        g₁ beta (by decide) (by decide) (by decide) (by decide) (by decide), hbeta]
    have y₁half : y₁.regs half = w / 2 := by
      rw [k₁ half (by decide),
        g₁ half (by decide) (by decide) (by decide) (by decide) (by decide), hhalf]
    wram_exec [hF₁, y₁res, y₁pr, y₁beta, y₁half]
    refine WP.name fun x₂ hx₂ => ?_
    -- 2. the quotient `uᵀ G v / ρ²` at `F₁`
    have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
    have e₇ : x₂.regs dPa = f := by subst hx₂; wram_simp
    have e₈ : x₂.regs dPb = pR := by subst hx₂; wram_simp
    have e₉ : x₂.regs dBeta = radix w := by subst hx₂; wram_simp
    have e₁₀ : x₂.regs dHalf = w / 2 := by subst hx₂; wram_simp
    have e₁₁ : x₂.regs dFrontier = F₁ := by subst hx₂; wram_simp
    have g₂ : ∀ r : Fin 125, 113 ≤ r.val → r ≠ frontier → x₂.regs r = y₁.regs r := by
      intro r hr h₁
      have n₁ : r ≠ dPa := fin_ne_of_lt hr (by decide)
      have n₂ : r ≠ dPb := fin_ne_of_lt hr (by decide)
      have n₃ : r ≠ dBeta := fin_ne_of_lt hr (by decide)
      have n₄ : r ≠ dHalf := fin_ne_of_lt hr (by decide)
      have n₅ : r ≠ dFrontier := fin_ne_of_lt hr (by decide)
      subst hx₂; wram_simp
    have hrho : RatAt w y₁.mem pR rho2 F₁ := by
      have h := hpr.mono_mem (m' := y₁.mem) fun a ha => by rw [hmem₁ a ha, em₁]
      rw [hpR] at h
      exact h.mono (by omega)
    wram_call (RatDiv.exec hw (x₂.comap (natBank (k := 77) (n := 125) (by norm_num)))
      (q₁ := Algorithm.form G u v) (q₂ := rho2) (f := F₁) h0 e₉ e₁₀ e₁₁
      (by show RatAt w x₂.mem (x₂.regs dPa) _ F₁; rw [e₇, em₂]; exact hR₁')
      (by show RatAt w x₂.mem (x₂.regs dPb) _ F₁; rw [e₈, em₂]; exact hrho)
      (hfit.of_le (by omega)))
      renamed (natBank_injective _) with y₂ ⟨⟨hres₂, hR₂, hp₂, hq₂, hhi₂, hmem₂, -, -, -, -⟩, hout₂⟩
    have hres₂' : y₂.regs dRes = F₁ := hres₂
    obtain ⟨F₂, hF₂⟩ : ∃ F', y₂.regs dFrontier = F' := ⟨_, rfl⟩
    have hR₂' : RatAt w y₂.mem F₁ (Algorithm.form G u v / rho2) F₂ := hF₂ ▸ hR₂
    have hhi₂' : F₂ ≤ F₁ + RatDiv.alloc (ratBits (Algorithm.form G u v) + ratBits rho2)
        (ratDigits w (Algorithm.form G u v) + ratDigits w rho2) := hF₂ ▸ hhi₂
    have hF₁F₂ : F₁ + 1 < F₂ := hR₂'.1
    have k₂ : ∀ r : Fin 125, 113 ≤ r.val → y₂.regs r = x₂.regs r :=
      fun r hr => hout₂ r (natBank_ne _ (by omega))
    have kz : ∀ r : Fin 125, 113 ≤ r.val → r ≠ one → r ≠ zero → r ≠ res → r ≠ t →
        r ≠ frontier → y₂.regs r = x.regs r := by
      intro r hr h₁ h₂ h₃ h₄ h₅
      rw [k₂ r hr, g₂ r hr h₅, k₁ r hr, g₁ r hr h₁ h₂ h₃ h₄]
    have y₂one : y₂.regs one = 1 := by
      rw [k₂ one (by decide), g₂ one (by decide) (by decide), k₁ one (by decide), x₁one]
    have y₂res : y₂.regs res = f := by
      rw [k₂ res (by decide), g₂ res (by decide) (by decide), y₁res]
    have hF₁1 : Fits w (F₁ + 1) := hfit.of_le (by omega)
    have hf1 : Fits w (f + 1) := hfit.of_le (by omega)
    have hT : time n β ℓ = Form.time n β ℓ +
        RatDiv.time (corrBits n β) (corrDigits n ℓ) + 30 := rfl
    wram_exec [hres₂', hF₂, y₂one, y₂res]
    have hD0 := hR₂'.2.1
    have hD1 := hR₂'.2.2
    refine ⟨?_, ?_, ?_, ?_, ?_, fun a ha => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · wram_simp [y₂res]
    · wram_simp
      refine ⟨by omega, ?_, ?_⟩
      · rw [Function.update_of_ne (by omega), Function.update_self]
        exact (hD0.update_of_lt (by omega)).update_of_lt (by omega)
      · rw [Function.update_self]
        exact NatAt.update_of_lt (NatAt.update_of_lt hD1 (by omega)) (by omega)
    · wram_simp
      omega
    · wram_simp
      omega
    · wram_simp
      omega
    · wram_simp
      rw [hmem₂ a (by omega), em₂, hmem₁ a (by omega), em₁]
    · wram_simp
      rw [kz beta (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hbeta]
    · wram_simp
      rw [kz half (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hhalf]
    · wram_simp
      rw [kz pg (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    · wram_simp
      rw [kz px (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    · wram_simp
      rw [kz py (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    · wram_simp
      rw [kz pr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]

/-- **Correlation on renamed registers.** `CorrW.exec` for the program run on the registers
chosen by an injective `g`; the registers outside the image of `g` are unchanged. -/
theorem exec_rename {r w : ℕ} (g : Fin 125 → Fin r) (hg : g.Injective) (hw : 2 ≤ w)
    (x : Data r) {n : ℕ} {G : Matrix (Fin n) (Fin n) ℚ} {u v : Fin n → ℚ} {rho2 : ℚ}
    {f β ℓ : ℕ}
    (hbeta : x.regs (g beta) = radix w) (hhalf : x.regs (g half) = w / 2)
    (hf : x.regs (g frontier) = f)
    (hpg : MatAt w x.mem (x.regs (g pg)) G f) (hpx : VecAt w x.mem (x.regs (g px)) u f)
    (hpy : VecAt w x.mem (x.regs (g py)) v f) (hpr : RatAt w x.mem (x.regs (g pr)) rho2 f)
    (hGb : ∀ i j, ratBits (G i j) ≤ β) (hGd : ∀ i j, ratDigits w (G i j) ≤ ℓ)
    (hub : ∀ i, ratBits (u i) ≤ β) (hud : ∀ i, ratDigits w (u i) ≤ ℓ)
    (hvb : ∀ i, ratBits (v i) ≤ β) (hvd : ∀ i, ratDigits w (v i) ≤ ℓ)
    (hrb : ratBits rho2 ≤ β) (hrd : ratDigits w rho2 ≤ ℓ)
    (hfit : Fits w (f + alloc n β ℓ)) :
    ∃ y, ExecWithin w (program.rename g) x y (time n β ℓ) ∧
      y.regs (g res) = f ∧ RatAt w y.mem f (Algorithm.corrF G rho2 u v) (y.regs (g frontier)) ∧
      f + 2 ≤ y.mem f ∧ f + 2 ≤ y.mem (f + 1) ∧
      y.regs (g frontier) ≤ f + alloc n β ℓ ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs (g beta) = radix w ∧ y.regs (g half) = w / 2 ∧ y.regs (g pg) = x.regs (g pg) ∧
      y.regs (g px) = x.regs (g px) ∧ y.regs (g py) = x.regs (g py) ∧
      y.regs (g pr) = x.regs (g pr) ∧ ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂⟩, hframe⟩ :=
    ExecWithin.rename_post hg
      (exec hw (x.comap g) hbeta hhalf hf hpg hpx hpy hpr hGb hGd hub hud hvb hvd hrb hrd hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, hframe⟩

end CorrW

/-- The correlation table of a list of points: the entry `(i, j)` is `t(X[i], X[j])`. -/
abbrev corrTable {n : ℕ} (G : Matrix (Fin n) (Fin n) ℚ) (X : List (Algorithm.Vec n)) (rho2 : ℚ) :
    RatTable :=
  ⟨X.length, X.length, X.map fun z => X.map fun x => Algorithm.corrF G rho2 z x⟩

/-- The entries of the correlation table. -/
theorem corrTable_entry {n : ℕ} (G : Matrix (Fin n) (Fin n) ℚ) (X : List (Algorithm.Vec n))
    (rho2 : ℚ) {i j : ℕ} (hi : i < X.length) (hj : j < X.length) :
    (corrTable G X rho2).entry i j = Algorithm.corrF G rho2 X[i] X[j] := by
  simp [RatTable.entry, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj]

namespace CorrTableW

/-- The Gram matrix of `CorrW` (bank register `CorrW.pg`). -/
abbrev cPg : Fin 140 := 113
/-- The left vector of `CorrW` (bank register `CorrW.px`). -/
abbrev cPx : Fin 140 := 114
/-- The right vector of `CorrW` (bank register `CorrW.py`). -/
abbrev cPy : Fin 140 := 115
/-- The squared radius of `CorrW` (bank register `CorrW.pr`). -/
abbrev cPr : Fin 140 := 116
/-- The radix of `CorrW` (bank register `CorrW.beta`). -/
abbrev cBeta : Fin 140 := 117
/-- The half width of `CorrW` (bank register `CorrW.half`). -/
abbrev cHalf : Fin 140 := 118
/-- The frontier of `CorrW` (bank register `CorrW.frontier`). -/
abbrev cFrontier : Fin 140 := 119
/-- The result of `CorrW` (bank register `CorrW.res`). -/
abbrev cRes : Fin 140 := 120
/-- Address of the Gram matrix `G` (preserved). -/
abbrev pg : Fin 140 := 125
/-- Address of the point list `X` (preserved). -/
abbrev pv : Fin 140 := 126
/-- Address of the squared radius `ρ²` (preserved). -/
abbrev pr : Fin 140 := 127
/-- The radix (preserved). -/
abbrev beta : Fin 140 := 128
/-- The half width `w / 2` (preserved). -/
abbrev half : Fin 140 := 129
/-- The frontier. -/
abbrev frontier : Fin 140 := 130
/-- The result: the address of the output, the initial frontier. -/
abbrev res : Fin 140 := 131
/-- Constant one. -/
abbrev one : Fin 140 := 132
/-- Constant two. -/
abbrev two : Fin 140 := 133
/-- The number `k` of points. -/
abbrev dim : Fin 140 := 134
/-- The number `k²` of entries. -/
abbrev cnt : Fin 140 := 135
/-- The loop index. -/
abbrev idx : Fin 140 := 136
/-- The address `f + 2` of the entry pointers. -/
abbrev base : Fin 140 := 137
/-- Scratch. -/
abbrev t : Fin 140 := 138
/-- Scratch. -/
abbrev s : Fin 140 := 139

/-- The entry of index `e = i k + j`: the pointers to `X[i]` and `X[j]`, the correlation
`t(X[i], X[j])` (`CorrW`), whose address goes into the cell `f + 2 + e`. -/
def body : Code .standard 140 := ram[
  t ← idx / dim; s ← pv + two; t ← s + t; t ← *t; cPx ← t;
  t ← idx % dim; t ← s + t; t ← *t; cPy ← t;
  cPg ← pg; cPr ← pr; cBeta ← beta; cHalf ← half; cFrontier ← frontier;
  ⟪CorrW.program.rename (natBank (by norm_num))⟫;
  t ← cRes; s ← base + idx; *s ← t; frontier ← cFrontier; idx ← idx + one ]

/-- **The correlation table** of `X`: the header `k, k` and `k²` entry pointers at the frontier
`f`, then `body` for the entries `e = 0, …, k² - 1` in row-major order. -/
def program : Code .standard 140 := ram[
  one ← #1; two ← #2; dim ← *pv;
  res ← frontier; *res ← dim; t ← res + one; *t ← dim;
  cnt ← dim * dim; base ← res + two; frontier ← base + cnt; idx ← #0;
  while idx < cnt do [ ⟪body⟫ ] ]

/-- The instruction bound, for dimension `n`, `k` points and entries of at most `β` bits and `ℓ`
digits. -/
def time (n k β ℓ : ℕ) : ℕ := k * k * (CorrW.time n β ℓ + 21) + 13

/-- The cells allocated at the frontier: the header, the `k²` pointers and `k²` correlations. -/
def alloc (n k β ℓ : ℕ) : ℕ := k * k + 2 + k * k * CorrW.alloc n β ℓ

/-- The invariant of the loop after `e` entries. -/
def Inv (w : ℕ) (x : Data 140) {n : ℕ} (G : Matrix (Fin n) (Fin n) ℚ)
    (X : List (Algorithm.Vec n)) (rho2 : ℚ) (k f A e : ℕ) (y : Data 140) : Prop :=
  y.regs pg = x.regs pg ∧ y.regs pv = x.regs pv ∧ y.regs pr = x.regs pr ∧
    y.regs beta = radix w ∧ y.regs half = w / 2 ∧ y.regs res = f ∧ y.regs one = 1 ∧
    y.regs two = 2 ∧ y.regs dim = k ∧ y.regs cnt = k * k ∧ y.regs base = f + 2 ∧
    f + 2 + k * k ≤ y.regs frontier ∧ y.regs frontier ≤ f + 2 + k * k + e * A ∧
    y.mem f = k ∧ y.mem (f + 1) = k ∧
    (∀ e' < e, f + 2 + k * k ≤ y.mem (f + 2 + e') ∧
      y.mem (f + 2 + e') + 2 ≤ y.mem (y.mem (f + 2 + e')) ∧
      y.mem (f + 2 + e') + 2 ≤ y.mem (y.mem (f + 2 + e') + 1) ∧
      RatAt w y.mem (y.mem (f + 2 + e'))
        ((corrTable G X rho2).entry (e' / k) (e' % k)) (y.regs frontier)) ∧
    (∀ a < f, y.mem a = x.mem a)

/-- **One entry.** From the invariant after `e < k²` entries, `body` reaches the invariant after
`e + 1` entries. -/
theorem body_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 140) {n k : ℕ}
    {G : Matrix (Fin n) (Fin n) ℚ} {X : List (Algorithm.Vec n)} {rho2 : ℚ} {f β ℓ : ℕ}
    (hk : X.length = k)
    (hpg : MatAt w x.mem (x.regs pg) G f) (hpv : VecListAt w x.mem (x.regs pv) X.get f)
    (hpr : RatAt w x.mem (x.regs pr) rho2 f)
    (hGb : ∀ i j, ratBits (G i j) ≤ β) (hGd : ∀ i j, ratDigits w (G i j) ≤ ℓ)
    (hXb : ∀ v ∈ X, ∀ i, ratBits (v i) ≤ β) (hXd : ∀ v ∈ X, ∀ i, ratDigits w (v i) ≤ ℓ)
    (hrb : ratBits rho2 ≤ β) (hrd : ratDigits w rho2 ≤ ℓ)
    (hfit : Fits w (f + alloc n k β ℓ)) (y : Data 140)
    (hy : Inv w x G X rho2 k f (CorrW.alloc n β ℓ) (y.regs idx) y) (hlt : y.regs idx < k * k) :
    ∃ z, ExecWithin w body y z (CorrW.time n β ℓ + 19) ∧
      Inv w x G X rho2 k f (CorrW.alloc n β ℓ) (y.regs idx + 1) z ∧
        z.regs idx = y.regs idx + 1 := by
  obtain ⟨j, hj⟩ : ∃ j, y.regs idx = j := ⟨_, rfl⟩
  rw [hj] at hy hlt ⊢
  obtain ⟨g_pg, g_pv, g_pr, g_beta, g_half, g_res, g_one, g_two, g_dim, g_cnt, g_base, hF0, hF,
    hk0, hk1, hent, hmem⟩ := hy
  obtain ⟨F, hFr⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
  rw [hFr] at hF0 hF hent
  obtain ⟨pG, hpG⟩ : ∃ p, x.regs pg = p := ⟨_, rfl⟩
  obtain ⟨pV, hpV⟩ : ∃ p, x.regs pv = p := ⟨_, rfl⟩
  obtain ⟨pR, hpR⟩ : ∃ p, x.regs pr = p := ⟨_, rfl⟩
  rw [hpG] at hpg g_pg
  rw [hpV] at hpv g_pv
  rw [hpR] at hpr g_pr
  have hkpos : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; simp at hlt)
  have hkk : k ≤ k * k := Nat.le_mul_self k
  obtain ⟨q, hq⟩ : ∃ q, j / k = q := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, j % k = r := ⟨_, rfl⟩
  have hqk : q < k := hq ▸ Nat.div_lt_of_lt_mul hlt
  have hrk : r < k := hr ▸ Nat.mod_lt _ hkpos
  have hqX : q < X.length := hk ▸ hqk
  have hrX : r < X.length := hk ▸ hrk
  have hal : alloc n k β ℓ = k * k + 2 + k * k * CorrW.alloc n β ℓ := rfl
  have hjA : (j + 1) * CorrW.alloc n β ℓ ≤ k * k * CorrW.alloc n β ℓ :=
    Nat.mul_le_mul_right _ hlt
  have hsA : (j + 1) * CorrW.alloc n β ℓ = j * CorrW.alloc n β ℓ + CorrW.alloc n β ℓ :=
    Nat.succ_mul _ _
  have hpvk : pV + 1 + X.length < f := hpv.1
  -- the operands
  have hG' : MatAt w y.mem pG G F := matAt_mono (hpg.mono_mem hmem) (by omega)
  have hR' : RatAt w y.mem pR rho2 F := (hpr.mono_mem hmem).mono (by omega)
  have hXq : VecAt w y.mem (y.mem (pV + 2 + q)) X[q] F :=
    vecAt_mono ((hpv.mono_mem hmem).2.2.2 ⟨q, hqX⟩) (by omega)
  have hXr : VecAt w y.mem (y.mem (pV + 2 + r)) X[r] F :=
    vecAt_mono ((hpv.mono_mem hmem).2.2.2 ⟨r, hrX⟩) (by omega)
  have h1 : Fits w 1 := fits_one (by omega)
  have hfq : Fits w q := hfit.of_le (by omega)
  have hfjq : Fits w (j / k) := hq ▸ hfq
  have hfr : Fits w r := hfit.of_le (by omega)
  have hfjr : Fits w (j % k) := hr ▸ hfr
  have hfp2 : Fits w (pV + 2) := hfit.of_le (by omega)
  have hfpq : Fits w (pV + 2 + q) := hfit.of_le (by omega)
  have hfpr : Fits w (pV + 2 + r) := hfit.of_le (by omega)
  unfold body
  wram_exec [hj, g_dim, hq, hr, g_pv, g_two, g_pg, g_pr, g_beta, g_half, hFr]
  refine WP.name fun x₁ hx₁ => ?_
  -- the correlation `t(X q, X r)` at `F`
  have em₁ : x₁.mem = y.mem := by subst hx₁; rfl
  have e₁ : x₁.regs cPx = y.mem (pV + 2 + q) := by subst hx₁; wram_simp
  have e₂ : x₁.regs cPy = y.mem (pV + 2 + r) := by subst hx₁; wram_simp
  have e₃ : x₁.regs cPg = pG := by subst hx₁; wram_simp
  have e₃' : x₁.regs cPr = pR := by subst hx₁; wram_simp
  have e₄ : x₁.regs cBeta = radix w := by subst hx₁; wram_simp
  have e₅ : x₁.regs cHalf = w / 2 := by subst hx₁; wram_simp
  have e₆ : x₁.regs cFrontier = F := by subst hx₁; wram_simp
  have g₁ : ∀ r' : Fin 140, 125 ≤ r'.val → r' ≠ t → r' ≠ s → x₁.regs r' = y.regs r' := by
    intro r' hr' h₁ h₂
    have n₁ : r' ≠ cPx := fin_ne_of_lt hr' (by decide)
    have n₂ : r' ≠ cPy := fin_ne_of_lt hr' (by decide)
    have n₃ : r' ≠ cPg := fin_ne_of_lt hr' (by decide)
    have n₃' : r' ≠ cPr := fin_ne_of_lt hr' (by decide)
    have n₄ : r' ≠ cBeta := fin_ne_of_lt hr' (by decide)
    have n₅ : r' ≠ cHalf := fin_ne_of_lt hr' (by decide)
    have n₆ : r' ≠ cFrontier := fin_ne_of_lt hr' (by decide)
    subst hx₁; wram_simp
  wram_call (CorrW.exec hw (x₁.comap (natBank (k := 125) (n := 140) (by norm_num)))
    (G := G) (u := X[q]) (v := X[r]) (rho2 := rho2) (f := F) (β := β) (ℓ := ℓ) e₄ e₅ e₆
    (by show MatAt w x₁.mem (x₁.regs cPg) G F; rw [e₃, em₁]; exact hG')
    (by show VecAt w x₁.mem (x₁.regs cPx) _ F; rw [e₁, em₁]; exact hXq)
    (by show VecAt w x₁.mem (x₁.regs cPy) _ F; rw [e₂, em₁]; exact hXr)
    (by show RatAt w x₁.mem (x₁.regs cPr) _ F; rw [e₃', em₁]; exact hR')
    hGb hGd (hXb _ (List.getElem_mem hqX)) (hXd _ (List.getElem_mem hqX))
    (hXb _ (List.getElem_mem hrX)) (hXd _ (List.getElem_mem hrX)) hrb hrd
    (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₁
      ⟨⟨hres₁, hR₁, hp₁, hq₁, hhi₁, hmem₁, -, -, -, -, -, -⟩, hout₁⟩
  have hres₁' : y₁.regs cRes = F := hres₁
  obtain ⟨F₁, hF₁⟩ : ∃ F', y₁.regs cFrontier = F' := ⟨_, rfl⟩
  have hR₁' : RatAt w y₁.mem F (Algorithm.corrF G rho2 X[q] X[r]) F₁ := hF₁ ▸ hR₁
  have hhi₁' : F₁ ≤ F + CorrW.alloc n β ℓ := hF₁ ▸ hhi₁
  have hFF₁ : F + 1 < F₁ := hR₁'.1
  have k₂ : ∀ r' : Fin 140, 125 ≤ r'.val → r' ≠ t → r' ≠ s → y₁.regs r' = y.regs r' :=
    fun r' hr' h₁ h₂ => by rw [hout₁ r' (natBank_ne _ hr'), g₁ r' hr' h₁ h₂]
  have y₁base : y₁.regs base = f + 2 := by
    rw [k₂ base (by decide) (by decide) (by decide), g_base]
  have y₁idx : y₁.regs idx = j := by rw [k₂ idx (by decide) (by decide) (by decide), hj]
  have y₁one : y₁.regs one = 1 := by rw [k₂ one (by decide) (by decide) (by decide), g_one]
  have hm₁ : ∀ a < F, y₁.mem a = y.mem a := fun a ha => by rw [hmem₁ a ha, em₁]
  have hff : Fits w (f + 2 + j) := hfit.of_le (by omega)
  have hfj : Fits w (j + 1) := hfit.of_le (by omega)
  wram_exec [hres₁', y₁base, y₁idx, hF₁, y₁one]
  unfold Inv
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun e' he' => ?_,
    fun a ha => ?_⟩, by wram_simp⟩
  · wram_simp; rw [k₂ pg (by decide) (by decide) (by decide), g_pg, hpG]
  · wram_simp; rw [k₂ pv (by decide) (by decide) (by decide), g_pv, hpV]
  · wram_simp; rw [k₂ pr (by decide) (by decide) (by decide), g_pr, hpR]
  · wram_simp; rw [k₂ beta (by decide) (by decide) (by decide), g_beta]
  · wram_simp; rw [k₂ half (by decide) (by decide) (by decide), g_half]
  · wram_simp; rw [k₂ res (by decide) (by decide) (by decide), g_res]
  · wram_simp; exact y₁one
  · wram_simp; rw [k₂ two (by decide) (by decide) (by decide), g_two]
  · wram_simp; rw [k₂ dim (by decide) (by decide) (by decide), g_dim]
  · wram_simp; rw [k₂ cnt (by decide) (by decide) (by decide), g_cnt]
  · wram_simp; exact y₁base
  · wram_simp; omega
  · wram_simp; omega
  · wram_simp; rw [hm₁ f (by omega), hk0]
  · wram_simp; rw [hm₁ (f + 1) (by omega), hk1]
  · by_cases hej : e' = j
    · rw [hej, hq, hr, corrTable_entry G X rho2 hqX hrX]
      wram_simp
      refine ⟨by omega, hp₁, hq₁, ?_⟩
      exact ratAt_update_of_lt hR₁' (by omega) (by omega) (by omega)
    · have he'' : e' < j := by omega
      obtain ⟨h₁, h₂, h₃, h₄⟩ := hent e' he''
      have hP := h₄.1
      have r₀ : y₁.mem (f + 2 + e') = y.mem (f + 2 + e') := hm₁ _ (by omega)
      have r₁ : y₁.mem (y.mem (f + 2 + e')) = y.mem (y.mem (f + 2 + e')) := hm₁ _ (by omega)
      have r₂ : y₁.mem (y.mem (f + 2 + e') + 1) = y.mem (y.mem (f + 2 + e') + 1) :=
        hm₁ _ (by omega)
      wram_simp [r₀, r₁, r₂]
      refine ⟨h₁, h₂, h₃, ?_⟩
      exact ratAt_update_of_lt ((h₄.mono_mem fun a ha => hm₁ a ha).mono (by omega))
        (by omega) (by omega) (by omega)
  · wram_simp
    rw [hm₁ a (by omega), hmem a ha]

/-- **The correlation table.** For `w ≥ 2`, `G` at `pg` (`MatAt`), the point list `X` at `pv`
(`VecListAt`) and `ρ²` at `pr`, below the frontier `f`, entries of at most `β` bits and `ℓ` digits,
and `f + alloc n k β ℓ` fitting a word, the program writes the rational table
`corrTable G X rho2` (entry `(i, j)` = `corrF G rho2 X[i] X[j]`) at `f` (`RatTableAt`), within
`time n k β ℓ` instructions, for `k = X.length`. Memory below `f` and the input registers are
unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 140) {n : ℕ} {G : Matrix (Fin n) (Fin n) ℚ}
    {X : List (Algorithm.Vec n)} {rho2 : ℚ} {f β ℓ : ℕ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hpg : MatAt w x.mem (x.regs pg) G f) (hpv : VecListAt w x.mem (x.regs pv) X.get f)
    (hpr : RatAt w x.mem (x.regs pr) rho2 f)
    (hGb : ∀ i j, ratBits (G i j) ≤ β) (hGd : ∀ i j, ratDigits w (G i j) ≤ ℓ)
    (hXb : ∀ v ∈ X, ∀ i, ratBits (v i) ≤ β) (hXd : ∀ v ∈ X, ∀ i, ratDigits w (v i) ≤ ℓ)
    (hrb : ratBits rho2 ≤ β) (hrd : ratDigits w rho2 ≤ ℓ)
    (hfit : Fits w (f + alloc n X.length β ℓ)) :
    ∃ y, ExecWithin w program x y (time n X.length β ℓ) ∧
      y.regs res = f ∧ RatTableAt w y.mem f (corrTable G X rho2) (y.regs frontier) ∧
      y.regs frontier ≤ f + alloc n X.length β ℓ ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs beta = radix w ∧ y.regs half = w / 2 ∧ y.regs pg = x.regs pg ∧
      y.regs pv = x.regs pv ∧ y.regs pr = x.regs pr := by
  obtain ⟨pV, hpV⟩ : ∃ p, x.regs pv = p := ⟨_, rfl⟩
  have hpv' := hpv
  rw [hpV] at hpv'
  obtain ⟨hpn, hn, -, -⟩ := hpv'
  have hal : alloc n X.length β ℓ =
      X.length * X.length + 2 + X.length * X.length * CorrW.alloc n β ℓ := rfl
  have h1 : Fits w 1 := fits_one (by omega)
  have h2 : Fits w 2 := (fits_self w).of_le hw
  have hf1 : Fits w (f + 1) := hfit.of_le (by omega)
  have hf2 : Fits w (f + 2) := hfit.of_le (by omega)
  have hkk : Fits w (X.length * X.length) := hfit.of_le (by omega)
  have hf2k : Fits w (f + 2 + X.length * X.length) := hfit.of_le (by omega)
  unfold program
  wram_exec [hpV, hn, hf]
  refine WP.name fun x₀ hx₀ => ?_
  have hx₀i : x₀.regs idx = 0 := by subst hx₀; wram_simp
  have hx₀P : Inv w x G X rho2 X.length f (CorrW.alloc n β ℓ) (x₀.regs idx) x₀ := by
    rw [hx₀i]
    unfold Inv
    refine ⟨by subst hx₀; wram_simp, by subst hx₀; wram_simp [hpV], by subst hx₀; wram_simp,
      by subst hx₀; wram_simp [hbeta], by subst hx₀; wram_simp [hhalf],
      by subst hx₀; wram_simp, by subst hx₀; wram_simp, by subst hx₀; wram_simp,
      by subst hx₀; wram_simp, by subst hx₀; wram_simp, by subst hx₀; wram_simp,
      by subst hx₀; wram_simp; omega, by subst hx₀; wram_simp; omega, by subst hx₀; wram_simp,
      by subst hx₀; wram_simp, fun e' he' => absurd he' (Nat.not_lt_zero _),
      fun a ha => by subst hx₀; wram_simp⟩
  obtain ⟨y, hrun, hPy, -⟩ := ExecWithin.loop_count (index := idx) (limit := cnt)
    (N := X.length * X.length) (body := body) (Inv w x G X rho2 X.length f (CorrW.alloc n β ℓ))
    (fun y hy => hy.2.2.2.2.2.2.2.2.2.1)
    (body_exec hw x rfl hpg hpv hpr hGb hGd hXb hXd hrb hrd hfit) (by omega) hx₀P
  rw [hx₀i, Nat.sub_zero] at hrun
  obtain ⟨g_pg, g_pv, g_pr, g_beta, g_half, g_res, -, -, -, -, -, hF0, hF, hyk0, hyk1, hent,
    hmem⟩ := hPy
  have hT : X.length * X.length * (CorrW.time n β ℓ + 19 + 2) + 2 + 11 =
      time n X.length β ℓ := by
    unfold time; ring
  refine WP.of_execWithin hrun ⟨by omega, g_res, ?_, by omega, hmem, g_beta, g_half, g_pg, g_pv,
    g_pr⟩
  refine ⟨⟨by simp, fun row hrow => ?_⟩, hF0, hyk0, hyk1, fun i hi j hj => ?_⟩
  · simp only [List.mem_map] at hrow
    obtain ⟨v, -, rfl⟩ := hrow
    simp
  · have hi' : i < X.length := hi
    have hj' : j < X.length := hj
    have hij : i * X.length + j < X.length * X.length := by nlinarith
    obtain ⟨hd, hm⟩ := GramTableW.rowMajor_div_mod (i := i) hj'
    have h := (hent (i * X.length + j) hij).2.2.2
    rw [hd, hm] at h
    exact h

/-- **The correlation table on renamed registers.** -/
theorem exec_rename {r w : ℕ} (g : Fin 140 → Fin r) (hg : g.Injective) (hw : 2 ≤ w)
    (x : Data r) {n : ℕ} {G : Matrix (Fin n) (Fin n) ℚ} {X : List (Algorithm.Vec n)} {rho2 : ℚ}
    {f β ℓ : ℕ}
    (hbeta : x.regs (g beta) = radix w) (hhalf : x.regs (g half) = w / 2)
    (hf : x.regs (g frontier) = f)
    (hpg : MatAt w x.mem (x.regs (g pg)) G f) (hpv : VecListAt w x.mem (x.regs (g pv)) X.get f)
    (hpr : RatAt w x.mem (x.regs (g pr)) rho2 f)
    (hGb : ∀ i j, ratBits (G i j) ≤ β) (hGd : ∀ i j, ratDigits w (G i j) ≤ ℓ)
    (hXb : ∀ v ∈ X, ∀ i, ratBits (v i) ≤ β) (hXd : ∀ v ∈ X, ∀ i, ratDigits w (v i) ≤ ℓ)
    (hrb : ratBits rho2 ≤ β) (hrd : ratDigits w rho2 ≤ ℓ)
    (hfit : Fits w (f + alloc n X.length β ℓ)) :
    ∃ y, ExecWithin w (program.rename g) x y (time n X.length β ℓ) ∧
      y.regs (g res) = f ∧ RatTableAt w y.mem f (corrTable G X rho2) (y.regs (g frontier)) ∧
      y.regs (g frontier) ≤ f + alloc n X.length β ℓ ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs (g beta) = radix w ∧ y.regs (g half) = w / 2 ∧ y.regs (g pg) = x.regs (g pg) ∧
      y.regs (g pv) = x.regs (g pv) ∧ y.regs (g pr) = x.regs (g pr) ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩, hframe⟩ :=
    ExecWithin.rename_post hg
      (exec hw (x.comap g) hbeta hhalf hf hpg hpv hpr hGb hGd hXb hXd hrb hrd hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, hframe⟩

end CorrTableW

/-! ### Equality of vectors -/

/-- Equality of the first `j + 1` entries. -/
theorem forall_lt_succ_iff {k : ℕ} {u v : Fin k → ℚ} {j : ℕ} (hj : j < k) :
    (∀ i : Fin k, (i : ℕ) < j + 1 → u i = v i) ↔
      (∀ i : Fin k, (i : ℕ) < j → u i = v i) ∧ u ⟨j, hj⟩ = v ⟨j, hj⟩ := by
  constructor
  · intro h
    exact ⟨fun i hi => h i (by omega), h ⟨j, hj⟩ (by simp)⟩
  · rintro ⟨h, hj'⟩ i hi
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | hi
    · exact h i hi
    · have e : i = ⟨j, hj⟩ := Fin.ext hi
      subst e
      exact hj'

namespace VecEqW

/-- The first operand of `RatCmp` (bank register `RatArith.pa`). -/
abbrev rPa : Fin 87 := 57
/-- The second operand of `RatCmp` (bank register `RatArith.pb`). -/
abbrev rPb : Fin 87 := 58
/-- The radix of `RatCmp` (bank register `RatArith.beta`). -/
abbrev rBeta : Fin 87 := 59
/-- The frontier of `RatCmp` (bank register `RatArith.frontier`). -/
abbrev rFrontier : Fin 87 := 61
/-- The order code of `RatCmp` (bank register `RatArith.ord`). -/
abbrev rOrd : Fin 87 := 64
/-- Address of the first vector `u` (preserved). -/
abbrev pa : Fin 87 := 77
/-- Address of the second vector `v` (preserved). -/
abbrev pb : Fin 87 := 78
/-- The radix (preserved). -/
abbrev beta : Fin 87 := 79
/-- The frontier. -/
abbrev frontier : Fin 87 := 80
/-- The result: `1` if the vectors are equal, else `0`. -/
abbrev flag : Fin 87 := 81
/-- Constant one. -/
abbrev one : Fin 87 := 82
/-- Constant zero. -/
abbrev zero : Fin 87 := 83
/-- The length of the vectors. -/
abbrev len : Fin 87 := 84
/-- The loop index. -/
abbrev idx : Fin 87 := 85
/-- Scratch. -/
abbrev t : Fin 87 := 86

/-- One round: compare the entries `u_j` and `v_j` (`RatCmp`), clearing the flag if they differ. -/
def body : Code .standard 87 := ram[
  t ← pa + one; t ← t + idx; t ← *t; rPa ← t;
  t ← pb + one; t ← t + idx; t ← *t; rPb ← t;
  rBeta ← beta; rFrontier ← frontier;
  ⟪RatCmp.program.rename (natBank (by norm_num))⟫;
  t ← rOrd;
  if t = one then [ t ← t ] else [ flag ← zero ];
  idx ← idx + one ]

/-- **Equality of two vectors** of the same length, entry by entry with `RatCmp`. -/
def program : Code .standard 87 := ram[
  one ← #1; zero ← #0; flag ← #1; len ← *pa; idx ← #0;
  while idx < len do [ ⟪body⟫ ] ]

/-- The instruction bound, for length `k` and entries of at most `ℓ` digits. -/
def time (k ℓ : ℕ) : ℕ := k * (RatCmp.time (2 * ℓ) + 17) + 7

/-- The scratch cells used at the frontier (released). -/
def alloc (ℓ : ℕ) : ℕ := RatCmp.alloc (2 * ℓ)

/-- The invariant of the loop after `j` rounds. -/
def Inv (w : ℕ) (x : Data 87) {k : ℕ} (u v : Fin k → ℚ) (f j : ℕ) (y : Data 87) : Prop :=
  y.regs pa = x.regs pa ∧ y.regs pb = x.regs pb ∧ y.regs beta = radix w ∧
    y.regs frontier = f ∧ y.regs one = 1 ∧ y.regs zero = 0 ∧ y.regs len = k ∧
    y.regs flag = (if ∀ i : Fin k, (i : ℕ) < j → u i = v i then 1 else 0) ∧
    (∀ a < f, y.mem a = x.mem a)

/-- **One round** of the comparison. -/
theorem body_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 87) {k : ℕ} {u v : Fin k → ℚ} {f ℓ : ℕ}
    (hpa : VecAt w x.mem (x.regs pa) u f) (hpb : VecAt w x.mem (x.regs pb) v f)
    (hud : ∀ i, ratDigits w (u i) ≤ ℓ) (hvd : ∀ i, ratDigits w (v i) ≤ ℓ)
    (hfit : Fits w (f + alloc ℓ)) (y : Data 87)
    (hy : Inv w x u v f (y.regs idx) y) (hlt : y.regs idx < k) :
    ∃ z, ExecWithin w body y z (RatCmp.time (2 * ℓ) + 15) ∧
      Inv w x u v f (y.regs idx + 1) z ∧ z.regs idx = y.regs idx + 1 := by
  obtain ⟨j, hj⟩ : ∃ j, y.regs idx = j := ⟨_, rfl⟩
  rw [hj] at hy hlt ⊢
  obtain ⟨g_pa, g_pb, g_beta, g_fr, g_one, g_zero, g_len, g_flag, hmem⟩ := hy
  obtain ⟨pA, hpA⟩ : ∃ p, x.regs pa = p := ⟨_, rfl⟩
  obtain ⟨pB, hpB⟩ : ∃ p, x.regs pb = p := ⟨_, rfl⟩
  rw [hpA] at hpa g_pa
  rw [hpB] at hpb g_pb
  have hpk : pA + k < f := hpa.1
  have hpk' : pB + k < f := hpb.1
  have hRu : RatAt w y.mem (y.mem (pA + 1 + j)) (u ⟨j, hlt⟩) f :=
    ((ptrsAt_of_vecAt hpa).mono_mem hmem).2 ⟨j, hlt⟩
  have hRv : RatAt w y.mem (y.mem (pB + 1 + j)) (v ⟨j, hlt⟩) f :=
    ((ptrsAt_of_vecAt hpb).mono_mem hmem).2 ⟨j, hlt⟩
  have htm := ratCmp_time_mono
    (show ratDigits w (u ⟨j, hlt⟩) + ratDigits w (v ⟨j, hlt⟩) ≤ 2 * ℓ by
      have := hud ⟨j, hlt⟩; have := hvd ⟨j, hlt⟩; omega)
  have ham := ratCmp_alloc_mono
    (show ratDigits w (u ⟨j, hlt⟩) + ratDigits w (v ⟨j, hlt⟩) ≤ 2 * ℓ by
      have := hud ⟨j, hlt⟩; have := hvd ⟨j, hlt⟩; omega)
  have hal : alloc ℓ = RatCmp.alloc (2 * ℓ) := rfl
  have h1 : Fits w 1 := fits_one (by omega)
  have hfa : Fits w (pA + 1 + j) := hfit.of_le (by omega)
  have hfb : Fits w (pB + 1 + j) := hfit.of_le (by omega)
  have hfj : Fits w (j + 1) := hfit.of_le (by omega)
  unfold body
  wram_exec [g_pa, g_pb, g_one, hj, g_beta, g_fr]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = y.mem := by subst hx₁; rfl
  have e₁ : x₁.regs rPa = y.mem (pA + 1 + j) := by subst hx₁; wram_simp
  have e₂ : x₁.regs rPb = y.mem (pB + 1 + j) := by subst hx₁; wram_simp
  have e₃ : x₁.regs rBeta = radix w := by subst hx₁; wram_simp
  have e₄ : x₁.regs rFrontier = f := by subst hx₁; wram_simp
  have g₁ : ∀ r : Fin 87, 77 ≤ r.val → r ≠ t → x₁.regs r = y.regs r := by
    intro r hr h₁
    have n₁ : r ≠ rPa := fin_ne_of_lt hr (by decide)
    have n₂ : r ≠ rPb := fin_ne_of_lt hr (by decide)
    have n₃ : r ≠ rBeta := fin_ne_of_lt hr (by decide)
    have n₄ : r ≠ rFrontier := fin_ne_of_lt hr (by decide)
    subst hx₁; wram_simp
  wram_call (RatCmp.exec hw (x₁.comap (natBank (k := 77) (n := 87) (by norm_num)))
    (q₁ := u ⟨j, hlt⟩) (q₂ := v ⟨j, hlt⟩) (f := f) e₃ e₄
    (by show RatAt w x₁.mem (x₁.regs rPa) _ f; rw [e₁, em₁]; exact hRu)
    (by show RatAt w x₁.mem (x₁.regs rPb) _ f; rw [e₂, em₁]; exact hRv)
    (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₁ ⟨⟨hord₁, -, hmem₁, -, -, -⟩, hout₁⟩
  have k₁ : ∀ r : Fin 87, 77 ≤ r.val → r ≠ t → y₁.regs r = y.regs r :=
    fun r hr h₁ => by rw [hout₁ r (natBank_ne _ hr), g₁ r hr h₁]
  have y₁one : y₁.regs one = 1 := by rw [k₁ one (by decide) (by decide), g_one]
  have y₁zero : y₁.regs zero = 0 := by rw [k₁ zero (by decide) (by decide), g_zero]
  have y₁idx : y₁.regs idx = j := by rw [k₁ idx (by decide) (by decide), hj]
  have hm₁ : ∀ a < f, y₁.mem a = x.mem a := fun a ha => by rw [hmem₁ a ha, em₁, hmem a ha]
  have hord : y₁.regs rOrd =
      (if u ⟨j, hlt⟩ < v ⟨j, hlt⟩ then 0 else if u ⟨j, hlt⟩ = v ⟨j, hlt⟩ then 1 else 2) := hord₁
  have hiff := forall_lt_succ_iff (u := u) (v := v) hlt
  by_cases heq : u ⟨j, hlt⟩ = v ⟨j, hlt⟩
  · have hord' : y₁.regs rOrd = 1 := by
      rw [hord, ite_eq_right (lt_irrefl _ ∘ (heq ▸ ·)), ite_eq_left heq]
    wram_exec [hord', y₁one, y₁idx]
    unfold Inv
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun a ha => ?_⟩, by wram_simp⟩
    · wram_simp; rw [k₁ pa (by decide) (by decide), g_pa, hpA]
    · wram_simp; rw [k₁ pb (by decide) (by decide), g_pb, hpB]
    · wram_simp; rw [k₁ beta (by decide) (by decide), g_beta]
    · wram_simp; rw [k₁ frontier (by decide) (by decide), g_fr]
    · wram_simp; exact y₁one
    · wram_simp; exact y₁zero
    · wram_simp; rw [k₁ len (by decide) (by decide), g_len]
    · wram_simp
      rw [k₁ flag (by decide) (by decide), g_flag]
      by_cases hP : ∀ i : Fin k, (i : ℕ) < j → u i = v i
      · rw [ite_eq_left hP, ite_eq_left (hiff.2 ⟨hP, heq⟩)]
      · rw [ite_eq_right hP, ite_eq_right (fun h => hP (hiff.1 h).1)]
    · wram_simp; exact hm₁ a ha
  · have hord' : y₁.regs rOrd ≠ 1 := by
      rw [hord]
      split_ifs <;> simp_all
    wram_exec [hord', y₁one, y₁zero, y₁idx]
    unfold Inv
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun a ha => ?_⟩, by wram_simp⟩
    · wram_simp; rw [k₁ pa (by decide) (by decide), g_pa, hpA]
    · wram_simp; rw [k₁ pb (by decide) (by decide), g_pb, hpB]
    · wram_simp; rw [k₁ beta (by decide) (by decide), g_beta]
    · wram_simp; rw [k₁ frontier (by decide) (by decide), g_fr]
    · wram_simp; exact y₁one
    · wram_simp; exact y₁zero
    · wram_simp; rw [k₁ len (by decide) (by decide), g_len]
    · wram_simp
      rw [ite_eq_right (fun h => heq (hiff.1 h).2)]
    · wram_simp; exact hm₁ a ha

/-- **Equality of vectors.** For `w ≥ 2` and vectors `u, v : Fin k → ℚ` at `pa`, `pb` below the
frontier `f`, the program leaves `1` in `flag` if `u = v` and `0` otherwise, within `time k ℓ`
instructions; it uses scratch at the frontier, which it leaves at `f`, and leaves memory below `f`
unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 87) {k : ℕ} {u v : Fin k → ℚ} {f ℓ : ℕ}
    (hbeta : x.regs beta = radix w) (hf : x.regs frontier = f)
    (hpa : VecAt w x.mem (x.regs pa) u f) (hpb : VecAt w x.mem (x.regs pb) v f)
    (hud : ∀ i, ratDigits w (u i) ≤ ℓ) (hvd : ∀ i, ratDigits w (v i) ≤ ℓ)
    (hfit : Fits w (f + alloc ℓ)) :
    ∃ y, ExecWithin w program x y (time k ℓ) ∧
      y.regs flag = (if u = v then 1 else 0) ∧ y.regs frontier = f ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      y.regs beta = radix w ∧ y.regs pa = x.regs pa ∧ y.regs pb = x.regs pb := by
  have h1 : Fits w 1 := fits_one (by omega)
  unfold program
  wram_exec [hpa.2.1]
  refine WP.name fun x₀ hx₀ => ?_
  have hx₀i : x₀.regs idx = 0 := by subst hx₀; wram_simp
  have hx₀P : Inv w x u v f (x₀.regs idx) x₀ := by
    rw [hx₀i]
    unfold Inv
    refine ⟨by subst hx₀; wram_simp, by subst hx₀; wram_simp, by subst hx₀; wram_simp [hbeta],
      by subst hx₀; wram_simp [hf], by subst hx₀; wram_simp, by subst hx₀; wram_simp,
      by subst hx₀; wram_simp [hpa.2.1], ?_, fun a ha => by subst hx₀; wram_simp⟩
    rw [ite_eq_left (fun i hi => absurd hi (Nat.not_lt_zero _))]
    subst hx₀; wram_simp
  obtain ⟨y, hrun, hPy, -⟩ := ExecWithin.loop_count (index := idx) (limit := len) (N := k)
    (body := body) (Inv w x u v f) (fun y hy => hy.2.2.2.2.2.2.1)
    (body_exec hw x hpa hpb hud hvd hfit) (by omega) hx₀P
  rw [hx₀i, Nat.sub_zero] at hrun
  obtain ⟨g_pa, g_pb, g_beta, g_fr, -, -, -, g_flag, hmem⟩ := hPy
  have hT : k * (RatCmp.time (2 * ℓ) + 15 + 2) = k * (RatCmp.time (2 * ℓ) + 17) := by ring
  refine WP.of_execWithin hrun ⟨by unfold time; omega, ?_, g_fr, hmem, g_beta, g_pa, g_pb⟩
  rw [g_flag]
  by_cases huv : u = v
  · rw [ite_eq_left huv, ite_eq_left (fun i _ => huv ▸ rfl)]
  · rw [ite_eq_right huv, ite_eq_right (fun h => huv (funext fun i => h i i.2))]

/-- **Equality of vectors on renamed registers.** -/
theorem exec_rename {r w : ℕ} (g : Fin 87 → Fin r) (hg : g.Injective) (hw : 2 ≤ w)
    (x : Data r) {k : ℕ} {u v : Fin k → ℚ} {f ℓ : ℕ}
    (hbeta : x.regs (g beta) = radix w) (hf : x.regs (g frontier) = f)
    (hpa : VecAt w x.mem (x.regs (g pa)) u f) (hpb : VecAt w x.mem (x.regs (g pb)) v f)
    (hud : ∀ i, ratDigits w (u i) ≤ ℓ) (hvd : ∀ i, ratDigits w (v i) ≤ ℓ)
    (hfit : Fits w (f + alloc ℓ)) :
    ∃ y, ExecWithin w (program.rename g) x y (time k ℓ) ∧
      y.regs (g flag) = (if u = v then 1 else 0) ∧ y.regs (g frontier) = f ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      y.regs (g beta) = radix w ∧ y.regs (g pa) = x.regs (g pa) ∧
      y.regs (g pb) = x.regs (g pb) ∧ ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hbeta hf hpa hpb hud hvd hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, hframe⟩

end VecEqW

/-! ### Filters of a point list by correlation -/

/-- The order code of `RatCmp`: `0`, `1`, `2` for `a < b`, `a = b`, `a > b`. -/
def ordCode (a b : ℚ) : ℕ := if a < b then 0 else if a = b then 1 else 2

/-- `ordCode a b < 2 ↔ a ≤ b`. -/
theorem ordCode_lt_two_iff {a b : ℚ} : ordCode a b < 2 ↔ a ≤ b := by
  unfold ordCode
  split_ifs with h₁ h₂
  · exact ⟨fun _ => h₁.le, fun _ => by norm_num⟩
  · exact ⟨fun _ => h₂.le, fun _ => by norm_num⟩
  · refine ⟨fun h => absurd h (by norm_num), fun h => ?_⟩
    rcases h.lt_or_eq with h | h
    · exact absurd h h₁
    · exact absurd h h₂

/-- `1 ≤ ordCode a b < 2 ↔ a = b`. -/
theorem one_le_ordCode_iff {a b : ℚ} : (1 ≤ ordCode a b ∧ ordCode a b < 2) ↔ a = b := by
  unfold ordCode
  split_ifs with h₁ h₂
  · exact ⟨fun h => absurd h.1 (by norm_num), fun h => absurd (h ▸ h₁) (lt_irrefl _)⟩
  · exact ⟨fun _ => h₂, fun _ => ⟨le_rfl, by norm_num⟩⟩
  · exact ⟨fun h => absurd h.2 (by norm_num), fun h => absurd h h₂⟩

/-- The test of the filter at the pivot `z` and the comparand `c`, in mode `md`: keep `x` iff
`x ≠ z` and `md ≤ ordCode c (t(z, x)) < 2`, that is `c ≤ t(z, x)` for `md = 0` and
`t(z, x) = c` for `md = 1`. -/
def keep {n : ℕ} (G : Matrix (Fin n) (Fin n) ℚ) (rho2 c : ℚ) (md : ℕ) (z x : Algorithm.Vec n) :
    Bool :=
  decide (x ≠ z ∧ md ≤ ordCode c (Algorithm.corrF G rho2 z x) ∧
    ordCode c (Algorithm.corrF G rho2 z x) < 2)

/-- Mode `0` is the neighbor filter. -/
theorem filter_keep_zero {n : ℕ} (G : Matrix (Fin n) (Fin n) ℚ) (X : List (Algorithm.Vec n))
    (rho2 s : ℚ) (z : Algorithm.Vec n) :
    X.filter (keep G rho2 s 0 z) = Algorithm.neighborsF G X rho2 s z := by
  unfold Algorithm.neighborsF
  refine List.filter_congr fun x _ => ?_
  unfold keep
  rw [decide_eq_decide]
  exact and_congr_right fun _ => ⟨fun h => ordCode_lt_two_iff.1 h.2,
    fun h => ⟨Nat.zero_le _, ordCode_lt_two_iff.2 h⟩⟩

/-- Mode `1` is the level filter. -/
theorem filter_keep_one {n : ℕ} (G : Matrix (Fin n) (Fin n) ℚ) (X : List (Algorithm.Vec n))
    (rho2 a : ℚ) (z : Algorithm.Vec n) :
    X.filter (keep G rho2 a 1 z) = Algorithm.levelF G X rho2 a z := by
  unfold Algorithm.levelF
  refine List.filter_congr fun x _ => ?_
  unfold keep
  rw [decide_eq_decide]
  exact and_congr_right fun _ => one_le_ordCode_iff.trans eq_comm

/-- One more element of a filtered prefix. -/
theorem filter_take_succ {α : Type*} (p : α → Bool) (X : List α) {j : ℕ} (hj : j < X.length) :
    (X.take (j + 1)).filter p = (X.take j).filter p ++ (if p X[j] then [X[j]] else []) := by
  rw [List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some, List.filter_append]
  congr 1
  by_cases h : p X[j] <;> simp [h]

namespace FilterW

/-- The first operand of `RatCmp` (bank register `RatArith.pa`). -/
abbrev rPa : Fin 104 := 57
/-- The second operand of `RatCmp` (bank register `RatArith.pb`). -/
abbrev rPb : Fin 104 := 58
/-- The radix of `RatCmp` (bank register `RatArith.beta`). -/
abbrev rBeta : Fin 104 := 59
/-- The frontier of `RatCmp` (bank register `RatArith.frontier`). -/
abbrev rFrontier : Fin 104 := 61
/-- The order code of `RatCmp` (bank register `RatArith.ord`). -/
abbrev rOrd : Fin 104 := 64
/-- The first operand of `VecEqW` (bank register `VecEqW.pa`). -/
abbrev ePa : Fin 104 := 77
/-- The second operand of `VecEqW` (bank register `VecEqW.pb`). -/
abbrev ePb : Fin 104 := 78
/-- The radix of `VecEqW` (bank register `VecEqW.beta`). -/
abbrev eBeta : Fin 104 := 79
/-- The frontier of `VecEqW` (bank register `VecEqW.frontier`). -/
abbrev eFrontier : Fin 104 := 80
/-- The flag of `VecEqW` (bank register `VecEqW.flag`). -/
abbrev eFlag : Fin 104 := 81
/-- Address of the point list `X` (preserved). -/
abbrev pv : Fin 104 := 87
/-- Address of the correlation table of `X` (preserved). -/
abbrev pt : Fin 104 := 88
/-- Address of the comparand `c` (preserved). -/
abbrev pa : Fin 104 := 89
/-- The index `i` of the pivot `z = X[i]` (preserved). -/
abbrev piv : Fin 104 := 90
/-- The mode `md` of the filter: `0` for neighbors, `1` for levels (preserved). -/
abbrev lo : Fin 104 := 91
/-- The radix (preserved). -/
abbrev beta : Fin 104 := 92
/-- The frontier. -/
abbrev frontier : Fin 104 := 93
/-- The result: the address of the output, the initial frontier. -/
abbrev res : Fin 104 := 94
/-- Constant one. -/
abbrev one : Fin 104 := 95
/-- Constant two. -/
abbrev two : Fin 104 := 96
/-- The number `A` of points. -/
abbrev dim : Fin 104 := 97
/-- The loop index. -/
abbrev idx : Fin 104 := 98
/-- The number of points kept so far. -/
abbrev cnt : Fin 104 := 99
/-- The pointer to the vector of the pivot `X[i]`. -/
abbrev zp : Fin 104 := 100
/-- The address `pt + 2 + i A` of the entry pointers of the row `i` of the table. -/
abbrev rowp : Fin 104 := 101
/-- Scratch. -/
abbrev t : Fin 104 := 102
/-- Scratch. -/
abbrev s : Fin 104 := 103

/-- One round, for the point `X[j]`: unless `X[j] = X[i]` (`VecEqW`), compare the comparand
with `t(X[i], X[j])` (`RatCmp`) and append the pointer of `X[j]` if `md ≤ ordCode < 2`. -/
def body : Code .standard 104 := ram[
  t ← pv + two; t ← t + idx; t ← *t; ePa ← t; ePb ← zp; eBeta ← beta; eFrontier ← frontier;
  ⟪VecEqW.program.rename (natBank (by norm_num))⟫;
  t ← eFlag;
  if t = one then [ t ← t ] else [
    t ← rowp + idx; t ← *t; rPa ← pa; rPb ← t; rBeta ← beta; rFrontier ← frontier;
    ⟪RatCmp.program.rename (natBank (by norm_num))⟫;
    t ← rOrd;
    if t < lo then [ t ← t ] else [
      if t < two then [
        s ← pv + two; s ← s + idx; s ← *s; t ← res + two; t ← t + cnt; *t ← s;
        cnt ← cnt + one ] else [ t ← t ] ] ];
  idx ← idx + one ]

/-- **The filter of a point list at a pivot**: the header of the result at the frontier `f`
(the count is written last) with `k` pointer cells reserved after it, and `body` for every point. -/
def program : Code .standard 104 := ram[
  one ← #1; two ← #2; dim ← *pv; res ← frontier;
  t ← pv + one; t ← *t; s ← res + one; *s ← t;
  t ← dim + two; frontier ← frontier + t;
  t ← pv + two; t ← t + piv; zp ← *t;
  t ← piv * dim; t ← t + two; rowp ← pt + t;
  cnt ← #0; idx ← #0;
  while idx < dim do [ ⟪body⟫ ];
  *res ← cnt ]

/-- The instruction bound of one round. -/
def bodyTime (n ℓ L : ℕ) : ℕ := VecEqW.time n ℓ + RatCmp.time (2 * L) + 28

/-- The instruction bound, for dimension `n`, `k` points, entries of at most `ℓ` digits and
correlations and comparand of at most `L` digits. -/
def time (n k ℓ L : ℕ) : ℕ := k * (bodyTime n ℓ L + 2) + 21

/-- The cells used at the frontier: the result and the scratch of the comparisons. -/
def alloc (k ℓ L : ℕ) : ℕ := k + 2 + VecEqW.alloc ℓ + RatCmp.alloc (2 * L)

/-- The invariant of the loop after `j` rounds: the registers, the count and the pointer cells
of `(X.take j).filter (keep …)` (copies of pointers of `X`), and the memory below `f`. -/
def Inv (w : ℕ) (x : Data 104) {n : ℕ} (G : Matrix (Fin n) (Fin n) ℚ)
    (X : List (Algorithm.Vec n)) (rho2 c : ℚ) (md : ℕ) (z : Algorithm.Vec n) (i f pV pT j : ℕ)
    (y : Data 104) : Prop :=
  y.regs pv = pV ∧ y.regs pt = pT ∧ y.regs pa = x.regs pa ∧ y.regs piv = i ∧ y.regs lo = md ∧
    y.regs beta = radix w ∧ y.regs frontier = f + X.length + 2 ∧ y.regs res = f ∧
    y.regs one = 1 ∧ y.regs two = 2 ∧ y.regs dim = X.length ∧ y.regs zp = x.mem (pV + 2 + i) ∧
    y.regs rowp = pT + (i * X.length + 2) ∧
    y.regs cnt = ((X.take j).filter (keep G rho2 c md z)).length ∧ y.mem (f + 1) = n ∧
    (∀ c' (hc : c' < ((X.take j).filter (keep G rho2 c md z)).length),
      ∃ j' : ℕ, ∃ hj' : j' < X.length, y.mem (f + 2 + c') = x.mem (pV + 2 + j') ∧
        ((X.take j).filter (keep G rho2 c md z))[c'] = X[j']) ∧
    (∀ a < f, y.mem a = x.mem a)

/-- A round that keeps nothing preserves the invariant. -/
theorem inv_skip {w : ℕ} {x : Data 104} {n : ℕ} {G : Matrix (Fin n) (Fin n) ℚ}
    {X : List (Algorithm.Vec n)} {rho2 c : ℚ} {md : ℕ} {z : Algorithm.Vec n} {i f pV pT j : ℕ}
    (hj : j < X.length) {y y' : Data 104} (hy : Inv w x G X rho2 c md z i f pV pT j y)
    (hkeep : keep G rho2 c md z X[j] = false)
    (hregs : ∀ r : Fin 104, 87 ≤ r.val → r ≠ t → r ≠ s → r ≠ idx → y'.regs r = y.regs r)
    (hmem : ∀ a < f + X.length + 2, y'.mem a = y.mem a) :
    Inv w x G X rho2 c md z i f pV pT (j + 1) y' := by
  obtain ⟨g_pv, g_pt, g_pa, g_piv, g_lo, g_beta, g_fr, g_res, g_one, g_two, g_dim, g_zp, g_rowp,
    g_cnt, g_n, g_slots, g_mem⟩ := hy
  have hL : (X.take (j + 1)).filter (keep G rho2 c md z) =
      (X.take j).filter (keep G rho2 c md z) := by
    rw [filter_take_succ _ X hj, hkeep]
    simp
  rw [Inv, hL]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun c' hc => ?_,
    fun a ha => ?_⟩
  · rw [hregs pv (by decide) (by decide) (by decide) (by decide), g_pv]
  · rw [hregs pt (by decide) (by decide) (by decide) (by decide), g_pt]
  · rw [hregs pa (by decide) (by decide) (by decide) (by decide), g_pa]
  · rw [hregs piv (by decide) (by decide) (by decide) (by decide), g_piv]
  · rw [hregs lo (by decide) (by decide) (by decide) (by decide), g_lo]
  · rw [hregs beta (by decide) (by decide) (by decide) (by decide), g_beta]
  · rw [hregs frontier (by decide) (by decide) (by decide) (by decide), g_fr]
  · rw [hregs res (by decide) (by decide) (by decide) (by decide), g_res]
  · rw [hregs one (by decide) (by decide) (by decide) (by decide), g_one]
  · rw [hregs two (by decide) (by decide) (by decide) (by decide), g_two]
  · rw [hregs dim (by decide) (by decide) (by decide) (by decide), g_dim]
  · rw [hregs zp (by decide) (by decide) (by decide) (by decide), g_zp]
  · rw [hregs rowp (by decide) (by decide) (by decide) (by decide), g_rowp]
  · rw [hregs cnt (by decide) (by decide) (by decide) (by decide), g_cnt]
  · rw [hmem (f + 1) (by omega), g_n]
  · have hcX : c' < X.length := by
      have := List.length_filter_le (keep G rho2 c md z) (X.take j)
      have := List.length_take_le j X
      omega
    obtain ⟨j', hj', h₁, h₂⟩ := g_slots c' hc
    exact ⟨j', hj', by rw [hmem (f + 2 + c') (by omega), h₁], h₂⟩
  · rw [hmem a (by omega), g_mem a ha]

/-- A round that keeps `X[j]` preserves the invariant. -/
theorem inv_keep {w : ℕ} {x : Data 104} {n : ℕ} {G : Matrix (Fin n) (Fin n) ℚ}
    {X : List (Algorithm.Vec n)} {rho2 c : ℚ} {md : ℕ} {z : Algorithm.Vec n} {i f pV pT j : ℕ}
    (hj : j < X.length) {y y' : Data 104} (hy : Inv w x G X rho2 c md z i f pV pT j y)
    (hkeep : keep G rho2 c md z X[j] = true)
    (hregs : ∀ r : Fin 104, 87 ≤ r.val → r ≠ t → r ≠ s → r ≠ idx → r ≠ cnt →
      y'.regs r = y.regs r)
    (hcnt : y'.regs cnt = y.regs cnt + 1)
    (hslot : y'.mem (f + 2 + y.regs cnt) = x.mem (pV + 2 + j))
    (hmem : ∀ a < f + X.length + 2, a ≠ f + 2 + y.regs cnt → y'.mem a = y.mem a) :
    Inv w x G X rho2 c md z i f pV pT (j + 1) y' := by
  obtain ⟨g_pv, g_pt, g_pa, g_piv, g_lo, g_beta, g_fr, g_res, g_one, g_two, g_dim, g_zp, g_rowp,
    g_cnt, g_n, g_slots, g_mem⟩ := hy
  have hL : (X.take (j + 1)).filter (keep G rho2 c md z) =
      (X.take j).filter (keep G rho2 c md z) ++ [X[j]] := by
    rw [filter_take_succ _ X hj, hkeep]
    simp
  have hlen : ((X.take j).filter (keep G rho2 c md z)).length < X.length := by
    have h₁ : ((X.take j).filter (keep G rho2 c md z)).length + 1 ≤ (X.take (j + 1)).length := by
      have := List.length_filter_le (keep G rho2 c md z) (X.take (j + 1))
      rw [hL, List.length_append, List.length_singleton] at this
      exact this
    have h₂ := List.length_take_le (j + 1) X
    omega
  rw [Inv, hL]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun c' hc => ?_,
    fun a ha => ?_⟩
  · rw [hregs pv (by decide) (by decide) (by decide) (by decide) (by decide), g_pv]
  · rw [hregs pt (by decide) (by decide) (by decide) (by decide) (by decide), g_pt]
  · rw [hregs pa (by decide) (by decide) (by decide) (by decide) (by decide), g_pa]
  · rw [hregs piv (by decide) (by decide) (by decide) (by decide) (by decide), g_piv]
  · rw [hregs lo (by decide) (by decide) (by decide) (by decide) (by decide), g_lo]
  · rw [hregs beta (by decide) (by decide) (by decide) (by decide) (by decide), g_beta]
  · rw [hregs frontier (by decide) (by decide) (by decide) (by decide) (by decide), g_fr]
  · rw [hregs res (by decide) (by decide) (by decide) (by decide) (by decide), g_res]
  · rw [hregs one (by decide) (by decide) (by decide) (by decide) (by decide), g_one]
  · rw [hregs two (by decide) (by decide) (by decide) (by decide) (by decide), g_two]
  · rw [hregs dim (by decide) (by decide) (by decide) (by decide) (by decide), g_dim]
  · rw [hregs zp (by decide) (by decide) (by decide) (by decide) (by decide), g_zp]
  · rw [hregs rowp (by decide) (by decide) (by decide) (by decide) (by decide), g_rowp]
  · rw [hcnt, g_cnt, List.length_append, List.length_singleton]
  · rw [hmem (f + 1) (by omega) (by omega), g_n]
  · rw [List.length_append, List.length_singleton] at hc
    rcases Nat.lt_succ_iff_lt_or_eq.1 hc with hc' | hc'
    · obtain ⟨j', hj', h₁, h₂⟩ := g_slots c' hc'
      refine ⟨j', hj', by rw [hmem (f + 2 + c') (by omega) (by omega), h₁], ?_⟩
      rw [List.getElem_append_left hc', h₂]
    · subst hc'
      refine ⟨j, hj, by rw [← g_cnt, hslot], ?_⟩
      rw [List.getElem_append_right (le_refl _)]
      simp only [Nat.sub_self, List.getElem_singleton]
  · rw [hmem a (by omega) (by omega), g_mem a ha]

/-- **One round** of the filter. -/
theorem body_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 104) {n : ℕ} {G : Matrix (Fin n) (Fin n) ℚ}
    {X : List (Algorithm.Vec n)} {rho2 c : ℚ} {md : ℕ} {z : Algorithm.Vec n} {i f pV pT ℓ L : ℕ}
    (hi : i < X.length) (hz : X[i] = z)
    (hpv : VecListAt w x.mem pV X.get f)
    (hpt : RatTableAt w x.mem pT (corrTable G X rho2) f)
    (hpa : RatAt w x.mem (x.regs pa) c f)
    (hXd : ∀ v ∈ X, ∀ k, ratDigits w (v k) ≤ ℓ)
    (hcd : ratDigits w c ≤ L) (hTd : ∀ x' ∈ X, ratDigits w (Algorithm.corrF G rho2 z x') ≤ L)
    (hfit : Fits w (f + alloc X.length ℓ L)) (y : Data 104)
    (hy : Inv w x G X rho2 c md z i f pV pT (y.regs idx) y) (hlt : y.regs idx < X.length) :
    ∃ y', ExecWithin w body y y' (bodyTime n ℓ L) ∧
      Inv w x G X rho2 c md z i f pV pT (y.regs idx + 1) y' ∧ y'.regs idx = y.regs idx + 1 := by
  obtain ⟨j, hj⟩ : ∃ j, y.regs idx = j := ⟨_, rfl⟩
  rw [hj] at hy hlt ⊢
  have hy' := hy
  obtain ⟨g_pv, g_pt, g_pa, g_piv, g_lo, g_beta, g_fr, g_res, g_one, g_two, g_dim, g_zp, g_rowp,
    g_cnt, g_n, g_slots, g_mem⟩ := hy'
  have hpvf : pV + 1 + X.length < f := hpv.1
  have hptf : pT + 2 + X.length * X.length ≤ f := hpt.2.1
  have hij : i * X.length + j < X.length * X.length := by nlinarith
  have hal : alloc X.length ℓ L = X.length + 2 + VecEqW.alloc ℓ + RatCmp.alloc (2 * L) := rfl
  have hbt : bodyTime n ℓ L = VecEqW.time n ℓ + RatCmp.time (2 * L) + 28 := rfl
  have hcntA : y.regs cnt < X.length := by
    rw [g_cnt]
    have := List.length_filter_le (keep G rho2 c md z) (X.take j)
    have := List.length_take_le j X
    omega
  -- the operands
  have hXj : VecAt w y.mem (y.mem (pV + 2 + j)) X[j] (f + X.length + 2) :=
    vecAt_mono ((hpv.mono_mem g_mem).2.2.2 ⟨j, hlt⟩) (by omega)
  have hZ : VecAt w y.mem (x.mem (pV + 2 + i)) z (f + X.length + 2) := by
    have h := vecAt_mono ((hpv.mono_mem g_mem).2.2.2 ⟨i, hi⟩) (show f ≤ f + X.length + 2 by omega)
    rw [g_mem _ (by omega)] at h
    rw [← hz]
    exact h
  have hzX : z ∈ X := hz ▸ List.getElem_mem hi
  have h1 : Fits w 1 := fits_one (by omega)
  have hfpj : Fits w (pV + 2 + j) := hfit.of_le (by omega)
  have hfj1 : Fits w (j + 1) := hfit.of_le (by omega)
  unfold body
  wram_exec [g_pv, g_two, hj, g_zp, g_beta, g_fr]
  refine WP.name fun x₁ hx₁ => ?_
  -- 1. the test `X[j] = z`
  have em₁ : x₁.mem = y.mem := by subst hx₁; rfl
  have e₁ : x₁.regs ePa = y.mem (pV + 2 + j) := by subst hx₁; wram_simp
  have e₂ : x₁.regs ePb = x.mem (pV + 2 + i) := by subst hx₁; wram_simp
  have e₃ : x₁.regs eBeta = radix w := by subst hx₁; wram_simp
  have e₄ : x₁.regs eFrontier = f + X.length + 2 := by subst hx₁; wram_simp
  have g₁ : ∀ r : Fin 104, 87 ≤ r.val → r ≠ t → x₁.regs r = y.regs r := by
    intro r hr h₁
    have n₁ : r ≠ ePa := fin_ne_of_lt hr (by decide)
    have n₂ : r ≠ ePb := fin_ne_of_lt hr (by decide)
    have n₃ : r ≠ eBeta := fin_ne_of_lt hr (by decide)
    have n₄ : r ≠ eFrontier := fin_ne_of_lt hr (by decide)
    subst hx₁; wram_simp
  wram_call (VecEqW.exec hw (x₁.comap (natBank (k := 87) (n := 104) (by norm_num)))
    (u := X[j]) (v := z) (f := f + X.length + 2) (ℓ := ℓ) e₃ e₄
    (by show VecAt w x₁.mem (x₁.regs ePa) _ _; rw [e₁, em₁]; exact hXj)
    (by show VecAt w x₁.mem (x₁.regs ePb) _ _; rw [e₂, em₁]; exact hZ)
    (hXd _ (List.getElem_mem hlt)) (hXd _ hzX) (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₁ ⟨⟨hflag₁, -, hmem₁, -, -, -⟩, hout₁⟩
  have hflag : y₁.regs eFlag = if X[j] = z then 1 else 0 := hflag₁
  have k₁ : ∀ r : Fin 104, 87 ≤ r.val → r ≠ t → y₁.regs r = y.regs r :=
    fun r hr h₁ => by rw [hout₁ r (natBank_ne _ hr), g₁ r hr h₁]
  have hm₁ : ∀ a < f + X.length + 2, y₁.mem a = y.mem a := fun a ha => by
    rw [hmem₁ a ha, em₁]
  have y₁one : y₁.regs one = 1 := by rw [k₁ one (by decide) (by decide), g_one]
  have y₁idx : y₁.regs idx = j := by rw [k₁ idx (by decide) (by decide), hj]
  by_cases heq : X[j] = z
  · -- `X[j] = z`: skipped
    have hflag' : y₁.regs eFlag = 1 := by rw [hflag, ite_eq_left heq]
    have hkeep : keep G rho2 c md z X[j] = false := by
      unfold keep
      exact decide_eq_false fun h => h.1 heq
    wram_exec [hflag', y₁one, y₁idx]
    refine ⟨inv_skip hlt hy hkeep (fun r hr h₁ h₂ h₃ => ?_) (fun a ha => ?_), by wram_simp⟩
    · wram_simp; exact k₁ r hr h₁
    · wram_simp; exact hm₁ a ha
  · -- `X[j] ≠ z`: the comparison of `c` with `t(z, X[j])`
    have hflag' : y₁.regs eFlag ≠ 1 := by rw [hflag, ite_eq_right heq]; norm_num
    have y₁rowp : y₁.regs rowp = pT + (i * X.length + 2) := by
      rw [k₁ rowp (by decide) (by decide), g_rowp]
    have y₁pa : y₁.regs pa = x.regs pa := by rw [k₁ pa (by decide) (by decide), g_pa]
    have y₁beta : y₁.regs beta = radix w := by rw [k₁ beta (by decide) (by decide), g_beta]
    have y₁fr : y₁.regs frontier = f + X.length + 2 := by
      rw [k₁ frontier (by decide) (by decide), g_fr]
    have hfrj : Fits w (pT + (i * X.length + 2) + j) := hfit.of_le (by omega)
    have hT : RatAt w y₁.mem (y₁.mem (pT + (i * X.length + 2) + j))
        (Algorithm.corrF G rho2 z X[j]) (f + X.length + 2) := by
      have h := hpt.2.2.2.2 i hi j hlt
      have e : pT + 2 + (i * (corrTable G X rho2).numCols + j) = pT + (i * X.length + 2) + j := by
        show pT + 2 + (i * X.length + j) = pT + (i * X.length + 2) + j
        omega
      rw [e, corrTable_entry G X rho2 hi hlt, hz] at h
      have h' := (h.mono_mem (m' := y₁.mem) fun a ha => by
        rw [hm₁ a (by omega), g_mem a ha]).mono (show f ≤ f + X.length + 2 by omega)
      rw [hm₁ _ (by omega), g_mem _ (by omega)]
      exact h'
    have hC : RatAt w y₁.mem (x.regs pa) c (f + X.length + 2) :=
      (hpa.mono_mem fun a ha => by rw [hm₁ a (by omega), g_mem a ha]).mono (by omega)
    have htm := ratCmp_time_mono
      (show ratDigits w c + ratDigits w (Algorithm.corrF G rho2 z X[j]) ≤ 2 * L by
        have := hTd _ (List.getElem_mem hlt); omega)
    have ham := ratCmp_alloc_mono
      (show ratDigits w c + ratDigits w (Algorithm.corrF G rho2 z X[j]) ≤ 2 * L by
        have := hTd _ (List.getElem_mem hlt); omega)
    wram_exec [hflag', y₁one, y₁rowp, y₁idx, y₁pa, y₁beta, y₁fr]
    refine WP.name fun x₂ hx₂ => ?_
    have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
    have e₅ : x₂.regs rPa = x.regs pa := by subst hx₂; wram_simp
    have e₆ : x₂.regs rPb = y₁.mem (pT + (i * X.length + 2) + j) := by subst hx₂; wram_simp
    have e₇ : x₂.regs rBeta = radix w := by subst hx₂; wram_simp
    have e₈ : x₂.regs rFrontier = f + X.length + 2 := by subst hx₂; wram_simp
    have g₂ : ∀ r : Fin 104, 87 ≤ r.val → r ≠ t → x₂.regs r = y₁.regs r := by
      intro r hr h₁
      have n₁ : r ≠ rPa := fin_ne_of_lt hr (by decide)
      have n₂ : r ≠ rPb := fin_ne_of_lt hr (by decide)
      have n₃ : r ≠ rBeta := fin_ne_of_lt hr (by decide)
      have n₄ : r ≠ rFrontier := fin_ne_of_lt hr (by decide)
      subst hx₂; wram_simp
    wram_call (RatCmp.exec hw (x₂.comap (natBank (k := 77) (n := 104) (by norm_num)))
      (q₁ := c) (q₂ := Algorithm.corrF G rho2 z X[j]) (f := f + X.length + 2) e₇ e₈
      (by show RatAt w x₂.mem (x₂.regs rPa) _ _; rw [e₅, em₂]; exact hC)
      (by show RatAt w x₂.mem (x₂.regs rPb) _ _; rw [e₆, em₂]; exact hT)
      (hfit.of_le (by omega)))
      renamed (natBank_injective _) with y₂ ⟨⟨hord₂, -, hmem₂, -, -, -⟩, hout₂⟩
    have hord : y₂.regs rOrd = ordCode c (Algorithm.corrF G rho2 z X[j]) := hord₂
    have k₂ : ∀ r : Fin 104, 87 ≤ r.val → r ≠ t → y₂.regs r = y.regs r :=
      fun r hr h₁ => by rw [hout₂ r (natBank_ne _ (by omega)), g₂ r hr h₁, k₁ r hr h₁]
    have hm₂ : ∀ a < f + X.length + 2, y₂.mem a = y.mem a := fun a ha => by
      rw [hmem₂ a ha, em₂, hm₁ a ha]
    have y₂one : y₂.regs one = 1 := by rw [k₂ one (by decide) (by decide), g_one]
    have y₂two : y₂.regs two = 2 := by rw [k₂ two (by decide) (by decide), g_two]
    have y₂lo : y₂.regs lo = md := by rw [k₂ lo (by decide) (by decide), g_lo]
    have y₂idx : y₂.regs idx = j := by rw [k₂ idx (by decide) (by decide), hj]
    have y₂pv : y₂.regs pv = pV := by rw [k₂ pv (by decide) (by decide), g_pv]
    have y₂res : y₂.regs res = f := by rw [k₂ res (by decide) (by decide), g_res]
    have y₂cnt : y₂.regs cnt = y.regs cnt := k₂ cnt (by decide) (by decide)
    by_cases h₁ : ordCode c (Algorithm.corrF G rho2 z X[j]) < md
    · have hkeep : keep G rho2 c md z X[j] = false := by
        unfold keep
        exact decide_eq_false fun h => absurd h.2.1 (not_le.2 h₁)
      wram_exec [hord, y₂lo, h₁, y₂idx, y₂one]
      refine ⟨inv_skip hlt hy hkeep (fun r hr h₃ h₄ h₅ => ?_) (fun a ha => ?_), by wram_simp⟩
      · wram_simp; exact k₂ r hr h₃
      · wram_simp; exact hm₂ a ha
    · by_cases h₂ : ordCode c (Algorithm.corrF G rho2 z X[j]) < 2
      · have hkeep : keep G rho2 c md z X[j] = true := by
          unfold keep
          exact decide_eq_true ⟨heq, not_lt.1 h₁, h₂⟩
        have hf2 : Fits w (f + 2) := hfit.of_le (by omega)
        have hf2c : Fits w (f + 2 + y.regs cnt) := hfit.of_le (by omega)
        have hc1 : Fits w (y.regs cnt + 1) := hfit.of_le (by omega)
        have hpj : y₂.mem (pV + 2 + j) = x.mem (pV + 2 + j) := by
          rw [hm₂ _ (by omega), g_mem _ (by omega)]
        wram_exec [hord, y₂lo, h₁, y₂two, h₂, y₂pv, y₂idx, y₂res, y₂cnt, y₂one, hpj]
        refine ⟨inv_keep hlt hy hkeep (fun r hr h₃ h₄ h₅ h₆ => ?_) ?_ ?_
          (fun a ha hne => ?_), by wram_simp⟩
        · wram_simp; exact k₂ r hr h₃
        · wram_simp
        · wram_simp
        · wram_simp; exact hm₂ a ha
      · have hkeep : keep G rho2 c md z X[j] = false := by
          unfold keep
          exact decide_eq_false fun h => h₂ h.2.2
        wram_exec [hord, y₂lo, h₁, y₂two, h₂, y₂idx, y₂one]
        refine ⟨inv_skip hlt hy hkeep (fun r hr h₃ h₄ h₅ => ?_) (fun a ha => ?_), by wram_simp⟩
        · wram_simp; exact k₂ r hr h₃
        · wram_simp; exact hm₂ a ha

/-- **Filter by correlation.** For `w ≥ 2`, the point list `X` at `pv` (`VecListAt`), its
correlation table at `pt` (`RatTableAt`), a comparand `c` at `pa`, the pivot index `i < X.length` in
`piv` and the mode `md` in `lo`, below the frontier `f`, the program writes the list
`X.filter (keep G rho2 c md X[i])` at `f` (`VecListAt`, sharing the vectors of `X`; every pointer
cell is a copy of a pointer of `X`), with the frontier at `f + X.length + 2`, within
`time n k ℓ L` instructions. Memory below `f` is unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 104) {n : ℕ} {G : Matrix (Fin n) (Fin n) ℚ}
    {X : List (Algorithm.Vec n)} {rho2 c : ℚ} {md i f ℓ L : ℕ} (hi : i < X.length)
    (hbeta : x.regs beta = radix w) (hf : x.regs frontier = f) (hpiv : x.regs piv = i)
    (hlo : x.regs lo = md)
    (hpv : VecListAt w x.mem (x.regs pv) X.get f)
    (hpt : RatTableAt w x.mem (x.regs pt) (corrTable G X rho2) f)
    (hpa : RatAt w x.mem (x.regs pa) c f)
    (hXd : ∀ v ∈ X, ∀ k, ratDigits w (v k) ≤ ℓ)
    (hcd : ratDigits w c ≤ L) (hTd : ∀ x' ∈ X, ratDigits w (Algorithm.corrF G rho2 X[i] x') ≤ L)
    (hfit : Fits w (f + alloc X.length ℓ L)) :
    ∃ y, ExecWithin w program x y (time n X.length ℓ L) ∧
      y.regs res = f ∧
      VecListAt w y.mem f (X.filter (keep G rho2 c md X[i])).get (y.regs frontier) ∧
      (∀ k (hk : k < (X.filter (keep G rho2 c md X[i])).length),
        ∃ j : ℕ, ∃ hj : j < X.length, y.mem (f + 2 + k) = x.mem (x.regs pv + 2 + j) ∧
          (X.filter (keep G rho2 c md X[i]))[k] = X[j]) ∧
      y.regs frontier = f + X.length + 2 ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs beta = radix w ∧ y.regs pv = x.regs pv ∧ y.regs pt = x.regs pt ∧
      y.regs pa = x.regs pa ∧ y.regs piv = i ∧ y.regs lo = md := by
  obtain ⟨pV, hpV⟩ : ∃ p, x.regs pv = p := ⟨_, rfl⟩
  obtain ⟨pT, hpT⟩ : ∃ p, x.regs pt = p := ⟨_, rfl⟩
  rw [hpV] at hpv
  rw [hpT] at hpt
  have hpv' := hpv
  obtain ⟨hpvf, hA, hn, -⟩ := hpv'
  have hptf : pT + 2 + X.length * X.length ≤ f := hpt.2.1
  have hal : alloc X.length ℓ L = X.length + 2 + VecEqW.alloc ℓ + RatCmp.alloc (2 * L) := rfl
  have hiA : i * X.length ≤ X.length * X.length := Nat.mul_le_mul_right _ hi.le
  have h1 : Fits w 1 := fits_one (by omega)
  have h2 : Fits w 2 := (fits_self w).of_le hw
  have hf1 : Fits w (f + 1) := hfit.of_le (by omega)
  have hfA : Fits w (f + (X.length + 2)) := hfit.of_le (by omega)
  have hA2 : Fits w (X.length + 2) := hfit.of_le (by omega)
  have hp1 : Fits w (pV + 1) := hfit.of_le (by omega)
  have hp2 : Fits w (pV + 2) := hfit.of_le (by omega)
  have hp2i : Fits w (pV + 2 + i) := hfit.of_le (by omega)
  have hiA' : Fits w (i * X.length) := hfit.of_le (by omega)
  have hiA2 : Fits w (i * X.length + 2) := hfit.of_le (by omega)
  have hpt2 : Fits w (pT + (i * X.length + 2)) := hfit.of_le (by omega)
  unfold program
  wram_exec [hpV, hA, hn, hf, hpiv, hpT]
  refine WP.name fun x₀ hx₀ => ?_
  have hx₀i : x₀.regs idx = 0 := by subst hx₀; wram_simp
  have hx₀P : Inv w x G X rho2 c md X[i] i f pV pT (x₀.regs idx) x₀ := by
    rw [hx₀i]
    unfold Inv
    refine ⟨by subst hx₀; wram_simp [hpV], by subst hx₀; wram_simp [hpT],
      by subst hx₀; wram_simp, by subst hx₀; wram_simp [hpiv], by subst hx₀; wram_simp [hlo],
      by subst hx₀; wram_simp [hbeta], by subst hx₀; wram_simp; omega, by subst hx₀; wram_simp,
      by subst hx₀; wram_simp, by subst hx₀; wram_simp, by subst hx₀; wram_simp,
      by subst hx₀; wram_simp, by subst hx₀; wram_simp, by subst hx₀; wram_simp; simp,
      by subst hx₀; wram_simp, fun c' hc => ?_, fun a ha => by subst hx₀; wram_simp⟩
    simp at hc
  obtain ⟨y, hrun, hPy, -⟩ := ExecWithin.loop_count (index := idx) (limit := dim)
    (N := X.length) (body := body) (Inv w x G X rho2 c md X[i] i f pV pT)
    (fun y hy => hy.2.2.2.2.2.2.2.2.2.2.1)
    (body_exec hw x hi rfl hpv hpt hpa hXd hcd hTd hfit) (by omega) hx₀P
  rw [hx₀i, Nat.sub_zero] at hrun
  obtain ⟨g_pv, g_pt, g_pa, g_piv, g_lo, g_beta, g_fr, g_res, -, -, -, -, -, g_cnt, g_n,
    g_slots, g_mem⟩ := hPy
  rw [List.take_length] at g_cnt g_slots
  have hlen : (X.filter (keep G rho2 c md X[i])).length ≤ X.length :=
    List.length_filter_le _ _
  refine WP.of_execWithin hrun ?_
  have hff : Fits w f := hfit.of_le (by omega)
  wram_exec [g_res, g_cnt]
  refine ⟨by unfold time; omega, by wram_simp [g_res], ?_, fun k hk => ?_, by wram_simp [g_fr],
    fun a ha => ?_, by wram_simp [g_beta], by wram_simp [g_pv, hpV], by wram_simp [g_pt, hpT],
    by wram_simp [g_pa], by wram_simp [g_piv], by wram_simp [g_lo]⟩
  · wram_simp [g_fr]
    refine ⟨by omega, ?_, ?_, fun c' => ?_⟩
    · rw [Function.update_self]
    · rw [Function.update_of_ne (by omega), g_n]
    · have hc := c'.2
      obtain ⟨j', hj', h₁, h₂⟩ := g_slots c' hc
      rw [Function.update_of_ne (by omega), h₁]
      have hV : VecAt w x.mem (x.mem (pV + 2 + j')) X[j'] f := hpv.2.2.2 ⟨j', hj'⟩
      have e : (X.filter (keep G rho2 c md X[i])).get c' = X[j'] := h₂
      rw [e]
      exact vecAt_mono (hV.mono_mem fun a ha => by
        rw [Function.update_of_ne (by omega), g_mem a ha]) (by omega)
  · obtain ⟨j', hj', h₁, h₂⟩ := g_slots k hk
    refine ⟨j', hj', ?_, h₂⟩
    wram_simp
    rw [hpV, h₁]
  · wram_simp
    exact g_mem a ha
/-- **Filter by correlation on renamed registers.** -/
theorem exec_rename {r w : ℕ} (g : Fin 104 → Fin r) (hg : g.Injective) (hw : 2 ≤ w)
    (x : Data r) {n : ℕ} {G : Matrix (Fin n) (Fin n) ℚ}
    {X : List (Algorithm.Vec n)} {rho2 c : ℚ} {md i f ℓ L : ℕ} (hi : i < X.length)
    (hbeta : x.regs (g beta) = radix w) (hf : x.regs (g frontier) = f)
    (hpiv : x.regs (g piv) = i) (hlo : x.regs (g lo) = md)
    (hpv : VecListAt w x.mem (x.regs (g pv)) X.get f)
    (hpt : RatTableAt w x.mem (x.regs (g pt)) (corrTable G X rho2) f)
    (hpa : RatAt w x.mem (x.regs (g pa)) c f)
    (hXd : ∀ v ∈ X, ∀ k, ratDigits w (v k) ≤ ℓ)
    (hcd : ratDigits w c ≤ L) (hTd : ∀ x' ∈ X, ratDigits w (Algorithm.corrF G rho2 X[i] x') ≤ L)
    (hfit : Fits w (f + alloc X.length ℓ L)) :
    ∃ y, ExecWithin w (program.rename g) x y (time n X.length ℓ L) ∧
      y.regs (g res) = f ∧
      VecListAt w y.mem f (X.filter (keep G rho2 c md X[i])).get (y.regs (g frontier)) ∧
      (∀ k (hk : k < (X.filter (keep G rho2 c md X[i])).length),
        ∃ j : ℕ, ∃ hj : j < X.length, y.mem (f + 2 + k) = x.mem (x.regs (g pv) + 2 + j) ∧
          (X.filter (keep G rho2 c md X[i]))[k] = X[j]) ∧
      y.regs (g frontier) = f + X.length + 2 ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs (g beta) = radix w ∧ y.regs (g pv) = x.regs (g pv) ∧
      y.regs (g pt) = x.regs (g pt) ∧ y.regs (g pa) = x.regs (g pa) ∧ y.regs (g piv) = i ∧
      y.regs (g lo) = md ∧ ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁⟩, hframe⟩ :=
    ExecWithin.rename_post hg
      (exec hw (x.comap g) hi hbeta hf hpiv hlo hpv hpt hpa hXd hcd hTd hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, hframe⟩

end FilterW

/-! ### Neighbors, neighbor counts, levels and stars -/

namespace NeighborsW

open FilterW in
/-- **The neighbors** `N_z` of the pivot `z = X[i]` at threshold `s`: `FilterW` in mode `0`. -/
def program : Code .standard 104 := ram[ lo ← #0; ⟪FilterW.program⟫ ]

/-- The instruction bound. -/
def time (n k ℓ L : ℕ) : ℕ := FilterW.time n k ℓ L + 1

/-- **Neighbors (§3.1).** The program writes `neighborsF G X rho2 s X[i]` at `f` (`VecListAt`,
sharing the vectors of `X`), in the same order as Level F. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 104) {n : ℕ} {G : Matrix (Fin n) (Fin n) ℚ}
    {X : List (Algorithm.Vec n)} {rho2 s : ℚ} {i f ℓ L : ℕ} (hi : i < X.length)
    (hbeta : x.regs FilterW.beta = radix w) (hf : x.regs FilterW.frontier = f)
    (hpiv : x.regs FilterW.piv = i)
    (hpv : VecListAt w x.mem (x.regs FilterW.pv) X.get f)
    (hpt : RatTableAt w x.mem (x.regs FilterW.pt) (corrTable G X rho2) f)
    (hpa : RatAt w x.mem (x.regs FilterW.pa) s f)
    (hXd : ∀ v ∈ X, ∀ k, ratDigits w (v k) ≤ ℓ)
    (hsd : ratDigits w s ≤ L) (hTd : ∀ x' ∈ X, ratDigits w (Algorithm.corrF G rho2 X[i] x') ≤ L)
    (hfit : Fits w (f + FilterW.alloc X.length ℓ L)) :
    ∃ y, ExecWithin w program x y (time n X.length ℓ L) ∧
      y.regs FilterW.res = f ∧
      VecListAt w y.mem f (Algorithm.neighborsF G X rho2 s X[i]).get
        (y.regs FilterW.frontier) ∧
      (∀ k (hk : k < (Algorithm.neighborsF G X rho2 s X[i]).length),
        ∃ j : ℕ, ∃ hj : j < X.length, y.mem (f + 2 + k) = x.mem (x.regs FilterW.pv + 2 + j) ∧
          (Algorithm.neighborsF G X rho2 s X[i])[k] = X[j]) ∧
      y.regs FilterW.frontier = f + X.length + 2 ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs FilterW.beta = radix w ∧ y.regs FilterW.pv = x.regs FilterW.pv ∧
      y.regs FilterW.pt = x.regs FilterW.pt ∧ y.regs FilterW.pa = x.regs FilterW.pa ∧
      y.regs FilterW.piv = i := by
  unfold program
  wram_exec []
  refine WP.name fun x₁ hx₁ => ?_
  have em : x₁.mem = x.mem := by subst hx₁; rfl
  have epv : x₁.regs FilterW.pv = x.regs FilterW.pv := by subst hx₁; wram_simp
  have ept : x₁.regs FilterW.pt = x.regs FilterW.pt := by subst hx₁; wram_simp
  have epa : x₁.regs FilterW.pa = x.regs FilterW.pa := by subst hx₁; wram_simp
  obtain ⟨y, hy, hres, hV, hprov, hfr, hmem, hb, hpv', hpt', hpa', hpiv', -⟩ :=
    FilterW.exec hw x₁ (c := s) (md := 0) (ℓ := ℓ) (L := L) hi
      (by subst hx₁; wram_simp [hbeta]) (by subst hx₁; wram_simp [hf])
      (by subst hx₁; wram_simp [hpiv]) (by subst hx₁; wram_simp)
      (by rw [em, epv]; exact hpv) (by rw [em, ept]; exact hpt) (by rw [em, epa]; exact hpa)
      hXd hsd hTd hfit
  rw [filter_keep_zero] at hV hprov
  refine WP.of_execWithin hy ⟨by unfold time; omega, hres, hV, ?_, hfr,
    fun a ha => by rw [hmem a ha, em], hb, by rw [hpv', epv], by rw [hpt', ept],
    by rw [hpa', epa], hpiv'⟩
  intro k hk
  obtain ⟨j, hj, h₁, h₂⟩ := hprov k hk
  exact ⟨j, hj, by rw [h₁, em, epv], h₂⟩

/-- **Neighbors on renamed registers.** `NeighborsW.exec` for the program run on the registers
chosen by an injective `g`; the registers outside the image of `g` are unchanged. -/
theorem exec_rename {r w : ℕ} (g : Fin 104 → Fin r) (hg : g.Injective) (hw : 2 ≤ w)
    (x : Data r) {n : ℕ} {G : Matrix (Fin n) (Fin n) ℚ}
    {X : List (Algorithm.Vec n)} {rho2 s : ℚ} {i f ℓ L : ℕ} (hi : i < X.length)
    (hbeta : x.regs (g FilterW.beta) = radix w) (hf : x.regs (g FilterW.frontier) = f)
    (hpiv : x.regs (g FilterW.piv) = i)
    (hpv : VecListAt w x.mem (x.regs (g FilterW.pv)) X.get f)
    (hpt : RatTableAt w x.mem (x.regs (g FilterW.pt)) (corrTable G X rho2) f)
    (hpa : RatAt w x.mem (x.regs (g FilterW.pa)) s f)
    (hXd : ∀ v ∈ X, ∀ k, ratDigits w (v k) ≤ ℓ)
    (hsd : ratDigits w s ≤ L) (hTd : ∀ x' ∈ X, ratDigits w (Algorithm.corrF G rho2 X[i] x') ≤ L)
    (hfit : Fits w (f + FilterW.alloc X.length ℓ L)) :
    ∃ y, ExecWithin w (program.rename g) x y (time n X.length ℓ L) ∧
      y.regs (g FilterW.res) = f ∧
      VecListAt w y.mem f (Algorithm.neighborsF G X rho2 s X[i]).get
        (y.regs (g FilterW.frontier)) ∧
      (∀ k (hk : k < (Algorithm.neighborsF G X rho2 s X[i]).length),
        ∃ j : ℕ, ∃ hj : j < X.length,
          y.mem (f + 2 + k) = x.mem (x.regs (g FilterW.pv) + 2 + j) ∧
          (Algorithm.neighborsF G X rho2 s X[i])[k] = X[j]) ∧
      y.regs (g FilterW.frontier) = f + X.length + 2 ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs (g FilterW.beta) = radix w ∧ y.regs (g FilterW.pv) = x.regs (g FilterW.pv) ∧
      y.regs (g FilterW.pt) = x.regs (g FilterW.pt) ∧
      y.regs (g FilterW.pa) = x.regs (g FilterW.pa) ∧ y.regs (g FilterW.piv) = i ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀⟩, hframe⟩ :=
    ExecWithin.rename_post hg
      (exec hw (x.comap g) hi hbeta hf hpiv hpv hpt hpa hXd hsd hTd hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, hframe⟩

end NeighborsW

namespace LevelW

open FilterW in
/-- **The exact level** `{x ∈ X ∖ {z} : t(z, x) = a}` of `z = X[i]`: `FilterW` in mode `1`. -/
def program : Code .standard 104 := ram[ lo ← #1; ⟪FilterW.program⟫ ]

/-- The instruction bound. -/
def time (n k ℓ L : ℕ) : ℕ := FilterW.time n k ℓ L + 1

/-- **Exact levels (Lemma 6, Step 5).** The program writes `levelF G X rho2 a X[i]` at `f`
(`VecListAt`, sharing the vectors of `X`), in the same order as Level F. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 104) {n : ℕ} {G : Matrix (Fin n) (Fin n) ℚ}
    {X : List (Algorithm.Vec n)} {rho2 a : ℚ} {i f ℓ L : ℕ} (hi : i < X.length)
    (hbeta : x.regs FilterW.beta = radix w) (hf : x.regs FilterW.frontier = f)
    (hpiv : x.regs FilterW.piv = i)
    (hpv : VecListAt w x.mem (x.regs FilterW.pv) X.get f)
    (hpt : RatTableAt w x.mem (x.regs FilterW.pt) (corrTable G X rho2) f)
    (hpa : RatAt w x.mem (x.regs FilterW.pa) a f)
    (hXd : ∀ v ∈ X, ∀ k, ratDigits w (v k) ≤ ℓ)
    (had : ratDigits w a ≤ L) (hTd : ∀ x' ∈ X, ratDigits w (Algorithm.corrF G rho2 X[i] x') ≤ L)
    (hfit : Fits w (f + FilterW.alloc X.length ℓ L)) :
    ∃ y, ExecWithin w program x y (time n X.length ℓ L) ∧
      y.regs FilterW.res = f ∧
      VecListAt w y.mem f (Algorithm.levelF G X rho2 a X[i]).get (y.regs FilterW.frontier) ∧
      (∀ k (hk : k < (Algorithm.levelF G X rho2 a X[i]).length),
        ∃ j : ℕ, ∃ hj : j < X.length, y.mem (f + 2 + k) = x.mem (x.regs FilterW.pv + 2 + j) ∧
          (Algorithm.levelF G X rho2 a X[i])[k] = X[j]) ∧
      y.regs FilterW.frontier = f + X.length + 2 ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs FilterW.beta = radix w ∧ y.regs FilterW.pv = x.regs FilterW.pv ∧
      y.regs FilterW.pt = x.regs FilterW.pt ∧ y.regs FilterW.pa = x.regs FilterW.pa ∧
      y.regs FilterW.piv = i := by
  have h1 : Fits w 1 := fits_one (by omega)
  unfold program
  wram_exec []
  refine WP.name fun x₁ hx₁ => ?_
  have em : x₁.mem = x.mem := by subst hx₁; rfl
  have epv : x₁.regs FilterW.pv = x.regs FilterW.pv := by subst hx₁; wram_simp
  have ept : x₁.regs FilterW.pt = x.regs FilterW.pt := by subst hx₁; wram_simp
  have epa : x₁.regs FilterW.pa = x.regs FilterW.pa := by subst hx₁; wram_simp
  obtain ⟨y, hy, hres, hV, hprov, hfr, hmem, hb, hpv', hpt', hpa', hpiv', -⟩ :=
    FilterW.exec hw x₁ (c := a) (md := 1) (ℓ := ℓ) (L := L) hi
      (by subst hx₁; wram_simp [hbeta]) (by subst hx₁; wram_simp [hf])
      (by subst hx₁; wram_simp [hpiv]) (by subst hx₁; wram_simp)
      (by rw [em, epv]; exact hpv) (by rw [em, ept]; exact hpt) (by rw [em, epa]; exact hpa)
      hXd had hTd hfit
  rw [filter_keep_one] at hV hprov
  refine WP.of_execWithin hy ⟨by unfold time; omega, hres, hV, ?_, hfr,
    fun a ha => by rw [hmem a ha, em], hb, by rw [hpv', epv], by rw [hpt', ept],
    by rw [hpa', epa], hpiv'⟩
  intro k hk
  obtain ⟨j, hj, h₁, h₂⟩ := hprov k hk
  exact ⟨j, hj, by rw [h₁, em, epv], h₂⟩

/-- **Exact levels on renamed registers.** `LevelW.exec` for the program run on the registers
chosen by an injective `g`; the registers outside the image of `g` are unchanged. -/
theorem exec_rename {r w : ℕ} (g : Fin 104 → Fin r) (hg : g.Injective) (hw : 2 ≤ w)
    (x : Data r) {n : ℕ} {G : Matrix (Fin n) (Fin n) ℚ}
    {X : List (Algorithm.Vec n)} {rho2 a : ℚ} {i f ℓ L : ℕ} (hi : i < X.length)
    (hbeta : x.regs (g FilterW.beta) = radix w) (hf : x.regs (g FilterW.frontier) = f)
    (hpiv : x.regs (g FilterW.piv) = i)
    (hpv : VecListAt w x.mem (x.regs (g FilterW.pv)) X.get f)
    (hpt : RatTableAt w x.mem (x.regs (g FilterW.pt)) (corrTable G X rho2) f)
    (hpa : RatAt w x.mem (x.regs (g FilterW.pa)) a f)
    (hXd : ∀ v ∈ X, ∀ k, ratDigits w (v k) ≤ ℓ)
    (had : ratDigits w a ≤ L) (hTd : ∀ x' ∈ X, ratDigits w (Algorithm.corrF G rho2 X[i] x') ≤ L)
    (hfit : Fits w (f + FilterW.alloc X.length ℓ L)) :
    ∃ y, ExecWithin w (program.rename g) x y (time n X.length ℓ L) ∧
      y.regs (g FilterW.res) = f ∧
      VecListAt w y.mem f (Algorithm.levelF G X rho2 a X[i]).get (y.regs (g FilterW.frontier)) ∧
      (∀ k (hk : k < (Algorithm.levelF G X rho2 a X[i]).length),
        ∃ j : ℕ, ∃ hj : j < X.length,
          y.mem (f + 2 + k) = x.mem (x.regs (g FilterW.pv) + 2 + j) ∧
          (Algorithm.levelF G X rho2 a X[i])[k] = X[j]) ∧
      y.regs (g FilterW.frontier) = f + X.length + 2 ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs (g FilterW.beta) = radix w ∧ y.regs (g FilterW.pv) = x.regs (g FilterW.pv) ∧
      y.regs (g FilterW.pt) = x.regs (g FilterW.pt) ∧
      y.regs (g FilterW.pa) = x.regs (g FilterW.pa) ∧ y.regs (g FilterW.piv) = i ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀⟩, hframe⟩ :=
    ExecWithin.rename_post hg
      (exec hw (x.comap g) hi hbeta hf hpiv hpv hpt hpa hXd had hTd hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, hframe⟩

end LevelW

namespace NeighborCountW

open FilterW in
/-- **The neighbor count** `n_z(s)`: the neighbors (`NeighborsW`), their number read from the
length cell, and the frontier restored. -/
def program : Code .standard 104 := ram[
  ⟪NeighborsW.program⟫; cnt ← *res; frontier ← res ]

/-- The instruction bound. -/
def time (n k ℓ L : ℕ) : ℕ := FilterW.time n k ℓ L + 3

/-- **Neighbor counts (§3.1).** The program leaves `neighborCountF G X rho2 X[i] s` in `cnt` and
the frontier at `f`; memory below `f` is unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 104) {n : ℕ} {G : Matrix (Fin n) (Fin n) ℚ}
    {X : List (Algorithm.Vec n)} {rho2 s : ℚ} {i f ℓ L : ℕ} (hi : i < X.length)
    (hbeta : x.regs FilterW.beta = radix w) (hf : x.regs FilterW.frontier = f)
    (hpiv : x.regs FilterW.piv = i)
    (hpv : VecListAt w x.mem (x.regs FilterW.pv) X.get f)
    (hpt : RatTableAt w x.mem (x.regs FilterW.pt) (corrTable G X rho2) f)
    (hpa : RatAt w x.mem (x.regs FilterW.pa) s f)
    (hXd : ∀ v ∈ X, ∀ k, ratDigits w (v k) ≤ ℓ)
    (hsd : ratDigits w s ≤ L) (hTd : ∀ x' ∈ X, ratDigits w (Algorithm.corrF G rho2 X[i] x') ≤ L)
    (hfit : Fits w (f + FilterW.alloc X.length ℓ L)) :
    ∃ y, ExecWithin w program x y (time n X.length ℓ L) ∧
      y.regs FilterW.cnt = Algorithm.neighborCountF G X rho2 X[i] s ∧
      y.regs FilterW.frontier = f ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs FilterW.beta = radix w ∧ y.regs FilterW.pv = x.regs FilterW.pv ∧
      y.regs FilterW.pt = x.regs FilterW.pt ∧ y.regs FilterW.pa = x.regs FilterW.pa ∧
      y.regs FilterW.piv = i := by
  unfold program
  refine WP.exists_execWithin (WP.seq ?_)
  wram_call (NeighborsW.exec hw x (G := G) (X := X) (rho2 := rho2) (s := s) (ℓ := ℓ) (L := L)
    hi hbeta hf hpiv hpv hpt hpa hXd hsd hTd hfit) with y
      ⟨hres, hV, -, hfr, hmem, hb, hpv', hpt', hpa', hpiv'⟩
  have hc : y.mem f = Algorithm.neighborCountF G X rho2 X[i] s := hV.2.1
  have hff : Fits w f := hfit.of_le (by omega)
  wram_exec [hres, hc]
  refine ⟨by unfold time NeighborsW.time; omega, by wram_simp, by wram_simp [hres],
    fun a ha => by wram_simp; exact hmem a ha, by wram_simp [hb], by wram_simp [hpv'],
    by wram_simp [hpt'], by wram_simp [hpa'], by wram_simp [hpiv']⟩

/-- **Neighbor counts on renamed registers.** -/
theorem exec_rename {r w : ℕ} (g : Fin 104 → Fin r) (hg : g.Injective) (hw : 2 ≤ w)
    (x : Data r) {n : ℕ} {G : Matrix (Fin n) (Fin n) ℚ}
    {X : List (Algorithm.Vec n)} {rho2 s : ℚ} {i f ℓ L : ℕ} (hi : i < X.length)
    (hbeta : x.regs (g FilterW.beta) = radix w) (hf : x.regs (g FilterW.frontier) = f)
    (hpiv : x.regs (g FilterW.piv) = i)
    (hpv : VecListAt w x.mem (x.regs (g FilterW.pv)) X.get f)
    (hpt : RatTableAt w x.mem (x.regs (g FilterW.pt)) (corrTable G X rho2) f)
    (hpa : RatAt w x.mem (x.regs (g FilterW.pa)) s f)
    (hXd : ∀ v ∈ X, ∀ k, ratDigits w (v k) ≤ ℓ)
    (hsd : ratDigits w s ≤ L) (hTd : ∀ x' ∈ X, ratDigits w (Algorithm.corrF G rho2 X[i] x') ≤ L)
    (hfit : Fits w (f + FilterW.alloc X.length ℓ L)) :
    ∃ y, ExecWithin w (program.rename g) x y (time n X.length ℓ L) ∧
      y.regs (g FilterW.cnt) = Algorithm.neighborCountF G X rho2 X[i] s ∧
      y.regs (g FilterW.frontier) = f ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs (g FilterW.beta) = radix w ∧ y.regs (g FilterW.pv) = x.regs (g FilterW.pv) ∧
      y.regs (g FilterW.pt) = x.regs (g FilterW.pt) ∧
      y.regs (g FilterW.pa) = x.regs (g FilterW.pa) ∧ y.regs (g FilterW.piv) = i ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩, hframe⟩ :=
    ExecWithin.rename_post hg
      (exec hw (x.comap g) hi hbeta hf hpiv hpv hpt hpa hXd hsd hTd hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, hframe⟩

end NeighborCountW

namespace StarW

open FilterW in
/-- **The star** `z :: N_z` of `z = X[i]`: the neighbors one cell above the frontier, then the
header moved down by one cell and the pointer of `z` put in front. -/
def program : Code .standard 104 := ram[
  one ← #1; frontier ← frontier + one;
  ⟪NeighborsW.program⟫;
  one ← #1; two ← #2;
  t ← *res; t ← t + one; s ← res - one; *s ← t;
  t ← res + one; t ← *t; *res ← t;
  t ← pv + two; t ← t + piv; t ← *t; s ← res + one; *s ← t;
  res ← res - one ]

/-- The instruction bound. -/
def time (n k ℓ L : ℕ) : ℕ := NeighborsW.time n k ℓ L + 20

/-- The cells used at the frontier. -/
def alloc (k ℓ L : ℕ) : ℕ := FilterW.alloc k ℓ L + 1

/-- **Stars (§3.1, Steps 2 and 5).** The program writes `starF G X rho2 s X[i]` at `f`
(`VecListAt`, sharing the vectors of `X`). -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 104) {n : ℕ} {G : Matrix (Fin n) (Fin n) ℚ}
    {X : List (Algorithm.Vec n)} {rho2 s : ℚ} {i f ℓ L : ℕ} (hi : i < X.length)
    (hbeta : x.regs FilterW.beta = radix w) (hf : x.regs FilterW.frontier = f)
    (hpiv : x.regs FilterW.piv = i)
    (hpv : VecListAt w x.mem (x.regs FilterW.pv) X.get f)
    (hpt : RatTableAt w x.mem (x.regs FilterW.pt) (corrTable G X rho2) f)
    (hpa : RatAt w x.mem (x.regs FilterW.pa) s f)
    (hXd : ∀ v ∈ X, ∀ k, ratDigits w (v k) ≤ ℓ)
    (hsd : ratDigits w s ≤ L) (hTd : ∀ x' ∈ X, ratDigits w (Algorithm.corrF G rho2 X[i] x') ≤ L)
    (hfit : Fits w (f + alloc X.length ℓ L)) :
    ∃ y, ExecWithin w program x y (time n X.length ℓ L) ∧
      y.regs FilterW.res = f ∧
      VecListAt w y.mem f (Algorithm.starF G X rho2 s X[i]).get (y.regs FilterW.frontier) ∧
      (∀ k (hk : k < (Algorithm.starF G X rho2 s X[i]).length),
        ∃ j : ℕ, ∃ hj : j < X.length, y.mem (f + 2 + k) = x.mem (x.regs FilterW.pv + 2 + j) ∧
          (Algorithm.starF G X rho2 s X[i])[k] = X[j]) ∧
      y.regs FilterW.frontier = f + X.length + 3 ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs FilterW.beta = radix w ∧ y.regs FilterW.pv = x.regs FilterW.pv ∧
      y.regs FilterW.pt = x.regs FilterW.pt ∧ y.regs FilterW.pa = x.regs FilterW.pa ∧
      y.regs FilterW.piv = i := by
  obtain ⟨pV, hpV⟩ : ∃ p, x.regs FilterW.pv = p := ⟨_, rfl⟩
  rw [hpV] at hpv ⊢
  have hpvf : pV + 1 + X.length < f := hpv.1
  have hal : alloc X.length ℓ L = FilterW.alloc X.length ℓ L + 1 := rfl
  have hfal : X.length + 2 ≤ FilterW.alloc X.length ℓ L := by
    unfold FilterW.alloc; omega
  have h1 : Fits w 1 := fits_one (by omega)
  have h2 : Fits w 2 := (fits_self w).of_le hw
  have hf1 : Fits w (f + 1) := hfit.of_le (by omega)
  have hf2 : Fits w (f + 1 + 1) := hfit.of_le (by omega)
  have hp2 : Fits w (pV + 2) := hfit.of_le (by omega)
  have hp2i : Fits w (pV + 2 + i) := hfit.of_le (by omega)
  have hlenL : (Algorithm.neighborsF G X rho2 s X[i]).length ≤ X.length :=
    List.length_filter_le _ _
  have hL1 : Fits w ((Algorithm.neighborsF G X rho2 s X[i]).length + 1) :=
    hfit.of_le (by omega)
  unfold program
  wram_exec [hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em : x₁.mem = x.mem := by subst hx₁; rfl
  have e_pv : x₁.regs FilterW.pv = pV := by subst hx₁; wram_simp [hpV]
  have e_pt : x₁.regs FilterW.pt = x.regs FilterW.pt := by subst hx₁; wram_simp
  have e_pa : x₁.regs FilterW.pa = x.regs FilterW.pa := by subst hx₁; wram_simp
  have e_beta : x₁.regs FilterW.beta = radix w := by subst hx₁; wram_simp [hbeta]
  have e_fr : x₁.regs FilterW.frontier = f + 1 := by subst hx₁; wram_simp
  have e_piv : x₁.regs FilterW.piv = i := by subst hx₁; wram_simp [hpiv]
  wram_call (NeighborsW.exec hw x₁ (G := G) (X := X) (rho2 := rho2) (s := s) (ℓ := ℓ) (L := L)
    hi e_beta e_fr e_piv (by rw [em, e_pv]; exact Proj.vecListAt_mono hpv (by omega))
    (by rw [em, e_pt]; exact hpt.mono (by omega)) (by rw [em, e_pa]; exact hpa.mono (by omega))
    hXd hsd hTd (hfit.of_le (by omega))) with y₁
      ⟨hres₁, hV₁, hprov₁, hfr₁, hmem₁, hb₁, hpv₁, hpt₁, hpa₁, hpiv₁⟩
  rw [e_pv] at hpv₁ hprov₁
  have hc₁ : y₁.mem (f + 1) = (Algorithm.neighborsF G X rho2 s X[i]).length := hV₁.2.1
  have hn₁ : y₁.mem (f + 1 + 1) = n := hV₁.2.2.1
  have hz₁ : y₁.mem (pV + 2 + i) = x.mem (pV + 2 + i) := by
    rw [hmem₁ _ (by omega), em]
  have hT : NeighborsW.time n X.length ℓ L + 20 = time n X.length ℓ L := rfl
  wram_exec [hres₁, hc₁, hn₁, hpv₁, hpiv₁, hz₁]
  have hstar : Algorithm.starF G X rho2 s X[i] = X[i] :: Algorithm.neighborsF G X rho2 s X[i] :=
    rfl
  rw [hstar]
  refine ⟨by wram_simp, ?_, fun k hk => ?_, by wram_simp [hfr₁]; omega, fun a ha => ?_,
    by wram_simp [hb₁], by wram_simp [hpv₁], by wram_simp [hpt₁, e_pt],
    by wram_simp [hpa₁, e_pa], by wram_simp [hpiv₁]⟩
  · wram_simp [hfr₁]
    refine ⟨by simp only [List.length_cons]; omega, ?_, ?_, fun k => ?_⟩
    · simp only [List.length_cons]
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_self]
    · rw [Function.update_of_ne (by omega), Function.update_self]
    · obtain ⟨k, hk⟩ := k
      cases k with
      | zero =>
        simp only [List.get_eq_getElem, List.getElem_cons_zero, Nat.add_zero]
        rw [Function.update_self]
        exact vecAt_mono ((hpv.2.2.2 ⟨i, hi⟩).mono_mem fun a ha => by
          rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_of_ne (by omega), hmem₁ a (by omega), em]) (by omega)
      | succ k =>
        simp only [List.length_cons] at hk
        have hk' : k < (Algorithm.neighborsF G X rho2 s X[i]).length := by omega
        obtain ⟨j, hj, h₁, h₂⟩ := hprov₁ k hk'
        simp only [List.get_eq_getElem, List.getElem_cons_succ]
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), show f + 2 + (k + 1) = f + 1 + 2 + k by omega, h₁,
          em, h₂]
        exact vecAt_mono ((hpv.2.2.2 ⟨j, hj⟩).mono_mem fun a ha => by
          rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_of_ne (by omega), hmem₁ a (by omega), em]) (by omega)
  · cases k with
    | zero =>
      refine ⟨i, hi, ?_, rfl⟩
      wram_simp
    | succ k =>
      simp only [List.length_cons] at hk
      have hk' : k < (Algorithm.neighborsF G X rho2 s X[i]).length := by omega
      obtain ⟨j, hj, h₁, h₂⟩ := hprov₁ k hk'
      refine ⟨j, hj, ?_, by rw [List.getElem_cons_succ, h₂]⟩
      wram_simp
      rw [show f + 2 + (k + 1) = f + 1 + 2 + k by omega, h₁, em]
  · wram_simp
    rw [hmem₁ a (by omega), em]

/-- **Stars on renamed registers.** `StarW.exec` for the program run on the registers chosen by
an injective `g`; the registers outside the image of `g` are unchanged. -/
theorem exec_rename {r w : ℕ} (g : Fin 104 → Fin r) (hg : g.Injective) (hw : 2 ≤ w)
    (x : Data r) {n : ℕ} {G : Matrix (Fin n) (Fin n) ℚ}
    {X : List (Algorithm.Vec n)} {rho2 s : ℚ} {i f ℓ L : ℕ} (hi : i < X.length)
    (hbeta : x.regs (g FilterW.beta) = radix w) (hf : x.regs (g FilterW.frontier) = f)
    (hpiv : x.regs (g FilterW.piv) = i)
    (hpv : VecListAt w x.mem (x.regs (g FilterW.pv)) X.get f)
    (hpt : RatTableAt w x.mem (x.regs (g FilterW.pt)) (corrTable G X rho2) f)
    (hpa : RatAt w x.mem (x.regs (g FilterW.pa)) s f)
    (hXd : ∀ v ∈ X, ∀ k, ratDigits w (v k) ≤ ℓ)
    (hsd : ratDigits w s ≤ L) (hTd : ∀ x' ∈ X, ratDigits w (Algorithm.corrF G rho2 X[i] x') ≤ L)
    (hfit : Fits w (f + alloc X.length ℓ L)) :
    ∃ y, ExecWithin w (program.rename g) x y (time n X.length ℓ L) ∧
      y.regs (g FilterW.res) = f ∧
      VecListAt w y.mem f (Algorithm.starF G X rho2 s X[i]).get (y.regs (g FilterW.frontier)) ∧
      (∀ k (hk : k < (Algorithm.starF G X rho2 s X[i]).length),
        ∃ j : ℕ, ∃ hj : j < X.length,
          y.mem (f + 2 + k) = x.mem (x.regs (g FilterW.pv) + 2 + j) ∧
          (Algorithm.starF G X rho2 s X[i])[k] = X[j]) ∧
      y.regs (g FilterW.frontier) = f + X.length + 3 ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs (g FilterW.beta) = radix w ∧ y.regs (g FilterW.pv) = x.regs (g FilterW.pv) ∧
      y.regs (g FilterW.pt) = x.regs (g FilterW.pt) ∧
      y.regs (g FilterW.pa) = x.regs (g FilterW.pa) ∧ y.regs (g FilterW.piv) = i ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀⟩, hframe⟩ :=
    ExecWithin.rename_post hg
      (exec hw (x.comap g) hi hbeta hf hpiv hpv hpt hpa hXd hsd hTd hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, hframe⟩

end StarW

/-! ### Translating a list of vectors -/

/-- The cells of the vector at `q` of length `k` lie at or above `q`: its entries lie at or above
its pointer cells, each rational with its two pointers above it (the form of the `exec` theorems of
`VecSubW`, `ProjW` and `ProjAwayW`). -/
def VecAbove (m : ℕ → ℕ) (q k : ℕ) : Prop :=
  ∀ i : Fin k, q + k + 1 ≤ m (q + 1 + i) ∧ m (q + 1 + i) + 2 ≤ m (m (q + 1 + i)) ∧
    m (q + 1 + i) + 2 ≤ m (m (q + 1 + i) + 1)

/-- **Frame above a vector.** A vector at `q` whose cells lie at or above `q` stays valid, with
this property, when memory is unchanged on `[q, F)`. -/
theorem vecAbove_frame {w : ℕ} {m m' : ℕ → ℕ} {q k F : ℕ} {v : Fin k → ℚ}
    (hab : VecAbove m q k) (hv : VecAt w m q v F) (hm : ∀ a, q ≤ a → a < F → m' a = m a) :
    VecAbove m' q k ∧ VecAt w m' q v F := by
  obtain ⟨hqF, hk, hent⟩ := hv
  have hcells : ∀ i : Fin k, m' (q + 1 + i) = m (q + 1 + i) ∧
      m' (m (q + 1 + i)) = m (m (q + 1 + i)) ∧
      m' (m (q + 1 + i) + 1) = m (m (q + 1 + i) + 1) := by
    intro i
    have hi := i.2
    obtain ⟨h₁, h₂, h₃⟩ := hab i
    have hR := (hent i).1
    exact ⟨hm _ (by omega) (by omega), hm _ (by omega) (by omega), hm _ (by omega) (by omega)⟩
  refine ⟨fun i => ?_, hqF, by rw [hm q le_rfl (by omega), hk], fun i => ?_⟩
  · obtain ⟨e₁, e₂, e₃⟩ := hcells i
    rw [e₁, e₂, e₃]
    exact hab i
  · obtain ⟨e₁, -, -⟩ := hcells i
    obtain ⟨h₁, h₂, h₃⟩ := hab i
    rw [e₁]
    exact Proj.ratAt_of_eq_above (hent i) (by omega) (by omega) (by omega)
      fun a ha hb => hm a (by omega) hb

/-- Entries of a translated list. -/
theorem getElem_map_sub {n : ℕ} (L : List (Algorithm.Vec n)) (c : Algorithm.Vec n) {j : ℕ}
    (hj : j < (L.map (· - c)).length) :
    (L.map (· - c))[j] = L[j]'(by simpa using hj) - c := by
  simp

namespace MapSubW

/-- The first operand of `VecSubW` (bank register `VecSubW.pa`). -/
abbrev vPa : Fin 102 := 77
/-- The second operand of `VecSubW` (bank register `VecSubW.pb`). -/
abbrev vPb : Fin 102 := 78
/-- The radix of `VecSubW` (bank register `VecSubW.beta`). -/
abbrev vBeta : Fin 102 := 79
/-- The half width of `VecSubW` (bank register `VecSubW.half`). -/
abbrev vHalf : Fin 102 := 80
/-- The frontier of `VecSubW` (bank register `VecSubW.frontier`). -/
abbrev vFrontier : Fin 102 := 81
/-- The result of `VecSubW` (bank register `VecSubW.res`). -/
abbrev vRes : Fin 102 := 82
/-- Address of the point list `X` (preserved). -/
abbrev pv : Fin 102 := 89
/-- Address of the vector `c` subtracted (preserved). -/
abbrev pc : Fin 102 := 90
/-- The radix (preserved). -/
abbrev beta : Fin 102 := 91
/-- The half width `w / 2` (preserved). -/
abbrev half : Fin 102 := 92
/-- The frontier. -/
abbrev frontier : Fin 102 := 93
/-- The result: the address of the output, the initial frontier. -/
abbrev res : Fin 102 := 94
/-- Constant one. -/
abbrev one : Fin 102 := 95
/-- Constant two. -/
abbrev two : Fin 102 := 96
/-- The number of vectors. -/
abbrev dim : Fin 102 := 97
/-- The loop index. -/
abbrev idx : Fin 102 := 98
/-- The address `f + 2` of the pointer cells of the result. -/
abbrev out : Fin 102 := 99
/-- Scratch. -/
abbrev t : Fin 102 := 100
/-- Scratch. -/
abbrev s : Fin 102 := 101

/-- One round: the difference `L[j] - c` (`VecSubW`), whose address goes into the cell
`f + 2 + j`. -/
def body : Code .standard 102 := ram[
  t ← pv + two; t ← t + idx; t ← *t; vPa ← t; vPb ← pc; vBeta ← beta; vHalf ← half;
  vFrontier ← frontier;
  ⟪VecSubW.program.rename (natBank (by norm_num))⟫;
  t ← vRes; s ← out + idx; *s ← t; frontier ← vFrontier; idx ← idx + one ]

/-- **The translate** `L.map (· - c)` of a list of vectors: the header and the pointer cells at
the frontier, then `body` for every vector. -/
def program : Code .standard 102 := ram[
  one ← #1; two ← #2; dim ← *pv; res ← frontier; *res ← dim;
  t ← pv + one; t ← *t; s ← res + one; *s ← t;
  out ← res + two; t ← dim + two; frontier ← frontier + t; idx ← #0;
  while idx < dim do [ ⟪body⟫ ] ]

/-- The instruction bound, for dimension `n`, `k` vectors and entries of at most `β` bits and
`ℓ` digits. -/
def time (n k β ℓ : ℕ) : ℕ := k * (VecSubW.time n β ℓ + 15) + 15

/-- The cells allocated at the frontier. -/
def alloc (n k β ℓ : ℕ) : ℕ := k + 2 + k * VecSubW.alloc n β ℓ

/-- The invariant of the loop after `j` rounds (each difference with its cells above itself). -/
def Inv (w : ℕ) (x : Data 102) {n : ℕ} (L : List (Algorithm.Vec n)) (c : Algorithm.Vec n)
    (f A j : ℕ) (y : Data 102) : Prop :=
  y.regs pv = x.regs pv ∧ y.regs pc = x.regs pc ∧ y.regs beta = radix w ∧
    y.regs half = w / 2 ∧ y.regs res = f ∧ y.regs one = 1 ∧ y.regs two = 2 ∧
    y.regs dim = L.length ∧ y.regs out = f + 2 ∧ f + L.length + 2 ≤ y.regs frontier ∧
    y.regs frontier ≤ f + L.length + 2 + j * A ∧ y.mem f = L.length ∧ y.mem (f + 1) = n ∧
    (∀ j' (hj' : j' < L.length), j' < j → f + L.length + 2 ≤ y.mem (f + 2 + j') ∧
      VecAbove y.mem (y.mem (f + 2 + j')) n ∧
      VecAt w y.mem (y.mem (f + 2 + j')) (L[j'] - c) (y.regs frontier)) ∧
    (∀ a < f, y.mem a = x.mem a)

/-- **One round** of the translation. -/
theorem body_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 102) {n : ℕ} {L : List (Algorithm.Vec n)}
    {c : Algorithm.Vec n} {f β ℓ : ℕ}
    (hpv : VecListAt w x.mem (x.regs pv) L.get f) (hpc : VecAt w x.mem (x.regs pc) c f)
    (hLb : ∀ v ∈ L, ∀ i, ratBits (v i) ≤ β) (hLd : ∀ v ∈ L, ∀ i, ratDigits w (v i) ≤ ℓ)
    (hcb : ∀ i, ratBits (c i) ≤ β) (hcd : ∀ i, ratDigits w (c i) ≤ ℓ)
    (hfit : Fits w (f + alloc n L.length β ℓ)) (y : Data 102)
    (hy : Inv w x L c f (VecSubW.alloc n β ℓ) (y.regs idx) y) (hlt : y.regs idx < L.length) :
    ∃ z, ExecWithin w body y z (VecSubW.time n β ℓ + 13) ∧
      Inv w x L c f (VecSubW.alloc n β ℓ) (y.regs idx + 1) z ∧ z.regs idx = y.regs idx + 1 := by
  obtain ⟨j, hj⟩ : ∃ j, y.regs idx = j := ⟨_, rfl⟩
  rw [hj] at hy hlt ⊢
  obtain ⟨g_pv, g_pc, g_beta, g_half, g_res, g_one, g_two, g_dim, g_out, hF0, hF, hk0, hk1,
    hent, hmem⟩ := hy
  obtain ⟨F, hFr⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
  rw [hFr] at hF0 hF hent
  obtain ⟨pV, hpV⟩ : ∃ p, x.regs pv = p := ⟨_, rfl⟩
  obtain ⟨pC, hpC⟩ : ∃ p, x.regs pc = p := ⟨_, rfl⟩
  rw [hpV] at hpv g_pv
  rw [hpC] at hpc g_pc
  have hal : alloc n L.length β ℓ = L.length + 2 + L.length * VecSubW.alloc n β ℓ := rfl
  have hjA : (j + 1) * VecSubW.alloc n β ℓ ≤ L.length * VecSubW.alloc n β ℓ :=
    Nat.mul_le_mul_right _ hlt
  have hsA : (j + 1) * VecSubW.alloc n β ℓ = j * VecSubW.alloc n β ℓ + VecSubW.alloc n β ℓ :=
    Nat.succ_mul _ _
  have hpvf : pV + 1 + L.length < f := hpv.1
  have hLj : VecAt w y.mem (y.mem (pV + 2 + j)) L[j] F :=
    vecAt_mono ((hpv.mono_mem hmem).2.2.2 ⟨j, hlt⟩) (by omega)
  have hC : VecAt w y.mem pC c F := vecAt_mono (hpc.mono_mem hmem) (by omega)
  have h1 : Fits w 1 := fits_one (by omega)
  have hfp : Fits w (pV + 2 + j) := hfit.of_le (by omega)
  unfold body
  wram_exec [g_pv, g_two, hj, g_pc, g_beta, g_half, hFr]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = y.mem := by subst hx₁; rfl
  have e₁ : x₁.regs vPa = y.mem (pV + 2 + j) := by subst hx₁; wram_simp
  have e₂ : x₁.regs vPb = pC := by subst hx₁; wram_simp
  have e₃ : x₁.regs vBeta = radix w := by subst hx₁; wram_simp
  have e₄ : x₁.regs vHalf = w / 2 := by subst hx₁; wram_simp
  have e₅ : x₁.regs vFrontier = F := by subst hx₁; wram_simp
  have g₁ : ∀ r : Fin 102, 89 ≤ r.val → r ≠ t → x₁.regs r = y.regs r := by
    intro r hr h₁
    have n₁ : r ≠ vPa := fin_ne_of_lt hr (by decide)
    have n₂ : r ≠ vPb := fin_ne_of_lt hr (by decide)
    have n₃ : r ≠ vBeta := fin_ne_of_lt hr (by decide)
    have n₄ : r ≠ vHalf := fin_ne_of_lt hr (by decide)
    have n₅ : r ≠ vFrontier := fin_ne_of_lt hr (by decide)
    subst hx₁; wram_simp
  wram_call (VecSubW.exec hw (x₁.comap (natBank (k := 89) (n := 102) (by norm_num)))
    (u := L[j]) (v := c) (f := F) (β := β) (ℓ := ℓ) e₃ e₄ e₅
    (by show VecAt w x₁.mem (x₁.regs vPa) _ F; rw [e₁, em₁]; exact hLj)
    (by show VecAt w x₁.mem (x₁.regs vPb) _ F; rw [e₂, em₁]; exact hC)
    (hLb _ (List.getElem_mem hlt)) (hLd _ (List.getElem_mem hlt)) hcb hcd
    (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₁ ⟨⟨hres₁, hD₁, hab₁, hhi₁, hmem₁, -, -, -, -⟩, hout₁⟩
  have hres₁' : y₁.regs vRes = F := hres₁
  obtain ⟨F₁, hF₁⟩ : ∃ F', y₁.regs vFrontier = F' := ⟨_, rfl⟩
  have hD₁' : VecAt w y₁.mem F (L[j] - c) F₁ := hF₁ ▸ hD₁
  have hhi₁' : F₁ ≤ F + VecSubW.alloc n β ℓ := hF₁ ▸ hhi₁
  have hFF₁ : F + n < F₁ := hD₁'.1
  have k₂ : ∀ r : Fin 102, 89 ≤ r.val → r ≠ t → r ≠ s → y₁.regs r = y.regs r :=
    fun r hr h₁ _ => by rw [hout₁ r (natBank_ne _ hr), g₁ r hr h₁]
  have y₁out : y₁.regs out = f + 2 := by rw [k₂ out (by decide) (by decide) (by decide), g_out]
  have y₁idx : y₁.regs idx = j := by rw [k₂ idx (by decide) (by decide) (by decide), hj]
  have y₁one : y₁.regs one = 1 := by rw [k₂ one (by decide) (by decide) (by decide), g_one]
  have hm₁ : ∀ a < F, y₁.mem a = y.mem a := fun a ha => by rw [hmem₁ a ha, em₁]
  have hff : Fits w (f + 2 + j) := hfit.of_le (by omega)
  have hfj : Fits w (j + 1) := hfit.of_le (by omega)
  wram_exec [hres₁', y₁out, y₁idx, hF₁, y₁one]
  unfold Inv
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun j' hj' hjj => ?_,
    fun a ha => ?_⟩, by wram_simp⟩
  · wram_simp; rw [k₂ pv (by decide) (by decide) (by decide), g_pv, hpV]
  · wram_simp; rw [k₂ pc (by decide) (by decide) (by decide), g_pc, hpC]
  · wram_simp; rw [k₂ beta (by decide) (by decide) (by decide), g_beta]
  · wram_simp; rw [k₂ half (by decide) (by decide) (by decide), g_half]
  · wram_simp; rw [k₂ res (by decide) (by decide) (by decide), g_res]
  · wram_simp; exact y₁one
  · wram_simp; rw [k₂ two (by decide) (by decide) (by decide), g_two]
  · wram_simp; rw [k₂ dim (by decide) (by decide) (by decide), g_dim]
  · wram_simp; exact y₁out
  · wram_simp; omega
  · wram_simp; omega
  · wram_simp; rw [hm₁ f (by omega), hk0]
  · wram_simp; rw [hm₁ (f + 1) (by omega), hk1]
  · by_cases hjj' : j' = j
    · subst hjj'
      wram_simp
      refine ⟨by omega, ?_⟩
      exact vecAbove_frame hab₁ hD₁' fun a ha hb => Function.update_of_ne (by omega) _ _
    · have hlt' : j' < j := by omega
      obtain ⟨h₁, h₂, h₃⟩ := hent j' hj' hlt'
      have hq : y₁.mem (f + 2 + j') = y.mem (f + 2 + j') := hm₁ _ (by omega)
      wram_simp
      rw [hq]
      refine ⟨h₁, ?_⟩
      obtain ⟨k₃, k₄⟩ := vecAbove_frame h₂ h₃ (m' := y₁.mem) fun a _ hb => hm₁ a hb
      exact vecAbove_frame k₃ (vecAt_mono k₄ (by omega)) fun a ha hb =>
        Function.update_of_ne (by omega) _ _
  · wram_simp
    rw [hm₁ a (by omega), hmem a ha]

/-- **Translating a list of vectors.** The program writes the list `L.map (· - c)` at `f`
(`VecListAt`, each vector with its cells above itself, `VecAbove`). -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 102) {n : ℕ} {L : List (Algorithm.Vec n)}
    {c : Algorithm.Vec n} {f β ℓ : ℕ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hpv : VecListAt w x.mem (x.regs pv) L.get f) (hpc : VecAt w x.mem (x.regs pc) c f)
    (hLb : ∀ v ∈ L, ∀ i, ratBits (v i) ≤ β) (hLd : ∀ v ∈ L, ∀ i, ratDigits w (v i) ≤ ℓ)
    (hcb : ∀ i, ratBits (c i) ≤ β) (hcd : ∀ i, ratDigits w (c i) ≤ ℓ)
    (hfit : Fits w (f + alloc n L.length β ℓ)) :
    ∃ y, ExecWithin w program x y (time n L.length β ℓ) ∧
      y.regs res = f ∧ VecListAt w y.mem f (L.map (· - c)).get (y.regs frontier) ∧
      (∀ j < L.length, f + L.length + 2 ≤ y.mem (f + 2 + j) ∧
        VecAbove y.mem (y.mem (f + 2 + j)) n) ∧
      y.regs frontier ≤ f + alloc n L.length β ℓ ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs beta = radix w ∧ y.regs half = w / 2 ∧ y.regs pv = x.regs pv ∧
      y.regs pc = x.regs pc := by
  obtain ⟨pV, hpV⟩ : ∃ p, x.regs pv = p := ⟨_, rfl⟩
  have hpv' := hpv
  rw [hpV] at hpv'
  obtain ⟨hpn, hk, hn, -⟩ := hpv'
  have hal : alloc n L.length β ℓ = L.length + 2 + L.length * VecSubW.alloc n β ℓ := rfl
  have h1 : Fits w 1 := fits_one (by omega)
  have h2 : Fits w 2 := (fits_self w).of_le hw
  have hf1 : Fits w (f + 1) := hfit.of_le (by omega)
  have hf2 : Fits w (f + 2) := hfit.of_le (by omega)
  have hp1 : Fits w (pV + 1) := hfit.of_le (by omega)
  have hk2 : Fits w (L.length + 2) := hfit.of_le (by omega)
  have hfk : Fits w (f + (L.length + 2)) := hfit.of_le (by omega)
  unfold program
  wram_exec [hpV, hk, hn, hf]
  refine WP.name fun x₀ hx₀ => ?_
  have hx₀i : x₀.regs idx = 0 := by subst hx₀; wram_simp
  have hx₀P : Inv w x L c f (VecSubW.alloc n β ℓ) (x₀.regs idx) x₀ := by
    rw [hx₀i]
    unfold Inv
    refine ⟨by subst hx₀; wram_simp, by subst hx₀; wram_simp, by subst hx₀; wram_simp [hbeta],
      by subst hx₀; wram_simp [hhalf], by subst hx₀; wram_simp, by subst hx₀; wram_simp,
      by subst hx₀; wram_simp, by subst hx₀; wram_simp, by subst hx₀; wram_simp,
      by subst hx₀; wram_simp; omega, by subst hx₀; wram_simp; omega, by subst hx₀; wram_simp,
      by subst hx₀; wram_simp, fun j' _ hj' => absurd hj' (Nat.not_lt_zero _),
      fun a ha => by subst hx₀; wram_simp⟩
  obtain ⟨y, hrun, hPy, -⟩ := ExecWithin.loop_count (index := idx) (limit := dim)
    (N := L.length) (body := body) (Inv w x L c f (VecSubW.alloc n β ℓ))
    (fun y hy => hy.2.2.2.2.2.2.2.1)
    (body_exec hw x hpv hpc hLb hLd hcb hcd hfit) (by omega) hx₀P
  rw [hx₀i, Nat.sub_zero] at hrun
  obtain ⟨g_pv, g_pc, g_beta, g_half, g_res, -, -, -, -, hF0, hF, hyk0, hyk1, hent, hmem⟩ := hPy
  have hT : L.length * (VecSubW.time n β ℓ + 13 + 2) + 2 + 13 = time n L.length β ℓ := by
    unfold time; ring
  refine WP.of_execWithin hrun ⟨by omega, g_res, ?_, fun j hj => ?_, by omega, hmem, g_beta,
    g_half, g_pv, g_pc⟩
  · refine ⟨by simp only [List.length_map]; omega, by rw [hyk0, List.length_map],
      by rw [hyk1], fun j => ?_⟩
    have hj := j.2
    simp only [List.length_map] at hj
    have e : (L.map (· - c)).get j = L[j.val] - c := by
      rw [List.get_eq_getElem, getElem_map_sub]
    rw [e]
    exact (hent j hj hj).2.2
  · exact ⟨(hent j hj hj).1, (hent j hj hj).2.1⟩

/-- **Translating a list of vectors on renamed registers.** -/
theorem exec_rename {r w : ℕ} (g : Fin 102 → Fin r) (hg : g.Injective) (hw : 2 ≤ w)
    (x : Data r) {n : ℕ} {L : List (Algorithm.Vec n)} {c : Algorithm.Vec n} {f β ℓ : ℕ}
    (hbeta : x.regs (g beta) = radix w) (hhalf : x.regs (g half) = w / 2)
    (hf : x.regs (g frontier) = f)
    (hpv : VecListAt w x.mem (x.regs (g pv)) L.get f) (hpc : VecAt w x.mem (x.regs (g pc)) c f)
    (hLb : ∀ v ∈ L, ∀ i, ratBits (v i) ≤ β) (hLd : ∀ v ∈ L, ∀ i, ratDigits w (v i) ≤ ℓ)
    (hcb : ∀ i, ratBits (c i) ≤ β) (hcd : ∀ i, ratDigits w (c i) ≤ ℓ)
    (hfit : Fits w (f + alloc n L.length β ℓ)) :
    ∃ y, ExecWithin w (program.rename g) x y (time n L.length β ℓ) ∧
      y.regs (g res) = f ∧ VecListAt w y.mem f (L.map (· - c)).get (y.regs (g frontier)) ∧
      (∀ j < L.length, f + L.length + 2 ≤ y.mem (f + 2 + j) ∧
        VecAbove y.mem (y.mem (f + 2 + j)) n) ∧
      y.regs (g frontier) ≤ f + alloc n L.length β ℓ ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs (g beta) = radix w ∧ y.regs (g half) = w / 2 ∧ y.regs (g pv) = x.regs (g pv) ∧
      y.regs (g pc) = x.regs (g pc) ∧ ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hbeta hhalf hf hpv hpc hLb hLd hcb hcd hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, hframe⟩

end MapSubW

/-! ### The center of a list of points (Lemma 4) -/

/-- For a nonempty list, `centerF G F = projAwayF G (F.map (· - F[0])) F[0]`. -/
theorem centerF_eq_projAwayF {n : ℕ} (G : Matrix (Fin n) (Fin n) ℚ) (F : List (Algorithm.Vec n))
    (hF : 0 < F.length) :
    Algorithm.centerF G F = Algorithm.projAwayF G (F.map (· - F[0])) F[0] := by
  cases F with
  | nil => simp at hF
  | cons x₀ F' => rfl

/-- The entries of a translate `L.map (· - c)` have at most `4 β` bits and `4 ℓ + 1` digits. -/
theorem sizes_map_sub {w : ℕ} (hw : 2 ≤ w) {n : ℕ} {L : List (Algorithm.Vec n)}
    {c : Algorithm.Vec n} {β ℓ : ℕ}
    (hLb : ∀ v ∈ L, ∀ i, ratBits (v i) ≤ β) (hLd : ∀ v ∈ L, ∀ i, ratDigits w (v i) ≤ ℓ)
    (hcb : ∀ i, ratBits (c i) ≤ β) (hcd : ∀ i, ratDigits w (c i) ≤ ℓ) :
    (∀ v ∈ L.map (· - c), ∀ i, ratBits (v i) ≤ 4 * β) ∧
      (∀ v ∈ L.map (· - c), ∀ i, ratDigits w (v i) ≤ 4 * ℓ + 1) := by
  constructor
  · intro v hv i
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hv
    have h := (sizes_rat_sub hw (u i) (c i)).1
    have := hLb u hu i
    have := hcb i
    show ratBits (u i - c i) ≤ 4 * β
    omega
  · intro v hv i
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hv
    have h := (sizes_rat_sub hw (u i) (c i)).2
    have := hLd u hu i
    have := hcd i
    show ratDigits w (u i - c i) ≤ 4 * ℓ + 1
    omega

/-- The bound on the bits of the entries of the center. -/
def centerBits (n k β : ℕ) : ℕ := 2 * (4 * β + Proj.projBits n k (4 * β))

/-- The bound on the digits of the entries of the center. -/
def centerDigits (n k β ℓ : ℕ) : ℕ :=
  2 * (4 * ℓ + 1 + Proj.projDigits n k (4 * β) (4 * ℓ + 1)) + 1

/-- **Sizes of the center.** The entries of `centerF G F` have at most `centerBits n k β` bits and
`centerDigits n k β ℓ` digits, for `k = F.length`. -/
theorem sizes_centerF {w : ℕ} (hw : 2 ≤ w) {n : ℕ} {G : Matrix (Fin n) (Fin n) ℚ}
    {F : List (Algorithm.Vec n)} {β ℓ : ℕ}
    (hGb : ∀ i j, ratBits (G i j) ≤ β) (hGd : ∀ i j, ratDigits w (G i j) ≤ ℓ)
    (hFb : ∀ v ∈ F, ∀ i, ratBits (v i) ≤ β) (hFd : ∀ v ∈ F, ∀ i, ratDigits w (v i) ≤ ℓ)
    (i : Fin n) :
    ratBits (Algorithm.centerF G F i) ≤ centerBits n F.length β ∧
      ratDigits w (Algorithm.centerF G F i) ≤ centerDigits n F.length β ℓ := by
  have hpb : ∀ k b, 3 ≤ Proj.projBits n k b := fun k b => by unfold Proj.projBits; omega
  rcases Nat.eq_zero_or_pos F.length with h0 | h0
  · have hF : F = [] := List.length_eq_zero_iff.1 h0
    subst hF
    obtain ⟨h₁, h₂⟩ := Proj.sizes_zero (w := w) hw
    have e : Algorithm.centerF G ([] : List (Algorithm.Vec n)) i = 0 := rfl
    rw [e]
    have := hpb ([] : List (Algorithm.Vec n)).length (4 * β)
    unfold centerBits centerDigits
    constructor <;> omega
  · rw [centerF_eq_projAwayF G F h0]
    have hF0 : F[0] ∈ F := List.getElem_mem h0
    obtain ⟨hDb, hDd⟩ := sizes_map_sub hw hFb hFd (hFb _ hF0) (hFd _ hF0)
    have hP := Proj.sizes_projF hw (G := G) (V := F.map (· - F[0])) (u := F[0]) (β := 4 * β)
      (ℓ := 4 * ℓ + 1) (fun i j => (hGb i j).trans (by omega))
      (fun i j => (hGd i j).trans (by omega)) hDb hDd
      (fun i => (hFb _ hF0 i).trans (by omega)) (fun i => (hFd _ hF0 i).trans (by omega)) i
    rw [List.length_map] at hP
    have hS := sizes_rat_sub hw (F[0] i) (Algorithm.projF G (F.map (· - F[0])) F[0] i)
    have hb := hFb _ hF0 i
    have hd := hFd _ hF0 i
    show ratBits (F[0] i - Algorithm.projF G (F.map (· - F[0])) F[0] i) ≤ _ ∧
      ratDigits w (F[0] i - Algorithm.projF G (F.map (· - F[0])) F[0] i) ≤ _
    unfold centerBits centerDigits
    constructor <;> omega

namespace CenterW

/-- The source of `ArrayCopy` (bank register `ArrayCopy.src`). -/
abbrev cSrc : Fin 169 := 0
/-- The destination of `ArrayCopy` (bank register `ArrayCopy.dst`). -/
abbrev cDst : Fin 169 := 1
/-- The length of `ArrayCopy` (bank register `ArrayCopy.len`). -/
abbrev cLen : Fin 169 := 2
/-- The length of `ZeroVecW` (bank register `ZeroVecW.len`). -/
abbrev zLen : Fin 169 := 0
/-- The frontier of `ZeroVecW` (bank register `ZeroVecW.frontier`). -/
abbrev zFrontier : Fin 169 := 1
/-- The result of `ZeroVecW` (bank register `ZeroVecW.res`). -/
abbrev zRes : Fin 169 := 2
/-- The point list of `MapSubW` (bank register `MapSubW.pv`). -/
abbrev mPv : Fin 169 := 89
/-- The vector subtracted of `MapSubW` (bank register `MapSubW.pc`). -/
abbrev mPc : Fin 169 := 90
/-- The radix of `MapSubW` (bank register `MapSubW.beta`). -/
abbrev mBeta : Fin 169 := 91
/-- The half width of `MapSubW` (bank register `MapSubW.half`). -/
abbrev mHalf : Fin 169 := 92
/-- The frontier of `MapSubW` (bank register `MapSubW.frontier`). -/
abbrev mFrontier : Fin 169 := 93
/-- The result of `MapSubW` (bank register `MapSubW.res`). -/
abbrev mRes : Fin 169 := 94
/-- The Gram matrix of `ProjAwayW` (bank register `ProjAwayW.pg`). -/
abbrev aPg : Fin 169 := 143
/-- The point list of `ProjAwayW` (bank register `ProjAwayW.pv`). -/
abbrev aPv : Fin 169 := 144
/-- The left vector of `ProjAwayW` (bank register `ProjAwayW.px`). -/
abbrev aPx : Fin 169 := 145
/-- The radix of `ProjAwayW` (bank register `ProjAwayW.beta`). -/
abbrev aBeta : Fin 169 := 146
/-- The half width of `ProjAwayW` (bank register `ProjAwayW.half`). -/
abbrev aHalf : Fin 169 := 147
/-- The frontier of `ProjAwayW` (bank register `ProjAwayW.frontier`). -/
abbrev aFrontier : Fin 169 := 148
/-- The result of `ProjAwayW` (bank register `ProjAwayW.res`). -/
abbrev aRes : Fin 169 := 149
/-- Address of the Gram matrix `G` (preserved). -/
abbrev pg : Fin 169 := 155
/-- Address of the point list `X` (preserved). -/
abbrev pv : Fin 169 := 156
/-- The radix (preserved). -/
abbrev beta : Fin 169 := 157
/-- The half width `w / 2` (preserved). -/
abbrev half : Fin 169 := 158
/-- The frontier. -/
abbrev frontier : Fin 169 := 159
/-- The result: the address of the output, the initial frontier. -/
abbrev res : Fin 169 := 160
/-- Constant one. -/
abbrev one : Fin 169 := 161
/-- Constant two. -/
abbrev two : Fin 169 := 162
/-- Constant zero. -/
abbrev zero : Fin 169 := 163
/-- The dimension `n`. -/
abbrev dim : Fin 169 := 164
/-- The pointer to the first point `F[0]`. -/
abbrev x0 : Fin 169 := 165
/-- The address of the differences `F.map (· - x₀)`. -/
abbrev td : Fin 169 := 166
/-- The address of the projection away. -/
abbrev tp : Fin 169 := 167
/-- Scratch. -/
abbrev t : Fin 169 := 168

/-- **The center** `o_F` (Lemma 4): the zero vector for the empty list (`ZeroVecW`); otherwise
the reserved result cells, the differences `F.map (· - x₀)` (`MapSubW`), the projection away
`projAwayF` (`ProjAwayW`), and its pointers copied into the reserved cells (`ArrayCopy`). -/
def program : Code .standard 169 := ram[
  one ← #1; two ← #2; zero ← #0; t ← *pv;
  if t = zero then [
    t ← pv + one; t ← *t; zLen ← t; zFrontier ← frontier;
    ⟪ZeroVecW.program.rename (natBank (by norm_num))⟫;
    res ← zRes; frontier ← zFrontier ]
  else [
    t ← pv + one; dim ← *t; res ← frontier; *res ← dim; t ← dim + one; frontier ← frontier + t;
    t ← pv + two; x0 ← *t;
    mPv ← pv; mPc ← x0; mBeta ← beta; mHalf ← half; mFrontier ← frontier;
    ⟪MapSubW.program.rename (natBank (by norm_num))⟫;
    td ← mRes; frontier ← mFrontier;
    aPg ← pg; aPv ← td; aPx ← x0; aBeta ← beta; aHalf ← half; aFrontier ← frontier;
    ⟪ProjAwayW.program.rename (natBank (by norm_num))⟫;
    tp ← aRes; frontier ← aFrontier;
    cSrc ← tp + one; cDst ← res + one; cLen ← dim;
    ⟪ArrayCopy.program.rename (natBank (by norm_num))⟫ ] ]

/-- The instruction bound. -/
def time (n k β ℓ : ℕ) : ℕ :=
  ZeroVecW.time n + MapSubW.time n k β ℓ + ProjAwayW.time n k (4 * β) (4 * ℓ + 1) + 7 * n + 50

/-- The cells allocated at the frontier. -/
def alloc (n k β ℓ : ℕ) : ℕ :=
  ZeroVecW.alloc n + n + 1 + MapSubW.alloc n k β ℓ + ProjAwayW.alloc n k (4 * β) (4 * ℓ + 1)

/-- **Centering (Lemma 4).** The program writes `centerF G F` at `f` (`VecAt`). -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 169) {n : ℕ} {G : Matrix (Fin n) (Fin n) ℚ}
    {F : List (Algorithm.Vec n)} {f β ℓ : ℕ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hpg : MatAt w x.mem (x.regs pg) G f) (hpv : VecListAt w x.mem (x.regs pv) F.get f)
    (hGb : ∀ i j, ratBits (G i j) ≤ β) (hGd : ∀ i j, ratDigits w (G i j) ≤ ℓ)
    (hFb : ∀ v ∈ F, ∀ i, ratBits (v i) ≤ β) (hFd : ∀ v ∈ F, ∀ i, ratDigits w (v i) ≤ ℓ)
    (hfit : Fits w (f + alloc n F.length β ℓ)) :
    ∃ y, ExecWithin w program x y (time n F.length β ℓ) ∧
      y.regs res = f ∧ VecAt w y.mem f (Algorithm.centerF G F) (y.regs frontier) ∧
      y.regs frontier ≤ f + alloc n F.length β ℓ ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs beta = radix w ∧ y.regs half = w / 2 ∧ y.regs pg = x.regs pg ∧
      y.regs pv = x.regs pv := by
  obtain ⟨pG, hpG⟩ : ∃ p, x.regs pg = p := ⟨_, rfl⟩
  obtain ⟨pV, hpV⟩ : ∃ p, x.regs pv = p := ⟨_, rfl⟩
  rw [hpG] at hpg ⊢
  rw [hpV] at hpv ⊢
  have hpv' := hpv
  obtain ⟨hpvf, hk, hn, -⟩ := hpv'
  have hal : alloc n F.length β ℓ = ZeroVecW.alloc n + n + 1 + MapSubW.alloc n F.length β ℓ +
      ProjAwayW.alloc n F.length (4 * β) (4 * ℓ + 1) := rfl
  have hT : time n F.length β ℓ = ZeroVecW.time n + MapSubW.time n F.length β ℓ +
      ProjAwayW.time n F.length (4 * β) (4 * ℓ + 1) + 7 * n + 50 := rfl
  have h1 : Fits w 1 := fits_one (by omega)
  have h2 : Fits w 2 := (fits_self w).of_le hw
  have hp1 : Fits w (pV + 1) := hfit.of_le (by omega)
  have hp2 : Fits w (pV + 2) := hfit.of_le (by omega)
  unfold program
  by_cases hF0 : F.length = 0
  · -- the empty list: the zero vector
    have hFe : F = [] := List.length_eq_zero_iff.1 hF0
    have hk0 : x.mem pV = 0 := by rw [hk, hF0]
    wram_exec [hpV, hk0, hn, hf]
    refine WP.name fun x₁ hx₁ => ?_
    have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
    wram_call (ZeroVecW.exec hw (x₁.comap (natBank (k := 10) (n := 169) (by norm_num)))
      (k := n) (f := f) (by show x₁.regs zLen = n; subst hx₁; wram_simp)
      (by show x₁.regs zFrontier = f; subst hx₁; wram_simp) (hfit.of_le (by omega)))
      renamed (natBank_injective _) with y₁ ⟨⟨hres₁, hV₁, hfr₁, hmem₁, -⟩, hout₁⟩
    have hres₁' : y₁.regs zRes = f := hres₁
    have hfr₁' : y₁.regs zFrontier = f + ZeroVecW.alloc n := hfr₁
    have k₁ : ∀ q : Fin 169, 155 ≤ q.val → y₁.regs q = x₁.regs q :=
      fun q hq => hout₁ q (natBank_ne _ (by omega))
    wram_exec [hres₁', hfr₁']
    have hc : Algorithm.centerF G F = fun _ => (0 : ℚ) := by rw [hFe]; rfl
    refine ⟨by wram_simp, ?_, by wram_simp; omega, fun a ha => ?_, ?_, ?_, ?_, ?_⟩
    · wram_simp
      rw [hc, ← hfr₁']
      exact hV₁
    · wram_simp
      rw [hmem₁ a ha, em₁]
    · wram_simp; rw [k₁ beta (by decide)]; subst hx₁; wram_simp [hbeta]
    · wram_simp; rw [k₁ half (by decide)]; subst hx₁; wram_simp [hhalf]
    · wram_simp; rw [k₁ pg (by decide)]; subst hx₁; wram_simp [hpG]
    · wram_simp; rw [k₁ pv (by decide)]; subst hx₁; wram_simp [hpV]
  · -- a nonempty list: `x₀ - projF G (F.map (· - x₀)) x₀ = projAwayF G (F.map (· - x₀)) x₀`
    have hFpos : 0 < F.length := Nat.pos_of_ne_zero hF0
    have hF0' : F[0] ∈ F := List.getElem_mem hFpos
    have hcen := centerF_eq_projAwayF G F hFpos
    have hX0 : VecAt w x.mem (x.mem (pV + 2)) F[0] f := hpv.2.2.2 ⟨0, hFpos⟩
    have hX0l : x.mem (pV + 2) < f := hX0.1.trans_le' (Nat.le_add_right _ _) |>.trans_le le_rfl
    obtain ⟨hDb, hDd⟩ := sizes_map_sub hw hFb hFd (hFb _ hF0') (hFd _ hF0')
    have hn1 : Fits w (n + 1) := hfit.of_le (by omega)
    have hfn : Fits w (f + (n + 1)) := hfit.of_le (by omega)
    have hknz : x.mem pV ≠ 0 := by rw [hk]; exact hF0
    wram_exec [hk, hknz, hn, hf, hpG, hpV, hbeta, hhalf]
    refine WP.name fun x₁ hx₁ => ?_
    -- 1. the differences `F.map (· - x₀)` at `f + (n + 1)`
    have hM₁ : ∀ a < f, x₁.mem a = x.mem a := fun a ha => by subst hx₁; wram_simp
    have hM₁f : x₁.mem f = n := by subst hx₁; wram_simp
    have ex0 : x₁.regs x0 = x.mem (pV + 2) := by subst hx₁; wram_simp
    wram_call (MapSubW.exec hw (x₁.comap (natBank (k := 102) (n := 169) (by norm_num)))
      (L := F) (c := F[0]) (f := f + (n + 1)) (β := β) (ℓ := ℓ)
      (by show x₁.regs mBeta = radix w; subst hx₁; wram_simp)
      (by show x₁.regs mHalf = w / 2; subst hx₁; wram_simp)
      (by show x₁.regs mFrontier = f + (n + 1); subst hx₁; wram_simp)
      (by show VecListAt w x₁.mem (x₁.regs mPv) F.get (f + (n + 1))
          rw [show x₁.regs mPv = pV by subst hx₁; wram_simp]
          exact Proj.vecListAt_mono (hpv.mono_mem hM₁) (by omega))
      (by show VecAt w x₁.mem (x₁.regs mPc) F[0] (f + (n + 1))
          rw [show x₁.regs mPc = x.mem (pV + 2) by subst hx₁; wram_simp]
          exact vecAt_mono (hX0.mono_mem hM₁) (by omega))
      hFb hFd (hFb _ hF0') (hFd _ hF0') (hfit.of_le (by omega)))
      renamed (natBank_injective _) with y₁ ⟨⟨hres₁, hD₁, -, hhi₁, hmem₁, -, -, -, -⟩, hout₁⟩
    have hres₁' : y₁.regs mRes = f + (n + 1) := hres₁
    obtain ⟨F₁, hF₁⟩ : ∃ F', y₁.regs mFrontier = F' := ⟨_, rfl⟩
    have hD₁' : VecListAt w y₁.mem (f + (n + 1)) (F.map (· - F[0])).get F₁ := hF₁ ▸ hD₁
    have hhi₁' : F₁ ≤ f + (n + 1) + MapSubW.alloc n F.length β ℓ := hF₁ ▸ hhi₁
    have hlo₁ : f + (n + 1) + 1 + (F.map (· - F[0])).length < F₁ := hD₁'.1
    have hM₂ : ∀ a < f, y₁.mem a = x.mem a := fun a ha => by
      rw [hmem₁ a (by omega), hM₁ a ha]
    have hM₂f : y₁.mem f = n := by rw [hmem₁ f (by omega), hM₁f]
    have g₁ : ∀ q : Fin 169, 155 ≤ q.val → y₁.regs q = x₁.regs q :=
      fun q hq => hout₁ q (natBank_ne _ (by omega))
    have k₁ : y₁.regs pg = pG ∧ y₁.regs pv = pV ∧ y₁.regs beta = radix w ∧
        y₁.regs half = w / 2 ∧ y₁.regs res = f ∧ y₁.regs one = 1 ∧ y₁.regs dim = n ∧
        y₁.regs x0 = x.mem (pV + 2) := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [g₁ _ (by decide)] <;> subst hx₁ <;>
        wram_simp [hpG, hpV, hbeta, hhalf]
    obtain ⟨k₁g, k₁v, k₁b, k₁h, k₁r, k₁o, k₁d, k₁x⟩ := k₁
    -- 2. the projection away, `projAwayF G (F.map (· - x₀)) x₀`, at `F₁`
    wram_exec [hres₁', hF₁, k₁g, k₁x, k₁b, k₁h]
    refine WP.name fun x₂ hx₂ => ?_
    have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
    wram_call (ProjAwayW.exec hw (x₂.comap (natBank (k := 155) (n := 169) (by norm_num)))
      (G := G) (V := F.map (· - F[0])) (u := F[0]) (f := F₁) (β := 4 * β) (ℓ := 4 * ℓ + 1)
      (by show x₂.regs aBeta = radix w; subst hx₂; wram_simp)
      (by show x₂.regs aHalf = w / 2; subst hx₂; wram_simp)
      (by show x₂.regs aFrontier = F₁; subst hx₂; wram_simp)
      (by show MatAt w x₂.mem (x₂.regs aPg) G F₁
          rw [em₂, show x₂.regs aPg = pG by subst hx₂; wram_simp]
          exact matAt_mono (hpg.mono_mem hM₂) (by omega))
      (by show VecListAt w x₂.mem (x₂.regs aPv) (F.map (· - F[0])).get F₁
          rw [em₂, show x₂.regs aPv = f + (n + 1) by subst hx₂; wram_simp]
          exact hD₁')
      (by show VecAt w x₂.mem (x₂.regs aPx) F[0] F₁
          rw [em₂, show x₂.regs aPx = x.mem (pV + 2) by subst hx₂; wram_simp]
          exact vecAt_mono (hX0.mono_mem hM₂) (by omega))
      (fun i j => (hGb i j).trans (by omega)) (fun i j => (hGd i j).trans (by omega)) hDb hDd
      (fun i => (hFb _ hF0' i).trans (by omega)) (fun i => (hFd _ hF0' i).trans (by omega))
      (by rw [List.length_map]; exact hfit.of_le (by omega)))
      renamed (natBank_injective _) with y₂ ⟨⟨hres₂, hP₂, hab₂, hhi₂, hmem₂, -, -, -, -, -⟩, hout₂⟩
    rw [List.length_map] at hhi₂
    have hres₂' : y₂.regs aRes = F₁ := hres₂
    obtain ⟨F₂, hF₂⟩ : ∃ F', y₂.regs aFrontier = F' := ⟨_, rfl⟩
    have hP₂' : VecAt w y₂.mem F₁ (Algorithm.projAwayF G (F.map (· - F[0])) F[0]) F₂ :=
      hF₂ ▸ hP₂
    have hhi₂' : F₂ ≤ F₁ + ProjAwayW.alloc n F.length (4 * β) (4 * ℓ + 1) := hF₂ ▸ hhi₂
    have hlo₂ : F₁ + n < F₂ := hP₂'.1
    have hm₂ : ∀ a < F₁, y₂.mem a = y₁.mem a := fun a ha => by rw [hmem₂ a ha, em₂]
    have hM₃ : ∀ a < f, y₂.mem a = x.mem a := fun a ha => by rw [hm₂ a (by omega), hM₂ a ha]
    have hM₃f : y₂.mem f = n := by rw [hm₂ f (by omega), hM₂f]
    have g₂ : ∀ q : Fin 169, 155 ≤ q.val → y₂.regs q = x₂.regs q :=
      fun q hq => hout₂ q (natBank_ne _ (by omega))
    have k₂ : y₂.regs pg = pG ∧ y₂.regs pv = pV ∧ y₂.regs beta = radix w ∧
        y₂.regs half = w / 2 ∧ y₂.regs res = f ∧ y₂.regs one = 1 ∧ y₂.regs dim = n := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [g₂ _ (by decide)] <;> subst hx₂ <;>
        wram_simp [k₁g, k₁v, k₁b, k₁h, k₁r, k₁o, k₁d]
    obtain ⟨k₂g, k₂v, k₂b, k₂h, k₂r, k₂o, k₂d⟩ := k₂
    -- 3. the pointers of the result, copied into the cells `f + 1 + i`
    have hfc₁ : Fits w (F₁ + 1) := hfit.of_le (by omega)
    have hfc₂ : Fits w (f + 1) := hfit.of_le (by omega)
    wram_exec [hres₂', hF₂, k₂o, k₂r, k₂d]
    refine WP.name fun x₃ hx₃ => ?_
    have em₃ : x₃.mem = y₂.mem := by subst hx₃; rfl
    wram_call (Proj.copy_exec (r := 169) (w := w) (by norm_num) x₃ (s := F₁ + 1) (d := f + 1)
      (k := n) (by show x₃.regs cSrc = F₁ + 1; subst hx₃; wram_simp)
      (by show x₃.regs cDst = f + 1; subst hx₃; wram_simp)
      (by show x₃.regs cLen = n; subst hx₃; wram_simp)
      h1 (hfit.of_le (by omega)) (hfit.of_le (by omega)) (by omega)) with y₃ ⟨hm₃, hr₃⟩
    have hfin := Proj.vecAt_of_copy (m := x₃.mem) (f := f) (s := F₁) (k := n) (F := F₂)
      (by rw [em₃]; exact hP₂') (by omega) (by rw [em₃]; exact hM₃f)
      (fun i => by
        rw [em₃]
        exact ⟨by have := (hab₂ i).1; omega, (hab₂ i).2.1, (hab₂ i).2.2⟩)
    rw [← hm₃] at hfin
    have k₃ : ∀ q : Fin 169, 155 ≤ q.val → q ≠ frontier → q ≠ tp → y₃.regs q = y₂.regs q := by
      intro q hq h₁ h₂
      rw [hr₃ q (by omega)]
      have n₁ : q ≠ cSrc := fin_ne_of_lt hq (by decide)
      have n₂ : q ≠ cDst := fin_ne_of_lt hq (by decide)
      have n₃ : q ≠ cLen := fin_ne_of_lt hq (by decide)
      subst hx₃; wram_simp
    have hfr₃ : y₃.regs frontier = F₂ := by
      rw [hr₃ frontier (by decide)]; subst hx₃; wram_simp
    have hPT : ProjAwayW.time n (F.map (· - F[0])).length (4 * β) (4 * ℓ + 1) =
        ProjAwayW.time n F.length (4 * β) (4 * ℓ + 1) := by rw [List.length_map]
    refine ⟨by omega, by rw [k₃ res (by decide) (by decide) (by decide), k₂r], ?_, ?_,
      fun a ha => ?_, ?_, ?_, ?_, ?_⟩
    · rw [hfr₃, hcen]; exact hfin.1
    · rw [hfr₃]; omega
    · rw [hm₃, ArrayCopy.copyPrefix_outside (by omega), em₃, hM₃ a ha]
    · rw [k₃ beta (by decide) (by decide) (by decide), k₂b]
    · rw [k₃ half (by decide) (by decide) (by decide), k₂h]
    · rw [k₃ pg (by decide) (by decide) (by decide), k₂g]
    · rw [k₃ pv (by decide) (by decide) (by decide), k₂v]

/-- **Centering on renamed registers.** -/
theorem exec_rename {r w : ℕ} (g : Fin 169 → Fin r) (hg : g.Injective) (hw : 2 ≤ w)
    (x : Data r) {n : ℕ} {G : Matrix (Fin n) (Fin n) ℚ} {F : List (Algorithm.Vec n)} {f β ℓ : ℕ}
    (hbeta : x.regs (g beta) = radix w) (hhalf : x.regs (g half) = w / 2)
    (hf : x.regs (g frontier) = f)
    (hpg : MatAt w x.mem (x.regs (g pg)) G f) (hpv : VecListAt w x.mem (x.regs (g pv)) F.get f)
    (hGb : ∀ i j, ratBits (G i j) ≤ β) (hGd : ∀ i j, ratDigits w (G i j) ≤ ℓ)
    (hFb : ∀ v ∈ F, ∀ i, ratBits (v i) ≤ β) (hFd : ∀ v ∈ F, ∀ i, ratDigits w (v i) ≤ ℓ)
    (hfit : Fits w (f + alloc n F.length β ℓ)) :
    ∃ y, ExecWithin w (program.rename g) x y (time n F.length β ℓ) ∧
      y.regs (g res) = f ∧ VecAt w y.mem f (Algorithm.centerF G F) (y.regs (g frontier)) ∧
      y.regs (g frontier) ≤ f + alloc n F.length β ℓ ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs (g beta) = radix w ∧ y.regs (g half) = w / 2 ∧ y.regs (g pg) = x.regs (g pg) ∧
      y.regs (g pv) = x.regs (g pv) ∧ ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hbeta hhalf hf hpg hpv hGb hGd hFb hFd hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, hframe⟩

end CenterW

/-! ### The squared radius of the centered list -/

/-- `β ≤ centerBits n k β`. -/
theorem le_centerBits (n k β : ℕ) : β ≤ centerBits n k β := by unfold centerBits; omega

/-- `ℓ ≤ centerDigits n k β ℓ`. -/
theorem le_centerDigits (n k β ℓ : ℕ) : ℓ ≤ centerDigits n k β ℓ := by
  unfold centerDigits; omega

namespace CenteredRho2W

/-- The first operand of `RatSub` (bank register `RatArith.pa`). -/
abbrev sPa : Fin 181 := 57
/-- The second operand of `RatSub` (bank register `RatArith.pb`). -/
abbrev sPb : Fin 181 := 58
/-- The radix of `RatSub` (bank register `RatArith.beta`). -/
abbrev sBeta : Fin 181 := 59
/-- The half width of `RatSub` (bank register `RatArith.half`). -/
abbrev sHalf : Fin 181 := 60
/-- The frontier of `RatSub` (bank register `RatArith.frontier`). -/
abbrev sFrontier : Fin 181 := 61
/-- The result of `RatSub` (bank register `RatArith.res`). -/
abbrev sRes : Fin 181 := 62
/-- The Gram matrix of `Form` (bank register `Form.pg`). -/
abbrev fPg : Fin 181 := 103
/-- The left vector of `Form` (bank register `Form.px`). -/
abbrev fPx : Fin 181 := 104
/-- The right vector of `Form` (bank register `Form.py`). -/
abbrev fPy : Fin 181 := 105
/-- The radix of `Form` (bank register `Form.beta`). -/
abbrev fBeta : Fin 181 := 106
/-- The half width of `Form` (bank register `Form.half`). -/
abbrev fHalf : Fin 181 := 107
/-- The frontier of `Form` (bank register `Form.frontier`). -/
abbrev fFrontier : Fin 181 := 108
/-- The result of `Form` (bank register `Form.res`). -/
abbrev fRes : Fin 181 := 109
/-- The Gram matrix of `CenterW` (bank register `CenterW.pg`). -/
abbrev cPg : Fin 181 := 155
/-- The point list of `CenterW` (bank register `CenterW.pv`). -/
abbrev cPv : Fin 181 := 156
/-- The radix of `CenterW` (bank register `CenterW.beta`). -/
abbrev cBeta : Fin 181 := 157
/-- The half width of `CenterW` (bank register `CenterW.half`). -/
abbrev cHalf : Fin 181 := 158
/-- The frontier of `CenterW` (bank register `CenterW.frontier`). -/
abbrev cFrontier : Fin 181 := 159
/-- The result of `CenterW` (bank register `CenterW.res`). -/
abbrev cRes : Fin 181 := 160
/-- Address of the Gram matrix `G` (preserved). -/
abbrev pg : Fin 181 := 169
/-- Address of the point list `X` (preserved). -/
abbrev pv : Fin 181 := 170
/-- Address of the squared radius `ρ²` (preserved). -/
abbrev pr : Fin 181 := 171
/-- The radix (preserved). -/
abbrev beta : Fin 181 := 172
/-- The half width `w / 2` (preserved). -/
abbrev half : Fin 181 := 173
/-- The frontier. -/
abbrev frontier : Fin 181 := 174
/-- The result: the address of the output, the initial frontier. -/
abbrev res : Fin 181 := 175
/-- Constant one. -/
abbrev one : Fin 181 := 176
/-- The address of the center. -/
abbrev tc : Fin 181 := 177
/-- The address of the form `o_Fᵀ G o_F`. -/
abbrev tq : Fin 181 := 178
/-- Scratch. -/
abbrev t : Fin 181 := 179
/-- Scratch. -/
abbrev s : Fin 181 := 180

/-- **The centered squared radius** `ρ² − o_Fᵀ G o_F`: the center (`CenterW`), the form
(`Form`), the difference (`RatSub`), and its pointer cells copied into the reserved cells. -/
def program : Code .standard 181 := ram[
  one ← #1; res ← frontier; t ← one + one; frontier ← frontier + t;
  cPg ← pg; cPv ← pv; cBeta ← beta; cHalf ← half; cFrontier ← frontier;
  ⟪CenterW.program.rename (natBank (by norm_num))⟫;
  tc ← cRes; frontier ← cFrontier;
  fPg ← pg; fPx ← tc; fPy ← tc; fBeta ← beta; fHalf ← half; fFrontier ← frontier;
  ⟪Form.program.rename (natBank (by norm_num))⟫;
  tq ← fRes; frontier ← fFrontier;
  sPa ← pr; sPb ← tq; sBeta ← beta; sHalf ← half; sFrontier ← frontier;
  ⟪RatSub.program.rename (natBank (by norm_num))⟫;
  t ← sRes; frontier ← sFrontier;
  s ← *t; *res ← s; t ← t + one; s ← *t; t ← res + one; *t ← s ]

/-- The instruction bound. -/
def time (n k β ℓ : ℕ) : ℕ :=
  CenterW.time n k β ℓ + Form.time n (centerBits n k β) (centerDigits n k β ℓ) +
    RatSub.time (β + Proj.formBits n (centerBits n k β))
      (ℓ + Proj.formDigits n (centerDigits n k β ℓ)) + 40

/-- The cells allocated at the frontier. -/
def alloc (n k β ℓ : ℕ) : ℕ :=
  2 + CenterW.alloc n k β ℓ + Form.alloc n (centerBits n k β) (centerDigits n k β ℓ) +
    RatSub.alloc (β + Proj.formBits n (centerBits n k β))
      (ℓ + Proj.formDigits n (centerDigits n k β ℓ))

/-- **Centered radius (§3).** The program writes `centeredRho2F G F rho2` at `f` (`RatAt`). -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 181) {n : ℕ} {G : Matrix (Fin n) (Fin n) ℚ}
    {F : List (Algorithm.Vec n)} {rho2 : ℚ} {f β ℓ : ℕ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hpg : MatAt w x.mem (x.regs pg) G f) (hpv : VecListAt w x.mem (x.regs pv) F.get f)
    (hpr : RatAt w x.mem (x.regs pr) rho2 f)
    (hGb : ∀ i j, ratBits (G i j) ≤ β) (hGd : ∀ i j, ratDigits w (G i j) ≤ ℓ)
    (hFb : ∀ v ∈ F, ∀ i, ratBits (v i) ≤ β) (hFd : ∀ v ∈ F, ∀ i, ratDigits w (v i) ≤ ℓ)
    (hrb : ratBits rho2 ≤ β) (hrd : ratDigits w rho2 ≤ ℓ)
    (hfit : Fits w (f + alloc n F.length β ℓ)) :
    ∃ y, ExecWithin w program x y (time n F.length β ℓ) ∧
      y.regs res = f ∧
      RatAt w y.mem f (Algorithm.centeredRho2F G F rho2) (y.regs frontier) ∧
      f + 2 ≤ y.mem f ∧ f + 2 ≤ y.mem (f + 1) ∧
      y.regs frontier ≤ f + alloc n F.length β ℓ ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs beta = radix w ∧ y.regs half = w / 2 ∧ y.regs pg = x.regs pg ∧
      y.regs pv = x.regs pv ∧ y.regs pr = x.regs pr := by
  obtain ⟨pG, hpG⟩ : ∃ p, x.regs pg = p := ⟨_, rfl⟩
  obtain ⟨pV, hpV⟩ : ∃ p, x.regs pv = p := ⟨_, rfl⟩
  obtain ⟨pR, hpR⟩ : ∃ p, x.regs pr = p := ⟨_, rfl⟩
  rw [hpG] at hpg ⊢
  rw [hpV] at hpv ⊢
  rw [hpR] at hpr ⊢
  have hcs := sizes_centerF hw hGb hGd hFb hFd
  have hGb' : ∀ i j, ratBits (G i j) ≤ centerBits n F.length β :=
    fun i j => (hGb i j).trans (le_centerBits _ _ _)
  have hGd' : ∀ i j, ratDigits w (G i j) ≤ centerDigits n F.length β ℓ :=
    fun i j => (hGd i j).trans (le_centerDigits _ _ _ _)
  obtain ⟨hqb, hqd⟩ := Proj.sizes_form hw hGb' hGd' (fun i => (hcs i).1) (fun i => (hcs i).2)
    (fun i => (hcs i).1) (fun i => (hcs i).2)
  have hsub := fun (h₁ : ratBits rho2 + ratBits (Algorithm.form G (Algorithm.centerF G F)
      (Algorithm.centerF G F)) ≤ β + Proj.formBits n (centerBits n F.length β))
    (h₂ : ratDigits w rho2 + ratDigits w (Algorithm.form G (Algorithm.centerF G F)
      (Algorithm.centerF G F)) ≤ ℓ + Proj.formDigits n (centerDigits n F.length β ℓ)) =>
    And.intro (VecSubW.ratSub_time_mono h₁ h₂) (VecSubW.ratSub_alloc_mono h₁ h₂)
  obtain ⟨htm, ham⟩ := hsub (by omega) (by omega)
  have hal : alloc n F.length β ℓ = 2 + CenterW.alloc n F.length β ℓ +
      Form.alloc n (centerBits n F.length β) (centerDigits n F.length β ℓ) +
      RatSub.alloc (β + Proj.formBits n (centerBits n F.length β))
        (ℓ + Proj.formDigits n (centerDigits n F.length β ℓ)) := rfl
  have hT : time n F.length β ℓ = CenterW.time n F.length β ℓ +
      Form.time n (centerBits n F.length β) (centerDigits n F.length β ℓ) +
      RatSub.time (β + Proj.formBits n (centerBits n F.length β))
        (ℓ + Proj.formDigits n (centerDigits n F.length β ℓ)) + 40 := rfl
  have h1 : Fits w 1 := fits_one (by omega)
  have h2 : Fits w 2 := (fits_self w).of_le hw
  have hf2 : Fits w (f + 2) := hfit.of_le (by omega)
  unfold program
  wram_exec [hf, hpG, hpV, hbeta, hhalf]
  refine WP.name fun x₁ hx₁ => ?_
  -- 1. the center at `f + 2`
  have hM₁ : ∀ a < f, x₁.mem a = x.mem a := fun a ha => by subst hx₁; wram_simp
  wram_call (CenterW.exec hw (x₁.comap (natBank (k := 169) (n := 181) (by norm_num)))
    (G := G) (F := F) (f := f + 2) (β := β) (ℓ := ℓ)
    (by show x₁.regs cBeta = radix w; subst hx₁; wram_simp)
    (by show x₁.regs cHalf = w / 2; subst hx₁; wram_simp)
    (by show x₁.regs cFrontier = f + 2; subst hx₁; wram_simp)
    (by show MatAt w x₁.mem (x₁.regs cPg) G (f + 2)
        rw [show x₁.regs cPg = pG by subst hx₁; wram_simp]
        exact matAt_mono (hpg.mono_mem hM₁) (by omega))
    (by show VecListAt w x₁.mem (x₁.regs cPv) F.get (f + 2)
        rw [show x₁.regs cPv = pV by subst hx₁; wram_simp]
        exact Proj.vecListAt_mono (hpv.mono_mem hM₁) (by omega))
    hGb hGd hFb hFd (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₁ ⟨⟨hres₁, hC₁, hhi₁, hmem₁, -, -, -, -⟩, hout₁⟩
  have hres₁' : y₁.regs cRes = f + 2 := hres₁
  obtain ⟨F₁, hF₁⟩ : ∃ F', y₁.regs cFrontier = F' := ⟨_, rfl⟩
  have hC₁' : VecAt w y₁.mem (f + 2) (Algorithm.centerF G F) F₁ := hF₁ ▸ hC₁
  have hhi₁' : F₁ ≤ f + 2 + CenterW.alloc n F.length β ℓ := hF₁ ▸ hhi₁
  have hlo₁ : f + 2 + n < F₁ := hC₁'.1
  have hM₂ : ∀ a < f, y₁.mem a = x.mem a := fun a ha => by rw [hmem₁ a (by omega), hM₁ a ha]
  have g₁ : ∀ q : Fin 181, 169 ≤ q.val → y₁.regs q = x₁.regs q :=
    fun q hq => hout₁ q (natBank_ne _ (by omega))
  have k₁ : y₁.regs pg = pG ∧ y₁.regs pv = pV ∧ y₁.regs pr = pR ∧ y₁.regs beta = radix w ∧
      y₁.regs half = w / 2 ∧ y₁.regs res = f ∧ y₁.regs one = 1 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [g₁ _ (by decide)] <;> subst hx₁ <;>
      wram_simp [hpG, hpV, hpR, hbeta, hhalf]
  obtain ⟨k₁g, k₁v, k₁r, k₁b, k₁h, k₁s, k₁o⟩ := k₁
  -- 2. the form `o_Fᵀ G o_F` at `F₁`
  wram_exec [hres₁', hF₁, k₁g, k₁b, k₁h]
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
  wram_call (Form.exec hw (x₂.comap (natBank (k := 113) (n := 181) (by norm_num)))
    (G := G) (u := Algorithm.centerF G F) (v := Algorithm.centerF G F) (f := F₁)
    (β := centerBits n F.length β) (ℓ := centerDigits n F.length β ℓ)
    (by show x₂.regs fBeta = radix w; subst hx₂; wram_simp)
    (by show x₂.regs fHalf = w / 2; subst hx₂; wram_simp)
    (by show x₂.regs fFrontier = F₁; subst hx₂; wram_simp)
    (by show MatAt w x₂.mem (x₂.regs fPg) G F₁
        rw [em₂, show x₂.regs fPg = pG by subst hx₂; wram_simp]
        exact matAt_mono (hpg.mono_mem hM₂) (by omega))
    (by show VecAt w x₂.mem (x₂.regs fPx) _ F₁
        rw [em₂, show x₂.regs fPx = f + 2 by subst hx₂; wram_simp]
        exact hC₁')
    (by show VecAt w x₂.mem (x₂.regs fPy) _ F₁
        rw [em₂, show x₂.regs fPy = f + 2 by subst hx₂; wram_simp]
        exact hC₁')
    hGb' hGd' (fun i => (hcs i).1) (fun i => (hcs i).2) (fun i => (hcs i).1)
    (fun i => (hcs i).2) (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₂
      ⟨⟨hres₂, hQ₂, -, -, hhi₂, hmem₂, -, -, -, -, -⟩, hout₂⟩
  have hres₂' : y₂.regs fRes = F₁ := hres₂
  obtain ⟨F₂, hF₂⟩ : ∃ F', y₂.regs fFrontier = F' := ⟨_, rfl⟩
  have hQ₂' : RatAt w y₂.mem F₁
      (Algorithm.form G (Algorithm.centerF G F) (Algorithm.centerF G F)) F₂ := hF₂ ▸ hQ₂
  have hhi₂' : F₂ ≤ F₁ + Form.alloc n (centerBits n F.length β) (centerDigits n F.length β ℓ) :=
    hF₂ ▸ hhi₂
  have hlo₂ : F₁ + 1 < F₂ := hQ₂'.1
  have hm₂ : ∀ a < F₁, y₂.mem a = y₁.mem a := fun a ha => by rw [hmem₂ a ha, em₂]
  have hM₃ : ∀ a < f, y₂.mem a = x.mem a := fun a ha => by rw [hm₂ a (by omega), hM₂ a ha]
  have g₂ : ∀ q : Fin 181, 169 ≤ q.val → y₂.regs q = x₂.regs q :=
    fun q hq => hout₂ q (natBank_ne _ (by omega))
  have k₂ : y₂.regs pg = pG ∧ y₂.regs pv = pV ∧ y₂.regs pr = pR ∧ y₂.regs beta = radix w ∧
      y₂.regs half = w / 2 ∧ y₂.regs res = f ∧ y₂.regs one = 1 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [g₂ _ (by decide)] <;> subst hx₂ <;>
      wram_simp [k₁g, k₁v, k₁r, k₁b, k₁h, k₁s, k₁o]
  obtain ⟨k₂g, k₂v, k₂r, k₂b, k₂h, k₂s, k₂o⟩ := k₂
  -- 3. the difference `ρ² - o_Fᵀ G o_F` at `F₂`
  wram_exec [hres₂', hF₂, k₂r, k₂b, k₂h]
  refine WP.name fun x₃ hx₃ => ?_
  have em₃ : x₃.mem = y₂.mem := by subst hx₃; rfl
  wram_call (RatSub.exec hw (x₃.comap (natBank (k := 77) (n := 181) (by norm_num)))
    (q₁ := rho2) (q₂ := Algorithm.form G (Algorithm.centerF G F) (Algorithm.centerF G F))
    (f := F₂)
    (by show x₃.regs sBeta = radix w; subst hx₃; wram_simp)
    (by show x₃.regs sHalf = w / 2; subst hx₃; wram_simp)
    (by show x₃.regs sFrontier = F₂; subst hx₃; wram_simp)
    (by show RatAt w x₃.mem (x₃.regs sPa) rho2 F₂
        rw [em₃, show x₃.regs sPa = pR by subst hx₃; wram_simp]
        exact (hpr.mono_mem hM₃).mono (by omega))
    (by show RatAt w x₃.mem (x₃.regs sPb) _ F₂
        rw [em₃, show x₃.regs sPb = F₁ by subst hx₃; wram_simp]
        exact hQ₂'.mono (by omega))
    (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₃ ⟨⟨hres₃, hR₃, hp₃, hq₃, hhi₃, hmem₃, -, -, -, -⟩, hout₃⟩
  have hres₃' : y₃.regs sRes = F₂ := hres₃
  obtain ⟨F₃, hF₃⟩ : ∃ F', y₃.regs sFrontier = F' := ⟨_, rfl⟩
  have hR₃' : RatAt w y₃.mem F₂ (rho2 -
      Algorithm.form G (Algorithm.centerF G F) (Algorithm.centerF G F)) F₃ := hF₃ ▸ hR₃
  have hhi₃' : F₃ ≤ F₂ + RatSub.alloc (ratBits rho2 + ratBits (Algorithm.form G
      (Algorithm.centerF G F) (Algorithm.centerF G F))) (ratDigits w rho2 + ratDigits w
      (Algorithm.form G (Algorithm.centerF G F) (Algorithm.centerF G F))) := hF₃ ▸ hhi₃
  have hlo₃ : F₂ + 1 < F₃ := hR₃'.1
  have hm₃ : ∀ a < F₂, y₃.mem a = y₂.mem a := fun a ha => by rw [hmem₃ a ha, em₃]
  have g₃ : ∀ q : Fin 181, 169 ≤ q.val → y₃.regs q = x₃.regs q :=
    fun q hq => hout₃ q (natBank_ne _ (by omega))
  have k₃ : y₃.regs pg = pG ∧ y₃.regs pv = pV ∧ y₃.regs pr = pR ∧ y₃.regs beta = radix w ∧
      y₃.regs half = w / 2 ∧ y₃.regs res = f ∧ y₃.regs one = 1 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [g₃ _ (by decide)] <;> subst hx₃ <;>
      wram_simp [k₂g, k₂v, k₂r, k₂b, k₂h, k₂s, k₂o]
  obtain ⟨k₃g, k₃v, k₃r, k₃b, k₃h, k₃s, k₃o⟩ := k₃
  have hF₂1 : Fits w (F₂ + 1) := hfit.of_le (by omega)
  have hf1 : Fits w (f + 1) := hfit.of_le (by omega)
  wram_exec [hres₃', hF₃, k₃o, k₃s]
  have hD0 := hR₃'.2.1
  have hD1 := hR₃'.2.2
  refine ⟨?_, ?_, ?_, ?_, ?_, fun a ha => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · wram_simp [k₃s]
  · wram_simp
    refine ⟨by omega, ?_, ?_⟩
    · rw [Function.update_of_ne (by omega), Function.update_self]
      exact (hD0.update_of_lt (by omega)).update_of_lt (by omega)
    · rw [Function.update_self]
      exact NatAt.update_of_lt (NatAt.update_of_lt hD1 (by omega)) (by omega)
  · wram_simp; omega
  · wram_simp; omega
  · wram_simp; omega
  · wram_simp
    rw [hm₃ a (by omega), hM₃ a ha]
  · wram_simp [k₃b]
  · wram_simp [k₃h]
  · wram_simp [k₃g]
  · wram_simp [k₃v]
  · wram_simp [k₃r]

/-- **Centered radius on renamed registers.** `CenteredRho2W.exec` for the program run on the
registers chosen by an injective `g`; the registers outside the image of `g` are unchanged. -/
theorem exec_rename {r w : ℕ} (g : Fin 181 → Fin r) (hg : g.Injective) (hw : 2 ≤ w)
    (x : Data r) {n : ℕ} {G : Matrix (Fin n) (Fin n) ℚ}
    {F : List (Algorithm.Vec n)} {rho2 : ℚ} {f β ℓ : ℕ}
    (hbeta : x.regs (g beta) = radix w) (hhalf : x.regs (g half) = w / 2)
    (hf : x.regs (g frontier) = f)
    (hpg : MatAt w x.mem (x.regs (g pg)) G f) (hpv : VecListAt w x.mem (x.regs (g pv)) F.get f)
    (hpr : RatAt w x.mem (x.regs (g pr)) rho2 f)
    (hGb : ∀ i j, ratBits (G i j) ≤ β) (hGd : ∀ i j, ratDigits w (G i j) ≤ ℓ)
    (hFb : ∀ v ∈ F, ∀ i, ratBits (v i) ≤ β) (hFd : ∀ v ∈ F, ∀ i, ratDigits w (v i) ≤ ℓ)
    (hrb : ratBits rho2 ≤ β) (hrd : ratDigits w rho2 ≤ ℓ)
    (hfit : Fits w (f + alloc n F.length β ℓ)) :
    ∃ y, ExecWithin w (program.rename g) x y (time n F.length β ℓ) ∧
      y.regs (g res) = f ∧
      RatAt w y.mem f (Algorithm.centeredRho2F G F rho2) (y.regs (g frontier)) ∧
      f + 2 ≤ y.mem f ∧ f + 2 ≤ y.mem (f + 1) ∧
      y.regs (g frontier) ≤ f + alloc n F.length β ℓ ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs (g beta) = radix w ∧ y.regs (g half) = w / 2 ∧ y.regs (g pg) = x.regs (g pg) ∧
      y.regs (g pv) = x.regs (g pv) ∧ y.regs (g pr) = x.regs (g pr) ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁⟩, hframe⟩ :=
    ExecWithin.rename_post hg
      (exec hw (x.comap g) hbeta hhalf hf hpg hpv hpr hGb hGd hFb hFd hrb hrd hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, hframe⟩

end CenteredRho2W

/-! ### The centered list -/

/-- **Moving a list of vectors down.** If the header and the pointer cells of a list of vectors at
`s` (each vector with its cells at or above itself, above the pointer cells) are copied to `f`,
below `s`, then the list is at `f`. -/
theorem vecListAt_of_copy {w : ℕ} {m : ℕ → ℕ} {f s k n F K : ℕ} {V : Fin k → Fin n → ℚ}
    (hV : VecListAt w m s V F) (hfs : f + k + 2 ≤ s) (hK : K = k + 2)
    (hab : ∀ j < k, s + k + 2 ≤ m (s + 2 + j) ∧ VecAbove m (m (s + 2 + j)) n) :
    VecListAt w (ArrayCopy.copyPrefix m s f K) f V F := by
  subst hK
  obtain ⟨hsF, hk, hn, hent⟩ := hV
  have hout : ∀ a, f + k + 2 ≤ a → ArrayCopy.copyPrefix m s f (k + 2) a = m a :=
    fun a ha => ArrayCopy.copyPrefix_outside (by omega)
  refine ⟨by omega, ?_, ?_, fun j => ?_⟩
  · have h : ArrayCopy.copyPrefix m s f (k + 2) f = m s := by
      simpa using ArrayCopy.copyPrefix_read (mem := m) (src := s) (dst := f) (k := k + 2)
        (j := 0) (by omega)
    rw [h, hk]
  · have h := ArrayCopy.copyPrefix_read (mem := m) (src := s) (dst := f) (k := k + 2) (j := 1)
      (by omega)
    rw [h, hn]
  · have hj := j.2
    have hr := ArrayCopy.copyPrefix_read (mem := m) (src := s) (dst := f) (k := k + 2)
      (j := 2 + j) (by omega)
    rw [show f + (2 + (j : ℕ)) = f + 2 + j by omega,
      show s + (2 + (j : ℕ)) = s + 2 + j by omega] at hr
    rw [hr]
    obtain ⟨h₁, h₂⟩ := hab j hj
    exact (vecAbove_frame h₂ (hent j) fun a ha _ => hout a (by omega)).2

namespace CenteredW

/-- The source of `ArrayCopy` (bank register `ArrayCopy.src`). -/
abbrev aSrc : Fin 181 := 0
/-- The destination of `ArrayCopy` (bank register `ArrayCopy.dst`). -/
abbrev aDst : Fin 181 := 1
/-- The length of `ArrayCopy` (bank register `ArrayCopy.len`). -/
abbrev aLen : Fin 181 := 2
/-- The point list of `MapSubW` (bank register `MapSubW.pv`). -/
abbrev mPv : Fin 181 := 89
/-- The vector subtracted of `MapSubW` (bank register `MapSubW.pc`). -/
abbrev mPc : Fin 181 := 90
/-- The radix of `MapSubW` (bank register `MapSubW.beta`). -/
abbrev mBeta : Fin 181 := 91
/-- The half width of `MapSubW` (bank register `MapSubW.half`). -/
abbrev mHalf : Fin 181 := 92
/-- The frontier of `MapSubW` (bank register `MapSubW.frontier`). -/
abbrev mFrontier : Fin 181 := 93
/-- The result of `MapSubW` (bank register `MapSubW.res`). -/
abbrev mRes : Fin 181 := 94
/-- The Gram matrix of `CenterW` (bank register `CenterW.pg`). -/
abbrev kPg : Fin 181 := 155
/-- The point list of `CenterW` (bank register `CenterW.pv`). -/
abbrev kPv : Fin 181 := 156
/-- The radix of `CenterW` (bank register `CenterW.beta`). -/
abbrev kBeta : Fin 181 := 157
/-- The half width of `CenterW` (bank register `CenterW.half`). -/
abbrev kHalf : Fin 181 := 158
/-- The frontier of `CenterW` (bank register `CenterW.frontier`). -/
abbrev kFrontier : Fin 181 := 159
/-- The result of `CenterW` (bank register `CenterW.res`). -/
abbrev kRes : Fin 181 := 160
/-- Address of the Gram matrix `G` (preserved). -/
abbrev pg : Fin 181 := 169
/-- Address of the point list `X` (preserved). -/
abbrev pv : Fin 181 := 170
/-- The radix (preserved). -/
abbrev beta : Fin 181 := 171
/-- The half width `w / 2` (preserved). -/
abbrev half : Fin 181 := 172
/-- The frontier. -/
abbrev frontier : Fin 181 := 173
/-- The result: the address of the output, the initial frontier. -/
abbrev res : Fin 181 := 174
/-- Constant one. -/
abbrev one : Fin 181 := 175
/-- Constant two. -/
abbrev two : Fin 181 := 176
/-- The number of points. -/
abbrev dim : Fin 181 := 177
/-- The address of the center. -/
abbrev tc : Fin 181 := 178
/-- The address of the translated list. -/
abbrev tl : Fin 181 := 179
/-- Scratch. -/
abbrev t : Fin 181 := 180

/-- **The centered list** `F − o_F`: the reserved header, the center (`CenterW`), the
translate (`MapSubW`), and its header and pointer cells copied into the reserved cells. -/
def program : Code .standard 181 := ram[
  one ← #1; two ← #2; dim ← *pv; res ← frontier; t ← dim + two; frontier ← frontier + t;
  kPg ← pg; kPv ← pv; kBeta ← beta; kHalf ← half; kFrontier ← frontier;
  ⟪CenterW.program.rename (natBank (by norm_num))⟫;
  tc ← kRes; frontier ← kFrontier;
  mPv ← pv; mPc ← tc; mBeta ← beta; mHalf ← half; mFrontier ← frontier;
  ⟪MapSubW.program.rename (natBank (by norm_num))⟫;
  tl ← mRes; frontier ← mFrontier;
  t ← dim + two; aSrc ← tl; aDst ← res; aLen ← t;
  ⟪ArrayCopy.program.rename (natBank (by norm_num))⟫ ]

/-- The instruction bound. -/
def time (n k β ℓ : ℕ) : ℕ :=
  CenterW.time n k β ℓ + MapSubW.time n k (centerBits n k β) (centerDigits n k β ℓ) +
    7 * k + 50

/-- The cells allocated at the frontier. -/
def alloc (n k β ℓ : ℕ) : ℕ :=
  k + 2 + CenterW.alloc n k β ℓ + MapSubW.alloc n k (centerBits n k β) (centerDigits n k β ℓ)

/-- **Centering (Lemma 4).** The program writes `centeredF G F` at `f` (`VecListAt`). -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 181) {n : ℕ} {G : Matrix (Fin n) (Fin n) ℚ}
    {F : List (Algorithm.Vec n)} {f β ℓ : ℕ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hpg : MatAt w x.mem (x.regs pg) G f) (hpv : VecListAt w x.mem (x.regs pv) F.get f)
    (hGb : ∀ i j, ratBits (G i j) ≤ β) (hGd : ∀ i j, ratDigits w (G i j) ≤ ℓ)
    (hFb : ∀ v ∈ F, ∀ i, ratBits (v i) ≤ β) (hFd : ∀ v ∈ F, ∀ i, ratDigits w (v i) ≤ ℓ)
    (hfit : Fits w (f + alloc n F.length β ℓ)) :
    ∃ y, ExecWithin w program x y (time n F.length β ℓ) ∧
      y.regs res = f ∧
      VecListAt w y.mem f (Algorithm.centeredF G F).get (y.regs frontier) ∧
      y.regs frontier ≤ f + alloc n F.length β ℓ ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs beta = radix w ∧ y.regs half = w / 2 ∧ y.regs pg = x.regs pg ∧
      y.regs pv = x.regs pv := by
  obtain ⟨pG, hpG⟩ : ∃ p, x.regs pg = p := ⟨_, rfl⟩
  obtain ⟨pV, hpV⟩ : ∃ p, x.regs pv = p := ⟨_, rfl⟩
  rw [hpG] at hpg ⊢
  rw [hpV] at hpv ⊢
  have hpv' := hpv
  obtain ⟨hpvf, hk, hn, -⟩ := hpv'
  have hcs := sizes_centerF hw hGb hGd hFb hFd
  have hal : alloc n F.length β ℓ = F.length + 2 + CenterW.alloc n F.length β ℓ +
      MapSubW.alloc n F.length (centerBits n F.length β) (centerDigits n F.length β ℓ) := rfl
  have hT : time n F.length β ℓ = CenterW.time n F.length β ℓ +
      MapSubW.time n F.length (centerBits n F.length β) (centerDigits n F.length β ℓ) +
      7 * F.length + 50 := rfl
  have h1 : Fits w 1 := fits_one (by omega)
  have h2 : Fits w 2 := (fits_self w).of_le hw
  have hk2 : Fits w (F.length + 2) := hfit.of_le (by omega)
  have hfk : Fits w (f + (F.length + 2)) := hfit.of_le (by omega)
  unfold program
  wram_exec [hpV, hk, hf, hpG, hbeta, hhalf]
  refine WP.name fun x₁ hx₁ => ?_
  -- 1. the center at `f + (k + 2)`
  have hM₁ : ∀ a < f, x₁.mem a = x.mem a := fun a ha => by subst hx₁; wram_simp
  wram_call (CenterW.exec hw (x₁.comap (natBank (k := 169) (n := 181) (by norm_num)))
    (G := G) (F := F) (f := f + (F.length + 2)) (β := β) (ℓ := ℓ)
    (by show x₁.regs kBeta = radix w; subst hx₁; wram_simp)
    (by show x₁.regs kHalf = w / 2; subst hx₁; wram_simp)
    (by show x₁.regs kFrontier = f + (F.length + 2); subst hx₁; wram_simp)
    (by show MatAt w x₁.mem (x₁.regs kPg) G (f + (F.length + 2))
        rw [show x₁.regs kPg = pG by subst hx₁; wram_simp]
        exact matAt_mono (hpg.mono_mem hM₁) (by omega))
    (by show VecListAt w x₁.mem (x₁.regs kPv) F.get (f + (F.length + 2))
        rw [show x₁.regs kPv = pV by subst hx₁; wram_simp]
        exact Proj.vecListAt_mono (hpv.mono_mem hM₁) (by omega))
    hGb hGd hFb hFd (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₁ ⟨⟨hres₁, hC₁, hhi₁, hmem₁, -, -, -, -⟩, hout₁⟩
  have hres₁' : y₁.regs kRes = f + (F.length + 2) := hres₁
  obtain ⟨F₁, hF₁⟩ : ∃ F', y₁.regs kFrontier = F' := ⟨_, rfl⟩
  have hC₁' : VecAt w y₁.mem (f + (F.length + 2)) (Algorithm.centerF G F) F₁ := hF₁ ▸ hC₁
  have hhi₁' : F₁ ≤ f + (F.length + 2) + CenterW.alloc n F.length β ℓ := hF₁ ▸ hhi₁
  have hlo₁ : f + (F.length + 2) + n < F₁ := hC₁'.1
  have hM₂ : ∀ a < f, y₁.mem a = x.mem a := fun a ha => by rw [hmem₁ a (by omega), hM₁ a ha]
  have g₁ : ∀ q : Fin 181, 169 ≤ q.val → y₁.regs q = x₁.regs q :=
    fun q hq => hout₁ q (natBank_ne _ (by omega))
  have k₁ : y₁.regs pg = pG ∧ y₁.regs pv = pV ∧ y₁.regs beta = radix w ∧
      y₁.regs half = w / 2 ∧ y₁.regs res = f ∧ y₁.regs one = 1 ∧ y₁.regs two = 2 ∧
      y₁.regs dim = F.length := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [g₁ _ (by decide)] <;> subst hx₁ <;>
      wram_simp [hpG, hpV, hbeta, hhalf, hk]
  obtain ⟨k₁g, k₁v, k₁b, k₁h, k₁s, k₁o, k₁t, k₁d⟩ := k₁
  -- 2. the translates `F.map (· - o_F)` at `F₁`
  wram_exec [hres₁', hF₁, k₁v, k₁b, k₁h]
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
  wram_call (MapSubW.exec hw (x₂.comap (natBank (k := 102) (n := 181) (by norm_num)))
    (L := F) (c := Algorithm.centerF G F) (f := F₁) (β := centerBits n F.length β)
    (ℓ := centerDigits n F.length β ℓ)
    (by show x₂.regs mBeta = radix w; subst hx₂; wram_simp)
    (by show x₂.regs mHalf = w / 2; subst hx₂; wram_simp)
    (by show x₂.regs mFrontier = F₁; subst hx₂; wram_simp)
    (by show VecListAt w x₂.mem (x₂.regs mPv) F.get F₁
        rw [em₂, show x₂.regs mPv = pV by subst hx₂; wram_simp]
        exact Proj.vecListAt_mono (hpv.mono_mem hM₂) (by omega))
    (by show VecAt w x₂.mem (x₂.regs mPc) _ F₁
        rw [em₂, show x₂.regs mPc = f + (F.length + 2) by subst hx₂; wram_simp]
        exact hC₁')
    (fun v hv i => (hFb v hv i).trans (le_centerBits _ _ _))
    (fun v hv i => (hFd v hv i).trans (le_centerDigits _ _ _ _))
    (fun i => (hcs i).1) (fun i => (hcs i).2) (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₂ ⟨⟨hres₂, hL₂, hab₂, hhi₂, hmem₂, -, -, -, -⟩, hout₂⟩
  have hres₂' : y₂.regs mRes = F₁ := hres₂
  obtain ⟨F₂, hF₂⟩ : ∃ F', y₂.regs mFrontier = F' := ⟨_, rfl⟩
  have hL₂' : VecListAt w y₂.mem F₁ (F.map (· - Algorithm.centerF G F)).get F₂ := hF₂ ▸ hL₂
  have hhi₂' : F₂ ≤ F₁ + MapSubW.alloc n F.length (centerBits n F.length β)
      (centerDigits n F.length β ℓ) := hF₂ ▸ hhi₂
  have hlo₂ : F₁ + 1 + (F.map (· - Algorithm.centerF G F)).length < F₂ := hL₂'.1
  rw [List.length_map] at hlo₂
  have hm₂ : ∀ a < F₁, y₂.mem a = y₁.mem a := fun a ha => by rw [hmem₂ a ha, em₂]
  have hM₃ : ∀ a < f, y₂.mem a = x.mem a := fun a ha => by rw [hm₂ a (by omega), hM₂ a ha]
  have g₂ : ∀ q : Fin 181, 169 ≤ q.val → y₂.regs q = x₂.regs q :=
    fun q hq => hout₂ q (natBank_ne _ (by omega))
  have k₂ : y₂.regs pg = pG ∧ y₂.regs pv = pV ∧ y₂.regs beta = radix w ∧
      y₂.regs half = w / 2 ∧ y₂.regs res = f ∧ y₂.regs one = 1 ∧ y₂.regs two = 2 ∧
      y₂.regs dim = F.length := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [g₂ _ (by decide)] <;> subst hx₂ <;>
      wram_simp [k₁g, k₁v, k₁b, k₁h, k₁s, k₁o, k₁t, k₁d]
  obtain ⟨k₂g, k₂v, k₂b, k₂h, k₂s, k₂o, k₂t, k₂d⟩ := k₂
  -- 3. the header and the pointers of the result, copied to `f`
  wram_exec [hres₂', hF₂, k₂d, k₂t, k₂s]
  refine WP.name fun x₃ hx₃ => ?_
  have em₃ : x₃.mem = y₂.mem := by subst hx₃; rfl
  wram_call (Proj.copy_exec (r := 181) (w := w) (by norm_num) x₃ (s := F₁) (d := f)
    (k := F.length + 2) (by show x₃.regs aSrc = F₁; subst hx₃; wram_simp)
    (by show x₃.regs aDst = f; subst hx₃; wram_simp)
    (by show x₃.regs aLen = F.length + 2; subst hx₃; wram_simp)
    h1 (hfit.of_le (by omega)) (hfit.of_le (by omega)) (by omega)) with y₃ ⟨hm₃, hr₃⟩
  have hfin : VecListAt w y₃.mem f (Algorithm.centeredF G F).get F₂ := by
    rw [hm₃, em₃]
    exact vecListAt_of_copy (m := y₂.mem) (f := f) (s := F₁) hL₂'
      (by simp only [Algorithm.centeredF, List.length_map]; omega)
      (by simp only [Algorithm.centeredF, List.length_map])
      (fun j hj => by
        simp only [Algorithm.centeredF, List.length_map] at hj ⊢
        exact hab₂ j hj)
  have k₃ : ∀ q : Fin 181, 169 ≤ q.val → q ≠ frontier → q ≠ tl → q ≠ t →
      y₃.regs q = y₂.regs q := by
    intro q hq h₁ h₂ h₃
    rw [hr₃ q (by omega)]
    have n₁ : q ≠ aSrc := fin_ne_of_lt hq (by decide)
    have n₂ : q ≠ aDst := fin_ne_of_lt hq (by decide)
    have n₃ : q ≠ aLen := fin_ne_of_lt hq (by decide)
    subst hx₃; wram_simp
  have hfr₃ : y₃.regs frontier = F₂ := by
    rw [hr₃ frontier (by decide)]; subst hx₃; wram_simp
  refine ⟨by omega, by rw [k₃ res (by decide) (by decide) (by decide) (by decide), k₂s], ?_, ?_,
    fun a ha => ?_, ?_, ?_, ?_, ?_⟩
  · rw [hfr₃]; exact hfin
  · rw [hfr₃]; omega
  · rw [hm₃, ArrayCopy.copyPrefix_outside (by omega), em₃, hM₃ a ha]
  · rw [k₃ beta (by decide) (by decide) (by decide) (by decide), k₂b]
  · rw [k₃ half (by decide) (by decide) (by decide) (by decide), k₂h]
  · rw [k₃ pg (by decide) (by decide) (by decide) (by decide), k₂g]
  · rw [k₃ pv (by decide) (by decide) (by decide) (by decide), k₂v]

/-- **The centered list on renamed registers.** `CenteredW.exec` for the program run on the
registers chosen by an injective `g`; the registers outside the image of `g` are unchanged. -/
theorem exec_rename {r w : ℕ} (g : Fin 181 → Fin r) (hg : g.Injective) (hw : 2 ≤ w)
    (x : Data r) {n : ℕ} {G : Matrix (Fin n) (Fin n) ℚ} {F : List (Algorithm.Vec n)} {f β ℓ : ℕ}
    (hbeta : x.regs (g beta) = radix w) (hhalf : x.regs (g half) = w / 2)
    (hf : x.regs (g frontier) = f)
    (hpg : MatAt w x.mem (x.regs (g pg)) G f) (hpv : VecListAt w x.mem (x.regs (g pv)) F.get f)
    (hGb : ∀ i j, ratBits (G i j) ≤ β) (hGd : ∀ i j, ratDigits w (G i j) ≤ ℓ)
    (hFb : ∀ v ∈ F, ∀ i, ratBits (v i) ≤ β) (hFd : ∀ v ∈ F, ∀ i, ratDigits w (v i) ≤ ℓ)
    (hfit : Fits w (f + alloc n F.length β ℓ)) :
    ∃ y, ExecWithin w (program.rename g) x y (time n F.length β ℓ) ∧
      y.regs (g res) = f ∧
      VecListAt w y.mem f (Algorithm.centeredF G F).get (y.regs (g frontier)) ∧
      y.regs (g frontier) ≤ f + alloc n F.length β ℓ ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs (g beta) = radix w ∧ y.regs (g half) = w / 2 ∧ y.regs (g pg) = x.regs (g pg) ∧
      y.regs (g pv) = x.regs (g pv) ∧ ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hbeta hhalf hf hpg hpv hGb hGd hFb hFd hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, hframe⟩

end CenteredW

/-- **Sizes of the centered list.** With input bounds `β`, `ℓ` (for `G` and the points of `F`),
the entries of the points of `centeredF G F` have at most `2 (β + centerBits n k β)` bits and
`2 (ℓ + centerDigits n k β ℓ) + 1` digits, for `k = F.length`. -/
theorem sizes_centeredF {w : ℕ} (hw : 2 ≤ w) {n : ℕ} {G : Matrix (Fin n) (Fin n) ℚ}
    {F : List (Algorithm.Vec n)} {β ℓ : ℕ}
    (hGb : ∀ i j, ratBits (G i j) ≤ β) (hGd : ∀ i j, ratDigits w (G i j) ≤ ℓ)
    (hFb : ∀ v ∈ F, ∀ i, ratBits (v i) ≤ β) (hFd : ∀ v ∈ F, ∀ i, ratDigits w (v i) ≤ ℓ) :
    (∀ v ∈ Algorithm.centeredF G F, ∀ i, ratBits (v i) ≤ 2 * (β + centerBits n F.length β)) ∧
      ∀ v ∈ Algorithm.centeredF G F, ∀ i,
        ratDigits w (v i) ≤ 2 * (ℓ + centerDigits n F.length β ℓ) + 1 := by
  have hcs := sizes_centerF hw hGb hGd hFb hFd
  constructor
  · intro v hv i
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hv
    have h := (sizes_rat_sub hw (u i) (Algorithm.centerF G F i)).1
    have := hFb u hu i
    have := (hcs i).1
    show ratBits (u i - Algorithm.centerF G F i) ≤ _
    omega
  · intro v hv i
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hv
    have h := (sizes_rat_sub hw (u i) (Algorithm.centerF G F i)).2
    have := hFd u hu i
    have := (hcs i).2
    show ratDigits w (u i - Algorithm.centerF G F i) ≤ _
    omega

/-- **Sizes of the centered squared radius.** With input bounds `β`, `ℓ` (for `G`, the points of
`F` and `ρ²`), `centeredRho2F G F rho2` has at most `2 (β + formBits n (centerBits n k β))` bits
and `2 (ℓ + formDigits n (centerDigits n k β ℓ)) + 1` digits, for `k = F.length`. -/
theorem sizes_centeredRho2F {w : ℕ} (hw : 2 ≤ w) {n : ℕ} {G : Matrix (Fin n) (Fin n) ℚ}
    {F : List (Algorithm.Vec n)} {rho2 : ℚ} {β ℓ : ℕ}
    (hGb : ∀ i j, ratBits (G i j) ≤ β) (hGd : ∀ i j, ratDigits w (G i j) ≤ ℓ)
    (hFb : ∀ v ∈ F, ∀ i, ratBits (v i) ≤ β) (hFd : ∀ v ∈ F, ∀ i, ratDigits w (v i) ≤ ℓ)
    (hrb : ratBits rho2 ≤ β) (hrd : ratDigits w rho2 ≤ ℓ) :
    ratBits (Algorithm.centeredRho2F G F rho2) ≤
        2 * (β + Proj.formBits n (centerBits n F.length β)) ∧
      ratDigits w (Algorithm.centeredRho2F G F rho2) ≤
        2 * (ℓ + Proj.formDigits n (centerDigits n F.length β ℓ)) + 1 := by
  have hcs := sizes_centerF hw hGb hGd hFb hFd
  obtain ⟨hqb, hqd⟩ := Proj.sizes_form hw (G := G) (u := Algorithm.centerF G F)
    (v := Algorithm.centerF G F) (fun i j => (hGb i j).trans (le_centerBits _ _ _))
    (fun i j => (hGd i j).trans (le_centerDigits _ _ _ _)) (fun i => (hcs i).1)
    (fun i => (hcs i).2) (fun i => (hcs i).1) (fun i => (hcs i).2)
  obtain ⟨h₁, h₂⟩ := sizes_rat_sub hw rho2
    (Algorithm.form G (Algorithm.centerF G F) (Algorithm.centerF G F))
  unfold Algorithm.centeredRho2F
  constructor <;> omega

/-! ### The neighbor quota -/

/-- **Halving loop.** On distinct registers, from `v = A` and `l = 0`, the loop
`while one < v do [v ← v / two; l ← l + one]` leaves `l = ⌊log₂ A⌋` within `4 ⌊log₂ A⌋ + 2`
instructions; memory and the other registers are unchanged. -/
theorem log2Loop_exec {r w : ℕ} {one two v l : Fin r} (h1v : one ≠ v)
    (h1l : one ≠ l) (h2v : two ≠ v) (h2l : two ≠ l) (hvl : v ≠ l) {x : Data r} {A : ℕ}
    (hone : x.regs one = 1) (htwo : x.regs two = 2) (hv : x.regs v = A) (hl : x.regs l = 0)
    (hA : Fits w (A + 1)) :
    ∃ y, ExecWithin w (.loop (.lt one v) ram[ v ← v / two; l ← l + one ]) x y
        (4 * Nat.log 2 A + 2) ∧
      y.regs l = Nat.log 2 A ∧ y.mem = x.mem ∧ ∀ q, q ≠ v → q ≠ l → y.regs q = x.regs q := by
  have hlogA : Nat.log 2 A ≤ A := by
    rcases Nat.eq_zero_or_pos A with h | h
    · simp [h]
    · exact (Nat.log_lt_self 2 h.ne').le
  obtain ⟨y, hy, ⟨g1, g2, gv, gl, gm, gq⟩, hc⟩ := ExecWithin.loop_invariant (w := w)
    (cond := .lt one v) (body := ram[ v ← v / two; l ← l + one ])
    (fun y => y.regs one = 1 ∧ y.regs two = 2 ∧ y.regs v ≤ A ∧
      y.regs l + Nat.log 2 (y.regs v) = Nat.log 2 A ∧ y.mem = x.mem ∧
      ∀ q, q ≠ v → q ≠ l → y.regs q = x.regs q)
    (fun y => Nat.log 2 (y.regs v)) (T := 2)
    (by
      intro y ⟨g1, g2, gv, gl, gm, gq⟩ hcond
      have hlt : 1 < y.regs v := by simpa [Cond.holds_lt, g1] using hcond
      have hpos := Nat.log_pos (by norm_num : 1 < 2) hlt
      have hlog : Nat.log 2 (y.regs v / 2) + 1 = Nat.log 2 (y.regs v) := by
        rw [Nat.log_div_base]; omega
      have hfv : Fits w (y.regs v / 2) := hA.of_le (by omega)
      have hfl : Fits w (y.regs l + 1) := hA.of_le (by omega)
      refine WP.exists_execWithin ?_
      wram_exec [g2, g1]
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, fun q h₁ h₂ => ?_⟩, ?_⟩
      · wram_simp; exact g1
      · wram_simp; exact g2
      · wram_simp; omega
      · wram_simp; omega
      · wram_simp; exact gm
      · wram_simp; exact gq q h₁ h₂
      · wram_simp; omega)
    ⟨hone, htwo, by omega, by rw [hl, hv, zero_add], rfl, fun _ _ _ => rfl⟩
  have hv1 : y.regs v ≤ 1 := by
    simp only [Cond.holds_lt, g1, not_lt] at hc
    exact hc
  have hl0 : Nat.log 2 (y.regs v) = 0 := Nat.log_of_lt (by omega)
  refine ⟨y, hy.mono (by rw [hv, show (2 : ℕ) + 2 = 4 from rfl]; omega), by omega, gm, gq⟩

/-- **Doubling loop.** On distinct registers, from `k = 0`, `e = E` and `b = 1`, the loop
`while k < e do [b ← b + b; k ← k + one]` leaves `b = 2 ^ E` within `4 E + 2` instructions. -/
theorem pow2Loop_exec {r w : ℕ} {one k e b : Fin r} (h1k : one ≠ k) (h1b : one ≠ b)
    (hke : k ≠ e) (hkb : k ≠ b) (heb : e ≠ b) {x : Data r} {E : ℕ}
    (hone : x.regs one = 1) (hk : x.regs k = 0) (he : x.regs e = E) (hb : x.regs b = 1)
    (hfit : Fits w (2 ^ E)) :
    ∃ y, ExecWithin w (.loop (.lt k e) ram[ b ← b + b; k ← k + one ]) x y (E * 4 + 2) ∧
      y.regs b = 2 ^ E ∧ y.mem = x.mem ∧ ∀ q, q ≠ k → q ≠ b → y.regs q = x.regs q := by
  have hE : E < 2 ^ E := Nat.lt_two_pow_self
  obtain ⟨y, hy, ⟨gb, gm, gq⟩, hidx⟩ := ExecWithin.loop_count (index := k) (limit := e) (N := E)
    (T := 2) (body := ram[ b ← b + b; k ← k + one ]) (w := w)
    (fun j y => y.regs b = 2 ^ j ∧ y.mem = x.mem ∧ ∀ q, q ≠ k → q ≠ b → y.regs q = x.regs q)
    (fun y hy => by rw [hy.2.2 e (Ne.symm hke) heb, he])
    (fun y ⟨gb, gm, gq⟩ hlt => by
      have g1 : y.regs one = 1 := by rw [gq one h1k h1b, hone]
      have hpow : 2 ^ y.regs k + 2 ^ y.regs k = 2 ^ (y.regs k + 1) := by rw [pow_succ]; ring
      have hle : 2 ^ (y.regs k + 1) ≤ 2 ^ E := Nat.pow_le_pow_right (by norm_num) hlt
      have hfb : Fits w (2 ^ y.regs k + 2 ^ y.regs k) := hfit.of_le (by omega)
      have hfk : Fits w (y.regs k + 1) := hfit.of_le (by omega)
      refine WP.exists_execWithin ?_
      wram_exec [gb, g1]
      refine ⟨⟨?_, ?_, fun q h₁ h₂ => ?_⟩, ?_⟩
      · wram_simp; exact hpow
      · wram_simp; exact gm
      · wram_simp; exact gq q h₁ h₂
      · wram_simp)
    (by omega) ⟨by rw [hk, hb, pow_zero], rfl, fun _ _ _ => rfl⟩
  refine ⟨y, hy.mono (by rw [hk]; omega), gb, gm, gq⟩

namespace ShellQuotaW

/-- The number `A` of points (preserved). -/
abbrev len : Fin 9 := 0
/-- The result: the quota (also the running power of two). -/
abbrev res : Fin 9 := 1
/-- Constant one. -/
abbrev one : Fin 9 := 2
/-- Constant two. -/
abbrev two : Fin 9 := 3
/-- The quotient being halved. -/
abbrev v : Fin 9 := 4
/-- The logarithm being counted. -/
abbrev l : Fin 9 := 5
/-- The index of the doubling loops. -/
abbrev k : Fin 9 := 6
/-- The exponent `h / 4`. -/
abbrev e : Fin 9 := 7
/-- Scratch. -/
abbrev t : Fin 9 := 8

/-- **The neighbor quota** `B = 2^{h/4}` with `h = 2^{⌊log₂ ⌊log₂ A⌋⌋}` (`window`), by two
halving loops and two doubling loops. -/
def program : Code .standard 9 := ram[
  one ← #1; two ← #2; v ← len; l ← #0;
  while one < v do [ v ← v / two; l ← l + one ];
  v ← l; l ← #0;
  while one < v do [ v ← v / two; l ← l + one ];
  res ← #1; k ← #0;
  while k < l do [ res ← res + res; k ← k + one ];
  e ← res / two; e ← e / two; res ← #1; k ← #0;
  while k < e do [ res ← res + res; k ← k + one ] ]

/-- The instruction bound, for `A` points. -/
def time (A : ℕ) : ℕ := 16 * Nat.log 2 A + 30

/-- **The quota (§3.1).** From `A` in `len`, the program leaves `neighborQuota (window A)`
(= `shellQuotaF X` for `A = X.length`) in `res`; memory is unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 9) {A : ℕ} (hlen : x.regs len = A)
    (hA : Fits w (A + 1)) :
    ∃ y, ExecWithin w program x y (time A) ∧ y.regs res = neighborQuota (window A) ∧
      y.mem = x.mem ∧ y.regs len = A := by
  have h1 : Fits w 1 := fits_one (by omega)
  have h2 : Fits w 2 := (fits_self w).of_le hw
  -- the sizes
  have hL1 : Nat.log 2 A ≤ A := by
    rcases Nat.eq_zero_or_pos A with h | h
    · simp [h]
    · exact (Nat.log_lt_self 2 h.ne').le
  have hL2 : Nat.log 2 (Nat.log 2 A) ≤ Nat.log 2 A := by
    rcases Nat.eq_zero_or_pos (Nat.log 2 A) with h | h
    · simp [h]
    · exact (Nat.log_lt_self 2 h.ne').le
  have hH : 2 ^ Nat.log 2 (Nat.log 2 A) ≤ A + 1 := by
    rcases Nat.eq_zero_or_pos (Nat.log 2 A) with h | h
    · rw [h]; simp
    · exact (Nat.pow_log_le_self 2 h.ne').trans (by omega)
  have hHL : 2 ^ Nat.log 2 (Nat.log 2 A) / 2 / 2 ≤ Nat.log 2 A := by
    rcases Nat.eq_zero_or_pos (Nat.log 2 A) with h | h
    · rw [h]; simp
    · have := Nat.pow_log_le_self 2 h.ne'
      omega
  have hE : 2 ^ (2 ^ Nat.log 2 (Nat.log 2 A) / 2 / 2) ≤ A + 1 := by
    rcases Nat.lt_or_ge A 2 with hA2 | hA2
    · have hl : Nat.log 2 A = 0 := Nat.log_of_lt hA2
      rw [hl]; simp
    · have hA0 : A ≠ 0 := by omega
      calc 2 ^ (2 ^ Nat.log 2 (Nat.log 2 A) / 2 / 2) ≤ 2 ^ Nat.log 2 A :=
            Nat.pow_le_pow_right (by norm_num) hHL
        _ ≤ A := Nat.pow_log_le_self 2 hA0
        _ ≤ A + 1 := by omega
  have hfH : Fits w (2 ^ Nat.log 2 (Nat.log 2 A)) := hA.of_le hH
  have hfE : Fits w (2 ^ (2 ^ Nat.log 2 (Nat.log 2 A) / 2 / 2)) := hA.of_le hE
  unfold program
  wram_exec [hlen]
  refine WP.name fun x₁ hx₁ => ?_
  obtain ⟨y₁, hrun₁, hl₁, hm₁, hq₁⟩ := log2Loop_exec (w := w) (x := x₁) (one := one) (two := two)
    (v := v) (l := l) (A := A) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by subst hx₁; wram_simp) (by subst hx₁; wram_simp)
    (by subst hx₁; wram_simp [hlen]) (by subst hx₁; wram_simp) hA
  refine WP.of_execWithin hrun₁ ?_
  have y₁one : y₁.regs one = 1 := by
    rw [hq₁ one (by decide) (by decide)]; subst hx₁; wram_simp
  have y₁two : y₁.regs two = 2 := by
    rw [hq₁ two (by decide) (by decide)]; subst hx₁; wram_simp
  have y₁len : y₁.regs len = A := by
    rw [hq₁ len (by decide) (by decide)]; subst hx₁; wram_simp [hlen]
  wram_exec [hl₁]
  refine WP.name fun x₂ hx₂ => ?_
  obtain ⟨y₂, hrun₂, hl₂, hm₂, hq₂⟩ := log2Loop_exec (w := w) (x := x₂) (one := one) (two := two)
    (v := v) (l := l) (A := Nat.log 2 A) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by subst hx₂; wram_simp [y₁one]) (by subst hx₂; wram_simp [y₁two])
    (by subst hx₂; wram_simp) (by subst hx₂; wram_simp) (hA.of_le (by omega))
  refine WP.of_execWithin hrun₂ ?_
  have y₂one : y₂.regs one = 1 := by
    rw [hq₂ one (by decide) (by decide)]; subst hx₂; wram_simp [y₁one]
  have y₂two : y₂.regs two = 2 := by
    rw [hq₂ two (by decide) (by decide)]; subst hx₂; wram_simp [y₁two]
  have y₂len : y₂.regs len = A := by
    rw [hq₂ len (by decide) (by decide)]; subst hx₂; wram_simp [y₁len]
  wram_exec []
  refine WP.name fun x₃ hx₃ => ?_
  obtain ⟨y₃, hrun₃, hb₃, hm₃, hq₃⟩ := pow2Loop_exec (w := w) (x := x₃) (one := one) (k := k)
    (e := l) (b := res) (E := Nat.log 2 (Nat.log 2 A)) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by subst hx₃; wram_simp [y₂one]) (by subst hx₃; wram_simp)
    (by subst hx₃; wram_simp [hl₂]) (by subst hx₃; wram_simp) hfH
  refine WP.of_execWithin hrun₃ ?_
  have y₃one : y₃.regs one = 1 := by
    rw [hq₃ one (by decide) (by decide)]; subst hx₃; wram_simp [y₂one]
  have y₃two : y₃.regs two = 2 := by
    rw [hq₃ two (by decide) (by decide)]; subst hx₃; wram_simp [y₂two]
  have y₃len : y₃.regs len = A := by
    rw [hq₃ len (by decide) (by decide)]; subst hx₃; wram_simp [y₂len]
  wram_exec [hb₃, y₃two]
  refine WP.name fun x₄ hx₄ => ?_
  obtain ⟨y₄, hrun₄, hb₄, hm₄, hq₄⟩ := pow2Loop_exec (w := w) (x := x₄) (one := one) (k := k)
    (e := e) (b := res) (E := 2 ^ Nat.log 2 (Nat.log 2 A) / 2 / 2) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by subst hx₄; wram_simp [y₃one])
    (by subst hx₄; wram_simp) (by subst hx₄; wram_simp) (by subst hx₄; wram_simp) hfE
  refine WP.of_execWithin hrun₄ ?_
  have hq : neighborQuota (window A) = 2 ^ (2 ^ Nat.log 2 (Nat.log 2 A) / 2 / 2) := by
    rw [neighborQuota, window, Nat.div_div_eq_div_mul]
  refine ⟨by unfold time; omega, by rw [hb₄, hq], ?_, ?_⟩
  · rw [hm₄, hx₄]; simp only [Data.set_mem]
    rw [hm₃, hx₃]; simp only [Data.set_mem]
    rw [hm₂, hx₂]; simp only [Data.set_mem]
    rw [hm₁, hx₁]; simp only [Data.set_mem]
  · rw [hq₄ len (by decide) (by decide)]; subst hx₄; wram_simp [y₃len]

/-- **The quota on renamed registers.** -/
theorem exec_rename {r w : ℕ} (g : Fin 9 → Fin r) (hg : g.Injective) (hw : 2 ≤ w)
    (x : Data r) {A : ℕ} (hlen : x.regs (g len) = A) (hA : Fits w (A + 1)) :
    ∃ y, ExecWithin w (program.rename g) x y (time A) ∧
      y.regs (g res) = neighborQuota (window A) ∧ y.mem = x.mem ∧ y.regs (g len) = A ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hlen hA)
  exact ⟨y, hy, h₁, h₂, h₃, hframe⟩

end ShellQuotaW

/-! ### Eligible pivots -/

namespace EligibleW

/-- The length of `ShellQuotaW` (bank register `ShellQuotaW.len`). -/
abbrev qLen : Fin 118 := 0
/-- The result of `ShellQuotaW` (bank register `ShellQuotaW.res`). -/
abbrev qRes : Fin 118 := 1
/-- The point list of `NeighborCountW` (bank register `FilterW.pv`). -/
abbrev nPv : Fin 118 := 87
/-- The correlation table of `NeighborCountW` (bank register `FilterW.pt`). -/
abbrev nPt : Fin 118 := 88
/-- The first operand of `NeighborCountW` (bank register `FilterW.pa`). -/
abbrev nPa : Fin 118 := 89
/-- The pivot index of `NeighborCountW` (bank register `FilterW.piv`). -/
abbrev nPiv : Fin 118 := 90
/-- The radix of `NeighborCountW` (bank register `FilterW.beta`). -/
abbrev nBeta : Fin 118 := 92
/-- The frontier of `NeighborCountW` (bank register `FilterW.frontier`). -/
abbrev nFrontier : Fin 118 := 93
/-- The count of `NeighborCountW` (bank register `FilterW.cnt`). -/
abbrev nCnt : Fin 118 := 99
/-- Address of the point list `X` (preserved). -/
abbrev pv : Fin 118 := 104
/-- Address of the correlation table of `X` (preserved). -/
abbrev pt : Fin 118 := 105
/-- Address of the threshold `s` (preserved). -/
abbrev ps : Fin 118 := 106
/-- The radix (preserved). -/
abbrev beta : Fin 118 := 107
/-- The frontier. -/
abbrev frontier : Fin 118 := 108
/-- The result: the address of the output, the initial frontier. -/
abbrev res : Fin 118 := 109
/-- Constant one. -/
abbrev one : Fin 118 := 110
/-- Constant two. -/
abbrev two : Fin 118 := 111
/-- The number `A` of points. -/
abbrev dim : Fin 118 := 112
/-- The loop index. -/
abbrev idx : Fin 118 := 113
/-- The number of points kept so far. -/
abbrev cnt : Fin 118 := 114
/-- The neighbor quota `B = shellQuotaF X`. -/
abbrev quota : Fin 118 := 115
/-- Scratch. -/
abbrev t : Fin 118 := 116
/-- Scratch. -/
abbrev s : Fin 118 := 117

/-- One round, for the point `X[j]`: its neighbor count (`NeighborCountW`), and its pointer
appended if the count reaches the quota. -/
def body : Code .standard 118 := ram[
  nPv ← pv; nPt ← pt; nPa ← ps; nPiv ← idx; nBeta ← beta; nFrontier ← frontier;
  ⟪NeighborCountW.program.rename (natBank (by norm_num))⟫;
  t ← nCnt;
  if t < quota then [ t ← t ] else [
    s ← pv + two; s ← s + idx; s ← *s; t ← res + two; t ← t + cnt; *t ← s;
    cnt ← cnt + one ];
  idx ← idx + one ]

/-- **The eligible pivots**: the header of the result at the frontier, the quota
(`ShellQuotaW`), and `body` for every point. -/
def program : Code .standard 118 := ram[
  one ← #1; two ← #2; dim ← *pv; res ← frontier;
  t ← pv + one; t ← *t; s ← res + one; *s ← t;
  t ← dim + two; frontier ← frontier + t;
  qLen ← dim;
  ⟪ShellQuotaW.program.rename (natBank (by norm_num))⟫;
  quota ← qRes; cnt ← #0; idx ← #0;
  while idx < dim do [ ⟪body⟫ ];
  *res ← cnt ]

/-- The instruction bound of one round. -/
def bodyTime (n k ℓ L : ℕ) : ℕ := NeighborCountW.time n k ℓ L + 17

/-- The instruction bound. -/
def time (n k ℓ L : ℕ) : ℕ := k * (bodyTime n k ℓ L + 2) + ShellQuotaW.time k + 20

/-- The cells used at the frontier. -/
def alloc (k ℓ L : ℕ) : ℕ := k + 2 + FilterW.alloc k ℓ L

/-- The test of `eligibleF`. -/
def elig {n : ℕ} (G : Matrix (Fin n) (Fin n) ℚ) (X : List (Algorithm.Vec n)) (rho2 s : ℚ)
    (z : Algorithm.Vec n) : Bool :=
  decide (Algorithm.shellQuotaF X ≤ Algorithm.neighborCountF G X rho2 z s)

/-- `eligibleF` is the filter by `elig`. -/
theorem filter_elig {n : ℕ} (G : Matrix (Fin n) (Fin n) ℚ) (X : List (Algorithm.Vec n))
    (rho2 s : ℚ) : X.filter (elig G X rho2 s) = Algorithm.eligibleF G X rho2 s := rfl

/-- The invariant of the loop after `j` rounds. -/
def Inv (w : ℕ) (x : Data 118) {n : ℕ} (G : Matrix (Fin n) (Fin n) ℚ)
    (X : List (Algorithm.Vec n)) (rho2 s : ℚ) (f pV pT j : ℕ) (y : Data 118) : Prop :=
  y.regs pv = pV ∧ y.regs pt = pT ∧ y.regs ps = x.regs ps ∧ y.regs beta = radix w ∧
    y.regs frontier = f + X.length + 2 ∧ y.regs res = f ∧ y.regs one = 1 ∧ y.regs two = 2 ∧
    y.regs dim = X.length ∧ y.regs quota = Algorithm.shellQuotaF X ∧
    y.regs cnt = ((X.take j).filter (elig G X rho2 s)).length ∧ y.mem (f + 1) = n ∧
    (∀ c' (hc : c' < ((X.take j).filter (elig G X rho2 s)).length),
      ∃ j' : ℕ, ∃ hj' : j' < X.length, y.mem (f + 2 + c') = x.mem (pV + 2 + j') ∧
        ((X.take j).filter (elig G X rho2 s))[c'] = X[j']) ∧
    (∀ a < f, y.mem a = x.mem a)

/-- A round that keeps nothing preserves the invariant. -/
theorem inv_skip {w : ℕ} {x : Data 118} {n : ℕ} {G : Matrix (Fin n) (Fin n) ℚ}
    {X : List (Algorithm.Vec n)} {rho2 s' : ℚ} {f pV pT j : ℕ}
    (hj : j < X.length) {y y' : Data 118} (hy : Inv w x G X rho2 s' f pV pT j y)
    (hkeep : elig G X rho2 s' X[j] = false)
    (hregs : ∀ r : Fin 118, 104 ≤ r.val → r ≠ t → r ≠ s → r ≠ idx → y'.regs r = y.regs r)
    (hmem : ∀ a < f + X.length + 2, y'.mem a = y.mem a) :
    Inv w x G X rho2 s' f pV pT (j + 1) y' := by
  obtain ⟨g_pv, g_pt, g_ps, g_beta, g_fr, g_res, g_one, g_two, g_dim, g_q, g_cnt, g_n, g_slots,
    g_mem⟩ := hy
  have hL : (X.take (j + 1)).filter (elig G X rho2 s') = (X.take j).filter (elig G X rho2 s') := by
    rw [filter_take_succ _ X hj, hkeep]
    simp
  rw [Inv, hL]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun c' hc => ?_, fun a ha => ?_⟩
  · rw [hregs pv (by decide) (by decide) (by decide) (by decide), g_pv]
  · rw [hregs pt (by decide) (by decide) (by decide) (by decide), g_pt]
  · rw [hregs ps (by decide) (by decide) (by decide) (by decide), g_ps]
  · rw [hregs beta (by decide) (by decide) (by decide) (by decide), g_beta]
  · rw [hregs frontier (by decide) (by decide) (by decide) (by decide), g_fr]
  · rw [hregs res (by decide) (by decide) (by decide) (by decide), g_res]
  · rw [hregs one (by decide) (by decide) (by decide) (by decide), g_one]
  · rw [hregs two (by decide) (by decide) (by decide) (by decide), g_two]
  · rw [hregs dim (by decide) (by decide) (by decide) (by decide), g_dim]
  · rw [hregs quota (by decide) (by decide) (by decide) (by decide), g_q]
  · rw [hregs cnt (by decide) (by decide) (by decide) (by decide), g_cnt]
  · rw [hmem (f + 1) (by omega), g_n]
  · have hcX : c' < X.length := by
      have := List.length_filter_le (elig G X rho2 s') (X.take j)
      have := List.length_take_le j X
      omega
    obtain ⟨j', hj', h₁, h₂⟩ := g_slots c' hc
    exact ⟨j', hj', by rw [hmem (f + 2 + c') (by omega), h₁], h₂⟩
  · rw [hmem a (by omega), g_mem a ha]

/-- A round that keeps `X[j]` preserves the invariant. -/
theorem inv_keep {w : ℕ} {x : Data 118} {n : ℕ} {G : Matrix (Fin n) (Fin n) ℚ}
    {X : List (Algorithm.Vec n)} {rho2 s' : ℚ} {f pV pT j : ℕ}
    (hj : j < X.length) {y y' : Data 118} (hy : Inv w x G X rho2 s' f pV pT j y)
    (hkeep : elig G X rho2 s' X[j] = true)
    (hregs : ∀ r : Fin 118, 104 ≤ r.val → r ≠ t → r ≠ s → r ≠ idx → r ≠ cnt →
      y'.regs r = y.regs r)
    (hcnt : y'.regs cnt = y.regs cnt + 1)
    (hslot : y'.mem (f + 2 + y.regs cnt) = x.mem (pV + 2 + j))
    (hmem : ∀ a < f + X.length + 2, a ≠ f + 2 + y.regs cnt → y'.mem a = y.mem a) :
    Inv w x G X rho2 s' f pV pT (j + 1) y' := by
  obtain ⟨g_pv, g_pt, g_ps, g_beta, g_fr, g_res, g_one, g_two, g_dim, g_q, g_cnt, g_n, g_slots,
    g_mem⟩ := hy
  have hL : (X.take (j + 1)).filter (elig G X rho2 s') =
      (X.take j).filter (elig G X rho2 s') ++ [X[j]] := by
    rw [filter_take_succ _ X hj, hkeep]
    simp
  have hlen : ((X.take j).filter (elig G X rho2 s')).length < X.length := by
    have h₁ : ((X.take j).filter (elig G X rho2 s')).length + 1 ≤ (X.take (j + 1)).length := by
      have := List.length_filter_le (elig G X rho2 s') (X.take (j + 1))
      rw [hL, List.length_append, List.length_singleton] at this
      exact this
    have h₂ := List.length_take_le (j + 1) X
    omega
  rw [Inv, hL]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun c' hc => ?_, fun a ha => ?_⟩
  · rw [hregs pv (by decide) (by decide) (by decide) (by decide) (by decide), g_pv]
  · rw [hregs pt (by decide) (by decide) (by decide) (by decide) (by decide), g_pt]
  · rw [hregs ps (by decide) (by decide) (by decide) (by decide) (by decide), g_ps]
  · rw [hregs beta (by decide) (by decide) (by decide) (by decide) (by decide), g_beta]
  · rw [hregs frontier (by decide) (by decide) (by decide) (by decide) (by decide), g_fr]
  · rw [hregs res (by decide) (by decide) (by decide) (by decide) (by decide), g_res]
  · rw [hregs one (by decide) (by decide) (by decide) (by decide) (by decide), g_one]
  · rw [hregs two (by decide) (by decide) (by decide) (by decide) (by decide), g_two]
  · rw [hregs dim (by decide) (by decide) (by decide) (by decide) (by decide), g_dim]
  · rw [hregs quota (by decide) (by decide) (by decide) (by decide) (by decide), g_q]
  · rw [hcnt, g_cnt, List.length_append, List.length_singleton]
  · rw [hmem (f + 1) (by omega) (by omega), g_n]
  · rw [List.length_append, List.length_singleton] at hc
    rcases Nat.lt_succ_iff_lt_or_eq.1 hc with hc' | hc'
    · obtain ⟨j', hj', h₁, h₂⟩ := g_slots c' hc'
      refine ⟨j', hj', by rw [hmem (f + 2 + c') (by omega) (by omega), h₁], ?_⟩
      rw [List.getElem_append_left hc', h₂]
    · subst hc'
      refine ⟨j, hj, by rw [← g_cnt, hslot], ?_⟩
      rw [List.getElem_append_right (le_refl _)]
      simp only [Nat.sub_self, List.getElem_singleton]
  · rw [hmem a (by omega) (by omega), g_mem a ha]

/-- **One round** of the eligibility filter. -/
theorem body_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 118) {n : ℕ} {G : Matrix (Fin n) (Fin n) ℚ}
    {X : List (Algorithm.Vec n)} {rho2 s' : ℚ} {f pV pT ℓ L : ℕ}
    (hpv : VecListAt w x.mem pV X.get f)
    (hpt : RatTableAt w x.mem pT (corrTable G X rho2) f)
    (hps : RatAt w x.mem (x.regs ps) s' f)
    (hXd : ∀ v ∈ X, ∀ k, ratDigits w (v k) ≤ ℓ)
    (hsd : ratDigits w s' ≤ L)
    (hTd : ∀ z ∈ X, ∀ x' ∈ X, ratDigits w (Algorithm.corrF G rho2 z x') ≤ L)
    (hfit : Fits w (f + alloc X.length ℓ L)) (y : Data 118)
    (hy : Inv w x G X rho2 s' f pV pT (y.regs idx) y) (hlt : y.regs idx < X.length) :
    ∃ y', ExecWithin w body y y' (bodyTime n X.length ℓ L) ∧
      Inv w x G X rho2 s' f pV pT (y.regs idx + 1) y' ∧ y'.regs idx = y.regs idx + 1 := by
  obtain ⟨j, hj⟩ : ∃ j, y.regs idx = j := ⟨_, rfl⟩
  rw [hj] at hy hlt ⊢
  have hy' := hy
  obtain ⟨g_pv, g_pt, g_ps, g_beta, g_fr, g_res, g_one, g_two, g_dim, g_q, g_cnt, g_n, g_slots,
    g_mem⟩ := hy'
  have hpvf : pV + 1 + X.length < f := hpv.1
  have hal : alloc X.length ℓ L = X.length + 2 + FilterW.alloc X.length ℓ L := rfl
  have hbt : bodyTime n X.length ℓ L = NeighborCountW.time n X.length ℓ L + 17 := rfl
  have hcntA : y.regs cnt < X.length := by
    rw [g_cnt]
    have := List.length_filter_le (elig G X rho2 s') (X.take j)
    have := List.length_take_le j X
    omega
  have h1 : Fits w 1 := fits_one (by omega)
  unfold body
  wram_exec [g_pv, g_pt, g_ps, hj, g_beta, g_fr]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = y.mem := by subst hx₁; rfl
  have g₁ : ∀ r : Fin 118, 104 ≤ r.val → x₁.regs r = y.regs r := by
    intro r hr
    have n₁ : r ≠ nPv := fin_ne_of_lt hr (by decide)
    have n₂ : r ≠ nPt := fin_ne_of_lt hr (by decide)
    have n₃ : r ≠ nPa := fin_ne_of_lt hr (by decide)
    have n₄ : r ≠ nPiv := fin_ne_of_lt hr (by decide)
    have n₅ : r ≠ nBeta := fin_ne_of_lt hr (by decide)
    have n₆ : r ≠ nFrontier := fin_ne_of_lt hr (by decide)
    subst hx₁; wram_simp
  wram_call (NeighborCountW.exec hw (x₁.comap (natBank (k := 104) (n := 118) (by norm_num)))
    (G := G) (X := X) (rho2 := rho2) (s := s') (i := j) (f := f + X.length + 2) (ℓ := ℓ) (L := L)
    hlt (by show x₁.regs nBeta = radix w; subst hx₁; wram_simp)
    (by show x₁.regs nFrontier = f + X.length + 2; subst hx₁; wram_simp)
    (by show x₁.regs nPiv = j; subst hx₁; wram_simp)
    (by show VecListAt w x₁.mem (x₁.regs nPv) X.get _
        rw [em₁, show x₁.regs nPv = pV by subst hx₁; wram_simp]
        exact Proj.vecListAt_mono (hpv.mono_mem g_mem) (by omega))
    (by show RatTableAt w x₁.mem (x₁.regs nPt) _ _
        rw [em₁, show x₁.regs nPt = pT by subst hx₁; wram_simp]
        exact (hpt.mono_mem g_mem).mono (by omega))
    (by show RatAt w x₁.mem (x₁.regs nPa) s' _
        rw [em₁, show x₁.regs nPa = x.regs ps by subst hx₁; wram_simp]
        exact (hps.mono_mem g_mem).mono (by omega))
    hXd hsd (hTd _ (List.getElem_mem hlt)) (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₁ ⟨⟨hcnt₁, -, hmem₁, -, -, -, -, -⟩, hout₁⟩
  have hc₁ : y₁.regs nCnt = Algorithm.neighborCountF G X rho2 X[j] s' := hcnt₁
  have k₁ : ∀ r : Fin 118, 104 ≤ r.val → y₁.regs r = y.regs r :=
    fun r hr => by rw [hout₁ r (natBank_ne _ hr), g₁ r hr]
  have hm₁ : ∀ a < f + X.length + 2, y₁.mem a = y.mem a := fun a ha => by
    rw [hmem₁ a ha, em₁]
  have y₁q : y₁.regs quota = Algorithm.shellQuotaF X := by rw [k₁ quota (by decide), g_q]
  have y₁one : y₁.regs one = 1 := by rw [k₁ one (by decide), g_one]
  have y₁two : y₁.regs two = 2 := by rw [k₁ two (by decide), g_two]
  have y₁idx : y₁.regs idx = j := by rw [k₁ idx (by decide), hj]
  have y₁pv : y₁.regs pv = pV := by rw [k₁ pv (by decide), g_pv]
  have y₁res : y₁.regs res = f := by rw [k₁ res (by decide), g_res]
  have y₁cnt : y₁.regs cnt = y.regs cnt := k₁ cnt (by decide)
  by_cases hq : Algorithm.neighborCountF G X rho2 X[j] s' < Algorithm.shellQuotaF X
  · have hkeep : elig G X rho2 s' X[j] = false := by
      unfold elig
      exact decide_eq_false (not_le.2 hq)
    wram_exec [hc₁, y₁q, hq, y₁idx, y₁one]
    refine ⟨inv_skip hlt hy hkeep (fun r hr h₃ h₄ h₅ => ?_) (fun a ha => ?_), by wram_simp⟩
    · wram_simp; exact k₁ r hr
    · wram_simp; exact hm₁ a ha
  · have hkeep : elig G X rho2 s' X[j] = true := by
      unfold elig
      exact decide_eq_true (not_lt.1 hq)
    have hf2 : Fits w (f + 2) := hfit.of_le (by omega)
    have hf2c : Fits w (f + 2 + y.regs cnt) := hfit.of_le (by omega)
    have hc1 : Fits w (y.regs cnt + 1) := hfit.of_le (by omega)
    have hfpj : Fits w (pV + 2 + j) := hfit.of_le (by omega)
    have hpj : y₁.mem (pV + 2 + j) = x.mem (pV + 2 + j) := by
      rw [hm₁ _ (by omega), g_mem _ (by omega)]
    wram_exec [hc₁, y₁q, hq, y₁two, y₁pv, y₁idx, y₁res, y₁cnt, y₁one, hpj]
    refine ⟨inv_keep hlt hy hkeep (fun r hr h₃ h₄ h₅ h₆ => ?_) ?_ ?_
      (fun a ha hne => ?_), by wram_simp⟩
    · wram_simp; exact k₁ r hr
    · wram_simp
    · wram_simp
    · wram_simp; exact hm₁ a ha

/-- **Eligible pivots (§3.1, Step 2).** The program writes `eligibleF G X rho2 s` at `f`
(`VecListAt`, sharing the vectors of `X`), in the same order as Level F. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 118) {n : ℕ} {G : Matrix (Fin n) (Fin n) ℚ}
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
      y.regs res = f ∧
      VecListAt w y.mem f (Algorithm.eligibleF G X rho2 s').get (y.regs frontier) ∧
      (∀ k (hk : k < (Algorithm.eligibleF G X rho2 s').length),
        ∃ j : ℕ, ∃ hj : j < X.length, y.mem (f + 2 + k) = x.mem (x.regs pv + 2 + j) ∧
          (Algorithm.eligibleF G X rho2 s')[k] = X[j]) ∧
      y.regs frontier = f + X.length + 2 ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs beta = radix w ∧ y.regs pv = x.regs pv ∧ y.regs pt = x.regs pt ∧
      y.regs ps = x.regs ps := by
  obtain ⟨pV, hpV⟩ : ∃ p, x.regs pv = p := ⟨_, rfl⟩
  obtain ⟨pT, hpT⟩ : ∃ p, x.regs pt = p := ⟨_, rfl⟩
  rw [hpV] at hpv
  rw [hpT] at hpt
  have hpv' := hpv
  obtain ⟨hpvf, hA, hn, -⟩ := hpv'
  have hal : alloc X.length ℓ L = X.length + 2 + FilterW.alloc X.length ℓ L := rfl
  have h1 : Fits w 1 := fits_one (by omega)
  have h2 : Fits w 2 := (fits_self w).of_le hw
  have hf1 : Fits w (f + 1) := hfit.of_le (by omega)
  have hfA : Fits w (f + (X.length + 2)) := hfit.of_le (by omega)
  have hA2 : Fits w (X.length + 2) := hfit.of_le (by omega)
  have hp1 : Fits w (pV + 1) := hfit.of_le (by omega)
  unfold program
  wram_exec [hpV, hA, hn, hf]
  refine WP.name fun x₁ hx₁ => ?_
  -- the quota
  wram_call (ShellQuotaW.exec hw (x₁.comap (natBank (k := 9) (n := 118) (by norm_num)))
    (A := X.length) (by show x₁.regs qLen = X.length; subst hx₁; wram_simp)
    (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₁ ⟨⟨hq₁, hm₁, -⟩, hout₁⟩
  have hq₁' : y₁.regs qRes = Algorithm.shellQuotaF X := hq₁
  have k₁ : ∀ r : Fin 118, 9 ≤ r.val → y₁.regs r = x₁.regs r :=
    fun r hr => hout₁ r (natBank_ne _ hr)
  have hm₁' : y₁.mem = x₁.mem := hm₁
  wram_exec [hq₁']
  refine WP.name fun x₀ hx₀ => ?_
  have hx₀i : x₀.regs idx = 0 := by subst hx₀; wram_simp
  have hx₀P : Inv w x G X rho2 s' f pV pT (x₀.regs idx) x₀ := by
    rw [hx₀i]
    unfold Inv
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by subst hx₀; wram_simp,
      by subst hx₀; wram_simp; simp, ?_, fun c' hc => by simp at hc, fun a ha => ?_⟩
    · subst hx₀; wram_simp; rw [k₁ pv (by decide)]; subst hx₁; wram_simp [hpV]
    · subst hx₀; wram_simp; rw [k₁ pt (by decide)]; subst hx₁; wram_simp [hpT]
    · subst hx₀; wram_simp; rw [k₁ ps (by decide)]; subst hx₁; wram_simp
    · subst hx₀; wram_simp; rw [k₁ beta (by decide)]; subst hx₁; wram_simp [hbeta]
    · subst hx₀; wram_simp; rw [k₁ frontier (by decide)]; subst hx₁; wram_simp; omega
    · subst hx₀; wram_simp; rw [k₁ res (by decide)]; subst hx₁; wram_simp
    · subst hx₀; wram_simp; rw [k₁ one (by decide)]; subst hx₁; wram_simp
    · subst hx₀; wram_simp; rw [k₁ two (by decide)]; subst hx₁; wram_simp
    · subst hx₀; wram_simp; rw [k₁ dim (by decide)]; subst hx₁; wram_simp
    · subst hx₀; wram_simp; rw [hm₁']; subst hx₁; wram_simp
    · subst hx₀; wram_simp; rw [hm₁']; subst hx₁; wram_simp
  obtain ⟨y, hrun, hPy, -⟩ := ExecWithin.loop_count (index := idx) (limit := dim)
    (N := X.length) (body := body) (Inv w x G X rho2 s' f pV pT)
    (fun y hy => hy.2.2.2.2.2.2.2.2.1)
    (body_exec hw x hpv hpt hps hXd hsd hTd hfit) (by omega) hx₀P
  rw [hx₀i, Nat.sub_zero] at hrun
  obtain ⟨g_pv, g_pt, g_ps, g_beta, g_fr, g_res, -, -, -, -, g_cnt, g_n, g_slots, g_mem⟩ := hPy
  rw [List.take_length, filter_elig] at g_cnt g_slots
  have hlen : (Algorithm.eligibleF G X rho2 s').length ≤ X.length := List.length_filter_le _ _
  refine WP.of_execWithin hrun ?_
  have hff : Fits w f := hfit.of_le (by omega)
  wram_exec [g_res, g_cnt]
  refine ⟨by unfold time; omega, by wram_simp [g_res], ?_, fun k hk => ?_, by wram_simp [g_fr],
    fun a ha => ?_, by wram_simp [g_beta], by wram_simp [g_pv, hpV], by wram_simp [g_pt, hpT],
    by wram_simp [g_ps]⟩
  · wram_simp [g_fr]
    refine ⟨by omega, ?_, ?_, fun c' => ?_⟩
    · rw [Function.update_self]
    · rw [Function.update_of_ne (by omega), g_n]
    · have hc := c'.2
      obtain ⟨j', hj', h₁, h₂⟩ := g_slots c' hc
      rw [Function.update_of_ne (by omega), h₁]
      have hV : VecAt w x.mem (x.mem (pV + 2 + j')) X[j'] f := hpv.2.2.2 ⟨j', hj'⟩
      have e : (Algorithm.eligibleF G X rho2 s').get c' = X[j'] := h₂
      rw [e]
      exact vecAt_mono (hV.mono_mem fun a ha => by
        rw [Function.update_of_ne (by omega), g_mem a ha]) (by omega)
  · obtain ⟨j', hj', h₁, h₂⟩ := g_slots k hk
    refine ⟨j', hj', ?_, h₂⟩
    wram_simp
    rw [hpV, h₁]
  · wram_simp
    exact g_mem a ha

/-- **Eligible pivots on renamed registers.** `EligibleW.exec` for the program run on the
registers chosen by an injective `g`; the registers outside the image of `g` are unchanged. -/
theorem exec_rename {r w : ℕ} (g : Fin 118 → Fin r) (hg : g.Injective) (hw : 2 ≤ w)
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
      y.regs (g res) = f ∧
      VecListAt w y.mem f (Algorithm.eligibleF G X rho2 s').get (y.regs (g frontier)) ∧
      (∀ k (hk : k < (Algorithm.eligibleF G X rho2 s').length),
        ∃ j : ℕ, ∃ hj : j < X.length, y.mem (f + 2 + k) = x.mem (x.regs (g pv) + 2 + j) ∧
          (Algorithm.eligibleF G X rho2 s')[k] = X[j]) ∧
      y.regs (g frontier) = f + X.length + 2 ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs (g beta) = radix w ∧ y.regs (g pv) = x.regs (g pv) ∧
      y.regs (g pt) = x.regs (g pt) ∧ y.regs (g ps) = x.regs (g ps) ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hbeta hf hpv hpt hps hXd hsd hTd hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, hframe⟩

end EligibleW

/-! ### The threshold (Eq. (6)) -/

/-- The pair `(i, j)` contributes the candidate `t(X[i], X[j])` to the threshold. -/
def IsCand {n : ℕ} (G : Matrix (Fin n) (Fin n) ℚ) (X : List (Algorithm.Vec n)) (rho2 : ℚ)
    (i j : ℕ) : Prop :=
  ∃ hi : i < X.length, ∃ hj : j < X.length, X[j] ≠ X[i] ∧
    Algorithm.shellQuotaF X ≤
      Algorithm.neighborCountF G X rho2 X[i] (Algorithm.corrF G rho2 X[i] X[j])

/-- The state of a running maximum over the first `e` indices, for the predicate `C`, the values
`v` and the pointers `ptr`: no index passed (`found = 0`), or an index `e' < e` with `C e'` whose
pointer is `best` and whose value bounds all values passed (`found = 1`). -/
def MaxState (C : ℕ → Prop) (v : ℕ → ℚ) (ptr : ℕ → ℕ) (e found best : ℕ) : Prop :=
  (found = 0 ∧ ∀ e' < e, ¬ C e') ∨
    (found = 1 ∧ ∃ e' < e, C e' ∧ best = ptr e' ∧ ∀ e'' < e, C e'' → v e'' ≤ v e')

/-- A non-candidate leaves the running maximum unchanged. -/
theorem MaxState.skip {C : ℕ → Prop} {v : ℕ → ℚ} {ptr : ℕ → ℕ} {e found best : ℕ}
    (h : MaxState C v ptr e found best) (hn : ¬ C e) : MaxState C v ptr (e + 1) found best := by
  rcases h with ⟨h0, h⟩ | ⟨h1, e', he', hc, hb, hub⟩
  · refine Or.inl ⟨h0, fun e'' he'' => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 he'' with h' | h'
    · exact h e'' h'
    · exact h' ▸ hn
  · refine Or.inr ⟨h1, e', by omega, hc, hb, fun e'' he'' hc'' => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 he'' with h' | h'
    · exact hub e'' h' hc''
    · exact absurd (h' ▸ hc'') hn

/-- The first candidate becomes the maximum. -/
theorem MaxState.first {C : ℕ → Prop} {v : ℕ → ℚ} {ptr : ℕ → ℕ} {e best : ℕ}
    (h : MaxState C v ptr e 0 best) (hc : C e) : MaxState C v ptr (e + 1) 1 (ptr e) := by
  rcases h with ⟨-, h⟩ | ⟨h1, -⟩
  · refine Or.inr ⟨rfl, e, by omega, hc, rfl, fun e'' he'' hc'' => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 he'' with h' | h'
    · exact absurd hc'' (h e'' h')
    · exact h' ▸ le_rfl
  · exact absurd h1 (by norm_num)

/-- A found maximum has a witness. -/
theorem MaxState.witness {C : ℕ → Prop} {v : ℕ → ℚ} {ptr : ℕ → ℕ} {e best : ℕ}
    (h : MaxState C v ptr e 1 best) :
    ∃ e' < e, C e' ∧ best = ptr e' ∧ ∀ e'' < e, C e'' → v e'' ≤ v e' := by
  rcases h with ⟨h0, -⟩ | ⟨-, hw⟩
  · exact absurd h0 (by norm_num)
  · exact hw

/-- A larger candidate becomes the maximum. -/
theorem MaxState.better {C : ℕ → Prop} {v : ℕ → ℚ} {ptr : ℕ → ℕ} {e e' : ℕ}
    (hub : ∀ e'' < e, C e'' → v e'' ≤ v e') (hc : C e) (hlt : v e' < v e) :
    MaxState C v ptr (e + 1) 1 (ptr e) := by
  refine Or.inr ⟨rfl, e, by omega, hc, rfl, fun e'' he'' hc'' => ?_⟩
  rcases Nat.lt_succ_iff_lt_or_eq.1 he'' with h' | h'
  · exact (hub e'' h' hc'').trans hlt.le
  · exact h' ▸ le_rfl

/-- A candidate at most the maximum leaves it unchanged. -/
theorem MaxState.notBetter {C : ℕ → Prop} {v : ℕ → ℚ} {ptr : ℕ → ℕ} {e e' best : ℕ}
    (he' : e' < e) (hc' : C e') (hb : best = ptr e')
    (hub : ∀ e'' < e, C e'' → v e'' ≤ v e') (hle : v e ≤ v e') :
    MaxState C v ptr (e + 1) 1 best := by
  refine Or.inr ⟨rfl, e', by omega, hc', hb, fun e'' he'' hc'' => ?_⟩
  rcases Nat.lt_succ_iff_lt_or_eq.1 he'' with h' | h'
  · exact hub e'' h' hc''
  · exact h' ▸ hle

/-- No candidate: the threshold is `0`. -/
theorem thresholdF_of_forall_not {n : ℕ} {G : Matrix (Fin n) (Fin n) ℚ}
    {X : List (Algorithm.Vec n)} {rho2 : ℚ}
    (h : ∀ e < X.length * X.length, ¬ IsCand G X rho2 (e / X.length) (e % X.length)) :
    Algorithm.thresholdF G X rho2 = 0 := by
  have hnil : Algorithm.thresholdCandidatesF G X rho2 = [] := by
    refine List.eq_nil_iff_forall_not_mem.2 fun a ha => ?_
    obtain ⟨z, hz, x', hx', hne, hval, hq⟩ := Algorithm.mem_thresholdCandidatesF.1 ha
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hz
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hx'
    have hij : i * X.length + j < X.length * X.length := by nlinarith
    obtain ⟨hd, hm⟩ := GramTableW.rowMajor_div_mod (i := i) hj
    apply h _ hij
    rw [hd, hm]
    exact ⟨hi, hj, hne, hval ▸ hq⟩
  rw [Algorithm.thresholdF, hnil]
  rfl

/-- A greatest candidate: the threshold is its value. -/
theorem thresholdF_of_greatest {n : ℕ} {G : Matrix (Fin n) (Fin n) ℚ}
    {X : List (Algorithm.Vec n)} {rho2 : ℚ} {e : ℕ}
    (hc : IsCand G X rho2 (e / X.length) (e % X.length))
    (hub : ∀ e'' < X.length * X.length, IsCand G X rho2 (e'' / X.length) (e'' % X.length) →
      (corrTable G X rho2).entry (e'' / X.length) (e'' % X.length) ≤
        (corrTable G X rho2).entry (e / X.length) (e % X.length)) :
    Algorithm.thresholdF G X rho2 = (corrTable G X rho2).entry (e / X.length) (e % X.length) := by
  obtain ⟨hi, hj, hne, hq⟩ := hc
  rw [corrTable_entry G X rho2 hi hj]
  have hmem : Algorithm.corrF G rho2 X[e / X.length] X[e % X.length] ∈
      Algorithm.thresholdCandidatesF G X rho2 :=
    Algorithm.mem_thresholdCandidatesF.2
      ⟨_, List.getElem_mem hi, _, List.getElem_mem hj, hne, rfl, hq⟩
  have hle : ∀ a ∈ Algorithm.thresholdCandidatesF G X rho2,
      a ≤ Algorithm.corrF G rho2 X[e / X.length] X[e % X.length] := by
    intro a ha
    obtain ⟨z, hz, x', hx', hne', hval, hq'⟩ := Algorithm.mem_thresholdCandidatesF.1 ha
    obtain ⟨i, hi', rfl⟩ := List.mem_iff_getElem.1 hz
    obtain ⟨j, hj', rfl⟩ := List.mem_iff_getElem.1 hx'
    have hij : i * X.length + j < X.length * X.length := by nlinarith
    obtain ⟨hd, hm⟩ := GramTableW.rowMajor_div_mod (i := i) hj'
    have h := hub _ hij (by rw [hd, hm]; exact ⟨hi', hj', hne', hval ▸ hq'⟩)
    rw [hd, hm, corrTable_entry G X rho2 hi' hj', corrTable_entry G X rho2 hi hj, hval] at h
    exact h
  rw [Algorithm.thresholdF, List.max?_eq_some_iff.2 ⟨hmem, hle⟩]
  rfl

/-- **Digits of the table entries**, in the form the routines on a pivot take: with input bounds
`β`, `ℓ`, every correlation of two points has at most `corrDigits n ℓ` digits. -/
theorem corrDigits_le {w : ℕ} (hw : 2 ≤ w) {n : ℕ} {G : Matrix (Fin n) (Fin n) ℚ}
    {X : List (Algorithm.Vec n)} {rho2 : ℚ} {β ℓ : ℕ}
    (hGb : ∀ i j, ratBits (G i j) ≤ β) (hGd : ∀ i j, ratDigits w (G i j) ≤ ℓ)
    (hXb : ∀ v ∈ X, ∀ i, ratBits (v i) ≤ β) (hXd : ∀ v ∈ X, ∀ i, ratDigits w (v i) ≤ ℓ)
    (hrb : ratBits rho2 ≤ β) (hrd : ratDigits w rho2 ≤ ℓ) :
    ∀ z ∈ X, ∀ x' ∈ X, ratDigits w (Algorithm.corrF G rho2 z x') ≤ corrDigits n ℓ :=
  fun z hz x' hx' =>
    (sizes_corrF hw hGb hGd (hXb z hz) (hXd z hz) (hXb x' hx') (hXd x' hx') hrb hrd).2

/-- **Sizes of the threshold.** With input bounds `β`, `ℓ`, `thresholdF G X rho2` (a correlation
of two points, or `0`) has at most `corrBits n β` bits and `corrDigits n ℓ` digits. -/
theorem sizes_thresholdF {w : ℕ} (hw : 2 ≤ w) {n : ℕ} {G : Matrix (Fin n) (Fin n) ℚ}
    {X : List (Algorithm.Vec n)} {rho2 : ℚ} {β ℓ : ℕ}
    (hGb : ∀ i j, ratBits (G i j) ≤ β) (hGd : ∀ i j, ratDigits w (G i j) ≤ ℓ)
    (hXb : ∀ v ∈ X, ∀ i, ratBits (v i) ≤ β) (hXd : ∀ v ∈ X, ∀ i, ratDigits w (v i) ≤ ℓ)
    (hrb : ratBits rho2 ≤ β) (hrd : ratDigits w rho2 ≤ ℓ) :
    ratBits (Algorithm.thresholdF G X rho2) ≤ corrBits n β ∧
      ratDigits w (Algorithm.thresholdF G X rho2) ≤ corrDigits n ℓ := by
  unfold Algorithm.thresholdF
  rcases h : (Algorithm.thresholdCandidatesF G X rho2).max? with _ | m
  · rw [Option.getD_none]
    obtain ⟨h₁, h₂⟩ := Proj.sizes_zero (w := w) hw
    have h₃ : 3 ≤ Proj.formBits n β := by unfold Proj.formBits; omega
    have h₄ : 2 ≤ Proj.formDigits n ℓ := by unfold Proj.formDigits; omega
    unfold corrBits corrDigits
    omega
  · rw [Option.getD_some]
    obtain ⟨hm, -⟩ := List.max?_eq_some_iff.1 h
    obtain ⟨z, hz, x', hx', -, rfl, -⟩ := Algorithm.mem_thresholdCandidatesF.1 hm
    exact sizes_corrF hw hGb hGd (hXb z hz) (hXd z hz) (hXb x' hx') (hXd x' hx') hrb hrd

/-- A copy of the two pointer cells of a rational below `f` into `f`, `f + 1`. -/
theorem ratAt_copy_ptrs {w : ℕ} {m m' : ℕ → ℕ} {p f F : ℕ} {q : ℚ} (h : RatAt w m p q f)
    (h₀ : m' f = m p) (h₁ : m' (f + 1) = m (p + 1)) (hm : ∀ a < f, m' a = m a)
    (hF : f + 2 ≤ F) : RatAt w m' f q F := by
  obtain ⟨-, hn, hd⟩ := h
  exact ⟨by omega, by rw [h₀]; exact (hn.mono_mem hm).mono (by omega),
    by rw [h₁]; exact (hd.mono_mem hm).mono (by omega)⟩

namespace ThresholdW

/-- The length of `ShellQuotaW` (bank register `ShellQuotaW.len`). -/
abbrev qLen : Fin 122 := 0
/-- The result of `ShellQuotaW` (bank register `ShellQuotaW.res`). -/
abbrev qRes : Fin 122 := 1
/-- The first operand of `RatCmp` (bank register `RatArith.pa`). -/
abbrev rPa : Fin 122 := 57
/-- The second operand of `RatCmp` (bank register `RatArith.pb`). -/
abbrev rPb : Fin 122 := 58
/-- The radix of `RatCmp` (bank register `RatArith.beta`). -/
abbrev rBeta : Fin 122 := 59
/-- The frontier of `RatCmp` (bank register `RatArith.frontier`). -/
abbrev rFrontier : Fin 122 := 61
/-- The order code of `RatCmp` (bank register `RatArith.ord`). -/
abbrev rOrd : Fin 122 := 64
/-- The first operand of `VecEqW` (bank register `VecEqW.pa`). -/
abbrev ePa : Fin 122 := 77
/-- The second operand of `VecEqW` (bank register `VecEqW.pb`). -/
abbrev ePb : Fin 122 := 78
/-- The radix of `VecEqW` (bank register `VecEqW.beta`). -/
abbrev eBeta : Fin 122 := 79
/-- The frontier of `VecEqW` (bank register `VecEqW.frontier`). -/
abbrev eFrontier : Fin 122 := 80
/-- The flag of `VecEqW` (bank register `VecEqW.flag`). -/
abbrev eFlag : Fin 122 := 81
/-- The point list of `NeighborCountW` (bank register `FilterW.pv`). -/
abbrev nPv : Fin 122 := 87
/-- The correlation table of `NeighborCountW` (bank register `FilterW.pt`). -/
abbrev nPt : Fin 122 := 88
/-- The first operand of `NeighborCountW` (bank register `FilterW.pa`). -/
abbrev nPa : Fin 122 := 89
/-- The pivot index of `NeighborCountW` (bank register `FilterW.piv`). -/
abbrev nPiv : Fin 122 := 90
/-- The radix of `NeighborCountW` (bank register `FilterW.beta`). -/
abbrev nBeta : Fin 122 := 92
/-- The frontier of `NeighborCountW` (bank register `FilterW.frontier`). -/
abbrev nFrontier : Fin 122 := 93
/-- The count of `NeighborCountW` (bank register `FilterW.cnt`). -/
abbrev nCnt : Fin 122 := 99
/-- Address of the point list `X` (preserved). -/
abbrev pv : Fin 122 := 104
/-- Address of the correlation table of `X` (preserved). -/
abbrev pt : Fin 122 := 105
/-- The radix (preserved). -/
abbrev beta : Fin 122 := 106
/-- The frontier. -/
abbrev frontier : Fin 122 := 107
/-- The result: the address of the output, the initial frontier. -/
abbrev res : Fin 122 := 108
/-- Constant one. -/
abbrev one : Fin 122 := 109
/-- Constant two. -/
abbrev two : Fin 122 := 110
/-- Constant zero. -/
abbrev zero : Fin 122 := 111
/-- The number `A` of points. -/
abbrev dim : Fin 122 := 112
/-- The number `A²` of pairs. -/
abbrev cntE : Fin 122 := 113
/-- The loop index. -/
abbrev idx : Fin 122 := 114
/-- The neighbor quota `B = shellQuotaF X`. -/
abbrev quota : Fin 122 := 115
/-- `1` once a candidate has been seen, else `0`. -/
abbrev found : Fin 122 := 116
/-- The pointer to the greatest candidate seen. -/
abbrev best : Fin 122 := 117
/-- The pointer to the current entry `t(X[i], X[j])`. -/
abbrev cur : Fin 122 := 118
/-- Scratch. -/
abbrev t : Fin 122 := 119
/-- Scratch. -/
abbrev s : Fin 122 := 120
/-- Scratch. -/
abbrev u : Fin 122 := 121

/-- The candidate test of the pair `(i, j) = (e / A, e % A)`: `u = 1` iff `X[j] ≠ X[i]` and
`B ≤ n_{X[i]}(t(X[i], X[j]))`; `cur` points to `t(X[i], X[j])`. -/
def test : Code .standard 122 := ram[
  t ← idx / dim; s ← idx % dim;
  u ← pt + two; u ← u + idx; cur ← *u;
  u ← pv + two; u ← u + t; u ← *u; ePb ← u;
  u ← pv + two; u ← u + s; u ← *u; ePa ← u;
  eBeta ← beta; eFrontier ← frontier;
  ⟪VecEqW.program.rename (natBank (by norm_num))⟫;
  u ← eFlag;
  if u = one then [ u ← zero ] else [
    nPv ← pv; nPt ← pt; nPa ← cur; nPiv ← t; nBeta ← beta; nFrontier ← frontier;
    ⟪NeighborCountW.program.rename (natBank (by norm_num))⟫;
    u ← nCnt;
    if u < quota then [ u ← zero ] else [ u ← one ] ] ]

/-- The update of the running maximum by the candidate at `cur`. -/
def update : Code .standard 122 := ram[
  if found = one then [
    rPa ← cur; rPb ← best; rBeta ← beta; rFrontier ← frontier;
    ⟪RatCmp.program.rename (natBank (by norm_num))⟫;
    u ← rOrd;
    if u = two then [ best ← cur ] else [ u ← u ] ]
  else [ best ← cur; found ← one ] ]

/-- One round: the test, and the update for a candidate. -/
def body : Code .standard 122 := ram[
  ⟪test⟫;
  if u = one then [ ⟪update⟫ ] else [ u ← u ];
  idx ← idx + one ]

/-- **The threshold** `s_h(X)` (Eq. (6)): the quota (`ShellQuotaW`), the running maximum of the
candidates over all pairs `(i, j)`, and its two pointer cells copied to the frontier (or the
rational `0` if there is no candidate). -/
def program : Code .standard 122 := ram[
  one ← #1; two ← #2; zero ← #0; dim ← *pv; res ← frontier;
  qLen ← dim;
  ⟪ShellQuotaW.program.rename (natBank (by norm_num))⟫;
  quota ← qRes; cntE ← dim * dim; found ← #0; best ← #0; idx ← #0;
  while idx < cntE do [ ⟪body⟫ ];
  if found = one then [
    u ← *best; *res ← u; u ← best + one; u ← *u; t ← res + one; *t ← u;
    t ← res + two; frontier ← t ]
  else [
    t ← res + one; s ← t + one; *res ← s; s ← s + one; s ← s + one; *t ← s;
    t ← t + one; *t ← zero; t ← t + one; *t ← zero; t ← t + one; *t ← one;
    t ← t + one; *t ← one; t ← t + one; frontier ← t ] ]

/-- The instruction bound of the test. -/
def testTime (n k ℓ L : ℕ) : ℕ := VecEqW.time n ℓ + NeighborCountW.time n k ℓ L + 30

/-- The instruction bound of the update. -/
def updateTime (L : ℕ) : ℕ := RatCmp.time (2 * L) + 10

/-- The instruction bound of one round. -/
def bodyTime (n k ℓ L : ℕ) : ℕ := testTime n k ℓ L + updateTime L + 5

/-- The instruction bound. -/
def time (n k ℓ L : ℕ) : ℕ := k * k * (bodyTime n k ℓ L + 2) + ShellQuotaW.time k + 40

/-- The cells used at the frontier. -/
def alloc (k ℓ L : ℕ) : ℕ := 6 + VecEqW.alloc ℓ + FilterW.alloc k ℓ L + RatCmp.alloc (2 * L)

/-- **The candidate test.** -/
theorem test_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 122) {n : ℕ} {G : Matrix (Fin n) (Fin n) ℚ}
    {X : List (Algorithm.Vec n)} {rho2 : ℚ} {f pV pT ℓ L e : ℕ}
    (hpv : VecListAt w x.mem pV X.get f)
    (hpt : RatTableAt w x.mem pT (corrTable G X rho2) f)
    (hXd : ∀ v ∈ X, ∀ k, ratDigits w (v k) ≤ ℓ)
    (hTd : ∀ z ∈ X, ∀ x' ∈ X, ratDigits w (Algorithm.corrF G rho2 z x') ≤ L)
    (hfit : Fits w (f + alloc X.length ℓ L)) (he : e < X.length * X.length)
    (hidx : x.regs idx = e) (hdim : x.regs dim = X.length) (hpv' : x.regs pv = pV)
    (hpt' : x.regs pt = pT) (hbeta : x.regs beta = radix w) (hfr : x.regs frontier = f)
    (hone : x.regs one = 1) (htwo : x.regs two = 2) (hzero : x.regs zero = 0)
    (hq : x.regs quota = Algorithm.shellQuotaF X) :
    ∃ y, ExecWithin w test x y (testTime n X.length ℓ L) ∧
      (IsCand G X rho2 (e / X.length) (e % X.length) → y.regs u = 1) ∧
      (¬ IsCand G X rho2 (e / X.length) (e % X.length) → y.regs u = 0) ∧
      y.regs cur = x.mem (pT + 2 + e) ∧
      (∀ r : Fin 122, 104 ≤ r.val → r ≠ t → r ≠ s → r ≠ u → r ≠ cur → y.regs r = x.regs r) ∧
      (∀ a < f, y.mem a = x.mem a) := by
  have hApos : 0 < X.length := Nat.pos_of_ne_zero (by rintro h; rw [h] at he; simp at he)
  obtain ⟨i, hi⟩ : ∃ i, e / X.length = i := ⟨_, rfl⟩
  obtain ⟨j, hj⟩ : ∃ j, e % X.length = j := ⟨_, rfl⟩
  have hiA : i < X.length := hi ▸ Nat.div_lt_of_lt_mul he
  have hjA : j < X.length := hj ▸ Nat.mod_lt _ hApos
  have hije : i * X.length + j = e := by rw [← hi, ← hj]; exact Nat.div_add_mod' e X.length
  have hpvf : pV + 1 + X.length < f := hpv.1
  have hptf : pT + 2 + X.length * X.length ≤ f := hpt.2.1
  have hal : alloc X.length ℓ L =
      6 + VecEqW.alloc ℓ + FilterW.alloc X.length ℓ L + RatCmp.alloc (2 * L) := rfl
  have htt : testTime n X.length ℓ L =
      VecEqW.time n ℓ + NeighborCountW.time n X.length ℓ L + 30 := rfl
  have hfi : Fits w i := hfit.of_le (by omega)
  have hfi' : Fits w (e / X.length) := hi ▸ hfi
  have hfj : Fits w j := hfit.of_le (by omega)
  have hfj' : Fits w (e % X.length) := hj ▸ hfj
  have hf2 : Fits w (pT + 2 + e) := hfit.of_le (by omega)
  have hf3 : Fits w (pV + 2 + i) := hfit.of_le (by omega)
  have hf4 : Fits w (pV + 2 + j) := hfit.of_le (by omega)
  have hXi : VecAt w x.mem (x.mem (pV + 2 + i)) X[i] f := hpv.2.2.2 ⟨i, hiA⟩
  have hXj : VecAt w x.mem (x.mem (pV + 2 + j)) X[j] f := hpv.2.2.2 ⟨j, hjA⟩
  have hT : RatAt w x.mem (x.mem (pT + 2 + e)) (Algorithm.corrF G rho2 X[i] X[j]) f := by
    have h := hpt.2.2.2.2 i hiA j hjA
    have e₁ : pT + 2 + (i * (corrTable G X rho2).numCols + j) = pT + 2 + e := by
      show pT + 2 + (i * X.length + j) = pT + 2 + e
      omega
    rw [e₁, corrTable_entry G X rho2 hiA hjA] at h
    exact h
  unfold test
  wram_exec [hidx, hdim, hi, hj, hpt', htwo, hpv', hbeta, hfr]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have g₁ : ∀ r : Fin 122, 104 ≤ r.val → r ≠ t → r ≠ s → r ≠ u → r ≠ cur →
      x₁.regs r = x.regs r := by
    intro r hr h₁ h₂ h₃ h₄
    have n₁ : r ≠ ePa := fin_ne_of_lt hr (by decide)
    have n₂ : r ≠ ePb := fin_ne_of_lt hr (by decide)
    have n₃ : r ≠ eBeta := fin_ne_of_lt hr (by decide)
    have n₄ : r ≠ eFrontier := fin_ne_of_lt hr (by decide)
    subst hx₁; wram_simp
  have x₁cur : x₁.regs cur = x.mem (pT + 2 + e) := by subst hx₁; wram_simp
  have x₁t : x₁.regs t = i := by subst hx₁; wram_simp
  wram_call (VecEqW.exec hw (x₁.comap (natBank (k := 87) (n := 122) (by norm_num)))
    (u := X[j]) (v := X[i]) (f := f) (ℓ := ℓ)
    (by show x₁.regs eBeta = radix w; subst hx₁; wram_simp)
    (by show x₁.regs eFrontier = f; subst hx₁; wram_simp)
    (by show VecAt w x₁.mem (x₁.regs ePa) _ f
        rw [em₁, show x₁.regs ePa = x.mem (pV + 2 + j) by subst hx₁; wram_simp]
        exact hXj)
    (by show VecAt w x₁.mem (x₁.regs ePb) _ f
        rw [em₁, show x₁.regs ePb = x.mem (pV + 2 + i) by subst hx₁; wram_simp]
        exact hXi)
    (hXd _ (List.getElem_mem hjA)) (hXd _ (List.getElem_mem hiA)) (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₁ ⟨⟨hflag₁, -, hmem₁, -, -, -⟩, hout₁⟩
  have hflag : y₁.regs eFlag = if X[j] = X[i] then 1 else 0 := hflag₁
  have k₁ : ∀ r : Fin 122, 104 ≤ r.val → y₁.regs r = x₁.regs r :=
    fun r hr => hout₁ r (natBank_ne _ (by omega))
  have hm₁ : ∀ a < f, y₁.mem a = x.mem a := fun a ha => by rw [hmem₁ a ha, em₁]
  have y₁one : y₁.regs one = 1 := by
    rw [k₁ one (by decide), g₁ one (by decide) (by decide) (by decide) (by decide) (by decide),
      hone]
  have y₁zero : y₁.regs zero = 0 := by
    rw [k₁ zero (by decide),
      g₁ zero (by decide) (by decide) (by decide) (by decide) (by decide), hzero]
  have kz : ∀ r : Fin 122, 104 ≤ r.val → r ≠ t → r ≠ s → r ≠ u → r ≠ cur →
      y₁.regs r = x.regs r := fun r hr h₁ h₂ h₃ h₄ => by rw [k₁ r hr, g₁ r hr h₁ h₂ h₃ h₄]
  have y₁cur : y₁.regs cur = x.mem (pT + 2 + e) := by rw [k₁ cur (by decide), x₁cur]
  by_cases heq : X[j] = X[i]
  · have hflag' : y₁.regs eFlag = 1 := by rw [hflag, ite_eq_left heq]
    have hnc : ¬ IsCand G X rho2 (e / X.length) (e % X.length) := by
      rw [hi, hj]
      rintro ⟨_, _, hne, -⟩
      exact hne heq
    wram_exec [hflag', y₁one, y₁zero]
    refine ⟨fun hc => absurd hc hnc, fun _ => by wram_simp, by wram_simp [y₁cur],
      fun r hr h₁ h₂ h₃ h₄ => ?_, fun a ha => by wram_simp; exact hm₁ a ha⟩
    wram_simp; exact kz r hr h₁ h₂ h₃ h₄
  · have hflag' : y₁.regs eFlag ≠ 1 := by rw [hflag, ite_eq_right heq]; norm_num
    have y₁pv : y₁.regs pv = pV := by
      rw [kz pv (by decide) (by decide) (by decide) (by decide) (by decide), hpv']
    have y₁pt : y₁.regs pt = pT := by
      rw [kz pt (by decide) (by decide) (by decide) (by decide) (by decide), hpt']
    have y₁beta : y₁.regs beta = radix w := by
      rw [kz beta (by decide) (by decide) (by decide) (by decide) (by decide), hbeta]
    have y₁fr : y₁.regs frontier = f := by
      rw [kz frontier (by decide) (by decide) (by decide) (by decide) (by decide), hfr]
    have y₁t : y₁.regs t = i := by rw [k₁ t (by decide), x₁t]
    wram_exec [hflag', y₁one, y₁pv, y₁pt, y₁cur, y₁t, y₁beta, y₁fr]
    refine WP.name fun x₂ hx₂ => ?_
    have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
    have g₂ : ∀ r : Fin 122, 104 ≤ r.val → r ≠ u → x₂.regs r = y₁.regs r := by
      intro r hr hu
      have n₁ : r ≠ nPv := fin_ne_of_lt hr (by decide)
      have n₂ : r ≠ nPt := fin_ne_of_lt hr (by decide)
      have n₃ : r ≠ nPa := fin_ne_of_lt hr (by decide)
      have n₄ : r ≠ nPiv := fin_ne_of_lt hr (by decide)
      have n₅ : r ≠ nBeta := fin_ne_of_lt hr (by decide)
      have n₆ : r ≠ nFrontier := fin_ne_of_lt hr (by decide)
      subst hx₂; wram_simp
    wram_call (NeighborCountW.exec hw (x₂.comap (natBank (k := 104) (n := 122) (by norm_num)))
      (G := G) (X := X) (rho2 := rho2) (s := Algorithm.corrF G rho2 X[i] X[j]) (i := i) (f := f)
      (ℓ := ℓ) (L := L) hiA
      (by show x₂.regs nBeta = radix w; subst hx₂; wram_simp)
      (by show x₂.regs nFrontier = f; subst hx₂; wram_simp)
      (by show x₂.regs nPiv = i; subst hx₂; wram_simp)
      (by show VecListAt w x₂.mem (x₂.regs nPv) X.get f
          rw [em₂, show x₂.regs nPv = pV by subst hx₂; wram_simp]
          exact hpv.mono_mem hm₁)
      (by show RatTableAt w x₂.mem (x₂.regs nPt) _ f
          rw [em₂, show x₂.regs nPt = pT by subst hx₂; wram_simp]
          exact hpt.mono_mem hm₁)
      (by show RatAt w x₂.mem (x₂.regs nPa) _ f
          rw [em₂, show x₂.regs nPa = x.mem (pT + 2 + e) by subst hx₂; wram_simp]
          exact hT.mono_mem hm₁)
      hXd (hTd _ (List.getElem_mem hiA) _ (List.getElem_mem hjA))
      (hTd _ (List.getElem_mem hiA)) (hfit.of_le (by omega)))
      renamed (natBank_injective _) with y₂ ⟨⟨hcnt₂, -, hmem₂, -, -, -, -, -⟩, hout₂⟩
    have hcnt : y₂.regs nCnt =
        Algorithm.neighborCountF G X rho2 X[i] (Algorithm.corrF G rho2 X[i] X[j]) := hcnt₂
    have k₂ : ∀ r : Fin 122, 104 ≤ r.val → r ≠ u → y₂.regs r = y₁.regs r :=
      fun r hr hu => by rw [hout₂ r (natBank_ne _ hr), g₂ r hr hu]
    have hm₂ : ∀ a < f, y₂.mem a = x.mem a := fun a ha => by rw [hmem₂ a ha, em₂, hm₁ a ha]
    have y₂q : y₂.regs quota = Algorithm.shellQuotaF X := by
      rw [k₂ quota (by decide) (by decide), kz quota (by decide) (by decide) (by decide)
        (by decide) (by decide), hq]
    have y₂one : y₂.regs one = 1 := by rw [k₂ one (by decide) (by decide), y₁one]
    have y₂zero : y₂.regs zero = 0 := by rw [k₂ zero (by decide) (by decide), y₁zero]
    have y₂cur : y₂.regs cur = x.mem (pT + 2 + e) := by rw [k₂ cur (by decide) (by decide), y₁cur]
    by_cases hlt : Algorithm.neighborCountF G X rho2 X[i] (Algorithm.corrF G rho2 X[i] X[j]) <
        Algorithm.shellQuotaF X
    · have hnc : ¬ IsCand G X rho2 (e / X.length) (e % X.length) := by
        rw [hi, hj]
        rintro ⟨_, _, -, hq'⟩
        exact absurd hq' (not_le.2 hlt)
      wram_exec [hcnt, y₂q, hlt, y₂zero]
      refine ⟨fun hc => absurd hc hnc, fun _ => by wram_simp, by wram_simp [y₂cur],
        fun r hr h₁ h₂ h₃ h₄ => ?_, fun a ha => by wram_simp; exact hm₂ a ha⟩
      wram_simp; rw [k₂ r hr h₃]; exact kz r hr h₁ h₂ h₃ h₄
    · have hc : IsCand G X rho2 (e / X.length) (e % X.length) := by
        rw [hi, hj]
        exact ⟨hiA, hjA, heq, not_lt.1 hlt⟩
      wram_exec [hcnt, y₂q, hlt, y₂one]
      refine ⟨fun _ => by wram_simp, fun hn => absurd hc hn, by wram_simp [y₂cur],
        fun r hr h₁ h₂ h₃ h₄ => ?_, fun a ha => by wram_simp; exact hm₂ a ha⟩
      wram_simp; rw [k₂ r hr h₃]; exact kz r hr h₁ h₂ h₃ h₄

/-- The entry pointer of index `e` of the correlation table points to the entry
`(e / A, e % A)`. -/
theorem entry_ratAt {w : ℕ} {m : ℕ → ℕ} {n : ℕ} {G : Matrix (Fin n) (Fin n) ℚ}
    {X : List (Algorithm.Vec n)} {rho2 : ℚ} {f pT : ℕ}
    (hpt : RatTableAt w m pT (corrTable G X rho2) f) {e : ℕ} (he : e < X.length * X.length) :
    RatAt w m (m (pT + 2 + e)) ((corrTable G X rho2).entry (e / X.length) (e % X.length)) f := by
  have hApos : 0 < X.length := Nat.pos_of_ne_zero (by rintro h; rw [h] at he; simp at he)
  have h := hpt.2.2.2.2 (e / X.length) (Nat.div_lt_of_lt_mul he) (e % X.length)
    (Nat.mod_lt e hApos)
  have e₁ : pT + 2 + (e / X.length * (corrTable G X rho2).numCols + e % X.length) =
      pT + 2 + e := by
    show pT + 2 + (e / X.length * X.length + e % X.length) = pT + 2 + e
    rw [Nat.div_add_mod']
  rw [e₁] at h
  exact h

/-- The digits of the entries of the correlation table. -/
theorem entry_digits {w : ℕ} {n : ℕ} {G : Matrix (Fin n) (Fin n) ℚ}
    {X : List (Algorithm.Vec n)} {rho2 : ℚ} {L : ℕ}
    (hTd : ∀ z ∈ X, ∀ x' ∈ X, ratDigits w (Algorithm.corrF G rho2 z x') ≤ L) {e : ℕ}
    (he : e < X.length * X.length) :
    ratDigits w ((corrTable G X rho2).entry (e / X.length) (e % X.length)) ≤ L := by
  have hApos : 0 < X.length := Nat.pos_of_ne_zero (by rintro h; rw [h] at he; simp at he)
  have hi := Nat.div_lt_of_lt_mul he
  have hj := Nat.mod_lt e hApos
  rw [corrTable_entry G X rho2 hi hj]
  exact hTd _ (List.getElem_mem hi) _ (List.getElem_mem hj)

/-- **The update of the running maximum.** -/
theorem update_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 122) {n : ℕ}
    {G : Matrix (Fin n) (Fin n) ℚ} {X : List (Algorithm.Vec n)} {rho2 : ℚ} {f pT L e : ℕ}
    {m₀ : ℕ → ℕ}
    (hpt : RatTableAt w x.mem pT (corrTable G X rho2) f)
    (hTd : ∀ z ∈ X, ∀ x' ∈ X, ratDigits w (Algorithm.corrF G rho2 z x') ≤ L)
    (hfit : Fits w (f + RatCmp.alloc (2 * L))) (he : e < X.length * X.length)
    (hm₀ : ∀ a < f, x.mem a = m₀ a)
    (hc : IsCand G X rho2 (e / X.length) (e % X.length))
    (hms : MaxState (fun e' => IsCand G X rho2 (e' / X.length) (e' % X.length))
      (fun e' => (corrTable G X rho2).entry (e' / X.length) (e' % X.length))
      (fun e' => m₀ (pT + 2 + e')) e (x.regs found) (x.regs best))
    (hcur : x.regs cur = x.mem (pT + 2 + e)) (hbeta : x.regs beta = radix w)
    (hfr : x.regs frontier = f) (hone : x.regs one = 1) (htwo : x.regs two = 2) :
    ∃ y, ExecWithin w update x y (updateTime L) ∧
      MaxState (fun e' => IsCand G X rho2 (e' / X.length) (e' % X.length))
        (fun e' => (corrTable G X rho2).entry (e' / X.length) (e' % X.length))
        (fun e' => m₀ (pT + 2 + e')) (e + 1) (y.regs found) (y.regs best) ∧
      (∀ r : Fin 122, 104 ≤ r.val → r ≠ found → r ≠ best → r ≠ u → y.regs r = x.regs r) ∧
      (∀ a < f, y.mem a = x.mem a) := by
  have hptf : pT + 2 + X.length * X.length ≤ f := hpt.2.1
  have hut : updateTime L = RatCmp.time (2 * L) + 10 := rfl
  rcases hms with ⟨h0, hnone⟩ | ⟨h1, e', he', hc', hb, hub⟩
  · -- the first candidate
    have hf0 : x.regs found ≠ 1 := by rw [h0]; norm_num
    have h1 : Fits w 1 := fits_one (by omega)
    unfold update
    wram_exec [hf0, hone, hcur]
    refine ⟨?_, fun r hr h₁ h₂ h₃ => by wram_simp, fun a ha => by wram_simp⟩
    wram_simp
    rw [hm₀ _ (by omega)]
    exact MaxState.first (best := x.regs best) (Or.inl ⟨rfl, hnone⟩) hc
  · -- compare with the current maximum
    have hf1 : x.regs found = 1 := h1
    have hbest : x.regs best = x.mem (pT + 2 + e') := by rw [hb, hm₀ _ (by omega)]
    have hd := entry_digits hTd he
    have hd' := entry_digits hTd (show e' < X.length * X.length by omega)
    have htm := ratCmp_time_mono (show
      ratDigits w ((corrTable G X rho2).entry (e / X.length) (e % X.length)) +
        ratDigits w ((corrTable G X rho2).entry (e' / X.length) (e' % X.length)) ≤ 2 * L by
      omega)
    have ham := ratCmp_alloc_mono (show
      ratDigits w ((corrTable G X rho2).entry (e / X.length) (e % X.length)) +
        ratDigits w ((corrTable G X rho2).entry (e' / X.length) (e' % X.length)) ≤ 2 * L by
      omega)
    unfold update
    wram_exec [hf1, hone, hcur, hbest, hbeta, hfr]
    refine WP.name fun x₁ hx₁ => ?_
    have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
    have g₁ : ∀ r : Fin 122, 104 ≤ r.val → x₁.regs r = x.regs r := by
      intro r hr
      have n₁ : r ≠ rPa := fin_ne_of_lt hr (by decide)
      have n₂ : r ≠ rPb := fin_ne_of_lt hr (by decide)
      have n₃ : r ≠ rBeta := fin_ne_of_lt hr (by decide)
      have n₄ : r ≠ rFrontier := fin_ne_of_lt hr (by decide)
      subst hx₁; wram_simp
    wram_call (RatCmp.exec hw (x₁.comap (natBank (k := 77) (n := 122) (by norm_num)))
      (q₁ := (corrTable G X rho2).entry (e / X.length) (e % X.length))
      (q₂ := (corrTable G X rho2).entry (e' / X.length) (e' % X.length)) (f := f)
      (by show x₁.regs rBeta = radix w; subst hx₁; wram_simp)
      (by show x₁.regs rFrontier = f; subst hx₁; wram_simp)
      (by show RatAt w x₁.mem (x₁.regs rPa) _ f
          rw [em₁, show x₁.regs rPa = x.mem (pT + 2 + e) by subst hx₁; wram_simp]
          exact entry_ratAt hpt he)
      (by show RatAt w x₁.mem (x₁.regs rPb) _ f
          rw [em₁, show x₁.regs rPb = x.mem (pT + 2 + e') by subst hx₁; wram_simp]
          exact entry_ratAt hpt (by omega))
      (hfit.of_le (by omega)))
      renamed (natBank_injective _) with y₁ ⟨⟨hord₁, -, hmem₁, -, -, -⟩, hout₁⟩
    have k₁ : ∀ r : Fin 122, 104 ≤ r.val → y₁.regs r = x.regs r :=
      fun r hr => by rw [hout₁ r (natBank_ne _ (by omega)), g₁ r hr]
    have hm₁ : ∀ a < f, y₁.mem a = x.mem a := fun a ha => by rw [hmem₁ a ha, em₁]
    have y₁two : y₁.regs two = 2 := by rw [k₁ two (by decide), htwo]
    have y₁cur : y₁.regs cur = x.mem (pT + 2 + e) := by rw [k₁ cur (by decide), hcur]
    by_cases hgt : (corrTable G X rho2).entry (e' / X.length) (e' % X.length) <
        (corrTable G X rho2).entry (e / X.length) (e % X.length)
    · have hord : y₁.regs rOrd = 2 := by
        rw [show y₁.regs rOrd = _ from hord₁, ite_eq_right (not_lt.2 hgt.le),
          ite_eq_right (ne_of_gt hgt)]
      wram_exec [hord, y₁two, y₁cur]
      refine ⟨?_, fun r hr h₁ h₂ h₃ => by wram_simp; exact k₁ r hr,
        fun a ha => by wram_simp; exact hm₁ a ha⟩
      wram_simp
      rw [k₁ found (by decide), hf1, hm₀ _ (by omega)]
      exact MaxState.better hub hc hgt
    · have hord : y₁.regs rOrd ≠ 2 := by
        rw [show y₁.regs rOrd = _ from hord₁]
        split_ifs with h₁ h₂
        · norm_num
        · norm_num
        · exact absurd (lt_of_le_of_ne (not_lt.1 h₁) (Ne.symm h₂)) hgt
      wram_exec [hord, y₁two]
      refine ⟨?_, fun r hr h₁ h₂ h₃ => by wram_simp; exact k₁ r hr,
        fun a ha => by wram_simp; exact hm₁ a ha⟩
      wram_simp
      rw [k₁ found (by decide), k₁ best (by decide), hf1]
      exact MaxState.notBetter he' hc' hb hub (not_lt.1 hgt)

/-- The invariant of the loop after `e` rounds. -/
def Inv (w : ℕ) (x : Data 122) {n : ℕ} (G : Matrix (Fin n) (Fin n) ℚ)
    (X : List (Algorithm.Vec n)) (rho2 : ℚ) (f pV pT e : ℕ) (y : Data 122) : Prop :=
  y.regs pv = pV ∧ y.regs pt = pT ∧ y.regs beta = radix w ∧ y.regs frontier = f ∧
    y.regs res = f ∧ y.regs one = 1 ∧ y.regs two = 2 ∧ y.regs zero = 0 ∧
    y.regs dim = X.length ∧ y.regs cntE = X.length * X.length ∧
    y.regs quota = Algorithm.shellQuotaF X ∧
    MaxState (fun e' => IsCand G X rho2 (e' / X.length) (e' % X.length))
      (fun e' => (corrTable G X rho2).entry (e' / X.length) (e' % X.length))
      (fun e' => x.mem (pT + 2 + e')) e (y.regs found) (y.regs best) ∧
    (∀ a < f, y.mem a = x.mem a)

/-- **One round** of the threshold loop. -/
theorem body_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 122) {n : ℕ} {G : Matrix (Fin n) (Fin n) ℚ}
    {X : List (Algorithm.Vec n)} {rho2 : ℚ} {f pV pT ℓ L : ℕ}
    (hpv : VecListAt w x.mem pV X.get f)
    (hpt : RatTableAt w x.mem pT (corrTable G X rho2) f)
    (hXd : ∀ v ∈ X, ∀ k, ratDigits w (v k) ≤ ℓ)
    (hTd : ∀ z ∈ X, ∀ x' ∈ X, ratDigits w (Algorithm.corrF G rho2 z x') ≤ L)
    (hfit : Fits w (f + alloc X.length ℓ L)) (y : Data 122)
    (hy : Inv w x G X rho2 f pV pT (y.regs idx) y) (hlt : y.regs idx < X.length * X.length) :
    ∃ y', ExecWithin w body y y' (bodyTime n X.length ℓ L) ∧
      Inv w x G X rho2 f pV pT (y.regs idx + 1) y' ∧ y'.regs idx = y.regs idx + 1 := by
  obtain ⟨e, he⟩ : ∃ e, y.regs idx = e := ⟨_, rfl⟩
  rw [he] at hy hlt ⊢
  obtain ⟨g_pv, g_pt, g_beta, g_fr, g_res, g_one, g_two, g_zero, g_dim, g_cntE, g_q, g_ms,
    g_mem⟩ := hy
  have hbt : bodyTime n X.length ℓ L = testTime n X.length ℓ L + updateTime L + 5 := rfl
  have hal : alloc X.length ℓ L =
      6 + VecEqW.alloc ℓ + FilterW.alloc X.length ℓ L + RatCmp.alloc (2 * L) := rfl
  have hptf : pT + 2 + X.length * X.length ≤ f := hpt.2.1
  have h1 : Fits w 1 := fits_one (by omega)
  have hfe : Fits w (e + 1) := hfit.of_le (by omega)
  unfold body
  refine WP.exists_execWithin (WP.seq ?_)
  wram_call (test_exec hw y (hpv.mono_mem g_mem) (hpt.mono_mem g_mem) hXd hTd hfit hlt he g_dim
    g_pv g_pt g_beta g_fr g_one g_two g_zero g_q) with y₁ ⟨hu₁, hu₀, hcur₁, hregs₁, hmem₁⟩
  have kk : ∀ r : Fin 122, 104 ≤ r.val → r ≠ t → r ≠ s → r ≠ u → r ≠ cur →
      y₁.regs r = y.regs r := hregs₁
  have y₁one : y₁.regs one = 1 := by
    rw [kk one (by decide) (by decide) (by decide) (by decide) (by decide), g_one]
  have y₁idx : y₁.regs idx = e := by
    rw [kk idx (by decide) (by decide) (by decide) (by decide) (by decide), he]
  have hm₁ : ∀ a < f, y₁.mem a = x.mem a := fun a ha => by rw [hmem₁ a ha, g_mem a ha]
  have hcur : y₁.regs cur = y₁.mem (pT + 2 + e) := by
    rw [hcur₁, hm₁ _ (by omega), g_mem _ (by omega)]
  by_cases hc : IsCand G X rho2 (e / X.length) (e % X.length)
  · have hu : y₁.regs u = 1 := hu₁ hc
    wram_exec [hu, y₁one]
    refine WP.name fun x₂ hx₂ => ?_
    have ex : x₂ = y₁ := hx₂
    subst ex
    wram_call (update_exec hw x₂ (m₀ := x.mem) (L := L)
      ((hpt.mono_mem g_mem).mono_mem fun a ha => by rw [hmem₁ a ha]) hTd
      (hfit.of_le (by omega)) hlt hm₁ hc
      (by rw [kk found (by decide) (by decide) (by decide) (by decide) (by decide),
        kk best (by decide) (by decide) (by decide) (by decide) (by decide)]; exact g_ms)
      hcur
      (by rw [kk beta (by decide) (by decide) (by decide) (by decide) (by decide), g_beta])
      (by rw [kk frontier (by decide) (by decide) (by decide) (by decide) (by decide), g_fr])
      y₁one
      (by rw [kk two (by decide) (by decide) (by decide) (by decide) (by decide), g_two]))
      with y₂ ⟨hms₂, hregs₂, hmem₂⟩
    have k₂ : ∀ r : Fin 122, 104 ≤ r.val → r ≠ found → r ≠ best → r ≠ u → r ≠ t → r ≠ s →
        r ≠ cur → y₂.regs r = y.regs r := fun r hr h₁ h₂ h₃ h₄ h₅ h₆ => by
      rw [hregs₂ r hr h₁ h₂ h₃, kk r hr h₄ h₅ h₃ h₆]
    have y₂idx : y₂.regs idx = e := by
      rw [k₂ idx (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide), he]
    have y₂one : y₂.regs one = 1 := by
      rw [k₂ one (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide), g_one]
    wram_exec [y₂idx, y₂one]
    unfold Inv
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun a ha => ?_⟩, by wram_simp⟩
    · wram_simp; rw [k₂ pv (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide), g_pv]
    · wram_simp; rw [k₂ pt (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide), g_pt]
    · wram_simp; rw [k₂ beta (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide), g_beta]
    · wram_simp; rw [k₂ frontier (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide), g_fr]
    · wram_simp; rw [k₂ res (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide), g_res]
    · wram_simp; exact y₂one
    · wram_simp; rw [k₂ two (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide), g_two]
    · wram_simp; rw [k₂ zero (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide), g_zero]
    · wram_simp; rw [k₂ dim (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide), g_dim]
    · wram_simp; rw [k₂ cntE (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide), g_cntE]
    · wram_simp; rw [k₂ quota (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide), g_q]
    · wram_simp; exact hms₂
    · wram_simp; rw [hmem₂ a ha]; exact hm₁ a ha
  · have hu : y₁.regs u ≠ 1 := by rw [hu₀ hc]; norm_num
    wram_exec [hu, y₁one, y₁idx]
    unfold Inv
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun a ha => ?_⟩, by wram_simp⟩
    · wram_simp; rw [kk pv (by decide) (by decide) (by decide) (by decide) (by decide), g_pv]
    · wram_simp; rw [kk pt (by decide) (by decide) (by decide) (by decide) (by decide), g_pt]
    · wram_simp; rw [kk beta (by decide) (by decide) (by decide) (by decide) (by decide), g_beta]
    · wram_simp; rw [kk frontier (by decide) (by decide) (by decide) (by decide) (by decide),
        g_fr]
    · wram_simp; rw [kk res (by decide) (by decide) (by decide) (by decide) (by decide), g_res]
    · wram_simp; exact y₁one
    · wram_simp; rw [kk two (by decide) (by decide) (by decide) (by decide) (by decide), g_two]
    · wram_simp; rw [kk zero (by decide) (by decide) (by decide) (by decide) (by decide), g_zero]
    · wram_simp; rw [kk dim (by decide) (by decide) (by decide) (by decide) (by decide), g_dim]
    · wram_simp; rw [kk cntE (by decide) (by decide) (by decide) (by decide) (by decide), g_cntE]
    · wram_simp; rw [kk quota (by decide) (by decide) (by decide) (by decide) (by decide), g_q]
    · wram_simp
      rw [kk found (by decide) (by decide) (by decide) (by decide) (by decide),
        kk best (by decide) (by decide) (by decide) (by decide) (by decide)]
      exact g_ms.skip hc
    · wram_simp; exact hm₁ a ha

/-- **Threshold, Eq. (6).** For `w ≥ 2`, the point list `X` at `pv` and its correlation table at
`pt`, below the frontier `f`, the program writes `thresholdF G X rho2` at `f` (`RatAt`; its
numerator and denominator are those of the table entry, or a fresh `0`), with the frontier at most
`f + 6`, within `time n k ℓ L` instructions. Memory below `f` is unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 122) {n : ℕ} {G : Matrix (Fin n) (Fin n) ℚ}
    {X : List (Algorithm.Vec n)} {rho2 : ℚ} {f ℓ L : ℕ}
    (hbeta : x.regs beta = radix w) (hf : x.regs frontier = f)
    (hpv : VecListAt w x.mem (x.regs pv) X.get f)
    (hpt : RatTableAt w x.mem (x.regs pt) (corrTable G X rho2) f)
    (hXd : ∀ v ∈ X, ∀ k, ratDigits w (v k) ≤ ℓ)
    (hTd : ∀ z ∈ X, ∀ x' ∈ X, ratDigits w (Algorithm.corrF G rho2 z x') ≤ L)
    (hfit : Fits w (f + alloc X.length ℓ L)) :
    ∃ y, ExecWithin w program x y (time n X.length ℓ L) ∧
      y.regs res = f ∧ RatAt w y.mem f (Algorithm.thresholdF G X rho2) (y.regs frontier) ∧
      y.regs frontier ≤ f + 6 ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs beta = radix w ∧ y.regs pv = x.regs pv ∧ y.regs pt = x.regs pt := by
  obtain ⟨pV, hpV⟩ : ∃ p, x.regs pv = p := ⟨_, rfl⟩
  obtain ⟨pT, hpT⟩ : ∃ p, x.regs pt = p := ⟨_, rfl⟩
  rw [hpV] at hpv
  rw [hpT] at hpt
  have hpv' := hpv
  obtain ⟨hpvf, hA, hn, -⟩ := hpv'
  have hptf : pT + 2 + X.length * X.length ≤ f := hpt.2.1
  have hal : alloc X.length ℓ L =
      6 + VecEqW.alloc ℓ + FilterW.alloc X.length ℓ L + RatCmp.alloc (2 * L) := rfl
  have h1 : Fits w 1 := fits_one (by omega)
  have h2 : Fits w 2 := (fits_self w).of_le hw
  have hAA : Fits w (X.length * X.length) := hfit.of_le (by omega)
  unfold program
  wram_exec [hpV, hA, hf]
  refine WP.name fun x₁ hx₁ => ?_
  wram_call (ShellQuotaW.exec hw (x₁.comap (natBank (k := 9) (n := 122) (by norm_num)))
    (A := X.length) (by show x₁.regs qLen = X.length; subst hx₁; wram_simp)
    (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₁ ⟨⟨hq₁, hm₁, -⟩, hout₁⟩
  have hq₁' : y₁.regs qRes = Algorithm.shellQuotaF X := hq₁
  have k₁ : ∀ r : Fin 122, 9 ≤ r.val → y₁.regs r = x₁.regs r :=
    fun r hr => hout₁ r (natBank_ne _ hr)
  have hm₁' : y₁.mem = x₁.mem := hm₁
  have y₁dim : y₁.regs dim = X.length := by
    rw [k₁ dim (by decide)]; subst hx₁; wram_simp
  wram_exec [hq₁', y₁dim]
  refine WP.name fun x₀ hx₀ => ?_
  have hx₀i : x₀.regs idx = 0 := by subst hx₀; wram_simp
  have hx₀P : Inv w x G X rho2 f pV pT (x₀.regs idx) x₀ := by
    rw [hx₀i]
    unfold Inv
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by subst hx₀; wram_simp,
      by subst hx₀; wram_simp, Or.inl ⟨by subst hx₀; wram_simp,
        fun e' he' => absurd he' (Nat.not_lt_zero _)⟩, fun a ha => ?_⟩
    · subst hx₀; wram_simp; rw [k₁ pv (by decide)]; subst hx₁; wram_simp [hpV]
    · subst hx₀; wram_simp; rw [k₁ pt (by decide)]; subst hx₁; wram_simp [hpT]
    · subst hx₀; wram_simp; rw [k₁ beta (by decide)]; subst hx₁; wram_simp [hbeta]
    · subst hx₀; wram_simp; rw [k₁ frontier (by decide)]; subst hx₁; wram_simp [hf]
    · subst hx₀; wram_simp; rw [k₁ res (by decide)]; subst hx₁; wram_simp [hf]
    · subst hx₀; wram_simp; rw [k₁ one (by decide)]; subst hx₁; wram_simp
    · subst hx₀; wram_simp; rw [k₁ two (by decide)]; subst hx₁; wram_simp
    · subst hx₀; wram_simp; rw [k₁ zero (by decide)]; subst hx₁; wram_simp
    · subst hx₀; wram_simp; exact y₁dim
    · subst hx₀; wram_simp; rw [hm₁']; subst hx₁; wram_simp
  obtain ⟨y, hrun, hPy, -⟩ := ExecWithin.loop_count (index := idx) (limit := cntE)
    (N := X.length * X.length) (body := body) (Inv w x G X rho2 f pV pT)
    (fun y hy => hy.2.2.2.2.2.2.2.2.2.1)
    (body_exec hw x hpv hpt hXd hTd hfit) (by omega) hx₀P
  rw [hx₀i, Nat.sub_zero] at hrun
  obtain ⟨g_pv, g_pt, g_beta, g_fr, g_res, g_one, g_two, g_zero, -, -, -, g_ms, g_mem⟩ := hPy
  refine WP.of_execWithin hrun ?_
  have hT : time n X.length ℓ L =
      X.length * X.length * (bodyTime n X.length ℓ L + 2) + ShellQuotaW.time X.length + 40 :=
    rfl
  rcases g_ms with ⟨h0, hnone⟩ | ⟨h1', e', he', hc', hb, hub⟩
  · -- no candidate: the rational `0`
    have hth : Algorithm.thresholdF G X rho2 = 0 := thresholdF_of_forall_not hnone
    have hf0 : y.regs found ≠ 1 := by rw [h0]; norm_num
    have hf6 : Fits w (f + 6) := hfit.of_le (by omega)
    wram_exec [hf0, g_one, g_res, g_zero]
    refine ⟨by wram_simp [g_res], ?_, by wram_simp; omega, fun a ha => ?_,
      by wram_simp [g_beta], by wram_simp [g_pv, hpV], by wram_simp [g_pt, hpT]⟩
    · rw [hth]
      refine RatVec.ratAt_zero hw ?_ ?_ ?_ ?_ ?_ ?_ ?_
      all_goals wram_simp
      omega
    · wram_simp; exact g_mem a ha
  · -- the greatest candidate: its two pointer cells
    have hth : Algorithm.thresholdF G X rho2 =
        (corrTable G X rho2).entry (e' / X.length) (e' % X.length) :=
      thresholdF_of_greatest hc' fun e'' he'' hc'' => hub e'' he'' hc''
    have hf1 : y.regs found = 1 := h1'
    have hR := entry_ratAt hpt he'
    have hRp : x.mem (pT + 2 + e') + 1 < f := hR.1
    have hrd₁ : y.mem (x.mem (pT + 2 + e')) = x.mem (x.mem (pT + 2 + e')) := g_mem _ (by omega)
    have hrd₂ : y.mem (x.mem (pT + 2 + e') + 1) = x.mem (x.mem (pT + 2 + e') + 1) :=
      g_mem _ hRp
    have hf2' : Fits w (f + 2) := hfit.of_le (by omega)
    have hfp : Fits w (x.mem (pT + 2 + e') + 1) := hfit.of_le (by omega)
    wram_exec [hf1, g_one, hb, g_res, g_two, hrd₁, hrd₂]
    refine ⟨by wram_simp [g_res], ?_, by wram_simp; omega, fun a ha => ?_,
      by wram_simp [g_beta], by wram_simp [g_pv, hpV], by wram_simp [g_pt, hpT]⟩
    · rw [hth]
      refine ratAt_copy_ptrs hR ?_ ?_ (fun a ha => ?_) ?_
      · wram_simp
      · wram_simp
      · wram_simp; exact g_mem a ha
      · wram_simp; omega
    · wram_simp; exact g_mem a ha

/-- **Threshold on renamed registers.** -/
theorem exec_rename {r w : ℕ} (g : Fin 122 → Fin r) (hg : g.Injective) (hw : 2 ≤ w)
    (x : Data r) {n : ℕ} {G : Matrix (Fin n) (Fin n) ℚ}
    {X : List (Algorithm.Vec n)} {rho2 : ℚ} {f ℓ L : ℕ}
    (hbeta : x.regs (g beta) = radix w) (hf : x.regs (g frontier) = f)
    (hpv : VecListAt w x.mem (x.regs (g pv)) X.get f)
    (hpt : RatTableAt w x.mem (x.regs (g pt)) (corrTable G X rho2) f)
    (hXd : ∀ v ∈ X, ∀ k, ratDigits w (v k) ≤ ℓ)
    (hTd : ∀ z ∈ X, ∀ x' ∈ X, ratDigits w (Algorithm.corrF G rho2 z x') ≤ L)
    (hfit : Fits w (f + alloc X.length ℓ L)) :
    ∃ y, ExecWithin w (program.rename g) x y (time n X.length ℓ L) ∧
      y.regs (g res) = f ∧
      RatAt w y.mem f (Algorithm.thresholdF G X rho2) (y.regs (g frontier)) ∧
      y.regs (g frontier) ≤ f + 6 ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs (g beta) = radix w ∧ y.regs (g pv) = x.regs (g pv) ∧
      y.regs (g pt) = x.regs (g pt) ∧ ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hbeta hf hpv hpt hXd hTd hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, hframe⟩

end ThresholdW

/-! ### The levels of a pivot (Step 5) -/

/-- Membership of the first `j + 1` entries. -/
theorem exists_lt_succ_iff {k : ℕ} {v : Fin k → ℚ} {q : ℚ} {j : ℕ} (hj : j < k) :
    (∃ c : Fin k, (c : ℕ) < j + 1 ∧ v c = q) ↔
      (∃ c : Fin k, (c : ℕ) < j ∧ v c = q) ∨ v ⟨j, hj⟩ = q := by
  constructor
  · rintro ⟨c, hc, hv⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hc with h | h
    · exact Or.inl ⟨c, h, hv⟩
    · have e : c = ⟨j, hj⟩ := Fin.ext h
      exact Or.inr (e ▸ hv)
  · rintro (⟨c, hc, hv⟩ | hv)
    · exact ⟨c, by omega, hv⟩
    · exact ⟨⟨j, hj⟩, by simp, hv⟩

namespace MemQW

/-- The first operand of `RatCmp` (bank register `RatArith.pa`). -/
abbrev rPa : Fin 87 := 57
/-- The second operand of `RatCmp` (bank register `RatArith.pb`). -/
abbrev rPb : Fin 87 := 58
/-- The radix of `RatCmp` (bank register `RatArith.beta`). -/
abbrev rBeta : Fin 87 := 59
/-- The frontier of `RatCmp` (bank register `RatArith.frontier`). -/
abbrev rFrontier : Fin 87 := 61
/-- The order code of `RatCmp` (bank register `RatArith.ord`). -/
abbrev rOrd : Fin 87 := 64
/-- Address `p` of the pointer array, whose cell `p + 1 + c` points to the entry `c` (preserved). -/
abbrev pa : Fin 87 := 77
/-- The length of the pointer array (preserved). -/
abbrev len : Fin 87 := 78
/-- Address of the rational `q` (preserved). -/
abbrev pq : Fin 87 := 79
/-- The radix (preserved). -/
abbrev beta : Fin 87 := 80
/-- The frontier. -/
abbrev frontier : Fin 87 := 81
/-- The result: `1` if `q` is an entry, else `0`. -/
abbrev flag : Fin 87 := 82
/-- Constant one. -/
abbrev one : Fin 87 := 83
/-- The loop index. -/
abbrev idx : Fin 87 := 84
/-- Scratch. -/
abbrev t : Fin 87 := 85
/-- Scratch. -/
abbrev s : Fin 87 := 86

/-- One round: compare the entry `c` with `q` (`RatCmp`), setting the flag if they are equal. -/
def body : Code .standard 87 := ram[
  t ← pa + one; t ← t + idx; t ← *t; rPa ← t; rPb ← pq; rBeta ← beta; rFrontier ← frontier;
  ⟪RatCmp.program.rename (natBank (by norm_num))⟫;
  t ← rOrd;
  if t = one then [ flag ← one ] else [ t ← t ];
  idx ← idx + one ]

/-- **Membership** of a rational in a pointer array, entry by entry with `RatCmp`. -/
def program : Code .standard 87 := ram[
  one ← #1; flag ← #0; idx ← #0;
  while idx < len do [ ⟪body⟫ ] ]

/-- The instruction bound, for length `k` and entries of at most `L` digits. -/
def time (k L : ℕ) : ℕ := k * (RatCmp.time (2 * L) + 15) + 5

/-- The scratch cells used at the frontier (released). -/
def alloc (L : ℕ) : ℕ := RatCmp.alloc (2 * L)

/-- The invariant of the loop after `j` rounds. -/
def Inv (w : ℕ) (x : Data 87) {k : ℕ} (v : Fin k → ℚ) (q : ℚ) (f j : ℕ) (y : Data 87) :
    Prop :=
  y.regs pa = x.regs pa ∧ y.regs len = k ∧ y.regs pq = x.regs pq ∧ y.regs beta = radix w ∧
    y.regs frontier = f ∧ y.regs one = 1 ∧
    y.regs flag = (if ∃ c : Fin k, (c : ℕ) < j ∧ v c = q then 1 else 0) ∧
    (∀ a < f, y.mem a = x.mem a)

/-- **One round** of the membership test. -/
theorem body_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 87) {k : ℕ} {v : Fin k → ℚ} {q : ℚ} {f L : ℕ}
    (hpa : RatVec.PtrsAt w x.mem (x.regs pa) v f) (hpq : RatAt w x.mem (x.regs pq) q f)
    (hvd : ∀ c, ratDigits w (v c) ≤ L) (hqd : ratDigits w q ≤ L)
    (hfit : Fits w (f + alloc L)) (y : Data 87)
    (hy : Inv w x v q f (y.regs idx) y) (hlt : y.regs idx < k) :
    ∃ z, ExecWithin w body y z (RatCmp.time (2 * L) + 13) ∧
      Inv w x v q f (y.regs idx + 1) z ∧ z.regs idx = y.regs idx + 1 := by
  obtain ⟨j, hj⟩ : ∃ j, y.regs idx = j := ⟨_, rfl⟩
  rw [hj] at hy hlt ⊢
  obtain ⟨g_pa, g_len, g_pq, g_beta, g_fr, g_one, g_flag, hmem⟩ := hy
  obtain ⟨pA, hpA⟩ : ∃ p, x.regs pa = p := ⟨_, rfl⟩
  obtain ⟨pQ, hpQ⟩ : ∃ p, x.regs pq = p := ⟨_, rfl⟩
  rw [hpA] at hpa g_pa
  rw [hpQ] at hpq g_pq
  have hpk : pA + k < f := hpa.1
  have hRv : RatAt w y.mem (y.mem (pA + 1 + j)) (v ⟨j, hlt⟩) f :=
    (hpa.mono_mem hmem).2 ⟨j, hlt⟩
  have hRq : RatAt w y.mem pQ q f := hpq.mono_mem hmem
  have htm := ratCmp_time_mono
    (show ratDigits w (v ⟨j, hlt⟩) + ratDigits w q ≤ 2 * L by have := hvd ⟨j, hlt⟩; omega)
  have ham := ratCmp_alloc_mono
    (show ratDigits w (v ⟨j, hlt⟩) + ratDigits w q ≤ 2 * L by have := hvd ⟨j, hlt⟩; omega)
  have hal : alloc L = RatCmp.alloc (2 * L) := rfl
  have h1 : Fits w 1 := fits_one (by omega)
  have hfa : Fits w (pA + 1 + j) := hfit.of_le (by omega)
  have hfj : Fits w (j + 1) := hfit.of_le (by omega)
  unfold body
  wram_exec [g_pa, g_one, hj, g_pq, g_beta, g_fr]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = y.mem := by subst hx₁; rfl
  have g₁ : ∀ r : Fin 87, 77 ≤ r.val → r ≠ t → x₁.regs r = y.regs r := by
    intro r hr h₁
    have n₁ : r ≠ rPa := fin_ne_of_lt hr (by decide)
    have n₂ : r ≠ rPb := fin_ne_of_lt hr (by decide)
    have n₃ : r ≠ rBeta := fin_ne_of_lt hr (by decide)
    have n₄ : r ≠ rFrontier := fin_ne_of_lt hr (by decide)
    subst hx₁; wram_simp
  wram_call (RatCmp.exec hw (x₁.comap (natBank (k := 77) (n := 87) (by norm_num)))
    (q₁ := v ⟨j, hlt⟩) (q₂ := q) (f := f)
    (by show x₁.regs rBeta = radix w; subst hx₁; wram_simp)
    (by show x₁.regs rFrontier = f; subst hx₁; wram_simp)
    (by show RatAt w x₁.mem (x₁.regs rPa) _ f
        rw [em₁, show x₁.regs rPa = y.mem (pA + 1 + j) by subst hx₁; wram_simp]
        exact hRv)
    (by show RatAt w x₁.mem (x₁.regs rPb) _ f
        rw [em₁, show x₁.regs rPb = pQ by subst hx₁; wram_simp]
        exact hRq)
    (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₁ ⟨⟨hord₁, -, hmem₁, -, -, -⟩, hout₁⟩
  have k₁ : ∀ r : Fin 87, 77 ≤ r.val → r ≠ t → y₁.regs r = y.regs r :=
    fun r hr h₁ => by rw [hout₁ r (natBank_ne _ hr), g₁ r hr h₁]
  have y₁one : y₁.regs one = 1 := by rw [k₁ one (by decide) (by decide), g_one]
  have y₁idx : y₁.regs idx = j := by rw [k₁ idx (by decide) (by decide), hj]
  have hm₁ : ∀ a < f, y₁.mem a = x.mem a := fun a ha => by rw [hmem₁ a ha, em₁, hmem a ha]
  have hord : y₁.regs rOrd =
      (if v ⟨j, hlt⟩ < q then 0 else if v ⟨j, hlt⟩ = q then 1 else 2) := hord₁
  have hiff := exists_lt_succ_iff (v := v) (q := q) hlt
  by_cases heq : v ⟨j, hlt⟩ = q
  · have hord' : y₁.regs rOrd = 1 := by
      rw [hord, ite_eq_right (lt_irrefl _ ∘ (heq ▸ ·)), ite_eq_left heq]
    wram_exec [hord', y₁one, y₁idx]
    unfold Inv
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, fun a ha => ?_⟩, by wram_simp⟩
    · wram_simp; rw [k₁ pa (by decide) (by decide), g_pa, hpA]
    · wram_simp; rw [k₁ len (by decide) (by decide), g_len]
    · wram_simp; rw [k₁ pq (by decide) (by decide), g_pq, hpQ]
    · wram_simp; rw [k₁ beta (by decide) (by decide), g_beta]
    · wram_simp; rw [k₁ frontier (by decide) (by decide), g_fr]
    · wram_simp; exact y₁one
    · wram_simp
      rw [ite_eq_left (hiff.2 (Or.inr heq))]
    · wram_simp; exact hm₁ a ha
  · have hord' : y₁.regs rOrd ≠ 1 := by
      rw [hord]
      split_ifs <;> simp_all
    wram_exec [hord', y₁one, y₁idx]
    unfold Inv
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, fun a ha => ?_⟩, by wram_simp⟩
    · wram_simp; rw [k₁ pa (by decide) (by decide), g_pa, hpA]
    · wram_simp; rw [k₁ len (by decide) (by decide), g_len]
    · wram_simp; rw [k₁ pq (by decide) (by decide), g_pq, hpQ]
    · wram_simp; rw [k₁ beta (by decide) (by decide), g_beta]
    · wram_simp; rw [k₁ frontier (by decide) (by decide), g_fr]
    · wram_simp; exact y₁one
    · wram_simp
      rw [k₁ flag (by decide) (by decide), g_flag]
      by_cases hP : ∃ c : Fin k, (c : ℕ) < j ∧ v c = q
      · rw [ite_eq_left hP, ite_eq_left (hiff.2 (Or.inl hP))]
      · rw [ite_eq_right hP, ite_eq_right (fun h => (hiff.1 h).elim hP heq)]
    · wram_simp; exact hm₁ a ha

/-- **Membership.** The program leaves `1` in `flag` if `q` is an entry of the pointer array and
`0` otherwise, within `time k L` instructions; memory below `f` and the frontier are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 87) {k : ℕ} {v : Fin k → ℚ} {q : ℚ} {f L : ℕ}
    (hbeta : x.regs beta = radix w) (hf : x.regs frontier = f) (hlen : x.regs len = k)
    (hpa : RatVec.PtrsAt w x.mem (x.regs pa) v f) (hpq : RatAt w x.mem (x.regs pq) q f)
    (hvd : ∀ c, ratDigits w (v c) ≤ L) (hqd : ratDigits w q ≤ L)
    (hfit : Fits w (f + alloc L)) :
    ∃ y, ExecWithin w program x y (time k L) ∧
      ((∃ c : Fin k, v c = q) → y.regs flag = 1) ∧ ((¬ ∃ c : Fin k, v c = q) → y.regs flag = 0) ∧
      y.regs frontier = f ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs beta = radix w ∧ y.regs pa = x.regs pa ∧ y.regs pq = x.regs pq ∧
      y.regs len = k := by
  have h1 : Fits w 1 := fits_one (by omega)
  unfold program
  wram_exec []
  refine WP.name fun x₀ hx₀ => ?_
  have hx₀i : x₀.regs idx = 0 := by subst hx₀; wram_simp
  have hx₀P : Inv w x v q f (x₀.regs idx) x₀ := by
    rw [hx₀i]
    unfold Inv
    refine ⟨by subst hx₀; wram_simp, by subst hx₀; wram_simp [hlen], by subst hx₀; wram_simp,
      by subst hx₀; wram_simp [hbeta], by subst hx₀; wram_simp [hf], by subst hx₀; wram_simp,
      ?_, fun a ha => by subst hx₀; wram_simp⟩
    rw [ite_eq_right (fun ⟨c, hc, _⟩ => absurd hc (Nat.not_lt_zero _))]
    subst hx₀; wram_simp
  obtain ⟨y, hrun, hPy, -⟩ := ExecWithin.loop_count (index := idx) (limit := len) (N := k)
    (body := body) (Inv w x v q f) (fun y hy => hy.2.1)
    (body_exec hw x hpa hpq hvd hqd hfit) (by omega) hx₀P
  rw [hx₀i, Nat.sub_zero] at hrun
  obtain ⟨g_pa, g_len, g_pq, g_beta, g_fr, -, g_flag, hmem⟩ := hPy
  have hT : k * (RatCmp.time (2 * L) + 13 + 2) = k * (RatCmp.time (2 * L) + 15) := by ring
  refine WP.of_execWithin hrun ⟨by unfold time; omega, fun ⟨c, hc⟩ => ?_, fun hq => ?_, g_fr,
    hmem, g_beta, g_pa, g_pq, g_len⟩
  · rw [g_flag, ite_eq_left ⟨c, c.2, hc⟩]
  · rw [g_flag, ite_eq_right (fun ⟨c, _, hc⟩ => hq ⟨c, hc⟩)]

/-- **Membership on renamed registers.** -/
theorem exec_rename {r w : ℕ} (g : Fin 87 → Fin r) (hg : g.Injective) (hw : 2 ≤ w)
    (x : Data r) {k : ℕ} {v : Fin k → ℚ} {q : ℚ} {f L : ℕ}
    (hbeta : x.regs (g beta) = radix w) (hf : x.regs (g frontier) = f)
    (hlen : x.regs (g len) = k)
    (hpa : RatVec.PtrsAt w x.mem (x.regs (g pa)) v f) (hpq : RatAt w x.mem (x.regs (g pq)) q f)
    (hvd : ∀ c, ratDigits w (v c) ≤ L) (hqd : ratDigits w q ≤ L)
    (hfit : Fits w (f + alloc L)) :
    ∃ y, ExecWithin w (program.rename g) x y (time k L) ∧
      ((∃ c : Fin k, v c = q) → y.regs (g flag) = 1) ∧
      ((¬ ∃ c : Fin k, v c = q) → y.regs (g flag) = 0) ∧ y.regs (g frontier) = f ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      y.regs (g beta) = radix w ∧ y.regs (g pa) = x.regs (g pa) ∧
      y.regs (g pq) = x.regs (g pq) ∧ y.regs (g len) = k ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hbeta hf hlen hpa hpq hvd hqd hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, hframe⟩

end MemQW

/-- The deduplicated values of a filtered suffix are unchanged by an element that is filtered
out or whose value already occurs. -/
theorem dedup_drop_skip {α β : Type*} [DecidableEq β] (X : List α) (p : α → Bool) (g : α → β)
    {J : ℕ} (hJ : J < X.length)
    (h : p X[J] = false ∨ g X[J] ∈ (((X.drop (J + 1)).filter p).map g).dedup) :
    (((X.drop J).filter p).map g).dedup = (((X.drop (J + 1)).filter p).map g).dedup := by
  rw [List.drop_eq_getElem_cons hJ]
  by_cases hp : p X[J] = true
  · rw [List.filter_cons_of_pos hp, List.map_cons]
    rcases h with h | h
    · rw [hp] at h; exact absurd h (by simp)
    · exact List.dedup_cons_of_mem' h
  · rw [List.filter_cons_of_neg hp]

/-- An element kept by the filter whose value does not occur yet is put in front. -/
theorem dedup_drop_cons {α β : Type*} [DecidableEq β] (X : List α) (p : α → Bool) (g : α → β)
    {J : ℕ} (hJ : J < X.length) (hp : p X[J] = true)
    (hm : g X[J] ∉ (((X.drop (J + 1)).filter p).map g).dedup) :
    (((X.drop J).filter p).map g).dedup =
      g X[J] :: (((X.drop (J + 1)).filter p).map g).dedup := by
  rw [List.drop_eq_getElem_cons hJ, List.filter_cons_of_pos hp, List.map_cons]
  exact List.dedup_cons_of_notMem' hm

/-- The values of the levels of `z` among the last `k` points, deduplicated. -/
def lvOut {n : ℕ} (G : Matrix (Fin n) (Fin n) ℚ) (X : List (Algorithm.Vec n)) (rho2 s : ℚ)
    (z : Algorithm.Vec n) (k : ℕ) : List ℚ :=
  (((X.drop (X.length - k)).filter (keep G rho2 s 0 z)).map (Algorithm.corrF G rho2 z)).dedup

/-- At most `k` values come from the last `k` points. -/
theorem lvOut_length_le {n : ℕ} (G : Matrix (Fin n) (Fin n) ℚ) (X : List (Algorithm.Vec n))
    (rho2 s : ℚ) (z : Algorithm.Vec n) {k : ℕ} (hk : k ≤ X.length) :
    (lvOut G X rho2 s z k).length ≤ k := by
  unfold lvOut
  have h₁ := (List.dedup_sublist
    (((X.drop (X.length - k)).filter (keep G rho2 s 0 z)).map (Algorithm.corrF G rho2 z))).length_le
  have h₂ := List.length_filter_le (keep G rho2 s 0 z) (X.drop (X.length - k))
  rw [List.length_map] at h₁
  rw [List.length_drop] at h₂
  omega

/-- All points: `levelValuesF`. -/
theorem lvOut_full {n : ℕ} (G : Matrix (Fin n) (Fin n) ℚ) (X : List (Algorithm.Vec n))
    (rho2 s : ℚ) (z : Algorithm.Vec n) :
    lvOut G X rho2 s z X.length = Algorithm.levelValuesF G X rho2 s z := by
  rw [lvOut, Nat.sub_self, List.drop_zero, filter_keep_zero]
  rfl

/-- No point: no value. -/
theorem lvOut_zero {n : ℕ} (G : Matrix (Fin n) (Fin n) ℚ) (X : List (Algorithm.Vec n))
    (rho2 s : ℚ) (z : Algorithm.Vec n) : lvOut G X rho2 s z 0 = [] := by
  simp [lvOut]

namespace LevelValuesW

/-- The source of `ArrayCopy` (bank register `ArrayCopy.src`). -/
abbrev aSrc : Fin 106 := 0
/-- The destination of `ArrayCopy` (bank register `ArrayCopy.dst`). -/
abbrev aDst : Fin 106 := 1
/-- The length of `ArrayCopy` (bank register `ArrayCopy.len`). -/
abbrev aLen : Fin 106 := 2
/-- The first operand of `RatCmp` (bank register `RatArith.pa`). -/
abbrev rPa : Fin 106 := 57
/-- The second operand of `RatCmp` (bank register `RatArith.pb`). -/
abbrev rPb : Fin 106 := 58
/-- The radix of `RatCmp` (bank register `RatArith.beta`). -/
abbrev rBeta : Fin 106 := 59
/-- The frontier of `RatCmp` (bank register `RatArith.frontier`). -/
abbrev rFrontier : Fin 106 := 61
/-- The order code of `RatCmp` (bank register `RatArith.ord`). -/
abbrev rOrd : Fin 106 := 64
/-- The first operand of `VecEqW` (bank register `VecEqW.pa`). -/
abbrev ePa : Fin 106 := 77
/-- The second operand of `VecEqW` (bank register `VecEqW.pb`). -/
abbrev ePb : Fin 106 := 78
/-- The radix of `VecEqW` (bank register `VecEqW.beta`). -/
abbrev eBeta : Fin 106 := 79
/-- The frontier of `VecEqW` (bank register `VecEqW.frontier`). -/
abbrev eFrontier : Fin 106 := 80
/-- The flag of `VecEqW` (bank register `VecEqW.flag`). -/
abbrev eFlag : Fin 106 := 81
/-- The first operand of `MemQW` (bank register `MemQW.pa`). -/
abbrev mPa : Fin 106 := 77
/-- The length of `MemQW` (bank register `MemQW.len`). -/
abbrev mLen : Fin 106 := 78
/-- The rational searched of `MemQW` (bank register `MemQW.pq`). -/
abbrev mPq : Fin 106 := 79
/-- The radix of `MemQW` (bank register `MemQW.beta`). -/
abbrev mBeta : Fin 106 := 80
/-- The frontier of `MemQW` (bank register `MemQW.frontier`). -/
abbrev mFrontier : Fin 106 := 81
/-- The flag of `MemQW` (bank register `MemQW.flag`). -/
abbrev mFlag : Fin 106 := 82
/-- Address of the point list `X` (preserved). -/
abbrev pv : Fin 106 := 87
/-- Address of the correlation table of `X` (preserved). -/
abbrev pt : Fin 106 := 88
/-- Address of the threshold `s` (preserved). -/
abbrev ps : Fin 106 := 89
/-- The index `i` of the pivot `z = X[i]` (preserved). -/
abbrev piv : Fin 106 := 90
/-- The radix (preserved). -/
abbrev beta : Fin 106 := 91
/-- The frontier. -/
abbrev frontier : Fin 106 := 92
/-- The result: the address of the output, the initial frontier. -/
abbrev res : Fin 106 := 93
/-- Constant one. -/
abbrev one : Fin 106 := 94
/-- Constant two. -/
abbrev two : Fin 106 := 95
/-- The number `A` of points. -/
abbrev dim : Fin 106 := 96
/-- The loop index. -/
abbrev idx : Fin 106 := 97
/-- The number of values kept so far. -/
abbrev cnt : Fin 106 := 98
/-- The pointer to the vector of the pivot `X[i]`. -/
abbrev zp : Fin 106 := 99
/-- The address `pt + 2 + i A` of the entry pointers of the row `i` of the table. -/
abbrev rowp : Fin 106 := 100
/-- The end `f + 2 A + 1` of the reserved area. -/
abbrev top : Fin 106 := 101
/-- The index `j = A - 1 - k` of the point processed. -/
abbrev j : Fin 106 := 102
/-- The pointer to the current entry `t(X[i], X[j])`. -/
abbrev cur : Fin 106 := 103
/-- Scratch. -/
abbrev t : Fin 106 := 104
/-- Scratch. -/
abbrev s : Fin 106 := 105

/-- One round, for the point `X[j]` with `j = A - 1 - k`: if it is a neighbor (`VecEqW`,
`RatCmp`) whose value does not occur yet among the values kept (`MemQW`), the pointer of its value
is put in front of them. -/
def body : Code .standard 106 := ram[
  j ← dim - one; j ← j - idx;
  t ← rowp + j; cur ← *t;
  t ← pv + two; t ← t + j; t ← *t; ePa ← t; ePb ← zp; eBeta ← beta; eFrontier ← frontier;
  ⟪VecEqW.program.rename (natBank (by norm_num))⟫;
  t ← eFlag;
  if t = one then [ t ← t ] else [
    rPa ← ps; rPb ← cur; rBeta ← beta; rFrontier ← frontier;
    ⟪RatCmp.program.rename (natBank (by norm_num))⟫;
    t ← rOrd;
    if t < two then [
      t ← top - cnt; t ← t - one; mPa ← t; mLen ← cnt; mPq ← cur; mBeta ← beta;
      mFrontier ← frontier;
      ⟪MemQW.program.rename (natBank (by norm_num))⟫;
      t ← mFlag;
      if t = one then [ t ← t ] else [
        t ← top - cnt; t ← t - one; *t ← cur; cnt ← cnt + one ] ]
    else [ t ← t ] ];
  idx ← idx + one ]

/-- **The levels of a pivot** (Step 5): the points in decreasing order, the values kept in front
of the end of a reserved area, then the length cell and the pointers copied down to the frontier. -/
def program : Code .standard 106 := ram[
  one ← #1; two ← #2; dim ← *pv; res ← frontier;
  t ← dim + dim; t ← t + one; frontier ← frontier + t; top ← frontier;
  t ← pv + two; t ← t + piv; zp ← *t;
  t ← piv * dim; t ← t + two; rowp ← pt + t;
  cnt ← #0; idx ← #0;
  while idx < dim do [ ⟪body⟫ ];
  *res ← cnt;
  aSrc ← top - cnt; aDst ← res + one; aLen ← cnt;
  ⟪ArrayCopy.program.rename (natBank (by norm_num))⟫ ]

/-- The instruction bound of one round. -/
def bodyTime (n k ℓ L : ℕ) : ℕ :=
  VecEqW.time n ℓ + RatCmp.time (2 * L) + MemQW.time k L + 45

/-- The instruction bound. -/
def time (n k ℓ L : ℕ) : ℕ := k * (bodyTime n k ℓ L + 2) + 7 * k + 40

/-- The cells used at the frontier. -/
def alloc (k ℓ L : ℕ) : ℕ :=
  2 * k + 1 + VecEqW.alloc ℓ + RatCmp.alloc (2 * L) + MemQW.alloc L

/-- The invariant of the loop after `k` rounds: the values `lvOut … k` in the pointer cells just
below `f + 2 A + 1`, each a copy of a pointer of an entry of the table. -/
def Inv (w : ℕ) (x : Data 106) {n : ℕ} (G : Matrix (Fin n) (Fin n) ℚ)
    (X : List (Algorithm.Vec n)) (rho2 s' : ℚ) (z : Algorithm.Vec n) (i f pV pT k : ℕ)
    (y : Data 106) : Prop :=
  y.regs pv = pV ∧ y.regs pt = pT ∧ y.regs ps = x.regs ps ∧ y.regs piv = i ∧
    y.regs beta = radix w ∧ y.regs frontier = f + 2 * X.length + 1 ∧ y.regs res = f ∧
    y.regs one = 1 ∧ y.regs two = 2 ∧ y.regs dim = X.length ∧
    y.regs zp = x.mem (pV + 2 + i) ∧ y.regs rowp = pT + (i * X.length + 2) ∧
    y.regs top = f + 2 * X.length + 1 ∧ y.regs cnt = (lvOut G X rho2 s' z k).length ∧
    (∀ c (hc : c < (lvOut G X rho2 s' z k).length), ∃ j' : ℕ, ∃ hj' : j' < X.length,
      y.mem (f + 2 * X.length + 1 - (lvOut G X rho2 s' z k).length + c) =
        x.mem (pT + 2 + (i * X.length + j')) ∧
      (lvOut G X rho2 s' z k)[c] = Algorithm.corrF G rho2 z X[j']) ∧
    (∀ a < f, y.mem a = x.mem a)

/-- A round that keeps nothing preserves the invariant. -/
theorem inv_skip {w : ℕ} {x : Data 106} {n : ℕ} {G : Matrix (Fin n) (Fin n) ℚ}
    {X : List (Algorithm.Vec n)} {rho2 s' : ℚ} {z : Algorithm.Vec n} {i f pV pT k : ℕ}
    (hk : k < X.length) {y y' : Data 106} (hy : Inv w x G X rho2 s' z i f pV pT k y)
    (hsame : lvOut G X rho2 s' z (k + 1) = lvOut G X rho2 s' z k)
    (hregs : ∀ r : Fin 106, 87 ≤ r.val → r ≠ t → r ≠ s → r ≠ idx → r ≠ j → r ≠ cur →
      y'.regs r = y.regs r)
    (hmem : ∀ a < f + 2 * X.length + 1, y'.mem a = y.mem a) :
    Inv w x G X rho2 s' z i f pV pT (k + 1) y' := by
  obtain ⟨g_pv, g_pt, g_ps, g_piv, g_beta, g_fr, g_res, g_one, g_two, g_dim, g_zp, g_rowp, g_top,
    g_cnt, g_slots, g_mem⟩ := hy
  have hlen := lvOut_length_le G X rho2 s' z hk.le
  rw [Inv, hsame]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun c hc => ?_,
    fun a ha => ?_⟩
  · rw [hregs pv (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), g_pv]
  · rw [hregs pt (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), g_pt]
  · rw [hregs ps (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), g_ps]
  · rw [hregs piv (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      g_piv]
  · rw [hregs beta (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      g_beta]
  · rw [hregs frontier (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      g_fr]
  · rw [hregs res (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), g_res]
  · rw [hregs one (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), g_one]
  · rw [hregs two (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), g_two]
  · rw [hregs dim (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), g_dim]
  · rw [hregs zp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), g_zp]
  · rw [hregs rowp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      g_rowp]
  · rw [hregs top (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), g_top]
  · rw [hregs cnt (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), g_cnt]
  · obtain ⟨j', hj', h₁, h₂⟩ := g_slots c hc
    exact ⟨j', hj', by rw [hmem _ (by omega), h₁], h₂⟩
  · rw [hmem a (by omega), g_mem a ha]

/-- A round that puts a value in front preserves the invariant. -/
theorem inv_prepend {w : ℕ} {x : Data 106} {n : ℕ} {G : Matrix (Fin n) (Fin n) ℚ}
    {X : List (Algorithm.Vec n)} {rho2 s' : ℚ} {z : Algorithm.Vec n} {i f pV pT k J : ℕ}
    (hk : k < X.length) (hJ : J < X.length) {y y' : Data 106}
    (hy : Inv w x G X rho2 s' z i f pV pT k y)
    (hnew : lvOut G X rho2 s' z (k + 1) = Algorithm.corrF G rho2 z X[J] :: lvOut G X rho2 s' z k)
    (hregs : ∀ r : Fin 106, 87 ≤ r.val → r ≠ t → r ≠ s → r ≠ idx → r ≠ j → r ≠ cur →
      r ≠ cnt → y'.regs r = y.regs r)
    (hcnt : y'.regs cnt = y.regs cnt + 1)
    (hslot : y'.mem (f + 2 * X.length + 1 - y.regs cnt - 1) =
      x.mem (pT + 2 + (i * X.length + J)))
    (hmem : ∀ a < f + 2 * X.length + 1, a ≠ f + 2 * X.length + 1 - y.regs cnt - 1 →
      y'.mem a = y.mem a) :
    Inv w x G X rho2 s' z i f pV pT (k + 1) y' := by
  obtain ⟨g_pv, g_pt, g_ps, g_piv, g_beta, g_fr, g_res, g_one, g_two, g_dim, g_zp, g_rowp, g_top,
    g_cnt, g_slots, g_mem⟩ := hy
  have hlen := lvOut_length_le G X rho2 s' z hk.le
  have hlen' := lvOut_length_le G X rho2 s' z (show k + 1 ≤ X.length by omega)
  rw [hnew, List.length_cons] at hlen'
  rw [Inv, hnew]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun c hc => ?_,
    fun a ha => ?_⟩
  · rw [hregs pv (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), g_pv]
  · rw [hregs pt (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), g_pt]
  · rw [hregs ps (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), g_ps]
  · rw [hregs piv (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), g_piv]
  · rw [hregs beta (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), g_beta]
  · rw [hregs frontier (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), g_fr]
  · rw [hregs res (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), g_res]
  · rw [hregs one (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), g_one]
  · rw [hregs two (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), g_two]
  · rw [hregs dim (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), g_dim]
  · rw [hregs zp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), g_zp]
  · rw [hregs rowp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), g_rowp]
  · rw [hregs top (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), g_top]
  · rw [hcnt, g_cnt, List.length_cons]
  · rw [List.length_cons] at hc
    cases c with
    | zero =>
      refine ⟨J, hJ, ?_, by rw [List.getElem_cons_zero]⟩
      rw [List.length_cons, show f + 2 * X.length + 1 - ((lvOut G X rho2 s' z k).length + 1) + 0 =
        f + 2 * X.length + 1 - y.regs cnt - 1 by rw [g_cnt]; omega, hslot]
    | succ c =>
      have hc' : c < (lvOut G X rho2 s' z k).length := by omega
      obtain ⟨j', hj', h₁, h₂⟩ := g_slots c hc'
      refine ⟨j', hj', ?_, by rw [List.getElem_cons_succ, h₂]⟩
      rw [List.length_cons, show f + 2 * X.length + 1 - ((lvOut G X rho2 s' z k).length + 1) +
        (c + 1) = f + 2 * X.length + 1 - (lvOut G X rho2 s' z k).length + c by omega,
        hmem _ (by omega) (by rw [g_cnt]; omega), h₁]
  · rw [hmem a (by omega) (by omega), g_mem a ha]

set_option maxHeartbeats 1000000 in
/-- **One round** of the level values. -/
theorem body_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 106) {n : ℕ} {G : Matrix (Fin n) (Fin n) ℚ}
    {X : List (Algorithm.Vec n)} {rho2 s' : ℚ} {z : Algorithm.Vec n} {i f pV pT ℓ L : ℕ}
    (hi : i < X.length) (hz : X[i] = z)
    (hpv : VecListAt w x.mem pV X.get f)
    (hpt : RatTableAt w x.mem pT (corrTable G X rho2) f)
    (hps : RatAt w x.mem (x.regs ps) s' f)
    (hXd : ∀ v ∈ X, ∀ k, ratDigits w (v k) ≤ ℓ)
    (hsd : ratDigits w s' ≤ L) (hTd : ∀ x' ∈ X, ratDigits w (Algorithm.corrF G rho2 z x') ≤ L)
    (hfit : Fits w (f + alloc X.length ℓ L)) (y : Data 106)
    (hy : Inv w x G X rho2 s' z i f pV pT (y.regs idx) y) (hlt : y.regs idx < X.length) :
    ∃ y', ExecWithin w body y y' (bodyTime n X.length ℓ L) ∧
      Inv w x G X rho2 s' z i f pV pT (y.regs idx + 1) y' ∧ y'.regs idx = y.regs idx + 1 := by
  obtain ⟨k, hk⟩ : ∃ k, y.regs idx = k := ⟨_, rfl⟩
  rw [hk] at hy hlt ⊢
  have hy' := hy
  obtain ⟨g_pv, g_pt, g_ps, g_piv, g_beta, g_fr, g_res, g_one, g_two, g_dim, g_zp, g_rowp, g_top,
    g_cnt, g_slots, g_mem⟩ := hy'
  obtain ⟨J, hJdef⟩ : ∃ J, X.length - 1 - k = J := ⟨_, rfl⟩
  have hJ : J < X.length := by omega
  have hk1 : X.length - (k + 1) = J := by omega
  have hk0 : X.length - k = J + 1 := by omega
  have hlen := lvOut_length_le G X rho2 s' z hlt.le
  have hpvf : pV + 1 + X.length < f := hpv.1
  have hptf : pT + 2 + X.length * X.length ≤ f := hpt.2.1
  have hiJ : i * X.length + J < X.length * X.length := by nlinarith
  have hal : alloc X.length ℓ L =
      2 * X.length + 1 + VecEqW.alloc ℓ + RatCmp.alloc (2 * L) + MemQW.alloc L := rfl
  have hbt : bodyTime n X.length ℓ L =
      VecEqW.time n ℓ + RatCmp.time (2 * L) + MemQW.time X.length L + 45 := rfl
  have hmq : MemQW.time (lvOut G X rho2 s' z k).length L ≤ MemQW.time X.length L := by
    unfold MemQW.time
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _
  have hzX : z ∈ X := hz ▸ List.getElem_mem hi
  -- the operands
  have hXJ : VecAt w y.mem (y.mem (pV + 2 + J)) X[J] (f + 2 * X.length + 1) :=
    vecAt_mono ((hpv.mono_mem g_mem).2.2.2 ⟨J, hJ⟩) (by omega)
  have hZ : VecAt w y.mem (x.mem (pV + 2 + i)) z (f + 2 * X.length + 1) := by
    have h := vecAt_mono ((hpv.mono_mem g_mem).2.2.2 ⟨i, hi⟩)
      (show f ≤ f + 2 * X.length + 1 by omega)
    rw [g_mem _ (by omega)] at h
    rw [← hz]
    exact h
  have hcurv : y.mem (pT + (i * X.length + 2) + J) = x.mem (pT + 2 + (i * X.length + J)) := by
    rw [g_mem _ (by omega)]
    congr 1
    omega
  have hTe : RatAt w x.mem (x.mem (pT + 2 + (i * X.length + J))) (Algorithm.corrF G rho2 z X[J])
      f := by
    have h := hpt.2.2.2.2 i hi J hJ
    rw [show (corrTable G X rho2).numCols = X.length from rfl, corrTable_entry G X rho2 hi hJ,
      hz] at h
    exact h
  have h1 : Fits w 1 := fits_one (by omega)
  have hfJ : Fits w (X.length - 1) := hfit.of_le (by omega)
  have hfr : Fits w (pT + (i * X.length + 2) + J) := hfit.of_le (by omega)
  have hfp : Fits w (pV + 2 + J) := hfit.of_le (by omega)
  have hfk : Fits w (k + 1) := hfit.of_le (by omega)
  unfold body
  wram_exec [g_dim, g_one, hk, hJdef, g_rowp, hcurv, g_pv, g_two, g_zp, g_beta, g_fr]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = y.mem := by subst hx₁; rfl
  have g₁ : ∀ r : Fin 106, 87 ≤ r.val → r ≠ t → r ≠ j → r ≠ cur → x₁.regs r = y.regs r := by
    intro r hr h₁ h₂ h₃
    have n₁ : r ≠ ePa := fin_ne_of_lt hr (by decide)
    have n₂ : r ≠ ePb := fin_ne_of_lt hr (by decide)
    have n₃ : r ≠ eBeta := fin_ne_of_lt hr (by decide)
    have n₄ : r ≠ eFrontier := fin_ne_of_lt hr (by decide)
    subst hx₁; wram_simp
  have x₁cur : x₁.regs cur = x.mem (pT + 2 + (i * X.length + J)) := by subst hx₁; wram_simp
  wram_call (VecEqW.exec hw (x₁.comap (natBank (k := 87) (n := 106) (by norm_num)))
    (u := X[J]) (v := z) (f := f + 2 * X.length + 1) (ℓ := ℓ)
    (by show x₁.regs eBeta = radix w; subst hx₁; wram_simp)
    (by show x₁.regs eFrontier = f + 2 * X.length + 1; subst hx₁; wram_simp)
    (by show VecAt w x₁.mem (x₁.regs ePa) _ _
        rw [em₁, show x₁.regs ePa = y.mem (pV + 2 + J) by subst hx₁; wram_simp]
        exact hXJ)
    (by show VecAt w x₁.mem (x₁.regs ePb) _ _
        rw [em₁, show x₁.regs ePb = x.mem (pV + 2 + i) by subst hx₁; wram_simp]
        exact hZ)
    (hXd _ (List.getElem_mem hJ)) (hXd _ hzX) (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₁ ⟨⟨hflag₁, -, hmem₁, -, -, -⟩, hout₁⟩
  have hflag : y₁.regs eFlag = if X[J] = z then 1 else 0 := hflag₁
  have k₁ : ∀ r : Fin 106, 87 ≤ r.val → r ≠ t → r ≠ j → r ≠ cur → y₁.regs r = y.regs r :=
    fun r hr h₁ h₂ h₃ => by rw [hout₁ r (natBank_ne _ hr), g₁ r hr h₁ h₂ h₃]
  have hm₁ : ∀ a < f + 2 * X.length + 1, y₁.mem a = y.mem a := fun a ha => by
    rw [hmem₁ a ha, em₁]
  have y₁one : y₁.regs one = 1 := by rw [k₁ one (by decide) (by decide) (by decide) (by decide),
    g_one]
  have y₁idx : y₁.regs idx = k := by
    rw [k₁ idx (by decide) (by decide) (by decide) (by decide), hk]
  have y₁cur : y₁.regs cur = x.mem (pT + 2 + (i * X.length + J)) := by
    rw [hout₁ cur (natBank_ne _ (by decide)), x₁cur]
  by_cases heq : X[J] = z
  · have hflag' : y₁.regs eFlag = 1 := by rw [hflag, ite_eq_left heq]
    have hkeep : keep G rho2 s' 0 z X[J] = false := by
      unfold keep
      exact decide_eq_false fun h => h.1 heq
    have hsame : lvOut G X rho2 s' z (k + 1) = lvOut G X rho2 s' z k := by
      unfold lvOut
      rw [hk1, hk0]
      exact dedup_drop_skip X _ _ hJ (Or.inl hkeep)
    wram_exec [hflag', y₁one, y₁idx]
    refine ⟨inv_skip hlt hy hsame (fun r hr h₁ h₂ h₃ h₄ h₅ => ?_) (fun a ha => ?_), by wram_simp⟩
    · wram_simp; exact k₁ r hr h₁ h₄ h₅
    · wram_simp; exact hm₁ a ha
  · have hflag' : y₁.regs eFlag ≠ 1 := by rw [hflag, ite_eq_right heq]; norm_num
    have y₁ps : y₁.regs ps = x.regs ps := by
      rw [k₁ ps (by decide) (by decide) (by decide) (by decide), g_ps]
    have y₁beta : y₁.regs beta = radix w := by
      rw [k₁ beta (by decide) (by decide) (by decide) (by decide), g_beta]
    have y₁fr : y₁.regs frontier = f + 2 * X.length + 1 := by
      rw [k₁ frontier (by decide) (by decide) (by decide) (by decide), g_fr]
    have hd := hTd _ (List.getElem_mem hJ)
    have htm := ratCmp_time_mono
      (show ratDigits w s' + ratDigits w (Algorithm.corrF G rho2 z X[J]) ≤ 2 * L by omega)
    have ham := ratCmp_alloc_mono
      (show ratDigits w s' + ratDigits w (Algorithm.corrF G rho2 z X[J]) ≤ 2 * L by omega)
    wram_exec [hflag', y₁one, y₁ps, y₁cur, y₁beta, y₁fr]
    refine WP.name fun x₂ hx₂ => ?_
    have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
    have g₂ : ∀ r : Fin 106, 87 ≤ r.val → r ≠ t → x₂.regs r = y₁.regs r := by
      intro r hr h₁
      have n₁ : r ≠ rPa := fin_ne_of_lt hr (by decide)
      have n₂ : r ≠ rPb := fin_ne_of_lt hr (by decide)
      have n₃ : r ≠ rBeta := fin_ne_of_lt hr (by decide)
      have n₄ : r ≠ rFrontier := fin_ne_of_lt hr (by decide)
      subst hx₂; wram_simp
    have hm₂y : ∀ a < f, y₁.mem a = x.mem a := fun a ha => by
      rw [hm₁ a (by omega), g_mem a ha]
    wram_call (RatCmp.exec hw (x₂.comap (natBank (k := 77) (n := 106) (by norm_num)))
      (q₁ := s') (q₂ := Algorithm.corrF G rho2 z X[J]) (f := f + 2 * X.length + 1)
      (by show x₂.regs rBeta = radix w; subst hx₂; wram_simp)
      (by show x₂.regs rFrontier = f + 2 * X.length + 1; subst hx₂; wram_simp)
      (by show RatAt w x₂.mem (x₂.regs rPa) _ _
          rw [em₂, show x₂.regs rPa = x.regs ps by subst hx₂; wram_simp]
          exact (hps.mono_mem hm₂y).mono (by omega))
      (by show RatAt w x₂.mem (x₂.regs rPb) _ _
          rw [em₂, show x₂.regs rPb = x.mem (pT + 2 + (i * X.length + J)) by
            subst hx₂; wram_simp]
          exact (hTe.mono_mem hm₂y).mono (by omega))
      (hfit.of_le (by omega)))
      renamed (natBank_injective _) with y₂ ⟨⟨hord₂, -, hmem₂, -, -, -⟩, hout₂⟩
    have hord : y₂.regs rOrd = ordCode s' (Algorithm.corrF G rho2 z X[J]) := hord₂
    have k₂ : ∀ r : Fin 106, 87 ≤ r.val → r ≠ t → r ≠ j → r ≠ cur → y₂.regs r = y.regs r :=
      fun r hr h₁ h₂ h₃ => by
        rw [hout₂ r (natBank_ne _ (by omega)), g₂ r hr h₁, k₁ r hr h₁ h₂ h₃]
    have hm₂ : ∀ a < f + 2 * X.length + 1, y₂.mem a = y.mem a := fun a ha => by
      rw [hmem₂ a ha, em₂, hm₁ a ha]
    have y₂two : y₂.regs two = 2 := by
      rw [k₂ two (by decide) (by decide) (by decide) (by decide), g_two]
    have y₂one : y₂.regs one = 1 := by
      rw [k₂ one (by decide) (by decide) (by decide) (by decide), g_one]
    have y₂idx : y₂.regs idx = k := by
      rw [k₂ idx (by decide) (by decide) (by decide) (by decide), hk]
    by_cases h₂ : ordCode s' (Algorithm.corrF G rho2 z X[J]) < 2
    · -- a neighbor: is its value already listed?
      have y₂top : y₂.regs top = f + 2 * X.length + 1 := by
        rw [k₂ top (by decide) (by decide) (by decide) (by decide), g_top]
      have y₂cnt : y₂.regs cnt = (lvOut G X rho2 s' z k).length := by
        rw [k₂ cnt (by decide) (by decide) (by decide) (by decide), g_cnt]
      have y₂cur : y₂.regs cur = x.mem (pT + 2 + (i * X.length + J)) := by
        rw [hout₂ cur (natBank_ne _ (by decide)), g₂ cur (by decide) (by decide), y₁cur]
      have y₂beta : y₂.regs beta = radix w := by
        rw [k₂ beta (by decide) (by decide) (by decide) (by decide), g_beta]
      have y₂fr : y₂.regs frontier = f + 2 * X.length + 1 := by
        rw [k₂ frontier (by decide) (by decide) (by decide) (by decide), g_fr]
      have hm₃y : ∀ a < f, y₂.mem a = x.mem a := fun a ha => by
        rw [hm₂ a (by omega), g_mem a ha]
      have hptrs : RatVec.PtrsAt w y₂.mem
          (f + 2 * X.length + 1 - (lvOut G X rho2 s' z k).length - 1)
          (lvOut G X rho2 s' z k).get (f + 2 * X.length + 1) := by
        refine ⟨by omega, fun c => ?_⟩
        obtain ⟨j', hj', e₁, e₂⟩ := g_slots c c.2
        have ea : f + 2 * X.length + 1 - (lvOut G X rho2 s' z k).length - 1 + 1 + c =
            f + 2 * X.length + 1 - (lvOut G X rho2 s' z k).length + c := by omega
        rw [ea, hm₂ _ (by omega), e₁, List.get_eq_getElem, e₂]
        have h := hpt.2.2.2.2 i hi j' hj'
        rw [show (corrTable G X rho2).numCols = X.length from rfl,
          corrTable_entry G X rho2 hi hj', hz] at h
        exact (h.mono_mem hm₃y).mono (by omega)
      have hfa : Fits w (f + 2 * X.length + 1 - (lvOut G X rho2 s' z k).length) :=
        hfit.of_le (by omega)
      wram_exec [hord, h₂, y₂two, y₂one, y₂top, y₂cnt, y₂cur, y₂beta, y₂fr]
      refine WP.name fun x₃ hx₃ => ?_
      have em₃ : x₃.mem = y₂.mem := by subst hx₃; rfl
      have g₃ : ∀ r : Fin 106, 87 ≤ r.val → r ≠ t → x₃.regs r = y₂.regs r := by
        intro r hr h₁
        have n₁ : r ≠ mPa := fin_ne_of_lt hr (by decide)
        have n₂ : r ≠ mLen := fin_ne_of_lt hr (by decide)
        have n₃ : r ≠ mPq := fin_ne_of_lt hr (by decide)
        have n₄ : r ≠ mBeta := fin_ne_of_lt hr (by decide)
        have n₅ : r ≠ mFrontier := fin_ne_of_lt hr (by decide)
        subst hx₃; wram_simp
      wram_call (MemQW.exec hw (x₃.comap (natBank (k := 87) (n := 106) (by norm_num)))
        (v := (lvOut G X rho2 s' z k).get) (q := Algorithm.corrF G rho2 z X[J])
        (f := f + 2 * X.length + 1) (L := L)
        (by show x₃.regs mBeta = radix w; subst hx₃; wram_simp)
        (by show x₃.regs mFrontier = f + 2 * X.length + 1; subst hx₃; wram_simp)
        (by show x₃.regs mLen = (lvOut G X rho2 s' z k).length; subst hx₃; wram_simp)
        (by show RatVec.PtrsAt w x₃.mem (x₃.regs mPa) _ _
            rw [em₃, show x₃.regs mPa =
              f + 2 * X.length + 1 - (lvOut G X rho2 s' z k).length - 1 by
              subst hx₃; wram_simp]
            exact hptrs)
        (by show RatAt w x₃.mem (x₃.regs mPq) _ _
            rw [em₃, show x₃.regs mPq = x.mem (pT + 2 + (i * X.length + J)) by
              subst hx₃; wram_simp]
            exact (hTe.mono_mem hm₃y).mono (by omega))
        (fun c => by
          obtain ⟨j', hj', -, e₂⟩ := g_slots c c.2
          rw [List.get_eq_getElem, e₂]
          exact hTd _ (List.getElem_mem hj'))
        hd (hfit.of_le (by omega)))
        renamed (natBank_injective _) with y₃ ⟨⟨hfl₁, hfl₀, -, hmem₃, -, -, -, -⟩, hout₃⟩
      have k₃ : ∀ r : Fin 106, 87 ≤ r.val → r ≠ t → r ≠ j → r ≠ cur → y₃.regs r = y.regs r :=
        fun r hr h₁ h₂ h₃ => by rw [hout₃ r (natBank_ne _ hr), g₃ r hr h₁, k₂ r hr h₁ h₂ h₃]
      have hm₃ : ∀ a < f + 2 * X.length + 1, y₃.mem a = y.mem a := fun a ha => by
        rw [hmem₃ a ha, em₃, hm₂ a ha]
      have y₃one : y₃.regs one = 1 := by
        rw [k₃ one (by decide) (by decide) (by decide) (by decide), g_one]
      have y₃idx : y₃.regs idx = k := by
        rw [k₃ idx (by decide) (by decide) (by decide) (by decide), hk]
      have hkeep : keep G rho2 s' 0 z X[J] = true := by
        unfold keep
        exact decide_eq_true ⟨heq, Nat.zero_le _, h₂⟩
      by_cases hfound : ∃ c : Fin (lvOut G X rho2 s' z k).length,
          (lvOut G X rho2 s' z k).get c = Algorithm.corrF G rho2 z X[J]
      · have hf' : y₃.regs mFlag = 1 := hfl₁ hfound
        have hsame : lvOut G X rho2 s' z (k + 1) = lvOut G X rho2 s' z k := by
          have hmem' : Algorithm.corrF G rho2 z X[J] ∈ lvOut G X rho2 s' z k := by
            obtain ⟨c, hc⟩ := hfound
            exact hc ▸ List.get_mem _ c
          unfold lvOut at hmem' ⊢
          rw [hk1, hk0]
          rw [hk0] at hmem'
          exact dedup_drop_skip X _ _ hJ (Or.inr hmem')
        wram_exec [hf', y₃one, y₃idx]
        refine ⟨inv_skip hlt hy hsame (fun r hr h₁ h₂ h₃ h₄ h₅ => ?_) (fun a ha => ?_),
          by wram_simp⟩
        · wram_simp; exact k₃ r hr h₁ h₄ h₅
        · wram_simp; exact hm₃ a ha
      · have hf' : y₃.regs mFlag ≠ 1 := by
          rw [show y₃.regs mFlag = 0 from hfl₀ hfound]; norm_num
        have hnew : lvOut G X rho2 s' z (k + 1) =
            Algorithm.corrF G rho2 z X[J] :: lvOut G X rho2 s' z k := by
          have hnm : Algorithm.corrF G rho2 z X[J] ∉ lvOut G X rho2 s' z k := by
            intro hm
            obtain ⟨c, hc⟩ := List.mem_iff_get.1 hm
            exact hfound ⟨c, hc⟩
          unfold lvOut at hnm ⊢
          rw [hk1, hk0]
          rw [hk0] at hnm
          exact dedup_drop_cons X _ _ hJ hkeep hnm
        have y₃top : y₃.regs top = f + 2 * X.length + 1 := by
          rw [k₃ top (by decide) (by decide) (by decide) (by decide), g_top]
        have y₃cnt : y₃.regs cnt = (lvOut G X rho2 s' z k).length := by
          rw [k₃ cnt (by decide) (by decide) (by decide) (by decide), g_cnt]
        have y₃cur : y₃.regs cur = x.mem (pT + 2 + (i * X.length + J)) := by
          rw [hout₃ cur (natBank_ne _ (by decide)), g₃ cur (by decide) (by decide), y₂cur]
        have hfc : Fits w ((lvOut G X rho2 s' z k).length + 1) := hfit.of_le (by omega)
        wram_exec [hf', y₃one, y₃top, y₃cnt, y₃cur, y₃idx]
        refine ⟨inv_prepend hlt hJ hy hnew (fun r hr h₁ h₂ h₃ h₄ h₅ h₆ => ?_) ?_ ?_
          (fun a ha hne => ?_), by wram_simp⟩
        · wram_simp; exact k₃ r hr h₁ h₄ h₅
        · wram_simp; rw [g_cnt]
        · wram_simp
        · wram_simp
          exact hm₃ a ha
    · -- not a neighbor
      have hkeep : keep G rho2 s' 0 z X[J] = false := by
        unfold keep
        exact decide_eq_false fun h => h₂ h.2.2
      have hsame : lvOut G X rho2 s' z (k + 1) = lvOut G X rho2 s' z k := by
        unfold lvOut
        rw [hk1, hk0]
        exact dedup_drop_skip X _ _ hJ (Or.inl hkeep)
      wram_exec [hord, h₂, y₂two, y₂one, y₂idx]
      refine ⟨inv_skip hlt hy hsame (fun r hr h₁ h₃ h₄ h₅ h₆ => ?_) (fun a ha => ?_),
        by wram_simp⟩
      · wram_simp; exact k₂ r hr h₁ h₅ h₆
      · wram_simp; exact hm₂ a ha

/-- **Levels of a pivot (Step 5).** The program writes `levelValuesF G X rho2 s X[i]` at `f`
(`VecAt`, pointing to entries of the table), in the same order as Level F (`List.dedup` keeps last
occurrences). -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 106) {n : ℕ} {G : Matrix (Fin n) (Fin n) ℚ}
    {X : List (Algorithm.Vec n)} {rho2 s' : ℚ} {i f ℓ L : ℕ} (hi : i < X.length)
    (hbeta : x.regs beta = radix w) (hf : x.regs frontier = f) (hpiv : x.regs piv = i)
    (hpv : VecListAt w x.mem (x.regs pv) X.get f)
    (hpt : RatTableAt w x.mem (x.regs pt) (corrTable G X rho2) f)
    (hps : RatAt w x.mem (x.regs ps) s' f)
    (hXd : ∀ v ∈ X, ∀ k, ratDigits w (v k) ≤ ℓ)
    (hsd : ratDigits w s' ≤ L)
    (hTd : ∀ x' ∈ X, ratDigits w (Algorithm.corrF G rho2 X[i] x') ≤ L)
    (hfit : Fits w (f + alloc X.length ℓ L)) :
    ∃ y, ExecWithin w program x y (time n X.length ℓ L) ∧
      y.regs res = f ∧
      VecAt w y.mem f (Algorithm.levelValuesF G X rho2 s' X[i]).get (y.regs frontier) ∧
      y.regs frontier = f + 2 * X.length + 1 ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs beta = radix w ∧ y.regs pv = x.regs pv ∧ y.regs pt = x.regs pt ∧
      y.regs ps = x.regs ps ∧ y.regs piv = i := by
  obtain ⟨pV, hpV⟩ : ∃ p, x.regs pv = p := ⟨_, rfl⟩
  obtain ⟨pT, hpT⟩ : ∃ p, x.regs pt = p := ⟨_, rfl⟩
  rw [hpV] at hpv
  rw [hpT] at hpt
  have hpv' := hpv
  obtain ⟨hpvf, hA, hn, -⟩ := hpv'
  have hptf : pT + 2 + X.length * X.length ≤ f := hpt.2.1
  have hal : alloc X.length ℓ L =
      2 * X.length + 1 + VecEqW.alloc ℓ + RatCmp.alloc (2 * L) + MemQW.alloc L := rfl
  have hiA : i * X.length ≤ X.length * X.length := Nat.mul_le_mul_right _ hi.le
  have h1 : Fits w 1 := fits_one (by omega)
  have h2 : Fits w 2 := (fits_self w).of_le hw
  have hfAA : Fits w (X.length + X.length) := hfit.of_le (by omega)
  have hfAA1 : Fits w (X.length + X.length + 1) := hfit.of_le (by omega)
  have hfF : Fits w (f + (X.length + X.length + 1)) := hfit.of_le (by omega)
  have hp2 : Fits w (pV + 2) := hfit.of_le (by omega)
  have hp2i : Fits w (pV + 2 + i) := hfit.of_le (by omega)
  have hiA' : Fits w (i * X.length) := hfit.of_le (by omega)
  have hiA2 : Fits w (i * X.length + 2) := hfit.of_le (by omega)
  have hpt2 : Fits w (pT + (i * X.length + 2)) := hfit.of_le (by omega)
  unfold program
  wram_exec [hpV, hA, hf, hpiv, hpT]
  refine WP.name fun x₀ hx₀ => ?_
  have hx₀i : x₀.regs idx = 0 := by subst hx₀; wram_simp
  have hx₀P : Inv w x G X rho2 s' X[i] i f pV pT (x₀.regs idx) x₀ := by
    rw [hx₀i]
    unfold Inv
    rw [lvOut_zero]
    refine ⟨by subst hx₀; wram_simp [hpV], by subst hx₀; wram_simp [hpT],
      by subst hx₀; wram_simp, by subst hx₀; wram_simp [hpiv], by subst hx₀; wram_simp [hbeta],
      by subst hx₀; wram_simp; omega, by subst hx₀; wram_simp, by subst hx₀; wram_simp,
      by subst hx₀; wram_simp, by subst hx₀; wram_simp, by subst hx₀; wram_simp,
      by subst hx₀; wram_simp, by subst hx₀; wram_simp; omega, by subst hx₀; wram_simp; simp,
      fun c hc => by simp at hc, fun a ha => by subst hx₀; wram_simp⟩
  obtain ⟨y, hrun, hPy, -⟩ := ExecWithin.loop_count (index := idx) (limit := dim)
    (N := X.length) (body := body) (Inv w x G X rho2 s' X[i] i f pV pT)
    (fun y hy => hy.2.2.2.2.2.2.2.2.2.1)
    (body_exec hw x hi rfl hpv hpt hps hXd hsd hTd hfit) (by omega) hx₀P
  rw [hx₀i, Nat.sub_zero] at hrun
  obtain ⟨g_pv, g_pt, g_ps, g_piv, g_beta, g_fr, g_res, g_one, -, -, -, -, g_top, g_cnt,
    g_slots, g_mem⟩ := hPy
  rw [lvOut_full] at g_cnt g_slots
  have hlen : (Algorithm.levelValuesF G X rho2 s' X[i]).length ≤ X.length := by
    have := lvOut_length_le G X rho2 s' X[i] le_rfl
    rwa [lvOut_full] at this
  refine WP.of_execWithin hrun ?_
  have hff : Fits w f := hfit.of_le (by omega)
  have hf1 : Fits w (f + 1) := hfit.of_le (by omega)
  wram_exec [g_res, g_cnt, g_top, g_one]
  refine WP.name fun x₃ hx₃ => ?_
  have em₃ : ∀ a, a ≠ f → x₃.mem a = y.mem a := fun a ha => by subst hx₃; wram_simp
  have em₃f : x₃.mem f = (Algorithm.levelValuesF G X rho2 s' X[i]).length := by
    subst hx₃; wram_simp
  wram_call (Proj.copy_exec (r := 106) (w := w) (by norm_num) x₃
    (s := f + 2 * X.length + 1 - (Algorithm.levelValuesF G X rho2 s' X[i]).length)
    (d := f + 1) (k := (Algorithm.levelValuesF G X rho2 s' X[i]).length)
    (by show x₃.regs aSrc = _; subst hx₃; wram_simp)
    (by show x₃.regs aDst = f + 1; subst hx₃; wram_simp)
    (by show x₃.regs aLen = _; subst hx₃; wram_simp)
    h1 (hfit.of_le (by omega)) (hfit.of_le (by omega)) (by omega)) with y₃ ⟨hm₃, hr₃⟩
  have k₃ : ∀ q : Fin 106, 87 ≤ q.val → y₃.regs q = y.regs q := by
    intro q hq
    rw [hr₃ q (by omega)]
    have n₁ : q ≠ aSrc := fin_ne_of_lt hq (by decide)
    have n₂ : q ≠ aDst := fin_ne_of_lt hq (by decide)
    have n₃ : q ≠ aLen := fin_ne_of_lt hq (by decide)
    subst hx₃; wram_simp
  have hM : ∀ a < f, y₃.mem a = x.mem a := fun a ha => by
    rw [hm₃, ArrayCopy.copyPrefix_outside (by omega), em₃ a (by omega), g_mem a ha]
  have hT : time n X.length ℓ L = X.length * (bodyTime n X.length ℓ L + 2) + 7 * X.length + 40 :=
    rfl
  refine ⟨by omega, by rw [k₃ res (by decide), g_res], ?_, by rw [k₃ frontier (by decide), g_fr],
    hM, by rw [k₃ beta (by decide), g_beta], by rw [k₃ pv (by decide), g_pv, hpV],
    by rw [k₃ pt (by decide), g_pt, hpT], by rw [k₃ ps (by decide), g_ps],
    by rw [k₃ piv (by decide), g_piv]⟩
  rw [k₃ frontier (by decide), g_fr]
  refine ⟨by omega, ?_, fun c => ?_⟩
  · rw [hm₃, ArrayCopy.copyPrefix_outside (by omega), em₃f]
  · obtain ⟨j', hj', e₁, e₂⟩ := g_slots c c.2
    have hr : y₃.mem (f + 1 + c) = x.mem (pT + 2 + (i * X.length + j')) := by
      rw [hm₃, ArrayCopy.copyPrefix_read c.2, em₃ _ (by omega), e₁]
    rw [hr, List.get_eq_getElem, e₂]
    have h := hpt.2.2.2.2 i hi j' hj'
    rw [show (corrTable G X rho2).numCols = X.length from rfl,
      corrTable_entry G X rho2 hi hj'] at h
    exact (h.mono_mem hM).mono (by omega)

/-- **Levels of a pivot on renamed registers.** -/
theorem exec_rename {r w : ℕ} (g : Fin 106 → Fin r) (hg : g.Injective) (hw : 2 ≤ w)
    (x : Data r) {n : ℕ} {G : Matrix (Fin n) (Fin n) ℚ}
    {X : List (Algorithm.Vec n)} {rho2 s' : ℚ} {i f ℓ L : ℕ} (hi : i < X.length)
    (hbeta : x.regs (g beta) = radix w) (hf : x.regs (g frontier) = f)
    (hpiv : x.regs (g piv) = i)
    (hpv : VecListAt w x.mem (x.regs (g pv)) X.get f)
    (hpt : RatTableAt w x.mem (x.regs (g pt)) (corrTable G X rho2) f)
    (hps : RatAt w x.mem (x.regs (g ps)) s' f)
    (hXd : ∀ v ∈ X, ∀ k, ratDigits w (v k) ≤ ℓ)
    (hsd : ratDigits w s' ≤ L)
    (hTd : ∀ x' ∈ X, ratDigits w (Algorithm.corrF G rho2 X[i] x') ≤ L)
    (hfit : Fits w (f + alloc X.length ℓ L)) :
    ∃ y, ExecWithin w (program.rename g) x y (time n X.length ℓ L) ∧
      y.regs (g res) = f ∧
      VecAt w y.mem f (Algorithm.levelValuesF G X rho2 s' X[i]).get (y.regs (g frontier)) ∧
      y.regs (g frontier) = f + 2 * X.length + 1 ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs (g beta) = radix w ∧ y.regs (g pv) = x.regs (g pv) ∧
      y.regs (g pt) = x.regs (g pt) ∧ y.regs (g ps) = x.regs (g ps) ∧ y.regs (g piv) = i ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩, hframe⟩ :=
    ExecWithin.rename_post hg
      (exec hw (x.comap g) hi hbeta hf hpiv hpv hpt hps hXd hsd hTd hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, hframe⟩

end LevelValuesW

end ShellW

end SingleExponentialLIP.WordRAM
