import ShortestVectorLIP.WordRAM.FactorLLL82.ListOps
import ShortestVectorLIP.WordRAM.Factoring.IntPolyW5
import ShortestVectorLIP.Algorithm.FactorLLL82

/-!
# Normalized factors on the word RAM

The factoring algorithm of Lenstra–Lenstra–Lovász [LLL82] as used by the paper
(`Algorithm/FactorLLL82.lean`) returns the irreducible factors normalized to a positive leading
coefficient without trailing zeros, `lll82Normalize g = trim (if lead g < 0 then neg g else g)`,
one entry per class of associates (Mathlib's `List.dedup`). This file computes these Level-F
functions exactly on the word RAM. No numbered statement of the paper is proved here.

## Programs

* `NormalizeW.program` (`69` registers; `TrimZ` and `AxpyZ` of `Factoring/IntPolyW2.lean` in the
  banks `0, …, 12` and `0, …, 55`): for an integer list `g` (`IntListAt`), `lll82Normalize g`. Since
  `lll82Normalize g = (±1) · trim g` (`lll82Normalize_eq_smul`, with `trim_neg`), the program is
  branch-free: `TrimZ` gives `|trim g|` and a pointer to `lead g`, whose sign cell `s` makes the
  integer `±1` as the cells `[s, 1, 1]`, and `AxpyZ` computes `axpyL [] (±1) (g.take |trim g|) 0`.
  The result consists of fresh integers above the frontier (`IntListAbove`).
* `MapNormalizeW.program` (`79` registers; `NormalizeW` in the bank `0, …, 68`): for a list of
  integer lists `Ls` (`IntListListAt`), `Ls.map lll82Normalize`, one `NormalizeW` per list (as
  `DerivW` of `FactorLA/DerivW.lean`: the pointer cells first, the fresh lists above them).
* `DedupW.program` (`41` registers; `IntListEqW` of `ListOps.lean` in the bank `0, …, 26`): for a
  list of integer lists `Ls`, `Ls.dedup`. Mathlib's `dedup` keeps the last copy of every entry, so
  `Ls.dedup` consists of the entries `Ls[i]` with `Ls[i] ∉ Ls.drop (i + 1)`, in order
  (`dedup_drop`); each entry is compared with all later ones (`IntListEqW`), and the pointers of the
  kept entries are written left to right in a fresh array (the lists are shared).

## Costs

For lists of length at most `L` with entries below `2 ^ K`, and `N` lists:

* `NormalizeW.time L K = TrimZ.time L + AxpyZ.time L 0 K 1 + 28 ≤ 500 (P + 1)²`,
  `NormalizeW.alloc L K = 5 + AxpyZ.alloc L 0 K 1 ≤ 30 (P + 1)²`;
* `MapNormalizeW.time N L K = N (NormalizeW.time L K + 14) + 9 ≤ 600 (P + 1)³`,
  `MapNormalizeW.alloc N L K = N + 1 + N · NormalizeW.alloc L K ≤ 31 (P + 1)³`;
* `DedupW.time N L K = N (N (IntListEqW.time L K + 11) + 14) + 10 ≤ 100 (P + 1)⁴`,
  `DedupW.alloc N = N + 1`;

for all parameters at most `P` (`time_le_poly`, `alloc_le_poly`). Each program has `exec`,
`exec_rename` and a calling convention `call`, `call_exec` (arguments copied into a low bank
`natBank h`, results copied back), and monotone costs.

## References

* [LLL82] A. K. Lenstra, H. W. Lenstra, Jr., L. Lovász, *Factoring polynomials with rational
  coefficients*, Math. Ann. 261 (1982), 515–534.
-/

namespace ShortestVectorLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword ShortestVectorLIP.Factoring
open ShortestVectorLIP.Algorithm (lll82Normalize)

/-! ### Level-F facts -/

namespace NormalizeW

/-- Negation commutes with trimming. -/
theorem trim_neg (l : List ℤ) : trim (neg l) = neg (trim l) := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    rw [neg, List.map_cons, ← neg, trim_cons, ih, trim_cons, trimCons, trimCons]
    by_cases h : trim t = [] ∧ a = 0
    · rw [ite_eq_left h, ite_eq_left ⟨by rw [h.1]; rfl, by rw [h.2, neg_zero]⟩]
      rfl
    · rw [ite_eq_right h, ite_eq_right ?_]
      · rfl
      · rintro ⟨h₁, h₂⟩
        refine h ⟨?_, by simpa using h₂⟩
        simpa [neg] using h₁

/-- The sign `±1` of the normalization. -/
def unit (g : List ℤ) : ℤ := if lead g < 0 then -1 else 1

/-- **The normalization as a scalar multiple**: `lll82Normalize g = (±1) · trim g`. -/
theorem lll82Normalize_eq_smul (g : List ℤ) : lll82Normalize g = smul (unit g) (trim g) := by
  rw [lll82Normalize, unit]
  split_ifs
  · rw [trim_neg, neg, smul]
    exact List.map_congr_left fun a _ => by ring
  · simp [smul]

/-- The normalization is the linear operation `axpyL [] (±1) (g.take |trim g|) 0`. -/
theorem lll82Normalize_eq_axpyL (g : List ℤ) :
    lll82Normalize g = PolyW.axpyL [] (unit g) (g.take (trim g).length) 0 := by
  rw [lll82Normalize_eq_smul, ← PolyW.trim_eq_take, PolyW.smul_eq_axpyL]

/-- The normalization is as long as the trimmed list. -/
theorem length_lll82Normalize (g : List ℤ) : (lll82Normalize g).length = (trim g).length := by
  rw [lll82Normalize_eq_smul, length_smul]

/-- The normalization is not longer than the list. -/
theorem length_lll82Normalize_le (g : List ℤ) : (lll82Normalize g).length ≤ g.length := by
  rw [length_lll82Normalize]
  exact length_trim_le g

/-- **Sizes of the normalization**: the entries of `lll82Normalize g` are bounded with those of
`g`. -/
theorem lll82Normalize_bound {g : List ℤ} {K : ℕ} (hK : IntListBound g K) :
    IntListBound (lll82Normalize g) K := by
  rw [lll82Normalize_eq_smul]
  intro a ha
  rw [smul, List.mem_map] at ha
  obtain ⟨b, hb, rfl⟩ := ha
  have hu : (unit g).natAbs = 1 := by unfold unit; split_ifs <;> rfl
  rw [Int.natAbs_mul, hu, one_mul]
  exact IntPolyW.trim_bound hK b hb

/-- The integer `±1` with sign cell `s ≤ 1`: the cells `[s, 1, 1]`. -/
theorem intAt_unit {w : ℕ} (hw : 2 ≤ w) {m : ℕ → ℕ} {q f s : ℕ} {z : ℤ}
    (hz : z = if s = 1 then -1 else 1) (hs : s ≤ 1) (h0 : m q = s) (h1 : m (q + 1) = 1)
    (h2 : m (q + 2) = 1) (hf : q + 3 ≤ f) : IntAt w m q z f := by
  have hnat : z.natAbs = 1 := by rw [hz]; split_ifs <;> rfl
  refine IntAt.of_natAt (N := 1) ?_ hnat ⟨holds_word (one_lt_radix hw) (by rw [h1])
    (by rw [show q + 1 + 1 = q + 2 by omega, h2]), ?_⟩
  · rw [h0, hz]
    interval_cases s <;> norm_num
  · unfold blockEnd
    rw [digitLen_word (one_lt_radix hw)]
    omega

end NormalizeW

/-! ### The normalization of an integer list -/

namespace NormalizeW

/-- Input: the integer list `g` (`IntListAt`; preserved). -/
abbrev pa : Fin 69 := 56
/-- The radix (preserved). -/
abbrev beta : Fin 69 := 57
/-- The frontier. -/
abbrev frontier : Fin 69 := 58
/-- Output: the address of `lll82Normalize g`. -/
abbrev res : Fin 69 := 59
/-- The length of `g`. -/
abbrev lg : Fin 69 := 60
/-- The trimmed length `|trim g|` (`TrimZ`). -/
abbrev tl : Fin 69 := 61
/-- A pointer to `lead g` (`TrimZ`). -/
abbrev ld : Fin 69 := 62
/-- `deg g` (`TrimZ`; unused). -/
abbrev dg : Fin 69 := 63
/-- The sign cell of `lead g`. -/
abbrev sg : Fin 69 := 64
/-- The address of the integer `±1`. -/
abbrev pc : Fin 69 := 65
/-- Constant one. -/
abbrev one : Fin 69 := 66
/-- Constant zero. -/
abbrev zero : Fin 69 := 67
/-- Address scratch. -/
abbrev addr : Fin 69 := 68

/-- The bank of `TrimZ`. -/
theorem h13 : 13 ≤ 69 := by norm_num
/-- The bank of `AxpyZ`. -/
theorem h56 : 56 ≤ 69 := by norm_num

/-- A register outside the bank of `TrimZ`. -/
theorem nb13 (j : Fin 69) (hj : 56 ≤ j.val := by decide) : ∀ i, natBank h13 i ≠ j :=
  fun i => natBank_ne h13 (by omega) i
/-- A register outside the bank of `AxpyZ`. -/
theorem nb56 (j : Fin 69) (hj : 56 ≤ j.val := by decide) : ∀ i, natBank h56 i ≠ j :=
  fun i => natBank_ne h56 hj i

/-- **The normalization** `lll82Normalize g = (±1) · trim g`: the trimmed length and the leading
coefficient (`TrimZ`), the integer `±1` with the sign cell of `lead g` at the frontier, and the
linear operation `axpyL [] (±1) (g.take |trim g|) 0` (`AxpyZ`), whose entries are fresh. -/
def program : Code .standard 69 := ram[
  lg ← *pa; one ← #1; zero ← #0;
  ⟪TrimZ.call h13 pa lg frontier tl ld dg⟫;
  sg ← *ld;
  pc ← frontier; *pc ← sg; addr ← pc + one; *addr ← one; addr ← addr + one; *addr ← one;
  frontier ← addr + one;
  ⟪AxpyZ.call h56 pa zero pa tl pc zero beta frontier res⟫ ]

/-- The instruction bound for `|g| = L` and entries below `2 ^ K`. -/
def time (L K : ℕ) : ℕ := TrimZ.time L + AxpyZ.time L 0 K 1 + 28

/-- The cells allocated: the zero integer of `TrimZ`, the integer `±1`, and the result. -/
def alloc (L K : ℕ) : ℕ := 5 + AxpyZ.alloc L 0 K 1

/-- **The normalization on the word RAM.** For an integer list `g` (`IntListAt`) at `pa` below the
frontier `f`, with entries below `2 ^ K`, and the radix in `beta`, the program writes
`lll82Normalize g` (fresh integers above `f`: `IntListAbove`) at the address left in `res`,
advancing the frontier to at most `f + alloc |g| K`, within `time |g| K` instructions. Memory below
`f`, the radix and `pa` are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 69) {g : List ℤ} {f K : ℕ}
    (hbeta : x.regs beta = radix w) (hf : x.regs frontier = f)
    (hg : IntListAt w x.mem (x.regs pa) g f) (hK : IntListBound g K)
    (hfit : Fits w (f + alloc g.length K)) :
    ∃ y, ExecWithin w program x y (time g.length K) ∧
      IntListAt w y.mem (y.regs res) (lll82Normalize g) (y.regs frontier) ∧
      IntListAbove w y.mem (y.regs res) (lll82Normalize g) f (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc g.length K ∧
      (∀ q < f, y.mem q = x.mem q) ∧ y.regs beta = radix w ∧ y.regs pa = x.regs pa := by
  obtain ⟨A, hA⟩ : ∃ A, x.regs pa = A := ⟨_, rfl⟩
  rw [hA] at hg ⊢
  have hAf : A + g.length < f := hg.1
  have hmA : x.mem A = g.length := hg.2.1
  have htl : (trim g).length ≤ g.length := length_trim_le g
  have hAl := AxpyZ.alloc_mono htl (le_refl 0) (le_refl K) (le_refl 1)
  have hAt := AxpyZ.time_mono htl (le_refl 0) (le_refl K) (le_refl 1)
  have hfit' : Fits w (f + (5 + AxpyZ.alloc g.length 0 K 1)) := hfit
  have h1 : Fits w 1 := fits_one (by omega)
  unfold program
  refine WP.exists_execWithin ?_
  wram_exec [hA, hmA]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have g₁ : ∀ r : Fin 69, r ≠ lg → r ≠ one → r ≠ zero → x₁.regs r = x.regs r := by
    intro r b₁ b₂ b₃; subst hx₁; wram_simp
  have e₁ : x₁.regs lg = g.length ∧ x₁.regs one = 1 ∧ x₁.regs zero = 0 := by
    subst hx₁; refine ⟨?_, ?_, ?_⟩ <;> wram_simp [hmA]
  wram_call (TrimZ.call_exec h13 (nb13 lg) (nb13 frontier) (nb13 tl) (nb13 ld) (nb13 dg)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hw x₁ (l := g) (f := f)
    (by rw [g₁ frontier (by decide) (by decide) (by decide), hf])
    (by rw [g₁ pa (by decide) (by decide) (by decide), hA, em₁]; exact hg.toView) e₁.1
    (hfit'.of_le (by omega)))
    with x₂ ⟨h₂tl, -, h₂ld, h₂F, h₂m, h₂o⟩
  have g₂ : ∀ r : Fin 69, 56 ≤ r.val → r ≠ tl → r ≠ ld → r ≠ dg → r ≠ frontier →
      x₂.regs r = x₁.regs r := fun r hr b₁ b₂ b₃ b₄ => h₂o r (nb13 r hr) b₁ b₂ b₃ b₄
  have hreg₂ (r : Fin 69) (hr : 56 ≤ r.val := by decide) (b₁ : r ≠ tl := by decide)
      (b₂ : r ≠ ld := by decide) (b₃ : r ≠ dg := by decide) (b₄ : r ≠ frontier := by decide)
      (b₅ : r ≠ lg := by decide) (b₆ : r ≠ one := by decide) (b₇ : r ≠ zero := by decide) :
      x₂.regs r = x.regs r := by rw [g₂ r hr b₁ b₂ b₃ b₄, g₁ r b₅ b₆ b₇]
  have k₂ : x₂.regs one = 1 ∧ x₂.regs zero = 0 := by
    rw [g₂ one (by decide) (by decide) (by decide) (by decide) (by decide),
      g₂ zero (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact ⟨e₁.2.1, e₁.2.2⟩
  obtain ⟨LD, hLD⟩ : ∃ P, x₂.regs ld = P := ⟨_, rfl⟩
  rw [hLD] at h₂ld
  obtain ⟨S, hS⟩ : ∃ S, (if lead g < 0 then 1 else 0) = S := ⟨_, rfl⟩
  have hsg : x₂.mem LD = S := by rw [h₂ld.1, hS]
  have hS1 : S ≤ 1 := by rw [← hS]; split_ifs <;> omega
  have hf₃ : Fits w (f + 2 + 1) := hfit'.of_le (by omega)
  have hf₄ : Fits w (f + 2 + 1 + 1) := hfit'.of_le (by omega)
  have hf₅ : Fits w (f + 2 + 1 + 1 + 1) := hfit'.of_le (by omega)
  wram_exec [hLD, hsg, h₂F, k₂.1]
  refine WP.name fun x₃ hx₃ => ?_
  have em₃ : x₃.mem = Function.update (Function.update (Function.update x₂.mem (f + 2) S)
      (f + 2 + 1) 1) (f + 2 + 1 + 1) 1 := by subst hx₃; rfl
  have hm₃ : ∀ q < f, x₃.mem q = x.mem q := fun q hq => by
    rw [em₃, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), h₂m q hq, em₁]
  have k₃ : x₃.regs pc = f + 2 ∧ x₃.regs frontier = f + 5 ∧ x₃.regs zero = 0 ∧
      x₃.regs pa = A ∧ x₃.regs tl = (trim g).length ∧ x₃.regs beta = radix w := by
    subst hx₃
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> wram_simp [k₂.2, hreg₂ pa, hA, h₂tl, hreg₂ beta, hbeta]
  obtain ⟨k₃pc, k₃F, k₃zero, k₃pa, k₃tl, k₃beta⟩ := k₃
  have hu : unit g = if S = 1 then -1 else 1 := by
    rw [unit, ← hS]
    by_cases h : lead g < 0
    · rw [ite_eq_left h, ite_eq_left h, ite_eq_left rfl]
    · rw [ite_eq_right h, ite_eq_right h, ite_eq_right (by norm_num)]
  have hc : IntAt w x₃.mem (f + 2) (unit g) (f + 5) :=
    intAt_unit hw hu hS1 (by rw [em₃]; simp) (by rw [em₃]; simp)
      (by rw [em₃, show f + 2 + 2 = f + 2 + 1 + 1 by omega, Function.update_self]) (by omega)
  have hb : IntView w x₃.mem A (g.take (trim g).length) (f + 5) :=
    ((hg.take (trim g).length).mono_mem hm₃).mono (by omega)
  have hlb : (g.take (trim g).length).length = (trim g).length := by
    rw [List.length_take]
    omega
  have hKb : IntListBound (g.take (trim g).length) K := by
    rw [← PolyW.trim_eq_take]
    exact IntPolyW.trim_bound hK
  wram_call (AxpyZ.call_exec h56 (nb56 zero) (nb56 pa) (nb56 tl) (nb56 pc) (nb56 zero)
    (nb56 beta) (nb56 frontier) (nb56 res) (by decide) hw x₃ (a := []) (b := g.take (trim g).length)
    (c := unit g) (k := 0) (f := f + 5) (Ka := 0) (Kb := K) (Kc := 1) k₃beta k₃F k₃zero
    (by rw [k₃pa]; exact AxpyZ.view_nil (by omega)) k₃zero (by rw [k₃pa]; exact hb)
    (by rw [k₃tl, hlb]) (by rw [k₃pc]; exact hc) (fun _ h => absurd h (by simp)) hKb
    (by unfold unit; split_ifs <;> norm_num)
    (by rw [← lll82Normalize_eq_axpyL, length_lll82Normalize]; exact hfit'.of_le (by omega)))
    with y ⟨hres, hlist, hab, hhi, hmem, hout⟩
  rw [← lll82Normalize_eq_axpyL] at hlist hab hhi
  rw [length_lll82Normalize] at hhi
  rw [← lll82Normalize_eq_axpyL, length_lll82Normalize]
  have hres' : y.regs res = f + 5 := hres
  have hFlo : f + 5 ≤ y.regs frontier := by
    have := hlist.1
    omega
  rw [hres']
  refine ⟨by unfold time; omega, hlist, hab.anti (L' := f) (by omega), by omega,
    by unfold alloc; omega, fun q hq => by rw [hmem q (by omega), hm₃ q hq], ?_, ?_⟩
  · rw [hout beta (nb56 beta) (by decide) (by decide), k₃beta]
  · rw [hout pa (nb56 pa) (by decide) (by decide), k₃pa]

/-- `NormalizeW.exec` on renamed registers. -/
theorem exec_rename {r w : ℕ} (g' : Fin 69 → Fin r) (hg' : g'.Injective) (hw : 2 ≤ w)
    (x : Data r) {g : List ℤ} {f K : ℕ} (hbeta : x.regs (g' beta) = radix w)
    (hf : x.regs (g' frontier) = f) (hg : IntListAt w x.mem (x.regs (g' pa)) g f)
    (hK : IntListBound g K) (hfit : Fits w (f + alloc g.length K)) :
    ∃ y, ExecWithin w (program.rename g') x y (time g.length K) ∧
      IntListAt w y.mem (y.regs (g' res)) (lll82Normalize g) (y.regs (g' frontier)) ∧
      IntListAbove w y.mem (y.regs (g' res)) (lll82Normalize g) f (y.regs (g' frontier)) ∧
      f ≤ y.regs (g' frontier) ∧ y.regs (g' frontier) ≤ f + alloc g.length K ∧
      (∀ q < f, y.mem q = x.mem q) ∧ y.regs (g' beta) = radix w ∧
      y.regs (g' pa) = x.regs (g' pa) ∧ ∀ j, (∀ i, g' i ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩, hframe⟩ :=
    ExecWithin.rename_post hg' (exec hw (x.comap g') hbeta hf hg hK hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, hframe⟩

/-- Call `NormalizeW.program` in the bank `0, …, 68` of a file of `n ≥ 69` registers: copy the
arguments from `rpa`, `rbeta`, `rfr`, run, copy the address of the result to `rres` and the new
frontier to `rfr`. -/
def call {n : ℕ} (h : 69 ≤ n) (rpa rbeta rfr rres : Fin n) : Code .standard n :=
  let g := natBank h
  let bpa := g pa; let bbeta := g beta; let bfr := g frontier; let bres := g res
  ram[ bpa ← rpa; bbeta ← rbeta; bfr ← rfr; ⟪program.rename g⟫; rres ← bres; rfr ← bfr ]

/-- **Calling the normalization.** `NormalizeW.exec` through `call`, for caller registers outside
the bank: `lll82Normalize g` (fresh, above the frontier `f`) at the address in `rres`, the new
frontier in `rfr`; every register outside the bank other than `rres` and `rfr` is unchanged. -/
theorem call_exec {n w : ℕ} (h : 69 ≤ n) {rpa rbeta rfr rres : Fin n}
    (hrbeta : ∀ i, natBank h i ≠ rbeta) (hrfr : ∀ i, natBank h i ≠ rfr)
    (hrres : ∀ i, natBank h i ≠ rres) (hrf : rres ≠ rfr) (hw : 2 ≤ w) (x : Data n)
    {g : List ℤ} {f K : ℕ} (hbeta : x.regs rbeta = radix w) (hf : x.regs rfr = f)
    (hg : IntListAt w x.mem (x.regs rpa) g f) (hK : IntListBound g K)
    (hfit : Fits w (f + alloc g.length K)) :
    ∃ y, ExecWithin w (call h rpa rbeta rfr rres) x y (time g.length K + 5) ∧
      IntListAt w y.mem (y.regs rres) (lll82Normalize g) (y.regs rfr) ∧
      IntListAbove w y.mem (y.regs rres) (lll82Normalize g) f (y.regs rfr) ∧
      f ≤ y.regs rfr ∧ y.regs rfr ≤ f + alloc g.length K ∧ (∀ q < f, y.mem q = x.mem q) ∧
      ∀ j, (∀ i, natBank h i ≠ j) → j ≠ rres → j ≠ rfr → y.regs j = x.regs j := by
  unfold call
  dsimp only
  wram_exec
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have e₁ : x₁.regs (natBank h beta) = radix w := by subst hx₁; wram_simp [hbeta]
  have e₂ : x₁.regs (natBank h frontier) = f := by subst hx₁; wram_simp [hf]
  have e₃ : x₁.regs (natBank h pa) = x.regs rpa := by subst hx₁; wram_simp
  have ex : ∀ j, (∀ i, natBank h i ≠ j) → x₁.regs j = x.regs j := by
    intro j hj; subst hx₁; wram_simp
  wram_call (NormalizeW.exec hw (x₁.comap (natBank h)) (g := g) (f := f) (K := K) e₁ e₂
    (by show IntListAt w x₁.mem (x₁.regs (natBank h pa)) g f; rw [em₁, e₃]; exact hg) hK hfit)
    renamed (natBank_injective h) with y ⟨⟨hlist, hab, hlo, hhi, hmem, -, -⟩, hout⟩
  wram_exec
  refine ⟨by wram_simp; exact hlist, by wram_simp; exact hab,
    by wram_simp; exact hlo, by wram_simp; exact hhi, fun q hq => ?_, fun j hj h1 h2 => ?_⟩
  · wram_simp
    rw [hmem q hq, em₁]
  · wram_simp
    rw [hout j hj, ex j hj]

/-- `NormalizeW.time` is monotone. -/
theorem time_mono {L L' K K' : ℕ} (hL : L ≤ L') (hK : K ≤ K') : time L K ≤ time L' K' := by
  unfold time
  have h₁ := DivExactZW.trimZ_time_mono hL
  have h₂ := AxpyZ.time_mono hL (le_refl 0) hK (le_refl 1)
  omega

/-- `NormalizeW.alloc` is monotone. -/
theorem alloc_mono {L L' K K' : ℕ} (hL : L ≤ L') (hK : K ≤ K') : alloc L K ≤ alloc L' K' := by
  unfold alloc
  have := AxpyZ.alloc_mono hL (le_refl 0) hK (le_refl 1)
  omega

/-- **The instruction bound is polynomial**: `time L K ≤ 500 (P + 1)²` for `L, K ≤ P`. -/
theorem time_le_poly {L K P : ℕ} (hL : L ≤ P) (hK : K ≤ P) : time L K ≤ 500 * (P + 1) ^ 2 := by
  have h₁ := time_mono hL hK
  have h₂ : time P P ≤ 500 * (P + 1) ^ 2 := by
    unfold time TrimZ.time AxpyZ.time AxpyZ.stepTime IntMul.time IntAdd.time
    ring_nf
    omega
  omega

/-- **The memory bound is polynomial**: `alloc L K ≤ 30 (P + 1)²` for `L, K ≤ P`. -/
theorem alloc_le_poly {L K P : ℕ} (hL : L ≤ P) (hK : K ≤ P) : alloc L K ≤ 30 * (P + 1) ^ 2 := by
  have h₁ := alloc_mono hL hK
  have h₂ : alloc P P ≤ 30 * (P + 1) ^ 2 := by
    unfold alloc AxpyZ.alloc AxpyZ.stepAlloc IntMul.alloc IntAdd.alloc
    rw [max_eq_right (by omega)]
    ring_nf
    omega
  omega

end NormalizeW

/-! ### Normalizing every list of a list of lists -/

namespace MapNormalizeW

/-- Input: the list of integer lists `Ls` (`IntListListAt`; preserved). -/
abbrev pl : Fin 79 := 69
/-- The radix (preserved). -/
abbrev beta : Fin 79 := 70
/-- The frontier. -/
abbrev frontier : Fin 79 := 71
/-- Output: the address of `Ls.map lll82Normalize`. -/
abbrev res : Fin 79 := 72
/-- Constant one. -/
abbrev one : Fin 79 := 73
/-- The number `N = |Ls|` of lists. -/
abbrev nn : Fin 79 := 74
/-- The loop index `i`. -/
abbrev ii : Fin 79 := 75
/-- Address scratch. -/
abbrev addr : Fin 79 := 76
/-- The pointer to `Ls[i]`. -/
abbrev u : Fin 79 := 77
/-- The pointer to `lll82Normalize Ls[i]`. -/
abbrev v : Fin 79 := 78

/-- The bank of `NormalizeW`. -/
theorem h69 : 69 ≤ 79 := by norm_num

/-- A register outside the bank of `NormalizeW`. -/
theorem nb (j : Fin 79) (hj : 69 ≤ j.val := by decide) : ∀ i, natBank h69 i ≠ j :=
  fun i => natBank_ne h69 hj i

/-- One list: normalize `Ls[i]` at the frontier (`NormalizeW`) and write its address in the cell
`f + 1 + i`. -/
def body : Code .standard 79 := ram[
  addr ← pl + ii; addr ← addr + one; u ← *addr;
  ⟪NormalizeW.call h69 u beta frontier v⟫;
  addr ← res + ii; addr ← addr + one; *addr ← v;
  ii ← ii + one ]

/-- **The normalized lists** `Ls.map lll82Normalize`: the length `N` and the `N` pointer cells at
the frontier, then one normalization per list. -/
def program : Code .standard 79 := ram[
  one ← #1; nn ← *pl; res ← frontier; *res ← nn; addr ← res + nn; frontier ← addr + one;
  ii ← #0;
  while ii < nn do [ ⟪body⟫ ] ]

/-- The instruction bound of one list, of length at most `L` with entries below `2 ^ K`. -/
def stepTime (L K : ℕ) : ℕ := NormalizeW.time L K + 12

/-- The instruction bound for `N` lists of length at most `L` with entries below `2 ^ K`. -/
def time (N L K : ℕ) : ℕ := N * (stepTime L K + 2) + 9

/-- The cells allocated: the length and pointer cells, and `N` normalizations. -/
def alloc (N L K : ℕ) : ℕ := N + 1 + N * NormalizeW.alloc L K

/-- The loop invariant after `n` lists. -/
def Inv (w A N f E : ℕ) (M₀ : ℕ → ℕ) (Ls : List (List ℤ)) (n : ℕ) (y : Data 79) : Prop :=
  y.regs pl = A ∧ y.regs beta = radix w ∧ y.regs res = f ∧ y.regs one = 1 ∧ y.regs nn = N ∧
    f + N + 1 ≤ y.regs frontier ∧ y.regs frontier ≤ f + N + 1 + n * E ∧
    (∀ a < f, y.mem a = M₀ a) ∧ y.mem f = N ∧
    ∀ j < n, IntListAbove w y.mem (y.mem (f + 1 + j)) (lll82Normalize (Ls.getD j []))
      (f + N + 1) (y.regs frontier)

/-- **One list** keeps the invariant. -/
theorem body_step {w : ℕ} (hw : 2 ≤ w) {Ls : List (List ℤ)} {A f L K : ℕ} {M₀ : ℕ → ℕ}
    (hLs : IntListListAt w M₀ A Ls f) (hL : ∀ l ∈ Ls, l.length ≤ L)
    (hK : ∀ l ∈ Ls, IntListBound l K) (hfit : Fits w (f + alloc Ls.length L K)) (y : Data 79)
    (hy : Inv w A Ls.length f (NormalizeW.alloc L K) M₀ Ls (y.regs ii) y)
    (hn : y.regs ii < Ls.length) :
    ∃ z, ExecWithin w body y z (stepTime L K) ∧
      Inv w A Ls.length f (NormalizeW.alloc L K) M₀ Ls (y.regs ii + 1) z ∧
      z.regs ii = y.regs ii + 1 := by
  obtain ⟨hpl, hbeta, hres, hone, hnn, hF₀, hFn, hM, hf, hdone⟩ := hy
  obtain ⟨n, hnv⟩ : ∃ n, y.regs ii = n := ⟨_, rfl⟩
  rw [hnv] at hn hFn hdone ⊢
  obtain ⟨F, hFe⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
  rw [hFe] at hF₀ hFn hdone
  obtain ⟨N, hN⟩ : ∃ N, Ls.length = N := ⟨_, rfl⟩
  rw [hN] at hn hF₀ hFn hdone hnn hf ⊢
  obtain ⟨E, hE⟩ : ∃ E, NormalizeW.alloc L K = E := ⟨_, rfl⟩
  rw [hE] at hFn ⊢
  have hfit' : Fits w (f + (N + 1 + N * E)) := by
    have : alloc Ls.length L K = N + 1 + N * E := by rw [alloc, hN, hE]
    rw [← this]
    exact hfit
  have hAf : A + N < f := by have := hLs.1; omega
  have h1 : Fits w 1 := fits_one (by omega)
  have hnext : (n + 1) * E ≤ N * E := Nat.mul_le_mul_right E (by omega)
  have hstep : (n + 1) * E = n * E + E := by ring
  have hfa : Fits w (A + n + 1) := hfit'.of_le (by omega)
  have hfb : Fits w (f + n + 1) := hfit'.of_le (by omega)
  have hfn : Fits w (n + 1) := hfit'.of_le (by omega)
  -- the list `Ls[n]`
  have hnL : n < Ls.length := by omega
  have hmem : Ls.getD n [] ∈ Ls := by rw [List.getD_eq_getElem _ _ hnL]; exact List.getElem_mem _
  obtain ⟨P, hP⟩ : ∃ P, M₀ (A + 1 + n) = P := ⟨_, rfl⟩
  have hPl : IntListAt w M₀ P (Ls.getD n []) f := by
    rw [← hP, List.getD_eq_getElem _ _ hnL]
    exact hLs.2.2 n hnL
  have hread : y.mem (A + n + 1) = P := by
    rw [hM _ (by omega), show A + n + 1 = A + 1 + n by omega, hP]
  have hAl : NormalizeW.alloc (Ls.getD n []).length K ≤ E := by
    rw [← hE]
    exact NormalizeW.alloc_mono (hL _ hmem) le_rfl
  have hTl := NormalizeW.time_mono (hL _ hmem) (le_refl K)
  unfold body stepTime
  wram_exec [hpl, hnv, hone, hread]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
  have k₁ : y₁.regs u = P ∧ y₁.regs beta = radix w ∧ y₁.regs frontier = F := by
    subst hy₁
    refine ⟨?_, ?_, ?_⟩ <;> wram_simp [hbeta, hFe]
  wram_call (NormalizeW.call_exec h69 (nb beta) (nb frontier) (nb v) (by decide) hw y₁
    (g := Ls.getD n []) (f := F) (K := K) k₁.2.1 k₁.2.2
    (by rw [k₁.1, em₁]
        exact (hPl.mono_mem fun a ha => hM a ha).mono (by omega))
    (hK _ hmem) (hfit'.of_le (by omega)))
    with y₂ ⟨hlist₂, hab₂, hlo₂, hhi₂, hm₂, hout₂⟩
  obtain ⟨F₂, hF₂⟩ : ∃ F', y₂.regs frontier = F' := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V, y₂.regs v = V := ⟨_, rfl⟩
  rw [hF₂, hV] at hab₂ hlist₂
  rw [hF₂] at hlo₂ hhi₂
  have hreg₂ (q : Fin 79) (hq : 69 ≤ q.val := by decide) (b₁ : q ≠ v := by decide)
      (b₂ : q ≠ frontier := by decide) : y₂.regs q = y₁.regs q := hout₂ q (nb q hq) b₁ b₂
  have k₂ : y₂.regs res = f ∧ y₂.regs ii = n ∧ y₂.regs one = 1 := by
    rw [hreg₂ res, hreg₂ ii, hreg₂ one]
    subst hy₁
    refine ⟨?_, ?_, ?_⟩ <;> wram_simp [hres, hnv, hone]
  have hVlo : F ≤ V := hab₂.1
  wram_exec [k₂.1, k₂.2.1, k₂.2.2, hV]
  refine ⟨?_, by wram_simp⟩
  unfold Inv
  wram_simp [hreg₂ pl, hreg₂ beta, hreg₂ res, hreg₂ one, hreg₂ nn, hF₂]
  subst hy₁
  wram_simp [hpl, hbeta, hres, hone, hnn]
  simp only [Data.write_mem, Data.set_mem]
  have hmy : ∀ a < F, y₂.mem a = y.mem a := fun a ha => by rw [hm₂ a ha, em₁]
  refine ⟨by omega, by omega, fun a ha => ?_, ?_, fun j hj => ?_⟩
  · rw [Function.update_of_ne (by omega), hmy a (by omega)]
    exact hM a ha
  · rw [hmy f (by omega)]
    exact hf
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
    · rw [Function.update_of_ne (by omega), hmy _ (by omega)]
      refine IntListAbove.update_of_lt ?_ (by omega)
      exact ((hdone j hj).mono_mem fun a ha => hmy a ha).mono (by omega)
    · rw [show f + 1 + j = f + j + 1 by omega, Function.update_self]
      exact IntListAbove.update_of_lt (hab₂.anti (by omega)) (by omega)

/-- **The normalized lists on the word RAM.** For a list `Ls` of integer lists (`IntListListAt`) at
`pl` below the frontier `f`, every list of length at most `L` with entries below `2 ^ K`, and the
radix in `beta`, the program writes `Ls.map lll82Normalize` at `f` (`IntListListAt`; the
normalized lists are fresh, above `f + |Ls| + 1`), leaves `f` in `res` and advances the frontier to
at most `f + alloc |Ls| L K`, within `time |Ls| L K` instructions. Memory below `f`, the radix and
`pl` are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 79) {Ls : List (List ℤ)} {f L K : ℕ}
    (hbeta : x.regs beta = radix w) (hf : x.regs frontier = f)
    (hLs : IntListListAt w x.mem (x.regs pl) Ls f) (hL : ∀ l ∈ Ls, l.length ≤ L)
    (hK : ∀ l ∈ Ls, IntListBound l K) (hfit : Fits w (f + alloc Ls.length L K)) :
    ∃ y, ExecWithin w program x y (time Ls.length L K) ∧
      y.regs res = f ∧ IntListListAt w y.mem f (Ls.map lll82Normalize) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc Ls.length L K ∧
      (∀ q < f, y.mem q = x.mem q) ∧ y.regs beta = radix w ∧ y.regs pl = x.regs pl := by
  obtain ⟨A, hA⟩ : ∃ A, x.regs pl = A := ⟨_, rfl⟩
  rw [hA] at hLs ⊢
  obtain ⟨N, hN⟩ : ∃ N, Ls.length = N := ⟨_, rfl⟩
  have hfit' : Fits w (f + (N + 1 + N * NormalizeW.alloc L K)) := by
    have : alloc Ls.length L K = N + 1 + N * NormalizeW.alloc L K := by rw [alloc, hN]
    rw [← this]
    exact hfit
  have h1 : Fits w 1 := fits_one (by omega)
  have hAf : A + N < f := by have := hLs.1; omega
  have hmA : x.mem A = N := by rw [← hN]; exact hLs.2.1
  have hfN : Fits w (f + N) := hfit'.of_le (by omega)
  have hfN1 : Fits w (f + N + 1) := hfit'.of_le (by omega)
  have hfN' : Fits w N := hfit'.of_le (by omega)
  unfold program
  wram_exec [hA, hmA, hf]
  refine WP.name fun x₀ hx₀ => ?_
  have hI : Inv w A Ls.length f (NormalizeW.alloc L K) x.mem Ls (x₀.regs ii) x₀ := by
    subst hx₀
    unfold Inv
    wram_simp [hA, hf, hbeta, hN]
    exact ⟨by omega, by omega, fun a' ha' => by wram_simp, fun j hj => hj.elim⟩
  have hi₀ : x₀.regs ii = 0 := by subst hx₀; wram_simp
  obtain ⟨y, hy, hyI, -⟩ := ExecWithin.loop_count (index := ii) (limit := nn)
    (N := Ls.length) (T := stepTime L K) (body := body)
    (fun n y => Inv w A Ls.length f (NormalizeW.alloc L K) x.mem Ls n y)
    (fun y hy => hy.2.2.2.2.1)
    (fun y hy hn => body_step hw hLs hL hK hfit y hy hn) (by omega) hI
  rw [hi₀, Nat.sub_zero] at hy
  refine WP.of_execWithin hy ?_
  obtain ⟨hpl', hbeta', hres', -, -, hF₀', hFn', hM', hf', hdone⟩ := hyI
  rw [hN] at hF₀' hFn' hdone hf'
  refine ⟨by unfold time; omega, hres', ⟨by simp; omega, by simp [hf', hN], ?_⟩,
    by omega, by unfold alloc; rw [hN]; omega, hM', hbeta', hpl'⟩
  intro i hi
  rw [List.length_map] at hi
  have h := (hdone i (by omega)).2.1
  rw [List.getD_eq_getElem _ _ hi] at h
  rw [List.getElem_map]
  exact h

/-- `MapNormalizeW.exec` on renamed registers. -/
theorem exec_rename {r w : ℕ} (g : Fin 79 → Fin r) (hg : g.Injective) (hw : 2 ≤ w) (x : Data r)
    {Ls : List (List ℤ)} {f L K : ℕ} (hbeta : x.regs (g beta) = radix w)
    (hf : x.regs (g frontier) = f) (hLs : IntListListAt w x.mem (x.regs (g pl)) Ls f)
    (hL : ∀ l ∈ Ls, l.length ≤ L) (hK : ∀ l ∈ Ls, IntListBound l K)
    (hfit : Fits w (f + alloc Ls.length L K)) :
    ∃ y, ExecWithin w (program.rename g) x y (time Ls.length L K) ∧
      y.regs (g res) = f ∧ IntListListAt w y.mem f (Ls.map lll82Normalize) (y.regs (g frontier)) ∧
      f ≤ y.regs (g frontier) ∧ y.regs (g frontier) ≤ f + alloc Ls.length L K ∧
      (∀ q < f, y.mem q = x.mem q) ∧ y.regs (g beta) = radix w ∧
      y.regs (g pl) = x.regs (g pl) ∧ ∀ j, (∀ i, g i ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hbeta hf hLs hL hK hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, hframe⟩

/-- Call `MapNormalizeW.program` in the bank `0, …, 78` of a file of `n ≥ 79` registers: copy the
arguments from `rpl`, `rbeta`, `rfr`, run, copy the address of the result to `rres` and the new
frontier to `rfr`. -/
def call {n : ℕ} (h : 79 ≤ n) (rpl rbeta rfr rres : Fin n) : Code .standard n :=
  let g := natBank h
  let bpl := g pl; let bbeta := g beta; let bfr := g frontier; let bres := g res
  ram[ bpl ← rpl; bbeta ← rbeta; bfr ← rfr; ⟪program.rename g⟫; rres ← bres; rfr ← bfr ]

/-- **Calling the normalization of a list of lists.** `MapNormalizeW.exec` through `call`, for
caller registers outside the bank: `Ls.map lll82Normalize` at the frontier `f` (its address in
`rres`), the new frontier in `rfr`; every register outside the bank other than `rres` and `rfr` is
unchanged. -/
theorem call_exec {n w : ℕ} (h : 79 ≤ n) {rpl rbeta rfr rres : Fin n}
    (hrbeta : ∀ i, natBank h i ≠ rbeta) (hrfr : ∀ i, natBank h i ≠ rfr)
    (hrres : ∀ i, natBank h i ≠ rres) (hrf : rres ≠ rfr) (hw : 2 ≤ w) (x : Data n)
    {Ls : List (List ℤ)} {f L K : ℕ} (hbeta : x.regs rbeta = radix w) (hf : x.regs rfr = f)
    (hLs : IntListListAt w x.mem (x.regs rpl) Ls f) (hL : ∀ l ∈ Ls, l.length ≤ L)
    (hK : ∀ l ∈ Ls, IntListBound l K) (hfit : Fits w (f + alloc Ls.length L K)) :
    ∃ y, ExecWithin w (call h rpl rbeta rfr rres) x y (time Ls.length L K + 5) ∧
      y.regs rres = f ∧ IntListListAt w y.mem f (Ls.map lll82Normalize) (y.regs rfr) ∧
      f ≤ y.regs rfr ∧ y.regs rfr ≤ f + alloc Ls.length L K ∧ (∀ q < f, y.mem q = x.mem q) ∧
      ∀ j, (∀ i, natBank h i ≠ j) → j ≠ rres → j ≠ rfr → y.regs j = x.regs j := by
  unfold call
  dsimp only
  wram_exec
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have e₁ : x₁.regs (natBank h beta) = radix w := by subst hx₁; wram_simp [hbeta]
  have e₂ : x₁.regs (natBank h frontier) = f := by subst hx₁; wram_simp [hf]
  have e₃ : x₁.regs (natBank h pl) = x.regs rpl := by subst hx₁; wram_simp
  have ex : ∀ j, (∀ i, natBank h i ≠ j) → x₁.regs j = x.regs j := by
    intro j hj; subst hx₁; wram_simp
  wram_call (MapNormalizeW.exec hw (x₁.comap (natBank h)) (Ls := Ls) (f := f) (L := L) (K := K)
    e₁ e₂
    (by show IntListListAt w x₁.mem (x₁.regs (natBank h pl)) Ls f; rw [em₁, e₃]; exact hLs) hL hK
    hfit)
    renamed (natBank_injective h) with y ⟨⟨hres, hlist, hlo, hhi, hmem, -, -⟩, hout⟩
  wram_exec [hres]
  refine ⟨by wram_simp, by wram_simp; exact hlist, by wram_simp; exact hlo, by wram_simp; exact hhi,
    fun q hq => ?_, fun j hj h1 h2 => ?_⟩
  · wram_simp
    rw [hmem q hq, em₁]
  · wram_simp
    rw [hout j hj, ex j hj]

/-- `MapNormalizeW.time` is monotone. -/
theorem time_mono {N N' L L' K K' : ℕ} (hN : N ≤ N') (hL : L ≤ L') (hK : K ≤ K') :
    time N L K ≤ time N' L' K' := by
  unfold time stepTime
  have h₁ := NormalizeW.time_mono hL hK
  have := Nat.mul_le_mul hN (show NormalizeW.time L K + 12 + 2 ≤ NormalizeW.time L' K' + 12 + 2
    by omega)
  omega

/-- `MapNormalizeW.alloc` is monotone. -/
theorem alloc_mono {N N' L L' K K' : ℕ} (hN : N ≤ N') (hL : L ≤ L') (hK : K ≤ K') :
    alloc N L K ≤ alloc N' L' K' := by
  unfold alloc
  have := Nat.mul_le_mul hN (NormalizeW.alloc_mono hL hK)
  omega

/-- **The instruction bound is polynomial**: `time N L K ≤ 600 (P + 1)³` for `N, L, K ≤ P`. -/
theorem time_le_poly {N L K P : ℕ} (hN : N ≤ P) (hL : L ≤ P) (hK : K ≤ P) :
    time N L K ≤ 600 * (P + 1) ^ 3 := by
  have h₁ := time_mono hN hL hK
  have h₂ := NormalizeW.time_le_poly (le_refl P) (le_refl P)
  have h₃ : P * (NormalizeW.time P P + 12 + 2) ≤ (P + 1) * (500 * (P + 1) ^ 2 + 14) :=
    Nat.mul_le_mul (by omega) (by omega)
  have h₄ : (P + 1) * (500 * (P + 1) ^ 2 + 14) + 9 ≤ 600 * (P + 1) ^ 3 := by
    ring_nf
    omega
  have h₅ : time P P P = P * (NormalizeW.time P P + 12 + 2) + 9 := rfl
  omega

/-- **The memory bound is polynomial**: `alloc N L K ≤ 31 (P + 1)³` for `N, L, K ≤ P`. -/
theorem alloc_le_poly {N L K P : ℕ} (hN : N ≤ P) (hL : L ≤ P) (hK : K ≤ P) :
    alloc N L K ≤ 31 * (P + 1) ^ 3 := by
  have h₁ := alloc_mono hN hL hK
  have h₂ := NormalizeW.alloc_le_poly (le_refl P) (le_refl P)
  have h₃ : P * NormalizeW.alloc P P ≤ (P + 1) * (30 * (P + 1) ^ 2) :=
    Nat.mul_le_mul (by omega) h₂
  have h₄ : P + 1 + (P + 1) * (30 * (P + 1) ^ 2) ≤ 31 * (P + 1) ^ 3 := by
    ring_nf
    omega
  have h₅ : alloc P P P = P + 1 + P * NormalizeW.alloc P P := rfl
  omega

end MapNormalizeW

/-! ### Removing duplicates from a list of lists -/

namespace DedupW

/-- **`dedup` from the left**: the entry `n` is kept exactly when it does not occur after `n`. -/
theorem dedup_drop {Ls : List (List ℤ)} {n : ℕ} (hn : n < Ls.length) :
    (Ls.drop n).dedup = (if Ls.getD n [] ∈ Ls.drop (n + 1) then [] else [Ls.getD n []]) ++
      (Ls.drop (n + 1)).dedup := by
  rw [List.drop_eq_getElem_cons hn, List.getD_eq_getElem _ _ hn]
  split_ifs with h
  · rw [List.dedup_cons_of_mem h, List.nil_append]
  · rw [List.dedup_cons_of_notMem h, List.singleton_append]

/-- The entries after `n` up to `m`, one entry further. -/
theorem take_drop_succ {Ls : List (List ℤ)} {n m : ℕ} (hnm : n < m) (hm : m < Ls.length) :
    (Ls.drop (n + 1)).take (m + 1 - (n + 1)) =
      (Ls.drop (n + 1)).take (m - (n + 1)) ++ [Ls.getD m []] := by
  rw [show m + 1 - (n + 1) = m - (n + 1) + 1 by omega, List.take_add_one, List.getElem?_drop,
    show n + 1 + (m - (n + 1)) = m by omega, List.getElem?_eq_getElem hm, Option.toList_some,
    List.getD_eq_getElem _ _ hm]

/-- All entries after `n`. -/
theorem take_drop_all (Ls : List (List ℤ)) (n : ℕ) :
    (Ls.drop (n + 1)).take (Ls.length - (n + 1)) = Ls.drop (n + 1) :=
  List.take_of_length_le (by simp)

/-- Input of `IntListEqW`: the first list (bank register `IntListEqW.pa`). -/
abbrev ePa : Fin 41 := 18
/-- Input of `IntListEqW`: the second list (bank register `IntListEqW.pb`). -/
abbrev ePb : Fin 41 := 19
/-- Input: the list of integer lists `Ls` (`IntListListAt`; preserved). -/
abbrev pl : Fin 41 := 27
/-- The frontier. -/
abbrev frontier : Fin 41 := 28
/-- Output: the address of `Ls.dedup`. -/
abbrev res : Fin 41 := 29
/-- Constant one. -/
abbrev one : Fin 41 := 30
/-- The number `N = |Ls|` of lists. -/
abbrev nn : Fin 41 := 31
/-- The outer index `i`. -/
abbrev ii : Fin 41 := 32
/-- The inner index `j`. -/
abbrev jj : Fin 41 := 33
/-- The number of entries kept so far. -/
abbrev kk : Fin 41 := 34
/-- `1` while `Ls[i]` was not found after `i`, else `0`. -/
abbrev nf : Fin 41 := 35
/-- Address scratch. -/
abbrev addr : Fin 41 := 36
/-- The pointer to `Ls[i]`. -/
abbrev u : Fin 41 := 37
/-- The pointer to `Ls[j]`. -/
abbrev v : Fin 41 := 38
/-- The answer of `IntListEqW`. -/
abbrev eq : Fin 41 := 39
/-- Scratch. -/
abbrev t : Fin 41 := 40

/-- The bank of `IntListEqW`. -/
theorem h27 : 27 ≤ 41 := by norm_num

/-- A register outside the bank of `IntListEqW`. -/
theorem nb (j : Fin 41) (hj : 27 ≤ j.val := by decide) : ∀ i, natBank h27 i ≠ j :=
  fun i => natBank_ne h27 hj i

/-- One comparison: `nf ← nf · (1 − [Ls[i] = Ls[j]])` (`IntListEqW`). -/
def inner : Code .standard 41 := ram[
  addr ← pl + jj; addr ← addr + one; v ← *addr;
  ⟪IntListEqW.call h27 u v eq⟫;
  t ← one - eq; nf ← nf * t;
  jj ← jj + one ]

/-- One entry `Ls[i]`: compare it with every later entry, write its pointer in the cell
`f + 1 + k`, and keep it (`k ← k + 1`) if it was not found. -/
def outer : Code .standard 41 := ram[
  addr ← pl + ii; addr ← addr + one; u ← *addr;
  nf ← #1; jj ← ii + one;
  while jj < nn do [ ⟪inner⟫ ];
  addr ← res + kk; addr ← addr + one; *addr ← u;
  kk ← kk + nf;
  ii ← ii + one ]

/-- **`Ls.dedup`**: the entries without a later copy, in order, as pointers in a fresh array at the
frontier, and their number in its first cell. -/
def program : Code .standard 41 := ram[
  one ← #1; nn ← *pl; res ← frontier; addr ← res + nn; frontier ← addr + one; kk ← #0;
  ii ← #0;
  while ii < nn do [ ⟪outer⟫ ];
  *res ← kk ]

/-- The instruction bound of one comparison, for lists of length at most `L` with entries below
`2 ^ K`. -/
def innerTime (L K : ℕ) : ℕ := IntListEqW.time L K + 9

/-- The instruction bound of one entry, for `N` lists. -/
def outerTime (N L K : ℕ) : ℕ := N * (innerTime L K + 2) + 12

/-- The instruction bound for `N` lists of length at most `L` with entries below `2 ^ K`. -/
def time (N L K : ℕ) : ℕ := N * (outerTime N L K + 2) + 10

/-- The cells allocated for `N` lists: the length cell and `N` pointer cells. -/
def alloc (N : ℕ) : ℕ := N + 1

/-- The invariant of the comparisons of `Ls[n]` with the entries `n + 1, …, m − 1`. -/
def InnerInv (A U R Kk F n : ℕ) (M : ℕ → ℕ) (Ls : List (List ℤ)) (m : ℕ) (y : Data 41) : Prop :=
  n + 1 ≤ m ∧ y.regs pl = A ∧ y.regs one = 1 ∧ y.regs nn = Ls.length ∧ y.regs u = U ∧
    y.regs res = R ∧ y.regs kk = Kk ∧ y.regs ii = n ∧ y.regs frontier = F ∧ y.mem = M ∧
    y.regs nf = (if Ls.getD n [] ∈ (Ls.drop (n + 1)).take (m - (n + 1)) then 0 else 1)

/-- **One comparison** keeps the invariant. -/
theorem inner_step {w : ℕ} (hw : 2 ≤ w) {Ls : List (List ℤ)} {A U R Kk F n f L K : ℕ}
    {M : ℕ → ℕ} (hLs : IntListListAt w M A Ls f) (hL : ∀ l ∈ Ls, l.length ≤ L)
    (hK : ∀ l ∈ Ls, IntListBound l K) (hfit : Fits w f) (hU : IntListAt w M U (Ls.getD n []) f)
    (y : Data 41) (hy : InnerInv A U R Kk F n M Ls (y.regs jj) y)
    (hm : y.regs jj < Ls.length) :
    ∃ z, ExecWithin w inner y z (innerTime L K) ∧ InnerInv A U R Kk F n M Ls (y.regs jj + 1) z ∧
      z.regs jj = y.regs jj + 1 := by
  obtain ⟨hnm, hpl, hone, hnn, hu, hres, hkk, hii, hfr, hM, hnf⟩ := hy
  obtain ⟨m, hmv⟩ : ∃ m, y.regs jj = m := ⟨_, rfl⟩
  rw [hmv] at hnm hm hnf ⊢
  have hAf : A + Ls.length < f := hLs.1
  have h1 : Fits w 1 := fits_one (by omega)
  have hfa : Fits w (A + m + 1) := hfit.of_le (by omega)
  have hfm : Fits w (m + 1) := hfit.of_le (by omega)
  obtain ⟨P, hP⟩ : ∃ P, M (A + 1 + m) = P := ⟨_, rfl⟩
  have hPl : IntListAt w M P (Ls.getD m []) f := by
    rw [← hP, List.getD_eq_getElem _ _ hm]
    exact hLs.2.2 m hm
  have hread : y.mem (A + m + 1) = P := by rw [hM, show A + m + 1 = A + 1 + m by omega, hP]
  have hmemn : Ls.getD n [] ∈ Ls := by
    rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
  have hTl := IntListEqW.time_mono (hL _ hmemn) (le_refl K)
  unfold inner innerTime
  wram_exec [hpl, hmv, hone, hread]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = M := by subst hy₁; rw [← hM]; rfl
  have k₁ : y₁.regs u = U ∧ y₁.regs v = P := by
    subst hy₁; exact ⟨by wram_simp [hu], by wram_simp⟩
  wram_call (IntListEqW.call_exec h27 (nb v) hw y₁ (l₁ := Ls.getD n []) (l₂ := Ls.getD m [])
    (f := f) (K := K) (by rw [k₁.1, em₁]; exact hU) (by rw [k₁.2, em₁]; exact hPl)
    (hK _ hmemn) (hK _ (by rw [List.getD_eq_getElem _ _ hm]; exact List.getElem_mem _)) hfit)
    with y₂ ⟨heq₂, hm₂, hout₂⟩
  have hreg₂ (q : Fin 41) (hq : 27 ≤ q.val := by decide) (b : q ≠ eq := by decide) :
      y₂.regs q = y₁.regs q := hout₂ q (nb q hq) b
  obtain ⟨E, hE⟩ : ∃ E, (if Ls.getD n [] = Ls.getD m [] then 1 else 0) = E := ⟨_, rfl⟩
  obtain ⟨NF, hNF⟩ : ∃ NF,
      (if Ls.getD n [] ∈ (Ls.drop (n + 1)).take (m - (n + 1)) then 0 else 1) = NF := ⟨_, rfl⟩
  obtain ⟨NF', hNF'⟩ : ∃ NF,
      (if Ls.getD n [] ∈ (Ls.drop (n + 1)).take (m + 1 - (n + 1)) then 0 else 1) = NF :=
    ⟨_, rfl⟩
  have hE1 : E ≤ 1 := by rw [← hE]; split_ifs <;> omega
  have hNF1 : NF' ≤ 1 := by rw [← hNF']; split_ifs <;> omega
  have hiff : Ls.getD n [] ∈ (Ls.drop (n + 1)).take (m + 1 - (n + 1)) ↔
      Ls.getD n [] ∈ (Ls.drop (n + 1)).take (m - (n + 1)) ∨ Ls.getD n [] = Ls.getD m [] := by
    rw [take_drop_succ hnm hm, List.mem_append, List.mem_singleton]
  have hstep : NF * (1 - E) = NF' := by
    rw [← hE, ← hNF, ← hNF']
    by_cases h₁ : Ls.getD n [] ∈ (Ls.drop (n + 1)).take (m - (n + 1))
    · rw [ite_eq_left h₁, ite_eq_left (hiff.2 (Or.inl h₁)), zero_mul]
    · rw [ite_eq_right h₁, one_mul]
      by_cases h₂ : Ls.getD n [] = Ls.getD m []
      · rw [ite_eq_left h₂, ite_eq_left (hiff.2 (Or.inr h₂))]
      · rw [ite_eq_right h₂, ite_eq_right (fun h => (hiff.1 h).elim h₁ h₂)]
  rw [hE] at heq₂
  rw [hNF] at hnf
  have k₂ : y₂.regs one = 1 ∧ y₂.regs nf = NF ∧ y₂.regs jj = m := by
    rw [hreg₂ one, hreg₂ nf, hreg₂ jj]
    subst hy₁
    refine ⟨?_, ?_, ?_⟩ <;> wram_simp [hone, hnf, hmv]
  wram_exec [heq₂, k₂.1, k₂.2.1, k₂.2.2, hstep]
  refine ⟨?_, by wram_simp⟩
  unfold InnerInv
  wram_simp [hreg₂ pl, hreg₂ one, hreg₂ nn, hreg₂ u, hreg₂ res, hreg₂ kk, hreg₂ ii,
    hreg₂ frontier, hm₂]
  subst hy₁
  wram_simp [hpl, hone, hnn, hu, hres, hkk, hii, hfr, hM]
  exact ⟨by omega, hNF'.symm⟩

/-- The invariant after the entries `0, …, n − 1`: the kept entries `W` (with
`W ++ (Ls.drop n).dedup = Ls.dedup`) in the cells `f + 1, …, f + |W|`. -/
def Inv (w A f : ℕ) (M₀ : ℕ → ℕ) (Ls : List (List ℤ)) (n : ℕ) (y : Data 41) : Prop :=
  y.regs pl = A ∧ y.regs one = 1 ∧ y.regs nn = Ls.length ∧ y.regs res = f ∧
    y.regs frontier = f + Ls.length + 1 ∧ (∀ a < f, y.mem a = M₀ a) ∧
    ∃ W : List (List ℤ), W ++ (Ls.drop n).dedup = Ls.dedup ∧ W.length ≤ n ∧
      y.regs kk = W.length ∧
      ∀ j < W.length, IntListAt w y.mem (y.mem (f + 1 + j)) (W.getD j []) f

/-- **One entry** keeps the invariant. -/
theorem outer_step {w : ℕ} (hw : 2 ≤ w) {Ls : List (List ℤ)} {A f L K : ℕ} {M₀ : ℕ → ℕ}
    (hLs : IntListListAt w M₀ A Ls f) (hL : ∀ l ∈ Ls, l.length ≤ L)
    (hK : ∀ l ∈ Ls, IntListBound l K) (hfit : Fits w (f + alloc Ls.length)) (y : Data 41)
    (hy : Inv w A f M₀ Ls (y.regs ii) y) (hn : y.regs ii < Ls.length) :
    ∃ z, ExecWithin w outer y z (outerTime Ls.length L K) ∧ Inv w A f M₀ Ls (y.regs ii + 1) z ∧
      z.regs ii = y.regs ii + 1 := by
  obtain ⟨hpl, hone, hnn, hres, hfr, hM, W, hW, hWn, hkk, hWc⟩ := hy
  obtain ⟨n, hnv⟩ : ∃ n, y.regs ii = n := ⟨_, rfl⟩
  rw [hnv] at hn hW hWn ⊢
  have hAf : A + Ls.length < f := hLs.1
  have hfit' : Fits w (f + (Ls.length + 1)) := hfit
  have h1 : Fits w 1 := fits_one (by omega)
  have hfa : Fits w (A + n + 1) := hfit'.of_le (by omega)
  have hfn : Fits w (n + 1) := hfit'.of_le (by omega)
  have hff : Fits w f := hfit'.of_le (by omega)
  obtain ⟨U, hU⟩ : ∃ U, M₀ (A + 1 + n) = U := ⟨_, rfl⟩
  have hUl : IntListAt w y.mem U (Ls.getD n []) f := by
    rw [← hU, List.getD_eq_getElem _ _ hn]
    exact (hLs.2.2 n hn).mono_mem hM
  have hread : y.mem (A + n + 1) = U := by
    rw [hM _ (by omega), show A + n + 1 = A + 1 + n by omega, hU]
  unfold outer outerTime
  wram_exec [hpl, hnv, hone, hread]
  refine WP.name fun x₀ hx₀ => ?_
  have hI : InnerInv A U f W.length (f + Ls.length + 1) n y.mem Ls (x₀.regs jj) x₀ := by
    subst hx₀
    unfold InnerInv
    wram_simp [hpl, hone, hnn, hres, hkk, hnv, hfr]
    simp
  have hj₀ : x₀.regs jj = n + 1 := by subst hx₀; wram_simp
  obtain ⟨y₁, hy₁, hyI₁, -⟩ := ExecWithin.loop_count (index := jj) (limit := nn)
    (N := Ls.length) (T := innerTime L K) (body := inner)
    (fun m z => InnerInv A U f W.length (f + Ls.length + 1) n y.mem Ls m z)
    (fun z hz => hz.2.2.2.1)
    (fun z hz hm => inner_step hw (hLs.mono_mem hM) hL hK hff hUl z hz hm) (by omega) hI
  rw [hj₀] at hy₁
  refine WP.of_execWithin hy₁ ?_
  obtain ⟨-, hpl₁, hone₁, hnn₁, hu₁, hres₁, hkk₁, hii₁, hfr₁, hM₁, hnf₁⟩ := hyI₁
  rw [take_drop_all] at hnf₁
  obtain ⟨NF, hNF⟩ : ∃ NF, (if Ls.getD n [] ∈ Ls.drop (n + 1) then 0 else 1) = NF := ⟨_, rfl⟩
  have hNF1 : NF ≤ 1 := by rw [← hNF]; split_ifs <;> omega
  rw [hNF] at hnf₁
  have hWl : W.length ≤ Ls.length := by omega
  have hfw : Fits w (f + W.length) := hfit'.of_le (by omega)
  have hfw1 : Fits w (f + W.length + 1) := hfit'.of_le (by omega)
  have hfw2 : Fits w (W.length + NF) := hfit'.of_le (by omega)
  have hT : (Ls.length - (n + 1)) * (innerTime L K + 2) ≤ Ls.length * (innerTime L K + 2) :=
    Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  wram_exec [hres₁, hkk₁, hone₁, hu₁, hnf₁, hii₁]
  refine ⟨?_, by wram_simp⟩
  unfold Inv
  wram_simp [hpl₁, hone₁, hnn₁, hres₁, hfr₁]
  simp only [Data.write_mem, Data.set_mem]
  rw [hM₁]
  refine ⟨fun a ha => ?_, W ++ (if Ls.getD n [] ∈ Ls.drop (n + 1) then [] else [Ls.getD n []]),
    ?_, ?_, ?_, fun j hj => ?_⟩
  · rw [Function.update_of_ne (by omega)]
    exact hM a ha
  · rw [List.append_assoc, ← dedup_drop hn]
    exact hW
  · split_ifs <;> simp <;> omega
  · rw [← hNF]
    split_ifs <;> simp
  · have hmem : ∀ a < f, Function.update y.mem (f + W.length + 1) U a = y.mem a :=
      fun a ha => Function.update_of_ne (by omega) _ _
    rcases lt_or_ge j W.length with hjW | hjW
    · rw [Function.update_of_ne (by omega), List.getD_append _ _ _ _ hjW]
      exact (hWc j hjW).mono_mem hmem
    · have hkeep : Ls.getD n [] ∉ Ls.drop (n + 1) := by
        intro h
        rw [ite_eq_left h, List.append_nil] at hj
        omega
      rw [ite_eq_right hkeep] at hj ⊢
      simp only [List.length_append, List.length_singleton] at hj
      obtain rfl : j = W.length := by omega
      rw [show f + 1 + W.length = f + W.length + 1 by omega, Function.update_self,
        List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self]
      exact hUl.mono_mem hmem

/-- **Removing duplicates on the word RAM.** For a list `Ls` of integer lists (`IntListListAt`) at
`pl` below the frontier `f`, every list of length at most `L` with entries below `2 ^ K`, the
program writes `Ls.dedup` (Mathlib's `List.dedup`, which keeps the last copy of every entry;
`IntListListAt`, the lists shared with `Ls`) at `f`, leaves `f` in `res` and sets the frontier to
`f + |Ls| + 1`, within `time |Ls| L K` instructions. Memory below `f` and `pl` are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 41) {Ls : List (List ℤ)} {f L K : ℕ}
    (hf : x.regs frontier = f) (hLs : IntListListAt w x.mem (x.regs pl) Ls f)
    (hL : ∀ l ∈ Ls, l.length ≤ L) (hK : ∀ l ∈ Ls, IntListBound l K)
    (hfit : Fits w (f + alloc Ls.length)) :
    ∃ y, ExecWithin w program x y (time Ls.length L K) ∧
      y.regs res = f ∧ IntListListAt w y.mem f Ls.dedup (f + alloc Ls.length) ∧
      y.regs frontier = f + alloc Ls.length ∧ (∀ q < f, y.mem q = x.mem q) ∧
      y.regs pl = x.regs pl := by
  obtain ⟨A, hA⟩ : ∃ A, x.regs pl = A := ⟨_, rfl⟩
  rw [hA] at hLs ⊢
  have hAf : A + Ls.length < f := hLs.1
  have hmA : x.mem A = Ls.length := hLs.2.1
  have hfit' : Fits w (f + (Ls.length + 1)) := hfit
  have h1 : Fits w 1 := fits_one (by omega)
  have hfN : Fits w (f + Ls.length) := hfit'.of_le (by omega)
  have hfN1 : Fits w (f + Ls.length + 1) := hfit'.of_le (by omega)
  unfold program
  wram_exec [hA, hmA, hf]
  refine WP.name fun x₀ hx₀ => ?_
  have hI : Inv w A f x.mem Ls (x₀.regs ii) x₀ := by
    subst hx₀
    unfold Inv
    wram_simp [hA]
    exact ⟨fun a ha => trivial, [], by simp, by simp, rfl, fun j hj => absurd hj (by simp)⟩
  have hi₀ : x₀.regs ii = 0 := by subst hx₀; wram_simp
  obtain ⟨y, hy, hyI, -⟩ := ExecWithin.loop_count (index := ii) (limit := nn)
    (N := Ls.length) (T := outerTime Ls.length L K) (body := outer)
    (fun n z => Inv w A f x.mem Ls n z) (fun z hz => hz.2.2.1)
    (fun z hz hn => outer_step hw hLs hL hK hfit z hz hn) (by omega) hI
  rw [hi₀, Nat.sub_zero] at hy
  refine WP.of_execWithin hy ?_
  obtain ⟨hpl', -, -, hres', hfr', hM', W, hW, hWn, hkk', hWc⟩ := hyI
  rw [List.drop_length, List.dedup_nil, List.append_nil] at hW
  subst hW
  have hfw : Fits w Ls.dedup.length := hfit'.of_le (by omega)
  wram_exec [hres', hkk']
  refine ⟨by unfold time; omega, by wram_simp [hres'], ?_, by wram_simp [hfr']; rfl,
    fun q hq => ?_, by wram_simp [hpl']⟩
  · simp only [Data.write_mem]
    refine ⟨by unfold alloc; omega, by rw [Function.update_self], fun i hi => ?_⟩
    rw [Function.update_of_ne (by omega)]
    have h := hWc i hi
    rw [List.getD_eq_getElem _ _ hi] at h
    exact (h.mono_mem fun a ha => Function.update_of_ne (by omega) _ _).mono (by omega)
  · simp only [Data.write_mem]
    rw [Function.update_of_ne (by omega)]
    exact hM' q hq

/-- `DedupW.exec` on renamed registers. -/
theorem exec_rename {r w : ℕ} (g : Fin 41 → Fin r) (hg : g.Injective) (hw : 2 ≤ w) (x : Data r)
    {Ls : List (List ℤ)} {f L K : ℕ} (hf : x.regs (g frontier) = f)
    (hLs : IntListListAt w x.mem (x.regs (g pl)) Ls f) (hL : ∀ l ∈ Ls, l.length ≤ L)
    (hK : ∀ l ∈ Ls, IntListBound l K) (hfit : Fits w (f + alloc Ls.length)) :
    ∃ y, ExecWithin w (program.rename g) x y (time Ls.length L K) ∧
      y.regs (g res) = f ∧ IntListListAt w y.mem f Ls.dedup (f + alloc Ls.length) ∧
      y.regs (g frontier) = f + alloc Ls.length ∧ (∀ q < f, y.mem q = x.mem q) ∧
      y.regs (g pl) = x.regs (g pl) ∧ ∀ j, (∀ i, g i ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hf hLs hL hK hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, hframe⟩

/-- Call `DedupW.program` in the bank `0, …, 40` of a file of `n ≥ 41` registers: copy the
arguments from `rpl`, `rfr`, run, copy the address of the result to `rres` and the new frontier to
`rfr`. -/
def call {n : ℕ} (h : 41 ≤ n) (rpl rfr rres : Fin n) : Code .standard n :=
  let g := natBank h
  let bpl := g pl; let bfr := g frontier; let bres := g res
  ram[ bpl ← rpl; bfr ← rfr; ⟪program.rename g⟫; rres ← bres; rfr ← bfr ]

/-- **Calling the removal of duplicates.** `DedupW.exec` through `call`, for caller registers
outside the bank: `Ls.dedup` at the frontier `f` (its address in `rres`), the frontier
`f + |Ls| + 1` in `rfr`; every register outside the bank other than `rres` and `rfr` is
unchanged. -/
theorem call_exec {n w : ℕ} (h : 41 ≤ n) {rpl rfr rres : Fin n}
    (hrfr : ∀ i, natBank h i ≠ rfr) (hrres : ∀ i, natBank h i ≠ rres) (hrf : rres ≠ rfr)
    (hw : 2 ≤ w) (x : Data n) {Ls : List (List ℤ)} {f L K : ℕ} (hf : x.regs rfr = f)
    (hLs : IntListListAt w x.mem (x.regs rpl) Ls f) (hL : ∀ l ∈ Ls, l.length ≤ L)
    (hK : ∀ l ∈ Ls, IntListBound l K) (hfit : Fits w (f + alloc Ls.length)) :
    ∃ y, ExecWithin w (call h rpl rfr rres) x y (time Ls.length L K + 4) ∧
      y.regs rres = f ∧ IntListListAt w y.mem f Ls.dedup (f + alloc Ls.length) ∧
      y.regs rfr = f + alloc Ls.length ∧ (∀ q < f, y.mem q = x.mem q) ∧
      ∀ j, (∀ i, natBank h i ≠ j) → j ≠ rres → j ≠ rfr → y.regs j = x.regs j := by
  unfold call
  dsimp only
  wram_exec
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have e₁ : x₁.regs (natBank h frontier) = f := by subst hx₁; wram_simp [hf]
  have e₂ : x₁.regs (natBank h pl) = x.regs rpl := by subst hx₁; wram_simp
  have ex : ∀ j, (∀ i, natBank h i ≠ j) → x₁.regs j = x.regs j := by
    intro j hj; subst hx₁; wram_simp
  wram_call (DedupW.exec hw (x₁.comap (natBank h)) (Ls := Ls) (f := f) (L := L) (K := K) e₁
    (by show IntListListAt w x₁.mem (x₁.regs (natBank h pl)) Ls f; rw [em₁, e₂]; exact hLs) hL hK
    hfit)
    renamed (natBank_injective h) with y ⟨⟨hres, hlist, hfr, hmem, -⟩, hout⟩
  wram_exec [hres, hfr]
  refine ⟨by wram_simp, hlist, by wram_simp, fun q hq => ?_, fun j hj h1 h2 => ?_⟩
  · wram_simp
    rw [hmem q hq, em₁]
  · wram_simp
    rw [hout j hj, ex j hj]

/-- `DedupW.time` is monotone. -/
theorem time_mono {N N' L L' K K' : ℕ} (hN : N ≤ N') (hL : L ≤ L') (hK : K ≤ K') :
    time N L K ≤ time N' L' K' := by
  unfold time outerTime innerTime
  have h₁ := IntListEqW.time_mono hL hK
  have h₂ := Nat.mul_le_mul hN (show IntListEqW.time L K + 9 + 2 ≤ IntListEqW.time L' K' + 9 + 2
    by omega)
  have h₃ := Nat.mul_le_mul hN (show N * (IntListEqW.time L K + 9 + 2) + 12 + 2 ≤
    N' * (IntListEqW.time L' K' + 9 + 2) + 12 + 2 by omega)
  omega

/-- `DedupW.alloc` is monotone. -/
theorem alloc_mono {N N' : ℕ} (hN : N ≤ N') : alloc N ≤ alloc N' := by
  unfold alloc
  omega

/-- **The instruction bound is polynomial**: `time N L K ≤ 100 (P + 1)⁴` for `N, L, K ≤ P`. -/
theorem time_le_poly {N L K P : ℕ} (hN : N ≤ P) (hL : L ≤ P) (hK : K ≤ P) :
    time N L K ≤ 100 * (P + 1) ^ 4 := by
  have h₁ := time_mono hN hL hK
  have h₂ : time P P P ≤ 100 * (P + 1) ^ 4 := by
    unfold time outerTime innerTime IntListEqW.time IntListEqW.stepTime IntCmp.time
    ring_nf
    omega
  omega

/-- **The memory bound is linear**: `alloc N ≤ P + 1` for `N ≤ P`. -/
theorem alloc_le_poly {N P : ℕ} (hN : N ≤ P) : alloc N ≤ P + 1 := by
  unfold alloc
  omega

end DedupW

end ShortestVectorLIP.WordRAM
