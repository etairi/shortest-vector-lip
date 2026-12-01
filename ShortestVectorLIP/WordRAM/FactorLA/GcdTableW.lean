import ShortestVectorLIP.WordRAM.FactorLA.PickW
import ShortestVectorLIP.WordRAM.LinAlg.Bareiss
import ShortestVectorLIP.Factoring.Gcd

/-!
# The gcd matrix of integer lists on the word RAM

The gcds of the factoring algorithm (3.5) of Lenstra–Lenstra–Lovász [LLL82, §3] (in (3.1), and of
`f` and `f′` in the first step) are computed at Level F by Bareiss elimination of the integer
matrix `Factoring.gcdTable bs` (`Factoring/Gcd.lean`): with `m = gcdDeg bs = max(1, max_j deg b_j)`,
its `t m` rows are `X^i b_j` (row `j m + i`), each listing the coefficients of `X^{2m−1}` down to
`X⁰`. This file computes `gcdDeg bs` and builds `gcdTable bs` as an integer table (`IntTableAt`)
on the word RAM, for the elimination `BareissElimColsW`. No numbered statement of the paper is
proved here.

## The programs

* `GcdDegW.program` (22 registers; `TrimZ` runs in the bank `0, …, 12`): for a list of integer
  lists `bs` (`IntListListAt`), the degree of each list (`TrimZ`, whose integer `0` is written in
  the two scratch cells at the frontier, which is not advanced), and their maximum with `1`,
  `gcdDeg bs`.
* `GcdTableW.program` (29 registers; `PickW` runs in the bank `0, …, 9`): with `m = gcdDeg bs` in
  `mm`, it writes the integer `0` at the frontier `F`, then at `F + 2` the header `t m, 2m` and the
  `t m · 2m` pointer cells, row by row. Entry `(r, c)` is `gcdEntry bs m j i c` with `j = r / m`,
  `i = r % m`, which is `PickW.pick b_j i (2m) (2m − 1 − c)` (`gcdEntry_eq_pick`): one call of
  `PickW` per cell. The entries are shared with the lists `bs` and that `0`.

## Costs

`GcdDegW.time t L = t (TrimZ.time L + 11) + 6` instructions (no cell allocated) for `t` lists of
length at most `L`; `GcdTableW.time t m = t m (48 m + 12) + 19` instructions and
`GcdTableW.alloc t m = t m (2 m) + 4` cells.

## References

* [LLL82] A. K. Lenstra, H. W. Lenstra, Jr., L. Lovász, *Factoring polynomials with rational
  coefficients*, Math. Ann. 261 (1982), 515–534.
-/

namespace ShortestVectorLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword Cslib.LinearAlgebra ShortestVectorLIP.Factoring

/-! ### Level-F facts -/

namespace GcdDegW

/-- The maximum of the degrees of the first `n` lists, with `1`. -/
def degPrefix (bs : List (List ℤ)) (n : ℕ) : ℕ :=
  max 1 ((bs.take n).foldr (fun b acc => max (deg b) acc) 0)

/-- A fold of maxima with an initial value is the maximum of the fold from `0` and that value. -/
theorem foldr_max_init (l : List (List ℤ)) (init : ℕ) :
    l.foldr (fun b acc => max (deg b) acc) init =
      max (l.foldr (fun b acc => max (deg b) acc) 0) init := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.foldr_cons, List.foldr_cons, ih, max_assoc]

/-- One more list. -/
theorem degPrefix_succ {bs : List (List ℤ)} {n : ℕ} (hn : n < bs.length) :
    degPrefix bs (n + 1) = max (degPrefix bs n) (deg bs[n]) := by
  unfold degPrefix
  rw [List.take_add_one, List.getElem?_eq_getElem hn, Option.toList_some, List.foldr_append,
    List.foldr_cons, List.foldr_nil, foldr_max_init, max_assoc, Nat.max_zero]

/-- All the lists: `gcdDeg`. -/
theorem degPrefix_length (bs : List (List ℤ)) : degPrefix bs bs.length = gcdDeg bs := by
  rw [degPrefix, List.take_length, gcdDeg]

/-- `degPrefix` is at most any bound `B ≥ 1` of the degrees. -/
theorem degPrefix_le {bs : List (List ℤ)} {B : ℕ} (hB1 : 1 ≤ B) (h : ∀ b ∈ bs, deg b ≤ B)
    (n : ℕ) : degPrefix bs n ≤ B := by
  unfold degPrefix
  refine max_le hB1 ?_
  have key : ∀ l : List (List ℤ), (∀ b ∈ l, deg b ≤ B) →
      l.foldr (fun b acc => max (deg b) acc) 0 ≤ B := by
    intro l hl
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.foldr_cons]
      exact max_le (hl a List.mem_cons_self) (ih fun b hb => hl b (List.mem_cons_of_mem _ hb))
  exact key _ fun b hb => h b (List.mem_of_mem_take hb)

/-- The degree of a list is below its length (or `0`). -/
theorem deg_le_length (l : List ℤ) : deg l ≤ l.length := by
  have := length_trim_le l
  unfold deg
  omega

/-- The degrees of lists stored below `F` are below `F`. -/
theorem deg_le_of_listListAt {w : ℕ} {m : ℕ → ℕ} {P F : ℕ} {bs : List (List ℤ)}
    (hbs : IntListListAt w m P bs F) : ∀ b ∈ bs, deg b ≤ F := by
  intro b hb
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
  have := (hbs.2.2 i hi).1
  have := deg_le_length bs[i]
  omega

end GcdDegW

namespace GcdTableW

/-- **The entries of the gcd matrix are picks**: entry `c` of the row `X^i b_j` is the coefficient
of `X^{2m−1−c}`, i.e. `pick b_j i (2m) (2m − 1 − c)`. -/
theorem gcdEntry_eq_pick (bs : List (List ℤ)) (m j i c : ℕ) :
    gcdEntry bs m j i c = PickW.pick (bs.getD j []) i (2 * m) (2 * m - 1 - c) := by
  rw [gcdEntry, PickW.pick]
  by_cases h : i ≤ 2 * m - 1 - c
  · rw [ite_eq_left h, ite_eq_left ⟨h, by omega⟩]
  · rw [ite_eq_right h, ite_eq_right (by omega)]

end GcdTableW

/-! ### The degree bound `gcdDeg` -/

namespace GcdDegW

/-- The list of `TrimZ` (bank register `TrimZ.pa`). -/
abbrev tPa : Fin 22 := 0
/-- The length of `TrimZ` (bank register `TrimZ.la`). -/
abbrev tLa : Fin 22 := 1
/-- The frontier of `TrimZ` (bank register `TrimZ.frontier`). -/
abbrev tFrontier : Fin 22 := 2
/-- The degree computed by `TrimZ` (bank register `TrimZ.dg`). -/
abbrev tDg : Fin 22 := 5
/-- Input: the list of lists `bs` (preserved). -/
abbrev pbs : Fin 22 := 13
/-- The frontier (preserved: `TrimZ` writes only scratch cells at the frontier). -/
abbrev frontier : Fin 22 := 14
/-- Output: `gcdDeg bs`. -/
abbrev mres : Fin 22 := 15
/-- The number `t` of lists. -/
abbrev nt : Fin 22 := 16
/-- The loop index `j`. -/
abbrev jj : Fin 22 := 17
/-- Constant one. -/
abbrev one : Fin 22 := 18
/-- Address scratch. -/
abbrev addr : Fin 22 := 19
/-- The address of the list `b_j`. -/
abbrev pl : Fin 22 := 20
/-- Scratch. -/
abbrev tmp : Fin 22 := 21

/-- A register at or above `13` is not one of the bank registers below `13`. -/
theorem ne_low {q i : Fin 22} (hq : 13 ≤ q.val) (hi : i.val < 13) : q ≠ i := by
  intro h
  rw [h] at hq
  omega

/-- One list: its degree (`TrimZ`), and the maximum with the degrees so far. -/
def body : Code .standard 22 := ram[
  addr ← pbs + jj; addr ← addr + one; pl ← *addr;
  tPa ← pl; tLa ← *pl; tFrontier ← frontier;
  ⟪TrimZ.program.rename (natBank (by norm_num))⟫;
  tmp ← tDg - mres; mres ← mres + tmp;
  jj ← jj + one ]

/-- **`gcdDeg bs`**: the maximum of `1` and the degrees of the lists. -/
def program : Code .standard 22 := ram[
  one ← #1; nt ← *pbs; mres ← #1; jj ← #0;
  while jj < nt do [ ⟪body⟫ ] ]

/-- The instruction bound of one list of length at most `L`. -/
def stepTime (L : ℕ) : ℕ := TrimZ.time L + 9

/-- The instruction bound for `t` lists of length at most `L`. -/
def time (t L : ℕ) : ℕ := t * (stepTime L + 2) + 6

/-- The loop invariant after `n` lists. -/
def Inv (bs : List (List ℤ)) (P F : ℕ) (M₀ : ℕ → ℕ) (n : ℕ) (y : Data 22) : Prop :=
  y.regs pbs = P ∧ y.regs frontier = F ∧ y.regs one = 1 ∧ y.regs nt = bs.length ∧
    y.regs mres = degPrefix bs n ∧ ∀ a < F, y.mem a = M₀ a

/-- **One list** keeps the invariant. -/
theorem body_step {w : ℕ} (hw : 2 ≤ w) {bs : List (List ℤ)} {P F L : ℕ} {M₀ : ℕ → ℕ}
    (hbs : IntListListAt w M₀ P bs F) (hL : ∀ b ∈ bs, b.length ≤ L) (hfit : Fits w (F + 2))
    (y : Data 22) (hy : Inv bs P F M₀ (y.regs jj) y) (hn : y.regs jj < bs.length) :
    ∃ z, ExecWithin w body y z (stepTime L) ∧ Inv bs P F M₀ (y.regs jj + 1) z ∧
      z.regs jj = y.regs jj + 1 := by
  obtain ⟨hpbs, hfr, hone, hnt, hmres, hM⟩ := hy
  obtain ⟨n, hnv⟩ : ∃ n, y.regs jj = n := ⟨_, rfl⟩
  rw [hnv] at hn hmres ⊢
  have hPF := hbs.1
  have h1 : Fits w 1 := fits_one (by omega)
  obtain ⟨Q, hQ⟩ : ∃ Q, M₀ (P + 1 + n) = Q := ⟨_, rfl⟩
  have hbn : IntListAt w M₀ Q bs[n] F := hQ ▸ hbs.2.2 n hn
  have hread : y.mem (P + n + 1) = Q := by
    rw [hM _ (by omega), show P + n + 1 = P + 1 + n by omega, hQ]
  have hQF : Q + bs[n].length < F := hbn.1
  have hlen : y.mem Q = bs[n].length := by rw [hM Q (by omega)]; exact hbn.2.1
  have hfP : Fits w (P + n + 1) := hfit.of_le (by omega)
  have hfQ : Fits w Q := hfit.of_le (by have := hbn.1; omega)
  have hfl : Fits w bs[n].length := hfit.of_le (by have := hbn.1; omega)
  have hTm : TrimZ.time bs[n].length ≤ TrimZ.time L := by
    unfold TrimZ.time
    have := hL _ (List.getElem_mem hn)
    omega
  unfold body stepTime
  wram_exec [hpbs, hnv, hone, hread, hlen, hfr]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
  wram_call (TrimZ.exec hw (y₁.comap (natBank (k := 13) (n := 22) (by norm_num)))
    (l := bs[n]) (f := F)
    (by show y₁.regs tFrontier = F; subst hy₁; wram_simp [hfr])
    (by show IntView w y₁.mem (y₁.regs tPa) bs[n] F; rw [em₁]; subst hy₁; wram_simp
        exact (hbn.mono_mem fun a ha => hM a ha).toView)
    (by show y₁.regs tLa = bs[n].length; subst hy₁; wram_simp [hlen])
    hfit)
    renamed (natBank_injective _) with y₂ ⟨⟨-, hdg₂, -, -, hmem₂, -, -⟩, hout₂⟩
  replace hdg₂ : y₂.regs tDg = deg bs[n] := hdg₂
  have g₂ : ∀ q : Fin 22, 13 ≤ q.val → y₂.regs q = y₁.regs q := fun q hq =>
    hout₂ q (natBank_ne _ hq)
  have k₂ : y₂.regs mres = degPrefix bs n ∧ y₂.regs one = 1 ∧ y₂.regs jj = n := by
    refine ⟨?_, ?_, ?_⟩ <;> (rw [g₂ _ (by decide)]; subst hy₁; wram_simp [hmres, hone, hnv])
  obtain ⟨k₂mres, k₂one, k₂jj⟩ := k₂
  have hdb : deg bs[n] ≤ F := deg_le_of_listListAt hbs _ (List.getElem_mem hn)
  have hdp : degPrefix bs n ≤ F := degPrefix_le (by omega) (deg_le_of_listListAt hbs) n
  have hfd : Fits w (deg bs[n] - degPrefix bs n) := hfit.of_le (by omega)
  have hfm : Fits w (degPrefix bs n + (deg bs[n] - degPrefix bs n)) := hfit.of_le (by omega)
  wram_exec [hdg₂, k₂mres, k₂jj, k₂one]
  refine ⟨?_, by wram_simp⟩
  have hm₂ : ∀ a < F, y₂.mem a = M₀ a := fun a ha => by rw [hmem₂ a ha, em₁, hM a ha]
  have hreg (q : Fin 22) (hq : 13 ≤ q.val := by decide) (b₁ : q ≠ tmp := by decide)
      (b₂ : q ≠ mres := by decide) (b₃ : q ≠ jj := by decide) (b₄ : q ≠ addr := by decide)
      (b₅ : q ≠ pl := by decide) :
      ((((y₂.set tmp (deg bs[n] - degPrefix bs n)).set mres
        (degPrefix bs n + (deg bs[n] - degPrefix bs n))).set jj (n + 1)).regs q) = y.regs q := by
    have c₁ : q ≠ tPa := ne_low hq (by decide)
    have c₂ : q ≠ tLa := ne_low hq (by decide)
    have c₃ : q ≠ tFrontier := ne_low hq (by decide)
    wram_simp
    rw [g₂ q hq]
    subst hy₁
    wram_simp
  refine ⟨by rw [hreg pbs, hpbs], by rw [hreg frontier, hfr], by rw [hreg one, hone],
    by rw [hreg nt, hnt], ?_, fun a ha => by wram_simp; exact hm₂ a ha⟩
  wram_simp
  rw [degPrefix_succ hn]
  omega

/-- **`gcdDeg` on the word RAM.** For a list of integer lists `bs` (`IntListListAt`) at `pbs` below
the frontier `F`, all of length at most `L`, the program leaves `gcdDeg bs` in `mres`, within
`time |bs| L` instructions. It writes only the two scratch cells `F`, `F + 1` (the integer `0` of
`TrimZ`); memory below `F`, the frontier and `pbs` are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 22) {bs : List (List ℤ)} {F L : ℕ}
    (hf : x.regs frontier = F) (hbs : IntListListAt w x.mem (x.regs pbs) bs F)
    (hL : ∀ b ∈ bs, b.length ≤ L) (hfit : Fits w (F + 2)) :
    ∃ y, ExecWithin w program x y (time bs.length L) ∧ y.regs mres = gcdDeg bs ∧
      (∀ a < F, y.mem a = x.mem a) ∧ y.regs frontier = F ∧ y.regs pbs = x.regs pbs := by
  obtain ⟨P, hP⟩ : ∃ P, x.regs pbs = P := ⟨_, rfl⟩
  rw [hP] at hbs ⊢
  have h1 : Fits w 1 := fits_one (by omega)
  have hmP : x.mem P = bs.length := hbs.2.1
  have hPF := hbs.1
  have hfl : Fits w bs.length := hfit.of_le (by omega)
  unfold program
  wram_exec [hP, hmP]
  refine WP.name fun x₀ hx₀ => ?_
  have hI : Inv bs P F x.mem (x₀.regs jj) x₀ := by
    have hj₀ : x₀.regs jj = 0 := by subst hx₀; wram_simp
    rw [hj₀]
    refine ⟨by subst hx₀; wram_simp [hP], by subst hx₀; wram_simp [hf], by subst hx₀; wram_simp,
      by subst hx₀; wram_simp [hmP], ?_, fun a _ => by subst hx₀; rfl⟩
    subst hx₀
    wram_simp
    simp [degPrefix]
  have hj₀ : x₀.regs jj = 0 := by subst hx₀; wram_simp
  obtain ⟨y, hy, hyI, -⟩ := ExecWithin.loop_count (index := jj) (limit := nt) (N := bs.length)
    (T := stepTime L) (body := body) (fun n y => Inv bs P F x.mem n y)
    (fun y hy => hy.2.2.2.1) (fun y hy hn => body_step hw hbs hL hfit y hy hn) (by omega) hI
  rw [hj₀, Nat.sub_zero] at hy
  refine WP.of_execWithin hy ?_
  obtain ⟨hpbs', hfr', -, -, hmres', hM'⟩ := hyI
  refine ⟨by unfold time; omega, by rw [hmres', degPrefix_length], hM', hfr', hpbs'⟩

/-- `GcdDegW.exec` on renamed registers. -/
theorem exec_rename {r w : ℕ} (g : Fin 22 → Fin r) (hg : g.Injective) (hw : 2 ≤ w) (x : Data r)
    {bs : List (List ℤ)} {F L : ℕ} (hf : x.regs (g frontier) = F)
    (hbs : IntListListAt w x.mem (x.regs (g pbs)) bs F) (hL : ∀ b ∈ bs, b.length ≤ L)
    (hfit : Fits w (F + 2)) :
    ∃ y, ExecWithin w (program.rename g) x y (time bs.length L) ∧ y.regs (g mres) = gcdDeg bs ∧
      (∀ a < F, y.mem a = x.mem a) ∧ y.regs (g frontier) = F ∧
      y.regs (g pbs) = x.regs (g pbs) ∧ ∀ j, (∀ i, g i ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hf hbs hL hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, hframe⟩

end GcdDegW

/-! ### The gcd matrix -/

namespace GcdTableW

/-- The list of `PickW` (bank register `PickW.pl`). -/
abbrev pPl : Fin 29 := 0
/-- The length of `PickW` (bank register `PickW.len`). -/
abbrev pLen : Fin 29 := 1
/-- The offset of `PickW` (bank register `PickW.off`). -/
abbrev pOff : Fin 29 := 2
/-- The window width of `PickW` (bank register `PickW.lim`). -/
abbrev pLim : Fin 29 := 3
/-- The index of `PickW` (bank register `PickW.idx`). -/
abbrev pIdx : Fin 29 := 4
/-- The zero pointer of `PickW` (bank register `PickW.zp`). -/
abbrev pZp : Fin 29 := 5
/-- The pointer picked by `PickW` (bank register `PickW.val`). -/
abbrev pVal : Fin 29 := 6
/-- Input: the list of lists `bs` (preserved). -/
abbrev pbs : Fin 29 := 10
/-- Input: `m = gcdDeg bs` (preserved). -/
abbrev mm : Fin 29 := 11
/-- The frontier. -/
abbrev frontier : Fin 29 := 12
/-- Output: the address of the table. -/
abbrev res : Fin 29 := 13
/-- The address of the integer `0`. -/
abbrev zp : Fin 29 := 14
/-- The number of rows `t m`. -/
abbrev nr : Fin 29 := 15
/-- The number of columns `2m`. -/
abbrev nc : Fin 29 := 16
/-- The row index `r`. -/
abbrev ii : Fin 29 := 17
/-- The column index `c`. -/
abbrev jj : Fin 29 := 18
/-- The address of the next pointer cell. -/
abbrev ptr : Fin 29 := 19
/-- Constant one. -/
abbrev one : Fin 29 := 20
/-- Constant zero. -/
abbrev zero : Fin 29 := 21
/-- The shift `i = r % m` of the current row. -/
abbrev ci : Fin 29 := 22
/-- The address of the list `b_j` of the current row, `j = r / m`. -/
abbrev cl : Fin 29 := 23
/-- The length of `b_j`. -/
abbrev clen : Fin 29 := 24
/-- Scratch. -/
abbrev tmp : Fin 29 := 25
/-- The highest degree `2m − 1`. -/
abbrev dmax : Fin 29 := 26
/-- The number `t` of lists. -/
abbrev nt : Fin 29 := 27
/-- The index `j = r / m` of the list of the current row. -/
abbrev cj : Fin 29 := 28

/-- A register at or above `10` is not one of the bank registers below `10`. -/
theorem ne_low {q i : Fin 29} (hq : 10 ≤ q.val) (hi : i.val < 10) : q ≠ i := by
  intro h
  rw [h] at hq
  omega

/-- One cell `(r, c)`: the pointer to `pick b_j i (2m) (2m − 1 − c)` in the cell `ptr`. -/
def cell : Code .standard 29 := ram[
  pPl ← cl; pLen ← clen; pOff ← ci; pLim ← nc; tmp ← dmax - jj; pIdx ← tmp; pZp ← zp;
  ⟪PickW.program.rename (natBank (by norm_num))⟫;
  *ptr ← pVal; ptr ← ptr + one; jj ← jj + one ]

/-- One row `r = j m + i`: the row `X^i b_j`. -/
def row : Code .standard 29 := ram[
  cj ← ii / mm; ci ← ii % mm;
  tmp ← pbs + cj; tmp ← tmp + one; cl ← *tmp; clen ← *cl;
  jj ← #0;
  while jj < nc do [ ⟪cell⟫ ];
  ii ← ii + one ]

/-- **The gcd matrix** `gcdTable bs` (with `m = gcdDeg bs` in `mm`): the integer `0` at the
frontier, then the table header and the pointer cells, row by row. -/
def program : Code .standard 29 := ram[
  one ← #1; zero ← #0; nt ← *pbs; nr ← nt * mm; nc ← mm + mm; dmax ← nc - one;
  zp ← frontier; *zp ← zero; tmp ← zp + one; *tmp ← zero;
  res ← tmp + one; *res ← nr; tmp ← res + one; *tmp ← nc; ptr ← tmp + one;
  ii ← #0;
  while ii < nr do [ ⟪row⟫ ];
  frontier ← ptr ]

/-- The instruction bound for `t` lists and `m = gcdDeg bs`. -/
def time (t m : ℕ) : ℕ := t * m * (48 * m + 12) + 19

/-- The cells allocated for `t` lists and `m = gcdDeg bs`: the integer `0`, the header and the
`t m · 2m` pointer cells. -/
def alloc (t m : ℕ) : ℕ := t * m * (2 * m) + 4

/-- The cells of the first `k` positions (row-major) hold pointers to the entries of the gcd
matrix, as integers of the memory `M₁` below `F + 2`. -/
def Filled (w : ℕ) (bs : List (List ℤ)) (m F : ℕ) (M₁ mem : ℕ → ℕ) (k : ℕ) : Prop :=
  ∀ r c, c < 2 * m → r * (2 * m) + c < k →
    IntAt w M₁ (mem (F + 4 + (r * (2 * m) + c))) (gcdEntry bs m (r / m) (r % m) c) (F + 2)

/-- The registers and memory that stay fixed while the table is filled. -/
def Base (bs : List (List ℤ)) (P m F : ℕ) (M₁ : ℕ → ℕ) (y : Data 29) : Prop :=
  y.regs pbs = P ∧ y.regs mm = m ∧ y.regs frontier = F ∧ y.regs res = F + 2 ∧ y.regs zp = F ∧
    y.regs nr = bs.length * m ∧ y.regs nc = 2 * m ∧ y.regs one = 1 ∧ y.regs zero = 0 ∧
    y.regs dmax = 2 * m - 1 ∧ y.regs nt = bs.length ∧ ∀ a < F + 4, y.mem a = M₁ a

/-- The invariant of row `r` (list `b` at `C`, shift `i`), after the cells up to column `c`. -/
def RowCellInv (w : ℕ) (bs : List (List ℤ)) (b : List ℤ) (P m F C i r : ℕ) (M₁ : ℕ → ℕ) (c : ℕ)
    (y : Data 29) : Prop :=
  Base bs P m F M₁ y ∧ y.regs cl = C ∧ y.regs clen = b.length ∧ y.regs ci = i ∧ y.regs ii = r ∧
    y.regs ptr = F + 4 + (r * (2 * m) + c) ∧ Filled w bs m F M₁ y.mem (r * (2 * m) + c)

/-- **One cell** keeps the invariant of row `r = j m + i`, `b = b_j`. -/
theorem cell_step {w : ℕ} {bs : List (List ℤ)} {b : List ℤ} {P m F C i r : ℕ} {M₁ : ℕ → ℕ}
    (hC : IntView w M₁ C b F) (hz₀ : M₁ F = 0) (hz₁ : M₁ (F + 1) = 0)
    (hfit : Fits w (F + alloc bs.length m)) (hr : r < bs.length * m)
    (hb : b = bs.getD (r / m) []) (hi : i = r % m)
    (y : Data 29) (hy : RowCellInv w bs b P m F C i r M₁ (y.regs jj) y)
    (hc : y.regs jj < 2 * m) :
    ∃ z, ExecWithin w cell y z 22 ∧ RowCellInv w bs b P m F C i r M₁ (y.regs jj + 1) z ∧
      z.regs jj = y.regs jj + 1 := by
  obtain ⟨⟨hpbs, hmm, hfr, hres, hzp, hnr, hnc, hone, hzero, hdmax, hnt, hM⟩, hcl, hclen, hci,
    hii, hptr, hfill⟩ := hy
  obtain ⟨c, hcv⟩ : ∃ c, y.regs jj = c := ⟨_, rfl⟩
  rw [hcv] at hptr hfill hc ⊢
  unfold alloc at hfit
  have hs1 : r * (2 * m) + c < bs.length * m * (2 * m) := by
    have := Nat.mul_le_mul_right (2 * m) (show r + 1 ≤ bs.length * m by omega)
    rw [Nat.add_mul, Nat.one_mul] at this
    omega
  have h1 : Fits w 1 := hfit.of_le (by omega)
  have hfF : Fits w (F + 2) := hfit.of_le (by omega)
  have h2m : 2 * m ≤ bs.length * m * (2 * m) := Nat.le_mul_of_pos_left _ (by omega)
  have hfd : Fits w (2 * m - 1 - c) := hfit.of_le (by omega)
  have hfp : Fits w (F + 4 + (r * (2 * m) + c) + 1) := hfit.of_le (by omega)
  have hfc : Fits w (c + 1) := hfit.of_le (by omega)
  have hzero₂ : IntAt w y.mem F 0 (F + 2) :=
    intAt_zero_cells (by rw [hM F (by omega), hz₀]) (by rw [hM (F + 1) (by omega), hz₁]) le_rfl
  have hview : IntView w y.mem C b (F + 2) :=
    (hC.mono_mem fun a ha => hM a (by omega)).mono (by omega)
  unfold cell
  wram_exec [hcl, hclen, hci, hnc, hdmax, hcv, hzp]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
  have ev : (y₁.comap (natBank (k := 10) (n := 29) (by norm_num))).regs PickW.off = i ∧
      (y₁.comap (natBank (k := 10) (n := 29) (by norm_num))).regs PickW.lim = 2 * m ∧
      (y₁.comap (natBank (k := 10) (n := 29) (by norm_num))).regs PickW.idx = 2 * m - 1 - c := by
    refine ⟨?_, ?_, ?_⟩
    · show y₁.regs pOff = i
      subst hy₁; wram_simp [hci]
    · show y₁.regs pLim = 2 * m
      subst hy₁; wram_simp [hnc]
    · show y₁.regs pIdx = 2 * m - 1 - c
      subst hy₁; wram_simp [hdmax, hcv]
  have hcall := PickW.exec (w := w) (y₁.comap (natBank (k := 10) (n := 29) (by norm_num)))
    (l := b) (F := F + 2)
    (by show IntView w y₁.mem (y₁.regs pPl) b (F + 2); rw [em₁]; subst hy₁; wram_simp [hcl]
        exact hview)
    (by show y₁.regs pLen = b.length; subst hy₁; wram_simp [hclen])
    (by show IntAt w y₁.mem (y₁.regs pZp) 0 (F + 2); rw [em₁]; subst hy₁; wram_simp [hzp]
        exact hzero₂)
    hfF h1 (by rw [ev.2.2]; exact hfd)
  rw [ev.1, ev.2.1, ev.2.2] at hcall
  wram_call hcall renamed (natBank_injective _) with y₂ ⟨⟨hval₂, hmem₂, -, -⟩, hout₂⟩
  obtain ⟨V, hV⟩ : ∃ V, y₂.regs pVal = V := ⟨_, rfl⟩
  replace hval₂ : IntAt w y₂.mem V (PickW.pick b i (2 * m) (2 * m - 1 - c)) (F + 2) :=
    hV ▸ hval₂
  have g₂ : ∀ q : Fin 29, 10 ≤ q.val → q ≠ tmp → y₂.regs q = y.regs q := fun q hq hq' => by
    rw [hout₂ q (natBank_ne _ hq)]
    subst hy₁
    have c₁ : q ≠ pPl := ne_low hq (by decide)
    have c₂ : q ≠ pLen := ne_low hq (by decide)
    have c₃ : q ≠ pOff := ne_low hq (by decide)
    have c₄ : q ≠ pLim := ne_low hq (by decide)
    have c₅ : q ≠ pIdx := ne_low hq (by decide)
    have c₆ : q ≠ pZp := ne_low hq (by decide)
    wram_simp
  have hm₂ : y₂.mem = y.mem := hmem₂.trans em₁
  have k₂ : y₂.regs ptr = F + 4 + (r * (2 * m) + c) ∧ y₂.regs one = 1 ∧ y₂.regs jj = c := by
    refine ⟨?_, ?_, ?_⟩ <;> rw [g₂ _ (by decide) (by decide)]
    · exact hptr
    · exact hone
    · exact hcv
  obtain ⟨k₂ptr, k₂one, k₂jj⟩ := k₂
  have hVF : V < F + 2 := hval₂.lt
  have hfV : Fits w V := hfit.of_le (by omega)
  wram_exec [k₂ptr, hV, k₂one, k₂jj]
  refine ⟨?_, by wram_simp⟩
  have hreg (q : Fin 29) (hq : 10 ≤ q.val := by decide) (b₀ : q ≠ tmp := by decide)
      (b₁ : q ≠ ptr := by decide) (b₂ : q ≠ jj := by decide) :
      (((y₂.write (F + 4 + (r * (2 * m) + c)) V).set ptr
        (F + 4 + (r * (2 * m) + c) + 1)).set jj (c + 1)).regs q = y.regs q := by
    wram_simp
    exact g₂ q hq b₀
  refine ⟨⟨by rw [hreg pbs, hpbs], by rw [hreg mm, hmm], by rw [hreg frontier, hfr],
    by rw [hreg res, hres], by rw [hreg zp, hzp], by rw [hreg nr, hnr], by rw [hreg nc, hnc],
    by rw [hreg one, hone], by rw [hreg zero, hzero], by rw [hreg dmax, hdmax],
    by rw [hreg nt, hnt], fun a ha => ?_⟩,
    by rw [hreg cl, hcl], by rw [hreg clen, hclen], by rw [hreg ci, hci], by rw [hreg ii, hii],
    by wram_simp; omega, ?_⟩
  · wram_simp
    rw [hm₂, hM a ha]
  · intro r' c' hc' hk
    wram_simp
    simp only [Data.write_mem]
    by_cases he : r' * (2 * m) + c' = r * (2 * m) + c
    · rw [he, Function.update_self]
      have hrr : r' = r ∧ c' = c := by
        have key : ∀ a d : ℕ, d < 2 * m → (a * (2 * m) + d) / (2 * m) = a ∧
            (a * (2 * m) + d) % (2 * m) = d := by
          intro a d hd
          refine ⟨?_, ?_⟩
          · rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hd,
              Nat.zero_add]
          · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hd]
        have h1 := key r' c' hc'
        have h2 := key r c hc
        rw [he] at h1
        exact ⟨h1.1.symm.trans h2.1, h1.2.symm.trans h2.2⟩
      rw [hrr.1, hrr.2, gcdEntry_eq_pick, ← hb, ← hi]
      exact hval₂.mono_mem fun a ha => by rw [hm₂, hM a (by omega)]
    · rw [Function.update_of_ne (by omega), hm₂]
      exact hfill r' c' hc' (by omega)

/-- The invariant of the loop over the rows, after `r` rows. -/
def RowInv (w : ℕ) (bs : List (List ℤ)) (P m F : ℕ) (M₁ : ℕ → ℕ) (r : ℕ) (y : Data 29) : Prop :=
  Base bs P m F M₁ y ∧ y.regs ii = r ∧ y.regs ptr = F + 4 + r * (2 * m) ∧
    Filled w bs m F M₁ y.mem (r * (2 * m))

/-- **One row** keeps the invariant. -/
theorem row_step {w : ℕ} {bs : List (List ℤ)} {P m F : ℕ} {M₁ : ℕ → ℕ}
    (hbs : IntListListAt w M₁ P bs F) (hm1 : 1 ≤ m) (hz₀ : M₁ F = 0) (hz₁ : M₁ (F + 1) = 0)
    (hfit : Fits w (F + alloc bs.length m)) (y : Data 29)
    (hy : RowInv w bs P m F M₁ (y.regs ii) y) (hr : y.regs ii < bs.length * m) :
    ∃ z, ExecWithin w row y z (48 * m + 10) ∧ RowInv w bs P m F M₁ (y.regs ii + 1) z ∧
      z.regs ii = y.regs ii + 1 := by
  obtain ⟨⟨hpbs, hmm, hfr, hres, hzp, hnr, hnc, hone, hzero, hdmax, hnt, hM⟩, hii, hptr,
    hfill⟩ := hy
  obtain ⟨r, hrv⟩ : ∃ r, y.regs ii = r := ⟨_, rfl⟩
  rw [hrv] at hr hptr hfill ⊢
  have hfit' : Fits w (F + (bs.length * m * (2 * m) + 4)) := hfit
  have hrm : bs.length * m ≤ bs.length * m * (2 * m) := Nat.le_mul_of_pos_right _ (by omega)
  have h1 : Fits w 1 := hfit'.of_le (by omega)
  have hj : r / m < bs.length := (Nat.div_lt_iff_lt_mul (by omega)).2 hr
  have hPF := hbs.1
  obtain ⟨Q, hQ⟩ : ∃ Q, M₁ (P + 1 + r / m) = Q := ⟨_, rfl⟩
  have hbj : IntListAt w M₁ Q bs[r / m] F := hQ ▸ hbs.2.2 (r / m) hj
  have hQF : Q + bs[r / m].length < F := hbj.1
  have hread : y.mem (P + r / m + 1) = Q := by
    rw [hM _ (by omega), show P + r / m + 1 = P + 1 + r / m by omega, hQ]
  have hlen : y.mem Q = bs[r / m].length := by rw [hM Q (by omega)]; exact hbj.2.1
  have hfrm : Fits w (r / m) := hfit'.of_le (by
    have := Nat.div_le_self r m
    omega)
  have hfrm' : Fits w (r % m) := hfit'.of_le (by
    have := Nat.mod_le r m
    omega)
  have hfP : Fits w (P + r / m) := hfit'.of_le (by omega)
  have hfP' : Fits w (P + r / m + 1) := hfit'.of_le (by omega)
  have hfQ : Fits w Q := hfit'.of_le (by omega)
  have hfl : Fits w bs[r / m].length := hfit'.of_le (by omega)
  have hfr1 : Fits w (r + 1) := hfit'.of_le (by omega)
  unfold row
  wram_exec [hrv, hmm, hpbs, hone, hread, hlen]
  refine WP.name fun y₁ hy₁ => ?_
  have r₁ : ∀ q : Fin 29, q ≠ cj → q ≠ ci → q ≠ tmp → q ≠ cl → q ≠ clen → q ≠ jj →
      y₁.regs q = y.regs q := by
    intro q b₁ b₂ b₃ b₄ b₅ b₆
    subst hy₁
    wram_simp
  have m₁ : y₁.mem = y.mem := by subst hy₁; rfl
  have hj₁ : y₁.regs jj = 0 := by subst hy₁; wram_simp
  have hcl₁ : y₁.regs cl = Q := by subst hy₁; wram_simp
  have hclen₁ : y₁.regs clen = bs[r / m].length := by subst hy₁; wram_simp
  have hci₁ : y₁.regs ci = r % m := by subst hy₁; wram_simp [hrv, hmm]
  have hI₁ : RowCellInv w bs bs[r / m] P m F Q (r % m) r M₁ (y₁.regs jj) y₁ := by
    rw [hj₁]
    refine ⟨⟨by rw [r₁ pbs (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hpbs],
      by rw [r₁ mm (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hmm],
      by rw [r₁ frontier (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide), hfr],
      by rw [r₁ res (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hres],
      by rw [r₁ zp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hzp],
      by rw [r₁ nr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hnr],
      by rw [r₁ nc (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hnc],
      by rw [r₁ one (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hone],
      by rw [r₁ zero (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hzero],
      by rw [r₁ dmax (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hdmax],
      by rw [r₁ nt (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hnt],
      fun a ha => by rw [m₁, hM a ha]⟩, hcl₁, hclen₁, hci₁,
      by rw [r₁ ii (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hrv],
      by rw [r₁ ptr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hptr]; omega,
      by rw [m₁, Nat.add_zero]; exact hfill⟩
  obtain ⟨y₂, hy₂, hI₂, -⟩ := ExecWithin.loop_count (index := jj) (limit := nc) (N := 2 * m)
    (T := 22) (body := cell) (fun c y => RowCellInv w bs bs[r / m] P m F Q (r % m) r M₁ c y)
    (fun y hy => hy.1.2.2.2.2.2.2.1)
    (fun y hy hc => cell_step (hbj.toView) hz₀ hz₁ hfit hr
      (List.getD_eq_getElem _ _ hj).symm rfl y hy hc) (by omega) hI₁
  rw [hj₁, Nat.sub_zero] at hy₂
  refine WP.of_execWithin hy₂ ?_
  obtain ⟨⟨hpbs₂, hmm₂, hfr₂, hres₂, hzp₂, hnr₂, hnc₂, hone₂, hzero₂, hdmax₂, hnt₂, hM₂⟩, -, -,
    -, hii₂, hptr₂, hfill₂⟩ := hI₂
  wram_exec [hii₂, hone₂]
  refine ⟨?_, by wram_simp⟩
  have e : r * (2 * m) + 2 * m = (r + 1) * (2 * m) := by ring
  have r₅ : ∀ q : Fin 29, q ≠ ii → (y₂.set ii (r + 1)).regs q = y₂.regs q := by
    intro q b
    wram_simp
  exact ⟨⟨by rw [r₅ pbs (by decide), hpbs₂], by rw [r₅ mm (by decide), hmm₂],
    by rw [r₅ frontier (by decide), hfr₂], by rw [r₅ res (by decide), hres₂],
    by rw [r₅ zp (by decide), hzp₂], by rw [r₅ nr (by decide), hnr₂],
    by rw [r₅ nc (by decide), hnc₂], by rw [r₅ one (by decide), hone₂],
    by rw [r₅ zero (by decide), hzero₂], by rw [r₅ dmax (by decide), hdmax₂],
    by rw [r₅ nt (by decide), hnt₂], hM₂⟩,
    by wram_simp, by rw [r₅ ptr (by decide), hptr₂, e], by rw [← e]; exact hfill₂⟩

/-- **The gcd matrix on the word RAM.** For a list of integer lists `bs` (`IntListListAt`) at `pbs`
below the frontier `F`, with `gcdDeg bs` in `mm`, the program writes the integer `0` at `F` and the
table `gcdTable bs` (`IntTableAt`) at `F + 2`, whose entries are shared with `bs` and that `0`; it
leaves `F + 2` in `res` and sets the frontier to `F + alloc |bs| (gcdDeg bs)`, within
`time |bs| (gcdDeg bs)` instructions. Memory below `F` and the input registers are unchanged. -/
theorem exec {w : ℕ} (x : Data 29) {bs : List (List ℤ)} {F : ℕ}
    (hf : x.regs frontier = F) (hbs : IntListListAt w x.mem (x.regs pbs) bs F)
    (hm : x.regs mm = gcdDeg bs) (hfit : Fits w (F + alloc bs.length (gcdDeg bs))) :
    ∃ y, ExecWithin w program x y (time bs.length (gcdDeg bs)) ∧ y.regs res = F + 2 ∧
      IntTableAt w y.mem (F + 2) (gcdTable bs) (y.regs frontier) ∧
      y.regs frontier = F + alloc bs.length (gcdDeg bs) ∧ (∀ a < F, y.mem a = x.mem a) ∧
      y.regs pbs = x.regs pbs ∧ y.regs mm = gcdDeg bs := by
  obtain ⟨P, hP⟩ : ∃ P, x.regs pbs = P := ⟨_, rfl⟩
  rw [hP] at hbs ⊢
  set m := gcdDeg bs with hmdef
  have hm1 : 1 ≤ m := one_le_gcdDeg bs
  have hfit' : Fits w (F + (bs.length * m * (2 * m) + 4)) := hfit
  have h1 : Fits w 1 := hfit'.of_le (by omega)
  have hPF := hbs.1
  have hmP : x.mem P = bs.length := hbs.2.1
  have hf2m : Fits w (m + m) := by
    rcases Nat.eq_zero_or_pos bs.length with h0 | hpos
    · have hbs0 : bs = [] := List.length_eq_zero_iff.1 h0
      have : m = 1 := by rw [hmdef, hbs0]; rfl
      exact hfit'.of_le (by omega)
    · have := Nat.le_mul_of_pos_left (2 * m) (show 0 < bs.length * m from Nat.mul_pos hpos hm1)
      exact hfit'.of_le (by omega)
  have hftm : Fits w (bs.length * m) := hfit'.of_le (by
    have := Nat.le_mul_of_pos_right (bs.length * m) (show 0 < 2 * m by omega)
    omega)
  have hf3 : Fits w (F + 3) := hfit'.of_le (by omega)
  have hf4 : Fits w (F + 4) := hfit'.of_le (by omega)
  have hfd : Fits w (m + m - 1) := hf2m.of_le (by omega)
  unfold program
  wram_exec [hP, hmP, hm, hf]
  refine WP.name fun x₀ hx₀ => ?_
  have hM₀ : ∀ a < F, x₀.mem a = x.mem a := fun a ha => by subst hx₀; wram_simp
  have hz₀ : x₀.mem F = 0 := by subst hx₀; wram_simp
  have hz₁ : x₀.mem (F + 1) = 0 := by subst hx₀; wram_simp
  have hh₀ : x₀.mem (F + 2) = bs.length * m := by subst hx₀; wram_simp
  have hh₁ : x₀.mem (F + 3) = m + m := by subst hx₀; wram_simp
  have hbs₀ : IntListListAt w x₀.mem P bs F := hbs.mono_mem hM₀
  have hi₀ : x₀.regs ii = 0 := by subst hx₀; wram_simp
  have hI₀ : RowInv w bs P m F x₀.mem (x₀.regs ii) x₀ := by
    rw [hi₀]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun a _ => rfl⟩, hi₀, ?_, ?_⟩
    · subst hx₀; wram_simp [hP]
    · subst hx₀; wram_simp [hm]
    · subst hx₀; wram_simp [hf]
    · subst hx₀; wram_simp [hf]
    · subst hx₀; wram_simp [hf]
    · subst hx₀; wram_simp [hmP, hm]
    · subst hx₀; wram_simp [hm]; omega
    · subst hx₀; wram_simp
    · subst hx₀; wram_simp
    · subst hx₀; wram_simp [hm]; omega
    · subst hx₀; wram_simp [hmP]
    · subst hx₀; wram_simp [hf]; omega
    · intro r c _ hk
      simp at hk
  obtain ⟨y, hy, hyI, -⟩ := ExecWithin.loop_count (index := ii) (limit := nr)
    (N := bs.length * m) (T := 48 * m + 10) (body := row)
    (fun r y => RowInv w bs P m F x₀.mem r y) (fun y hy => hy.1.2.2.2.2.2.1)
    (fun y hy hr => row_step hbs₀ hm1 hz₀ hz₁ hfit y hy hr) (by omega) hI₀
  rw [hi₀, Nat.sub_zero] at hy
  refine WP.of_execWithin hy ?_
  obtain ⟨⟨hpbs', hmm', hfr', hres', -, -, -, -, -, -, -, hM'⟩, -, hptr', hfill'⟩ := hyI
  wram_exec [hptr']
  have hT : bs.length * m * (48 * m + 10 + 2) + 2 + 16 + 1 ≤ time bs.length m := by
    unfold time
    ring_nf
    omega
  refine ⟨by omega, by wram_simp [hres'], ?_, (by wram_simp; unfold alloc; ring),
    (fun a ha => by wram_simp; rw [hM' a (by omega), hM₀ a ha]),
    by wram_simp [hpbs'], by wram_simp [hmm']⟩
  wram_simp
  refine ⟨gcdTable_wellFormed bs, ?_, ?_, ?_, fun r hr c hc => ?_⟩
  · show F + 2 + 2 + bs.length * m * (2 * m) ≤ F + 4 + bs.length * m * (2 * m)
    omega
  · show y.mem (F + 2) = bs.length * m
    rw [hM' _ (by omega), hh₀]
  · show y.mem (F + 2 + 1) = 2 * m
    rw [hM' _ (by omega), hh₁]
    omega
  · have hr' : r < bs.length * m := hr
    have hc' : c < 2 * m := hc
    rw [show (gcdTable bs).numCols = 2 * m from rfl, gcdTable_entry hr' hc',
      show F + 2 + 2 + (r * (2 * m) + c) = F + 4 + (r * (2 * m) + c) by omega]
    have hk : r * (2 * m) + c < bs.length * m * (2 * m) := by
      have := Nat.mul_le_mul_right (2 * m) (show r + 1 ≤ bs.length * m by omega)
      rw [Nat.add_mul, Nat.one_mul] at this
      omega
    exact ((hfill' r c hc' hk).mono_mem fun a ha => hM' a (by omega)).mono (by omega)

/-- `GcdTableW.exec` on renamed registers. -/
theorem exec_rename {r w : ℕ} (g : Fin 29 → Fin r) (hg : g.Injective) (x : Data r)
    {bs : List (List ℤ)} {F : ℕ} (hf : x.regs (g frontier) = F)
    (hbs : IntListListAt w x.mem (x.regs (g pbs)) bs F) (hm : x.regs (g mm) = gcdDeg bs)
    (hfit : Fits w (F + alloc bs.length (gcdDeg bs))) :
    ∃ y, ExecWithin w (program.rename g) x y (time bs.length (gcdDeg bs)) ∧
      y.regs (g res) = F + 2 ∧ IntTableAt w y.mem (F + 2) (gcdTable bs) (y.regs (g frontier)) ∧
      y.regs (g frontier) = F + alloc bs.length (gcdDeg bs) ∧ (∀ a < F, y.mem a = x.mem a) ∧
      y.regs (g pbs) = x.regs (g pbs) ∧ y.regs (g mm) = gcdDeg bs ∧
      ∀ j, (∀ i, g i ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec (x.comap g) hf hbs hm hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, hframe⟩

end GcdTableW

end ShortestVectorLIP.WordRAM
