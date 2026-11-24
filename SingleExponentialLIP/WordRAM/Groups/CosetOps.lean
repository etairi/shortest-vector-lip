import SingleExponentialLIP.WordRAM.Groups.CosetMerge
import SingleExponentialLIP.WordRAM.LinAlg.Proj
import SingleExponentialLIP.WordRAM.Lattice.SpanBasis
import SingleExponentialLIP.Algorithm.Step3F

/-!
# Operations on compact cosets on the word RAM

Section 4 of the paper manipulates compact cosets `aG` of lattice isometries (a representative and
generators of a finite group `G ≤ GL(M) ∩ O(Q)`). At Level F (`Algorithm/Cosets.lean`,
`Algorithm/Step3F.lean`) a compact coset is a `CosetF n n'` (reference basis `src`, representative
images `rep`, generators `gens` as matrices in the basis `src`). This file gives word-RAM (Level W)
programs refining exactly (same outputs, on all inputs) the remaining coset operations:
`CosetF.image`, `CosetF.withRep`, `CosetF.gram`, `CosetF.prod` (orthogonal products),
`CosetF.memCoset` (membership, Section 4), `CosetF.rebase` (change of reference basis) and
`CosetF.rebaseList`. It proves no numbered lemma of the paper; it realizes the computational side
of the coset manipulations of Section 4 used in Lemma 17 and in Step 3 of `Shell_D` (Eq. (13)).

The representations are those of `Groups/Cosets.lean` (`CosetAt`, `OptCosetAt`, `GLListAt`) and of
`LinAlg/RatVec.lean` (`VecListAt`, `VecAt`, `MatAt`). All programs follow the allocation discipline
of `docs/BIGNUM_BRIEF.md`: nothing below the initial frontier `f` is written, every cell read is
written first, results lie in `[f, frontier)`, and they may share data below `f`. Every program has
a main theorem `exec` and a form `exec_rename` on injectively renamed registers.

## Programs

* `WithRepW` (8 registers): the record of `C.withRep r gs` (sharing `C.src`, `r`, `gs`);
  `time = 13`, `alloc = 4`.
* `ColsOfIntW` (16 registers): the columns `(M l i : ℚ)_l` of a `d × d` integer table as a
  `VecListAt` (rationals point to the integers of the table and to a shared `1`);
  `time d = d (17 d + 20) + 30`, `alloc d = 4 + d + d (3 d + 1)`.
* `ColCombW` (119 registers; `LinComb` in the bank `0, …, 105`): the combinations
  `Σ_k c i k • V k` of a `VecListAt` `V` with coefficient vectors given by a pointer array (each
  output vector above `f + 2 + e`, `HNFOut.VecAbove`);
  `time e m n β = e (LinComb.time m n β β + 15) + 15`, `alloc e m n β = 2 + e + e LinComb.alloc m n β β`.
* `ImageW` (127 registers): `C.image g` (`ColsOfIntW`, then `ColCombW` on `C.rep`);
  `time d n' β = ColsOfIntW.time d + ColCombW.time d n' d β + 20`.
* `GramW` (134 registers; `GramTableW` of `LinAlg/Proj.lean`): `C.gram G` as a `MatAt`;
  `time n d β = GramTableW.time n d β β + 10`.
* `MemCosetW` (`MC.r + 232` registers: `MatMemW` in the bank `0, …, MC.r + 51`, `RelGLW` at offset
  `MC.r + 52`): `C.memCoset O imgs` as a flag, by `relGL C.rep imgs` (`RelGLW`) and one membership
  test (`MatMemW`, one call of the membership code);
  `time MC n' d b G L = RelGLW.time n' d b + MatMemW.time MC G d (max L (relK n' d b)) + 30`.
* `ProdW` (56 registers; `front`, `gensPart`, `tail`): `C₁.prod C₂` from shared integers `0`, `1`,
  the concatenated bases and images (`VecCatW`, vectors shared) and the tables of `diag(g, 1)`,
  `diag(1, g)` (`BlocksW`/`BlockW`, entries shared; a block at offset `lo` is computed in the
  rotated form `embedMat`, avoiding nested branches);
  `time d₁ d₂ m₁ m₂ = 2 VecCatW.time d₁ d₂ + gensTime (d₁ + d₂) m₁ m₂ + 60`.
* `HeaderW` (14 registers): a `VecListAt` from a pointer array.
* `ConjW` (192 registers): `conjGL? P P' g` for the columns of `P`, `P'` and the table of `g`:
  the columns of `g`, `g P`, `P' g P` (`ColsOfIntW`, `ColCombW`), of `g⁻¹ P` (`CoordsW`: the
  coordinates of the columns of `P` in those of `g`, exact since `g` is invertible), of `P' g⁻¹ P`,
  then the tests of `RelGLW` (`RelGLW.tail2`: integrality of both, product `1`).
* `RebaseW` (221 registers): `C.rebase src'`: `P`, `P'` by `CoordsW` (as `relMatQ`), the
  conjugates of all generators (`ConjW`), the list of new generators growing append-only (copied
  with the new matrix appended), and the new representative images `colComb C.rep P` (`ColCombW`);
  `time n n' d b βg βr m = 2 CoordsW.time n d b + 2 HeaderW.time d + m (bodyTime d β₀ m + 2) +
  ColCombW.time d n' d βR + 150` with `β₀ = max (2 relK n d b) βg`, `βR = max βr (2 relK n d b)`.
* `RebaseListW` (232 registers): `C.rebaseList S` (`RebaseW` when `|S| = C.d`).
* `RebaseSpanW` (`SC.r + 409` registers: `SpanBasisW` in the bank `0, …, SC.r + 169`,
  `RebaseListW` at offset `SC.r + 170`): `C.rebaseList (spanBasis H X)` for the Hermite oracle `H`
  derived from the cited normal form `SC : SquareHNFCode O` (the rebasing of Step 3, `step3F`);
  `time SC X n' d b βg βr m = SpanBasisW.time SC X + RebaseListW.time n n' d b βg βr m + 20`.

All bounds are explicit polynomials (compositions of the explicit bounds of `LinComb`, `RatSolveW`,
`CoordsW`, `RelGLW`, `MatMemW`, `GramTableW`, and of the cited bound of `SquareHNFCode` through
`SpanBasisW`) in the rank `d`, the dimensions `n`, `n'`, the numbers of generators and the bit sizes
(heights) of the inputs. Closed forms: `ColCombW.time_le` (`41030 (e+1)(m+1)(n+1)³(β+1)³`),
`ImageW.time_le` (`41100 (d+1)⁴ (n'+1) (β+1)³`), `GramW.time_le` (`3000050 (d+1)² (n+1)⁶ (β+1)³`),
`ProdW.time_le` (`200 (m₁+m₂+1)(d₁+d₂+1)²`), with the matching `alloc_le`. The bit sizes of intermediate
values are derived at Level F with explicit constants: entries of products by
`CosetOps.ratBits_sum_smul_le` / `ConjW.ratBits_mul_le` (`4 β (d + 1) + 3`), solutions of
coordinate systems by `CosetOps.ratBits_sol_le` (`2 relK m d b`, from `coordSys_sol_bound`), and
relative maps by `natAbs_relGL_le`.

## Level F

* `CosetOps.colsOf`, `sum_smul_colsOf`, `colComb_colsOf`, `solMat_ofFn_colsOf`;
  `linearIndependent_colsOf_gl`, `isSome_inv_sol`, `solMat_inv_mul` (the coordinates of the columns
  of `P` in those of `g` are `g⁻¹ P`); `conjGL?_isSome_iff_sol`, `conjGL?_val_sol` (`conjGL?` from
  the two computed matrices); `rebase_eq_of_sols`, `rebase_eq_none_of_left`/`_right`.
* `CosetOps.embedMat`, `blockMat_one_right`, `blockMat_one_left` (`diag(g, 1)`, `diag(1, g)` as
  embedded blocks), `ProdW.getElem_prod_gens`.

## Design notes

* Outputs of `RatSolveW` (inside `CoordsW`) and of the tests of `RelGLW` are only known to be valid
  below their final frontier, so `RebaseW` never writes below the current frontier once such an
  output is live (the list of new generators is copied, not reserved). The only arrays reserved
  before being filled are written while `LinComb` runs (`ColCombW`), whose outputs lie above their
  call frontiers (`CosetOps.vecAbove_of_out`), or contain only pointers to data computed before
  (`ColsOfIntW`, `ProdW`); no program here calls a cited oracle after reserving a cell
  (`MemCosetW` reserves nothing), so the hazard of `docs/BIGNUM_BRIEF.md` does not arise.
* `rebase` uses `g⁻¹` (in `P' g⁻¹ P`); `GLListAt` stores only `g`, so `ConjW` computes `g⁻¹ P` by
  exact solving instead of inverting `g`.
-/

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword Cslib.LinearAlgebra

/-! ### Helpers -/

namespace CosetOps

/-- The digit counts of a rational are at most its bit lengths. -/
theorem ratDigits_le_ratBits {w : ℕ} (hw : 2 ≤ w) (q : ℚ) : ratDigits w q ≤ ratBits q := by
  unfold ratDigits ratBits
  have h1 := digitLen_le_log hw q.num.natAbs
  have h2 := digitLen_le_log hw q.den
  omega

/-- A vector written by `LinComb` at `F` (cells, rationals and blocks above their pointers) is a
vector above any `L ≤ F`. -/
theorem vecAbove_of_out {w : ℕ} {mem : ℕ → ℕ} {F F' n L : ℕ} {v : Fin n → ℚ} (hL : L ≤ F)
    (hv : VecAt w mem F v F')
    (habove : ∀ i : Fin n, F + n + 1 ≤ mem (F + 1 + i) ∧
      mem (F + 1 + i) + 2 ≤ mem (mem (F + 1 + i)) ∧
      mem (F + 1 + i) + 2 ≤ mem (mem (F + 1 + i) + 1)) :
    HNFOut.VecAbove w mem F v L F' := by
  obtain ⟨hv₁, hv₂, hv₃⟩ := hv
  refine ⟨hL, hv₁, hv₂, fun j => ⟨by have := (habove j).1; omega, by
    have := (habove j).1; have := (habove j).2.1; omega, by
    have := (habove j).1; have := (habove j).2.2; omega, hv₃ j⟩⟩

/-- The rational `z / 1` from the pointer to an integer `z` and the pointer to a block of `1`. -/
theorem ratAt_intCast {w : ℕ} (hw : 2 ≤ w) {m : ℕ → ℕ} {p F : ℕ} {z : ℤ} (hp : p + 1 < F)
    (hz : IntAt w m (m p) z F) (h₀ : m (m (p + 1)) = 1) (h₁ : m (m (p + 1) + 1) = 1)
    (hO : m (p + 1) + 2 ≤ F) : RatAt w m p (z : ℚ) F := by
  refine ⟨hp, by rw [Rat.num_intCast]; exact hz, ?_⟩
  rw [Rat.den_intCast]
  exact ⟨NatAddBit.holds_one hw h₀ h₁, by unfold blockEnd; rw [NatAddBit.digitLen_one hw]; omega⟩

end CosetOps

/-! ### `withRep` -/

namespace WithRepW

/-- The address of the coset `C` (`CosetAt`; preserved). -/
abbrev pc : Fin 8 := 0
/-- The address of the representative images `r` (`VecListAt`; preserved). -/
abbrev pr : Fin 8 := 1
/-- The address of the generators `gs` (`GLListAt`; preserved). -/
abbrev pg : Fin 8 := 2
/-- The frontier. -/
abbrev frontier : Fin 8 := 3
/-- The result: the address of the new record, the initial frontier. -/
abbrev res : Fin 8 := 4
/-- Constant one. -/
abbrev one : Fin 8 := 5
/-- Scratch address. -/
abbrev a : Fin 8 := 6
/-- Scratch. -/
abbrev t : Fin 8 := 7

/-- The record `C.d`, `C.src`, `r`, `gs` at the frontier. -/
def program : Code .standard 8 := ram[
  one ← #1; res ← frontier; t ← *pc; *res ← t; a ← pc + one; t ← *a; a ← res + one; *a ← t;
  a ← a + one; *a ← pr; a ← a + one; *a ← pg; frontier ← a + one ]

/-- The instruction bound. -/
def time : ℕ := 13

/-- The cells allocated: the record. -/
def alloc : ℕ := 4

/-- **The coset with new representative images and generators** (refines `CosetF.withRep`). For a
coset `C` at `pc` (`CosetAt`), images `r` of its basis at `pr` (`VecListAt`) and generators `gs`
at `pg` (`GLListAt`), below the frontier `f`, with `f + 4` fitting a word, the program writes the
record of `C.withRep r gs` (sharing the basis of `C`, `r` and `gs`) at `f`, leaves `f` in `res` and
sets the frontier to `f + 4`, within `13` instructions. Memory below `f` and the registers `pc`,
`pr`, `pg` are unchanged. -/
theorem exec {w : ℕ} (x : Data 8) {n n' : ℕ} {C : Algorithm.CosetF n n'}
    {r : Fin C.d → Algorithm.Vec n'} {gs : List (GL (Fin C.d) ℤ)} {f : ℕ}
    (hf : x.regs frontier = f) (hC : CosetAt w x.mem (x.regs pc) C f)
    (hr : VecListAt w x.mem (x.regs pr) r f) (hg : GLListAt w x.mem (x.regs pg) gs f)
    (hfit : Fits w (f + alloc)) :
    ∃ y, ExecWithin w program x y time ∧ y.regs res = f ∧
      CosetAt w y.mem f (C.withRep r gs) (y.regs frontier) ∧ y.regs frontier = f + alloc ∧
      (∀ c < f, y.mem c = x.mem c) ∧ y.regs pc = x.regs pc ∧ y.regs pr = x.regs pr ∧
      y.regs pg = x.regs pg := by
  obtain ⟨hp4, hd, hs, -, -⟩ := hC
  have hal : alloc = 4 := rfl
  have h1 : Fits w 1 := hfit.of_le (by omega)
  have hpc1 : Fits w (x.regs pc + 1) := hfit.of_le (by omega)
  have hf1 : Fits w (f + 1) := hfit.of_le (by omega)
  have hf2 : Fits w (f + 1 + 1) := hfit.of_le (by omega)
  have hf3 : Fits w (f + 1 + 1 + 1) := hfit.of_le (by omega)
  have hf4 : Fits w (f + 1 + 1 + 1 + 1) := hfit.of_le (by omega)
  unfold program
  wram_exec [hf, hd]
  have hm : ∀ c < f, (Function.update (Function.update (Function.update (Function.update x.mem
      f C.d) (f + 1) (x.mem (x.regs pc + 1))) (f + 1 + 1) (x.regs pr)) (f + 1 + 1 + 1)
      (x.regs pg)) c = x.mem c := by
    intro c hc
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
  refine ⟨by wram_simp, ?_, by wram_simp; omega, fun c hc => ?_, by wram_simp, by wram_simp,
    by wram_simp⟩
  · wram_simp
    refine ⟨by omega, ?_, ?_, ?_, ?_⟩
    · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), Function.update_self]
    · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_self]
      exact SpanBasisW.vecListAt_mono (hs.mono_mem hm) (by omega)
    · rw [Function.update_of_ne (by omega), Function.update_self]
      exact SpanBasisW.vecListAt_mono (hr.mono_mem hm) (by omega)
    · rw [Function.update_self]
      exact (hg.mono_mem hm).mono (by omega)
  · wram_simp

/-- **`withRep` on renamed registers.** -/
theorem exec_rename {r' w : ℕ} (g : Fin 8 → Fin r') (hg : g.Injective) (x : Data r') {n n' : ℕ}
    {C : Algorithm.CosetF n n'} {r : Fin C.d → Algorithm.Vec n'} {gs : List (GL (Fin C.d) ℤ)}
    {f : ℕ} (hf : x.regs (g frontier) = f) (hC : CosetAt w x.mem (x.regs (g pc)) C f)
    (hr : VecListAt w x.mem (x.regs (g pr)) r f) (hgs : GLListAt w x.mem (x.regs (g pg)) gs f)
    (hfit : Fits w (f + alloc)) :
    ∃ y, ExecWithin w (program.rename g) x y time ∧ y.regs (g res) = f ∧
      CosetAt w y.mem f (C.withRep r gs) (y.regs (g frontier)) ∧
      y.regs (g frontier) = f + alloc ∧ (∀ c < f, y.mem c = x.mem c) ∧
      y.regs (g pc) = x.regs (g pc) ∧ y.regs (g pr) = x.regs (g pr) ∧
      y.regs (g pg) = x.regs (g pg) ∧ ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec (x.comap g) hf hC hr hgs hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, hframe⟩

end WithRepW

/-! ### The columns of an integer matrix as rational vectors -/

namespace ColsOfIntW

/-- The address of the table of the matrix (`IntMatTableAt`; preserved). -/
abbrev pu : Fin 16 := 0
/-- The frontier. -/
abbrev frontier : Fin 16 := 1
/-- The result: the address of the list of columns, the initial frontier. -/
abbrev res : Fin 16 := 2
/-- Constant one. -/
abbrev one : Fin 16 := 3
/-- Constant two. -/
abbrev two : Fin 16 := 4
/-- The dimension `d`. -/
abbrev dd : Fin 16 := 5
/-- The first pointer cell of the table. -/
abbrev ubase : Fin 16 := 6
/-- The address of the shared natural number `1`. -/
abbrev pone : Fin 16 := 7
/-- The column counter. -/
abbrev ii : Fin 16 := 8
/-- The entry counter. -/
abbrev ll : Fin 16 := 9
/-- The address of the current column vector. -/
abbrev cvec : Fin 16 := 10
/-- The address of the rationals of the current column vector. -/
abbrev cdat : Fin 16 := 11
/-- Scratch. -/
abbrev t : Fin 16 := 12
/-- Scratch. -/
abbrev s : Fin 16 := 13
/-- Scratch. -/
abbrev u : Fin 16 := 14
/-- The size `3 d + 1` of a column vector with its rationals. -/
abbrev sz : Fin 16 := 15

/-- One pointer of the list: the address `cur` of column `i`, then `cur + (3 d + 1)`. -/
def ptrBody : Code .standard 16 := ram[
  s ← res + two; s ← s + ii; *s ← cvec; cvec ← cvec + sz; ii ← ii + one ]

/-- Entry `l` of column `i`: the rational `M l i / 1` at `cdat + 2 l` (pointers to the integer of
the table and to the shared `1`), and its address in the pointer cell `cvec + 1 + l`. -/
def coefBody : Code .standard 16 := ram[
  t ← ll * dd; t ← t + ii; t ← ubase + t; t ← *t;
  s ← ll + ll; s ← cdat + s; *s ← t; s ← s + one; *s ← pone;
  s ← ll + ll; s ← cdat + s; u ← cvec + one; u ← u + ll; *u ← s; ll ← ll + one ]

/-- The loop over the entries of a column. -/
def coefLoop : Code .standard 16 := .loop (.lt ll dd) coefBody

/-- Column `i`: its length cell at the frontier, then `coefLoop`. -/
def colBody : Code .standard 16 := ram[
  cvec ← frontier; *cvec ← dd; cdat ← cvec + one; cdat ← cdat + dd; frontier ← cvec + sz;
  ll ← #0; ⟪coefLoop⟫; ii ← ii + one ]

/-- **The columns of an integer matrix**: the header `d, d` and `d` pointer cells of the list at the
frontier `f`, the shared natural number `1`, the pointers to the columns (which have the fixed size
`3 d + 1`, so their addresses are known in advance), then `colBody` for `i = 0, …, d - 1`. -/
def program : Code .standard 16 := ram[
  one ← #1; two ← #2; dd ← *pu; ubase ← pu + two;
  res ← frontier; *res ← dd; t ← res + one; *t ← dd;
  pone ← res + two; pone ← pone + dd; *pone ← one; t ← pone + one; *t ← one;
  sz ← dd + dd; sz ← sz + dd; sz ← sz + one;
  cvec ← pone + two; ii ← #0;
  while ii < dd do [ ⟪ptrBody⟫ ];
  frontier ← pone + two; ii ← #0;
  while ii < dd do [ ⟪colBody⟫ ] ]

/-- The instruction bound for a `d × d` matrix. -/
def time (d : ℕ) : ℕ := d * (17 * d + 20) + 30

/-- The cells allocated: the list, the shared `1` and the columns. -/
def alloc (d : ℕ) : ℕ := 4 + d + d * (3 * d + 1)

/-- The registers written by the loop over the entries. -/
def coefRegs : List (Fin 16) := [t, s, u, ll]

/-- The invariant of the loop over the entries of column `i`, for the column vector at `F`, the
table of `M` at `pU` and the shared `1` at `pO`. -/
def CoefInv (d F pU pO i : ℕ) (M₀ : ℕ → ℕ) (x₀ : Data 16) (l : ℕ) (y : Data 16) : Prop :=
  (∀ q : Fin 16, q ∉ coefRegs → y.regs q = x₀.regs q) ∧ (∀ a < F + 1, y.mem a = M₀ a) ∧
    ∀ l' < l, y.mem (F + 1 + l') = F + 1 + d + (l' + l') ∧
      y.mem (F + 1 + d + (l' + l')) = M₀ (pU + 2 + (l' * d + i)) ∧
      y.mem (F + 1 + d + (l' + l') + 1) = pO

private theorem coef_step {w d F pU pO i : ℕ} {M₀ : ℕ → ℕ} {x₀ : Data 16} (hi : i < d)
    (hx₀ii : x₀.regs ii = i) (hx₀dd : x₀.regs dd = d) (hx₀ub : x₀.regs ubase = pU + 2)
    (hx₀cd : x₀.regs cdat = F + 1 + d) (hx₀cv : x₀.regs cvec = F) (hx₀one : x₀.regs one = 1)
    (hx₀po : x₀.regs pone = pO) (hsz : pU + 2 + d * d ≤ F) (hfit : Fits w (F + 1 + 3 * d))
    (y : Data 16) (hy : CoefInv d F pU pO i M₀ x₀ (y.regs ll) y) (hl : y.regs ll < d) :
    ∃ z, ExecWithin w coefBody y z 15 ∧ CoefInv d F pU pO i M₀ x₀ (y.regs ll + 1) z ∧
      z.regs ll = y.regs ll + 1 := by
  obtain ⟨hfz, hyM, hdone⟩ := hy
  obtain ⟨lv, hlv⟩ : ∃ v, y.regs ll = v := ⟨_, rfl⟩
  rw [hlv] at hl hdone ⊢
  have hyii : y.regs ii = i := (hfz ii (by decide)).trans hx₀ii
  have hydd : y.regs dd = d := (hfz dd (by decide)).trans hx₀dd
  have hyub : y.regs ubase = pU + 2 := (hfz ubase (by decide)).trans hx₀ub
  have hycd : y.regs cdat = F + 1 + d := (hfz cdat (by decide)).trans hx₀cd
  have hycv : y.regs cvec = F := (hfz cvec (by decide)).trans hx₀cv
  have hyone : y.regs one = 1 := (hfz one (by decide)).trans hx₀one
  have hypo : y.regs pone = pO := (hfz pone (by decide)).trans hx₀po
  have hs : lv * d + i < d * d := rowMajor_lt hl hi
  have h₁ : Fits w (lv * d) := hfit.of_le (by omega)
  have h₂ : Fits w (lv * d + i) := hfit.of_le (by omega)
  have h₃ : Fits w (pU + 2 + (lv * d + i)) := hfit.of_le (by omega)
  have h₄ : Fits w (lv + lv) := hfit.of_le (by omega)
  have h₅ : Fits w (F + 1 + d + (lv + lv)) := hfit.of_le (by omega)
  have h₆ : Fits w (F + 1 + d + (lv + lv) + 1) := hfit.of_le (by omega)
  have h₇ : Fits w (F + 1) := hfit.of_le (by omega)
  have h₈ : Fits w (F + 1 + lv) := hfit.of_le (by omega)
  have h₉ : Fits w (lv + 1) := hfit.of_le (by omega)
  have hrd : y.mem (pU + 2 + (lv * d + i)) = M₀ (pU + 2 + (lv * d + i)) := hyM _ (by omega)
  have n₁ : F + 1 + d + (lv + lv) ≠ F + 1 + d + (lv + lv) + 1 := by omega
  have n₂ : F + 1 + lv ≠ F + 1 + d + (lv + lv) := by omega
  have n₃ : F + 1 + lv ≠ F + 1 + d + (lv + lv) + 1 := by omega
  unfold coefBody
  wram_exec [hyii, hydd, hlv, hyub, hrd, hycd, hyone, hypo, hycv]
  refine ⟨⟨fun q hq => ?_, fun a ha => ?_, fun l' hl' => ?_⟩, by wram_simp⟩
  · have hq' := hq
    simp only [coefRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hq'
    obtain ⟨b₁, b₂, b₃, b₄⟩ := hq'
    wram_simp
    exact hfz q hq
  · have a₁ : F + 1 + lv ≠ a := by omega
    have a₂ : F + 1 + d + (lv + lv) + 1 ≠ a := by omega
    have a₃ : F + 1 + d + (lv + lv) ≠ a := by omega
    wram_simp
    exact hyM a ha
  · by_cases hcur : l' = lv
    · subst hcur
      refine ⟨by wram_simp, by wram_simp, by wram_simp⟩
    · have hl'' : l' < lv := by omega
      obtain ⟨d₁, d₂, d₃⟩ := hdone l' hl''
      have m₁ : F + 1 + lv ≠ F + 1 + l' := by omega
      have m₂ : F + 1 + d + (lv + lv) + 1 ≠ F + 1 + l' := by omega
      have m₃ : F + 1 + d + (lv + lv) ≠ F + 1 + l' := by omega
      have m₄ : F + 1 + lv ≠ F + 1 + d + (l' + l') := by omega
      have m₅ : F + 1 + d + (lv + lv) + 1 ≠ F + 1 + d + (l' + l') := by omega
      have m₆ : F + 1 + d + (lv + lv) ≠ F + 1 + d + (l' + l') := by omega
      have m₇ : F + 1 + lv ≠ F + 1 + d + (l' + l') + 1 := by omega
      have m₈ : F + 1 + d + (lv + lv) + 1 ≠ F + 1 + d + (l' + l') + 1 := by omega
      have m₉ : F + 1 + d + (lv + lv) ≠ F + 1 + d + (l' + l') + 1 := by omega
      refine ⟨by wram_simp; exact d₁, by wram_simp; exact d₂, by wram_simp; exact d₃⟩

/-- The loop over the entries of column `i`. -/
private theorem coefs_exec {w d F pU pO i : ℕ} {M₀ : ℕ → ℕ} (x : Data 16) (hi : i < d)
    (hii : x.regs ii = i) (hdd : x.regs dd = d) (hub : x.regs ubase = pU + 2)
    (hcd : x.regs cdat = F + 1 + d) (hcv : x.regs cvec = F) (hone : x.regs one = 1)
    (hpo : x.regs pone = pO) (hll : x.regs ll = 0) (hsz : pU + 2 + d * d ≤ F)
    (hfit : Fits w (F + 1 + 3 * d)) (hx : CoefInv d F pU pO i M₀ x 0 x) :
    ∃ y, ExecWithin w coefLoop x y (d * 17 + 2) ∧ CoefInv d F pU pO i M₀ x d y := by
  obtain ⟨y, hy, hyI, -⟩ := ExecWithin.loop_count (w := w) (index := ll) (limit := dd) (N := d)
    (T := 15) (body := coefBody) (x := x)
    (fun l y => CoefInv d F pU pO i M₀ x l y)
    (fun y hy => (hy.1 dd (by decide)).trans hdd)
    (fun y hy hl => coef_step hi hii hdd hub hcd hcv hone hpo hsz hfit y hy hl)
    (by omega) (by rw [hll]; exact hx)
  rw [hll, Nat.sub_zero] at hy
  exact ⟨y, hy.mono (by omega), hyI⟩

/-- The invariant of the loop over the pointers after `e` pointers. -/
def PInv (x : Data 16) (d f B S : ℕ) (e : ℕ) (y : Data 16) : Prop :=
  y.regs pu = x.regs pu ∧ y.regs res = f ∧ y.regs one = 1 ∧ y.regs two = 2 ∧ y.regs dd = d ∧
    y.regs ubase = x.regs pu + 2 ∧ y.regs pone = f + 2 + d ∧ y.regs sz = S ∧
    y.regs cvec = B + e * S ∧ y.mem f = d ∧ y.mem (f + 1) = d ∧ y.mem (f + 2 + d) = 1 ∧
    y.mem (f + 2 + d + 1) = 1 ∧ (∀ e' < e, y.mem (f + 2 + e') = B + e' * S) ∧
    (∀ a < f, y.mem a = x.mem a)

/-- One pointer. -/
private theorem ptr_step {w d f B S : ℕ} {x : Data 16} (hB : B = f + 2 + d + 2)
    (hfit : Fits w (B + d * S)) (y : Data 16) (hy : PInv x d f B S (y.regs ii) y)
    (hlt : y.regs ii < d) :
    ∃ z, ExecWithin w ptrBody y z 5 ∧ PInv x d f B S (y.regs ii + 1) z ∧
      z.regs ii = y.regs ii + 1 := by
  obtain ⟨e, he⟩ : ∃ e, y.regs ii = e := ⟨_, rfl⟩
  rw [he] at hy hlt ⊢
  obtain ⟨g_pu, g_res, g_one, g_two, g_dd, g_ub, g_po, g_sz, g_cv, hk0, hk1, ho0, ho1, hptr,
    hmem⟩ := hy
  have heS : (e + 1) * S ≤ d * S := Nat.mul_le_mul_right _ hlt
  have hsS : (e + 1) * S = e * S + S := Nat.succ_mul _ _
  have hf₁ : Fits w (f + 2) := hfit.of_le (by omega)
  have hf₂ : Fits w (f + 2 + e) := hfit.of_le (by omega)
  have hf₃ : Fits w (B + e * S + S) := hfit.of_le (by omega)
  have hf₄ : Fits w (e + 1) := hfit.of_le (by omega)
  unfold ptrBody
  wram_exec [g_res, g_two, he, g_cv, g_sz, g_one]
  refine ⟨⟨by wram_simp [g_pu], by wram_simp [g_res], by wram_simp [g_one], by wram_simp [g_two],
    by wram_simp [g_dd], by wram_simp [g_ub], by wram_simp [g_po], by wram_simp [g_sz],
    by wram_simp; rw [hsS]; omega, by wram_simp [hk0], by wram_simp [hk1], by wram_simp [ho0],
    by wram_simp [ho1], fun e' he' => ?_, fun a ha => by wram_simp [hmem a ha]⟩,
    by wram_simp⟩
  rcases Nat.lt_succ_iff_lt_or_eq.1 he' with he'' | he''
  · wram_simp [hptr e' he'']
  · subst he''
    wram_simp

/-- The invariant of the loop over the columns after `e` columns. -/
def Inv (w : ℕ) (x : Data 16) {d : ℕ} (M : Matrix (Fin d) (Fin d) ℤ) (f B S : ℕ) (e : ℕ)
    (y : Data 16) : Prop :=
  y.regs pu = x.regs pu ∧ y.regs res = f ∧ y.regs one = 1 ∧ y.regs two = 2 ∧ y.regs dd = d ∧
    y.regs ubase = x.regs pu + 2 ∧ y.regs pone = f + 2 + d ∧ y.regs sz = S ∧
    y.regs frontier = B + e * S ∧ y.mem f = d ∧ y.mem (f + 1) = d ∧ y.mem (f + 2 + d) = 1 ∧
    y.mem (f + 2 + d + 1) = 1 ∧ (∀ e' < d, y.mem (f + 2 + e') = B + e' * S) ∧
    (∀ (e' : ℕ) (he' : e' < d), e' < e →
      VecAt w y.mem (B + e' * S) (fun l : Fin d => ((M l ⟨e', he'⟩ : ℤ) : ℚ))
        (y.regs frontier)) ∧
    (∀ a < f, y.mem a = x.mem a)

set_option maxHeartbeats 1000000 in
/-- **One column.** -/
theorem body_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 16) {d : ℕ} {M : Matrix (Fin d) (Fin d) ℤ}
    {f B S : ℕ} (hpu : IntMatTableAt w x.mem (x.regs pu) M f) (hB : B = f + 2 + d + 2)
    (hS : S = 3 * d + 1) (hfit : Fits w (B + d * S)) (y : Data 16)
    (hy : Inv w x M f B S (y.regs ii) y) (hlt : y.regs ii < d) :
    ∃ z, ExecWithin w colBody y z (d * 17 + 10) ∧ Inv w x M f B S (y.regs ii + 1) z ∧
      z.regs ii = y.regs ii + 1 := by
  obtain ⟨e, he⟩ : ∃ e, y.regs ii = e := ⟨_, rfl⟩
  rw [he] at hy hlt ⊢
  obtain ⟨g_pu, g_res, g_one, g_two, g_dd, g_ub, g_po, g_sz, g_fr, hk0, hk1, ho0, ho1, hptr,
    hent, hmem⟩ := hy
  obtain ⟨pU, hpU⟩ : ∃ p, x.regs pu = p := ⟨_, rfl⟩
  rw [hpU] at hpu g_pu g_ub
  obtain ⟨hUsz, hUr, hUc, hUcell⟩ := intMatTableAt_iff.1 hpu
  obtain ⟨F, hF⟩ : ∃ F, B + e * S = F := ⟨_, rfl⟩
  rw [hF] at g_fr
  have heS : (e + 1) * S ≤ d * S := Nat.mul_le_mul_right _ hlt
  have hsS : (e + 1) * S = e * S + S := Nat.succ_mul _ _
  have hf₁ : Fits w (F + 1) := hfit.of_le (by omega)
  have hf₂ : Fits w (F + 1 + d) := hfit.of_le (by omega)
  have hf₃ : Fits w (F + S) := hfit.of_le (by omega)
  have hfe : Fits w (e + 1) := hfit.of_le (by omega)
  unfold colBody
  wram_exec [g_fr, g_dd, g_one, g_sz]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : ∀ a, a ≠ F → x₁.mem a = y.mem a := fun a ha => by subst hx₁; wram_simp
  have em₁F : x₁.mem F = d := by subst hx₁; wram_simp
  have e₁ : x₁.regs ii = e ∧ x₁.regs dd = d ∧ x₁.regs ubase = pU + 2 ∧
      x₁.regs cdat = F + 1 + d ∧ x₁.regs cvec = F ∧ x₁.regs one = 1 ∧
      x₁.regs pone = f + 2 + d ∧ x₁.regs ll = 0 := by
    subst hx₁
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> wram_simp [he, g_dd, g_ub, g_fr, g_one, g_po]
  obtain ⟨e₁₁, e₁₂, e₁₃, e₁₄, e₁₅, e₁₆, e₁₇, e₁₈⟩ := e₁
  have hsz : pU + 2 + d * d ≤ F := by omega
  wram_call (coefs_exec x₁ hlt e₁₁ e₁₂ e₁₃ e₁₄ e₁₅ e₁₆ e₁₇ e₁₈ hsz (hfit.of_le (by omega))
    ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩) with x₂ hI₂
  obtain ⟨hfz₂, hM₂, hdone₂⟩ := hI₂
  have hx₂y : ∀ a < F, x₂.mem a = y.mem a := fun a ha => by
    rw [hM₂ a (by omega), em₁ a (by omega)]
  -- the column vector
  have hcol : VecAt w x₂.mem F (fun l : Fin d => ((M l ⟨e, hlt⟩ : ℤ) : ℚ)) (F + S) := by
    refine ⟨by omega, by rw [hM₂ F (by omega), em₁F], fun l => ?_⟩
    obtain ⟨d₁, d₂, d₃⟩ := hdone₂ l l.2
    rw [d₁]
    have hidx := rowMajor_lt l.2 hlt
    refine CosetOps.ratAt_intCast hw (by omega) ?_ ?_ ?_ (by rw [d₃]; omega)
    · rw [d₂, em₁ _ (by omega), hmem _ (by omega)]
      have hc := hUcell l ⟨e, hlt⟩
      exact (hc.mono_mem fun a ha => by rw [hx₂y a (by omega), hmem a ha]).mono (by omega)
    · rw [d₃, hx₂y _ (by omega), ho0]
    · rw [d₃, hx₂y _ (by omega), ho1]
  have k₂ : ∀ q : Fin 16, q ∉ coefRegs → x₂.regs q = x₁.regs q := fun q hq => hfz₂ q hq
  have x₂fr : x₂.regs frontier = F + S := by
    rw [k₂ frontier (by decide)]; subst hx₁; wram_simp [g_fr, g_sz]
  have x₂ii : x₂.regs ii = e := by rw [k₂ ii (by decide), e₁₁]
  have x₂one : x₂.regs one = 1 := by rw [k₂ one (by decide), e₁₆]
  wram_exec [x₂ii, x₂one]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun e' he' => ?_,
    fun e' he' hlt' => ?_, fun a ha => ?_⟩, by wram_simp⟩
  · wram_simp; rw [k₂ pu (by decide), hpU]; subst hx₁; wram_simp [g_pu]
  · wram_simp; rw [k₂ res (by decide)]; subst hx₁; wram_simp [g_res]
  · wram_simp; exact x₂one
  · wram_simp; rw [k₂ two (by decide)]; subst hx₁; wram_simp [g_two]
  · wram_simp; rw [k₂ dd (by decide), e₁₂]
  · wram_simp; rw [k₂ ubase (by decide), e₁₃, hpU]
  · wram_simp; rw [k₂ pone (by decide), e₁₇]
  · wram_simp; rw [k₂ sz (by decide)]; subst hx₁; wram_simp [g_sz]
  · wram_simp; rw [x₂fr, hsS]; omega
  · wram_simp; rw [hx₂y f (by omega), hk0]
  · wram_simp; rw [hx₂y (f + 1) (by omega), hk1]
  · wram_simp; rw [hx₂y _ (by omega), ho0]
  · wram_simp; rw [hx₂y _ (by omega), ho1]
  · wram_simp; rw [hx₂y _ (by omega), hptr e' he']
  · wram_simp
    rw [x₂fr]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hlt' with he'' | he''
    · have hS' : e' * S + S ≤ e * S := by
        have := Nat.mul_le_mul_right S (show e' + 1 ≤ e by omega)
        rw [Nat.succ_mul] at this
        exact this
      have h₄ := hent e' he' he''
      rw [g_fr] at h₄
      have hF' := hF
      exact (h₄.mono_mem fun a ha => hx₂y a ha).mono (by omega)
    · subst he''
      rw [hF]
      exact hcol
  · wram_simp
    rw [hx₂y a (by omega), hmem a ha]

/-- **The columns of an integer matrix as rational vectors.** For `w ≥ 2` and the table of a
`d × d` integer matrix `M` at `pu` (`IntMatTableAt`) below the frontier `f`, with `f + alloc d`
fitting a word, the program writes at `f` the list of the `d` columns `(M l i : ℚ)_l` of `M`
(`VecListAt`; each rational points to the integer of the table and to a shared `1`), leaves `f` in
`res` and sets the frontier to `f + alloc d`, within `time d` instructions. Memory below `f` and
`pu` are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 16) {d : ℕ} {M : Matrix (Fin d) (Fin d) ℤ} {f : ℕ}
    (hf : x.regs frontier = f) (hpu : IntMatTableAt w x.mem (x.regs pu) M f)
    (hfit : Fits w (f + alloc d)) :
    ∃ y, ExecWithin w program x y (time d) ∧ y.regs res = f ∧
      VecListAt w y.mem f (fun i l : Fin d => ((M l i : ℤ) : ℚ)) (y.regs frontier) ∧
      y.regs frontier = f + alloc d ∧ (∀ a < f, y.mem a = x.mem a) ∧ y.regs pu = x.regs pu := by
  obtain ⟨pU, hpU⟩ : ∃ p, x.regs pu = p := ⟨_, rfl⟩
  have hpu' := hpu
  rw [hpU] at hpu'
  obtain ⟨hUsz, hUr, hUc, -⟩ := intMatTableAt_iff.1 hpu'
  have hal : alloc d = 4 + d + d * (3 * d + 1) := rfl
  obtain ⟨B, hB⟩ : ∃ B, B = f + 2 + d + 2 := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S, S = 3 * d + 1 := ⟨_, rfl⟩
  have hdS : d * S = 3 * (d * d) + d := by rw [hS]; ring
  have hBS : f + alloc d = B + d * S := by rw [hal, ← hS]; omega
  have hdd' : d ≤ d * d := Nat.le_mul_self d
  have h1 : Fits w 1 := fits_one (by omega)
  have h2 : Fits w 2 := (fits_self w).of_le hw
  have hfu2 : Fits w (pU + 2) := hfit.of_le (by omega)
  have hf1 : Fits w (f + 1) := hfit.of_le (by omega)
  have hf2 : Fits w (f + 2) := hfit.of_le (by omega)
  have hf3 : Fits w (f + 2 + d) := hfit.of_le (by omega)
  have hf4 : Fits w (f + 2 + d + 1) := hfit.of_le (by omega)
  have hf5 : Fits w (f + 2 + d + 2) := hfit.of_le (by omega)
  have hd2 : Fits w (d + d) := hfit.of_le (by omega)
  have hd3 : Fits w (d + d + d) := hfit.of_le (by omega)
  have hd4 : Fits w (d + d + d + 1) := hfit.of_le (by omega)
  unfold program
  wram_exec [hpU, hUr, hf]
  refine WP.name fun x₀ hx₀ => ?_
  have hx₀i : x₀.regs ii = 0 := by subst hx₀; wram_simp
  have hx₀P : PInv x d f B S (x₀.regs ii) x₀ := by
    rw [hx₀i]
    unfold PInv
    refine ⟨by subst hx₀; wram_simp [hpU], by subst hx₀; wram_simp, by subst hx₀; wram_simp,
      by subst hx₀; wram_simp, by subst hx₀; wram_simp, by subst hx₀; wram_simp [hpU],
      by subst hx₀; wram_simp, by subst hx₀; wram_simp; omega, by subst hx₀; wram_simp; omega,
      by subst hx₀; wram_simp, by subst hx₀; wram_simp, by subst hx₀; wram_simp,
      by subst hx₀; wram_simp, fun e' he' => absurd he' (Nat.not_lt_zero _),
      fun a ha => by subst hx₀; wram_simp⟩
  obtain ⟨y₁, hrun₁, hP₁, -⟩ := ExecWithin.loop_count (index := ii) (limit := dd) (N := d)
    (body := ptrBody) (PInv x d f B S) (fun y hy => hy.2.2.2.2.1)
    (ptr_step hB (by rw [← hBS]; exact hfit)) (by omega) hx₀P
  rw [hx₀i, Nat.sub_zero] at hrun₁
  refine WP.of_execWithin hrun₁ ?_
  obtain ⟨g_pu, g_res, g_one, g_two, g_dd, g_ub, g_po, g_sz, -, hk0, hk1, ho0, ho1, hptr,
    hmem⟩ := hP₁
  wram_exec [g_po, g_two]
  refine WP.name fun x₂ hx₂ => ?_
  have hx₂i : x₂.regs ii = 0 := by subst hx₂; wram_simp
  have hx₂P : Inv w x M f B S (x₂.regs ii) x₂ := by
    rw [hx₂i]
    unfold Inv
    refine ⟨by subst hx₂; wram_simp [g_pu], by subst hx₂; wram_simp [g_res],
      by subst hx₂; wram_simp [g_one], by subst hx₂; wram_simp [g_two],
      by subst hx₂; wram_simp [g_dd], by subst hx₂; wram_simp [g_ub],
      by subst hx₂; wram_simp [g_po], by subst hx₂; wram_simp [g_sz],
      by subst hx₂; wram_simp [g_po]; omega, by subst hx₂; wram_simp [hk0],
      by subst hx₂; wram_simp [hk1], by subst hx₂; wram_simp [ho0], by subst hx₂; wram_simp [ho1],
      fun e' he' => by subst hx₂; wram_simp [hptr e' he'],
      fun e' _ he' => absurd he' (Nat.not_lt_zero _), fun a ha => by subst hx₂; wram_simp [hmem a ha]⟩
  obtain ⟨y, hrun, hPy, -⟩ := ExecWithin.loop_count (index := ii) (limit := dd) (N := d)
    (body := colBody) (Inv w x M f B S) (fun y hy => hy.2.2.2.2.1)
    (body_exec hw x hpu hB hS (by rw [← hBS]; exact hfit)) (by omega) hx₂P
  rw [hx₂i, Nat.sub_zero] at hrun
  obtain ⟨y_pu, y_res, -, -, -, -, -, -, y_fr, yk0, yk1, -, -, yptr, yent, ymem⟩ := hPy
  refine WP.of_execWithin hrun ⟨by unfold time; nlinarith, y_res, ⟨by omega, yk0, yk1,
    fun j => ?_⟩, by rw [y_fr, hBS], ymem, y_pu⟩
  rw [yptr j j.2]
  exact yent j j.2 j.2

/-- **The columns of an integer matrix, on renamed registers.** -/
theorem exec_rename {r w : ℕ} (g : Fin 16 → Fin r) (hg : g.Injective) (hw : 2 ≤ w) (x : Data r)
    {d : ℕ} {M : Matrix (Fin d) (Fin d) ℤ} {f : ℕ} (hf : x.regs (g frontier) = f)
    (hpu : IntMatTableAt w x.mem (x.regs (g pu)) M f) (hfit : Fits w (f + alloc d)) :
    ∃ y, ExecWithin w (program.rename g) x y (time d) ∧ y.regs (g res) = f ∧
      VecListAt w y.mem f (fun i l : Fin d => ((M l i : ℤ) : ℚ)) (y.regs (g frontier)) ∧
      y.regs (g frontier) = f + alloc d ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs (g pu) = x.regs (g pu) ∧ ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hf hpu hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, hframe⟩

end ColsOfIntW


/-! ### Column combinations of a list of vectors -/

namespace ColCombW

open RatVec

/-- Bank register `LinComb.pv`. -/
abbrev lPv : Fin 119 := 90
/-- Bank register `LinComb.pc`. -/
abbrev lPc : Fin 119 := 91
/-- Bank register `LinComb.beta`. -/
abbrev lBeta : Fin 119 := 92
/-- Bank register `LinComb.half`. -/
abbrev lHalf : Fin 119 := 93
/-- Bank register `LinComb.frontier`. -/
abbrev lFrontier : Fin 119 := 94
/-- Bank register `LinComb.res`. -/
abbrev lRes : Fin 119 := 95
/-- The address of the list `V` (`VecListAt`; preserved). -/
abbrev pv : Fin 119 := 106
/-- The address of the pointer array of the coefficient vectors (preserved). -/
abbrev pm : Fin 119 := 107
/-- The number of coefficient vectors (preserved). -/
abbrev ne : Fin 119 := 108
/-- The radix (preserved). -/
abbrev beta : Fin 119 := 109
/-- The half width `w / 2` (preserved). -/
abbrev half : Fin 119 := 110
/-- The frontier. -/
abbrev frontier : Fin 119 := 111
/-- The result: the address of the list of combinations, the initial frontier. -/
abbrev res : Fin 119 := 112
/-- Constant one. -/
abbrev one : Fin 119 := 113
/-- Constant two. -/
abbrev two : Fin 119 := 114
/-- The length of the vectors of `V`. -/
abbrev dim : Fin 119 := 115
/-- The counter. -/
abbrev ii : Fin 119 := 116
/-- Scratch. -/
abbrev t : Fin 119 := 117
/-- Scratch. -/
abbrev s : Fin 119 := 118

/-- Combination `i`: `Σ_k c i k • V k` (`LinComb`, with the coefficient vector at the address in
the cell `pm + i`), and its address in the cell `f + 2 + i` of the list. -/
def colBody : Code .standard 119 := ram[
  t ← pm + ii; t ← *t;
  lPv ← pv; lPc ← t; lBeta ← beta; lHalf ← half; lFrontier ← frontier;
  ⟪LinComb.program.rename (natBank (by norm_num))⟫;
  t ← lRes; s ← res + two; s ← s + ii; *s ← t; frontier ← lFrontier; ii ← ii + one ]

/-- **Column combinations** `Σ_k c i k • V k` for `i < e`: the header `e, m` and `e` pointer cells
of the list at the frontier `f`, then `colBody` for `i = 0, …, e - 1`. -/
def program : Code .standard 119 := ram[
  one ← #1; two ← #2; t ← pv + one; dim ← *t;
  res ← frontier; *res ← ne; t ← res + one; *t ← dim;
  frontier ← res + two; frontier ← frontier + ne; ii ← #0;
  while ii < ne do [ ⟪colBody⟫ ] ]

/-- The instruction bound, for `e` combinations of `n` vectors of length `m` with entries of at
most `β` bits. -/
def time (e m n β : ℕ) : ℕ := e * (LinComb.time m n β β + 15) + 15

/-- The cells allocated: the list and `e` combinations. -/
def alloc (e m n β : ℕ) : ℕ := 2 + e + e * LinComb.alloc m n β β

/-- The invariant of the loop after `i` combinations. -/
def Inv (w : ℕ) (x : Data 119) {m n e : ℕ} (V : Fin n → Fin m → ℚ) (c : Fin e → Fin n → ℚ)
    (f A i : ℕ) (y : Data 119) : Prop :=
  y.regs pv = x.regs pv ∧ y.regs pm = x.regs pm ∧ y.regs ne = e ∧ y.regs beta = radix w ∧
    y.regs half = w / 2 ∧ y.regs res = f ∧ y.regs one = 1 ∧ y.regs two = 2 ∧ y.regs dim = m ∧
    f + 2 + e ≤ y.regs frontier ∧ y.regs frontier ≤ f + 2 + e + i * A ∧
    y.mem f = e ∧ y.mem (f + 1) = m ∧
    (∀ (i' : ℕ) (hi' : i' < e), i' < i →
      HNFOut.VecAbove w y.mem (y.mem (f + 2 + i')) (∑ k, c ⟨i', hi'⟩ k • V k) (f + 2 + e)
        (y.regs frontier)) ∧
    (∀ a < f, y.mem a = x.mem a)

set_option maxHeartbeats 1000000 in
/-- **One combination.** -/
theorem body_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 119) {m n e : ℕ} {V : Fin n → Fin m → ℚ}
    {c : Fin e → Fin n → ℚ} {f β : ℕ}
    (hpv : VecListAt w x.mem (x.regs pv) V f) (hpm : x.regs pm + e ≤ f)
    (hc : ∀ i : Fin e, VecAt w x.mem (x.mem (x.regs pm + i)) (c i) f)
    (hVb : ∀ k j, ratBits (V k j) ≤ β) (hcb : ∀ i k, ratBits (c i k) ≤ β)
    (hfit : Fits w (f + alloc e m n β)) (y : Data 119)
    (hy : Inv w x V c f (LinComb.alloc m n β β) (y.regs ii) y) (hlt : y.regs ii < e) :
    ∃ z, ExecWithin w colBody y z (LinComb.time m n β β + 13) ∧
      Inv w x V c f (LinComb.alloc m n β β) (y.regs ii + 1) z ∧ z.regs ii = y.regs ii + 1 := by
  obtain ⟨i, hi⟩ : ∃ i, y.regs ii = i := ⟨_, rfl⟩
  rw [hi] at hy hlt ⊢
  obtain ⟨g_pv, g_pm, g_ne, g_beta, g_half, g_res, g_one, g_two, g_dim, hF0, hF, hk0, hk1,
    hent, hmem⟩ := hy
  obtain ⟨F, hFr⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
  rw [hFr] at hF0 hF hent
  obtain ⟨pV, hpV⟩ : ∃ p, x.regs pv = p := ⟨_, rfl⟩
  obtain ⟨pM, hpM⟩ : ∃ p, x.regs pm = p := ⟨_, rfl⟩
  rw [hpV] at hpv g_pv
  rw [hpM] at hpm hc g_pm
  have hal : alloc e m n β = 2 + e + e * LinComb.alloc m n β β := rfl
  have hiA : (i + 1) * LinComb.alloc m n β β ≤ e * LinComb.alloc m n β β :=
    Nat.mul_le_mul_right _ hlt
  have hsA : (i + 1) * LinComb.alloc m n β β =
      i * LinComb.alloc m n β β + LinComb.alloc m n β β := Nat.succ_mul _ _
  have hFA : F + LinComb.alloc m n β β ≤ f + alloc e m n β := by omega
  have hf₁ : Fits w (pM + i) := hfit.of_le (by omega)
  have hrd : y.mem (pM + i) = x.mem (pM + i) := hmem _ (by omega)
  unfold colBody
  wram_exec [g_pm, hi, hrd, g_pv, g_beta, g_half, hFr]
  refine WP.name fun x₃ hx₃ => ?_
  have em₃ : x₃.mem = y.mem := by subst hx₃; rfl
  have g₃ : ∀ r' : Fin 119, 106 ≤ r'.val → r' ≠ t → x₃.regs r' = y.regs r' := by
    intro r' hr' ht'
    have n₁ : r' ≠ lPv := fin_ne_of_lt hr' (by decide)
    have n₂ : r' ≠ lPc := fin_ne_of_lt hr' (by decide)
    have n₃ : r' ≠ lBeta := fin_ne_of_lt hr' (by decide)
    have n₄ : r' ≠ lHalf := fin_ne_of_lt hr' (by decide)
    have n₅ : r' ≠ lFrontier := fin_ne_of_lt hr' (by decide)
    subst hx₃; wram_simp
  have hpvF : VecListAt w x₃.mem pV V F :=
    Proj.vecListAt_mono (hpv.mono_mem fun a ha => by rw [em₃, hmem a ha]) (by omega)
  have hcF : VecAt w x₃.mem (x.mem (pM + i)) (c ⟨i, hlt⟩) F :=
    vecAt_mono ((hc ⟨i, hlt⟩).mono_mem fun a ha => by rw [em₃, hmem a ha]) (by omega)
  wram_call (LinComb.exec hw (x₃.comap (natBank (k := 106) (n := 119) (by norm_num)))
    (V := V) (c := c ⟨i, hlt⟩) (f := F) (β := β) (ℓ := β)
    (by show x₃.regs lBeta = radix w; subst hx₃; wram_simp [g_beta])
    (by show x₃.regs lHalf = w / 2; subst hx₃; wram_simp [g_half])
    (by show x₃.regs lFrontier = F; subst hx₃; wram_simp [hFr])
    (by show VecListAt w x₃.mem (x₃.regs lPv) V F
        rw [show x₃.regs lPv = pV by subst hx₃; wram_simp [g_pv]]; exact hpvF)
    (by show VecAt w x₃.mem (x₃.regs lPc) _ F
        rw [show x₃.regs lPc = x.mem (pM + i) by subst hx₃; wram_simp]; exact hcF)
    hVb (fun k j => (CosetOps.ratDigits_le_ratBits hw _).trans (hVb k j))
    (hcb _) (fun k => (CosetOps.ratDigits_le_ratBits hw _).trans (hcb _ k))
    (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₁
      ⟨⟨hres₁, hV₁, habove₁, hhi₁, hmem₁, -, -, -, -⟩, hout₁⟩
  have hres₁' : y₁.regs lRes = F := hres₁
  obtain ⟨F₁, hF₁⟩ : ∃ F', y₁.regs lFrontier = F' := ⟨_, rfl⟩
  have hV₁' : VecAt w y₁.mem F (∑ k, c ⟨i, hlt⟩ k • V k) F₁ := hF₁ ▸ hV₁
  have hhi₁' : F₁ ≤ F + LinComb.alloc m n β β := hF₁ ▸ hhi₁
  have hlo₁ : F + m < F₁ := hV₁'.1
  have hab : HNFOut.VecAbove w y₁.mem F (∑ k, c ⟨i, hlt⟩ k • V k) (f + 2 + e) F₁ :=
    CosetOps.vecAbove_of_out (by omega) hV₁' habove₁
  have k₄ : ∀ r' : Fin 119, 106 ≤ r'.val → r' ≠ t → y₁.regs r' = y.regs r' :=
    fun r' hr' ht' => by rw [hout₁ r' (natBank_ne _ hr'), g₃ r' hr' ht']
  have y₁res : y₁.regs res = f := by rw [k₄ res (by decide) (by decide), g_res]
  have y₁two : y₁.regs two = 2 := by rw [k₄ two (by decide) (by decide), g_two]
  have y₁ii : y₁.regs ii = i := by rw [k₄ ii (by decide) (by decide), hi]
  have y₁one : y₁.regs one = 1 := by rw [k₄ one (by decide) (by decide), g_one]
  have hy₁y : ∀ a < F, y₁.mem a = y.mem a := fun a ha => by rw [hmem₁ a ha, em₃]
  have hff : Fits w (f + 2 + i) := hfit.of_le (by omega)
  have hfe : Fits w (i + 1) := hfit.of_le (by omega)
  have hf2 : Fits w (f + 2) := hfit.of_le (by omega)
  wram_exec [hres₁', y₁res, y₁two, y₁ii, hF₁, y₁one]
  unfold Inv
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun i' hi' hlt' => ?_,
    fun a ha => ?_⟩, by wram_simp⟩
  · wram_simp; rw [k₄ pv (by decide) (by decide), g_pv, hpV]
  · wram_simp; rw [k₄ pm (by decide) (by decide), g_pm, hpM]
  · wram_simp; rw [k₄ ne (by decide) (by decide), g_ne]
  · wram_simp; rw [k₄ beta (by decide) (by decide), g_beta]
  · wram_simp; rw [k₄ half (by decide) (by decide), g_half]
  · wram_simp; exact y₁res
  · wram_simp; exact y₁one
  · wram_simp; exact y₁two
  · wram_simp; rw [k₄ dim (by decide) (by decide), g_dim]
  · wram_simp; omega
  · wram_simp; omega
  · wram_simp; rw [hy₁y f (by omega), hk0]
  · wram_simp; rw [hy₁y (f + 1) (by omega), hk1]
  · by_cases hii : i' = i
    · subst hii
      wram_simp
      exact hab.update_of_lt (by omega)
    · have hi'' : i' < i := by omega
      have h₄ := hent i' hi' hi''
      have r₀ : y₁.mem (f + 2 + i') = y.mem (f + 2 + i') := hy₁y _ (by omega)
      wram_simp [r₀]
      exact ((h₄.mono_mem fun a ha => hy₁y a ha).mono (by omega)).update_of_lt (by omega)
  · wram_simp
    rw [hy₁y a (by omega), hmem a ha]

/-- **Column combinations.** For `w ≥ 2`, a list `V` of `n` vectors of length `m` at `pv`
(`VecListAt`), and `e` coefficient vectors `c i` of length `n` given by the pointer array at `pm`
(the cell `pm + i` points to `c i`, `VecAt`), below the frontier `f`, with `e` in `ne`, the radix in
`beta`, `w / 2` in `half`, entries of at most `β` bits and `f + alloc e m n β` fitting a word, the
program writes at `f` the list of the `e` vectors `Σ_k c i k • V k` (`VecListAt`, each above
`f + 2 + e`: `HNFOut.VecAbove`), leaves `f` in `res`, within `time e m n β` instructions. Memory
below `f` and the registers `beta`, `half`, `pv`, `pm`, `ne` are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 119) {m n e : ℕ} {V : Fin n → Fin m → ℚ}
    {c : Fin e → Fin n → ℚ} {f β : ℕ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hne : x.regs ne = e) (hpv : VecListAt w x.mem (x.regs pv) V f) (hpm : x.regs pm + e ≤ f)
    (hc : ∀ i : Fin e, VecAt w x.mem (x.mem (x.regs pm + i)) (c i) f)
    (hVb : ∀ k j, ratBits (V k j) ≤ β) (hcb : ∀ i k, ratBits (c i k) ≤ β)
    (hfit : Fits w (f + alloc e m n β)) :
    ∃ y, ExecWithin w program x y (time e m n β) ∧ y.regs res = f ∧
      VecListAt w y.mem f (fun i => ∑ k, c i k • V k) (y.regs frontier) ∧
      (∀ i : Fin e, HNFOut.VecAbove w y.mem (y.mem (f + 2 + i)) (∑ k, c i k • V k) (f + 2 + e)
        (y.regs frontier)) ∧
      y.regs frontier ≤ f + alloc e m n β ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs beta = radix w ∧ y.regs half = w / 2 ∧ y.regs pv = x.regs pv ∧
      y.regs pm = x.regs pm ∧ y.regs ne = e := by
  obtain ⟨pV, hpV⟩ : ∃ p, x.regs pv = p := ⟨_, rfl⟩
  have hpv' := hpv
  rw [hpV] at hpv'
  obtain ⟨hpn, hn, hk, -⟩ := hpv'
  have hal : alloc e m n β = 2 + e + e * LinComb.alloc m n β β := rfl
  have h1 : Fits w 1 := fits_one (by omega)
  have h2 : Fits w 2 := (fits_self w).of_le hw
  have hp1 : Fits w (pV + 1) := hfit.of_le (by omega)
  have hf1 : Fits w (f + 1) := hfit.of_le (by omega)
  have hf2 : Fits w (f + 2) := hfit.of_le (by omega)
  have hf3 : Fits w (f + 2 + e) := hfit.of_le (by omega)
  unfold program
  wram_exec [hpV, hk, hf, hne]
  refine WP.name fun x₀ hx₀ => ?_
  have hx₀i : x₀.regs ii = 0 := by subst hx₀; wram_simp
  have hx₀P : Inv w x V c f (LinComb.alloc m n β β) (x₀.regs ii) x₀ := by
    rw [hx₀i]
    unfold Inv
    refine ⟨by subst hx₀; wram_simp [hpV], by subst hx₀; wram_simp, by subst hx₀; wram_simp [hne],
      by subst hx₀; wram_simp [hbeta], by subst hx₀; wram_simp [hhalf],
      by subst hx₀; wram_simp, by subst hx₀; wram_simp, by subst hx₀; wram_simp,
      by subst hx₀; wram_simp, by subst hx₀; wram_simp; omega, by subst hx₀; wram_simp; omega,
      by subst hx₀; wram_simp, by subst hx₀; wram_simp,
      fun i' _ hi' => absurd hi' (Nat.not_lt_zero _), fun a ha => by subst hx₀; wram_simp⟩
  obtain ⟨y, hrun, hPy, -⟩ := ExecWithin.loop_count (index := ii) (limit := ne) (N := e)
    (body := colBody) (Inv w x V c f (LinComb.alloc m n β β)) (fun y hy => hy.2.2.1)
    (body_exec hw x hpv hpm hc hVb hcb hfit) (by omega) hx₀P
  rw [hx₀i, Nat.sub_zero] at hrun
  obtain ⟨g_pv, g_pm, g_ne, g_beta, g_half, g_res, -, -, -, hF0, hF, hyk0, hyk1, hent,
    hmem⟩ := hPy
  have hT : e * (LinComb.time m n β β + 13 + 2) = e * (LinComb.time m n β β + 15) := by ring
  refine WP.of_execWithin hrun ⟨by unfold time; omega, g_res, ⟨by omega, hyk0, hyk1,
    fun j => (hent j j.2 j.2).vecAt⟩, fun j => hent j j.2 j.2, by rw [hal]; omega, hmem, g_beta,
    g_half, g_pv, g_pm, g_ne⟩

/-- **Column combinations, on renamed registers.** -/
theorem exec_rename {r w : ℕ} (g : Fin 119 → Fin r) (hg : g.Injective) (hw : 2 ≤ w)
    (x : Data r) {m n e : ℕ} {V : Fin n → Fin m → ℚ} {c : Fin e → Fin n → ℚ} {f β : ℕ}
    (hbeta : x.regs (g beta) = radix w) (hhalf : x.regs (g half) = w / 2)
    (hf : x.regs (g frontier) = f) (hne : x.regs (g ne) = e)
    (hpv : VecListAt w x.mem (x.regs (g pv)) V f) (hpm : x.regs (g pm) + e ≤ f)
    (hc : ∀ i : Fin e, VecAt w x.mem (x.mem (x.regs (g pm) + i)) (c i) f)
    (hVb : ∀ k j, ratBits (V k j) ≤ β) (hcb : ∀ i k, ratBits (c i k) ≤ β)
    (hfit : Fits w (f + alloc e m n β)) :
    ∃ y, ExecWithin w (program.rename g) x y (time e m n β) ∧ y.regs (g res) = f ∧
      VecListAt w y.mem f (fun i => ∑ k, c i k • V k) (y.regs (g frontier)) ∧
      (∀ i : Fin e, HNFOut.VecAbove w y.mem (y.mem (f + 2 + i)) (∑ k, c i k • V k) (f + 2 + e)
        (y.regs (g frontier))) ∧
      y.regs (g frontier) ≤ f + alloc e m n β ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs (g beta) = radix w ∧ y.regs (g half) = w / 2 ∧ y.regs (g pv) = x.regs (g pv) ∧
      y.regs (g pm) = x.regs (g pm) ∧ y.regs (g ne) = e ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hbeta hhalf hf hne hpv hpm hc hVb hcb hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, hframe⟩

end ColCombW

/-! ### The images of the basis under an element of the coset: `CosetF.image` -/

namespace ImageW

open RatVec

/-- Bank register `ColsOfIntW.pu`. -/
abbrev kPu : Fin 127 := 0
/-- Bank register `ColsOfIntW.frontier`. -/
abbrev kFrontier : Fin 127 := 1
/-- Bank register `ColsOfIntW.res`. -/
abbrev kRes : Fin 127 := 2
/-- Bank register `ColCombW.pv`. -/
abbrev mPv : Fin 127 := 106
/-- Bank register `ColCombW.pm`. -/
abbrev mPm : Fin 127 := 107
/-- Bank register `ColCombW.ne`. -/
abbrev mNe : Fin 127 := 108
/-- Bank register `ColCombW.beta`. -/
abbrev mBeta : Fin 127 := 109
/-- Bank register `ColCombW.half`. -/
abbrev mHalf : Fin 127 := 110
/-- Bank register `ColCombW.frontier`. -/
abbrev mFrontier : Fin 127 := 111
/-- Bank register `ColCombW.res`. -/
abbrev mRes : Fin 127 := 112
/-- The address of the coset `C` (`CosetAt`; preserved). -/
abbrev pc : Fin 127 := 119
/-- The address of the table of the matrix of `g` (`IntMatTableAt`; preserved). -/
abbrev pg : Fin 127 := 120
/-- The radix (preserved). -/
abbrev beta : Fin 127 := 121
/-- The half width `w / 2` (preserved). -/
abbrev half : Fin 127 := 122
/-- The frontier. -/
abbrev frontier : Fin 127 := 123
/-- The result: the address of the list of images. -/
abbrev res : Fin 127 := 124
/-- The address of the columns of `g`. -/
abbrev t : Fin 127 := 125
/-- Scratch. -/
abbrev u : Fin 127 := 126

/-- The bank of the two sub-programs. -/
abbrev kbank : Fin 16 → Fin 127 := natBank (by norm_num)

/-- The bank of `ColCombW`. -/
abbrev mbank : Fin 119 → Fin 127 := natBank (by norm_num)

/-- **`C.image g`**: the columns of `g` as rational vectors (`ColsOfIntW`), then their
combinations of the representative images (`ColCombW`). -/
def program : Code .standard 127 := ram[
  kPu ← pg; kFrontier ← frontier; ⟪ColsOfIntW.program.rename kbank⟫; t ← kRes;
  frontier ← kFrontier; mNe ← *pc; u ← #2; u ← pc + u; mPv ← *u; u ← #2; mPm ← t + u;
  mBeta ← beta; mHalf ← half; mFrontier ← frontier; ⟪ColCombW.program.rename mbank⟫;
  res ← mRes; frontier ← mFrontier ]

/-- The instruction bound, for rank `d`, vectors of length `n'` and entries of at most `β` bits. -/
def time (d n' β : ℕ) : ℕ := ColsOfIntW.time d + ColCombW.time d n' d β + 20

/-- The cells allocated. -/
def alloc (d n' β : ℕ) : ℕ := ColsOfIntW.alloc d + ColCombW.alloc d n' d β

/-- `C.image g` as column combinations. -/
theorem image_eq_colComb {n n' : ℕ} (C : Algorithm.CosetF n n') (g : GL (Fin C.d) ℤ) :
    C.image g = fun i => ∑ k, (fun i l : Fin C.d => ((g.1 l i : ℤ) : ℚ)) i k • C.rep k :=
  rfl

/-- **The images of the basis under `a ∘ g`** (refines `CosetF.image`). For `w ≥ 2`, a coset `C`
at `pc` (`CosetAt`) and the table of `g ∈ GL_{C.d}(ℤ)` at `pg` (`IntMatTableAt`), below the frontier
`f`, the radix in `beta`, `w / 2` in `half`, the entries of `C.rep` and of `g` (as rationals) of at
most `β` bits, and `f + alloc C.d n' β` fitting a word, the program writes the list `C.image g` of
the images `(a ∘ g)(src i) = Σ_k g k i • rep k` (`VecListAt`, in `[f, frontier)`) and leaves its
address in `res`, within `time C.d n' β` instructions. Memory below `f` and the registers `beta`,
`half`, `pc`, `pg` are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 127) {n n' : ℕ} {C : Algorithm.CosetF n n'}
    {g : GL (Fin C.d) ℤ} {f β : ℕ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hC : CosetAt w x.mem (x.regs pc) C f) (hg : IntMatTableAt w x.mem (x.regs pg) g.1 f)
    (hrb : ∀ k j, ratBits (C.rep k j) ≤ β) (hgb : ∀ k i, ratBits (g.1 k i : ℚ) ≤ β)
    (hfit : Fits w (f + alloc C.d n' β)) :
    ∃ y, ExecWithin w program x y (time C.d n' β) ∧ f ≤ y.regs res ∧
      VecListAt w y.mem (y.regs res) (C.image g) (y.regs frontier) ∧
      y.regs frontier ≤ f + alloc C.d n' β ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs beta = radix w ∧ y.regs half = w / 2 ∧ y.regs pc = x.regs pc ∧
      y.regs pg = x.regs pg := by
  obtain ⟨pC, hpC⟩ : ∃ p, x.regs pc = p := ⟨_, rfl⟩
  rw [hpC] at hC
  obtain ⟨hp4, hd, -, hrep, -⟩ := hC
  have hal : alloc C.d n' β = ColsOfIntW.alloc C.d + ColCombW.alloc C.d n' C.d β := rfl
  have h2 : Fits w 2 := (fits_self w).of_le hw
  have hpc2 : Fits w (pC + 2) := hfit.of_le (by omega)
  unfold program
  wram_exec
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have g₁ : ∀ r' : Fin 127, 119 ≤ r'.val → x₁.regs r' = x.regs r' := by
    intro r' hr'
    have n₁ : r' ≠ kPu := fin_ne_of_lt hr' (by decide)
    have n₂ : r' ≠ kFrontier := fin_ne_of_lt hr' (by decide)
    subst hx₁; wram_simp
  wram_call (ColsOfIntW.exec hw (x₁.comap kbank) (M := g.1) (f := f)
    (by show x₁.regs kFrontier = f; subst hx₁; wram_simp [hf])
    (by show IntMatTableAt w x₁.mem (x₁.regs kPu) g.1 f
        rw [em₁, show x₁.regs kPu = x.regs pg by subst hx₁; wram_simp]; exact hg)
    (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₁ ⟨⟨hres₁, hcols₁, hfr₁, hmem₁, -⟩, hout₁⟩
  have hres₁' : y₁.regs kRes = f := hres₁
  have hfr₁' : y₁.regs kFrontier = f + ColsOfIntW.alloc C.d := hfr₁
  have k₁ : ∀ r' : Fin 127, 119 ≤ r'.val → y₁.regs r' = x.regs r' :=
    fun r' hr' => by rw [hout₁ r' (natBank_ne _ (by omega)), g₁ r' hr']
  have hy₁pc : y₁.regs pc = pC := by rw [k₁ pc (by decide), hpC]
  have hm₁ : ∀ a < f, y₁.mem a = x.mem a := fun a ha => by rw [hmem₁ a ha, em₁]
  have hrd₁ : y₁.mem pC = C.d := by rw [hm₁ _ (by omega), hd]
  have hrd₂ : y₁.mem (pC + 2) = x.mem (pC + 2) := hm₁ _ (by omega)
  have hcal : ColsOfIntW.alloc C.d = 4 + C.d + C.d * (3 * C.d + 1) := rfl
  have hf2 : Fits w (f + 2) := hfit.of_le (by omega)
  wram_exec [hres₁', hfr₁', hy₁pc, hrd₁, hrd₂]
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
  have g₂ : ∀ r' : Fin 127, 119 ≤ r'.val → r' ≠ t → r' ≠ u → r' ≠ frontier →
      x₂.regs r' = y₁.regs r' := by
    intro r' hr' h₁ h₂ h₃
    have n₁ : r' ≠ mPv := fin_ne_of_lt hr' (by decide)
    have n₂ : r' ≠ mPm := fin_ne_of_lt hr' (by decide)
    have n₃ : r' ≠ mNe := fin_ne_of_lt hr' (by decide)
    have n₄ : r' ≠ mBeta := fin_ne_of_lt hr' (by decide)
    have n₅ : r' ≠ mHalf := fin_ne_of_lt hr' (by decide)
    have n₆ : r' ≠ mFrontier := fin_ne_of_lt hr' (by decide)
    subst hx₂; wram_simp
  have hrepF : VecListAt w x₂.mem (x.mem (pC + 2)) C.rep (f + ColsOfIntW.alloc C.d) :=
    Proj.vecListAt_mono (hrep.mono_mem fun a ha => by rw [em₂, hm₁ a ha]) (by omega)
  have hcolsF : VecListAt w y₁.mem f (fun i l : Fin C.d => ((g.1 l i : ℤ) : ℚ))
      (f + ColsOfIntW.alloc C.d) := hfr₁ ▸ hcols₁
  wram_call (ColCombW.exec hw (x₂.comap mbank) (V := C.rep)
    (c := fun i l : Fin C.d => ((g.1 l i : ℤ) : ℚ)) (f := f + ColsOfIntW.alloc C.d) (β := β)
    (by show x₂.regs mBeta = radix w; subst hx₂; wram_simp [k₁ beta (by decide), hbeta])
    (by show x₂.regs mHalf = w / 2; subst hx₂; wram_simp [k₁ half (by decide), hhalf])
    (by show x₂.regs mFrontier = _; subst hx₂; wram_simp)
    (by show x₂.regs mNe = C.d; subst hx₂; wram_simp)
    (by show VecListAt w x₂.mem (x₂.regs mPv) C.rep _
        rw [show x₂.regs mPv = x.mem (pC + 2) by subst hx₂; wram_simp]; exact hrepF)
    (by show x₂.regs mPm + C.d ≤ _
        rw [show x₂.regs mPm = f + 2 by subst hx₂; wram_simp]; omega)
    (fun i => by
      show VecAt w x₂.mem (x₂.mem (x₂.regs mPm + i)) _ _
      rw [show x₂.regs mPm = f + 2 by subst hx₂; wram_simp, em₂]
      exact hcolsF.2.2.2 i)
    hrb (fun i k => hgb k i) (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₂
      ⟨⟨hres₂, hV₂, -, hhi₂, hmem₂, -, -, -, -, -⟩, hout₂⟩
  have hres₂' : y₂.regs mRes = f + ColsOfIntW.alloc C.d := hres₂
  obtain ⟨F₂, hF₂⟩ : ∃ F', y₂.regs mFrontier = F' := ⟨_, rfl⟩
  have k₂ : ∀ r' : Fin 127, 119 ≤ r'.val → r' ≠ t → r' ≠ u → r' ≠ frontier →
      y₂.regs r' = x.regs r' := fun r' hr' h₁ h₂ h₃ => by
    rw [hout₂ r' (natBank_ne _ (by omega)), g₂ r' hr' h₁ h₂ h₃, k₁ r' hr']
  wram_exec [hres₂', hF₂]
  refine ⟨by unfold time; omega, by wram_simp; omega, ?_, ?_, fun a ha => ?_, ?_, ?_, ?_, ?_⟩
  · wram_simp
    rw [image_eq_colComb]
    exact hF₂ ▸ hV₂
  · wram_simp
    have hhi₂' : F₂ ≤ f + ColsOfIntW.alloc C.d + ColCombW.alloc C.d n' C.d β := hF₂ ▸ hhi₂
    rw [hal]
    omega
  · wram_simp
    rw [hmem₂ a (by omega), em₂, hm₁ a ha]
  · wram_simp; rw [k₂ beta (by decide) (by decide) (by decide) (by decide), hbeta]
  · wram_simp; rw [k₂ half (by decide) (by decide) (by decide) (by decide), hhalf]
  · wram_simp; rw [k₂ pc (by decide) (by decide) (by decide) (by decide)]
  · wram_simp; rw [k₂ pg (by decide) (by decide) (by decide) (by decide)]

/-- **`CosetF.image` on renamed registers.** -/
theorem exec_rename {r w : ℕ} (gr : Fin 127 → Fin r) (hgr : gr.Injective) (hw : 2 ≤ w)
    (x : Data r) {n n' : ℕ} {C : Algorithm.CosetF n n'} {g : GL (Fin C.d) ℤ} {f β : ℕ}
    (hbeta : x.regs (gr beta) = radix w) (hhalf : x.regs (gr half) = w / 2)
    (hf : x.regs (gr frontier) = f) (hC : CosetAt w x.mem (x.regs (gr pc)) C f)
    (hg : IntMatTableAt w x.mem (x.regs (gr pg)) g.1 f)
    (hrb : ∀ k j, ratBits (C.rep k j) ≤ β) (hgb : ∀ k i, ratBits (g.1 k i : ℚ) ≤ β)
    (hfit : Fits w (f + alloc C.d n' β)) :
    ∃ y, ExecWithin w (program.rename gr) x y (time C.d n' β) ∧ f ≤ y.regs (gr res) ∧
      VecListAt w y.mem (y.regs (gr res)) (C.image g) (y.regs (gr frontier)) ∧
      y.regs (gr frontier) ≤ f + alloc C.d n' β ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs (gr beta) = radix w ∧ y.regs (gr half) = w / 2 ∧
      y.regs (gr pc) = x.regs (gr pc) ∧ y.regs (gr pg) = x.regs (gr pg) ∧
      ∀ j, (∀ k, gr k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩, hframe⟩ :=
    ExecWithin.rename_post hgr (exec hw (x.comap gr) hbeta hhalf hf hC hg hrb hgb hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, hframe⟩

end ImageW


/-! ### The Gram matrix of the reference basis: `CosetF.gram` -/

namespace GramW

open RatVec

/-- Bank register `GramTableW.pg`. -/
abbrev gPg : Fin 134 := 113
/-- Bank register `GramTableW.pv`. -/
abbrev gPv : Fin 134 := 114
/-- Bank register `GramTableW.beta`. -/
abbrev gBeta : Fin 134 := 115
/-- Bank register `GramTableW.half`. -/
abbrev gHalf : Fin 134 := 116
/-- Bank register `GramTableW.frontier`. -/
abbrev gFrontier : Fin 134 := 117
/-- Bank register `GramTableW.res`. -/
abbrev gRes : Fin 134 := 118
/-- The address of the source metric `G` (`MatAt`; preserved). -/
abbrev pG : Fin 134 := 127
/-- The address of the coset `C` (`CosetAt`; preserved). -/
abbrev pc : Fin 134 := 128
/-- The radix (preserved). -/
abbrev beta : Fin 134 := 129
/-- The half width `w / 2` (preserved). -/
abbrev half : Fin 134 := 130
/-- The frontier. -/
abbrev frontier : Fin 134 := 131
/-- The result: the address of the matrix, the initial frontier. -/
abbrev res : Fin 134 := 132
/-- Scratch. -/
abbrev t : Fin 134 := 133

/-- The bank of `GramTableW`. -/
abbrev gbank : Fin 127 → Fin 134 := natBank (by norm_num)

/-- **`C.gram G`**: the Gram table of the reference basis (`GramTableW`). -/
def program : Code .standard 134 := ram[
  gPg ← pG; t ← #1; t ← pc + t; gPv ← *t; gBeta ← beta; gHalf ← half; gFrontier ← frontier;
  ⟪GramTableW.program.rename gbank⟫; res ← gRes; frontier ← gFrontier ]

/-- The instruction bound, for source dimension `n`, rank `d` and entries of at most `β` bits. -/
def time (n d β : ℕ) : ℕ := GramTableW.time n d β β + 10

/-- The cells allocated. -/
def alloc (n d β : ℕ) : ℕ := GramTableW.alloc n d β β

/-- The table of the Gram matrix of the list of the basis vectors is the matrix `C.gram G`. -/
theorem matAt_gram {w : ℕ} {m : ℕ → ℕ} {p F n n' : ℕ} {G : Matrix (Fin n) (Fin n) ℚ}
    {C : Algorithm.CosetF n n'}
    (h : RatTableAt w m p (Algorithm.gramTable G (List.ofFn C.src)) F) :
    MatAt w m p (C.gram G) F := by
  obtain ⟨-, hsz, hr, hc, hent⟩ := h
  have hrows : (Algorithm.gramTable G (List.ofFn C.src)).numRows = C.d := List.length_ofFn
  have hcols : (Algorithm.gramTable G (List.ofFn C.src)).numCols = C.d := List.length_ofFn
  rw [hrows, hcols] at hsz
  refine ⟨by omega, by rw [hr, hrows], by rw [hc, hcols], fun i j => ?_⟩
  have hi : (i : ℕ) < (List.ofFn C.src).length := by rw [List.length_ofFn]; exact i.2
  have hj : (j : ℕ) < (List.ofFn C.src).length := by rw [List.length_ofFn]; exact j.2
  have h₁ := hent i (by rw [hrows]; exact i.2) j (by rw [hcols]; exact j.2)
  rw [hcols, Algorithm.gramTable_entry G (List.ofFn C.src) hi hj, List.getElem_ofFn,
    List.getElem_ofFn] at h₁
  exact h₁

/-- **The Gram matrix `Q` of the reference basis** (refines `CosetF.gram`). For `w ≥ 2`, the
source metric `G` at `pG` (`MatAt`) and a coset `C` at `pc` (`CosetAt`) below the frontier `f`, the
radix in `beta`, `w / 2` in `half`, the entries of `G` and of `C.src` of at most `β` bits, and
`f + alloc n C.d β` fitting a word, the program writes the matrix `C.gram G` (entries
`form G (src i) (src j)`, `MatAt`) at `f`, leaves `f` in `res`, within `time n C.d β`
instructions. Memory below `f` and the registers `beta`, `half`, `pG`, `pc` are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 134) {n n' : ℕ} {G : Matrix (Fin n) (Fin n) ℚ}
    {C : Algorithm.CosetF n n'} {f β : ℕ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hG : MatAt w x.mem (x.regs pG) G f) (hC : CosetAt w x.mem (x.regs pc) C f)
    (hGb : ∀ i j, ratBits (G i j) ≤ β) (hsb : ∀ k i, ratBits (C.src k i) ≤ β)
    (hfit : Fits w (f + alloc n C.d β)) :
    ∃ y, ExecWithin w program x y (time n C.d β) ∧ y.regs res = f ∧
      MatAt w y.mem f (C.gram G) (y.regs frontier) ∧ y.regs frontier ≤ f + alloc n C.d β ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs beta = radix w ∧ y.regs half = w / 2 ∧
      y.regs pG = x.regs pG ∧ y.regs pc = x.regs pc := by
  obtain ⟨pC, hpC⟩ : ∃ p, x.regs pc = p := ⟨_, rfl⟩
  rw [hpC] at hC
  obtain ⟨hp4, -, hsrc, -, -⟩ := hC
  have h1 : Fits w 1 := fits_one (by omega)
  have hpc1 : Fits w (pC + 1) := hfit.of_le (by unfold alloc GramTableW.alloc; omega)
  have hV : VecListAt w x.mem (x.mem (pC + 1)) (List.ofFn C.src).get f :=
    SpanBasisW.vecListAt_ofFn hsrc
  have hlen : (List.ofFn C.src).length = C.d := List.length_ofFn
  unfold program
  wram_exec [hpC]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have g₁ : ∀ r' : Fin 134, 127 ≤ r'.val → r' ≠ t → x₁.regs r' = x.regs r' := by
    intro r' hr' ht'
    have n₁ : r' ≠ gPg := fin_ne_of_lt hr' (by decide)
    have n₂ : r' ≠ gPv := fin_ne_of_lt hr' (by decide)
    have n₃ : r' ≠ gBeta := fin_ne_of_lt hr' (by decide)
    have n₄ : r' ≠ gHalf := fin_ne_of_lt hr' (by decide)
    have n₅ : r' ≠ gFrontier := fin_ne_of_lt hr' (by decide)
    subst hx₁; wram_simp
  wram_call (GramTableW.exec hw (x₁.comap gbank) (G := G) (V := List.ofFn C.src) (f := f)
    (β := β) (ℓ := β)
    (by show x₁.regs gBeta = radix w; subst hx₁; wram_simp [hbeta])
    (by show x₁.regs gHalf = w / 2; subst hx₁; wram_simp [hhalf])
    (by show x₁.regs gFrontier = f; subst hx₁; wram_simp [hf])
    (by show MatAt w x₁.mem (x₁.regs gPg) G f
        rw [em₁, show x₁.regs gPg = x.regs pG by subst hx₁; wram_simp]; exact hG)
    (by show VecListAt w x₁.mem (x₁.regs gPv) _ f
        rw [em₁, show x₁.regs gPv = x.mem (pC + 1) by subst hx₁; wram_simp]; exact hV)
    hGb (fun i j => (CosetOps.ratDigits_le_ratBits hw _).trans (hGb i j))
    (fun v hv i => by
      obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hv
      exact hsb k i)
    (fun v hv i => by
      obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hv
      exact (CosetOps.ratDigits_le_ratBits hw _).trans (hsb k i))
    (by rw [hlen]; exact hfit))
    renamed (natBank_injective _) with y₁ ⟨⟨hres₁, hT₁, hhi₁, hmem₁, -, -, -, -⟩, hout₁⟩
  have hres₁' : y₁.regs gRes = f := hres₁
  obtain ⟨F₁, hF₁⟩ : ∃ F', y₁.regs gFrontier = F' := ⟨_, rfl⟩
  have hT₁' : RatTableAt w y₁.mem f (Algorithm.gramTable G (List.ofFn C.src)) F₁ := hF₁ ▸ hT₁
  have hhi₁' : F₁ ≤ f + GramTableW.alloc n (List.ofFn C.src).length β β := hF₁ ▸ hhi₁
  rw [hlen] at hhi₁'
  have k₁ : ∀ r' : Fin 134, 127 ≤ r'.val → r' ≠ t → y₁.regs r' = x.regs r' :=
    fun r' hr' ht' => by rw [hout₁ r' (natBank_ne _ (by omega)), g₁ r' hr' ht']
  wram_exec [hres₁', hF₁]
  refine ⟨by unfold time; rw [hlen]; omega, by wram_simp, ?_, by wram_simp; exact hhi₁',
    fun a ha => ?_, ?_, ?_, ?_, ?_⟩
  · wram_simp
    exact matAt_gram hT₁'
  · wram_simp
    rw [hmem₁ a ha, em₁]
  · wram_simp; rw [k₁ beta (by decide) (by decide), hbeta]
  · wram_simp; rw [k₁ half (by decide) (by decide), hhalf]
  · wram_simp; rw [k₁ pG (by decide) (by decide)]
  · wram_simp; rw [k₁ pc (by decide) (by decide), hpC]

/-- **`CosetF.gram` on renamed registers.** -/
theorem exec_rename {r w : ℕ} (g : Fin 134 → Fin r) (hg : g.Injective) (hw : 2 ≤ w)
    (x : Data r) {n n' : ℕ} {G : Matrix (Fin n) (Fin n) ℚ} {C : Algorithm.CosetF n n'} {f β : ℕ}
    (hbeta : x.regs (g beta) = radix w) (hhalf : x.regs (g half) = w / 2)
    (hf : x.regs (g frontier) = f) (hG : MatAt w x.mem (x.regs (g pG)) G f)
    (hC : CosetAt w x.mem (x.regs (g pc)) C f)
    (hGb : ∀ i j, ratBits (G i j) ≤ β) (hsb : ∀ k i, ratBits (C.src k i) ≤ β)
    (hfit : Fits w (f + alloc n C.d β)) :
    ∃ y, ExecWithin w (program.rename g) x y (time n C.d β) ∧ y.regs (g res) = f ∧
      MatAt w y.mem f (C.gram G) (y.regs (g frontier)) ∧
      y.regs (g frontier) ≤ f + alloc n C.d β ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs (g beta) = radix w ∧ y.regs (g half) = w / 2 ∧ y.regs (g pG) = x.regs (g pG) ∧
      y.regs (g pc) = x.regs (g pc) ∧ ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hbeta hhalf hf hG hC hGb hsb hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, hframe⟩

end GramW

/-! ### Membership in a coset: `CosetF.memCoset` -/

namespace MemCosetW

open Algorithm

variable {O : MembershipOracle} {MC : MembershipCode O}

/-- Bank register `MatMemW.pl`. -/
abbrev mPl : Fin (MC.r + 232) := ⟨MC.r + 42, by omega⟩
/-- Bank register `MatMemW.pg`. -/
abbrev mPg : Fin (MC.r + 232) := ⟨MC.r + 43, by omega⟩
/-- Bank register `MatMemW.beta`. -/
abbrev mBeta : Fin (MC.r + 232) := ⟨MC.r + 44, by omega⟩
/-- Bank register `MatMemW.half`. -/
abbrev mHalf : Fin (MC.r + 232) := ⟨MC.r + 45, by omega⟩
/-- Bank register `MatMemW.frontier`. -/
abbrev mFrontier : Fin (MC.r + 232) := ⟨MC.r + 46, by omega⟩
/-- Bank register `MatMemW.flag`. -/
abbrev mFlag : Fin (MC.r + 232) := ⟨MC.r + 47, by omega⟩
/-- Bank register `RelGLW.pB`. -/
abbrev gPB : Fin (MC.r + 232) := ⟨MC.r + 204, by omega⟩
/-- Bank register `RelGLW.pY`. -/
abbrev gPY : Fin (MC.r + 232) := ⟨MC.r + 205, by omega⟩
/-- Bank register `RelGLW.beta`. -/
abbrev gBeta : Fin (MC.r + 232) := ⟨MC.r + 206, by omega⟩
/-- Bank register `RelGLW.half`. -/
abbrev gHalf : Fin (MC.r + 232) := ⟨MC.r + 207, by omega⟩
/-- Bank register `RelGLW.frontier`. -/
abbrev gFrontier : Fin (MC.r + 232) := ⟨MC.r + 208, by omega⟩
/-- Bank register `RelGLW.flag`. -/
abbrev gFlag : Fin (MC.r + 232) := ⟨MC.r + 209, by omega⟩
/-- Bank register `RelGLW.res`. -/
abbrev gRes : Fin (MC.r + 232) := ⟨MC.r + 210, by omega⟩
/-- The address of the coset `C` (`CosetAt`; preserved). -/
abbrev pc : Fin (MC.r + 232) := ⟨MC.r + 223, by omega⟩
/-- The address of the images (`VecListAt`; preserved). -/
abbrev pim : Fin (MC.r + 232) := ⟨MC.r + 224, by omega⟩
/-- The radix (preserved). -/
abbrev beta : Fin (MC.r + 232) := ⟨MC.r + 225, by omega⟩
/-- The half width `w / 2` (preserved). -/
abbrev half : Fin (MC.r + 232) := ⟨MC.r + 226, by omega⟩
/-- The frontier. -/
abbrev frontier : Fin (MC.r + 232) := ⟨MC.r + 227, by omega⟩
/-- Output: `1` if the map lies in the coset, `0` otherwise. -/
abbrev flag : Fin (MC.r + 232) := ⟨MC.r + 228, by omega⟩
/-- Constant one. -/
abbrev one : Fin (MC.r + 232) := ⟨MC.r + 229, by omega⟩
/-- Constant zero. -/
abbrev zero : Fin (MC.r + 232) := ⟨MC.r + 230, by omega⟩
/-- Scratch. -/
abbrev t : Fin (MC.r + 232) := ⟨MC.r + 231, by omega⟩

/-- The bank of `MatMemW`. -/
abbrev mbank (MC : MembershipCode O) : Fin (MC.r + 52) → Fin (MC.r + 232) :=
  Fin.castLE (by omega)

/-- The bank of `RelGLW`. -/
abbrev gbank (MC : MembershipCode O) : Fin 171 → Fin (MC.r + 232) :=
  shiftBank MC.r 52 (by norm_num)

/-- **`C.memCoset O imgs`**: the relative map `relGL C.rep imgs` (`RelGLW`); if it is defined, its
membership in `⟨C.gens⟩` (`MatMemW`, one call of the membership code), else `0`. -/
def program (MC : MembershipCode O) : Code .standard (MC.r + 232) := ram[
  one ← #1; zero ← #0; t ← pc + one; t ← t + one; gPB ← *t; gPY ← pim; gBeta ← beta;
  gHalf ← half; gFrontier ← frontier; ⟪RelGLW.program.rename (gbank MC)⟫;
  frontier ← gFrontier;
  if gFlag = one then [ t ← pc + one; t ← t + one; t ← t + one; mPl ← *t; mPg ← gRes;
    mBeta ← beta; mHalf ← half; mFrontier ← frontier; ⟪(MatMemW.program MC).rename (mbank MC)⟫;
    flag ← mFlag; frontier ← mFrontier ]
  else [ flag ← zero ] ]

/-- The instruction bound, for vectors of length `n'`, rank `d`, entries of at most `b` bits, `G`
generators and generator entries of at most `L` digits. -/
def time (MC : MembershipCode O) (n' d b G L : ℕ) : ℕ :=
  RelGLW.time n' d b + MatMemW.time MC G d (max L (relK n' d b)) + 30

/-- The cells allocated. -/
def alloc (MC : MembershipCode O) (n' d b G : ℕ) : ℕ :=
  RelGLW.alloc n' d b + MatMemW.alloc MC G d

/-- Registers outside the bank of `RelGLW` (offset `52`, `171` registers). -/
theorem gbank_ne (MC : MembershipCode O) {c : ℕ} (hc : MC.r + c < MC.r + 232) (hc' : 223 ≤ c)
    (j : Fin 171) : gbank MC j ≠ (⟨MC.r + c, hc⟩ : Fin (MC.r + 232)) :=
  shiftBank_ne_of_le _ _ _ j hc (Or.inr (by omega))

/-- Registers outside the bank of `MatMemW` (the low `MC.r + 52` registers). -/
theorem mbank_ne (MC : MembershipCode O) {c : ℕ} (hc : MC.r + c < MC.r + 232) (hc' : 52 ≤ c)
    (j : Fin (MC.r + 52)) : mbank MC j ≠ (⟨MC.r + c, hc⟩ : Fin (MC.r + 232)) := by
  intro hij
  have := congrArg Fin.val hij
  simp only [Fin.val_castLE] at this
  have := j.2
  omega

/-- The digits of an entry bounded by `relSolBound` are at most `relK`. -/
theorem digitLen_le_relK {w : ℕ} (hw : 2 ≤ w) {z : ℤ} {m d b : ℕ}
    (hz : z.natAbs ≤ relSolBound m d b) : digitLen w z.natAbs ≤ relK m d b :=
  (digitLen_le_log hw _).trans (Nat.succ_le_succ (Nat.log_mono_right hz))

/-- **Membership in a compact coset on the word RAM** (refines `CosetF.memCoset`). For `w ≥ 2`, a
coset `C` at `pc` (`CosetAt`) and images `imgs` of its basis at `pim` (`VecListAt`), below the
frontier `f`, the radix in `beta`, `w / 2` in `half`, numerators and denominators of the entries of
`C.rep` and `imgs` at most `2 ^ b`, generator entries of at most `L₀` digits, and
`f + alloc MC n' C.d b |C.gens|` fitting a word, the program sets `flag` to `1` if
`C.memCoset O imgs` and to `0` otherwise, within `time MC n' C.d b |C.gens| L₀` instructions: the
relative map `relGL C.rep imgs` (`RelGLW`) and, if it is defined, one membership test (`MatMemW`).
Memory below `f` and the registers `beta`, `half`, `pc`, `pim` are unchanged. -/
theorem exec (MC : MembershipCode O) {w : ℕ} (hw : 2 ≤ w) (x : Data (MC.r + 232)) {n n' : ℕ}
    {C : CosetF n n'} {imgs : Fin C.d → Vec n'} {f b L₀ : ℕ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hC : CosetAt w x.mem (x.regs pc) C f) (hI : VecListAt w x.mem (x.regs pim) imgs f)
    (hrb : ∀ k l, (C.rep k l).num.natAbs ≤ 2 ^ b ∧ (C.rep k l).den ≤ 2 ^ b)
    (hib : ∀ k l, (imgs k l).num.natAbs ≤ 2 ^ b ∧ (imgs k l).den ≤ 2 ^ b)
    (hL : ∀ g ∈ C.gens, ∀ i j, digitLen w (g.1 i j).natAbs ≤ L₀)
    (hfit : Fits w (f + alloc MC n' C.d b C.gens.length)) :
    ∃ y, ExecWithin w (program MC) x y (time MC n' C.d b C.gens.length L₀) ∧
      y.regs flag = (if C.memCoset O imgs then 1 else 0) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc MC n' C.d b C.gens.length ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs beta = radix w ∧ y.regs half = w / 2 ∧
      y.regs pc = x.regs pc ∧ y.regs pim = x.regs pim := by
  obtain ⟨pC, hpC⟩ : ∃ p, x.regs pc = p := ⟨_, rfl⟩
  rw [hpC] at hC
  obtain ⟨hp4, hd, -, hrep, hgens⟩ := hC
  have hal : alloc MC n' C.d b C.gens.length =
      RelGLW.alloc n' C.d b + MatMemW.alloc MC C.gens.length C.d := rfl
  have h1 : Fits w 1 := fits_one (by omega)
  have hpc1 : Fits w (pC + 1) := hfit.of_le (by omega)
  have hpc2 : Fits w (pC + 1 + 1) := hfit.of_le (by omega)
  have hpc3 : Fits w (pC + 1 + 1 + 1) := hfit.of_le (by omega)
  unfold program
  wram_exec [hpC]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have g₁ : ∀ c (hc : MC.r + c < MC.r + 232), 223 ≤ c → c ≠ 229 → c ≠ 230 → c ≠ 231 →
      x₁.regs ⟨MC.r + c, hc⟩ = x.regs ⟨MC.r + c, hc⟩ := by
    intro c hc h₀ h₁ h₂ h₃
    have n₁ : (⟨MC.r + c, hc⟩ : Fin (MC.r + 232)) ≠ gPB := Fin.ne_of_val_ne (by simp; omega)
    have n₂ : (⟨MC.r + c, hc⟩ : Fin (MC.r + 232)) ≠ gPY := Fin.ne_of_val_ne (by simp; omega)
    have n₃ : (⟨MC.r + c, hc⟩ : Fin (MC.r + 232)) ≠ gBeta := Fin.ne_of_val_ne (by simp; omega)
    have n₄ : (⟨MC.r + c, hc⟩ : Fin (MC.r + 232)) ≠ gHalf := Fin.ne_of_val_ne (by simp; omega)
    have n₅ : (⟨MC.r + c, hc⟩ : Fin (MC.r + 232)) ≠ gFrontier :=
      Fin.ne_of_val_ne (by simp; omega)
    have n₆ : (⟨MC.r + c, hc⟩ : Fin (MC.r + 232)) ≠ one := Fin.ne_of_val_ne (by simp; omega)
    have n₇ : (⟨MC.r + c, hc⟩ : Fin (MC.r + 232)) ≠ zero := Fin.ne_of_val_ne (by simp; omega)
    have n₈ : (⟨MC.r + c, hc⟩ : Fin (MC.r + 232)) ≠ t := Fin.ne_of_val_ne (by simp; omega)
    subst hx₁; wram_simp
  wram_call (RelGLW.exec hw (x₁.comap (gbank MC)) (B := C.rep) (Y := imgs) (f := f) (b := b)
      (by show x₁.regs gBeta = radix w; subst hx₁; wram_simp [hbeta])
      (by show x₁.regs gHalf = w / 2; subst hx₁; wram_simp [hhalf])
      (by show x₁.regs gFrontier = f; subst hx₁; wram_simp [hf])
      (by show VecListAt w x₁.mem (x₁.regs gPB) C.rep f
          rw [em₁, show x₁.regs gPB = x.mem (pC + 1 + 1) by subst hx₁; wram_simp]; exact hrep)
      (by show VecListAt w x₁.mem (x₁.regs gPY) imgs f
          rw [em₁, show x₁.regs gPY = x.regs pim by subst hx₁; wram_simp]; exact hI)
      hrb hib (hfit.of_le (by omega)))
    renamed (shiftBank_injective _ _ _) with y₁ ⟨⟨hfl₁, hres₁, hlo₁, hhi₁, hmem₁, -, -, -, -⟩,
      hout₁⟩
  obtain ⟨F₁, hF₁⟩ : ∃ F', y₁.regs gFrontier = F' := ⟨_, rfl⟩
  have hfl₁' : y₁.regs gFlag = (if (relGL C.rep imgs).isSome then 1 else 0) := hfl₁
  have hres₁' : ∀ g, relGL C.rep imgs = some g → IntMatTableAt w y₁.mem (y₁.regs gRes) g.1 F₁ :=
    fun g hg => hF₁ ▸ hres₁ g hg
  have hlo₁' : f ≤ F₁ := hF₁ ▸ hlo₁
  have hhi₁' : F₁ ≤ f + RelGLW.alloc n' C.d b := hF₁ ▸ hhi₁
  have k₁ : ∀ c (hc : MC.r + c < MC.r + 232), 223 ≤ c → c ≠ 229 → c ≠ 230 → c ≠ 231 →
      y₁.regs ⟨MC.r + c, hc⟩ = x.regs ⟨MC.r + c, hc⟩ := fun c hc h₀ h₁ h₂ h₃ => by
    rw [hout₁ _ fun j => gbank_ne MC hc h₀ j, g₁ c hc h₀ h₁ h₂ h₃]
  have y₁one : y₁.regs one = 1 := by
    rw [hout₁ _ fun j => gbank_ne MC _ (by norm_num) j]; subst hx₁; wram_simp
  have y₁zero : y₁.regs zero = 0 := by
    rw [hout₁ _ fun j => gbank_ne MC _ (by norm_num) j]; subst hx₁; wram_simp
  have y₁pc : y₁.regs pc = pC := by
    rw [k₁ 223 _ (by norm_num) (by norm_num) (by norm_num) (by norm_num), hpC]
  have hm₁ : ∀ a < f, y₁.mem a = x.mem a := fun a ha => by rw [hmem₁ a ha, em₁]
  have hrd₃ : y₁.mem (pC + 1 + 1 + 1) = x.mem (pC + 1 + 1 + 1) := hm₁ _ (by omega)
  wram_exec [hF₁, hfl₁', y₁one, y₁zero, y₁pc, hrd₃]
  · -- the relative map is defined: one membership test
    have hsome : (relGL C.rep imgs).isSome := by
      by_contra hn
      rw [ite_eq_right hn] at hc
      omega
    obtain ⟨g, hg⟩ := Option.isSome_iff_exists.1 hsome
    refine WP.name fun x₂ hx₂ => ?_
    have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
    have hgL : ∀ i j, digitLen w (g.1 i j).natAbs ≤ max L₀ (relK n' C.d b) := fun i j =>
      (digitLen_le_relK hw (natAbs_relGL_le hrb hib hg i j)).trans (le_max_right _ _)
    have hL' : ∀ h ∈ C.gens, ∀ i j, digitLen w (h.1 i j).natAbs ≤ max L₀ (relK n' C.d b) :=
      fun h hh i j => (hL h hh i j).trans (le_max_left _ _)
    have hgensF : GLListAt w x₂.mem (x.mem (pC + 1 + 1 + 1)) C.gens F₁ :=
      (hgens.mono_mem fun a ha => by rw [em₂, hm₁ a ha]).mono hlo₁'
    have x₂beta : x₂.regs mBeta = radix w := by
      subst hx₂; wram_simp
      rw [k₁ 225 _ (by norm_num) (by norm_num) (by norm_num) (by norm_num), hbeta]
    have x₂half : x₂.regs mHalf = w / 2 := by
      subst hx₂; wram_simp
      rw [k₁ 226 _ (by norm_num) (by norm_num) (by norm_num) (by norm_num), hhalf]
    have x₂fr : x₂.regs mFrontier = F₁ := by subst hx₂; wram_simp [hF₁]
    have x₂pl : x₂.regs mPl = x.mem (pC + 1 + 1 + 1) := by subst hx₂; wram_simp
    have x₂pg : x₂.regs mPg = y₁.regs gRes := by subst hx₂; wram_simp
    obtain ⟨y₂, hy₂, hfl₂, hlo₂, hhi₂, hmem₂, -, -, -, -, hout₂⟩ :=
      MatMemW.exec_rename MC (mbank MC) (Fin.castLE_injective _) hw x₂ (S := C.gens) (g := g)
        (f := F₁) (L := max L₀ (relK n' C.d b))
        (by show x₂.regs mBeta = radix w; exact x₂beta)
        (by show x₂.regs mHalf = w / 2; exact x₂half)
        (by show x₂.regs mFrontier = F₁; exact x₂fr)
        (by show GLListAt w x₂.mem (x₂.regs mPl) C.gens F₁; rw [x₂pl]; exact hgensF)
        (by show IntMatTableAt w x₂.mem (x₂.regs mPg) g.1 F₁
            rw [x₂pg, em₂]; exact hres₁' g hg)
        hL' hgL (hfit.of_le (by omega))
    refine WP.of_execWithin hy₂ ?_
    have k₂ : ∀ c (hc : MC.r + c < MC.r + 232), 52 ≤ c →
        y₂.regs ⟨MC.r + c, hc⟩ = x₂.regs ⟨MC.r + c, hc⟩ :=
      fun c hc hc' => hout₂ _ fun j => mbank_ne MC hc hc' j
    have hmemC : C.memCoset O imgs = (matMem O C.gens g).isSome := by
      unfold CosetF.memCoset
      rw [hg]
    obtain ⟨F₂, hF₂⟩ : ∃ F', y₂.regs mFrontier = F' := ⟨_, rfl⟩
    have hlo₂' : F₁ ≤ F₂ := hF₂ ▸ hlo₂
    have hhi₂' : F₂ ≤ F₁ + MatMemW.alloc MC C.gens.length C.d := hF₂ ▸ hhi₂
    have hfl₂' : match matMem O C.gens g with
        | none => y₂.regs mFlag = 0
        | some P => y₂.regs mFlag = 1 ∧ SLPAt y₂.mem (y₂.regs (mbank MC MatMemW.res)) P
            (y₂.regs (mbank MC MatMemW.frontier)) := hfl₂
    wram_exec [hF₂]
    refine ⟨by unfold time; omega, ?_, by wram_simp; omega, by wram_simp; rw [hal]; omega,
      fun a ha => ?_, ?_, ?_, ?_, ?_⟩
    · wram_simp
      rw [hmemC]
      cases hmm : matMem O C.gens g with
      | none =>
        rw [hmm] at hfl₂'
        exact hfl₂'
      | some P =>
        rw [hmm] at hfl₂'
        exact hfl₂'.1
    · wram_simp
      rw [hmem₂ a (by omega), em₂, hm₁ a ha]
    · wram_simp
      rw [k₂ 225 _ (by norm_num)]; subst hx₂; wram_simp
      rw [k₁ 225 _ (by norm_num) (by norm_num) (by norm_num) (by norm_num), hbeta]
    · wram_simp
      rw [k₂ 226 _ (by norm_num)]; subst hx₂; wram_simp
      rw [k₁ 226 _ (by norm_num) (by norm_num) (by norm_num) (by norm_num), hhalf]
    · wram_simp
      rw [k₂ 223 _ (by norm_num)]; subst hx₂; wram_simp [y₁pc, hpC]
    · wram_simp
      rw [k₂ 224 _ (by norm_num)]; subst hx₂; wram_simp
      rw [k₁ 224 _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  · -- no relative map: not a member
    have hnone : relGL C.rep imgs = none := by
      by_contra hn
      rw [ite_eq_left (Option.ne_none_iff_isSome.1 hn)] at hc
      exact hc rfl
    have hmemC : C.memCoset O imgs = false := by
      unfold CosetF.memCoset
      rw [hnone]
    refine ⟨by unfold time; omega, by wram_simp [hmemC]; rfl, by wram_simp; omega,
      by wram_simp; rw [hal]; omega, fun a ha => by wram_simp [hm₁ a ha], ?_, ?_, ?_, ?_⟩
    · wram_simp; rw [k₁ 225 _ (by norm_num) (by norm_num) (by norm_num) (by norm_num), hbeta]
    · wram_simp; rw [k₁ 226 _ (by norm_num) (by norm_num) (by norm_num) (by norm_num), hhalf]
    · wram_simp; exact y₁pc.trans hpC.symm
    · wram_simp; rw [k₁ 224 _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)]

/-- **`CosetF.memCoset` on renamed registers.** -/
theorem exec_rename (MC : MembershipCode O) {r' w : ℕ} (gr : Fin (MC.r + 232) → Fin r')
    (hgr : gr.Injective) (hw : 2 ≤ w) (x : Data r') {n n' : ℕ} {C : CosetF n n'}
    {imgs : Fin C.d → Vec n'} {f b L₀ : ℕ}
    (hbeta : x.regs (gr beta) = radix w) (hhalf : x.regs (gr half) = w / 2)
    (hf : x.regs (gr frontier) = f) (hC : CosetAt w x.mem (x.regs (gr pc)) C f)
    (hI : VecListAt w x.mem (x.regs (gr pim)) imgs f)
    (hrb : ∀ k l, (C.rep k l).num.natAbs ≤ 2 ^ b ∧ (C.rep k l).den ≤ 2 ^ b)
    (hib : ∀ k l, (imgs k l).num.natAbs ≤ 2 ^ b ∧ (imgs k l).den ≤ 2 ^ b)
    (hL : ∀ g ∈ C.gens, ∀ i j, digitLen w (g.1 i j).natAbs ≤ L₀)
    (hfit : Fits w (f + alloc MC n' C.d b C.gens.length)) :
    ∃ y, ExecWithin w ((program MC).rename gr) x y (time MC n' C.d b C.gens.length L₀) ∧
      y.regs (gr flag) = (if C.memCoset O imgs then 1 else 0) ∧
      f ≤ y.regs (gr frontier) ∧ y.regs (gr frontier) ≤ f + alloc MC n' C.d b C.gens.length ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs (gr beta) = radix w ∧ y.regs (gr half) = w / 2 ∧
      y.regs (gr pc) = x.regs (gr pc) ∧ y.regs (gr pim) = x.regs (gr pim) ∧
      ∀ j, (∀ k, gr k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩, hframe⟩ :=
    ExecWithin.rename_post hgr (exec MC hw (x.comap gr) hbeta hhalf hf hC hI hrb hib hL hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, hframe⟩

end MemCosetW

end SingleExponentialLIP.WordRAM

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword Cslib.LinearAlgebra

/-! ### Level F: block-diagonal matrices as embedded blocks -/

namespace CosetOps

/-- The `D × D` integer matrix with `g` in the diagonal block starting at `lo` and the identity
elsewhere, in the rotated form computed on the word RAM: the indices `(i + (D - lo)) % D` of the
block are those below `k`. -/
def embedMat (lo D : ℕ) {k : ℕ} (g : Matrix (Fin k) (Fin k) ℤ) : Matrix (Fin D) (Fin D) ℤ :=
  Matrix.of fun i j =>
    if h : (i.val + (D - lo)) % D < k ∧ (j.val + (D - lo)) % D < k then
      g ⟨(i.val + (D - lo)) % D, h.1⟩ ⟨(j.val + (D - lo)) % D, h.2⟩
    else if i = j then 1 else 0

/-- Rotation by `0`: `(i + D) % D = i` for `i < D`. -/
theorem rot_zero {D i : ℕ} (hi : i < D) : (i + (D - 0)) % D = i := by
  rw [Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt hi]

/-- Rotation by `a` of an index of the first block of `Fin (a + c)`: it lands at or above `c`. -/
theorem rot_left {a c i : ℕ} (hi : i < a) : (i + (a + c - a)) % (a + c) = i + c := by
  rw [show a + c - a = c by omega, Nat.mod_eq_of_lt (by omega)]

/-- Rotation by `a` of an index `a + i` of the second block of `Fin (a + c)`: it lands at `i`. -/
theorem rot_right {a c i : ℕ} (hi : i < c) : (a + i + (a + c - a)) % (a + c) = i := by
  rw [show a + i + (a + c - a) = i + (a + c) by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt (by omega)]

/-- `diag(g, 1)` is `g` embedded at `0`. -/
theorem blockMat_one_right {a c : ℕ} (g : Matrix (Fin a) (Fin a) ℤ) :
    Algorithm.blockMat g 1 = embedMat 0 (a + c) g := by
  ext i j
  induction i using Fin.addCases with
  | left i =>
    induction j using Fin.addCases with
    | left j =>
      rw [Algorithm.blockMat_castAdd_castAdd]
      simp only [embedMat, Matrix.of_apply, Fin.val_castAdd]
      rw [dite_eq_left ⟨by rw [rot_zero (by omega)]; exact i.2, by rw [rot_zero (by omega)]; exact j.2⟩]
      congr 1 <;> exact Fin.ext (rot_zero (by omega)).symm
    | right j =>
      rw [Algorithm.blockMat_castAdd_natAdd]
      simp only [embedMat, Matrix.of_apply, Fin.val_castAdd, Fin.val_natAdd]
      rw [dite_eq_right (by rw [rot_zero (by omega), rot_zero (by omega)]; omega)]
      rw [ite_eq_right (by intro h; have := congrArg Fin.val h; simp at this; omega)]
  | right i =>
    induction j using Fin.addCases with
    | left j =>
      rw [Algorithm.blockMat_natAdd_castAdd]
      simp only [embedMat, Matrix.of_apply, Fin.val_castAdd, Fin.val_natAdd]
      rw [dite_eq_right (by rw [rot_zero (by omega), rot_zero (by omega)]; omega)]
      rw [ite_eq_right (by intro h; have := congrArg Fin.val h; simp at this; omega)]
    | right j =>
      rw [Algorithm.blockMat_natAdd_natAdd]
      simp only [embedMat, Matrix.of_apply, Fin.val_natAdd]
      rw [dite_eq_right (by rw [rot_zero (by omega)]; omega), Matrix.one_apply]
      by_cases hij : i = j
      · subst hij; simp
      · rw [ite_eq_right hij, ite_eq_right]
        intro h
        exact hij (Fin.ext (by have := congrArg Fin.val h; simp at this; omega))

/-- `diag(1, g)` is `g` embedded at `a`. -/
theorem blockMat_one_left {a c : ℕ} (g : Matrix (Fin c) (Fin c) ℤ) :
    Algorithm.blockMat 1 g = embedMat a (a + c) g := by
  ext i j
  induction i using Fin.addCases with
  | left i =>
    induction j using Fin.addCases with
    | left j =>
      rw [Algorithm.blockMat_castAdd_castAdd]
      simp only [embedMat, Matrix.of_apply, Fin.val_castAdd]
      rw [dite_eq_right (by rw [rot_left i.2]; omega), Matrix.one_apply]
      by_cases hij : i = j
      · subst hij; simp
      · rw [ite_eq_right hij, ite_eq_right]
        intro h
        exact hij (Fin.ext (by have := congrArg Fin.val h; simp at this; omega))
    | right j =>
      rw [Algorithm.blockMat_castAdd_natAdd]
      simp only [embedMat, Matrix.of_apply, Fin.val_castAdd, Fin.val_natAdd]
      rw [dite_eq_right (by rw [rot_left i.2]; omega)]
      rw [ite_eq_right (by intro h; have := congrArg Fin.val h; simp at this; omega)]
  | right i =>
    induction j using Fin.addCases with
    | left j =>
      rw [Algorithm.blockMat_natAdd_castAdd]
      simp only [embedMat, Matrix.of_apply, Fin.val_castAdd, Fin.val_natAdd]
      rw [dite_eq_right (by rw [rot_left j.2]; omega)]
      rw [ite_eq_right (by intro h; have := congrArg Fin.val h; simp at this; omega)]
    | right j =>
      rw [Algorithm.blockMat_natAdd_natAdd]
      simp only [embedMat, Matrix.of_apply, Fin.val_natAdd]
      rw [dite_eq_left ⟨by rw [rot_right i.2]; exact i.2, by rw [rot_right j.2]; exact j.2⟩]
      congr 1 <;> exact Fin.ext (rot_right (by omega)).symm

/-- The integer `0` in the two cells `[0, 0]` (sign, empty block). -/
theorem intAt_zero_cells {w : ℕ} {m : ℕ → ℕ} {p F : ℕ} (h₀ : m p = 0) (h₁ : m (p + 1) = 0)
    (hF : p + 2 ≤ F) : IntAt w m p 0 F := by
  refine ⟨by rw [h₀]; rfl, ?_⟩
  rw [Int.natAbs_zero]
  exact ⟨holds_zero h₁, by unfold blockEnd; rw [digitLen_zero]; omega⟩

/-- The integer `1` in the three cells `[0, 1, 1]` (sign, block `[1, 1]`). -/
theorem intAt_one_cells {w : ℕ} (hw : 2 ≤ w) {m : ℕ → ℕ} {p F : ℕ} (h₀ : m p = 0)
    (h₁ : m (p + 1) = 1) (h₂ : m (p + 2) = 1) (hF : p + 3 ≤ F) : IntAt w m p 1 F := by
  refine ⟨by rw [h₀]; rfl, ?_⟩
  rw [Int.natAbs_one]
  exact ⟨NatAddBit.holds_one hw h₁ (by rw [show p + 1 + 1 = p + 2 by omega]; exact h₂),
    by unfold blockEnd; rw [NatAddBit.digitLen_one hw]; omega⟩

end CosetOps

/-! ### One embedded block -/

namespace BlockW

/-- The address of the table of the block `g` (`IntMatTableAt`; preserved). -/
abbrev pg : Fin 22 := 0
/-- The frontier. -/
abbrev frontier : Fin 22 := 1
/-- The result: the address of the table, the initial frontier. -/
abbrev res : Fin 22 := 2
/-- The dimension `D` of the table (preserved). -/
abbrev dd : Fin 22 := 3
/-- The offset `lo` of the block (preserved). -/
abbrev rlo : Fin 22 := 4
/-- The dimension `k` of the block (preserved). -/
abbrev rdg : Fin 22 := 5
/-- The address of the shared integer `0` (preserved). -/
abbrev rz0 : Fin 22 := 6
/-- The address of the shared integer `1` (preserved). -/
abbrev rz1 : Fin 22 := 7
/-- Constant one. -/
abbrev one : Fin 22 := 8
/-- The entry counter. -/
abbrev e : Fin 22 := 9
/-- `D²`. -/
abbrev cnt : Fin 22 := 10
/-- `f + 2`: the first entry pointer of the table. -/
abbrev tb : Fin 22 := 11
/-- `pg + 2`: the first entry pointer of the block. -/
abbrev gb : Fin 22 := 12
/-- The row `i = e / D`. -/
abbrev i : Fin 22 := 13
/-- The column `j = e % D`. -/
abbrev j : Fin 22 := 14
/-- The cell of the entry. -/
abbrev a : Fin 22 := 15
/-- The rotated row `(i + (D - lo)) % D`. -/
abbrev u : Fin 22 := 16
/-- The rotated column `(j + (D - lo)) % D`. -/
abbrev v : Fin 22 := 17
/-- Scratch. -/
abbrev t : Fin 22 := 18
/-- `D - lo`. -/
abbrev sub : Fin 22 := 19
/-- Constant two. -/
abbrev two : Fin 22 := 20

/-- An entry outside the block: `1` on the diagonal, `0` elsewhere. -/
def off : Code .standard 22 := ram[ if i = j then [ t ← rz1 ] else [ t ← rz0 ] ]

/-- The pointer of a block entry `(u, v)`. -/
def inb : Code .standard 22 := ram[ t ← u * rdg; t ← t + v; t ← gb + t; t ← *t ]

/-- The pointer of the entry: inside the block, the pointer of the block entry `(u, v)`. -/
def sel : Code .standard 22 := ram[
  if u < rdg then [ if v < rdg then [ ⟪inb⟫ ] else [ ⟪off⟫ ] ] else [ ⟪off⟫ ] ]

/-- The entry of index `e`. -/
def body : Code .standard 22 := ram[
  i ← e / dd; j ← e % dd; a ← tb + e; u ← i + sub; u ← u % dd; v ← j + sub; v ← v % dd;
  ⟪sel⟫; *a ← t; e ← e + one ]

/-- All entries. -/
def loop : Code .standard 22 := .loop (.lt e cnt) body

/-- **One embedded block**: the header `D, D` and the `D²` entry pointers at the frontier. -/
def program : Code .standard 22 := ram[
  one ← #1; two ← #2; res ← frontier; *res ← dd; a ← res + one; *a ← dd; cnt ← dd * dd;
  tb ← res + two; gb ← pg + two; sub ← dd - rlo; frontier ← tb + cnt; e ← #0; ⟪loop⟫ ]

/-- The instruction bound. -/
def time (D : ℕ) : ℕ := D * D * 22 + 20

/-- The cells allocated: the table. -/
def alloc (D : ℕ) : ℕ := 2 + D * D

/-- The pointer written for the entry `e`. -/
def ptrv (mem₀ : ℕ → ℕ) (gB D lo k z0 z1 e : ℕ) : ℕ :=
  if (e / D + (D - lo)) % D < k then
    (if (e % D + (D - lo)) % D < k then
      mem₀ (gB + ((e / D + (D - lo)) % D * k + (e % D + (D - lo)) % D))
     else if e / D = e % D then z1 else z0)
  else if e / D = e % D then z1 else z0

/-- **A block entry.** -/
theorem inb_exec {w : ℕ} (y : Data 22) {U V k GB : ℕ} (hu : y.regs u = U) (hv : y.regs v = V)
    (hk : y.regs rdg = k) (hgb : y.regs gb = GB) (hU : U < k) (hV : V < k)
    (hfit : Fits w (GB + k * k)) :
    ∃ z, ExecWithin w inb y z 4 ∧ z.regs t = y.mem (GB + (U * k + V)) ∧ z.mem = y.mem ∧
      ∀ r, r ≠ t → z.regs r = y.regs r := by
  have hrow : U * k + V < k * k := rowMajor_lt hU hV
  have hf₁ : Fits w (U * k) := hfit.of_le (by omega)
  have hf₂ : Fits w (U * k + V) := hfit.of_le (by omega)
  have hf₃ : Fits w (GB + (U * k + V)) := hfit.of_le (by omega)
  unfold inb
  wram_exec [hu, hv, hk, hgb]
  exact ⟨by wram_simp, by wram_simp, fun r hr => by wram_simp⟩

/-- **The selection of the pointer.** -/
theorem sel_exec {w : ℕ} (y : Data 22) {U V I J k GB z0 z1 : ℕ} (hu : y.regs u = U)
    (hv : y.regs v = V) (hi : y.regs i = I) (hj : y.regs j = J) (hk : y.regs rdg = k)
    (hgb : y.regs gb = GB) (hz0 : y.regs rz0 = z0) (hz1 : y.regs rz1 = z1)
    (hfit : Fits w (GB + k * k)) :
    ∃ z, ExecWithin w sel y z 8 ∧
      z.regs t = (if U < k then (if V < k then y.mem (GB + (U * k + V))
        else if I = J then z1 else z0) else if I = J then z1 else z0) ∧
      z.mem = y.mem ∧ ∀ r, r ≠ t → z.regs r = y.regs r := by
  unfold sel off
  wram_exec [hu, hv, hi, hj, hk, hgb, hz0, hz1]
  · rename_i hcu
    obtain ⟨z, hz, ht, hm, hr⟩ := inb_exec y hu hv hk hgb hcu hc hfit
    refine WP.of_execWithin hz ⟨by omega, by rw [ht, ite_eq_left hcu, ite_eq_left hc], hm, hr⟩
  · rename_i hcu hcv
    refine ⟨by wram_simp; rw [ite_eq_left hcu, ite_eq_right hcv, ite_eq_left hc], by wram_simp,
      fun r hr => by wram_simp⟩
  · rename_i hcu hcv
    refine ⟨by wram_simp; rw [ite_eq_left hcu, ite_eq_right hcv, ite_eq_right hc], by wram_simp,
      fun r hr => by wram_simp⟩
  · rename_i hcu
    refine ⟨by wram_simp; rw [ite_eq_right hcu, ite_eq_left hc], by wram_simp,
      fun r hr => by wram_simp⟩
  · rename_i hcu
    refine ⟨by wram_simp; rw [ite_eq_right hcu, ite_eq_right hc], by wram_simp,
      fun r hr => by wram_simp⟩

/-- The invariant after `n` entries. -/
def Inv (x : Data 22) (D lo k f z0 z1 : ℕ) (n : ℕ) (y : Data 22) : Prop :=
  y.regs pg = x.regs pg ∧ y.regs dd = D ∧ y.regs rlo = lo ∧ y.regs rdg = k ∧ y.regs rz0 = z0 ∧
    y.regs rz1 = z1 ∧ y.regs one = 1 ∧ y.regs cnt = D * D ∧ y.regs tb = f + 2 ∧
    y.regs gb = x.regs pg + 2 ∧ y.regs sub = D - lo ∧ y.regs res = f ∧
    y.regs frontier = f + 2 + D * D ∧ y.mem f = D ∧ y.mem (f + 1) = D ∧
    (∀ e' < n, y.mem (f + 2 + e') = ptrv x.mem (x.regs pg + 2) D lo k z0 z1 e') ∧
    (∀ c < f, y.mem c = x.mem c)

/-- **One entry.** -/
theorem body_step {w : ℕ} {x : Data 22} {k D lo f z0 z1 : ℕ}
    (hg : x.regs pg + 2 + k * k ≤ f) (hfit : Fits w (f + 2 + D * D)) (hfD : 2 * D ≤ f + 2 + D * D)
    (y : Data 22) (hy : Inv x D lo k f z0 z1 (y.regs e) y) (hlt : y.regs e < D * D) :
    ∃ z, ExecWithin w body y z 20 ∧ Inv x D lo k f z0 z1 (y.regs e + 1) z ∧
      z.regs e = y.regs e + 1 := by
  obtain ⟨n, hn⟩ : ∃ n, y.regs e = n := ⟨_, rfl⟩
  rw [hn] at hy hlt ⊢
  obtain ⟨g_pg, g_dd, g_lo, g_dg, g_z0, g_z1, g_one, g_cnt, g_tb, g_gb, g_sub, g_res, g_fr, hk0,
    hk1, hcells, hmem⟩ := hy
  have hDpos : 0 < D := by
    rcases Nat.eq_zero_or_pos D with h0 | h0
    · rw [h0] at hlt; omega
    · exact h0
  have hid : n / D < D := by rw [Nat.div_lt_iff_lt_mul hDpos]; exact hlt
  have hjd : n % D < D := Nat.mod_lt _ hDpos
  have hu : (n / D + (D - lo)) % D < D := Nat.mod_lt _ hDpos
  have hv : (n % D + (D - lo)) % D < D := Nat.mod_lt _ hDpos
  have hf₁ : Fits w (f + 2 + n) := hfit.of_le (by omega)
  have hf₂ : Fits w (n / D + (D - lo)) := hfit.of_le (by omega)
  have hf₃ : Fits w (n % D + (D - lo)) := hfit.of_le (by omega)
  have hf₄ : Fits w (n + 1) := hfit.of_le (by omega)
  have hf₅ : Fits w ((n / D + (D - lo)) % D) := hfit.of_le (by omega)
  have hf₆ : Fits w ((n % D + (D - lo)) % D) := hfit.of_le (by omega)
  have hf₇ : Fits w (n / D) := hfit.of_le (by omega)
  have hf₈ : Fits w (n % D) := hfit.of_le (by omega)
  unfold body
  wram_exec [hn, g_dd, g_tb, g_sub]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
  wram_call (sel_exec y₁ (U := (n / D + (D - lo)) % D) (V := (n % D + (D - lo)) % D)
    (I := n / D) (J := n % D) (k := k) (GB := x.regs pg + 2) (z0 := z0) (z1 := z1)
    (by subst hy₁; wram_simp) (by subst hy₁; wram_simp) (by subst hy₁; wram_simp)
    (by subst hy₁; wram_simp) (by subst hy₁; wram_simp [g_dg]) (by subst hy₁; wram_simp [g_gb])
    (by subst hy₁; wram_simp [g_z0]) (by subst hy₁; wram_simp [g_z1])
    (hfit.of_le (by omega))) with y₂ ⟨ht₂, hm₂, hr₂⟩
  have hval : y₂.regs t = ptrv x.mem (x.regs pg + 2) D lo k z0 z1 n := by
    rw [ht₂, em₁]
    unfold ptrv
    split_ifs with h₁ h₂ <;> try rfl
    have hrow := rowMajor_lt h₁ h₂
    exact hmem _ (by omega)
  have y₂a : y₂.regs a = f + 2 + n := by
    rw [hr₂ a (by decide)]; subst hy₁; wram_simp
  have y₂e : y₂.regs e = n := by rw [hr₂ e (by decide)]; subst hy₁; wram_simp [hn]
  have y₂one : y₂.regs one = 1 := by rw [hr₂ one (by decide)]; subst hy₁; wram_simp [g_one]
  have kreg : ∀ r : Fin 22, r ≠ t → r ≠ i → r ≠ j → r ≠ a → r ≠ u → r ≠ v →
      y₂.regs r = y.regs r := by
    intro r h₁ h₂ h₃ h₄ h₅ h₆
    rw [hr₂ r h₁]; subst hy₁; wram_simp
  have q₁ : y₂.regs pg = x.regs pg := by
    rw [kreg pg (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), g_pg]
  have q₂ : y₂.regs dd = D := by
    rw [kreg dd (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), g_dd]
  have q₃ : y₂.regs rlo = lo := by
    rw [kreg rlo (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), g_lo]
  have q₄ : y₂.regs rdg = k := by
    rw [kreg rdg (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), g_dg]
  have q₅ : y₂.regs rz0 = z0 := by
    rw [kreg rz0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), g_z0]
  have q₆ : y₂.regs rz1 = z1 := by
    rw [kreg rz1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), g_z1]
  have q₇ : y₂.regs cnt = D * D := by
    rw [kreg cnt (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), g_cnt]
  have q₈ : y₂.regs tb = f + 2 := by
    rw [kreg tb (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), g_tb]
  have q₉ : y₂.regs gb = x.regs pg + 2 := by
    rw [kreg gb (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), g_gb]
  have q₁₀ : y₂.regs sub = D - lo := by
    rw [kreg sub (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), g_sub]
  have q₁₁ : y₂.regs res = f := by
    rw [kreg res (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), g_res]
  have q₁₂ : y₂.regs frontier = f + 2 + D * D := by
    rw [kreg frontier (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      g_fr]
  wram_exec [y₂a, hval, y₂e, y₂one]
  refine ⟨⟨by wram_simp [q₁], by wram_simp [q₂], by wram_simp [q₃], by wram_simp [q₄],
    by wram_simp [q₅], by wram_simp [q₆], by wram_simp [y₂one], by wram_simp [q₇],
    by wram_simp [q₈], by wram_simp [q₉], by wram_simp [q₁₀], by wram_simp [q₁₁],
    by wram_simp [q₁₂], by wram_simp [hm₂, em₁, hk0], by wram_simp [hm₂, em₁, hk1],
    fun e' he' => ?_, fun c hc' => by wram_simp [hm₂, em₁, hmem c hc']⟩, by wram_simp⟩
  rcases Nat.lt_succ_iff_lt_or_eq.1 he' with he'' | he''
  · wram_simp [hm₂, em₁, hcells e' he'']
  · subst he''
    wram_simp

/-- The pointers of a table give the embedded block. -/
theorem intMatTableAt_embed {w : ℕ} {mem mem₀ : ℕ → ℕ} {k D lo f F z0 z1 : ℕ}
    {g : Matrix (Fin k) (Fin k) ℤ} {pG : ℕ} (hg : IntMatTableAt w mem₀ pG g f)
    (hgm : ∀ c < f, mem c = mem₀ c) (hfF : f ≤ F) (hz0 : IntAt w mem z0 0 F)
    (hz1 : IntAt w mem z1 1 F) (hsz : f + 2 + D * D ≤ F) (hk0 : mem f = D) (hk1 : mem (f + 1) = D)
    (hcells : ∀ e' < D * D, mem (f + 2 + e') = ptrv mem₀ (pG + 2) D lo k z0 z1 e') :
    IntMatTableAt w mem f (CosetOps.embedMat lo D g) F := by
  obtain ⟨hgsz, -, -, hgent⟩ := intMatTableAt_iff.1 hg
  refine intMatTableAt_iff.2 ⟨hsz, hk0, hk1, fun i' j' => ?_⟩
  have hidx := rowMajor_lt i'.2 j'.2
  obtain ⟨hdiv, hmod⟩ := ColTableW.rowcol_div_mod_cosets (D := D) (a := i') j'.2
  rw [hcells _ hidx, ptrv, hdiv, hmod]
  simp only [CosetOps.embedMat, Matrix.of_apply]
  by_cases h₁ : ((i' : ℕ) + (D - lo)) % D < k
  · by_cases h₂ : ((j' : ℕ) + (D - lo)) % D < k
    · rw [ite_eq_left h₁, ite_eq_left h₂, dite_eq_left ⟨h₁, h₂⟩]
      have hrow := rowMajor_lt h₁ h₂
      exact ((hgent ⟨_, h₁⟩ ⟨_, h₂⟩).mono_mem fun c hc => hgm c (by omega)).mono hfF
    · rw [ite_eq_left h₁, ite_eq_right h₂, dite_eq_right (fun h => h₂ h.2)]
      by_cases hij : i' = j'
      · subst hij; rw [ite_eq_left rfl, ite_eq_left rfl]; exact hz1
      · rw [ite_eq_right (fun h => hij (Fin.ext h)), ite_eq_right hij]; exact hz0
  · rw [ite_eq_right h₁, dite_eq_right (fun h => h₁ h.1)]
    by_cases hij : i' = j'
    · subst hij; rw [ite_eq_left rfl, ite_eq_left rfl]; exact hz1
    · rw [ite_eq_right (fun h => hij (Fin.ext h)), ite_eq_right hij]; exact hz0

/-- **One embedded block** (the table of `embedMat lo D g`). For the table of a `k × k` integer
matrix `g` at `pg` (`IntMatTableAt`), shared integers `0` and `1` at the addresses in `rz0`, `rz1`,
below the frontier `f`, with `D`, `lo`, `k` in `dd`, `rlo`, `rdg`, `lo + k ≤ D` and
`f + 2 + D²` fitting a word, the program writes the table of `embedMat lo D g` (`g` at offset `lo`,
the identity elsewhere; entries shared) at `f` and sets the frontier to `f + 2 + D²`, within
`time D` instructions. Memory below `f` and the input registers are unchanged. -/
theorem exec {w : ℕ} (x : Data 22) {k D lo f z0 z1 : ℕ} {g : Matrix (Fin k) (Fin k) ℤ}
    (hf : x.regs frontier = f) (hD : x.regs dd = D) (hlo : x.regs rlo = lo) (hk : x.regs rdg = k)
    (hz0r : x.regs rz0 = z0) (hz1r : x.regs rz1 = z1)
    (hg : IntMatTableAt w x.mem (x.regs pg) g f) (hz0 : IntAt w x.mem z0 0 f)
    (hz1 : IntAt w x.mem z1 1 f) (hfit : Fits w (f + alloc D)) :
    ∃ y, ExecWithin w program x y (time D) ∧ y.regs res = f ∧
      IntMatTableAt w y.mem f (CosetOps.embedMat lo D g) (y.regs frontier) ∧
      y.regs frontier = f + alloc D ∧ (∀ c < f, y.mem c = x.mem c) ∧ y.regs pg = x.regs pg ∧
      y.regs dd = D ∧ y.regs rlo = lo ∧ y.regs rdg = k ∧ y.regs rz0 = z0 ∧ y.regs rz1 = z1 := by
  obtain ⟨hgsz, -, -, -⟩ := intMatTableAt_iff.1 hg
  have hal : alloc D = 2 + D * D := rfl
  have h1 : Fits w 1 := hfit.of_le (by omega)
  have h2 : Fits w 2 := hfit.of_le (by omega)
  have hsq : 2 * D ≤ D * D + 1 := by nlinarith
  have hDD : D ≤ D * D ∨ D = 0 := by
    rcases Nat.eq_zero_or_pos D with h0 | h0
    · exact Or.inr h0
    · exact Or.inl (Nat.le_mul_of_pos_right _ h0)
  have hf1 : Fits w (f + 1) := hfit.of_le (by omega)
  have hf2 : Fits w (f + 2) := hfit.of_le (by omega)
  have hpg2 : Fits w (x.regs pg + 2) := hfit.of_le (by omega)
  have hDf : Fits w (D * D) := hfit.of_le (by omega)
  have hfD : Fits w (f + 2 + D * D) := hfit.of_le (by omega)
  have hDl : Fits w (D - lo) := hfit.of_le (by rcases hDD with h | h <;> omega)
  unfold program
  wram_exec [hf, hD, hlo]
  refine WP.name fun x₀ hx₀ => ?_
  have hx₀e : x₀.regs e = 0 := by subst hx₀; wram_simp
  have hx₀I : Inv x D lo k f z0 z1 (x₀.regs e) x₀ := by
    rw [hx₀e]
    refine ⟨by subst hx₀; wram_simp, by subst hx₀; wram_simp [hD], by subst hx₀; wram_simp [hlo],
      by subst hx₀; wram_simp [hk], by subst hx₀; wram_simp [hz0r], by subst hx₀; wram_simp [hz1r],
      by subst hx₀; wram_simp, by subst hx₀; wram_simp, by subst hx₀; wram_simp,
      by subst hx₀; wram_simp, by subst hx₀; wram_simp, by subst hx₀; wram_simp,
      by subst hx₀; wram_simp, by subst hx₀; wram_simp, by subst hx₀; wram_simp,
      fun e' he' => absurd he' (Nat.not_lt_zero _), fun c hc => by subst hx₀; wram_simp⟩
  have hfD' : 2 * D ≤ f + 2 + D * D := by omega
  obtain ⟨y, hrun, hI, -⟩ := ExecWithin.loop_count (index := e) (limit := cnt) (N := D * D)
    (body := body) (Inv x D lo k f z0 z1) (fun y hy => hy.2.2.2.2.2.2.2.1)
    (body_step (by omega) hfD hfD') (by omega) hx₀I
  rw [hx₀e, Nat.sub_zero] at hrun
  obtain ⟨y_pg, y_dd, y_lo, y_dg, y_z0, y_z1, -, -, -, -, -, y_res, y_fr, yk0, yk1, ycells,
    ymem⟩ := hI
  refine WP.of_execWithin hrun ⟨by unfold time; omega, y_res, ?_, by rw [y_fr, hal]; omega, ymem,
    y_pg, y_dd, y_lo, y_dg, y_z0, y_z1⟩
  rw [y_fr]
  exact intMatTableAt_embed hg ymem (by omega) ((hz0.mono_mem ymem).mono (by omega))
    ((hz1.mono_mem ymem).mono (by omega)) le_rfl yk0 yk1 ycells

/-- **One embedded block, on renamed registers.** -/
theorem exec_rename {r w : ℕ} (gr : Fin 22 → Fin r) (hgr : gr.Injective) (x : Data r)
    {k D lo f z0 z1 : ℕ} {g : Matrix (Fin k) (Fin k) ℤ}
    (hf : x.regs (gr frontier) = f) (hD : x.regs (gr dd) = D) (hlo : x.regs (gr rlo) = lo)
    (hk : x.regs (gr rdg) = k) (hz0r : x.regs (gr rz0) = z0) (hz1r : x.regs (gr rz1) = z1)
    (hg : IntMatTableAt w x.mem (x.regs (gr pg)) g f) (hz0 : IntAt w x.mem z0 0 f)
    (hz1 : IntAt w x.mem z1 1 f) (hfit : Fits w (f + alloc D)) :
    ∃ y, ExecWithin w (program.rename gr) x y (time D) ∧ y.regs (gr res) = f ∧
      IntMatTableAt w y.mem f (CosetOps.embedMat lo D g) (y.regs (gr frontier)) ∧
      y.regs (gr frontier) = f + alloc D ∧ (∀ c < f, y.mem c = x.mem c) ∧
      y.regs (gr pg) = x.regs (gr pg) ∧ y.regs (gr dd) = D ∧ y.regs (gr rlo) = lo ∧
      y.regs (gr rdg) = k ∧ y.regs (gr rz0) = z0 ∧ y.regs (gr rz1) = z1 ∧
      ∀ j, (∀ k, gr k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀⟩, hframe⟩ :=
    ExecWithin.rename_post hgr (exec (x.comap gr) hf hD hlo hk hz0r hz1r hg hz0 hz1 hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, hframe⟩

end BlockW


/-! ### Embedded blocks of a list of matrices -/

namespace BlocksW

/-- Bank register `BlockW.pg`. -/
abbrev bPg : Fin 33 := 0
/-- Bank register `BlockW.frontier`. -/
abbrev bFrontier : Fin 33 := 1
/-- Bank register `BlockW.dd`. -/
abbrev bDd : Fin 33 := 3
/-- Bank register `BlockW.rlo`. -/
abbrev bLo : Fin 33 := 4
/-- Bank register `BlockW.rdg`. -/
abbrev bDg : Fin 33 := 5
/-- Bank register `BlockW.rz0`. -/
abbrev bZ0 : Fin 33 := 6
/-- Bank register `BlockW.rz1`. -/
abbrev bZ1 : Fin 33 := 7
/-- The address of the list of matrices (`GLListAt`; preserved). -/
abbrev pl : Fin 33 := 22
/-- The frontier. -/
abbrev frontier : Fin 33 := 23
/-- The dimension `D` (preserved). -/
abbrev dd : Fin 33 := 24
/-- The offset `lo` (preserved). -/
abbrev rlo : Fin 33 := 25
/-- The dimension of the blocks (preserved). -/
abbrev rdg : Fin 33 := 26
/-- The shared integer `0` (preserved). -/
abbrev rz0 : Fin 33 := 27
/-- The shared integer `1` (preserved). -/
abbrev rz1 : Fin 33 := 28
/-- Constant one. -/
abbrev one : Fin 33 := 29
/-- The counter. -/
abbrev kk : Fin 33 := 30
/-- The number of matrices. -/
abbrev mm : Fin 33 := 31
/-- Scratch. -/
abbrev t : Fin 33 := 32

/-- The bank of `BlockW`. -/
abbrev bbank : Fin 22 → Fin 33 := natBank (by norm_num)

/-- Matrix `k`: its embedded block at the frontier (`BlockW`). -/
def body : Code .standard 33 := ram[
  t ← pl + one; t ← t + kk; t ← *t; bPg ← t; bFrontier ← frontier; bDd ← dd; bLo ← rlo;
  bDg ← rdg; bZ0 ← rz0; bZ1 ← rz1; ⟪BlockW.program.rename bbank⟫; frontier ← bFrontier;
  kk ← kk + one ]

/-- **The embedded blocks of a list of matrices**, one after the other at the frontier. -/
def program : Code .standard 33 := ram[
  one ← #1; mm ← *pl; kk ← #0; while kk < mm do [ ⟪body⟫ ] ]

/-- The instruction bound for `m` matrices and dimension `D`. -/
def time (m D : ℕ) : ℕ := m * (BlockW.time D + 14) + 5

/-- The invariant after `n` matrices. -/
def Inv (w : ℕ) (x : Data 33) {kd : ℕ} (S : List (GL (Fin kd) ℤ)) (D lo f z0 z1 : ℕ) (n : ℕ)
    (y : Data 33) : Prop :=
  y.regs pl = x.regs pl ∧ y.regs dd = D ∧ y.regs rlo = lo ∧ y.regs rdg = kd ∧
    y.regs rz0 = z0 ∧ y.regs rz1 = z1 ∧ y.regs one = 1 ∧ y.regs mm = S.length ∧
    y.regs frontier = f + n * BlockW.alloc D ∧
    (∀ k' (hk' : k' < S.length), k' < n →
      IntMatTableAt w y.mem (f + k' * BlockW.alloc D) (CosetOps.embedMat lo D (S[k']).1)
        (y.regs frontier)) ∧
    (∀ c < f, y.mem c = x.mem c)

/-- **One matrix.** -/
theorem body_step {w : ℕ} {x : Data 33} {kd D lo f z0 z1 : ℕ} {S : List (GL (Fin kd) ℤ)}
    (hS : GLListAt w x.mem (x.regs pl) S f) (hz0 : IntAt w x.mem z0 0 f)
    (hz1 : IntAt w x.mem z1 1 f) (hfit : Fits w (f + S.length * BlockW.alloc D)) (y : Data 33)
    (hy : Inv w x S D lo f z0 z1 (y.regs kk) y) (hlt : y.regs kk < S.length) :
    ∃ z, ExecWithin w body y z (BlockW.time D + 12) ∧ Inv w x S D lo f z0 z1 (y.regs kk + 1) z ∧
      z.regs kk = y.regs kk + 1 := by
  obtain ⟨n, hn⟩ : ∃ n, y.regs kk = n := ⟨_, rfl⟩
  rw [hn] at hy hlt ⊢
  obtain ⟨g_pl, g_dd, g_lo, g_dg, g_z0, g_z1, g_one, g_mm, g_fr, htab, hmem⟩ := hy
  obtain ⟨hSb, -, hSent⟩ := hS
  set A := BlockW.alloc D with hA
  have hnA : (n + 1) * A ≤ S.length * A := Nat.mul_le_mul_right _ hlt
  have hsA : (n + 1) * A = n * A + A := Nat.succ_mul _ _
  have hf₁ : Fits w (x.regs pl + 1) := hfit.of_le (by omega)
  have hf₂ : Fits w (x.regs pl + 1 + n) := hfit.of_le (by omega)
  have hf₃ : Fits w (n + 1) := hfit.of_le (by
    have : n ≤ n * A ∨ A = 0 := by
      rcases Nat.eq_zero_or_pos A with h0 | h0
      · exact Or.inr h0
      · exact Or.inl (Nat.le_mul_of_pos_right _ h0)
    have hA2 : 2 ≤ A := by rw [hA]; unfold BlockW.alloc; omega
    rcases this with h | h <;> omega)
  have hrd : y.mem (x.regs pl + 1 + n) = x.mem (x.regs pl + 1 + n) := hmem _ (by omega)
  unfold body
  wram_exec [g_pl, g_one, hn, hrd]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = y.mem := by subst hx₁; rfl
  have g₁ : ∀ r : Fin 33, 22 ≤ r.val → r ≠ t → x₁.regs r = y.regs r := by
    intro r hr ht
    have n₁ : r ≠ bPg := Fin.ne_of_val_ne (by simp; omega)
    have n₂ : r ≠ bFrontier := Fin.ne_of_val_ne (by simp; omega)
    have n₃ : r ≠ bDd := Fin.ne_of_val_ne (by simp; omega)
    have n₄ : r ≠ bLo := Fin.ne_of_val_ne (by simp; omega)
    have n₅ : r ≠ bDg := Fin.ne_of_val_ne (by simp; omega)
    have n₆ : r ≠ bZ0 := Fin.ne_of_val_ne (by simp; omega)
    have n₇ : r ≠ bZ1 := Fin.ne_of_val_ne (by simp; omega)
    subst hx₁; wram_simp
  have hgF : IntMatTableAt w x₁.mem (x.mem (x.regs pl + 1 + n)) (S[n]).1 (f + n * A) :=
    ((hSent n hlt).mono_mem fun c hc => by rw [em₁, hmem c hc]).mono (by omega)
  have hz0F : IntAt w x₁.mem z0 0 (f + n * A) :=
    (hz0.mono_mem fun c hc => by rw [em₁, hmem c hc]).mono (by omega)
  have hz1F : IntAt w x₁.mem z1 1 (f + n * A) :=
    (hz1.mono_mem fun c hc => by rw [em₁, hmem c hc]).mono (by omega)
  wram_call (BlockW.exec (x₁.comap bbank) (k := kd) (D := D) (lo := lo) (f := f + n * A)
      (z0 := z0) (z1 := z1) (g := (S[n]).1)
      (by show x₁.regs bFrontier = _; subst hx₁; wram_simp [g_fr])
      (by show x₁.regs bDd = D; subst hx₁; wram_simp [g_dd])
      (by show x₁.regs bLo = lo; subst hx₁; wram_simp [g_lo])
      (by show x₁.regs bDg = kd; subst hx₁; wram_simp [g_dg])
      (by show x₁.regs bZ0 = z0; subst hx₁; wram_simp [g_z0])
      (by show x₁.regs bZ1 = z1; subst hx₁; wram_simp [g_z1])
      (by show IntMatTableAt w x₁.mem (x₁.regs bPg) _ _
          rw [show x₁.regs bPg = x.mem (x.regs pl + 1 + n) by subst hx₁; wram_simp]; exact hgF)
      hz0F hz1F (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₁ ⟨⟨-, hT₁, hfr₁, hmem₁, -, -, -, -, -, -⟩, hout₁⟩
  have hfr₁' : y₁.regs bFrontier = f + n * A + A := hfr₁
  have k₁ : ∀ r : Fin 33, 22 ≤ r.val → r ≠ t → y₁.regs r = y.regs r :=
    fun r hr ht => by rw [hout₁ r (natBank_ne _ hr), g₁ r hr ht]
  have hm₁ : ∀ c < f + n * A, y₁.mem c = y.mem c := fun c hc => by rw [hmem₁ c hc, em₁]
  have y₁kk : y₁.regs kk = n := by rw [k₁ kk (by decide) (by decide), hn]
  have y₁one : y₁.regs one = 1 := by rw [k₁ one (by decide) (by decide), g_one]
  wram_exec [hfr₁', y₁kk, y₁one]
  refine ⟨⟨by wram_simp [k₁ pl (by decide) (by decide), g_pl],
    by wram_simp [k₁ dd (by decide) (by decide), g_dd],
    by wram_simp [k₁ rlo (by decide) (by decide), g_lo],
    by wram_simp [k₁ rdg (by decide) (by decide), g_dg],
    by wram_simp [k₁ rz0 (by decide) (by decide), g_z0],
    by wram_simp [k₁ rz1 (by decide) (by decide), g_z1],
    by wram_simp [y₁one], by wram_simp [k₁ mm (by decide) (by decide), g_mm],
    by wram_simp; rw [hsA]; omega, fun k' hk' hlt' => ?_,
    fun c hc => by wram_simp [hm₁ c (by omega), hmem c hc]⟩, by wram_simp⟩
  wram_simp
  rcases Nat.lt_succ_iff_lt_or_eq.1 hlt' with h' | h'
  · have hkA : k' * A + A ≤ n * A := by
      have := Nat.mul_le_mul_right A (show k' + 1 ≤ n by omega)
      rwa [Nat.succ_mul] at this
    have h₄ := htab k' hk' h'
    rw [g_fr] at h₄
    exact (h₄.mono_mem fun c hc => hm₁ c hc).mono (by omega)
  · subst h'
    exact hfr₁ ▸ hT₁

/-- **The embedded blocks of a list of matrices.** For a list `S` of `k × k` integer matrices at
`pl` (`GLListAt`) and shared integers `0`, `1` at the addresses in `rz0`, `rz1`, below the frontier
`f`, with `D`, `lo`, `k` in `dd`, `rlo`, `rdg` and `f + |S| (2 + D²)` fitting a word, the program
writes the tables of `embedMat lo D (S[i])` one after the other at `f` (table `i` at
`f + i (2 + D²)`) and sets the frontier to `f + |S| (2 + D²)`, within `time |S| D` instructions.
Memory below `f` and the input registers are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 33) {kd D lo f z0 z1 : ℕ}
    {S : List (GL (Fin kd) ℤ)} (hf : x.regs frontier = f) (hD : x.regs dd = D)
    (hlo : x.regs rlo = lo) (hk : x.regs rdg = kd) (hz0r : x.regs rz0 = z0)
    (hz1r : x.regs rz1 = z1) (hS : GLListAt w x.mem (x.regs pl) S f)
    (hz0 : IntAt w x.mem z0 0 f) (hz1 : IntAt w x.mem z1 1 f)
    (hfit : Fits w (f + S.length * BlockW.alloc D)) :
    ∃ y, ExecWithin w program x y (time S.length D) ∧
      (∀ k' (hk' : k' < S.length), IntMatTableAt w y.mem (f + k' * BlockW.alloc D)
        (CosetOps.embedMat lo D (S[k']).1) (y.regs frontier)) ∧
      y.regs frontier = f + S.length * BlockW.alloc D ∧ (∀ c < f, y.mem c = x.mem c) ∧
      y.regs pl = x.regs pl ∧ y.regs dd = D ∧ y.regs rlo = lo ∧ y.regs rdg = kd ∧
      y.regs rz0 = z0 ∧ y.regs rz1 = z1 := by
  have hSl : x.mem (x.regs pl) = S.length := hS.2.1
  have h1 : Fits w 1 := fits_one (by omega)
  unfold program
  wram_exec [hSl]
  refine WP.name fun x₀ hx₀ => ?_
  have hx₀k : x₀.regs kk = 0 := by subst hx₀; wram_simp
  have hx₀I : Inv w x S D lo f z0 z1 (x₀.regs kk) x₀ := by
    rw [hx₀k]
    refine ⟨by subst hx₀; wram_simp, by subst hx₀; wram_simp [hD], by subst hx₀; wram_simp [hlo],
      by subst hx₀; wram_simp [hk], by subst hx₀; wram_simp [hz0r], by subst hx₀; wram_simp [hz1r],
      by subst hx₀; wram_simp, by subst hx₀; wram_simp, by subst hx₀; wram_simp [hf]; omega,
      fun k' _ hk' => absurd hk' (Nat.not_lt_zero _), fun c hc => by subst hx₀; wram_simp⟩
  obtain ⟨y, hrun, hI, -⟩ := ExecWithin.loop_count (index := kk) (limit := mm) (N := S.length)
    (body := body) (Inv w x S D lo f z0 z1) (fun y hy => hy.2.2.2.2.2.2.2.1)
    (body_step hS hz0 hz1 hfit) (by omega) hx₀I
  rw [hx₀k, Nat.sub_zero] at hrun
  obtain ⟨y_pl, y_dd, y_lo, y_dg, y_z0, y_z1, -, -, y_fr, ytab, ymem⟩ := hI
  have hT : S.length * (BlockW.time D + 12 + 2) = S.length * (BlockW.time D + 14) := by ring
  refine WP.of_execWithin hrun ⟨by unfold time; omega, fun k' hk' => ytab k' hk' hk', y_fr, ymem,
    y_pl, y_dd, y_lo, y_dg, y_z0, y_z1⟩

/-- **The embedded blocks, on renamed registers.** -/
theorem exec_rename {r w : ℕ} (gr : Fin 33 → Fin r) (hgr : gr.Injective) (hw : 2 ≤ w)
    (x : Data r) {kd D lo f z0 z1 : ℕ} {S : List (GL (Fin kd) ℤ)}
    (hf : x.regs (gr frontier) = f) (hD : x.regs (gr dd) = D) (hlo : x.regs (gr rlo) = lo)
    (hk : x.regs (gr rdg) = kd) (hz0r : x.regs (gr rz0) = z0) (hz1r : x.regs (gr rz1) = z1)
    (hS : GLListAt w x.mem (x.regs (gr pl)) S f) (hz0 : IntAt w x.mem z0 0 f)
    (hz1 : IntAt w x.mem z1 1 f) (hfit : Fits w (f + S.length * BlockW.alloc D)) :
    ∃ y, ExecWithin w (program.rename gr) x y (time S.length D) ∧
      (∀ k' (hk' : k' < S.length), IntMatTableAt w y.mem (f + k' * BlockW.alloc D)
        (CosetOps.embedMat lo D (S[k']).1) (y.regs (gr frontier))) ∧
      y.regs (gr frontier) = f + S.length * BlockW.alloc D ∧ (∀ c < f, y.mem c = x.mem c) ∧
      y.regs (gr pl) = x.regs (gr pl) ∧ y.regs (gr dd) = D ∧ y.regs (gr rlo) = lo ∧
      y.regs (gr rdg) = kd ∧ y.regs (gr rz0) = z0 ∧ y.regs (gr rz1) = z1 ∧
      ∀ j, (∀ k, gr k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩, hframe⟩ :=
    ExecWithin.rename_post hgr (exec hw (x.comap gr) hf hD hlo hk hz0r hz1r hS hz0 hz1 hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, hframe⟩

end BlocksW

/-! ### Concatenation of two lists of vectors -/

namespace VecCatW

/-- Bank register `ArrayCopy.src`. -/
abbrev cSrc : Fin 17 := 0
/-- Bank register `ArrayCopy.dst`. -/
abbrev cDst : Fin 17 := 1
/-- Bank register `ArrayCopy.len`. -/
abbrev cLen : Fin 17 := 2
/-- The address of the first list (`VecListAt`; preserved). -/
abbrev p1 : Fin 17 := 7
/-- The address of the second list (`VecListAt`; preserved). -/
abbrev p2 : Fin 17 := 8
/-- The frontier. -/
abbrev frontier : Fin 17 := 9
/-- The result: the address of the concatenation, the initial frontier. -/
abbrev res : Fin 17 := 10
/-- Constant one. -/
abbrev one : Fin 17 := 11
/-- Constant two. -/
abbrev two : Fin 17 := 12
/-- The length of the first list. -/
abbrev d1 : Fin 17 := 13
/-- The length of the second list. -/
abbrev d2 : Fin 17 := 14
/-- The length of the vectors. -/
abbrev kk : Fin 17 := 15
/-- Scratch. -/
abbrev t : Fin 17 := 16

/-- The bank of `ArrayCopy`. -/
abbrev cbank : Fin 7 → Fin 17 := natBank (by norm_num)

/-- **Concatenation**: the header, then the two pointer arrays copied (`ArrayCopy`). -/
def program : Code .standard 17 := ram[
  one ← #1; two ← #2; d1 ← *p1; d2 ← *p2; t ← p1 + one; kk ← *t;
  res ← frontier; t ← d1 + d2; *res ← t; t ← res + one; *t ← kk;
  cSrc ← p1 + two; cDst ← res + two; cLen ← d1; ⟪ArrayCopy.program.rename cbank⟫;
  cSrc ← p2 + two; t ← res + two; cDst ← t + d1; cLen ← d2; ⟪ArrayCopy.program.rename cbank⟫;
  t ← res + two; t ← t + d1; frontier ← t + d2 ]

/-- The instruction bound. -/
def time (d₁ d₂ : ℕ) : ℕ := 7 * (d₁ + d₂) + 30

/-- The cells allocated. -/
def alloc (d₁ d₂ : ℕ) : ℕ := 2 + d₁ + d₂

/-- **The concatenation of two lists of vectors** (`Fin.append`). For lists `V₁`, `V₂` of `d₁`,
`d₂` vectors of length `k` at `p1`, `p2` (`VecListAt`) below the frontier `f`, with `f + 2 + d₁ + d₂`
fitting a word, the program writes the list `Fin.append V₁ V₂` (vectors shared) at `f`, leaves `f`
in `res` and sets the frontier to `f + 2 + d₁ + d₂`, within `time d₁ d₂` instructions. Memory below
`f` and `p1`, `p2` are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 17) {d₁ d₂ k f : ℕ} {V₁ : Fin d₁ → Fin k → ℚ}
    {V₂ : Fin d₂ → Fin k → ℚ} (hf : x.regs frontier = f)
    (h₁ : VecListAt w x.mem (x.regs p1) V₁ f) (h₂ : VecListAt w x.mem (x.regs p2) V₂ f)
    (hfit : Fits w (f + alloc d₁ d₂)) :
    ∃ y, ExecWithin w program x y (time d₁ d₂) ∧ y.regs res = f ∧
      VecListAt w y.mem f (Fin.append V₁ V₂) (y.regs frontier) ∧
      y.regs frontier = f + alloc d₁ d₂ ∧ (∀ c < f, y.mem c = x.mem c) ∧
      y.regs p1 = x.regs p1 ∧ y.regs p2 = x.regs p2 := by
  obtain ⟨P₁, hP₁⟩ : ∃ p, x.regs p1 = p := ⟨_, rfl⟩
  obtain ⟨P₂, hP₂⟩ : ∃ p, x.regs p2 = p := ⟨_, rfl⟩
  rw [hP₁] at h₁
  rw [hP₂] at h₂
  obtain ⟨hb₁, hn₁, hk₁, hV₁⟩ := h₁
  obtain ⟨hb₂, hn₂, -, hV₂⟩ := h₂
  have hal : alloc d₁ d₂ = 2 + d₁ + d₂ := rfl
  have h1 : Fits w 1 := fits_one (by omega)
  have h2 : Fits w 2 := (fits_self w).of_le hw
  have hfp1 : Fits w (P₁ + 1) := hfit.of_le (by omega)
  have hfp2 : Fits w (P₁ + 2) := hfit.of_le (by omega)
  have hfq2 : Fits w (P₂ + 2) := hfit.of_le (by omega)
  have hfd : Fits w (d₁ + d₂) := hfit.of_le (by omega)
  have hf1 : Fits w (f + 1) := hfit.of_le (by omega)
  have hf2 : Fits w (f + 2) := hfit.of_le (by omega)
  have hf3 : Fits w (f + 2 + d₁) := hfit.of_le (by omega)
  have hf4 : Fits w (f + 2 + d₁ + d₂) := hfit.of_le (by omega)
  unfold program
  wram_exec [hP₁, hP₂, hn₁, hn₂, hk₁, hf]
  refine WP.name fun y₁ hy₁ => ?_
  have e₁ : y₁.regs cSrc = P₁ + 2 := by subst hy₁; wram_simp
  have e₂ : y₁.regs cDst = f + 2 := by subst hy₁; wram_simp
  have e₃ : y₁.regs cLen = d₁ := by subst hy₁; wram_simp
  wram_call (arrayCopy_exec_vals (y₁.comap cbank) h1 e₁ e₂ e₃ (hfit.of_le (by omega))
      (hfit.of_le (by omega)) (by omega))
    renamed (natBank_injective _) with y₂ ⟨hm₂, hout₂⟩
  have k₂ : ∀ r : Fin 17, 7 ≤ r.val → y₂.regs r = y₁.regs r :=
    fun r hr => hout₂ r (natBank_ne _ hr)
  have y₂p2 : y₂.regs p2 = P₂ := by rw [k₂ p2 (by decide)]; subst hy₁; wram_simp [hP₂]
  have y₂res : y₂.regs res = f := by rw [k₂ res (by decide)]; subst hy₁; wram_simp [hf]
  have y₂two : y₂.regs two = 2 := by rw [k₂ two (by decide)]; subst hy₁; wram_simp
  have y₂d1 : y₂.regs d1 = d₁ := by rw [k₂ d1 (by decide)]; subst hy₁; wram_simp [hn₁]
  have y₂d2 : y₂.regs d2 = d₂ := by rw [k₂ d2 (by decide)]; subst hy₁; wram_simp [hn₂]
  have hy₁m : y₁.mem = Function.update (Function.update x.mem f (d₁ + d₂)) (f + 1) k := by
    subst hy₁; wram_simp
  wram_exec [y₂p2, y₂res, y₂two, y₂d1, y₂d2]
  refine WP.name fun y₃ hy₃ => ?_
  have e₄ : y₃.regs cSrc = P₂ + 2 := by subst hy₃; wram_simp
  have e₅ : y₃.regs cDst = f + 2 + d₁ := by subst hy₃; wram_simp
  have e₆ : y₃.regs cLen = d₂ := by subst hy₃; wram_simp
  wram_call (arrayCopy_exec_vals (y₃.comap cbank) h1 e₄ e₅ e₆ (hfit.of_le (by omega))
      (hfit.of_le (by omega)) (by omega))
    renamed (natBank_injective _) with y₄ ⟨hm₄, hout₄⟩
  have k₄ : ∀ r : Fin 17, 7 ≤ r.val → y₄.regs r = y₃.regs r :=
    fun r hr => hout₄ r (natBank_ne _ hr)
  have y₄res : y₄.regs res = f := by rw [k₄ res (by decide)]; subst hy₃; wram_simp [y₂res]
  have y₄two : y₄.regs two = 2 := by rw [k₄ two (by decide)]; subst hy₃; wram_simp [y₂two]
  have y₄d1 : y₄.regs d1 = d₁ := by rw [k₄ d1 (by decide)]; subst hy₃; wram_simp [y₂d1]
  have y₄d2 : y₄.regs d2 = d₂ := by rw [k₄ d2 (by decide)]; subst hy₃; wram_simp [y₂d2]
  have hy₃m : y₃.mem = y₂.mem := by subst hy₃; rfl
  have mem_lt : ∀ c < f, y₄.mem c = x.mem c := by
    intro c hc
    rw [hm₄, ArrayCopy.copyPrefix_outside (by omega), hy₃m, hm₂,
      ArrayCopy.copyPrefix_outside (by omega), hy₁m, Function.update_of_ne (by omega),
      Function.update_of_ne (by omega)]
  have cell₀ : y₄.mem f = d₁ + d₂ := by
    rw [hm₄, ArrayCopy.copyPrefix_outside (by omega), hy₃m, hm₂,
      ArrayCopy.copyPrefix_outside (by omega), hy₁m, Function.update_of_ne (by omega),
      Function.update_self]
  have cell₁ : y₄.mem (f + 1) = k := by
    rw [hm₄, ArrayCopy.copyPrefix_outside (by omega), hy₃m, hm₂,
      ArrayCopy.copyPrefix_outside (by omega), hy₁m, Function.update_self]
  have cellL : ∀ j < d₁, y₄.mem (f + 2 + j) = x.mem (P₁ + 2 + j) := by
    intro j hj
    rw [hm₄, ArrayCopy.copyPrefix_outside (by omega), hy₃m, hm₂, ArrayCopy.copyPrefix_read hj,
      hy₁m, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
  have cellR : ∀ j < d₂, y₄.mem (f + 2 + d₁ + j) = x.mem (P₂ + 2 + j) := by
    intro j hj
    rw [hm₄, ArrayCopy.copyPrefix_read hj, hy₃m, hm₂, ArrayCopy.copyPrefix_outside (by omega),
      hy₁m, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
  have y₄p1 : y₄.regs p1 = P₁ := by
    rw [k₄ p1 (by decide)]; subst hy₃; wram_simp; rw [k₂ p1 (by decide)]; subst hy₁
    wram_simp [hP₁]
  have y₄p2 : y₄.regs p2 = P₂ := by
    rw [k₄ p2 (by decide)]; subst hy₃; wram_simp [y₂p2]
  wram_exec [y₄res, y₄two, y₄d1, y₄d2]
  refine ⟨by unfold time; omega, by wram_simp [y₄res], ?_, by wram_simp; omega,
    fun c hc => by wram_simp; exact mem_lt c hc, by wram_simp [y₄p1, hP₁],
    by wram_simp [y₄p2, hP₂]⟩
  wram_simp
  refine ⟨by omega, cell₀, cell₁, fun j => ?_⟩
  induction j using Fin.addCases with
  | left j =>
    rw [Fin.append_left, Fin.val_castAdd, cellL j j.2]
    exact ((hV₁ j).mono_mem mem_lt).mono (by omega)
  | right j =>
    rw [Fin.append_right, Fin.val_natAdd, show f + 2 + (d₁ + (j : ℕ)) = f + 2 + d₁ + j by omega,
      cellR j j.2]
    exact ((hV₂ j).mono_mem mem_lt).mono (by omega)

/-- **Concatenation, on renamed registers.** -/
theorem exec_rename {r w : ℕ} (gr : Fin 17 → Fin r) (hgr : gr.Injective) (hw : 2 ≤ w)
    (x : Data r) {d₁ d₂ k f : ℕ} {V₁ : Fin d₁ → Fin k → ℚ} {V₂ : Fin d₂ → Fin k → ℚ}
    (hf : x.regs (gr frontier) = f) (h₁ : VecListAt w x.mem (x.regs (gr p1)) V₁ f)
    (h₂ : VecListAt w x.mem (x.regs (gr p2)) V₂ f) (hfit : Fits w (f + alloc d₁ d₂)) :
    ∃ y, ExecWithin w (program.rename gr) x y (time d₁ d₂) ∧ y.regs (gr res) = f ∧
      VecListAt w y.mem f (Fin.append V₁ V₂) (y.regs (gr frontier)) ∧
      y.regs (gr frontier) = f + alloc d₁ d₂ ∧ (∀ c < f, y.mem c = x.mem c) ∧
      y.regs (gr p1) = x.regs (gr p1) ∧ y.regs (gr p2) = x.regs (gr p2) ∧
      ∀ j, (∀ k, gr k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁', h₂', h₃, h₄, h₅, h₆⟩, hframe⟩ :=
    ExecWithin.rename_post hgr (exec hw (x.comap gr) hf h₁ h₂ hfit)
  exact ⟨y, hy, h₁', h₂', h₃, h₄, h₅, h₆, hframe⟩

end VecCatW


/-! ### The orthogonal product of two cosets: `CosetF.prod` -/

namespace ProdW

open Algorithm

/-- Bank register `VecCatW.p1`. -/
abbrev vP1 : Fin 56 := 7
/-- Bank register `VecCatW.p2`. -/
abbrev vP2 : Fin 56 := 8
/-- Bank register `VecCatW.frontier`. -/
abbrev vFrontier : Fin 56 := 9
/-- Bank register `VecCatW.res`. -/
abbrev vRes : Fin 56 := 10
/-- Bank register `BlocksW.pl`. -/
abbrev bPl : Fin 56 := 22
/-- Bank register `BlocksW.frontier`. -/
abbrev bFrontier : Fin 56 := 23
/-- Bank register `BlocksW.dd`. -/
abbrev bDd : Fin 56 := 24
/-- Bank register `BlocksW.rlo`. -/
abbrev bLo : Fin 56 := 25
/-- Bank register `BlocksW.rdg`. -/
abbrev bDg : Fin 56 := 26
/-- Bank register `BlocksW.rz0`. -/
abbrev bZ0 : Fin 56 := 27
/-- Bank register `BlocksW.rz1`. -/
abbrev bZ1 : Fin 56 := 28
/-- The address of the first coset `C₁` (`CosetAt`; preserved). -/
abbrev pc1 : Fin 56 := 33
/-- The address of the second coset `C₂` (`CosetAt`; preserved). -/
abbrev pc2 : Fin 56 := 34
/-- The frontier. -/
abbrev frontier : Fin 56 := 35
/-- The result: the address of the record of the product. -/
abbrev res : Fin 56 := 36
/-- Constant one. -/
abbrev one : Fin 56 := 37
/-- Constant two. -/
abbrev two : Fin 56 := 38
/-- Constant three. -/
abbrev three : Fin 56 := 39
/-- Constant zero. -/
abbrev zero : Fin 56 := 40
/-- The shared integer `0`. -/
abbrev z0 : Fin 56 := 41
/-- The shared integer `1`. -/
abbrev z1 : Fin 56 := 42
/-- The rank of `C₁`. -/
abbrev d1 : Fin 56 := 43
/-- The rank of `C₂`. -/
abbrev d2 : Fin 56 := 44
/-- The rank `D` of the product. -/
abbrev dsum : Fin 56 := 45
/-- The basis of the product. -/
abbrev srcp : Fin 56 := 46
/-- The representative images of the product. -/
abbrev repp : Fin 56 := 47
/-- The address of the first table of generators. -/
abbrev T0 : Fin 56 := 48
/-- The list of generators of the product. -/
abbrev L : Fin 56 := 49
/-- The number of generators of the product. -/
abbrev M : Fin 56 := 50
/-- The address of the current table. -/
abbrev cur : Fin 56 := 51
/-- The counter. -/
abbrev kk : Fin 56 := 52
/-- The size `2 + D²` of a table. -/
abbrev S : Fin 56 := 53
/-- Scratch address. -/
abbrev a : Fin 56 := 54
/-- The number of generators of `C₁`. -/
abbrev m1 : Fin 56 := 55

/-- The bank of `VecCatW`. -/
abbrev vbank : Fin 17 → Fin 56 := natBank (by norm_num)

/-- The bank of `BlocksW`. -/
abbrev bbank : Fin 33 → Fin 56 := natBank (by norm_num)

/-- One pointer of the list of generators. -/
def ptrBody : Code .standard 56 := ram[
  a ← L + one; a ← a + kk; *a ← cur; S ← dsum * dsum; S ← S + two; cur ← cur + S;
  kk ← kk + one ]

/-- The generators: the tables of `diag(g, 1)` for `g ∈ C₁.gens` and of `diag(1, g)` for
`g ∈ C₂.gens` (`BlocksW`), then the list of their addresses. -/
def gensPart : Code .standard 56 := ram[
  T0 ← frontier; a ← pc1 + three; bPl ← *a; bFrontier ← frontier; bDd ← dsum; bLo ← zero;
  bDg ← d1; bZ0 ← z0; bZ1 ← z1; ⟪BlocksW.program.rename bbank⟫; frontier ← bFrontier;
  a ← pc2 + three; bPl ← *a; bFrontier ← frontier; bDd ← dsum; bLo ← d1; bDg ← d2; bZ0 ← z0;
  bZ1 ← z1; ⟪BlocksW.program.rename bbank⟫; frontier ← bFrontier;
  a ← pc1 + three; a ← *a; m1 ← *a; a ← pc2 + three; a ← *a; M ← *a; M ← m1 + M;
  L ← frontier; *L ← M; cur ← T0; kk ← #0;
  while kk < M do [ ⟪ptrBody⟫ ];
  a ← L + one; frontier ← a + M ]

/-- The record of the product at the frontier. -/
def tail : Code .standard 56 := ram[
  res ← frontier; *res ← dsum; a ← res + one; *a ← srcp; a ← a + one; *a ← repp; a ← a + one;
  *a ← L; frontier ← a + one ]

/-- The shared integers `0` and `1` and the concatenated bases and images (`VecCatW`). -/
def front : Code .standard 56 := ram[
  one ← #1; two ← #2; three ← #3; zero ← #0;
  z0 ← frontier; *z0 ← zero; a ← z0 + one; *a ← zero;
  z1 ← z0 + two; *z1 ← zero; a ← z1 + one; *a ← one; a ← a + one; *a ← one;
  frontier ← z1 + three; d1 ← *pc1; d2 ← *pc2; dsum ← d1 + d2;
  a ← pc1 + one; vP1 ← *a; a ← pc2 + one; vP2 ← *a; vFrontier ← frontier;
  ⟪VecCatW.program.rename vbank⟫; srcp ← vRes; frontier ← vFrontier;
  a ← pc1 + two; vP1 ← *a; a ← pc2 + two; vP2 ← *a; vFrontier ← frontier;
  ⟪VecCatW.program.rename vbank⟫; repp ← vRes; frontier ← vFrontier ]

/-- **`C₁.prod C₂`**: the shared integers `0` and `1`, the concatenated bases and images
(`front`), the generators (`gensPart`), and the record (`tail`). -/
def program : Code .standard 56 := ram[ ⟪front⟫; ⟪gensPart⟫; ⟪tail⟫ ]

/-- The instruction bound of `gensPart`. -/
def gensTime (D m₁ m₂ : ℕ) : ℕ :=
  BlocksW.time m₁ D + BlocksW.time m₂ D + (m₁ + m₂) * 9 + 50

/-- The instruction bound. -/
def time (d₁ d₂ m₁ m₂ : ℕ) : ℕ :=
  2 * VecCatW.time d₁ d₂ + gensTime (d₁ + d₂) m₁ m₂ + 60

/-- The cells allocated: the shared integers, the two lists of vectors, the tables, the list of
generators and the record. -/
def alloc (d₁ d₂ m : ℕ) : ℕ :=
  5 + 2 * VecCatW.alloc d₁ d₂ + m * BlockW.alloc (d₁ + d₂) + (1 + m) + 4

/-- The generators of the product, by index. -/
theorem getElem_prod_gens {n n' : ℕ} (C₁ C₂ : CosetF n n') {k : ℕ}
    (hk : k < (C₁.prod C₂).gens.length) :
    ((C₁.prod C₂).gens[k]).1 = if h : k < C₁.gens.length then
      CosetOps.embedMat 0 (C₁.d + C₂.d) (C₁.gens[k]).1
    else CosetOps.embedMat C₁.d (C₁.d + C₂.d) (C₂.gens[k - C₁.gens.length]'(by
      simp only [CosetF.prod, List.length_append, List.length_map] at hk; omega)).1 := by
  simp only [CosetF.prod]
  split_ifs with h
  · rw [List.getElem_append_left (by simpa using h), List.getElem_map, blockGL_val, Units.val_one,
      CosetOps.blockMat_one_right]
  · rw [List.getElem_append_right (by simpa using h), List.getElem_map, blockGL_val,
      Units.val_one, CosetOps.blockMat_one_left]
    simp

/-- **The record.** -/
theorem tail_exec {w : ℕ} (y : Data 56) {R D S₁ S₂ L₀ : ℕ} (hR : y.regs frontier = R)
    (hD : y.regs dsum = D) (hone : y.regs one = 1) (hs : y.regs srcp = S₁)
    (hr : y.regs repp = S₂) (hL : y.regs L = L₀) (hfit : Fits w (R + 4)) :
    ∃ z, ExecWithin w tail y z 9 ∧ z.regs res = R ∧ z.regs frontier = R + 4 ∧
      z.mem = Function.update (Function.update (Function.update (Function.update y.mem R D)
        (R + 1) S₁) (R + 2) S₂) (R + 3) L₀ ∧
      ∀ r, r ≠ res → r ≠ a → r ≠ frontier → z.regs r = y.regs r := by
  have h1 : Fits w (R + 1) := hfit.of_le (by omega)
  have h2 : Fits w (R + 1 + 1) := hfit.of_le (by omega)
  have h3 : Fits w (R + 1 + 1 + 1) := hfit.of_le (by omega)
  have h4 : Fits w (R + 1 + 1 + 1 + 1) := hfit.of_le (by omega)
  unfold tail
  wram_exec [hR, hD, hone, hs, hr, hL]
  exact ⟨by wram_simp, by wram_simp, by wram_simp, fun r h₁ h₂ h₃ => by wram_simp⟩

/-- The invariant of the loop over the pointers. -/
def PInv (y₀ : Data 56) (L₀ T D M₀ : ℕ) (n : ℕ) (y : Data 56) : Prop :=
  (∀ r : Fin 56, r ≠ a → r ≠ cur → r ≠ kk → r ≠ S → y.regs r = y₀.regs r) ∧ y.regs L = L₀ ∧
    y.regs one = 1 ∧ y.regs two = 2 ∧ y.regs dsum = D ∧ y.regs M = M₀ ∧
    y.regs cur = T + n * (2 + D * D) ∧ (∀ k < n, y.mem (L₀ + 1 + k) = T + k * (2 + D * D)) ∧
    (∀ c, c < L₀ + 1 → y.mem c = y₀.mem c)

/-- **One pointer.** -/
theorem ptr_step {w : ℕ} {y₀ : Data 56} {L₀ T D M₀ : ℕ} (hfit : Fits w (L₀ + 1 + M₀))
    (hfit' : Fits w (T + M₀ * (2 + D * D))) (y : Data 56)
    (hy : PInv y₀ L₀ T D M₀ (y.regs kk) y) (hlt : y.regs kk < M₀) :
    ∃ z, ExecWithin w ptrBody y z 7 ∧ PInv y₀ L₀ T D M₀ (y.regs kk + 1) z ∧
      z.regs kk = y.regs kk + 1 := by
  obtain ⟨n, hn⟩ : ∃ n, y.regs kk = n := ⟨_, rfl⟩
  rw [hn] at hy hlt ⊢
  obtain ⟨hregs, g_L, g_one, g_two, g_ds, g_M, g_cur, hcells, hmem⟩ := hy
  have hnA : (n + 1) * (2 + D * D) ≤ M₀ * (2 + D * D) := Nat.mul_le_mul_right _ hlt
  have hsA : (n + 1) * (2 + D * D) = n * (2 + D * D) + (2 + D * D) := Nat.succ_mul _ _
  have hf₁ : Fits w (L₀ + 1) := hfit.of_le (by omega)
  have hf₂ : Fits w (L₀ + 1 + n) := hfit.of_le (by omega)
  have hf₃ : Fits w (T + n * (2 + D * D) + (D * D + 2)) := hfit'.of_le (by omega)
  have hf₄ : Fits w (n + 1) := hfit.of_le (by omega)
  have hf₅ : Fits w (D * D) := hfit'.of_le (by omega)
  have hf₆ : Fits w (D * D + 2) := hfit'.of_le (by omega)
  unfold ptrBody
  wram_exec [g_L, g_one, hn, g_cur, g_ds, g_two]
  refine ⟨⟨fun r h₁ h₂ h₃ h₄ => by wram_simp [hregs r h₁ h₂ h₃ h₄], by wram_simp [g_L],
    by wram_simp [g_one], by wram_simp [g_two], by wram_simp [g_ds], by wram_simp [g_M],
    by wram_simp; rw [hsA]; omega, fun k hk => ?_, fun c hc => by wram_simp [hmem c hc]⟩,
    by wram_simp⟩
  rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk' | hk'
  · wram_simp [hcells k hk']
  · subst hk'
    wram_simp

set_option maxHeartbeats 1000000 in
/-- **The generators of the product.** -/
theorem gensPart_exec {w : ℕ} (hw : 2 ≤ w) (y : Data 56) {n n' : ℕ} {C₁ C₂ : CosetF n n'}
    {F₀ f Z P₁ P₂ : ℕ} (hfr : y.regs frontier = F₀) (hpc1 : y.regs pc1 = P₁)
    (hpc2 : y.regs pc2 = P₂) (hone : y.regs one = 1) (htwo : y.regs two = 2)
    (hthree : y.regs three = 3) (hzero : y.regs zero = 0) (hz0 : y.regs z0 = Z)
    (hz1 : y.regs z1 = Z + 2) (hd1 : y.regs d1 = C₁.d) (hd2 : y.regs d2 = C₂.d)
    (hds : y.regs dsum = C₁.d + C₂.d) (hC₁ : CosetAt w y.mem P₁ C₁ f)
    (hC₂ : CosetAt w y.mem P₂ C₂ f) (hfF : f ≤ F₀) (hZ0 : IntAt w y.mem Z 0 F₀)
    (hZ1 : IntAt w y.mem (Z + 2) 1 F₀)
    (hfit : Fits w (F₀ + (C₁.gens.length + C₂.gens.length) * BlockW.alloc (C₁.d + C₂.d) + 1 +
      (C₁.gens.length + C₂.gens.length))) :
    ∃ z, ExecWithin w gensPart y z (gensTime (C₁.d + C₂.d) C₁.gens.length C₂.gens.length) ∧
      GLListAt w z.mem (z.regs L) (C₁.prod C₂).gens (z.regs frontier) ∧
      z.regs L = F₀ + (C₁.gens.length + C₂.gens.length) * BlockW.alloc (C₁.d + C₂.d) ∧
      z.regs frontier = z.regs L + 1 + (C₁.gens.length + C₂.gens.length) ∧
      (∀ c < F₀, z.mem c = y.mem c) ∧ z.regs dsum = y.regs dsum ∧ z.regs one = y.regs one ∧
      z.regs srcp = y.regs srcp ∧ z.regs repp = y.regs repp ∧ z.regs pc1 = y.regs pc1 ∧
      z.regs pc2 = y.regs pc2 := by
  obtain ⟨hp4₁, -, -, -, hg₁⟩ := hC₁
  obtain ⟨hp4₂, -, -, -, hg₂⟩ := hC₂
  obtain ⟨D, hD⟩ : ∃ D, C₁.d + C₂.d = D := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, BlockW.alloc (C₁.d + C₂.d) = A := ⟨_, rfl⟩
  obtain ⟨m₁, hm₁⟩ : ∃ m, C₁.gens.length = m := ⟨_, rfl⟩
  obtain ⟨m₂, hm₂⟩ : ∃ m, C₂.gens.length = m := ⟨_, rfl⟩
  rw [hA, hm₁, hm₂] at hfit
  have hAD : A = 2 + D * D := by rw [← hA, ← hD]; rfl
  have hl₁ : y.mem (y.mem (P₁ + 3)) = m₁ := by rw [← hm₁]; exact hg₁.2.1
  have hl₂ : y.mem (y.mem (P₂ + 3)) = m₂ := by rw [← hm₂]; exact hg₂.2.1
  have hGb₁ := hg₁.1
  have hGb₂ := hg₂.1
  rw [hm₁] at hGb₁
  rw [hm₂] at hGb₂
  have h1 : Fits w 1 := fits_one (by omega)
  have hf₁ : Fits w (P₁ + 3) := hfit.of_le (by omega)
  have hf₂ : Fits w (P₂ + 3) := hfit.of_le (by omega)
  unfold gensPart
  wram_exec [hfr, hpc1, hthree, hds, hzero, hd1, hz0, hz1]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = y.mem := by subst hx₁; rfl
  have g₁ : ∀ r : Fin 56, 33 ≤ r.val → r ≠ T0 → r ≠ a → x₁.regs r = y.regs r := by
    intro r hr h₁ h₂
    have n₁ : r ≠ bPl := Fin.ne_of_val_ne (by simp; omega)
    have n₂ : r ≠ bFrontier := Fin.ne_of_val_ne (by simp; omega)
    have n₃ : r ≠ bDd := Fin.ne_of_val_ne (by simp; omega)
    have n₄ : r ≠ bLo := Fin.ne_of_val_ne (by simp; omega)
    have n₅ : r ≠ bDg := Fin.ne_of_val_ne (by simp; omega)
    have n₆ : r ≠ bZ0 := Fin.ne_of_val_ne (by simp; omega)
    have n₇ : r ≠ bZ1 := Fin.ne_of_val_ne (by simp; omega)
    subst hx₁; wram_simp
  have hG₁F : GLListAt w x₁.mem (y.mem (P₁ + 3)) C₁.gens F₀ := by rw [em₁]; exact hg₁.mono hfF
  have hZ0₁ : IntAt w x₁.mem Z 0 F₀ := by rw [em₁]; exact hZ0
  have hZ1₁ : IntAt w x₁.mem (Z + 2) 1 F₀ := by rw [em₁]; exact hZ1
  wram_call (BlocksW.exec hw (x₁.comap bbank) (S := C₁.gens) (D := C₁.d + C₂.d) (lo := 0)
      (kd := C₁.d) (f := F₀) (z0 := Z) (z1 := Z + 2)
      (by show x₁.regs bFrontier = F₀; subst hx₁; wram_simp [hfr])
      (by show x₁.regs bDd = _; subst hx₁; wram_simp [hds])
      (by show x₁.regs bLo = 0; subst hx₁; wram_simp [hzero])
      (by show x₁.regs bDg = C₁.d; subst hx₁; wram_simp [hd1])
      (by show x₁.regs bZ0 = Z; subst hx₁; wram_simp [hz0])
      (by show x₁.regs bZ1 = Z + 2; subst hx₁; wram_simp [hz1])
      (by show GLListAt w x₁.mem (x₁.regs bPl) C₁.gens F₀
          rw [show x₁.regs bPl = y.mem (P₁ + 3) by subst hx₁; wram_simp]; exact hG₁F)
      hZ0₁ hZ1₁ (hfit.of_le (by rw [hm₁, hA]; nlinarith)))
    renamed (natBank_injective _) with y₁ ⟨⟨htab₁, hfr₁, hmem₁, -, -, -, -, -, -⟩, hout₁⟩
  rw [hA] at htab₁
  rw [hm₁, hA] at hfr₁
  have hfr₁' : y₁.regs bFrontier = F₀ + m₁ * A := hfr₁
  have k₁ : ∀ r : Fin 56, 33 ≤ r.val → r ≠ T0 → r ≠ a → y₁.regs r = y.regs r :=
    fun r hr h₁ h₂ => by rw [hout₁ r (natBank_ne _ hr), g₁ r hr h₁ h₂]
  have hm1 : ∀ c < F₀, y₁.mem c = y.mem c := fun c hc => by rw [hmem₁ c hc, em₁]
  have y₁pc2 : y₁.regs pc2 = P₂ := by rw [k₁ pc2 (by decide) (by decide) (by decide), hpc2]
  have y₁three : y₁.regs three = 3 := by
    rw [k₁ three (by decide) (by decide) (by decide), hthree]
  have y₁ds : y₁.regs dsum = C₁.d + C₂.d := by
    rw [k₁ dsum (by decide) (by decide) (by decide), hds]
  have y₁d1 : y₁.regs d1 = C₁.d := by rw [k₁ d1 (by decide) (by decide) (by decide), hd1]
  have y₁d2 : y₁.regs d2 = C₂.d := by rw [k₁ d2 (by decide) (by decide) (by decide), hd2]
  have y₁z0 : y₁.regs z0 = Z := by rw [k₁ z0 (by decide) (by decide) (by decide), hz0]
  have y₁z1 : y₁.regs z1 = Z + 2 := by rw [k₁ z1 (by decide) (by decide) (by decide), hz1]
  have hrd₂ : y₁.mem (P₂ + 3) = y.mem (P₂ + 3) := hm1 _ (by omega)
  wram_exec [hfr₁', y₁pc2, y₁three, hrd₂, y₁ds, y₁d1, y₁d2, y₁z0, y₁z1]
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
  have g₂ : ∀ r : Fin 56, 33 ≤ r.val → r ≠ a → r ≠ frontier → x₂.regs r = y₁.regs r := by
    intro r hr h₁ h₂
    have n₁ : r ≠ bPl := Fin.ne_of_val_ne (by simp; omega)
    have n₂ : r ≠ bFrontier := Fin.ne_of_val_ne (by simp; omega)
    have n₃ : r ≠ bDd := Fin.ne_of_val_ne (by simp; omega)
    have n₄ : r ≠ bLo := Fin.ne_of_val_ne (by simp; omega)
    have n₅ : r ≠ bDg := Fin.ne_of_val_ne (by simp; omega)
    have n₆ : r ≠ bZ0 := Fin.ne_of_val_ne (by simp; omega)
    have n₇ : r ≠ bZ1 := Fin.ne_of_val_ne (by simp; omega)
    subst hx₂; wram_simp
  have hG₂F : GLListAt w x₂.mem (y.mem (P₂ + 3)) C₂.gens (F₀ + m₁ * A) := by
    rw [em₂]; exact ((hg₂.mono_mem fun c hc => hm1 c (by omega)).mono (by omega))
  have hZ0₂ : IntAt w x₂.mem Z 0 (F₀ + m₁ * A) := by
    rw [em₂]; exact (hZ0.mono_mem hm1).mono (by omega)
  have hZ1₂ : IntAt w x₂.mem (Z + 2) 1 (F₀ + m₁ * A) := by
    rw [em₂]; exact (hZ1.mono_mem hm1).mono (by omega)
  wram_call (BlocksW.exec hw (x₂.comap bbank) (S := C₂.gens) (D := C₁.d + C₂.d) (lo := C₁.d)
      (kd := C₂.d) (f := F₀ + m₁ * A) (z0 := Z) (z1 := Z + 2)
      (by show x₂.regs bFrontier = _; subst hx₂; wram_simp [hfr₁'])
      (by show x₂.regs bDd = _; subst hx₂; wram_simp [y₁ds])
      (by show x₂.regs bLo = C₁.d; subst hx₂; wram_simp [y₁d1])
      (by show x₂.regs bDg = C₂.d; subst hx₂; wram_simp [y₁d2])
      (by show x₂.regs bZ0 = Z; subst hx₂; wram_simp [y₁z0])
      (by show x₂.regs bZ1 = Z + 2; subst hx₂; wram_simp [y₁z1])
      (by show GLListAt w x₂.mem (x₂.regs bPl) C₂.gens _
          rw [show x₂.regs bPl = y.mem (P₂ + 3) by subst hx₂; wram_simp]; exact hG₂F)
      hZ0₂ hZ1₂ (hfit.of_le (by rw [hm₂, hA, Nat.add_mul]; omega)))
    renamed (natBank_injective _) with y₂ ⟨⟨htab₂, hfr₂, hmem₂, -, -, -, -, -, -⟩, hout₂⟩
  rw [hA] at htab₂
  rw [hm₂, hA] at hfr₂
  have hfr₂' : y₂.regs bFrontier = F₀ + m₁ * A + m₂ * A := hfr₂
  have k₂ : ∀ r : Fin 56, 33 ≤ r.val → r ≠ a → r ≠ frontier → y₂.regs r = y₁.regs r :=
    fun r hr h₁ h₂ => by rw [hout₂ r (natBank_ne _ hr), g₂ r hr h₁ h₂]
  have hm2 : ∀ c < F₀ + m₁ * A, y₂.mem c = y₁.mem c := fun c hc => by rw [hmem₂ c hc, em₂]
  have y₂pc1 : y₂.regs pc1 = P₁ := by
    rw [k₂ pc1 (by decide) (by decide) (by decide), k₁ pc1 (by decide) (by decide) (by decide),
      hpc1]
  have y₂pc2 : y₂.regs pc2 = P₂ := by rw [k₂ pc2 (by decide) (by decide) (by decide), y₁pc2]
  have y₂three : y₂.regs three = 3 := by
    rw [k₂ three (by decide) (by decide) (by decide), y₁three]
  have y₂ds : y₂.regs dsum = C₁.d + C₂.d := by
    rw [k₂ dsum (by decide) (by decide) (by decide), y₁ds]
  have y₂two : y₂.regs two = 2 := by
    rw [k₂ two (by decide) (by decide) (by decide), k₁ two (by decide) (by decide) (by decide),
      htwo]
  have y₂T0 : y₂.regs T0 = F₀ := by
    rw [k₂ T0 (by decide) (by decide) (by decide)]; rw [hout₁ T0 (natBank_ne _ (by decide))]
    subst hx₁; wram_simp [hfr]
  have hrdA : y₂.mem (P₁ + 3) = y.mem (P₁ + 3) := by
    rw [hm2 _ (by omega), hm1 _ (by omega)]
  have hrdB : y₂.mem (P₂ + 3) = y.mem (P₂ + 3) := by
    rw [hm2 _ (by omega), hm1 _ (by omega)]
  have hrdC : y₂.mem (y.mem (P₁ + 3)) = m₁ := by
    rw [hm2 _ (by omega), hm1 _ (by omega), hl₁]
  have hrdD : y₂.mem (y.mem (P₂ + 3)) = m₂ := by
    rw [hm2 _ (by omega), hm1 _ (by omega), hl₂]
  have hfL : Fits w (F₀ + m₁ * A + m₂ * A) := hfit.of_le (by rw [Nat.add_mul]; omega)
  have hfM : Fits w (m₁ + m₂) := hfit.of_le (by omega)
  have hfL1 : Fits w (F₀ + m₁ * A + m₂ * A + 1) := hfit.of_le (by rw [Nat.add_mul]; omega)
  wram_exec [y₂pc1, y₂three, hrdA, hrdC, y₂pc2, hrdB, hrdD, hfr₂', y₂T0]
  refine WP.name fun x₃ hx₃ => ?_
  have hx₃k : x₃.regs kk = 0 := by subst hx₃; wram_simp
  have hx₃P : PInv x₃ (F₀ + m₁ * A + m₂ * A) F₀ D (m₁ + m₂) (x₃.regs kk) x₃ := by
    rw [hx₃k]
    refine ⟨fun r _ _ _ _ => rfl, by subst hx₃; wram_simp, ?_, ?_, ?_, by subst hx₃; wram_simp,
      by subst hx₃; wram_simp; omega, fun k hk => absurd hk (Nat.not_lt_zero _),
      fun c _ => rfl⟩
    · subst hx₃; wram_simp
      rw [k₂ one (by decide) (by decide) (by decide), k₁ one (by decide) (by decide) (by decide),
        hone]
    · subst hx₃; wram_simp [y₂two]
    · subst hx₃; wram_simp [y₂ds, hD]
  have hfit₃ : Fits w (F₀ + (m₁ + m₂) * (2 + D * D)) := hfit.of_le (by rw [← hAD]; omega)
  obtain ⟨y₃, hrun₃, hP₃, -⟩ := ExecWithin.loop_count (index := kk) (limit := M) (N := m₁ + m₂)
    (body := ptrBody) (PInv x₃ (F₀ + m₁ * A + m₂ * A) F₀ D (m₁ + m₂))
    (fun y hy => hy.2.2.2.2.2.1)
    (ptr_step (hfit.of_le (by rw [Nat.add_mul]; omega)) hfit₃) (by omega) hx₃P
  rw [hx₃k, Nat.sub_zero] at hrun₃
  refine WP.of_execWithin hrun₃ ?_
  obtain ⟨hregs₃, y₃L, y₃one, -, -, y₃M, -, hcells₃, hmem₃⟩ := hP₃
  have hx₃m : ∀ c, c ≠ F₀ + m₁ * A + m₂ * A → x₃.mem c = y₂.mem c := fun c hc => by
    subst hx₃; wram_simp
  have hx₃L : x₃.mem (F₀ + m₁ * A + m₂ * A) = m₁ + m₂ := by subst hx₃; wram_simp
  have r₃ : ∀ r : Fin 56, r ≠ a → r ≠ cur → r ≠ kk → r ≠ S → r ≠ m1 → r ≠ M → r ≠ L →
      r ≠ frontier → y₃.regs r = y₂.regs r := by
    intro r h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
    rw [hregs₃ r h₁ h₂ h₃ h₄]; subst hx₃; wram_simp
  have m₃₁ : ∀ c < F₀ + m₁ * A, y₃.mem c = y₁.mem c := fun c hc => by
    rw [hmem₃ c (by omega), hx₃m c (by omega), hm2 c hc]
  have m₃₂ : ∀ c < F₀ + m₁ * A + m₂ * A, y₃.mem c = y₂.mem c := fun c hc => by
    rw [hmem₃ c (by omega), hx₃m c (by omega)]
  have m₃ : ∀ c < F₀, y₃.mem c = y.mem c := fun c hc => by
    rw [m₃₁ c (by omega), hm1 c hc]
  have hlen : (C₁.prod C₂).gens.length = m₁ + m₂ := by
    simp only [CosetF.prod, List.length_append, List.length_map, hm₁, hm₂]
  have hfE : Fits w (F₀ + m₁ * A + m₂ * A + 1 + (m₁ + m₂)) :=
    hfit.of_le (by rw [Nat.add_mul]; omega)
  have hGL : GLListAt w y₃.mem (F₀ + m₁ * A + m₂ * A) (C₁.prod C₂).gens
      (F₀ + m₁ * A + m₂ * A + 1 + (m₁ + m₂)) := by
    refine ⟨by rw [hlen], by rw [hmem₃ _ (by omega), hx₃L, hlen], fun k hk => ?_⟩
    have hk' : k < m₁ + m₂ := by rw [← hlen]; exact hk
    rw [hcells₃ k hk', ← hAD, getElem_prod_gens]
    split_ifs with hk₁
    · have hk₁' : k < m₁ := by rw [← hm₁]; exact hk₁
      have hkA : k * A + A ≤ m₁ * A := by
        have := Nat.mul_le_mul_right A (show k + 1 ≤ m₁ by omega)
        rwa [Nat.succ_mul] at this
      have h₄ := htab₁ k hk₁
      rw [hfr₁] at h₄
      exact (h₄.mono_mem m₃₁).mono (by omega)
    · have hk₂ : k - C₁.gens.length < C₂.gens.length := by
        simp only [CosetF.prod, List.length_append, List.length_map] at hk; omega
      have h₄ := htab₂ (k - C₁.gens.length) hk₂
      rw [hfr₂] at h₄
      have he : F₀ + m₁ * A + (k - C₁.gens.length) * A = F₀ + k * A := by
        rw [hm₁, add_assoc, ← Nat.add_mul, Nat.add_sub_cancel' (by omega)]
      rw [he] at h₄
      exact (h₄.mono_mem m₃₂).mono (by omega)
  wram_exec [y₃L, y₃one, y₃M]
  refine ⟨by unfold gensTime; rw [hm₁, hm₂, hD]; omega, by wram_simp [y₃L]; exact hGL,
    by wram_simp; rw [hm₁, hm₂, hA, y₃L]; ring, by wram_simp; rw [hm₁, hm₂, y₃L],
    fun c hc => by wram_simp [m₃ c hc], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · wram_simp
    rw [r₃ dsum (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), y₂ds, hds]
  · wram_simp [y₃one, hone]
  · wram_simp
    rw [r₃ srcp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), k₂ srcp (by decide) (by decide) (by decide),
      k₁ srcp (by decide) (by decide) (by decide)]
  · wram_simp
    rw [r₃ repp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), k₂ repp (by decide) (by decide) (by decide),
      k₁ repp (by decide) (by decide) (by decide)]
  · wram_simp
    rw [r₃ pc1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), y₂pc1, hpc1]
  · wram_simp
    rw [r₃ pc2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), y₂pc2, hpc2]


set_option maxHeartbeats 2000000 in
/-- **The front part**: the shared integers and the two concatenations. -/
theorem front_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 56) {n n' : ℕ} {C₁ C₂ : CosetF n n'}
    {f P₁ P₂ V : ℕ} (hf : x.regs frontier = f) (hP₁ : x.regs pc1 = P₁) (hP₂ : x.regs pc2 = P₂)
    (hC₁ : CosetAt w x.mem P₁ C₁ f) (hC₂ : CosetAt w x.mem P₂ C₂ f)
    (hV : VecCatW.alloc C₁.d C₂.d = V) (hfit : Fits w (f + 5 + V + V)) :
    ∃ y, ExecWithin w front x y (2 * VecCatW.time C₁.d C₂.d + 40) ∧
      y.regs frontier = f + 5 + V + V ∧ y.regs pc1 = P₁ ∧ y.regs pc2 = P₂ ∧ y.regs one = 1 ∧
      y.regs two = 2 ∧ y.regs three = 3 ∧ y.regs zero = 0 ∧ y.regs z0 = f ∧
      y.regs z1 = f + 2 ∧ y.regs d1 = C₁.d ∧ y.regs d2 = C₂.d ∧
      y.regs dsum = C₁.d + C₂.d ∧ y.regs srcp = f + 5 ∧ y.regs repp = f + 5 + V ∧
      (∀ c < f, y.mem c = x.mem c) ∧ IntAt w y.mem f 0 (f + 5) ∧
      IntAt w y.mem (f + 2) 1 (f + 5) ∧
      VecListAt w y.mem (f + 5) (Fin.append C₁.src C₂.src) (f + 5 + V) ∧
      VecListAt w y.mem (f + 5 + V) (Fin.append C₁.rep C₂.rep) (f + 5 + V + V) := by
  obtain ⟨hp4₁, hd₁, hs₁, hr₁, -⟩ := hC₁
  obtain ⟨hp4₂, hd₂, hs₂, hr₂, -⟩ := hC₂
  have hV2 : V = 2 + C₁.d + C₂.d := by rw [← hV]; rfl
  have h1 : Fits w 1 := fits_one (by omega)
  have h2 : Fits w 2 := (fits_self w).of_le hw
  have h3 : Fits w 3 := hfit.of_le (by omega)
  have hfa : Fits w (f + 1) := hfit.of_le (by omega)
  have hfb : Fits w (f + 2) := hfit.of_le (by omega)
  have hfc : Fits w (f + 2 + 1) := hfit.of_le (by omega)
  have hfd : Fits w (f + 2 + 1 + 1) := hfit.of_le (by omega)
  have hfe : Fits w (f + 2 + 3) := hfit.of_le (by omega)
  have hfD : Fits w (C₁.d + C₂.d) := hfit.of_le (by omega)
  have hq1 : Fits w (P₁ + 1) := hfit.of_le (by omega)
  have hq2 : Fits w (P₂ + 1) := hfit.of_le (by omega)
  have hq3 : Fits w (P₁ + 2) := hfit.of_le (by omega)
  have hq4 : Fits w (P₂ + 2) := hfit.of_le (by omega)
  unfold front
  wram_exec [hf, hP₁, hP₂, hd₁, hd₂]
  refine WP.name fun x₁ hx₁ => ?_
  have hx₁m : ∀ c < f, x₁.mem c = x.mem c := fun c hc => by subst hx₁; wram_simp
  have hZ0 : x₁.mem f = 0 ∧ x₁.mem (f + 1) = 0 := ⟨by subst hx₁; wram_simp,
    by subst hx₁; wram_simp⟩
  have hZ1 : x₁.mem (f + 2) = 0 ∧ x₁.mem (f + 2 + 1) = 1 ∧ x₁.mem (f + 2 + 2) = 1 :=
    ⟨by subst hx₁; wram_simp, by subst hx₁; wram_simp, by subst hx₁; wram_simp⟩
  have x₁regs : x₁.regs pc1 = P₁ ∧ x₁.regs pc2 = P₂ ∧ x₁.regs one = 1 ∧ x₁.regs two = 2 ∧
      x₁.regs three = 3 ∧ x₁.regs zero = 0 ∧ x₁.regs z0 = f ∧ x₁.regs z1 = f + 2 ∧
      x₁.regs d1 = C₁.d ∧ x₁.regs d2 = C₂.d ∧ x₁.regs dsum = C₁.d + C₂.d := by
    subst hx₁
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> wram_simp [hP₁, hP₂, hf, hd₁, hd₂]
  obtain ⟨x₁pc1, x₁pc2, x₁one, x₁two, x₁three, x₁zero, x₁z0, x₁z1, x₁d1, x₁d2, x₁ds⟩ := x₁regs
  have hs₁F : VecListAt w x₁.mem (x.mem (P₁ + 1)) C₁.src (f + 2 + 3) :=
    SpanBasisW.vecListAt_mono (hs₁.mono_mem hx₁m) (by omega)
  have hs₂F : VecListAt w x₁.mem (x.mem (P₂ + 1)) C₂.src (f + 2 + 3) :=
    SpanBasisW.vecListAt_mono (hs₂.mono_mem hx₁m) (by omega)
  wram_call (VecCatW.exec hw (x₁.comap vbank) (V₁ := C₁.src) (V₂ := C₂.src) (f := f + 2 + 3)
      (by show x₁.regs vFrontier = _; subst hx₁; wram_simp [hf])
      (by show VecListAt w x₁.mem (x₁.regs vP1) C₁.src _
          rw [show x₁.regs vP1 = x.mem (P₁ + 1) by subst hx₁; wram_simp]; exact hs₁F)
      (by show VecListAt w x₁.mem (x₁.regs vP2) C₂.src _
          rw [show x₁.regs vP2 = x.mem (P₂ + 1) by subst hx₁; wram_simp]; exact hs₂F)
      (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₁ ⟨⟨hres₁, hcat₁, hfr₁, hmem₁, -, -⟩, hout₁⟩
  rw [hV] at hfr₁
  have hres₁' : y₁.regs vRes = f + 2 + 3 := hres₁
  have hfr₁' : y₁.regs vFrontier = f + 2 + 3 + V := hfr₁
  have hcat₁' : VecListAt w y₁.mem (f + 2 + 3) (Fin.append C₁.src C₂.src) (f + 2 + 3 + V) :=
    hfr₁ ▸ hcat₁
  have k₁ : ∀ r : Fin 56, 17 ≤ r.val → y₁.regs r = x₁.regs r :=
    fun r hr => hout₁ r (natBank_ne _ hr)
  have hm₁ : ∀ c < f + 2 + 3, y₁.mem c = x₁.mem c := hmem₁
  have hrdA : y₁.mem (P₁ + 2) = x.mem (P₁ + 2) := by rw [hm₁ _ (by omega), hx₁m _ (by omega)]
  have hrdB : y₁.mem (P₂ + 2) = x.mem (P₂ + 2) := by rw [hm₁ _ (by omega), hx₁m _ (by omega)]
  wram_exec [hres₁', hfr₁', k₁ pc1 (by decide), x₁pc1, k₁ pc2 (by decide), x₁pc2,
    k₁ two (by decide), x₁two, hrdA, hrdB]
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
  have hr₁F : VecListAt w x₂.mem (x.mem (P₁ + 2)) C₁.rep (f + 2 + 3 + V) := by
    rw [em₂]
    exact SpanBasisW.vecListAt_mono (hr₁.mono_mem fun c hc => by
      rw [hm₁ c (by omega), hx₁m c hc]) (by omega)
  have hr₂F : VecListAt w x₂.mem (x.mem (P₂ + 2)) C₂.rep (f + 2 + 3 + V) := by
    rw [em₂]
    exact SpanBasisW.vecListAt_mono (hr₂.mono_mem fun c hc => by
      rw [hm₁ c (by omega), hx₁m c hc]) (by omega)
  wram_call (VecCatW.exec hw (x₂.comap vbank) (V₁ := C₁.rep) (V₂ := C₂.rep)
      (f := f + 2 + 3 + V)
      (by show x₂.regs vFrontier = _; subst hx₂; wram_simp [hfr₁'])
      (by show VecListAt w x₂.mem (x₂.regs vP1) C₁.rep _
          rw [show x₂.regs vP1 = x.mem (P₁ + 2) by subst hx₂; wram_simp]; exact hr₁F)
      (by show VecListAt w x₂.mem (x₂.regs vP2) C₂.rep _
          rw [show x₂.regs vP2 = x.mem (P₂ + 2) by subst hx₂; wram_simp]; exact hr₂F)
      (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₂ ⟨⟨hres₂, hcat₂, hfr₂, hmem₂, -, -⟩, hout₂⟩
  rw [hV] at hfr₂
  have hres₂' : y₂.regs vRes = f + 2 + 3 + V := hres₂
  have hfr₂' : y₂.regs vFrontier = f + 2 + 3 + V + V := hfr₂
  have hcat₂' : VecListAt w y₂.mem (f + 2 + 3 + V) (Fin.append C₁.rep C₂.rep)
      (f + 2 + 3 + V + V) := hfr₂ ▸ hcat₂
  have k₂ : ∀ r : Fin 56, 17 ≤ r.val → y₂.regs r = x₂.regs r :=
    fun r hr => hout₂ r (natBank_ne _ hr)
  have j₂ : ∀ r : Fin 56, 17 ≤ r.val → r ≠ a → r ≠ srcp → r ≠ frontier →
      x₂.regs r = x₁.regs r := by
    intro r hr h₁ h₂ h₃
    have n₁ : r ≠ vP1 := Fin.ne_of_val_ne (by simp; omega)
    have n₂ : r ≠ vP2 := Fin.ne_of_val_ne (by simp; omega)
    have n₃ : r ≠ vFrontier := Fin.ne_of_val_ne (by simp; omega)
    have : x₂.regs r = y₁.regs r := by subst hx₂; wram_simp
    rw [this, k₁ r hr]
  have x₂src : x₂.regs srcp = f + 2 + 3 := by subst hx₂; wram_simp [hres₁']
  have hm₂ : ∀ c < f + 2 + 3 + V, y₂.mem c = y₁.mem c := fun c hc => by rw [hmem₂ c hc, em₂]
  have hmx : ∀ c < f + 2 + 3, y₂.mem c = x₁.mem c := fun c hc => by
    rw [hm₂ c (by omega), hm₁ c hc]
  have r₂ : ∀ r : Fin 56, 17 ≤ r.val → r ≠ a → r ≠ srcp → r ≠ frontier →
      y₂.regs r = x₁.regs r := fun r hr h₁ h₂ h₃ => by rw [k₂ r hr, j₂ r hr h₁ h₂ h₃]
  wram_exec [hres₂', hfr₂']
  refine ⟨by wram_simp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    by wram_simp, fun c hc => ?_, ?_, ?_, ?_, ?_⟩
  · wram_simp; rw [r₂ pc1 (by decide) (by decide) (by decide) (by decide), x₁pc1]
  · wram_simp; rw [r₂ pc2 (by decide) (by decide) (by decide) (by decide), x₁pc2]
  · wram_simp; rw [r₂ one (by decide) (by decide) (by decide) (by decide), x₁one]
  · wram_simp; rw [r₂ two (by decide) (by decide) (by decide) (by decide), x₁two]
  · wram_simp; rw [r₂ three (by decide) (by decide) (by decide) (by decide), x₁three]
  · wram_simp; rw [r₂ zero (by decide) (by decide) (by decide) (by decide), x₁zero]
  · wram_simp; rw [r₂ z0 (by decide) (by decide) (by decide) (by decide), x₁z0]
  · wram_simp; rw [r₂ z1 (by decide) (by decide) (by decide) (by decide), x₁z1]
  · wram_simp; rw [r₂ d1 (by decide) (by decide) (by decide) (by decide), x₁d1]
  · wram_simp; rw [r₂ d2 (by decide) (by decide) (by decide) (by decide), x₁d2]
  · wram_simp; rw [r₂ dsum (by decide) (by decide) (by decide) (by decide), x₁ds]
  · wram_simp; rw [k₂ srcp (by decide), x₂src]
  · wram_simp; rw [hmx c (by omega), hx₁m c hc]
  · wram_simp
    refine CosetOps.intAt_zero_cells ?_ ?_ (by omega)
    · rw [hmx f (by omega), hZ0.1]
    · rw [hmx (f + 1) (by omega), hZ0.2]
  · wram_simp
    refine CosetOps.intAt_one_cells hw ?_ ?_ ?_ (by omega)
    · rw [hmx _ (by omega), hZ1.1]
    · rw [hmx _ (by omega), hZ1.2.1]
    · rw [hmx _ (by omega), hZ1.2.2]
  · wram_simp
    exact SpanBasisW.vecListAt_mono (hcat₁'.mono_mem fun c hc => hm₂ c hc) (by omega)
  · wram_simp
    exact hcat₂'

/-- **The orthogonal product of two compact cosets** (refines `CosetF.prod`). For `w ≥ 2` and
cosets `C₁`, `C₂` at `pc1`, `pc2` (`CosetAt`) below the frontier `f`, with
`f + alloc C₁.d C₂.d (|C₁.gens| + |C₂.gens|)` fitting a word, the program writes the record of
`C₁.prod C₂` in `[f, frontier)` and leaves its address in `res`: shared integers `0` and `1`, the
concatenated bases and representative images (`VecCatW`, vectors shared), the tables of the
block-diagonal generators `diag(g, 1)` and `diag(1, g)` (`BlocksW`, entries shared), and their list.
It runs within `time C₁.d C₂.d |C₁.gens| |C₂.gens|` instructions and sets the frontier to
`f + alloc C₁.d C₂.d (|C₁.gens| + |C₂.gens|)`. Memory below `f` and `pc1`, `pc2` are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 56) {n n' : ℕ} {C₁ C₂ : CosetF n n'} {f : ℕ}
    (hf : x.regs frontier = f) (hC₁ : CosetAt w x.mem (x.regs pc1) C₁ f)
    (hC₂ : CosetAt w x.mem (x.regs pc2) C₂ f)
    (hfit : Fits w (f + alloc C₁.d C₂.d (C₁.gens.length + C₂.gens.length))) :
    ∃ y, ExecWithin w program x y (time C₁.d C₂.d C₁.gens.length C₂.gens.length) ∧
      f ≤ y.regs res ∧ CosetAt w y.mem (y.regs res) (C₁.prod C₂) (y.regs frontier) ∧
      y.regs frontier = f + alloc C₁.d C₂.d (C₁.gens.length + C₂.gens.length) ∧
      (∀ c < f, y.mem c = x.mem c) ∧ y.regs pc1 = x.regs pc1 ∧ y.regs pc2 = x.regs pc2 := by
  obtain ⟨P₁, hP₁⟩ : ∃ p, x.regs pc1 = p := ⟨_, rfl⟩
  obtain ⟨P₂, hP₂⟩ : ∃ p, x.regs pc2 = p := ⟨_, rfl⟩
  rw [hP₁] at hC₁
  rw [hP₂] at hC₂
  obtain ⟨m, hm⟩ : ∃ m, C₁.gens.length + C₂.gens.length = m := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V, VecCatW.alloc C₁.d C₂.d = V := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, BlockW.alloc (C₁.d + C₂.d) = A := ⟨_, rfl⟩
  have hal : alloc C₁.d C₂.d m = 5 + 2 * V + m * A + (1 + m) + 4 := by rw [← hV, ← hA]; rfl
  rw [hm, hal] at hfit
  obtain ⟨y₁, hy₁, y₁fr, y₁pc1, y₁pc2, y₁one, y₁two, y₁three, y₁zero, y₁z0, y₁z1, y₁d1, y₁d2,
    y₁ds, y₁src, y₁rep, y₁mem, hZ0, hZ1, hcat₁, hcat₂⟩ :=
    front_exec hw x hf hP₁ hP₂ hC₁ hC₂ hV (hfit.of_le (by omega))
  have hC₁' : CosetAt w y₁.mem P₁ C₁ f := hC₁.mono_mem y₁mem
  have hC₂' : CosetAt w y₁.mem P₂ C₂ f := hC₂.mono_mem y₁mem
  obtain ⟨z, hz, hGL, hL, hfrz, hmz, hdsz, honez, hsrcz, hrepz, hpc1z, hpc2z⟩ :=
    gensPart_exec hw y₁ (C₁ := C₁) (C₂ := C₂) (F₀ := f + 5 + V + V) (f := f) (Z := f)
      (P₁ := P₁) (P₂ := P₂) y₁fr y₁pc1 y₁pc2 y₁one y₁two y₁three y₁zero y₁z0 y₁z1 y₁d1 y₁d2
      y₁ds hC₁' hC₂' (by omega) (hZ0.mono (by omega)) (hZ1.mono (by omega))
      (hfit.of_le (by rw [hm, hA]; omega))
  rw [hm, hA] at hL
  rw [hm] at hfrz
  obtain ⟨R, hR⟩ : ∃ R, z.regs frontier = R := ⟨_, rfl⟩
  obtain ⟨Lz, hLz⟩ : ∃ L', z.regs L = L' := ⟨_, rfl⟩
  rw [hR, hLz] at hGL
  rw [hR, hLz] at hfrz
  rw [hLz] at hL
  obtain ⟨z', hz', hres', hfr', hmem', hregs'⟩ := tail_exec z (R := R) (D := C₁.d + C₂.d)
    (S₁ := f + 5) (S₂ := f + 5 + V) (L₀ := Lz) hR (by rw [hdsz, y₁ds]) (by rw [honez, y₁one])
    (by rw [hsrcz, y₁src]) (by rw [hrepz, y₁rep]) hLz (hfit.of_le (by omega))
  have hzm : ∀ c < R, z'.mem c = z.mem c := fun c hc => by
    rw [hmem', Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
  have hR0 : z'.mem R = C₁.d + C₂.d := by
    rw [hmem', Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), Function.update_self]
  have hR1 : z'.mem (R + 1) = f + 5 := by
    rw [hmem', Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_self]
  have hR2 : z'.mem (R + 2) = f + 5 + V := by
    rw [hmem', Function.update_of_ne (by omega), Function.update_self]
  have hR3 : z'.mem (R + 3) = Lz := by rw [hmem', Function.update_self]
  unfold program
  refine WP.exists_execWithin (WP.seq (WP.of_execWithin hy₁ (WP.seq (WP.of_execWithin hz
    (WP.of_execWithin hz' ⟨by unfold time; omega, by rw [hres']; omega, ?_,
      by rw [hfr', hm, hal]; omega,
      fun c hc => by rw [hzm c (by omega), hmz c (by omega), y₁mem c hc],
      by rw [hregs' pc1 (by decide) (by decide) (by decide), hpc1z, y₁pc1, hP₁],
      by rw [hregs' pc2 (by decide) (by decide) (by decide), hpc2z, y₁pc2, hP₂]⟩)))))
  rw [hres', hfr']
  refine ⟨le_rfl, hR0, ?_, ?_, ?_⟩
  · rw [hR1]
    exact SpanBasisW.vecListAt_mono (hcat₁.mono_mem fun c hc => by
      rw [hzm c (by omega), hmz c (by omega)]) (by omega)
  · rw [hR2]
    exact SpanBasisW.vecListAt_mono (hcat₂.mono_mem fun c hc => by
      rw [hzm c (by omega), hmz c (by omega)]) (by omega)
  · rw [hR3]
    exact (hGL.mono_mem fun c hc => hzm c hc).mono (by omega)

/-- **`CosetF.prod` on renamed registers.** -/
theorem exec_rename {r w : ℕ} (gr : Fin 56 → Fin r) (hgr : gr.Injective) (hw : 2 ≤ w)
    (x : Data r) {n n' : ℕ} {C₁ C₂ : CosetF n n'} {f : ℕ} (hf : x.regs (gr frontier) = f)
    (hC₁ : CosetAt w x.mem (x.regs (gr pc1)) C₁ f) (hC₂ : CosetAt w x.mem (x.regs (gr pc2)) C₂ f)
    (hfit : Fits w (f + alloc C₁.d C₂.d (C₁.gens.length + C₂.gens.length))) :
    ∃ y, ExecWithin w (program.rename gr) x y (time C₁.d C₂.d C₁.gens.length C₂.gens.length) ∧
      f ≤ y.regs (gr res) ∧ CosetAt w y.mem (y.regs (gr res)) (C₁.prod C₂) (y.regs (gr frontier)) ∧
      y.regs (gr frontier) = f + alloc C₁.d C₂.d (C₁.gens.length + C₂.gens.length) ∧
      (∀ c < f, y.mem c = x.mem c) ∧ y.regs (gr pc1) = x.regs (gr pc1) ∧
      y.regs (gr pc2) = x.regs (gr pc2) ∧ ∀ j, (∀ k, gr k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩, hframe⟩ :=
    ExecWithin.rename_post hgr (exec hw (x.comap gr) hf hC₁ hC₂ hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, hframe⟩

end ProdW

end SingleExponentialLIP.WordRAM

namespace SingleExponentialLIP.WordRAM

namespace ProdW

/-- **Closed form of `time`.** `ProdW.time d₁ d₂ m₁ m₂ ≤ 200 (m₁ + m₂ + 1) (d₁ + d₂ + 1)²`. -/
theorem time_le (d₁ d₂ m₁ m₂ : ℕ) :
    time d₁ d₂ m₁ m₂ ≤ 200 * (m₁ + m₂ + 1) * (d₁ + d₂ + 1) ^ 2 := by
  unfold time gensTime BlocksW.time BlockW.time VecCatW.time
  nlinarith [Nat.zero_le (m₁ * ((d₁ + d₂) * (d₁ + d₂))), Nat.zero_le (m₂ * ((d₁ + d₂) * (d₁ + d₂))),
    Nat.zero_le (m₁ * (d₁ + d₂)), Nat.zero_le (m₂ * (d₁ + d₂))]

/-- **Closed form of `alloc`.** `ProdW.alloc d₁ d₂ m ≤ 20 (m + 1) (d₁ + d₂ + 1)²`. -/
theorem alloc_le (d₁ d₂ m : ℕ) : alloc d₁ d₂ m ≤ 20 * (m + 1) * (d₁ + d₂ + 1) ^ 2 := by
  unfold alloc VecCatW.alloc BlockW.alloc
  nlinarith [Nat.zero_le (m * ((d₁ + d₂) * (d₁ + d₂))), Nat.zero_le (m * (d₁ + d₂))]

end ProdW

end SingleExponentialLIP.WordRAM

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword Cslib.LinearAlgebra
open scoped Matrix

/-! ### Level F: rebasing in terms of the computed matrices -/

namespace CosetOps

open Algorithm

variable {d : ℕ}

/-- The columns of a square rational matrix. -/
def colsOf (M : Matrix (Fin d) (Fin d) ℚ) : Fin d → Vec d := fun i l => M l i

/-- Combinations of the columns of `M` with the columns of `N` as coefficients are the columns of
`M N`. -/
theorem sum_smul_colsOf (M N : Matrix (Fin d) (Fin d) ℚ) :
    (fun i => ∑ k, colsOf N i k • colsOf M k) = colsOf (M * N) := by
  funext i l
  simp only [colsOf, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

/-- `colComb` of the columns of `M` by `N` gives the columns of `M N`. -/
theorem colComb_colsOf (M N : Matrix (Fin d) (Fin d) ℚ) :
    colComb (colsOf M) N = colsOf (M * N) := by
  funext i l
  simp only [colComb, colsOf, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

/-- A matrix is determined by its columns. -/
theorem colsOf_injective : Function.Injective (colsOf (d := d)) := by
  intro M N h
  ext l i
  exact congrFun (congrFun h i) l

/-- The solution lists given by the columns of `M` have the matrix `M`. -/
theorem solMat_ofFn_colsOf (M : Matrix (Fin d) (Fin d) ℚ) :
    solMat (fun i => List.ofFn (colsOf M i)) = M := by
  ext k i
  simp only [solMat, Matrix.of_apply]
  exact ofFn_getD (colsOf M i) k

/-- The columns of an integer matrix, as rational vectors. -/
theorem colsOf_ratMat (g : Matrix (Fin d) (Fin d) ℤ) :
    colsOf (ratMat g) = fun i l : Fin d => ((g l i : ℤ) : ℚ) := rfl

/-- The columns of an invertible integer matrix are independent. -/
theorem linearIndependent_colsOf_gl (g : GL (Fin d) ℤ) :
    LinearIndependent ℚ (colsOf (ratMat g.1)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have h0 : ratMat g.1 *ᵥ c = 0 := by
    funext l
    have := congrFun hc l
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, colsOf, Pi.zero_apply] at this
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
    rw [← this]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  have e : c = ratMat g⁻¹.1 *ᵥ (ratMat g.1 *ᵥ c) := by
    rw [Matrix.mulVec_mulVec, ← ratMat_mul, Units.inv_mul, ratMat_one, Matrix.one_mulVec]
  intro i
  rw [e, h0, Matrix.mulVec_zero]
  rfl

/-- The systems for the columns of `g⁻¹ P` in the columns of `g` are solvable. -/
theorem isSome_inv_sol (g : GL (Fin d) ℤ) (P : Matrix (Fin d) (Fin d) ℚ) (i : Fin d) :
    (ratSolve (coordSys (colsOf (ratMat g.1)) (colsOf P i))).solution.isSome := by
  by_contra h
  have hn : (ratSolve (coordSys (colsOf (ratMat g.1)) (colsOf P i))).solution = none :=
    Option.not_isSome_iff_eq_none.1 h
  have hc : coordsIn (colsOf (ratMat g.1)) (colsOf P i) = none := by
    rw [coordsIn_eq_map_solution, hn]
    rfl
  refine (coordsIn_eq_none_iff.1 hc) ⟨fun k => (ratMat g⁻¹.1 * P) k i, ?_⟩
  have e := congrFun (colComb_colsOf (ratMat g.1) (ratMat g⁻¹.1 * P)) i
  rw [← Matrix.mul_assoc, ← ratMat_mul, Units.mul_inv, ratMat_one, Matrix.one_mul] at e
  exact e

/-- **The coordinates of the columns of `P` in the columns of `g`** are the columns of `g⁻¹ P`. -/
theorem solMat_inv_mul (g : GL (Fin d) ℤ) (P : Matrix (Fin d) (Fin d) ℚ) {t : Fin d → List ℚ}
    (ht : ∀ i, (ratSolve (coordSys (colsOf (ratMat g.1)) (colsOf P i))).solution = some (t i)) :
    solMat t = ratMat g⁻¹.1 * P := by
  have h1 := relMatQ_eq_some_of_solutions ht
  have h2 := (relMatQ_eq_some_iff (linearIndependent_colsOf_gl g)).1 h1
  rw [colComb_colsOf] at h2
  have h3 : ratMat g.1 * solMat t = P := colsOf_injective h2
  calc solMat t = ratMat g⁻¹.1 * (ratMat g.1 * solMat t) := by
        rw [← Matrix.mul_assoc, ← ratMat_mul, Units.inv_mul, ratMat_one, Matrix.one_mul]
    _ = ratMat g⁻¹.1 * P := by rw [h3]

/-- `conjGL?` fails when `P' g P` is not integral. -/
theorem conjGL?_eq_none_of_left {P P' : Matrix (Fin d) (Fin d) ℚ} {g : GL (Fin d) ℤ}
    (h : intMat? (P' * ratMat g.1 * P) = none) : conjGL? P P' g = none := by
  unfold conjGL?
  rw [h]

/-- `conjGL?` fails when `P' g⁻¹ P` is not integral. -/
theorem conjGL?_eq_none_of_right {P P' : Matrix (Fin d) (Fin d) ℚ} {g : GL (Fin d) ℤ}
    (h : intMat? (P' * ratMat g⁻¹.1 * P) = none) : conjGL? P P' g = none := by
  unfold conjGL?
  rw [h]
  cases intMat? (P' * ratMat g.1 * P) <;> rfl

/-- With integral `A = P' g P` and `A' = P' g⁻¹ P`, `conjGL?` tests `A A' = 1`. -/
theorem conjGL?_of_some {P P' : Matrix (Fin d) (Fin d) ℚ} {g : GL (Fin d) ℤ}
    {A A' : Matrix (Fin d) (Fin d) ℤ} (hA : intMat? (P' * ratMat g.1 * P) = some A)
    (hA' : intMat? (P' * ratMat g⁻¹.1 * P) = some A') :
    conjGL? P P' g = if h : A * A' = 1 then some (glOfInv A A' h) else none := by
  unfold conjGL?
  rw [hA, hA']

/-- **`conjGL?` from the two computed matrices** (as solution lists `s₁`, `s₂`, the form used by
the tests of `RelGLW`): it succeeds exactly when both are integral and inverse to each other. -/
theorem conjGL?_isSome_iff_sol {P P' : Matrix (Fin d) (Fin d) ℚ} {g : GL (Fin d) ℤ}
    {s₁ s₂ : Fin d → List ℚ} (h₁ : solMat s₁ = P' * ratMat g.1 * P)
    (h₂ : solMat s₂ = P' * ratMat g⁻¹.1 * P) :
    (conjGL? P P' g).isSome ↔ (∀ k i, (solMat s₁ k i).den = 1) ∧
      (∀ k i, (solMat s₂ k i).den = 1) ∧ solMat s₁ * solMat s₂ = 1 := by
  by_cases hi : ∀ k i, (solMat s₁ k i).den = 1
  · by_cases hi' : ∀ k i, (solMat s₂ k i).den = 1
    · have hA : intMat? (P' * ratMat g.1 * P) = some (solNumMat s₁) := by
        rw [← h₁]; exact intMat?_eq_some_of_den hi
      have hA' : intMat? (P' * ratMat g⁻¹.1 * P) = some (solNumMat s₂) := by
        rw [← h₂]; exact intMat?_eq_some_of_den hi'
      rw [conjGL?_of_some hA hA']
      have key : solNumMat s₁ * solNumMat s₂ = 1 ↔ solMat s₁ * solMat s₂ = 1 := by
        rw [int_mul_eq_one_iff_rat, ← solMat_eq_map_of_den hi, ← solMat_eq_map_of_den hi']
      by_cases hm : solNumMat s₁ * solNumMat s₂ = 1
      · rw [dite_eq_left hm]
        exact ⟨fun _ => ⟨hi, hi', key.1 hm⟩, fun _ => rfl⟩
      · rw [dite_eq_right hm]
        exact ⟨fun h => absurd h (by simp), fun h => absurd (key.2 h.2.2) hm⟩
    · obtain ⟨k, i, hki⟩ : ∃ k i, (solMat s₂ k i).den ≠ 1 := by
        by_contra hc
        push Not at hc
        exact hi' hc
      have hn : intMat? (P' * ratMat g⁻¹.1 * P) = none := by
        rw [← h₂]; exact intMat?_eq_none_of_den k i hki
      rw [conjGL?_eq_none_of_right hn]
      exact ⟨fun h => absurd h (by simp), fun h => absurd h.2.1 hi'⟩
  · obtain ⟨k, i, hki⟩ : ∃ k i, (solMat s₁ k i).den ≠ 1 := by
      by_contra hc
      push Not at hc
      exact hi hc
    have hn : intMat? (P' * ratMat g.1 * P) = none := by
      rw [← h₁]; exact intMat?_eq_none_of_den k i hki
    rw [conjGL?_eq_none_of_left hn]
    exact ⟨fun h => absurd h (by simp), fun h => absurd h.1 hi⟩

/-- **The matrix returned by `conjGL?`** is the matrix of numerators of `P' g P`. -/
theorem conjGL?_val_sol {P P' : Matrix (Fin d) (Fin d) ℚ} {g : GL (Fin d) ℤ}
    {s₁ s₂ : Fin d → List ℚ} (h₁ : solMat s₁ = P' * ratMat g.1 * P)
    (h₂ : solMat s₂ = P' * ratMat g⁻¹.1 * P) {A : GL (Fin d) ℤ} (hA : conjGL? P P' g = some A) :
    A.1 = solNumMat s₁ := by
  have hsome : (conjGL? P P' g).isSome := by rw [hA]; rfl
  obtain ⟨hi, hi', -⟩ := (conjGL?_isSome_iff_sol h₁ h₂).1 hsome
  have hA₁ : intMat? (P' * ratMat g.1 * P) = some (solNumMat s₁) := by
    rw [← h₁]; exact intMat?_eq_some_of_den hi
  have hA₂ : intMat? (P' * ratMat g⁻¹.1 * P) = some (solNumMat s₂) := by
    rw [← h₂]; exact intMat?_eq_some_of_den hi'
  rw [conjGL?_of_some hA₁ hA₂] at hA
  split_ifs at hA with hm
  cases hA
  rfl

/-- `rebase` fails when a vector of the new basis is outside the span of the old one. -/
theorem rebase_eq_none_of_left {n n' : ℕ} {C : CosetF n n'} {src' : Fin C.d → Vec n}
    (h : ¬ ∀ j : Fin C.d, (ratSolve (coordSys C.src (src' j))).solution.isSome) :
    C.rebase src' = none := by
  obtain ⟨j, hj⟩ := not_forall.1 h
  have hn := Option.not_isSome_iff_eq_none.1 hj
  unfold CosetF.rebase
  rw [relMatQ_eq_none_of_solution j hn]

/-- `rebase` fails when a vector of the old basis is outside the span of the new one. -/
theorem rebase_eq_none_of_right {n n' : ℕ} {C : CosetF n n'} {src' : Fin C.d → Vec n}
    (h : ¬ ∀ j : Fin C.d, (ratSolve (coordSys src' (C.src j))).solution.isSome) :
    C.rebase src' = none := by
  obtain ⟨j, hj⟩ := not_forall.1 h
  have hn := Option.not_isSome_iff_eq_none.1 hj
  unfold CosetF.rebase
  rw [relMatQ_eq_none_of_solution j hn]
  cases relMatQ C.src src' <;> rfl

/-- **`rebase` from the solved systems.** -/
theorem rebase_eq_of_sols {n n' : ℕ} {C : CosetF n n'} {src' : Fin C.d → Vec n}
    {s s' : Fin C.d → List ℚ} (hs : ∀ i, (ratSolve (coordSys C.src (src' i))).solution = some (s i))
    (hs' : ∀ i, (ratSolve (coordSys src' (C.src i))).solution = some (s' i)) :
    C.rebase src' = if C.gens.all (fun g => (conjGL? (solMat s) (solMat s') g).isSome) then
      some ⟨C.d, src', colComb C.rep (solMat s), C.gens.filterMap (conjGL? (solMat s) (solMat s'))⟩
    else none := by
  unfold CosetF.rebase
  rw [relMatQ_eq_some_of_solutions hs, relMatQ_eq_some_of_solutions hs']

/-- A rational of at most `β` bits has numerator and denominator at most `2 ^ β`. -/
theorem num_den_le_of_ratBits {q : ℚ} {β : ℕ} (h : ratBits q ≤ β) :
    q.num.natAbs ≤ 2 ^ β ∧ q.den ≤ 2 ^ β := by
  unfold ratBits at h
  constructor
  · exact (Nat.lt_pow_succ_log_self (by norm_num) _).le.trans
      (Nat.pow_le_pow_right (by norm_num) (by omega))
  · exact (Nat.lt_pow_succ_log_self (by norm_num) _).le.trans
      (Nat.pow_le_pow_right (by norm_num) (by omega))

/-- **Sizes of linear combinations**: the entries of `Σ_j c j • V j` have at most `4 β n + 3`
bits for entries of at most `β` bits (`RatVec.sizes_dotPrefix`). -/
theorem ratBits_sum_smul_le {w : ℕ} (hw : 2 ≤ w) {k n : ℕ} {V : Fin n → Fin k → ℚ}
    {c : Fin n → ℚ} {β : ℕ} (hV : ∀ j i, ratBits (V j i) ≤ β) (hc : ∀ j, ratBits (c j) ≤ β)
    (i : Fin k) : ratBits ((∑ j, c j • V j) i) ≤ 4 * β * n + 3 := by
  rw [LinComb.sum_smul_apply, ← RatVec.dotPrefix_full]
  exact (RatVec.sizes_dotPrefix hw le_rfl hc (fun j => (ratDigits_le_ratBits hw _).trans (hc j))
    (fun j => hV j i) (fun j => (ratDigits_le_ratBits hw _).trans (hV j i))).1

/-- The entries of the solutions of coordinate systems with entries of at most `b` bits have at
most `2 relK m d b` bits. -/
theorem ratBits_sol_le {m d : ℕ} {B : Fin d → Vec m} {y : Vec m} {b : ℕ}
    (hBb : ∀ k l, (B k l).num.natAbs ≤ 2 ^ b ∧ (B k l).den ≤ 2 ^ b)
    (hyb : ∀ l, (y l).num.natAbs ≤ 2 ^ b ∧ (y l).den ≤ 2 ^ b) {x : List ℚ}
    (hx : (ratSolve (coordSys B y)).solution = some x) (k : ℕ) :
    ratBits (x.getD k 0) ≤ 2 * relK m d b := by
  obtain ⟨h₁, h₂⟩ := coordSys_sol_bound hBb hyb hx k
  exact ratBits_le_of_le h₁ h₂

end CosetOps


/-! ### A list of vectors from a pointer array -/

namespace HeaderW

/-- Bank register `ArrayCopy.src`. -/
abbrev cSrc : Fin 14 := 0
/-- Bank register `ArrayCopy.dst`. -/
abbrev cDst : Fin 14 := 1
/-- Bank register `ArrayCopy.len`. -/
abbrev cLen : Fin 14 := 2
/-- The address of the pointer array (preserved). -/
abbrev pa : Fin 14 := 7
/-- The number of vectors (preserved). -/
abbrev nn : Fin 14 := 8
/-- Their length (preserved). -/
abbrev kk : Fin 14 := 9
/-- The frontier. -/
abbrev frontier : Fin 14 := 10
/-- The result: the address of the list, the initial frontier. -/
abbrev res : Fin 14 := 11
/-- Constant one. -/
abbrev one : Fin 14 := 12
/-- Constant two. -/
abbrev two : Fin 14 := 13

/-- The bank of `ArrayCopy`. -/
abbrev cbank : Fin 7 → Fin 14 := natBank (by norm_num)

/-- **A list of vectors from a pointer array**: the header `n, k` and the copied pointers. -/
def program : Code .standard 14 := ram[
  one ← #1; two ← #2; res ← frontier; *res ← nn; cSrc ← res + one; *cSrc ← kk;
  cSrc ← pa; cDst ← res + two; cLen ← nn; ⟪ArrayCopy.program.rename cbank⟫;
  cSrc ← res + two; frontier ← cSrc + nn ]

/-- The instruction bound. -/
def time (n : ℕ) : ℕ := 7 * n + 20

/-- **A list of vectors from a pointer array.** For `n` vectors `V i` of length `k` given by the
pointer array at `pa` (the cell `pa + i` points to `V i`, `VecAt`), below the frontier `f`, with
`n`, `k` in `nn`, `kk` and `f + 2 + n` fitting a word, the program writes the list `V`
(`VecListAt`, vectors shared) at `f`, leaves `f` in `res` and sets the frontier to `f + 2 + n`.
Memory below `f` and `pa`, `nn`, `kk` are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 14) {n k f : ℕ} {V : Fin n → Fin k → ℚ}
    (hf : x.regs frontier = f) (hn : x.regs nn = n) (hk : x.regs kk = k)
    (hpa : x.regs pa + n ≤ f) (hV : ∀ i : Fin n, VecAt w x.mem (x.mem (x.regs pa + i)) (V i) f)
    (hfit : Fits w (f + 2 + n)) :
    ∃ y, ExecWithin w program x y (time n) ∧ y.regs res = f ∧
      VecListAt w y.mem f V (y.regs frontier) ∧ y.regs frontier = f + 2 + n ∧
      (∀ c < f, y.mem c = x.mem c) ∧ y.regs pa = x.regs pa ∧ y.regs nn = n ∧ y.regs kk = k := by
  obtain ⟨Pa, hPa⟩ : ∃ p, x.regs pa = p := ⟨_, rfl⟩
  rw [hPa] at hpa hV
  have h1 : Fits w 1 := fits_one (by omega)
  have h2 : Fits w 2 := (fits_self w).of_le hw
  have hf1 : Fits w (f + 1) := hfit.of_le (by omega)
  have hf2 : Fits w (f + 2) := hfit.of_le (by omega)
  unfold program
  wram_exec [hf, hn, hk, hPa]
  refine WP.name fun y₁ hy₁ => ?_
  have e₁ : y₁.regs cSrc = Pa := by subst hy₁; wram_simp
  have e₂ : y₁.regs cDst = f + 2 := by subst hy₁; wram_simp
  have e₃ : y₁.regs cLen = n := by subst hy₁; wram_simp
  wram_call (arrayCopy_exec_vals (y₁.comap cbank) h1 e₁ e₂ e₃ (hfit.of_le (by omega))
      (hfit.of_le (by omega)) (by omega))
    renamed (natBank_injective _) with y₂ ⟨hm₂, hout₂⟩
  have k₂ : ∀ r : Fin 14, 7 ≤ r.val → y₂.regs r = y₁.regs r :=
    fun r hr => hout₂ r (natBank_ne _ hr)
  have y₂res : y₂.regs res = f := by rw [k₂ res (by decide)]; subst hy₁; wram_simp [hf]
  have y₂two : y₂.regs two = 2 := by rw [k₂ two (by decide)]; subst hy₁; wram_simp
  have y₂nn : y₂.regs nn = n := by rw [k₂ nn (by decide)]; subst hy₁; wram_simp [hn]
  have hy₁m : y₁.mem = Function.update (Function.update x.mem f n) (f + 1) k := by
    subst hy₁; wram_simp
  have mem_lt : ∀ c < f, y₂.mem c = x.mem c := by
    intro c hc
    rw [hm₂, ArrayCopy.copyPrefix_outside (by omega), hy₁m, Function.update_of_ne (by omega),
      Function.update_of_ne (by omega)]
  have cell₀ : y₂.mem f = n := by
    rw [hm₂, ArrayCopy.copyPrefix_outside (by omega), hy₁m, Function.update_of_ne (by omega),
      Function.update_self]
  have cell₁ : y₂.mem (f + 1) = k := by
    rw [hm₂, ArrayCopy.copyPrefix_outside (by omega), hy₁m, Function.update_self]
  have cells : ∀ j < n, y₂.mem (f + 2 + j) = x.mem (Pa + j) := by
    intro j hj
    rw [hm₂, ArrayCopy.copyPrefix_read hj, hy₁m, Function.update_of_ne (by omega),
      Function.update_of_ne (by omega)]
  wram_exec [y₂res, y₂two, y₂nn]
  refine ⟨by unfold time; omega, by wram_simp [y₂res], ?_, by wram_simp, fun c hc => ?_, ?_, ?_,
    ?_⟩
  · wram_simp
    refine ⟨by omega, cell₀, cell₁, fun j => ?_⟩
    rw [cells j j.2]
    exact RatVec.vecAt_mono ((hV j).mono_mem mem_lt) (by omega)
  · wram_simp [mem_lt c hc]
  · wram_simp
    rw [k₂ pa (by decide)]; subst hy₁; wram_simp [hPa]
  · wram_simp [y₂nn]
  · wram_simp
    rw [k₂ kk (by decide)]; subst hy₁; wram_simp [hk]

/-- **A list of vectors from a pointer array, on renamed registers.** -/
theorem exec_rename {r w : ℕ} (gr : Fin 14 → Fin r) (hgr : gr.Injective) (hw : 2 ≤ w)
    (x : Data r) {n k f : ℕ} {V : Fin n → Fin k → ℚ}
    (hf : x.regs (gr frontier) = f) (hn : x.regs (gr nn) = n) (hk : x.regs (gr kk) = k)
    (hpa : x.regs (gr pa) + n ≤ f)
    (hV : ∀ i : Fin n, VecAt w x.mem (x.mem (x.regs (gr pa) + i)) (V i) f)
    (hfit : Fits w (f + 2 + n)) :
    ∃ y, ExecWithin w (program.rename gr) x y (time n) ∧ y.regs (gr res) = f ∧
      VecListAt w y.mem f V (y.regs (gr frontier)) ∧ y.regs (gr frontier) = f + 2 + n ∧
      (∀ c < f, y.mem c = x.mem c) ∧ y.regs (gr pa) = x.regs (gr pa) ∧ y.regs (gr nn) = n ∧
      y.regs (gr kk) = k ∧ ∀ j, (∀ k, gr k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩, hframe⟩ :=
    ExecWithin.rename_post hgr (exec hw (x.comap gr) hf hn hk hpa hV hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, hframe⟩

end HeaderW


/-! ### The conjugate of one generator: `conjGL?` -/

namespace ConjW

open Algorithm CosetOps

/-- Bank register `ColsOfIntW.pu`. -/
abbrev cPu : Fin 192 := 0
/-- Bank register `ColsOfIntW.frontier`. -/
abbrev cFrontier : Fin 192 := 1
/-- Bank register `ColsOfIntW.res`. -/
abbrev cRes : Fin 192 := 2
/-- Bank register `ColCombW.pv`. -/
abbrev mPv : Fin 192 := 106
/-- Bank register `ColCombW.pm`. -/
abbrev mPm : Fin 192 := 107
/-- Bank register `ColCombW.ne`. -/
abbrev mNe : Fin 192 := 108
/-- Bank register `ColCombW.beta`. -/
abbrev mBeta : Fin 192 := 109
/-- Bank register `ColCombW.half`. -/
abbrev mHalf : Fin 192 := 110
/-- Bank register `ColCombW.frontier`. -/
abbrev mFrontier : Fin 192 := 111
/-- Bank register `ColCombW.res`. -/
abbrev mRes : Fin 192 := 112
/-- Bank register `CoordsW.pB`. -/
abbrev kPB : Fin 192 := 140
/-- Bank register `CoordsW.pY`. -/
abbrev kPY : Fin 192 := 141
/-- Bank register `CoordsW.beta`. -/
abbrev kBeta : Fin 192 := 142
/-- Bank register `CoordsW.half`. -/
abbrev kHalf : Fin 192 := 143
/-- Bank register `CoordsW.frontier`. -/
abbrev kFrontier : Fin 192 := 144
/-- Bank register `CoordsW.res`. -/
abbrev kRes : Fin 192 := 145
/-- Bank register `RelGLW.beta`. -/
abbrev qBeta : Fin 192 := 154
/-- Bank register `RelGLW.half`. -/
abbrev qHalf : Fin 192 := 155
/-- Bank register `RelGLW.frontier`. -/
abbrev qFrontier : Fin 192 := 156
/-- Bank register `RelGLW.flag`. -/
abbrev qFlag : Fin 192 := 157
/-- Bank register `RelGLW.res`. -/
abbrev qRes : Fin 192 := 158
/-- Bank register `RelGLW.P1`. -/
abbrev qP1 : Fin 192 := 159
/-- Bank register `RelGLW.P2`. -/
abbrev qP2 : Fin 192 := 161
/-- Bank register `RelGLW.dd`. -/
abbrev qDd : Fin 192 := 163
/-- Bank register `RelGLW.one`. -/
abbrev qOne : Fin 192 := 164
/-- Bank register `RelGLW.zero`. -/
abbrev qZero : Fin 192 := 165
/-- The pointer array of the columns of `P` (preserved). -/
abbrev pP1 : Fin 192 := 171
/-- The list of the columns of `P` (`VecListAt`; preserved). -/
abbrev pHP : Fin 192 := 172
/-- The list of the columns of `P'` (`VecListAt`; preserved). -/
abbrev pHQ : Fin 192 := 173
/-- The table of the generator `g` (`IntMatTableAt`; preserved). -/
abbrev pg : Fin 192 := 174
/-- The rank `d` (preserved). -/
abbrev dd : Fin 192 := 175
/-- The radix (preserved). -/
abbrev beta : Fin 192 := 176
/-- The half width `w / 2` (preserved). -/
abbrev half : Fin 192 := 177
/-- The frontier. -/
abbrev frontier : Fin 192 := 178
/-- Output: `1` if `conjGL? P P' g` is defined. -/
abbrev flag : Fin 192 := 179
/-- Output: the table of its matrix. -/
abbrev res : Fin 192 := 180
/-- The columns of `g`. -/
abbrev gk : Fin 192 := 181
/-- The columns of `g P`. -/
abbrev u1 : Fin 192 := 182
/-- The columns of `P' g P`. -/
abbrev w1 : Fin 192 := 183
/-- The pointer array of the columns of `g⁻¹ P`. -/
abbrev tt : Fin 192 := 184
/-- The columns of `P' g⁻¹ P`. -/
abbrev w2 : Fin 192 := 185
/-- Constant one. -/
abbrev one : Fin 192 := 186
/-- Constant zero. -/
abbrev zero : Fin 192 := 187
/-- Constant two. -/
abbrev two : Fin 192 := 188
/-- The list of vectors of a combination. -/
abbrev cv : Fin 192 := 189
/-- The coefficient pointers of a combination. -/
abbrev cm : Fin 192 := 190
/-- The result of a combination. -/
abbrev cres : Fin 192 := 191

/-- The bank of `ColsOfIntW`. -/
abbrev b16 : Fin 16 → Fin 192 := natBank (by norm_num)
/-- The bank of `ColCombW`. -/
abbrev b119 : Fin 119 → Fin 192 := natBank (by norm_num)
/-- The bank of `CoordsW`. -/
abbrev b152 : Fin 152 → Fin 192 := natBank (by norm_num)
/-- The bank of `RelGLW`. -/
abbrev b171 : Fin 171 → Fin 192 := natBank (by norm_num)

/-- The columns of `g` (`ColsOfIntW`). -/
def s1 : Code .standard 192 := ram[
  cPu ← pg; cFrontier ← frontier; ⟪ColsOfIntW.program.rename b16⟫; gk ← cRes;
  frontier ← cFrontier ]

/-- One combination `Σ_k c i k • V k` (`ColCombW`) of the list at `cv` with the coefficient
pointers at `cm`. -/
def comb : Code .standard 192 := ram[
  mPv ← cv; mPm ← cm; mNe ← dd; mBeta ← beta; mHalf ← half; mFrontier ← frontier;
  ⟪ColCombW.program.rename b119⟫; cres ← mRes; frontier ← mFrontier ]

/-- The coordinates of the columns of `P` in the columns of `g` (`CoordsW`): the columns of
`g⁻¹ P`. -/
def s4 : Code .standard 192 := ram[
  kPB ← gk; kPY ← pHP; kBeta ← beta; kHalf ← half; kFrontier ← frontier;
  ⟪CoordsW.program.rename b152⟫; tt ← kRes; frontier ← kFrontier ]

/-- The tests of `RelGLW` on `P' g P` and `P' g⁻¹ P`. -/
def s6 : Code .standard 192 := ram[
  qP1 ← w1 + two; qP2 ← w2 + two; qDd ← dd; qFrontier ← frontier; qBeta ← beta; qHalf ← half;
  qOne ← one; qZero ← zero; ⟪RelGLW.tail2.rename b171⟫; flag ← qFlag; res ← qRes;
  frontier ← qFrontier ]

/-- **`conjGL? P P' g`**: the columns of `g`, of `g P` and of `P' g P` (`ColCombW`), of `g⁻¹ P`
(`CoordsW`) and of `P' g⁻¹ P`, then the tests of `RelGLW`. -/
def program : Code .standard 192 := ram[
  one ← #1; zero ← #0; two ← #2; ⟪s1⟫;
  cv ← gk; cm ← pP1; ⟪comb⟫; u1 ← cres;
  cv ← pHQ; cm ← u1 + two; ⟪comb⟫; w1 ← cres;
  ⟪s4⟫;
  cv ← pHQ; cm ← tt; ⟪comb⟫; w2 ← cres;
  ⟪s6⟫ ]

/-- The bits of the entries of `g P`. -/
def bits1 (d β₀ : ℕ) : ℕ := 4 * β₀ * (d + 1) + 3
/-- The bits of the entries of `P' g P`. -/
def bits2 (d β₀ : ℕ) : ℕ := 4 * bits1 d β₀ * (d + 1) + 3
/-- The bits of the inputs of `P' g⁻¹ P`. -/
def bits3 (d β₀ : ℕ) : ℕ := max β₀ (2 * relK d d β₀)
/-- The bits of the entries of `P' g⁻¹ P`. -/
def bits4 (d β₀ : ℕ) : ℕ := 4 * bits3 d β₀ * (d + 1) + 3
/-- The bits of the entries tested. -/
def bitsT (d β₀ : ℕ) : ℕ := max (bits2 d β₀) (bits4 d β₀)

/-- The instruction bound, for rank `d` and entries of `P`, `P'`, `g` of at most `β₀` bits. -/
def time (d β₀ : ℕ) : ℕ :=
  ColsOfIntW.time d + ColCombW.time d d d β₀ + ColCombW.time d d d (bits1 d β₀) +
    CoordsW.time d d β₀ + ColCombW.time d d d (bits3 d β₀) +
    RelGLW.tail2Time d (bitsT d β₀) (bitsT d β₀) + 80

/-- The cells allocated. -/
def alloc (d β₀ : ℕ) : ℕ :=
  ColsOfIntW.alloc d + ColCombW.alloc d d d β₀ + ColCombW.alloc d d d (bits1 d β₀) +
    CoordsW.alloc d d β₀ + ColCombW.alloc d d d (bits3 d β₀) +
    RelGLW.tail2Alloc d (bitsT d β₀) (bitsT d β₀)

/-- **The columns of `g`.** -/
theorem s1_exec {w : ℕ} (hw : 2 ≤ w) (y : Data 192) {d f : ℕ} {g : Matrix (Fin d) (Fin d) ℤ}
    (hf : y.regs frontier = f) (hg : IntMatTableAt w y.mem (y.regs pg) g f)
    (hfit : Fits w (f + ColsOfIntW.alloc d)) :
    ∃ z, ExecWithin w s1 y z (ColsOfIntW.time d + 4) ∧ z.regs gk = f ∧
      VecListAt w z.mem f (colsOf (ratMat g)) (z.regs frontier) ∧
      z.regs frontier = f + ColsOfIntW.alloc d ∧ (∀ c < f, z.mem c = y.mem c) ∧
      ∀ r : Fin 192, 171 ≤ r.val → r ≠ gk → r ≠ frontier → z.regs r = y.regs r := by
  unfold s1
  wram_exec
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = y.mem := by subst hx₁; rfl
  wram_call (ColsOfIntW.exec hw (x₁.comap b16) (M := g) (f := f)
      (by show x₁.regs cFrontier = f; subst hx₁; wram_simp [hf])
      (by show IntMatTableAt w x₁.mem (x₁.regs cPu) g f
          rw [em₁, show x₁.regs cPu = y.regs pg by subst hx₁; wram_simp]; exact hg)
      hfit)
    renamed (natBank_injective _) with y₁ ⟨⟨hres₁, hcols₁, hfr₁, hmem₁, -⟩, hout₁⟩
  have hres₁' : y₁.regs cRes = f := hres₁
  have hfr₁' : y₁.regs cFrontier = f + ColsOfIntW.alloc d := hfr₁
  have hcols₁' : VecListAt w y₁.mem f (colsOf (ratMat g)) (f + ColsOfIntW.alloc d) :=
    hfr₁ ▸ hcols₁
  wram_exec [hres₁', hfr₁']
  refine ⟨by wram_simp, by wram_simp; exact hcols₁', by wram_simp,
    fun c hc => by wram_simp [hmem₁ c hc, em₁], fun r hr h₁ h₂ => ?_⟩
  wram_simp
  rw [hout₁ r (natBank_ne _ (by omega))]
  have n₁ : r ≠ cPu := Fin.ne_of_val_ne (by simp; omega)
  have n₂ : r ≠ cFrontier := Fin.ne_of_val_ne (by simp; omega)
  subst hx₁; wram_simp

/-- **One combination.** -/
theorem comb_exec {w : ℕ} (hw : 2 ≤ w) (y : Data 192) {d f β : ℕ} {V c : Fin d → Fin d → ℚ}
    (hf : y.regs frontier = f) (hdd : y.regs dd = d) (hbeta : y.regs beta = radix w)
    (hhalf : y.regs half = w / 2) (hV : VecListAt w y.mem (y.regs cv) V f)
    (hpm : y.regs cm + d ≤ f) (hc : ∀ i : Fin d, VecAt w y.mem (y.mem (y.regs cm + i)) (c i) f)
    (hVb : ∀ k j, ratBits (V k j) ≤ β) (hcb : ∀ i k, ratBits (c i k) ≤ β)
    (hfit : Fits w (f + ColCombW.alloc d d d β)) :
    ∃ z, ExecWithin w comb y z (ColCombW.time d d d β + 8) ∧ z.regs cres = f ∧
      VecListAt w z.mem f (fun i => ∑ k, c i k • V k) (z.regs frontier) ∧
      z.regs frontier ≤ f + ColCombW.alloc d d d β ∧ (∀ a < f, z.mem a = y.mem a) ∧
      ∀ r : Fin 192, 171 ≤ r.val → r ≠ cres → r ≠ frontier → z.regs r = y.regs r := by
  unfold comb
  wram_exec
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = y.mem := by subst hx₁; rfl
  wram_call (ColCombW.exec hw (x₁.comap b119) (V := V) (c := c) (f := f) (β := β)
      (by show x₁.regs mBeta = radix w; subst hx₁; wram_simp [hbeta])
      (by show x₁.regs mHalf = w / 2; subst hx₁; wram_simp [hhalf])
      (by show x₁.regs mFrontier = f; subst hx₁; wram_simp [hf])
      (by show x₁.regs mNe = d; subst hx₁; wram_simp [hdd])
      (by show VecListAt w x₁.mem (x₁.regs mPv) V f
          rw [em₁, show x₁.regs mPv = y.regs cv by subst hx₁; wram_simp]; exact hV)
      (by show x₁.regs mPm + d ≤ f
          rw [show x₁.regs mPm = y.regs cm by subst hx₁; wram_simp]; exact hpm)
      (fun i => by
        show VecAt w x₁.mem (x₁.mem (x₁.regs mPm + i)) (c i) f
        rw [em₁, show x₁.regs mPm = y.regs cm by subst hx₁; wram_simp]; exact hc i)
      hVb hcb hfit)
    renamed (natBank_injective _) with y₁ ⟨⟨hres₁, hV₁, -, hhi₁, hmem₁, -, -, -, -, -⟩, hout₁⟩
  have hres₁' : y₁.regs mRes = f := hres₁
  obtain ⟨F₁, hF₁⟩ : ∃ F, y₁.regs mFrontier = F := ⟨_, rfl⟩
  have hV₁' : VecListAt w y₁.mem f (fun i => ∑ k, c i k • V k) F₁ := hF₁ ▸ hV₁
  have hhi₁' : F₁ ≤ f + ColCombW.alloc d d d β := hF₁ ▸ hhi₁
  wram_exec [hres₁', hF₁]
  refine ⟨by wram_simp, by wram_simp; exact hV₁', by wram_simp; exact hhi₁',
    fun a ha => by wram_simp [hmem₁ a ha, em₁], fun r hr h₁ h₂ => ?_⟩
  wram_simp
  rw [hout₁ r (natBank_ne _ (by omega))]
  have n₁ : r ≠ mPv := Fin.ne_of_val_ne (by simp; omega)
  have n₂ : r ≠ mPm := Fin.ne_of_val_ne (by simp; omega)
  have n₃ : r ≠ mNe := Fin.ne_of_val_ne (by simp; omega)
  have n₄ : r ≠ mBeta := Fin.ne_of_val_ne (by simp; omega)
  have n₅ : r ≠ mHalf := Fin.ne_of_val_ne (by simp; omega)
  have n₆ : r ≠ mFrontier := Fin.ne_of_val_ne (by simp; omega)
  subst hx₁; wram_simp

/-- **The coordinates of the columns of `Y` in those of `B`.** -/
theorem s4_exec {w : ℕ} (hw : 2 ≤ w) (y : Data 192) {d f b : ℕ} {B Y : Fin d → Vec d}
    (hf : y.regs frontier = f) (hbeta : y.regs beta = radix w) (hhalf : y.regs half = w / 2)
    (hB : VecListAt w y.mem (y.regs gk) B f) (hY : VecListAt w y.mem (y.regs pHP) Y f)
    (hBb : ∀ k l, (B k l).num.natAbs ≤ 2 ^ b ∧ (B k l).den ≤ 2 ^ b)
    (hYb : ∀ j l, (Y j l).num.natAbs ≤ 2 ^ b ∧ (Y j l).den ≤ 2 ^ b)
    (hfit : Fits w (f + CoordsW.alloc d d b)) :
    ∃ z, ExecWithin w s4 y z (CoordsW.time d d b + 7) ∧
      (∀ j : Fin d, ∀ s, (ratSolve (coordSys B (Y j))).solution = some s →
        VecAt w z.mem (z.mem (z.regs tt + j)) (fun k : Fin d => s.getD k 0) (z.regs frontier)) ∧
      f ≤ z.regs tt ∧ z.regs tt + d ≤ z.regs frontier ∧
      z.regs frontier ≤ f + CoordsW.alloc d d b ∧ (∀ c < f, z.mem c = y.mem c) ∧
      ∀ r : Fin 192, 171 ≤ r.val → r ≠ tt → r ≠ frontier → z.regs r = y.regs r := by
  unfold s4
  wram_exec
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = y.mem := by subst hx₁; rfl
  wram_call (CoordsW.exec hw (x₁.comap b152) (B := B) (Y := Y) (f := f) (b := b)
      (by show x₁.regs kBeta = radix w; subst hx₁; wram_simp [hbeta])
      (by show x₁.regs kHalf = w / 2; subst hx₁; wram_simp [hhalf])
      (by show x₁.regs kFrontier = f; subst hx₁; wram_simp [hf])
      (by show VecListAt w x₁.mem (x₁.regs kPB) B f
          rw [em₁, show x₁.regs kPB = y.regs gk by subst hx₁; wram_simp]; exact hB)
      (by show VecListAt w x₁.mem (x₁.regs kPY) Y f
          rw [em₁, show x₁.regs kPY = y.regs pHP by subst hx₁; wram_simp]; exact hY)
      hBb hYb hfit)
    renamed (natBank_injective _) with y₁
      ⟨⟨-, hsol₁, hlo₁, hres₁, hhi₁, hmem₁, -, -, -, -⟩, hout₁⟩
  obtain ⟨T, hT⟩ : ∃ T, y₁.regs kRes = T := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁⟩ : ∃ F, y₁.regs kFrontier = F := ⟨_, rfl⟩
  have hsol₁' : ∀ j : Fin d, ∀ s, (ratSolve (coordSys B (Y j))).solution = some s →
      VecAt w y₁.mem (y₁.mem (T + j)) (fun k : Fin d => s.getD k 0) F₁ := by
    rw [← hT, ← hF₁]; exact hsol₁
  have hlo₁' : f ≤ T := by rw [← hT]; exact hlo₁
  have hres₁' : T + d ≤ F₁ := by rw [← hT, ← hF₁]; exact hres₁
  have hhi₁' : F₁ ≤ f + CoordsW.alloc d d b := by rw [← hF₁]; exact hhi₁
  wram_exec [hT, hF₁]
  refine ⟨fun j s hs => by wram_simp; exact hsol₁' j s hs, by wram_simp; omega,
    by wram_simp; omega, by wram_simp; omega, fun c hc => by wram_simp [hmem₁ c hc, em₁],
    fun r hr h₁ h₂ => ?_⟩
  wram_simp
  rw [hout₁ r (natBank_ne _ (by omega))]
  have n₁ : r ≠ kPB := Fin.ne_of_val_ne (by simp; omega)
  have n₂ : r ≠ kPY := Fin.ne_of_val_ne (by simp; omega)
  have n₃ : r ≠ kBeta := Fin.ne_of_val_ne (by simp; omega)
  have n₄ : r ≠ kHalf := Fin.ne_of_val_ne (by simp; omega)
  have n₅ : r ≠ kFrontier := Fin.ne_of_val_ne (by simp; omega)
  subst hx₁; wram_simp

/-- **The tests.** -/
theorem s6_exec {w : ℕ} (hw : 2 ≤ w) (y : Data 192) {d F W₁ W₂ β : ℕ} {s s' : Fin d → List ℚ}
    (hw1 : y.regs w1 = W₁) (hw2 : y.regs w2 = W₂) (hdd : y.regs dd = d)
    (hF : y.regs frontier = F) (hbeta : y.regs beta = radix w) (hhalf : y.regs half = w / 2)
    (hone : y.regs one = 1) (hzero : y.regs zero = 0) (htwo : y.regs two = 2)
    (hp1 : W₁ + 2 + d ≤ F) (hp2 : W₂ + 2 + d ≤ F)
    (hV1 : ∀ i : Fin d, VecAt w y.mem (y.mem (W₁ + 2 + i)) (fun k : Fin d => (s i).getD k 0) F)
    (hV2 : ∀ i : Fin d, VecAt w y.mem (y.mem (W₂ + 2 + i)) (fun k : Fin d => (s' i).getD k 0) F)
    (hb : ∀ k l, ratBits (solMat s k l) ≤ β) (hb' : ∀ l i, ratBits (solMat s' l i) ≤ β)
    (hfit : Fits w (F + RelGLW.tail2Alloc d β β)) :
    ∃ z, ExecWithin w s6 y z (RelGLW.tail2Time d β β + 12) ∧
      z.regs flag = (if (∀ k i, (solMat s k i).den = 1) ∧ (∀ k i, (solMat s' k i).den = 1) ∧
        solMat s * solMat s' = 1 then 1 else 0) ∧
      IntMatTableAt w z.mem (z.regs res) (solNumMat s) (z.regs frontier) ∧
      F ≤ z.regs frontier ∧ z.regs frontier ≤ F + RelGLW.tail2Alloc d β β ∧
      (∀ c < F, z.mem c = y.mem c) ∧
      ∀ r : Fin 192, 171 ≤ r.val → r ≠ flag → r ≠ res → r ≠ frontier → z.regs r = y.regs r := by
  have hf2 : Fits w (W₁ + 2) := hfit.of_le (by omega)
  have hf3 : Fits w (W₂ + 2) := hfit.of_le (by omega)
  unfold s6
  wram_exec [hw1, hw2, htwo]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = y.mem := by subst hx₁; rfl
  wram_call (RelGLW.tail2_exec hw (x₁.comap b171) (d := d) (s := s) (s' := s') (F := F)
      (P₁ := W₁ + 2) (P₂ := W₂ + 2) (β := β) (ℓ := β)
      (by show x₁.regs qP1 = _; subst hx₁; wram_simp)
      (by show x₁.regs qP2 = _; subst hx₁; wram_simp)
      (by show x₁.regs qDd = d; subst hx₁; wram_simp [hdd])
      (by show x₁.regs qFrontier = F; subst hx₁; wram_simp [hF])
      (by show x₁.regs qBeta = radix w; subst hx₁; wram_simp [hbeta])
      (by show x₁.regs qHalf = w / 2; subst hx₁; wram_simp [hhalf])
      (by show x₁.regs qOne = 1; subst hx₁; wram_simp [hone])
      (by show x₁.regs qZero = 0; subst hx₁; wram_simp [hzero])
      (by omega) (by omega)
      (fun i => by show VecAt w x₁.mem (x₁.mem (W₁ + 2 + i)) _ F; rw [em₁]; exact hV1 i)
      (fun i => by show VecAt w x₁.mem (x₁.mem (W₂ + 2 + i)) _ F; rw [em₁]; exact hV2 i)
      hb (fun k l => (ratDigits_le_ratBits hw _).trans (hb k l))
      hb' (fun l i => (ratDigits_le_ratBits hw _).trans (hb' l i)) hfit)
    renamed (natBank_injective _) with y₁ ⟨⟨hfl₁, hA₁, hlo₁, hhi₁, hmem₁, -⟩, hout₁⟩
  obtain ⟨F₁, hF₁⟩ : ∃ F', y₁.regs qFrontier = F' := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R', y₁.regs qRes = R' := ⟨_, rfl⟩
  have hfl₁' : y₁.regs qFlag = (if (∀ k i, (solMat s k i).den = 1) ∧
      (∀ k i, (solMat s' k i).den = 1) ∧ solMat s * solMat s' = 1 then 1 else 0) := hfl₁
  have hA₁' : IntMatTableAt w y₁.mem R (solNumMat s) F₁ := by rw [← hR, ← hF₁]; exact hA₁
  have hlo₁' : F ≤ F₁ := hF₁ ▸ hlo₁
  have hhi₁' : F₁ ≤ F + RelGLW.tail2Alloc d β β := hF₁ ▸ hhi₁
  wram_exec [hfl₁', hR, hF₁]
  refine ⟨by wram_simp, by wram_simp; exact hA₁', by wram_simp; omega, by wram_simp; omega,
    fun c hc => by wram_simp [hmem₁ c hc, em₁], fun r hr h₁ h₂ h₃ => ?_⟩
  wram_simp
  rw [hout₁ r (natBank_ne _ (by omega))]
  have n₁ : r ≠ qP1 := Fin.ne_of_val_ne (by simp; omega)
  have n₂ : r ≠ qP2 := Fin.ne_of_val_ne (by simp; omega)
  have n₃ : r ≠ qDd := Fin.ne_of_val_ne (by simp; omega)
  have n₄ : r ≠ qFrontier := Fin.ne_of_val_ne (by simp; omega)
  have n₅ : r ≠ qBeta := Fin.ne_of_val_ne (by simp; omega)
  have n₆ : r ≠ qHalf := Fin.ne_of_val_ne (by simp; omega)
  have n₇ : r ≠ qOne := Fin.ne_of_val_ne (by simp; omega)
  have n₈ : r ≠ qZero := Fin.ne_of_val_ne (by simp; omega)
  subst hx₁; wram_simp


/-- The entries of a product of matrices with entries of at most `β` bits. -/
theorem ratBits_mul_le {w : ℕ} (hw : 2 ≤ w) {d : ℕ} {M N : Matrix (Fin d) (Fin d) ℚ} {β : ℕ}
    (hM : ∀ k i, ratBits (M k i) ≤ β) (hN : ∀ k i, ratBits (N k i) ≤ β) (k i : Fin d) :
    ratBits ((M * N) k i) ≤ 4 * β * (d + 1) + 3 := by
  have e : (M * N) k i = (∑ j, colsOf N i j • colsOf M j) k := by
    rw [show (∑ j, colsOf N i j • colsOf M j) = colsOf (M * N) i from
      congrFun (sum_smul_colsOf M N) i]
    rfl
  rw [e]
  have h : ratBits ((∑ j, colsOf N i j • colsOf M j) k) ≤ 4 * β * d + 3 :=
    ratBits_sum_smul_le hw (V := colsOf M) (c := colsOf N i) (fun j l => hM l j)
      (fun j => hN j i) k
  have : 4 * β * d ≤ 4 * β * (d + 1) := Nat.mul_le_mul_left _ (Nat.le_succ d)
  omega

set_option maxHeartbeats 4000000 in
/-- **The conjugate of a generator on the word RAM** (refines `conjGL?`). For `w ≥ 2`, the columns
of `P` given by the pointer array at `pP1` and as a list at `pHP`, the columns of `P'` as a list at
`pHQ` (`VecListAt`), the table of `g ∈ GL_d(ℤ)` at `pg` (`IntMatTableAt`), below the frontier `f`,
the rank `d` in `dd`, the radix in `beta`, `w / 2` in `half`, entries of `P`, `P'`, `g` of at most
`β₀` bits and `f + alloc d β₀` fitting a word, the program sets `flag` to `1` if `conjGL? P P' g`
is defined and to `0` otherwise, and in the first case leaves in `res` the address of the table of
its matrix, within `time d β₀` instructions. Memory below `f` and the input registers are
unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 192) {d f β₀ : ℕ}
    {P P' : Matrix (Fin d) (Fin d) ℚ} {g : GL (Fin d) ℤ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hdd : x.regs dd = d) (hP1 : x.regs pP1 + d ≤ f)
    (hPc : ∀ i : Fin d, VecAt w x.mem (x.mem (x.regs pP1 + i)) (colsOf P i) f)
    (hHP : VecListAt w x.mem (x.regs pHP) (colsOf P) f)
    (hHQ : VecListAt w x.mem (x.regs pHQ) (colsOf P') f)
    (hg : IntMatTableAt w x.mem (x.regs pg) g.1 f)
    (hPb : ∀ k i, ratBits (P k i) ≤ β₀) (hQb : ∀ k i, ratBits (P' k i) ≤ β₀)
    (hgb : ∀ k i, ratBits (g.1 k i : ℚ) ≤ β₀) (hfit : Fits w (f + alloc d β₀)) :
    ∃ y, ExecWithin w program x y (time d β₀) ∧
      y.regs flag = (if (conjGL? P P' g).isSome then 1 else 0) ∧
      (∀ A, conjGL? P P' g = some A → IntMatTableAt w y.mem (y.regs res) A.1 (y.regs frontier)) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc d β₀ ∧ (∀ c < f, y.mem c = x.mem c) ∧
      ∀ r : Fin 192, 171 ≤ r.val → r.val ≤ 177 → y.regs r = x.regs r := by
  obtain ⟨A₁, hA₁⟩ : ∃ A, ColsOfIntW.alloc d = A := ⟨_, rfl⟩
  obtain ⟨A₂, hA₂⟩ : ∃ A, ColCombW.alloc d d d β₀ = A := ⟨_, rfl⟩
  obtain ⟨A₃, hA₃⟩ : ∃ A, ColCombW.alloc d d d (bits1 d β₀) = A := ⟨_, rfl⟩
  obtain ⟨A₄, hA₄⟩ : ∃ A, CoordsW.alloc d d β₀ = A := ⟨_, rfl⟩
  obtain ⟨A₅, hA₅⟩ : ∃ A, ColCombW.alloc d d d (bits3 d β₀) = A := ⟨_, rfl⟩
  obtain ⟨A₆, hA₆⟩ : ∃ A, RelGLW.tail2Alloc d (bitsT d β₀) (bitsT d β₀) = A := ⟨_, rfl⟩
  have hal : alloc d β₀ = A₁ + A₂ + A₃ + A₄ + A₅ + A₆ := by
    rw [← hA₁, ← hA₂, ← hA₃, ← hA₄, ← hA₅, ← hA₆]; rfl
  rw [hal] at hfit
  have hb1 : β₀ ≤ bits1 d β₀ := by unfold bits1; nlinarith
  have hb3 : β₀ ≤ bits3 d β₀ := le_max_left _ _
  have h1 : Fits w 1 := fits_one (by omega)
  have h2 : Fits w 2 := (fits_self w).of_le hw
  unfold program
  wram_exec
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have r₁ : ∀ r : Fin 192, 171 ≤ r.val → r.val ≤ 185 → x₁.regs r = x.regs r := by
    intro r hr hr'
    have n₁ : r ≠ one := Fin.ne_of_val_ne (by simp; omega)
    have n₂ : r ≠ zero := Fin.ne_of_val_ne (by simp; omega)
    have n₃ : r ≠ two := Fin.ne_of_val_ne (by simp; omega)
    subst hx₁; wram_simp
  -- the columns of `g`
  obtain ⟨y₁, hy₁, y₁gk, hG₁, y₁fr, hm₁, hr₁⟩ := s1_exec hw x₁ (g := g.1) (f := f)
    (by rw [r₁ frontier (by decide) (by decide), hf])
    (by rw [em₁, r₁ pg (by decide) (by decide)]; exact hg) (hfit.of_le (by rw [hA₁]; omega))
  rw [hA₁] at y₁fr
  rw [y₁fr] at hG₁
  refine WP.of_execWithin hy₁ ?_
  have q₁ : ∀ r : Fin 192, 171 ≤ r.val → r.val ≤ 177 → r ≠ frontier → y₁.regs r = x.regs r :=
    fun r hr hr' h => by
      rw [hr₁ r hr (Fin.ne_of_val_ne (by simp; omega)) h, r₁ r hr (by omega)]
  have y₁pP1 : y₁.regs pP1 = x.regs pP1 := q₁ pP1 (by decide) (by decide) (by decide)
  wram_exec [y₁gk, y₁pP1]
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
  have m₂x : ∀ c < f, x₂.mem c = x.mem c := fun c hc => by rw [em₂, hm₁ c hc, em₁]
  have hPc₂ : ∀ i : Fin d, VecAt w x₂.mem (x₂.mem (x.regs pP1 + i)) (colsOf P i) (f + A₁) :=
    fun i => by
      rw [m₂x _ (by have := i.2; omega)]
      exact RatVec.vecAt_mono ((hPc i).mono_mem m₂x) (by omega)
  -- the columns of `g P`
  obtain ⟨y₂, hy₂, y₂cres, hU₂, y₂fr, hm₂, hr₂⟩ := comb_exec hw x₂
    (V := colsOf (ratMat g.1)) (c := colsOf P) (f := f + A₁) (β := β₀)
    (by subst hx₂; wram_simp [y₁fr])
    (by subst hx₂; wram_simp
        rw [q₁ dd (by decide) (by decide) (by decide), hdd])
    (by subst hx₂; wram_simp
        rw [q₁ beta (by decide) (by decide) (by decide), hbeta])
    (by subst hx₂; wram_simp
        rw [q₁ half (by decide) (by decide) (by decide), hhalf])
    (by rw [show x₂.regs cv = f by subst hx₂; wram_simp, em₂]; exact hG₁)
    (by rw [show x₂.regs cm = x.regs pP1 by subst hx₂; wram_simp]; omega)
    (fun i => by rw [show x₂.regs cm = x.regs pP1 by subst hx₂; wram_simp]; exact hPc₂ i)
    (fun k j => hgb j k) (fun i k => hPb k i) (hfit.of_le (by rw [hA₂]; omega))
  rw [hA₂] at y₂fr
  rw [sum_smul_colsOf] at hU₂
  refine WP.of_execWithin hy₂ ?_
  obtain ⟨F₂, hF₂⟩ : ∃ F, y₂.regs frontier = F := ⟨_, rfl⟩
  rw [hF₂] at hU₂ y₂fr
  have hF₁₂ : f + A₁ + 1 + d < F₂ := hU₂.1
  have j₂ : ∀ r : Fin 192, 171 ≤ r.val → r ≠ cv → r ≠ cm → x₂.regs r = y₁.regs r := by
    intro r hr h₁ h₂; subst hx₂; wram_simp
  have q₂ : ∀ r : Fin 192, 171 ≤ r.val → r.val ≤ 177 → r ≠ frontier → y₂.regs r = x.regs r :=
    fun r hr hr' h => by
      rw [hr₂ r hr (Fin.ne_of_val_ne (by simp; omega)) h,
        j₂ r hr (Fin.ne_of_val_ne (by simp; omega)) (Fin.ne_of_val_ne (by simp; omega)),
        q₁ r hr hr' h]
  have c₂ : ∀ r : Fin 192, 186 ≤ r.val → r.val ≤ 188 → y₂.regs r = x₁.regs r := fun r hr hr' => by
    rw [hr₂ r (by omega) (Fin.ne_of_val_ne (by simp; omega)) (Fin.ne_of_val_ne (by simp; omega)),
      j₂ r (by omega) (Fin.ne_of_val_ne (by simp; omega)) (Fin.ne_of_val_ne (by simp; omega)),
      hr₁ r (by omega) (Fin.ne_of_val_ne (by simp; omega)) (Fin.ne_of_val_ne (by simp; omega))]
  have y₂two : y₂.regs two = 2 := by rw [c₂ two (by decide) (by decide)]; subst hx₁; wram_simp
  have y₂pHQ : y₂.regs pHQ = x.regs pHQ := q₂ pHQ (by decide) (by decide) (by decide)
  have m₂ : ∀ c < f, y₂.mem c = x.mem c := fun c hc => by rw [hm₂ c (by omega), m₂x c hc]
  have hfF₂ : Fits w (f + A₁ + 2) := hfit.of_le (by omega)
  wram_exec [y₂cres, y₂pHQ, y₂two]
  refine WP.name fun x₃ hx₃ => ?_
  have em₃ : x₃.mem = y₂.mem := by subst hx₃; rfl
  have m₃x : ∀ c < f, x₃.mem c = x.mem c := fun c hc => by rw [em₃, m₂ c hc]
  have hgP : ∀ k i, ratBits ((ratMat g.1 * P) k i) ≤ bits1 d β₀ :=
    fun k i => ratBits_mul_le hw (fun k i => hgb k i) hPb k i
  -- the columns of `P' g P`
  obtain ⟨y₃, hy₃, y₃cres, hW₃, y₃fr, hm₃, hr₃⟩ := comb_exec hw x₃
    (V := colsOf P') (c := colsOf (ratMat g.1 * P)) (f := F₂) (β := bits1 d β₀)
    (by subst hx₃; wram_simp [hF₂])
    (by subst hx₃; wram_simp
        rw [q₂ dd (by decide) (by decide) (by decide), hdd])
    (by subst hx₃; wram_simp
        rw [q₂ beta (by decide) (by decide) (by decide), hbeta])
    (by subst hx₃; wram_simp
        rw [q₂ half (by decide) (by decide) (by decide), hhalf])
    (by rw [show x₃.regs cv = x.regs pHQ by subst hx₃; wram_simp]
        exact SpanBasisW.vecListAt_mono (hHQ.mono_mem m₃x) (by omega))
    (by rw [show x₃.regs cm = f + A₁ + 2 by subst hx₃; wram_simp]; omega)
    (fun i => by
      rw [show x₃.regs cm = f + A₁ + 2 by subst hx₃; wram_simp, em₃]
      exact hU₂.2.2.2 i)
    (fun k j => (hQb j k).trans hb1) (fun i k => hgP k i)
    (hfit.of_le (by rw [hA₃]; omega))
  rw [hA₃] at y₃fr
  rw [sum_smul_colsOf] at hW₃
  refine WP.of_execWithin hy₃ ?_
  obtain ⟨F₃, hF₃⟩ : ∃ F, y₃.regs frontier = F := ⟨_, rfl⟩
  rw [hF₃] at hW₃ y₃fr
  have hF₂₃ : F₂ + 1 + d < F₃ := hW₃.1
  have j₃ : ∀ r : Fin 192, 171 ≤ r.val → r ≠ cv → r ≠ cm → r ≠ u1 → x₃.regs r = y₂.regs r := by
    intro r hr h₁ h₂ h₃; subst hx₃; wram_simp
  have q₃ : ∀ r : Fin 192, 171 ≤ r.val → r.val ≤ 177 → r ≠ frontier → y₃.regs r = x.regs r :=
    fun r hr hr' h => by
      rw [hr₃ r hr (Fin.ne_of_val_ne (by simp; omega)) h,
        j₃ r hr (Fin.ne_of_val_ne (by simp; omega)) (Fin.ne_of_val_ne (by simp; omega))
          (Fin.ne_of_val_ne (by simp; omega)), q₂ r hr hr' h]
  have y₃gk : y₃.regs gk = f := by
    rw [hr₃ gk (by decide) (by decide) (by decide), j₃ gk (by decide) (by decide) (by decide)
      (by decide), hr₂ gk (by decide) (by decide) (by decide), j₂ gk (by decide) (by decide)
      (by decide), y₁gk]
  have m₃ : ∀ c < f, y₃.mem c = x.mem c := fun c hc => by rw [hm₃ c (by omega), m₃x c hc]
  wram_exec [y₃cres]
  refine WP.name fun x₄ hx₄ => ?_
  have em₄ : x₄.mem = y₃.mem := by subst hx₄; rfl
  have m₄x : ∀ c < f, x₄.mem c = x.mem c := fun c hc => by rw [em₄, m₃ c hc]
  have hgB : ∀ k l, ((colsOf (ratMat g.1)) k l).num.natAbs ≤ 2 ^ β₀ ∧
      ((colsOf (ratMat g.1)) k l).den ≤ 2 ^ β₀ := fun k l => num_den_le_of_ratBits (hgb l k)
  have hPB : ∀ j l, ((colsOf P) j l).num.natAbs ≤ 2 ^ β₀ ∧ ((colsOf P) j l).den ≤ 2 ^ β₀ :=
    fun j l => num_den_le_of_ratBits (hPb l j)
  have x₄pHP : x₄.regs pHP = x.regs pHP := by
    have : x₄.regs pHP = y₃.regs pHP := by subst hx₄; wram_simp
    rw [this, q₃ pHP (by decide) (by decide) (by decide)]
  -- the columns of `g⁻¹ P`
  obtain ⟨y₄, hy₄, hsol₄, hlo₄, hres₄, y₄fr, hm₄, hr₄⟩ := s4_exec hw x₄
    (B := colsOf (ratMat g.1)) (Y := colsOf P) (f := F₃) (b := β₀)
    (by subst hx₄; wram_simp [hF₃])
    (by subst hx₄; wram_simp
        rw [q₃ beta (by decide) (by decide) (by decide), hbeta])
    (by subst hx₄; wram_simp
        rw [q₃ half (by decide) (by decide) (by decide), hhalf])
    (by rw [show x₄.regs gk = f by subst hx₄; wram_simp [y₃gk], em₄]
        exact SpanBasisW.vecListAt_mono (hG₁.mono_mem fun c hc => by
          rw [hm₃ c (by omega), em₃, hm₂ c (by omega), em₂]) (by omega))
    (by rw [x₄pHP]; exact SpanBasisW.vecListAt_mono (hHP.mono_mem m₄x) (by omega))
    hgB hPB (hfit.of_le (by rw [hA₄]; omega))
  rw [hA₄] at y₄fr
  refine WP.of_execWithin hy₄ ?_
  choose t ht using fun i => Option.isSome_iff_exists.1 (isSome_inv_sol g P i)
  have hT : solMat t = ratMat g⁻¹.1 * P := solMat_inv_mul g P ht
  obtain ⟨TT, hTT⟩ : ∃ T, y₄.regs tt = T := ⟨_, rfl⟩
  obtain ⟨F₄, hF₄⟩ : ∃ F, y₄.regs frontier = F := ⟨_, rfl⟩
  rw [hTT, hF₄] at hsol₄
  rw [hTT] at hlo₄
  rw [hTT, hF₄] at hres₄
  rw [hF₄] at y₄fr
  have hTb : ∀ i k, ratBits (colsOf (solMat t) i k) ≤ bits3 d β₀ := fun i k =>
    (ratBits_sol_le hgB (hPB i) (ht i) k).trans (le_max_right _ _)
  have j₄ : ∀ r : Fin 192, 171 ≤ r.val → r ≠ w1 → x₄.regs r = y₃.regs r := by
    intro r hr h₁; subst hx₄; wram_simp
  have q₄ : ∀ r : Fin 192, 171 ≤ r.val → r.val ≤ 177 → r ≠ frontier → y₄.regs r = x.regs r :=
    fun r hr hr' h => by
      rw [hr₄ r hr (Fin.ne_of_val_ne (by simp; omega)) h,
        j₄ r hr (Fin.ne_of_val_ne (by simp; omega)), q₃ r hr hr' h]
  have y₄pHQ : y₄.regs pHQ = x.regs pHQ := q₄ pHQ (by decide) (by decide) (by decide)
  have m₄ : ∀ c < f, y₄.mem c = x.mem c := fun c hc => by rw [hm₄ c (by omega), m₄x c hc]
  wram_exec [y₄pHQ, hTT]
  refine WP.name fun x₅ hx₅ => ?_
  have em₅ : x₅.mem = y₄.mem := by subst hx₅; rfl
  have m₅x : ∀ c < f, x₅.mem c = x.mem c := fun c hc => by rw [em₅, m₄ c hc]
  -- the columns of `P' g⁻¹ P`
  obtain ⟨y₅, hy₅, y₅cres, hW₅, y₅fr, hm₅, hr₅⟩ := comb_exec hw x₅
    (V := colsOf P') (c := colsOf (solMat t)) (f := F₄) (β := bits3 d β₀)
    (by subst hx₅; wram_simp [hF₄])
    (by subst hx₅; wram_simp
        rw [q₄ dd (by decide) (by decide) (by decide), hdd])
    (by subst hx₅; wram_simp
        rw [q₄ beta (by decide) (by decide) (by decide), hbeta])
    (by subst hx₅; wram_simp
        rw [q₄ half (by decide) (by decide) (by decide), hhalf])
    (by rw [show x₅.regs cv = x.regs pHQ by subst hx₅; wram_simp]
        exact SpanBasisW.vecListAt_mono (hHQ.mono_mem m₅x) (by omega))
    (by rw [show x₅.regs cm = TT by subst hx₅; wram_simp]; omega)
    (fun i => by
      rw [show x₅.regs cm = TT by subst hx₅; wram_simp, em₅]
      exact hsol₄ i (t i) (ht i))
    (fun k j => (hQb j k).trans hb3) hTb (hfit.of_le (by rw [hA₅]; omega))
  rw [hA₅] at y₅fr
  rw [sum_smul_colsOf] at hW₅
  refine WP.of_execWithin hy₅ ?_
  obtain ⟨F₅, hF₅⟩ : ∃ F, y₅.regs frontier = F := ⟨_, rfl⟩
  rw [hF₅] at hW₅ y₅fr
  have hF₄₅ : F₄ + 1 + d < F₅ := hW₅.1
  have j₅ : ∀ r : Fin 192, 171 ≤ r.val → r ≠ cv → r ≠ cm → x₅.regs r = y₄.regs r := by
    intro r hr h₁ h₂; subst hx₅; wram_simp
  have q₅ : ∀ r : Fin 192, 171 ≤ r.val → r.val ≤ 177 → r ≠ frontier → y₅.regs r = x.regs r :=
    fun r hr hr' h => by
      rw [hr₅ r hr (Fin.ne_of_val_ne (by simp; omega)) h,
        j₅ r hr (Fin.ne_of_val_ne (by simp; omega)) (Fin.ne_of_val_ne (by simp; omega)),
        q₄ r hr hr' h]
  -- the constants and `w1` survive
  have back : ∀ r : Fin 192, 183 ≤ r.val → r.val ≤ 188 → r ≠ tt → r ≠ w2 →
      y₅.regs r = x₄.regs r := by
    intro r hr hr' h₁ h₂
    rw [hr₅ r (by omega) (Fin.ne_of_val_ne (by simp; omega)) (Fin.ne_of_val_ne (by simp; omega)),
      j₅ r (by omega) (Fin.ne_of_val_ne (by simp; omega)) (Fin.ne_of_val_ne (by simp; omega)),
      hr₄ r (by omega) h₁ (Fin.ne_of_val_ne (by simp; omega))]
  have y₅w1 : y₅.regs w1 = F₂ := by
    rw [back w1 (by decide) (by decide) (by decide) (by decide)]; subst hx₄; wram_simp [y₃cres]
  have x₄c : ∀ r : Fin 192, 186 ≤ r.val → r.val ≤ 188 → x₄.regs r = x₁.regs r := by
    intro r hr hr'
    have hrw1 : r ≠ w1 := Fin.ne_of_val_ne (by simp; omega)
    rw [show x₄.regs r = y₃.regs r by subst hx₄; wram_simp,
      hr₃ r (by omega) (Fin.ne_of_val_ne (by simp; omega)) (Fin.ne_of_val_ne (by simp; omega)),
      j₃ r (by omega) (Fin.ne_of_val_ne (by simp; omega)) (Fin.ne_of_val_ne (by simp; omega))
        (Fin.ne_of_val_ne (by simp; omega)), c₂ r hr hr']
  have y₅one : y₅.regs one = 1 := by
    rw [back one (by decide) (by decide) (by decide) (by decide), x₄c one (by decide) (by decide)]
    subst hx₁; wram_simp
  have y₅zero : y₅.regs zero = 0 := by
    rw [back zero (by decide) (by decide) (by decide) (by decide),
      x₄c zero (by decide) (by decide)]
    subst hx₁; wram_simp
  have y₅two : y₅.regs two = 2 := by
    rw [back two (by decide) (by decide) (by decide) (by decide), x₄c two (by decide) (by decide)]
    subst hx₁; wram_simp
  have m₅ : ∀ c < F₄, y₅.mem c = y₄.mem c := fun c hc => by rw [hm₅ c hc, em₅]
  wram_exec [y₅cres]
  refine WP.name fun x₆ hx₆ => ?_
  have em₆ : x₆.mem = y₅.mem := by subst hx₆; rfl
  -- the two matrices tested
  set s₁ : Fin d → List ℚ := fun i => List.ofFn (colsOf (P' * ratMat g.1 * P) i) with hs₁def
  set s₂ : Fin d → List ℚ := fun i => List.ofFn (colsOf (P' * ratMat g⁻¹.1 * P) i) with hs₂def
  have hS₁ : solMat s₁ = P' * ratMat g.1 * P := solMat_ofFn_colsOf _
  have hS₂ : solMat s₂ = P' * ratMat g⁻¹.1 * P := solMat_ofFn_colsOf _
  have hv₁ : ∀ i, (fun k : Fin d => (s₁ i).getD k 0) = colsOf (P' * (ratMat g.1 * P)) i := by
    intro i; funext k; rw [hs₁def]; simp only; rw [ofFn_getD, Matrix.mul_assoc]
  have hv₂ : ∀ i, (fun k : Fin d => (s₂ i).getD k 0) = colsOf (P' * solMat t) i := by
    intro i; funext k; rw [hs₂def]; simp only; rw [ofFn_getD, hT, Matrix.mul_assoc]
  have m₆₃ : ∀ c < F₃, x₆.mem c = y₃.mem c := fun c hc => by
    rw [em₆, m₅ c (by omega), hm₄ c hc, em₄]
  have hb₂ : ∀ k l, ratBits (solMat s₁ k l) ≤ bitsT d β₀ := by
    intro k l
    rw [hS₁, Matrix.mul_assoc]
    exact (ratBits_mul_le hw (fun k i => (hQb k i).trans hb1) hgP k l).trans (le_max_left _ _)
  have hb₄ : ∀ k l, ratBits (solMat s₂ k l) ≤ bitsT d β₀ := by
    intro k l
    rw [hS₂, Matrix.mul_assoc, ← hT]
    exact (ratBits_mul_le hw (fun k i => (hQb k i).trans hb3) (fun k i => hTb i k) k l).trans
      (le_max_right _ _)
  obtain ⟨y₆, hy₆, hfl₆, hA₆', hlo₆, hhi₆, hm₆, hr₆⟩ := s6_exec hw x₆ (s := s₁) (s' := s₂)
    (W₁ := F₂) (W₂ := F₄) (F := F₅) (β := bitsT d β₀)
    (by subst hx₆; wram_simp [y₅w1]) (by subst hx₆; wram_simp)
    (by subst hx₆; wram_simp
        rw [q₅ dd (by decide) (by decide) (by decide), hdd])
    (by subst hx₆; wram_simp [hF₅])
    (by subst hx₆; wram_simp
        rw [q₅ beta (by decide) (by decide) (by decide), hbeta])
    (by subst hx₆; wram_simp
        rw [q₅ half (by decide) (by decide) (by decide), hhalf])
    (by subst hx₆; wram_simp [y₅one]) (by subst hx₆; wram_simp [y₅zero])
    (by subst hx₆; wram_simp [y₅two]) (by omega) (by omega)
    (fun i => by
      rw [hv₁ i, m₆₃ _ (by have := i.2; omega)]
      exact RatVec.vecAt_mono ((hW₃.2.2.2 i).mono_mem m₆₃) (by omega))
    (fun i => by
      rw [hv₂ i, em₆]
      exact hW₅.2.2.2 i)
    hb₂ hb₄ (hfit.of_le (by rw [hA₆]; omega))
  rw [hA₆] at hhi₆
  refine WP.of_execWithin hy₆ ⟨by unfold time; omega, ?_, fun A hA => ?_, by omega,
    by rw [hal]; omega, fun c hc => ?_, fun r hr hr' => ?_⟩
  · rw [hfl₆]
    exact if_congr (conjGL?_isSome_iff_sol hS₁ hS₂).symm rfl rfl
  · rw [conjGL?_val_sol hS₁ hS₂ hA]
    exact hA₆'
  · rw [hm₆ c (by omega), em₆, m₅ c (by omega), hm₄ c (by omega), m₄x c hc]
  · rw [hr₆ r hr (Fin.ne_of_val_ne (by simp; omega)) (Fin.ne_of_val_ne (by simp; omega))
      (Fin.ne_of_val_ne (by simp; omega))]
    rw [show x₆.regs r = y₅.regs r by
      subst hx₆; have : r ≠ w2 := Fin.ne_of_val_ne (by simp; omega); wram_simp]
    exact q₅ r hr hr' (Fin.ne_of_val_ne (by simp; omega))

/-- **`conjGL?` on renamed registers.** -/
theorem exec_rename {r w : ℕ} (gr : Fin 192 → Fin r) (hgr : gr.Injective) (hw : 2 ≤ w)
    (x : Data r) {d f β₀ : ℕ} {P P' : Matrix (Fin d) (Fin d) ℚ} {g : GL (Fin d) ℤ}
    (hbeta : x.regs (gr beta) = radix w) (hhalf : x.regs (gr half) = w / 2)
    (hf : x.regs (gr frontier) = f) (hdd : x.regs (gr dd) = d) (hP1 : x.regs (gr pP1) + d ≤ f)
    (hPc : ∀ i : Fin d, VecAt w x.mem (x.mem (x.regs (gr pP1) + i)) (colsOf P i) f)
    (hHP : VecListAt w x.mem (x.regs (gr pHP)) (colsOf P) f)
    (hHQ : VecListAt w x.mem (x.regs (gr pHQ)) (colsOf P') f)
    (hg : IntMatTableAt w x.mem (x.regs (gr pg)) g.1 f)
    (hPb : ∀ k i, ratBits (P k i) ≤ β₀) (hQb : ∀ k i, ratBits (P' k i) ≤ β₀)
    (hgb : ∀ k i, ratBits (g.1 k i : ℚ) ≤ β₀) (hfit : Fits w (f + alloc d β₀)) :
    ∃ y, ExecWithin w (program.rename gr) x y (time d β₀) ∧
      y.regs (gr flag) = (if (conjGL? P P' g).isSome then 1 else 0) ∧
      (∀ A, conjGL? P P' g = some A →
        IntMatTableAt w y.mem (y.regs (gr res)) A.1 (y.regs (gr frontier))) ∧
      f ≤ y.regs (gr frontier) ∧ y.regs (gr frontier) ≤ f + alloc d β₀ ∧
      (∀ c < f, y.mem c = x.mem c) ∧
      (∀ r' : Fin 192, 171 ≤ r'.val → r'.val ≤ 177 → y.regs (gr r') = x.regs (gr r')) ∧
      ∀ j, (∀ k, gr k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩, hframe⟩ :=
    ExecWithin.rename_post hgr
      (exec hw (x.comap gr) hbeta hhalf hf hdd hP1 hPc hHP hHQ hg hPb hQb hgb hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, hframe⟩

end ConjW

end SingleExponentialLIP.WordRAM

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword Cslib.LinearAlgebra
open scoped Matrix

/-! ### Rebasing a compact coset: `CosetF.rebase` -/

namespace RebaseW

open Algorithm CosetOps

/-- Bank register `ArrayCopy.src`. -/
abbrev xSrc : Fin 221 := 0
/-- Bank register `ArrayCopy.dst`. -/
abbrev xDst : Fin 221 := 1
/-- Bank register `ArrayCopy.len`. -/
abbrev xLen : Fin 221 := 2
/-- Bank register `HeaderW.pa`. -/
abbrev hPa : Fin 221 := 7
/-- Bank register `HeaderW.nn`. -/
abbrev hNn : Fin 221 := 8
/-- Bank register `HeaderW.kk`. -/
abbrev hKk : Fin 221 := 9
/-- Bank register `HeaderW.frontier`. -/
abbrev hFrontier : Fin 221 := 10
/-- Bank register `HeaderW.res`. -/
abbrev hRes : Fin 221 := 11
/-- Bank register `ColCombW.pv`. -/
abbrev mPv : Fin 221 := 106
/-- Bank register `ColCombW.pm`. -/
abbrev mPm : Fin 221 := 107
/-- Bank register `ColCombW.ne`. -/
abbrev mNe : Fin 221 := 108
/-- Bank register `ColCombW.beta`. -/
abbrev mBeta : Fin 221 := 109
/-- Bank register `ColCombW.half`. -/
abbrev mHalf : Fin 221 := 110
/-- Bank register `ColCombW.frontier`. -/
abbrev mFrontier : Fin 221 := 111
/-- Bank register `ColCombW.res`. -/
abbrev mRes : Fin 221 := 112
/-- Bank register `CoordsW.pB`. -/
abbrev kPB : Fin 221 := 140
/-- Bank register `CoordsW.pY`. -/
abbrev kPY : Fin 221 := 141
/-- Bank register `CoordsW.beta`. -/
abbrev kBeta : Fin 221 := 142
/-- Bank register `CoordsW.half`. -/
abbrev kHalf : Fin 221 := 143
/-- Bank register `CoordsW.frontier`. -/
abbrev kFrontier : Fin 221 := 144
/-- Bank register `CoordsW.res`. -/
abbrev kRes : Fin 221 := 145
/-- Bank register `CoordsW.ok`. -/
abbrev kOk : Fin 221 := 146
/-- Bank register `ConjW.pP1`. -/
abbrev jP1 : Fin 221 := 171
/-- Bank register `ConjW.pHP`. -/
abbrev jHP : Fin 221 := 172
/-- Bank register `ConjW.pHQ`. -/
abbrev jHQ : Fin 221 := 173
/-- Bank register `ConjW.pg`. -/
abbrev jPg : Fin 221 := 174
/-- Bank register `ConjW.dd`. -/
abbrev jDd : Fin 221 := 175
/-- Bank register `ConjW.beta`. -/
abbrev jBeta : Fin 221 := 176
/-- Bank register `ConjW.half`. -/
abbrev jHalf : Fin 221 := 177
/-- Bank register `ConjW.frontier`. -/
abbrev jFrontier : Fin 221 := 178
/-- Bank register `ConjW.flag`. -/
abbrev jFlag : Fin 221 := 179
/-- Bank register `ConjW.res`. -/
abbrev jRes : Fin 221 := 180
/-- The address of the coset `C` (`CosetAt`; preserved). -/
abbrev pc : Fin 221 := 192
/-- The address of the new basis (`VecListAt`; preserved). -/
abbrev ps : Fin 221 := 193
/-- The radix (preserved). -/
abbrev beta : Fin 221 := 194
/-- The half width `w / 2` (preserved). -/
abbrev half : Fin 221 := 195
/-- The frontier. -/
abbrev frontier : Fin 221 := 196
/-- The result: the address of the optional coset (`OptCosetAt`). -/
abbrev res : Fin 221 := 197
/-- The rank `d`. -/
abbrev dd : Fin 221 := 198
/-- The old basis. -/
abbrev csrc : Fin 221 := 199
/-- The representative images. -/
abbrev crep : Fin 221 := 200
/-- The generators. -/
abbrev cg : Fin 221 := 201
/-- Their number. -/
abbrev mm : Fin 221 := 202
/-- The columns of `P` (pointer array). -/
abbrev P1 : Fin 221 := 203
/-- The columns of `P'` (pointer array). -/
abbrev P2 : Fin 221 := 204
/-- Both coordinate families solvable. -/
abbrev ok : Fin 221 := 205
/-- The list of the columns of `P`. -/
abbrev HP : Fin 221 := 206
/-- The list of the columns of `P'`. -/
abbrev HQ : Fin 221 := 207
/-- The current list of new generators. -/
abbrev Lp : Fin 221 := 208
/-- Its length. -/
abbrev Ln : Fin 221 := 209
/-- The counter. -/
abbrev kk : Fin 221 := 210
/-- All conjugates defined so far. -/
abbrev allok : Fin 221 := 211
/-- Constant one. -/
abbrev one : Fin 221 := 212
/-- Constant zero. -/
abbrev zero : Fin 221 := 213
/-- Constant two. -/
abbrev two : Fin 221 := 214
/-- Constant three. -/
abbrev three : Fin 221 := 215
/-- Scratch. -/
abbrev t : Fin 221 := 216
/-- Scratch address. -/
abbrev a : Fin 221 := 217
/-- The new list. -/
abbrev newP : Fin 221 := 218
/-- The new representative images. -/
abbrev nr : Fin 221 := 219
/-- The record of the new coset. -/
abbrev rec : Fin 221 := 220

/-- The bank of `ArrayCopy`. -/
abbrev b7 : Fin 7 → Fin 221 := natBank (by norm_num)
/-- The bank of `HeaderW`. -/
abbrev b14 : Fin 14 → Fin 221 := natBank (by norm_num)
/-- The bank of `ColCombW`. -/
abbrev b119 : Fin 119 → Fin 221 := natBank (by norm_num)
/-- The bank of `CoordsW`. -/
abbrev b152 : Fin 152 → Fin 221 := natBank (by norm_num)
/-- The bank of `ConjW`. -/
abbrev b192 : Fin 192 → Fin 221 := natBank (by norm_num)

/-- The coordinates of the new basis in the old one and of the old basis in the new one
(`CoordsW` twice): the columns of `P` and `P'`. -/
def coords : Code .standard 221 := ram[
  kPB ← csrc; kPY ← ps; kBeta ← beta; kHalf ← half; kFrontier ← frontier;
  ⟪CoordsW.program.rename b152⟫; P1 ← kRes; ok ← kOk; frontier ← kFrontier;
  kPB ← ps; kPY ← csrc; kBeta ← beta; kHalf ← half; kFrontier ← frontier;
  ⟪CoordsW.program.rename b152⟫; P2 ← kRes; t ← kOk; ok ← ok * t; frontier ← kFrontier ]

/-- The lists of the columns of `P'` and `P` (`HeaderW`), and the empty list of generators. -/
def prep : Code .standard 221 := ram[
  hPa ← P2; hNn ← dd; hKk ← dd; hFrontier ← frontier; ⟪HeaderW.program.rename b14⟫;
  HQ ← hRes; frontier ← hFrontier;
  hPa ← P1; hNn ← dd; hKk ← dd; hFrontier ← frontier; ⟪HeaderW.program.rename b14⟫;
  HP ← hRes; frontier ← hFrontier;
  Lp ← frontier; *Lp ← zero; frontier ← Lp + one; Ln ← #0; allok ← #1; kk ← #0 ]

/-- Copy the list of new generators to the frontier and append the conjugate (`jRes`). -/
def appendStep : Code .standard 221 := ram[
  newP ← frontier; t ← Ln + one; *newP ← t; xSrc ← Lp + one; xDst ← newP + one; xLen ← Ln;
  ⟪ArrayCopy.program.rename b7⟫; a ← newP + one; a ← a + Ln; *a ← jRes; Lp ← newP;
  Ln ← Ln + one; frontier ← a + one ]

/-- The conjugate of generator `k` (`ConjW`). -/
def conjCall : Code .standard 221 := ram[
  t ← cg + one; t ← t + kk; t ← *t; jPg ← t; jP1 ← P1; jHP ← HP; jHQ ← HQ; jDd ← dd;
  jBeta ← beta; jHalf ← half; jFrontier ← frontier; ⟪ConjW.program.rename b192⟫;
  frontier ← jFrontier ]

/-- Generator `k`: its conjugate, appended when it is defined. -/
def genBody : Code .standard 221 := ram[
  ⟪conjCall⟫; if jFlag = one then [ ⟪appendStep⟫ ] else [ allok ← zero ]; kk ← kk + one ]

/-- All generators. -/
def genLoop : Code .standard 221 := .loop (.lt kk mm) genBody

/-- The new representative images (`ColCombW`) and the records of the new coset and of `some`. -/
def finish : Code .standard 221 := ram[
  mPv ← crep; mPm ← P1; mNe ← dd; mBeta ← beta; mHalf ← half; mFrontier ← frontier;
  ⟪ColCombW.program.rename b119⟫; nr ← mRes; frontier ← mFrontier;
  rec ← frontier; *rec ← dd; t ← rec + one; *t ← ps; t ← t + one; *t ← nr; t ← t + one;
  *t ← Lp; res ← t + one; *res ← one; t ← res + one; *t ← rec; frontier ← res + two ]

/-- The record of `none`. -/
def noneR : Code .standard 221 := ram[
  res ← frontier; *res ← zero; t ← res + one; *t ← zero; frontier ← res + two ]

/-- Both coordinate families solvable: the conjugates, then the new coset if all are defined. -/
def mainR : Code .standard 221 := ram[
  ⟪prep⟫; ⟪genLoop⟫; if allok = one then [ ⟪finish⟫ ] else [ ⟪noneR⟫ ] ]

/-- **`C.rebase src'`**: the change-of-basis matrices `P`, `P'` (`coords`), and if both exist the
conjugates of the generators (`ConjW`) and the new representative images. -/
def program : Code .standard 221 := ram[
  one ← #1; zero ← #0; two ← #2; three ← #3;
  dd ← *pc; t ← pc + one; csrc ← *t; t ← pc + two; crep ← *t; t ← pc + three; cg ← *t;
  mm ← *cg; ⟪coords⟫; if ok = one then [ ⟪mainR⟫ ] else [ ⟪noneR⟫ ] ]

/-- **The coordinate systems.** -/
theorem coords_exec {w : ℕ} (hw : 2 ≤ w) (y : Data 221) {n d f b : ℕ} {B Y : Fin d → Vec n}
    (hf : y.regs frontier = f) (hbeta : y.regs beta = radix w) (hhalf : y.regs half = w / 2)
    (hB : VecListAt w y.mem (y.regs csrc) B f) (hY : VecListAt w y.mem (y.regs ps) Y f)
    (hBb : ∀ k l, (B k l).num.natAbs ≤ 2 ^ b ∧ (B k l).den ≤ 2 ^ b)
    (hYb : ∀ k l, (Y k l).num.natAbs ≤ 2 ^ b ∧ (Y k l).den ≤ 2 ^ b)
    (hfit : Fits w (f + 2 * CoordsW.alloc n d b)) :
    ∃ z, ExecWithin w coords y z (2 * CoordsW.time n d b + 20) ∧
      z.regs ok = (if (∀ j, (ratSolve (coordSys B (Y j))).solution.isSome) ∧
        (∀ j, (ratSolve (coordSys Y (B j))).solution.isSome) then 1 else 0) ∧
      (∀ j : Fin d, ∀ s, (ratSolve (coordSys B (Y j))).solution = some s →
        VecAt w z.mem (z.mem (z.regs P1 + j)) (fun k : Fin d => s.getD k 0) (z.regs frontier)) ∧
      (∀ j : Fin d, ∀ s, (ratSolve (coordSys Y (B j))).solution = some s →
        VecAt w z.mem (z.mem (z.regs P2 + j)) (fun k : Fin d => s.getD k 0) (z.regs frontier)) ∧
      f ≤ z.regs P1 ∧ z.regs P1 + d ≤ z.regs frontier ∧ f ≤ z.regs P2 ∧
      z.regs P2 + d ≤ z.regs frontier ∧ z.regs frontier ≤ f + 2 * CoordsW.alloc n d b ∧
      (∀ c < f, z.mem c = y.mem c) ∧
      ∀ r : Fin 221, 192 ≤ r.val → r ≠ P1 → r ≠ P2 → r ≠ ok → r ≠ t → r ≠ frontier →
        z.regs r = y.regs r := by
  obtain ⟨A, hA⟩ : ∃ A, CoordsW.alloc n d b = A := ⟨_, rfl⟩
  rw [hA] at hfit ⊢
  unfold coords
  wram_exec
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = y.mem := by subst hx₁; rfl
  wram_call (CoordsW.exec hw (x₁.comap b152) (B := B) (Y := Y) (f := f) (b := b)
      (by show x₁.regs kBeta = radix w; subst hx₁; wram_simp [hbeta])
      (by show x₁.regs kHalf = w / 2; subst hx₁; wram_simp [hhalf])
      (by show x₁.regs kFrontier = f; subst hx₁; wram_simp [hf])
      (by show VecListAt w x₁.mem (x₁.regs kPB) B f
          rw [em₁, show x₁.regs kPB = y.regs csrc by subst hx₁; wram_simp]; exact hB)
      (by show VecListAt w x₁.mem (x₁.regs kPY) Y f
          rw [em₁, show x₁.regs kPY = y.regs ps by subst hx₁; wram_simp]; exact hY)
      hBb hYb (hfit.of_le (by rw [hA]; omega)))
    renamed (natBank_injective _) with y₁
      ⟨⟨hok₁, hsol₁, hlo₁, hres₁, hhi₁, hmem₁, -, -, -, -⟩, hout₁⟩
  obtain ⟨Q₁, hQ₁⟩ : ∃ q, y₁.regs kRes = q := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁⟩ : ∃ q, y₁.regs kFrontier = q := ⟨_, rfl⟩
  obtain ⟨O₁, hO₁⟩ : ∃ o, (if ∀ j : Fin d, (ratSolve (coordSys B (Y j))).solution.isSome
      then 1 else 0) = o := ⟨_, rfl⟩
  have hok₁' : y₁.regs kOk = O₁ := by rw [← hO₁]; exact hok₁
  have hsol₁' : ∀ j : Fin d, ∀ s, (ratSolve (coordSys B (Y j))).solution = some s →
      VecAt w y₁.mem (y₁.mem (Q₁ + j)) (fun k : Fin d => s.getD k 0) F₁ := by
    rw [← hQ₁, ← hF₁]; exact hsol₁
  have hlo₁' : f ≤ Q₁ := by rw [← hQ₁]; exact hlo₁
  have hres₁' : Q₁ + d ≤ F₁ := by rw [← hQ₁, ← hF₁]; exact hres₁
  have hhi₁' : F₁ ≤ f + A := by rw [← hF₁, ← hA]; exact hhi₁
  have k₁ : ∀ r : Fin 221, 192 ≤ r.val → y₁.regs r = x₁.regs r :=
    fun r hr => hout₁ r (natBank_ne _ (by omega))
  have j₁ : ∀ r : Fin 221, 192 ≤ r.val → x₁.regs r = y.regs r := by
    intro r hr
    have n₁ : r ≠ kPB := Fin.ne_of_val_ne (by simp; omega)
    have n₂ : r ≠ kPY := Fin.ne_of_val_ne (by simp; omega)
    have n₃ : r ≠ kBeta := Fin.ne_of_val_ne (by simp; omega)
    have n₄ : r ≠ kHalf := Fin.ne_of_val_ne (by simp; omega)
    have n₅ : r ≠ kFrontier := Fin.ne_of_val_ne (by simp; omega)
    subst hx₁; wram_simp
  have y₁ps : y₁.regs ps = y.regs ps := by rw [k₁ ps (by decide), j₁ ps (by decide)]
  have y₁csrc : y₁.regs csrc = y.regs csrc := by rw [k₁ csrc (by decide), j₁ csrc (by decide)]
  have y₁beta : y₁.regs beta = radix w := by rw [k₁ beta (by decide), j₁ beta (by decide), hbeta]
  have y₁half : y₁.regs half = w / 2 := by rw [k₁ half (by decide), j₁ half (by decide), hhalf]
  have hm₁ : ∀ c < f, y₁.mem c = y.mem c := fun c hc => by rw [hmem₁ c hc, em₁]
  have hO₁b : O₁ ≤ 1 := by rw [← hO₁]; split_ifs <;> omega
  wram_exec [hQ₁, hok₁', hF₁, y₁ps, y₁csrc, y₁beta, y₁half]
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
  wram_call (CoordsW.exec hw (x₂.comap b152) (B := Y) (Y := B) (f := F₁) (b := b)
      (by show x₂.regs kBeta = radix w; subst hx₂; wram_simp)
      (by show x₂.regs kHalf = w / 2; subst hx₂; wram_simp)
      (by show x₂.regs kFrontier = F₁; subst hx₂; wram_simp)
      (by show VecListAt w x₂.mem (x₂.regs kPB) Y F₁
          rw [em₂, show x₂.regs kPB = y.regs ps by subst hx₂; wram_simp]
          exact SpanBasisW.vecListAt_mono (hY.mono_mem hm₁) (by omega))
      (by show VecListAt w x₂.mem (x₂.regs kPY) B F₁
          rw [em₂, show x₂.regs kPY = y.regs csrc by subst hx₂; wram_simp]
          exact SpanBasisW.vecListAt_mono (hB.mono_mem hm₁) (by omega))
      hYb hBb (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₂
      ⟨⟨hok₂, hsol₂, hlo₂, hres₂, hhi₂, hmem₂, -, -, -, -⟩, hout₂⟩
  obtain ⟨Q₂, hQ₂⟩ : ∃ q, y₂.regs kRes = q := ⟨_, rfl⟩
  obtain ⟨F₂, hF₂⟩ : ∃ q, y₂.regs kFrontier = q := ⟨_, rfl⟩
  obtain ⟨O₂, hO₂⟩ : ∃ o, (if ∀ j : Fin d, (ratSolve (coordSys Y (B j))).solution.isSome
      then 1 else 0) = o := ⟨_, rfl⟩
  have hok₂' : y₂.regs kOk = O₂ := by rw [← hO₂]; exact hok₂
  have hsol₂' : ∀ j : Fin d, ∀ s, (ratSolve (coordSys Y (B j))).solution = some s →
      VecAt w y₂.mem (y₂.mem (Q₂ + j)) (fun k : Fin d => s.getD k 0) F₂ := by
    rw [← hQ₂, ← hF₂]; exact hsol₂
  have hlo₂' : F₁ ≤ Q₂ := by rw [← hQ₂]; exact hlo₂
  have hres₂' : Q₂ + d ≤ F₂ := by rw [← hQ₂, ← hF₂]; exact hres₂
  have hhi₂' : F₂ ≤ F₁ + A := by rw [← hF₂, ← hA]; exact hhi₂
  have k₂ : ∀ r : Fin 221, 192 ≤ r.val → y₂.regs r = x₂.regs r :=
    fun r hr => hout₂ r (natBank_ne _ (by omega))
  have j₂ : ∀ r : Fin 221, 192 ≤ r.val → r ≠ P1 → r ≠ ok → r ≠ frontier →
      x₂.regs r = y.regs r := by
    intro r hr h₁ h₂ h₃
    have n₁ : r ≠ kPB := Fin.ne_of_val_ne (by simp; omega)
    have n₂ : r ≠ kPY := Fin.ne_of_val_ne (by simp; omega)
    have n₃ : r ≠ kBeta := Fin.ne_of_val_ne (by simp; omega)
    have n₄ : r ≠ kHalf := Fin.ne_of_val_ne (by simp; omega)
    have n₅ : r ≠ kFrontier := Fin.ne_of_val_ne (by simp; omega)
    have : x₂.regs r = y₁.regs r := by subst hx₂; wram_simp
    rw [this, k₁ r hr, j₁ r hr]
  have y₂P1 : y₂.regs P1 = Q₁ := by rw [k₂ P1 (by decide)]; subst hx₂; wram_simp
  have y₂ok : y₂.regs ok = O₁ := by rw [k₂ ok (by decide)]; subst hx₂; wram_simp
  have hm₂ : ∀ c < F₁, y₂.mem c = y₁.mem c := fun c hc => by rw [hmem₂ c hc, em₂]
  have hO₂b : O₂ ≤ 1 := by rw [← hO₂]; split_ifs <;> omega
  have hfO : Fits w (O₁ * O₂) :=
    (fits_one (by omega)).of_le ((Nat.mul_le_mul hO₁b hO₂b).trans (by norm_num))
  wram_exec [hQ₂, hok₂', y₂ok, hF₂]
  refine ⟨?_, fun j s hs => ?_, fun j s hs => ?_, by wram_simp [y₂P1]; omega,
    by wram_simp [y₂P1]; omega, by wram_simp; omega, by wram_simp; omega, by wram_simp; omega,
    fun c hc => by wram_simp [hm₂ c (by omega), hm₁ c hc], fun r hr h₁ h₂ h₃ h₄ h₅ => ?_⟩
  · wram_simp
    rw [← hO₁, ← hO₂, ite_mul_ite_cosets]
  · wram_simp [y₂P1]
    rw [hm₂ _ (by have := j.2; omega)]
    exact RatVec.vecAt_mono ((hsol₁' j s hs).mono_mem fun c hc => hm₂ c hc) (by omega)
  · wram_simp
    exact hsol₂' j s hs
  · wram_simp
    rw [k₂ r hr, j₂ r hr h₁ h₃ h₅]


/-- **The lists of columns and the empty list of generators.** -/
theorem prep_exec {w : ℕ} (hw : 2 ≤ w) (y : Data 221) {d f : ℕ}
    {P P' : Matrix (Fin d) (Fin d) ℚ} (hf : y.regs frontier = f) (hdd : y.regs dd = d)
    (hzero : y.regs zero = 0) (hone : y.regs one = 1) (hp1 : y.regs P1 + d ≤ f)
    (hp2 : y.regs P2 + d ≤ f)
    (hV1 : ∀ i : Fin d, VecAt w y.mem (y.mem (y.regs P1 + i)) (colsOf P i) f)
    (hV2 : ∀ i : Fin d, VecAt w y.mem (y.mem (y.regs P2 + i)) (colsOf P' i) f)
    (hfit : Fits w (f + 2 + d + 2 + d + 1)) :
    ∃ z, ExecWithin w prep y z (2 * HeaderW.time d + 25) ∧
      VecListAt w z.mem (z.regs HQ) (colsOf P') (z.regs frontier) ∧
      VecListAt w z.mem (z.regs HP) (colsOf P) (z.regs frontier) ∧
      z.regs Lp = f + 2 + d + 2 + d ∧ z.mem (f + 2 + d + 2 + d) = 0 ∧
      z.regs frontier = f + 2 + d + 2 + d + 1 ∧ z.regs Ln = 0 ∧ z.regs allok = 1 ∧
      z.regs kk = 0 ∧ (∀ c < f, z.mem c = y.mem c) ∧
      ∀ r : Fin 221, 192 ≤ r.val → r ≠ HQ → r ≠ HP → r ≠ Lp → r ≠ Ln → r ≠ allok → r ≠ kk →
        r ≠ frontier → z.regs r = y.regs r := by
  unfold prep
  wram_exec
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = y.mem := by subst hx₁; rfl
  wram_call (HeaderW.exec hw (x₁.comap b14) (n := d) (k := d) (f := f) (V := colsOf P')
      (by show x₁.regs hFrontier = f; subst hx₁; wram_simp [hf])
      (by show x₁.regs hNn = d; subst hx₁; wram_simp [hdd])
      (by show x₁.regs hKk = d; subst hx₁; wram_simp [hdd])
      (by show x₁.regs hPa + d ≤ f
          rw [show x₁.regs hPa = y.regs P2 by subst hx₁; wram_simp]; exact hp2)
      (fun i => by
        show VecAt w x₁.mem (x₁.mem (x₁.regs hPa + i)) _ f
        rw [em₁, show x₁.regs hPa = y.regs P2 by subst hx₁; wram_simp]; exact hV2 i)
      (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₁ ⟨⟨hres₁, hL₁, hfr₁, hmem₁, -, -, -⟩, hout₁⟩
  have hres₁' : y₁.regs hRes = f := hres₁
  have hfr₁' : y₁.regs hFrontier = f + 2 + d := hfr₁
  have hL₁' : VecListAt w y₁.mem f (colsOf P') (f + 2 + d) := hfr₁ ▸ hL₁
  have k₁ : ∀ r : Fin 221, 192 ≤ r.val → y₁.regs r = x₁.regs r :=
    fun r hr => hout₁ r (natBank_ne _ (by omega))
  have j₁ : ∀ r : Fin 221, 192 ≤ r.val → x₁.regs r = y.regs r := by
    intro r hr
    have n₁ : r ≠ hPa := Fin.ne_of_val_ne (by simp; omega)
    have n₂ : r ≠ hNn := Fin.ne_of_val_ne (by simp; omega)
    have n₃ : r ≠ hKk := Fin.ne_of_val_ne (by simp; omega)
    have n₄ : r ≠ hFrontier := Fin.ne_of_val_ne (by simp; omega)
    subst hx₁; wram_simp
  have y₁P1 : y₁.regs P1 = y.regs P1 := by rw [k₁ P1 (by decide), j₁ P1 (by decide)]
  have y₁dd : y₁.regs dd = d := by rw [k₁ dd (by decide), j₁ dd (by decide), hdd]
  have hm₁ : ∀ c < f, y₁.mem c = y.mem c := fun c hc => by rw [hmem₁ c hc, em₁]
  wram_exec [hres₁', hfr₁', y₁P1, y₁dd]
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
  wram_call (HeaderW.exec hw (x₂.comap b14) (n := d) (k := d) (f := f + 2 + d) (V := colsOf P)
      (by show x₂.regs hFrontier = _; subst hx₂; wram_simp)
      (by show x₂.regs hNn = d; subst hx₂; wram_simp)
      (by show x₂.regs hKk = d; subst hx₂; wram_simp)
      (by show x₂.regs hPa + d ≤ _
          rw [show x₂.regs hPa = y.regs P1 by subst hx₂; wram_simp]; omega)
      (fun i => by
        show VecAt w x₂.mem (x₂.mem (x₂.regs hPa + i)) _ _
        rw [em₂, show x₂.regs hPa = y.regs P1 by subst hx₂; wram_simp,
          hm₁ _ (by have := i.2; omega)]
        exact RatVec.vecAt_mono ((hV1 i).mono_mem hm₁) (by omega))
      (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₂ ⟨⟨hres₂, hL₂, hfr₂, hmem₂, -, -, -⟩, hout₂⟩
  have hres₂' : y₂.regs hRes = f + 2 + d := hres₂
  have hfr₂' : y₂.regs hFrontier = f + 2 + d + 2 + d := hfr₂
  have hL₂' : VecListAt w y₂.mem (f + 2 + d) (colsOf P) (f + 2 + d + 2 + d) := hfr₂ ▸ hL₂
  have k₂ : ∀ r : Fin 221, 192 ≤ r.val → y₂.regs r = x₂.regs r :=
    fun r hr => hout₂ r (natBank_ne _ (by omega))
  have j₂ : ∀ r : Fin 221, 192 ≤ r.val → r ≠ HQ → r ≠ frontier → x₂.regs r = y.regs r := by
    intro r hr h₁ h₂
    have n₁ : r ≠ hPa := Fin.ne_of_val_ne (by simp; omega)
    have n₂ : r ≠ hNn := Fin.ne_of_val_ne (by simp; omega)
    have n₃ : r ≠ hKk := Fin.ne_of_val_ne (by simp; omega)
    have n₄ : r ≠ hFrontier := Fin.ne_of_val_ne (by simp; omega)
    have : x₂.regs r = y₁.regs r := by subst hx₂; wram_simp
    rw [this, k₁ r hr, j₁ r hr]
  have y₂HQ : y₂.regs HQ = f := by rw [k₂ HQ (by decide)]; subst hx₂; wram_simp
  have y₂zero : y₂.regs zero = 0 := by
    rw [k₂ zero (by decide), j₂ zero (by decide) (by decide) (by decide), hzero]
  have y₂one : y₂.regs one = 1 := by
    rw [k₂ one (by decide), j₂ one (by decide) (by decide) (by decide), hone]
  have hm₂ : ∀ c < f + 2 + d, y₂.mem c = y₁.mem c := fun c hc => by rw [hmem₂ c hc, em₂]
  have hf₁ : Fits w (f + 2 + d + 2 + d) := hfit.of_le (by omega)
  have hupd : ∀ c < f + 2 + d + 2 + d,
      (Function.update y₂.mem (f + 2 + d + 2 + d) 0) c = y₂.mem c :=
    fun c hc => Function.update_of_ne (by omega) _ _
  have hQ' : VecListAt w (Function.update y₂.mem (f + 2 + d + 2 + d) 0) f (colsOf P')
      (f + 2 + d + 2 + d + 1) :=
    SpanBasisW.vecListAt_mono ((hL₁'.mono_mem fun c hc => hm₂ c hc).mono_mem
      fun c hc => hupd c (by omega)) (by omega)
  have hP' : VecListAt w (Function.update y₂.mem (f + 2 + d + 2 + d) 0) (f + 2 + d) (colsOf P)
      (f + 2 + d + 2 + d + 1) :=
    SpanBasisW.vecListAt_mono (hL₂'.mono_mem hupd) (by omega)
  wram_exec [hres₂', hfr₂', y₂zero, y₂one, y₂HQ]
  refine ⟨by wram_simp [y₂HQ]; exact hQ', by wram_simp; exact hP', by wram_simp, by wram_simp,
    by wram_simp, by wram_simp, by wram_simp, by wram_simp, fun c hc => ?_,
    fun r hr h₁ h₂ h₃ h₄ h₅ h₆ h₇ => ?_⟩
  · wram_simp
    rw [hm₂ c (by omega), hm₁ c hc]
  · wram_simp
    rw [k₂ r hr, j₂ r hr h₁ h₇]

/-- **Appending a conjugate.** -/
theorem append_exec {w : ℕ} (y : Data 221) {d : ℕ} {l : List (GL (Fin d) ℤ)}
    {A : GL (Fin d) ℤ} {Pv Av F : ℕ} (hP : y.regs Lp = Pv) (hL : y.regs Ln = l.length)
    (hA : y.regs jRes = Av) (hF : y.regs frontier = F) (hone : y.regs one = 1)
    (hl : GLListAt w y.mem Pv l F) (hgA : IntMatTableAt w y.mem Av A.1 F)
    (hfit : Fits w (F + 1 + (l.length + 1))) :
    ∃ z, ExecWithin w appendStep y z (7 * l.length + 20) ∧ z.regs Lp = F ∧
      z.regs Ln = (l ++ [A]).length ∧ GLListAt w z.mem F (l ++ [A]) (z.regs frontier) ∧
      z.regs frontier = F + 1 + (l.length + 1) ∧ (∀ c < F, z.mem c = y.mem c) ∧
      ∀ r : Fin 221, 192 ≤ r.val → r ≠ newP → r ≠ t → r ≠ a → r ≠ Lp → r ≠ Ln →
        r ≠ frontier → z.regs r = y.regs r := by
  have hlb := hl.1
  have h1 : Fits w 1 := (fits_self w).of_le (by
    by_contra h0
    have : w = 0 := by omega
    subst this
    have := hfit
    unfold Fits at this
    simp at this)
  have hfF1 : Fits w (F + 1) := hfit.of_le (by omega)
  have hfF2 : Fits w (F + 1 + l.length) := hfit.of_le (by omega)
  have hfP : Fits w (Pv + 1 + l.length) := hfit.of_le (by omega)
  have hfL : Fits w (l.length + 1) := hfit.of_le (by omega)
  unfold appendStep
  wram_exec [hF, hL, hone, hP]
  refine WP.name fun y₁ hy₁ => ?_
  have e₁ : y₁.regs xSrc = Pv + 1 := by subst hy₁; wram_simp
  have e₂ : y₁.regs xDst = F + 1 := by subst hy₁; wram_simp
  have e₃ : y₁.regs xLen = l.length := by subst hy₁; wram_simp
  wram_call (arrayCopy_exec_vals (y₁.comap b7) h1 e₁ e₂ e₃ hfP (hfit.of_le (by omega))
      (by omega))
    renamed (natBank_injective _) with y₂ ⟨hm₂, hout₂⟩
  have k₂ : ∀ r : Fin 221, 7 ≤ r.val → y₂.regs r = y₁.regs r :=
    fun r hr => hout₂ r (natBank_ne _ hr)
  have y₂newP : y₂.regs newP = F := by rw [k₂ newP (by decide)]; subst hy₁; wram_simp
  have y₂Ln : y₂.regs Ln = l.length := by rw [k₂ Ln (by decide)]; subst hy₁; wram_simp [hL]
  have y₂one : y₂.regs one = 1 := by rw [k₂ one (by decide)]; subst hy₁; wram_simp [hone]
  have y₂jRes : y₂.regs jRes = Av := by rw [k₂ jRes (by decide)]; subst hy₁; wram_simp [hA]
  have hy₁m : y₁.mem = Function.update y.mem F (l.length + 1) := by subst hy₁; wram_simp
  have hfE : Fits w (F + 1 + l.length + 1) := hfit.of_le (by omega)
  wram_exec [y₂newP, y₂Ln, y₂one, y₂jRes]
  have mem_lt₀ : ∀ c < F, y₂.mem c = y.mem c := by
    intro c hc
    rw [hm₂, ArrayCopy.copyPrefix_outside (by omega), hy₁m, Function.update_of_ne (by omega)]
  have mem_lt : ∀ c < F, Function.update y₂.mem (F + 1 + l.length) Av c = y.mem c := by
    intro c hc
    rw [Function.update_of_ne (by omega), mem_lt₀ c hc]
  have cell₀ : Function.update y₂.mem (F + 1 + l.length) Av F = l.length + 1 := by
    rw [Function.update_of_ne (by omega), hm₂, ArrayCopy.copyPrefix_outside (by omega), hy₁m,
      Function.update_self]
  have cellL : ∀ k < l.length,
      Function.update y₂.mem (F + 1 + l.length) Av (F + 1 + k) = y.mem (Pv + 1 + k) := by
    intro k hk
    rw [Function.update_of_ne (show F + 1 + k ≠ F + 1 + l.length by omega), hm₂,
      ArrayCopy.copyPrefix_read hk, hy₁m, Function.update_of_ne (by omega)]
  have cellA : Function.update y₂.mem (F + 1 + l.length) Av (F + 1 + l.length) = Av :=
    Function.update_self _ _ _
  have hGL : GLListAt w (Function.update y₂.mem (F + 1 + l.length) Av) F (l ++ [A])
      (F + 1 + l.length + 1) := by
    refine ⟨by simp; omega, by rw [cell₀]; simp, fun k hk => ?_⟩
    simp only [List.length_append, List.length_singleton] at hk
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk' | hk'
    · rw [List.getElem_append_left hk', cellL k hk']
      exact ((hl.2.2 k hk').mono_mem mem_lt).mono (by omega)
    · subst hk'
      rw [List.getElem_append_right (by omega), cellA]
      have e : [A][l.length - l.length]'(by simp) = A := by simp
      rw [e]
      exact (hgA.mono_mem mem_lt).mono (by omega)
  refine ⟨by wram_simp, by wram_simp; simp, by wram_simp; exact hGL, by wram_simp; omega,
    fun c hc => by wram_simp; exact mem_lt₀ c hc, fun r hr h₁ h₂ h₃ h₄ h₅ h₆ => ?_⟩
  wram_simp
  rw [k₂ r (by omega)]
  have n₁ : r ≠ xSrc := Fin.ne_of_val_ne (by simp; omega)
  have n₂ : r ≠ xDst := Fin.ne_of_val_ne (by simp; omega)
  have n₃ : r ≠ xLen := Fin.ne_of_val_ne (by simp; omega)
  subst hy₁; wram_simp

/-- **The conjugate of generator `k`.** -/
theorem conjCall_exec {w : ℕ} (hw : 2 ≤ w) (y : Data 221) {d f β₀ k : ℕ}
    {P P' : Matrix (Fin d) (Fin d) ℚ} {S : List (GL (Fin d) ℤ)} (hk : k < S.length)
    (hf : y.regs frontier = f) (hdd : y.regs dd = d) (hbeta : y.regs beta = radix w)
    (hhalf : y.regs half = w / 2) (hone : y.regs one = 1) (hkk : y.regs kk = k)
    (hS : GLListAt w y.mem (y.regs cg) S f) (hP1 : y.regs P1 + d ≤ f)
    (hPc : ∀ i : Fin d, VecAt w y.mem (y.mem (y.regs P1 + i)) (colsOf P i) f)
    (hHP : VecListAt w y.mem (y.regs HP) (colsOf P) f)
    (hHQ : VecListAt w y.mem (y.regs HQ) (colsOf P') f)
    (hPb : ∀ k i, ratBits (P k i) ≤ β₀) (hQb : ∀ k i, ratBits (P' k i) ≤ β₀)
    (hgb : ∀ g ∈ S, ∀ i j, ratBits (g.1 i j : ℚ) ≤ β₀) (hfit : Fits w (f + ConjW.alloc d β₀)) :
    ∃ z, ExecWithin w conjCall y z (ConjW.time d β₀ + 13) ∧
      z.regs jFlag = (if (conjGL? P P' S[k]).isSome then 1 else 0) ∧
      (∀ A, conjGL? P P' S[k] = some A →
        IntMatTableAt w z.mem (z.regs jRes) A.1 (z.regs frontier)) ∧
      f ≤ z.regs frontier ∧ z.regs frontier ≤ f + ConjW.alloc d β₀ ∧
      (∀ c < f, z.mem c = y.mem c) ∧
      ∀ r : Fin 221, 192 ≤ r.val → r ≠ t → r ≠ frontier → z.regs r = y.regs r := by
  obtain ⟨hSb, -, hSent⟩ := hS
  have h1 : Fits w (y.regs cg + 1) := hfit.of_le (by omega)
  have h2 : Fits w (y.regs cg + 1 + k) := hfit.of_le (by omega)
  unfold conjCall
  wram_exec [hone, hkk]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = y.mem := by subst hx₁; rfl
  obtain ⟨y₁, hy₁, hfl₁, hres₁, hlo₁, hhi₁, hmem₁, -, hout₁⟩ :=
    ConjW.exec_rename b192 (natBank_injective _) hw x₁ (d := d) (f := f) (β₀ := β₀) (P := P)
      (P' := P') (g := S[k])
      (by show x₁.regs jBeta = radix w; subst hx₁; wram_simp [hbeta])
      (by show x₁.regs jHalf = w / 2; subst hx₁; wram_simp [hhalf])
      (by show x₁.regs jFrontier = f; subst hx₁; wram_simp [hf])
      (by show x₁.regs jDd = d; subst hx₁; wram_simp [hdd])
      (by show x₁.regs jP1 + d ≤ f
          rw [show x₁.regs jP1 = y.regs P1 by subst hx₁; wram_simp]; exact hP1)
      (fun i => by
        show VecAt w x₁.mem (x₁.mem (x₁.regs jP1 + i)) _ f
        rw [em₁, show x₁.regs jP1 = y.regs P1 by subst hx₁; wram_simp]; exact hPc i)
      (by show VecListAt w x₁.mem (x₁.regs jHP) _ f
          rw [em₁, show x₁.regs jHP = y.regs HP by subst hx₁; wram_simp]; exact hHP)
      (by show VecListAt w x₁.mem (x₁.regs jHQ) _ f
          rw [em₁, show x₁.regs jHQ = y.regs HQ by subst hx₁; wram_simp]; exact hHQ)
      (by show IntMatTableAt w x₁.mem (x₁.regs jPg) _ f
          rw [em₁, show x₁.regs jPg = y.mem (y.regs cg + 1 + k) by subst hx₁; wram_simp]
          exact hSent k hk)
      hPb hQb (hgb _ (List.getElem_mem hk)) hfit
  refine WP.of_execWithin hy₁ ?_
  obtain ⟨F₁, hF₁⟩ : ∃ F, y₁.regs jFrontier = F := ⟨_, rfl⟩
  have hfl₁' : y₁.regs jFlag = (if (conjGL? P P' S[k]).isSome then 1 else 0) := hfl₁
  have hres₁' : ∀ A, conjGL? P P' S[k] = some A → IntMatTableAt w y₁.mem (y₁.regs jRes) A.1 F₁ :=
    fun A hA => hF₁ ▸ hres₁ A hA
  have hlo₁' : f ≤ F₁ := hF₁ ▸ hlo₁
  have hhi₁' : F₁ ≤ f + ConjW.alloc d β₀ := hF₁ ▸ hhi₁
  wram_exec [hF₁]
  refine ⟨by wram_simp [hfl₁'], fun A hA => by wram_simp; exact hres₁' A hA,
    by wram_simp; omega, by wram_simp; omega, fun c hc => by wram_simp [hmem₁ c hc, em₁],
    fun r hr h₁ h₂ => ?_⟩
  wram_simp
  rw [hout₁ r (fun j => natBank_ne _ (by omega) j)]
  have n₁ : r ≠ jPg := Fin.ne_of_val_ne (by simp; omega)
  have n₂ : r ≠ jP1 := Fin.ne_of_val_ne (by simp; omega)
  have n₃ : r ≠ jHP := Fin.ne_of_val_ne (by simp; omega)
  have n₄ : r ≠ jHQ := Fin.ne_of_val_ne (by simp; omega)
  have n₅ : r ≠ jDd := Fin.ne_of_val_ne (by simp; omega)
  have n₆ : r ≠ jBeta := Fin.ne_of_val_ne (by simp; omega)
  have n₇ : r ≠ jHalf := Fin.ne_of_val_ne (by simp; omega)
  have n₈ : r ≠ jFrontier := Fin.ne_of_val_ne (by simp; omega)
  subst hx₁; wram_simp


/-- One more element of a prefix, through `filterMap`. -/
theorem take_succ_filterMap {α β : Type*} (l : List α) (f : α → Option β) {k : ℕ}
    (hk : k < l.length) : (l.take (k + 1)).filterMap f = (l.take k).filterMap f ++ (f l[k]).toList := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, List.filterMap_append]
  rcases h : f l[k] with _ | b <;> simp [h]

/-- One more element of a prefix, for a universal statement. -/
theorem forall_take_succ {α : Type*} (l : List α) (p : α → Prop) {k : ℕ} (hk : k < l.length) :
    (∀ g ∈ l.take (k + 1), p g) ↔ (∀ g ∈ l.take k, p g) ∧ p l[k] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some]
  simp only [List.mem_append, List.mem_singleton]
  constructor
  · intro h
    exact ⟨fun g hg => h g (Or.inl hg), h _ (Or.inr rfl)⟩
  · rintro ⟨h₁, h₂⟩ g (hg | rfl)
    · exact h₁ g hg
    · exact h₂

/-- The bit bound of the change-of-basis matrices and of the generators. -/
def beta0 (n d b βg : ℕ) : ℕ := max (2 * relK n d b) βg

/-- The bit bound of the inputs of the new representative images. -/
def betaR (n d b βr : ℕ) : ℕ := max βr (2 * relK n d b)

/-- The instruction bound of one generator. -/
def bodyTime (d β₀ m : ℕ) : ℕ := ConjW.time d β₀ + 7 * m + 40

/-- The cells allocated by one generator. -/
def stepAlloc (d β₀ m : ℕ) : ℕ := ConjW.alloc d β₀ + m + 2

/-- The invariant of the loop over the generators after `k` of them. -/
def GInv (w : ℕ) (y₀ : Data 221) {n n' : ℕ} (C : CosetF n n')
    (P P' : Matrix (Fin C.d) (Fin C.d) ℚ) (F₀ A : ℕ) (k : ℕ) (y : Data 221) : Prop :=
  (∀ r : Fin 221, 192 ≤ r.val → r ≠ kk → r ≠ Lp → r ≠ Ln → r ≠ allok → r ≠ t → r ≠ a →
      r ≠ newP → r ≠ frontier → y.regs r = y₀.regs r) ∧
    y.regs Ln = ((C.gens.take k).filterMap (conjGL? P P')).length ∧
    GLListAt w y.mem (y.regs Lp) ((C.gens.take k).filterMap (conjGL? P P')) (y.regs frontier) ∧
    y.regs allok = (if ∀ g ∈ C.gens.take k, (conjGL? P P' g).isSome then 1 else 0) ∧
    F₀ ≤ y.regs frontier ∧ y.regs frontier ≤ F₀ + k * A ∧ (∀ c < F₀, y.mem c = y₀.mem c)

set_option maxHeartbeats 2000000 in
/-- **One generator.** -/
theorem gen_step {w : ℕ} (hw : 2 ≤ w) {y₀ : Data 221} {n n' : ℕ} {C : CosetF n n'}
    {P P' : Matrix (Fin C.d) (Fin C.d) ℚ} {F₀ β₀ : ℕ}
    (hdd : y₀.regs dd = C.d) (hbeta : y₀.regs beta = radix w) (hhalf : y₀.regs half = w / 2)
    (hone : y₀.regs one = 1) (hzero : y₀.regs zero = 0)
    (hS : GLListAt w y₀.mem (y₀.regs cg) C.gens F₀) (hP1 : y₀.regs P1 + C.d ≤ F₀)
    (hPc : ∀ i : Fin C.d, VecAt w y₀.mem (y₀.mem (y₀.regs P1 + i)) (colsOf P i) F₀)
    (hHP : VecListAt w y₀.mem (y₀.regs HP) (colsOf P) F₀)
    (hHQ : VecListAt w y₀.mem (y₀.regs HQ) (colsOf P') F₀)
    (hPb : ∀ k i, ratBits (P k i) ≤ β₀) (hQb : ∀ k i, ratBits (P' k i) ≤ β₀)
    (hgb : ∀ g ∈ C.gens, ∀ i j, ratBits (g.1 i j : ℚ) ≤ β₀)
    (hfit : Fits w (F₀ + C.gens.length * stepAlloc C.d β₀ C.gens.length))
    (y : Data 221) (hy : GInv w y₀ C P P' F₀ (stepAlloc C.d β₀ C.gens.length) (y.regs kk) y)
    (hlt : y.regs kk < C.gens.length) :
    ∃ z, ExecWithin w genBody y z (bodyTime C.d β₀ C.gens.length) ∧
      GInv w y₀ C P P' F₀ (stepAlloc C.d β₀ C.gens.length) (y.regs kk + 1) z ∧
      z.regs kk = y.regs kk + 1 := by
  obtain ⟨k, hk⟩ : ∃ k, y.regs kk = k := ⟨_, rfl⟩
  rw [hk] at hy hlt ⊢
  obtain ⟨hregs, hLn, hGL, hall, hF0, hF, hmem⟩ := hy
  obtain ⟨F, hFr⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
  rw [hFr] at hGL hF0 hF
  obtain ⟨m, hm⟩ : ∃ m, C.gens.length = m := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, stepAlloc C.d β₀ C.gens.length = A := ⟨_, rfl⟩
  rw [hA] at hF hfit ⊢
  rw [hm] at hfit hlt
  have hAk : (k + 1) * A ≤ m * A := Nat.mul_le_mul_right _ hlt
  have hsA : (k + 1) * A = k * A + A := Nat.succ_mul _ _
  have hAdef : A = ConjW.alloc C.d β₀ + m + 2 := by rw [← hA, ← hm]; rfl
  have hlt' : k < C.gens.length := by omega
  have hLlen : ((C.gens.take k).filterMap (conjGL? P P')).length ≤ k := by
    have := List.length_filterMap_le (conjGL? P P') (C.gens.take k)
    rw [List.length_take] at this
    omega
  obtain ⟨L, hLdef⟩ : ∃ L, (C.gens.take k).filterMap (conjGL? P P') = L := ⟨_, rfl⟩
  rw [hLdef] at hLn hGL hLlen
  have hreg : ∀ r : Fin 221, 197 ≤ r.val → r.val ≤ 207 → y.regs r = y₀.regs r :=
    fun r hr hr' => hregs r (by omega) (Fin.ne_of_val_ne (by simp; omega))
      (Fin.ne_of_val_ne (by simp; omega))
      (Fin.ne_of_val_ne (by simp; omega)) (Fin.ne_of_val_ne (by simp; omega))
      (Fin.ne_of_val_ne (by simp; omega)) (Fin.ne_of_val_ne (by simp; omega))
      (Fin.ne_of_val_ne (by simp; omega)) (Fin.ne_of_val_ne (by simp; omega))
  have hregb : ∀ r : Fin 221, 192 ≤ r.val → r.val ≤ 195 → y.regs r = y₀.regs r :=
    fun r hr hr' => hregs r hr (Fin.ne_of_val_ne (by simp; omega))
      (Fin.ne_of_val_ne (by simp; omega))
      (Fin.ne_of_val_ne (by simp; omega)) (Fin.ne_of_val_ne (by simp; omega))
      (Fin.ne_of_val_ne (by simp; omega)) (Fin.ne_of_val_ne (by simp; omega))
      (Fin.ne_of_val_ne (by simp; omega)) (Fin.ne_of_val_ne (by simp; omega))
  have hreg' : ∀ r : Fin 221, 212 ≤ r.val → r.val ≤ 215 → y.regs r = y₀.regs r :=
    fun r hr hr' => hregs r (by omega) (Fin.ne_of_val_ne (by simp; omega))
      (Fin.ne_of_val_ne (by simp; omega)) (Fin.ne_of_val_ne (by simp; omega))
      (Fin.ne_of_val_ne (by simp; omega)) (Fin.ne_of_val_ne (by simp; omega))
      (Fin.ne_of_val_ne (by simp; omega)) (Fin.ne_of_val_ne (by simp; omega))
      (Fin.ne_of_val_ne (by simp; omega))
  have hmF : ∀ c < F₀, y.mem c = y₀.mem c := hmem
  -- the conjugate of `C.gens[k]`
  obtain ⟨y₁, hy₁, hfl₁, hres₁, hlo₁, hhi₁, hm₁, hr₁⟩ := conjCall_exec hw y (d := C.d) (f := F)
    (β₀ := β₀) (k := k) (P := P) (P' := P') (S := C.gens) hlt' hFr
    (by rw [hreg dd (by decide) (by decide), hdd])
    (by rw [hregb beta (by decide) (by decide), hbeta])
    (by rw [hregb half (by decide) (by decide), hhalf])
    (by rw [hreg' one (by decide) (by decide), hone]) hk
    (by rw [hreg cg (by decide) (by decide)]; exact (hS.mono_mem hmF).mono hF0)
    (by rw [hreg P1 (by decide) (by decide)]; omega)
    (fun i => by
      rw [hreg P1 (by decide) (by decide), hmF _ (by have := i.2; omega)]
      exact RatVec.vecAt_mono ((hPc i).mono_mem hmF) hF0)
    (by rw [hreg HP (by decide) (by decide)]
        exact SpanBasisW.vecListAt_mono (hHP.mono_mem hmF) hF0)
    (by rw [hreg HQ (by decide) (by decide)]
        exact SpanBasisW.vecListAt_mono (hHQ.mono_mem hmF) hF0)
    hPb hQb hgb (hfit.of_le (by omega))
  unfold genBody
  refine WP.exists_execWithin (WP.seq (WP.of_execWithin hy₁ ?_))
  obtain ⟨F₁, hF₁⟩ : ∃ F', y₁.regs frontier = F' := ⟨_, rfl⟩
  rw [hF₁] at hres₁ hlo₁ hhi₁
  have y₁one : y₁.regs one = 1 := by
    rw [hr₁ one (by decide) (by decide) (by decide), hreg' one (by decide) (by decide), hone]
  have y₁zero : y₁.regs zero = 0 := by
    rw [hr₁ zero (by decide) (by decide) (by decide), hreg' zero (by decide) (by decide), hzero]
  have y₁kk : y₁.regs kk = k := by rw [hr₁ kk (by decide) (by decide) (by decide), hk]
  have hm₁F : ∀ c < F, y₁.mem c = y.mem c := hm₁
  by_cases hsome : (conjGL? P P' C.gens[k]).isSome
  · -- defined: append it
    obtain ⟨A', hA'⟩ := Option.isSome_iff_exists.1 hsome
    have hfl : y₁.regs jFlag = 1 := by rw [hfl₁, ite_eq_left hsome]
    wram_exec [hfl, y₁one]
    refine WP.name fun y₂ hy₂ => ?_
    have em₂ : y₂ = y₁ := hy₂
    subst em₂
    obtain ⟨z, hz, zLp, zLn, zGL, zfr, zm, zr⟩ := append_exec y₂ (l := L) (A := A')
      (Pv := y.regs Lp) (Av := y₂.regs jRes) (F := F₁)
      (by rw [hr₁ Lp (by decide) (by decide) (by decide)])
      (by rw [hr₁ Ln (by decide) (by decide) (by decide), hLn])
      rfl hF₁ y₁one
      ((hGL.mono_mem hm₁F).mono hlo₁) (hres₁ A' hA')
      (hfit.of_le (by omega))
    refine WP.of_execWithin hz ?_
    have zkk : z.regs kk = k := by
      rw [zr kk (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide), y₁kk]
    have hfz : Fits w (k + 1) := hfit.of_le (by
      have : k + 1 ≤ m := hlt
      have : m ≤ m * A := Nat.le_mul_of_pos_right _ (by rw [hAdef]; omega)
      omega)
    wram_exec [zkk, zr one (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), y₁one]
    have hLs : (C.gens.take (k + 1)).filterMap (conjGL? P P') = L ++ [A'] := by
      rw [take_succ_filterMap _ _ hlt', hA', hLdef]; rfl
    refine ⟨by unfold bodyTime; rw [hm]; omega, ⟨fun r hr h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ => ?_, ?_, ?_,
      ?_, by wram_simp; omega, by wram_simp; rw [zfr]; omega, fun c hc => ?_⟩, by wram_simp⟩
    · wram_simp
      rw [zr r hr h₇ h₅ h₆ h₂ h₃ h₈, hr₁ r hr h₅ h₈, hregs r hr h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈]
    · wram_simp; rw [zLn, hLs]
    · wram_simp; rw [zLp, hLs]; exact zGL
    · wram_simp
      rw [zr allok (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide), hr₁ allok (by decide) (by decide) (by decide), hall]
      refine if_congr ?_ rfl rfl
      rw [forall_take_succ _ _ hlt']
      exact ⟨fun h => ⟨h, hsome⟩, fun h => h.1⟩
    · wram_simp
      rw [zm c (by omega), hm₁F c (by omega), hmem c hc]
  · -- undefined: no append, `allok ← 0`
    have hnone : conjGL? P P' C.gens[k] = none := Option.not_isSome_iff_eq_none.1 hsome
    have hfl : y₁.regs jFlag = 0 := by rw [hfl₁, ite_eq_right hsome]
    have hfz : Fits w (k + 1) := hfit.of_le (by
      have : k + 1 ≤ m := hlt
      have : m ≤ m * A := Nat.le_mul_of_pos_right _ (by rw [hAdef]; omega)
      omega)
    wram_exec [hfl, y₁one, y₁zero, y₁kk]
    have hLs : (C.gens.take (k + 1)).filterMap (conjGL? P P') = L := by
      rw [take_succ_filterMap _ _ hlt', hnone, hLdef]; simp
    refine ⟨by unfold bodyTime; rw [hm]; omega, ⟨fun r hr h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ => ?_, ?_, ?_,
      ?_, by wram_simp; omega, by wram_simp; omega, fun c hc => ?_⟩, by wram_simp⟩
    · wram_simp
      rw [hr₁ r hr h₅ h₈, hregs r hr h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈]
    · wram_simp
      rw [hr₁ Ln (by decide) (by decide) (by decide), hLn, hLs]
    · wram_simp [hF₁]
      rw [hr₁ Lp (by decide) (by decide) (by decide), hLs]
      exact (hGL.mono_mem hm₁F).mono hlo₁
    · wram_simp
      refine (ite_eq_right ?_).symm
      rw [forall_take_succ _ _ hlt']
      exact fun h => hsome h.2
    · wram_simp
      rw [hm₁F c (by omega), hmem c hc]


/-- **The new coset.** -/
theorem finish_exec {w : ℕ} (hw : 2 ≤ w) (y : Data 221) {n n' : ℕ} {C : CosetF n n'}
    {src' : Fin C.d → Vec n} {P : Matrix (Fin C.d) (Fin C.d) ℚ} {L : List (GL (Fin C.d) ℤ)}
    {F βR : ℕ} (hf : y.regs frontier = F) (hdd : y.regs dd = C.d)
    (hbeta : y.regs beta = radix w) (hhalf : y.regs half = w / 2) (hone : y.regs one = 1)
    (htwo : y.regs two = 2) (hrep : VecListAt w y.mem (y.regs crep) C.rep F)
    (hp1 : y.regs P1 + C.d ≤ F)
    (hPc : ∀ i : Fin C.d, VecAt w y.mem (y.mem (y.regs P1 + i)) (colsOf P i) F)
    (hS : VecListAt w y.mem (y.regs ps) src' F) (hL : GLListAt w y.mem (y.regs Lp) L F)
    (hrb : ∀ k j, ratBits (C.rep k j) ≤ βR) (hPb : ∀ k i, ratBits (P k i) ≤ βR)
    (hfit : Fits w (F + ColCombW.alloc C.d n' C.d βR + 6)) :
    ∃ z, ExecWithin w finish y z (ColCombW.time C.d n' C.d βR + 30) ∧
      OptCosetAt w z.mem (z.regs res) (some ⟨C.d, src', colComb C.rep P, L⟩) (z.regs frontier) ∧
      F ≤ z.regs res ∧ z.regs frontier ≤ F + ColCombW.alloc C.d n' C.d βR + 6 ∧
      (∀ c < F, z.mem c = y.mem c) ∧
      ∀ r : Fin 221, 192 ≤ r.val → r ≠ nr → r ≠ rec → r ≠ t → r ≠ res → r ≠ frontier →
        z.regs r = y.regs r := by
  unfold finish
  wram_exec
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = y.mem := by subst hx₁; rfl
  wram_call (ColCombW.exec hw (x₁.comap b119) (V := C.rep) (c := colsOf P) (f := F) (β := βR)
      (by show x₁.regs mBeta = radix w; subst hx₁; wram_simp [hbeta])
      (by show x₁.regs mHalf = w / 2; subst hx₁; wram_simp [hhalf])
      (by show x₁.regs mFrontier = F; subst hx₁; wram_simp [hf])
      (by show x₁.regs mNe = C.d; subst hx₁; wram_simp [hdd])
      (by show VecListAt w x₁.mem (x₁.regs mPv) C.rep F
          rw [em₁, show x₁.regs mPv = y.regs crep by subst hx₁; wram_simp]; exact hrep)
      (by show x₁.regs mPm + C.d ≤ F
          rw [show x₁.regs mPm = y.regs P1 by subst hx₁; wram_simp]; exact hp1)
      (fun i => by
        show VecAt w x₁.mem (x₁.mem (x₁.regs mPm + i)) _ F
        rw [em₁, show x₁.regs mPm = y.regs P1 by subst hx₁; wram_simp]; exact hPc i)
      hrb (fun i k => hPb k i) (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₁ ⟨⟨hres₁, hV₁, -, hhi₁, hmem₁, -, -, -, -, -⟩, hout₁⟩
  have hres₁' : y₁.regs mRes = F := hres₁
  obtain ⟨F₁, hF₁⟩ : ∃ F', y₁.regs mFrontier = F' := ⟨_, rfl⟩
  have hV₁' : VecListAt w y₁.mem F (colComb C.rep P) F₁ := hF₁ ▸ hV₁
  have hhi₁' : F₁ ≤ F + ColCombW.alloc C.d n' C.d βR := hF₁ ▸ hhi₁
  have hlo₁ : F + 1 + C.d < F₁ := hV₁'.1
  have k₁ : ∀ r : Fin 221, 192 ≤ r.val → y₁.regs r = x₁.regs r :=
    fun r hr => hout₁ r (natBank_ne _ (by omega))
  have j₁ : ∀ r : Fin 221, 192 ≤ r.val → x₁.regs r = y.regs r := by
    intro r hr
    have n₁ : r ≠ mPv := Fin.ne_of_val_ne (by simp; omega)
    have n₂ : r ≠ mPm := Fin.ne_of_val_ne (by simp; omega)
    have n₃ : r ≠ mNe := Fin.ne_of_val_ne (by simp; omega)
    have n₄ : r ≠ mBeta := Fin.ne_of_val_ne (by simp; omega)
    have n₅ : r ≠ mHalf := Fin.ne_of_val_ne (by simp; omega)
    have n₆ : r ≠ mFrontier := Fin.ne_of_val_ne (by simp; omega)
    subst hx₁; wram_simp
  have q : ∀ r : Fin 221, 192 ≤ r.val → y₁.regs r = y.regs r := fun r hr => by
    rw [k₁ r hr, j₁ r hr]
  have hm₁ : ∀ c < F, y₁.mem c = y.mem c := fun c hc => by rw [hmem₁ c hc, em₁]
  have hfa : Fits w (F₁ + 1) := hfit.of_le (by omega)
  have hfb : Fits w (F₁ + 1 + 1) := hfit.of_le (by omega)
  have hfc : Fits w (F₁ + 1 + 1 + 1) := hfit.of_le (by omega)
  have hfd : Fits w (F₁ + 1 + 1 + 1 + 1) := hfit.of_le (by omega)
  have hfe : Fits w (F₁ + 1 + 1 + 1 + 1 + 1) := hfit.of_le (by omega)
  have hfg : Fits w (F₁ + 1 + 1 + 1 + 1 + 2) := hfit.of_le (by omega)
  wram_exec [hres₁', hF₁, q dd (by decide), hdd, q one (by decide), hone, q two (by decide),
    htwo, q ps (by decide), q Lp (by decide)]
  -- the final memory, cell by cell
  have hmem' : ∀ c < F₁, (Function.update (Function.update (Function.update (Function.update
      (Function.update (Function.update y₁.mem F₁ C.d) (F₁ + 1) (y.regs ps)) (F₁ + 1 + 1) F)
      (F₁ + 1 + 1 + 1) (y.regs Lp)) (F₁ + 1 + 1 + 1 + 1) 1) (F₁ + 1 + 1 + 1 + 1 + 1) F₁) c =
      y₁.mem c := fun c hc => by
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
  refine ⟨?_, by wram_simp; omega, by wram_simp; omega, fun c hc => ?_,
    fun r hr h₁ h₂ h₃ h₄ h₅ => ?_⟩
  · wram_simp
    refine ⟨by omega, by simp, ?_⟩
    simp only [Function.update_self]
    refine ⟨by omega, ?_, ?_, ?_, ?_⟩
    · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), Function.update_self]
    · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_self]
      exact SpanBasisW.vecListAt_mono ((hS.mono_mem hm₁).mono_mem fun c (hc : c < F) =>
        hmem' c (by omega)) (by omega)
    · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), Function.update_self]
      exact SpanBasisW.vecListAt_mono (hV₁'.mono_mem hmem') (by omega)
    · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_self]
      exact ((hL.mono_mem hm₁).mono_mem fun c (hc : c < F) => hmem' c (by omega)).mono
        (by omega)
  · wram_simp
    rw [hm₁ c hc]
  · wram_simp
    rw [q r hr]


/-- The instruction bound, for source dimension `n`, target dimension `n'`, rank `d`, bases with
numerators and denominators at most `2 ^ b`, generator entries of at most `βg` bits,
representative entries of at most `βr` bits and `m` generators. -/
def time (n n' d b βg βr m : ℕ) : ℕ :=
  2 * CoordsW.time n d b + 2 * HeaderW.time d + m * (bodyTime d (beta0 n d b βg) m + 2) +
    ColCombW.time d n' d (betaR n d b βr) + 150

/-- The cells allocated. -/
def alloc (n n' d b βg βr m : ℕ) : ℕ :=
  2 * CoordsW.alloc n d b + (2 + d + 2 + d + 1) + m * stepAlloc d (beta0 n d b βg) m +
    ColCombW.alloc d n' d (betaR n d b βr) + 6

set_option maxHeartbeats 4000000 in
/-- **Rebasing a compact coset on the word RAM** (refines `CosetF.rebase` exactly). For `w ≥ 2`, a
coset `C` at `pc` (`CosetAt`) and a family `src'` of `C.d` vectors at `ps` (`VecListAt`), below
the frontier `f`, the radix in `beta`, `w / 2` in `half`, numerators and denominators of the
entries of `C.src` and `src'` at most `2 ^ b`, generator entries of at most `βg` bits,
representative entries of at most `βr` bits and `f + alloc n n' C.d b βg βr |C.gens|` fitting a
word, the program writes the optional coset `C.rebase src'` (`OptCosetAt`, in `[f, frontier)`) and
leaves its address in `res`, within `time n n' C.d b βg βr |C.gens|` instructions: the change-of-basis
matrices `P`, `P'` (`CoordsW`), the conjugates `conjGL? P P' g` of the generators (`ConjW`, the list
growing append-only), and the new representative images `colComb C.rep P` (`ColCombW`). Memory
below `f` and the registers `beta`, `half`, `pc`, `ps` are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 221) {n n' : ℕ} {C : CosetF n n'}
    {src' : Fin C.d → Vec n} {f b βg βr : ℕ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hC : CosetAt w x.mem (x.regs pc) C f) (hS : VecListAt w x.mem (x.regs ps) src' f)
    (hsb : ∀ k l, (C.src k l).num.natAbs ≤ 2 ^ b ∧ (C.src k l).den ≤ 2 ^ b)
    (hs'b : ∀ k l, (src' k l).num.natAbs ≤ 2 ^ b ∧ (src' k l).den ≤ 2 ^ b)
    (hgb : ∀ g ∈ C.gens, ∀ i j, ratBits (g.1 i j : ℚ) ≤ βg)
    (hrb : ∀ k l, ratBits (C.rep k l) ≤ βr)
    (hfit : Fits w (f + alloc n n' C.d b βg βr C.gens.length)) :
    ∃ y, ExecWithin w program x y (time n n' C.d b βg βr C.gens.length) ∧
      OptCosetAt w y.mem (y.regs res) (C.rebase src') (y.regs frontier) ∧
      f ≤ y.regs res ∧ y.regs frontier ≤ f + alloc n n' C.d b βg βr C.gens.length ∧
      (∀ c < f, y.mem c = x.mem c) ∧ y.regs beta = radix w ∧ y.regs half = w / 2 ∧
      y.regs pc = x.regs pc ∧ y.regs ps = x.regs ps := by
  obtain ⟨Pc, hPc⟩ : ∃ p, x.regs pc = p := ⟨_, rfl⟩
  obtain ⟨Ps, hPs⟩ : ∃ p, x.regs ps = p := ⟨_, rfl⟩
  rw [hPc] at hC
  rw [hPs] at hS
  obtain ⟨hp4, hd, hsrc, hrep, hgens⟩ := hC
  obtain ⟨A₁, hA₁⟩ : ∃ A, CoordsW.alloc n C.d b = A := ⟨_, rfl⟩
  obtain ⟨A₃, hA₃⟩ : ∃ A, stepAlloc C.d (beta0 n C.d b βg) C.gens.length = A := ⟨_, rfl⟩
  obtain ⟨A₄, hA₄⟩ : ∃ A, ColCombW.alloc C.d n' C.d (betaR n C.d b βr) = A := ⟨_, rfl⟩
  have hal : alloc n n' C.d b βg βr C.gens.length =
      2 * A₁ + (2 + C.d + 2 + C.d + 1) + C.gens.length * A₃ + A₄ + 6 := by
    rw [← hA₁, ← hA₃, ← hA₄]; rfl
  rw [hal] at hfit
  have hglen : x.mem (x.mem (Pc + 3)) = C.gens.length := hgens.2.1
  have h1 : Fits w 1 := fits_one (by omega)
  have h2 : Fits w 2 := (fits_self w).of_le hw
  have h3 : Fits w 3 := hfit.of_le (by omega)
  have hq1 : Fits w (Pc + 1) := hfit.of_le (by omega)
  have hq2 : Fits w (Pc + 2) := hfit.of_le (by omega)
  have hq3 : Fits w (Pc + 3) := hfit.of_le (by omega)
  unfold program noneR
  wram_exec [hPc, hd, hglen]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have r₁ : ∀ r : Fin 221, 192 ≤ r.val → r.val ≤ 197 → x₁.regs r = x.regs r := by
    intro r hr hr'
    have n₁ : r ≠ one := Fin.ne_of_val_ne (by simp; omega)
    have n₂ : r ≠ zero := Fin.ne_of_val_ne (by simp; omega)
    have n₃ : r ≠ two := Fin.ne_of_val_ne (by simp; omega)
    have n₄ : r ≠ three := Fin.ne_of_val_ne (by simp; omega)
    have n₅ : r ≠ dd := Fin.ne_of_val_ne (by simp; omega)
    have n₆ : r ≠ csrc := Fin.ne_of_val_ne (by simp; omega)
    have n₇ : r ≠ crep := Fin.ne_of_val_ne (by simp; omega)
    have n₈ : r ≠ cg := Fin.ne_of_val_ne (by simp; omega)
    have n₉ : r ≠ mm := Fin.ne_of_val_ne (by simp; omega)
    have n₁₀ : r ≠ t := Fin.ne_of_val_ne (by simp; omega)
    subst hx₁; wram_simp
  have x₁v : x₁.regs one = 1 ∧ x₁.regs zero = 0 ∧ x₁.regs two = 2 ∧ x₁.regs dd = C.d ∧
      x₁.regs csrc = x.mem (Pc + 1) ∧ x₁.regs crep = x.mem (Pc + 2) ∧
      x₁.regs cg = x.mem (Pc + 3) ∧ x₁.regs mm = C.gens.length := by
    subst hx₁
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> wram_simp [hPc, hd, hglen]
  obtain ⟨x₁one, x₁zero, x₁two, x₁dd, x₁csrc, x₁crep, x₁cg, x₁mm⟩ := x₁v
  have x₁fr : x₁.regs frontier = f := by rw [r₁ frontier (by decide) (by decide), hf]
  have x₁ps : x₁.regs ps = Ps := by rw [r₁ ps (by decide) (by decide), hPs]
  -- the coordinates
  obtain ⟨y₁, hy₁, hok₁, hsol₁, hsol₂, hlo1, hres1, hlo2, hres2, hhi₁, hm₁, hr₁⟩ :=
    coords_exec hw x₁ (B := C.src) (Y := src') (f := f) (b := b) x₁fr
      (by rw [r₁ beta (by decide) (by decide), hbeta])
      (by rw [r₁ half (by decide) (by decide), hhalf])
      (by rw [x₁csrc, em₁]; exact hsrc) (by rw [x₁ps, em₁]; exact hS) hsb hs'b
      (hfit.of_le (by rw [hA₁]; omega))
  rw [hA₁] at hhi₁
  refine WP.of_execWithin hy₁ ?_
  obtain ⟨F₁, hF₁⟩ : ∃ F, y₁.regs frontier = F := ⟨_, rfl⟩
  rw [hF₁] at hsol₁ hsol₂ hres1 hres2 hhi₁
  have q₁ : ∀ r : Fin 221, 192 ≤ r.val → r.val ≤ 202 → r ≠ frontier → y₁.regs r = x₁.regs r :=
    fun r hr hr' h => hr₁ r hr (Fin.ne_of_val_ne (by simp; omega))
      (Fin.ne_of_val_ne (by simp; omega)) (Fin.ne_of_val_ne (by simp; omega))
      (Fin.ne_of_val_ne (by simp; omega)) h
  have q₁' : ∀ r : Fin 221, 212 ≤ r.val → r.val ≤ 215 → y₁.regs r = x₁.regs r :=
    fun r hr hr' => hr₁ r (by omega) (Fin.ne_of_val_ne (by simp; omega))
      (Fin.ne_of_val_ne (by simp; omega)) (Fin.ne_of_val_ne (by simp; omega))
      (Fin.ne_of_val_ne (by simp; omega)) (Fin.ne_of_val_ne (by simp; omega))
  have y₁one : y₁.regs one = 1 := by rw [q₁' one (by decide) (by decide), x₁one]
  have y₁zero : y₁.regs zero = 0 := by rw [q₁' zero (by decide) (by decide), x₁zero]
  have y₁two : y₁.regs two = 2 := by rw [q₁' two (by decide) (by decide), x₁two]
  have y₁dd : y₁.regs dd = C.d := by rw [q₁ dd (by decide) (by decide) (by decide), x₁dd]
  have y₁beta : y₁.regs beta = radix w := by
    rw [q₁ beta (by decide) (by decide) (by decide), r₁ beta (by decide) (by decide), hbeta]
  have y₁half : y₁.regs half = w / 2 := by
    rw [q₁ half (by decide) (by decide) (by decide), r₁ half (by decide) (by decide), hhalf]
  have y₁pc : y₁.regs pc = Pc := by
    rw [q₁ pc (by decide) (by decide) (by decide), r₁ pc (by decide) (by decide), hPc]
  have y₁ps : y₁.regs ps = Ps := by rw [q₁ ps (by decide) (by decide) (by decide), x₁ps]
  have hm1 : ∀ c < f, y₁.mem c = x.mem c := fun c hc => by rw [hm₁ c hc, em₁]
  have hfF₁ : Fits w (F₁ + 2) := hfit.of_le (by omega)
  by_cases hall : (∀ j, (ratSolve (coordSys C.src (src' j))).solution.isSome) ∧
      (∀ j, (ratSolve (coordSys src' (C.src j))).solution.isSome)
  swap
  · -- some coordinate system unsolvable: the empty coset
    have hok : y₁.regs ok = 0 := by rw [hok₁, ite_eq_right hall]
    have hnone : C.rebase src' = none := by
      by_cases h₁ : ∀ j, (ratSolve (coordSys C.src (src' j))).solution.isSome
      · exact rebase_eq_none_of_right fun h₂ => hall ⟨h₁, h₂⟩
      · exact rebase_eq_none_of_left h₁
    wram_exec [hok, y₁one, y₁zero, hF₁]
    refine ⟨by unfold time; omega, ?_, by wram_simp; omega, by wram_simp; rw [hal]; omega,
      fun c hc => by wram_simp [hm1 c hc], by wram_simp [y₁beta], by wram_simp [y₁half],
      by wram_simp [y₁pc, hPc], by wram_simp [y₁ps, hPs]⟩
    rw [hnone]
    wram_simp
    exact ⟨by omega, by simp⟩
  -- both families solvable
  have hok : y₁.regs ok = 1 := by rw [hok₁, ite_eq_left hall]
  choose s hs using fun j => Option.isSome_iff_exists.1 (hall.1 j)
  choose s' hs' using fun j => Option.isSome_iff_exists.1 (hall.2 j)
  have hreb := rebase_eq_of_sols hs hs'
  obtain ⟨P, hPdef⟩ : ∃ P, solMat s = P := ⟨_, rfl⟩
  obtain ⟨P', hP'def⟩ : ∃ P', solMat s' = P' := ⟨_, rfl⟩
  rw [hPdef, hP'def] at hreb
  have hcolP : ∀ i, (fun k : Fin C.d => (s i).getD k 0) = colsOf P i := fun i => by
    rw [← hPdef]; rfl
  have hcolP' : ∀ i, (fun k : Fin C.d => (s' i).getD k 0) = colsOf P' i := fun i => by
    rw [← hP'def]; rfl
  have hPb : ∀ k i, ratBits (P k i) ≤ beta0 n C.d b βg := fun k i => by
    rw [← hPdef]; exact (ratBits_sol_le hsb (hs'b i) (hs i) k).trans (le_max_left _ _)
  have hQb : ∀ k i, ratBits (P' k i) ≤ beta0 n C.d b βg := fun k i => by
    rw [← hP'def]; exact (ratBits_sol_le hs'b (hsb i) (hs' i) k).trans (le_max_left _ _)
  have hPbR : ∀ k i, ratBits (P k i) ≤ betaR n C.d b βr := fun k i => by
    rw [← hPdef]; exact (ratBits_sol_le hsb (hs'b i) (hs i) k).trans (le_max_right _ _)
  have hgb' : ∀ g ∈ C.gens, ∀ i j, ratBits (g.1 i j : ℚ) ≤ beta0 n C.d b βg :=
    fun g hg i j => (hgb g hg i j).trans (le_max_right _ _)
  wram_exec [hok, y₁one]
  unfold mainR noneR
  -- the lists of columns
  obtain ⟨z₂, hz₂, hHQ₂, hHP₂, z₂Lp, z₂L0, z₂fr, z₂Ln, z₂allok, z₂kk, hm₂, hr₂⟩ :=
    prep_exec hw y₁ (d := C.d) (f := F₁) (P := P) (P' := P') hF₁ y₁dd y₁zero y₁one
      (by omega) (by omega)
      (fun i => by rw [← hcolP i]; exact hsol₁ i (s i) (hs i))
      (fun i => by rw [← hcolP' i]; exact hsol₂ i (s' i) (hs' i))
      (hfit.of_le (by omega))
  refine WP.seq (WP.of_execWithin hz₂ ?_)
  obtain ⟨F₂, hF₂⟩ : ∃ F, F₁ + 2 + C.d + 2 + C.d + 1 = F := ⟨_, rfl⟩
  rw [hF₂] at z₂fr
  rw [z₂fr] at hHQ₂ hHP₂
  have q₂ : ∀ r : Fin 221, 192 ≤ r.val → r.val ≤ 205 → r ≠ frontier → z₂.regs r = y₁.regs r :=
    fun r hr hr' h => hr₂ r hr (Fin.ne_of_val_ne (by simp; omega))
      (Fin.ne_of_val_ne (by simp; omega)) (Fin.ne_of_val_ne (by simp; omega))
      (Fin.ne_of_val_ne (by simp; omega)) (Fin.ne_of_val_ne (by simp; omega))
      (Fin.ne_of_val_ne (by simp; omega)) h
  have q₂' : ∀ r : Fin 221, 212 ≤ r.val → r.val ≤ 215 → z₂.regs r = y₁.regs r :=
    fun r hr hr' => hr₂ r (by omega) (Fin.ne_of_val_ne (by simp; omega))
      (Fin.ne_of_val_ne (by simp; omega)) (Fin.ne_of_val_ne (by simp; omega))
      (Fin.ne_of_val_ne (by simp; omega)) (Fin.ne_of_val_ne (by simp; omega))
      (Fin.ne_of_val_ne (by simp; omega)) (Fin.ne_of_val_ne (by simp; omega))
  have z₂dd : z₂.regs dd = C.d := by rw [q₂ dd (by decide) (by decide) (by decide), y₁dd]
  have z₂beta : z₂.regs beta = radix w := by
    rw [q₂ beta (by decide) (by decide) (by decide), y₁beta]
  have z₂half : z₂.regs half = w / 2 := by
    rw [q₂ half (by decide) (by decide) (by decide), y₁half]
  have z₂one : z₂.regs one = 1 := by rw [q₂' one (by decide) (by decide), y₁one]
  have z₂zero : z₂.regs zero = 0 := by rw [q₂' zero (by decide) (by decide), y₁zero]
  have z₂mm : z₂.regs mm = C.gens.length := by
    rw [q₂ mm (by decide) (by decide) (by decide), q₁ mm (by decide) (by decide) (by decide),
      x₁mm]
  have z₂cg : z₂.regs cg = x.mem (Pc + 3) := by
    rw [q₂ cg (by decide) (by decide) (by decide), q₁ cg (by decide) (by decide) (by decide),
      x₁cg]
  have z₂P1 : z₂.regs P1 = y₁.regs P1 := q₂ P1 (by decide) (by decide) (by decide)
  have hm₂F : ∀ c < F₁, z₂.mem c = y₁.mem c := hm₂
  have hm₂x : ∀ c < f, z₂.mem c = x.mem c := fun c hc => by rw [hm₂F c (by omega), hm1 c hc]
  have hPc₂ : ∀ i : Fin C.d, VecAt w z₂.mem (z₂.mem (z₂.regs P1 + i)) (colsOf P i) F₂ :=
    fun i => by
      rw [z₂P1, hm₂F _ (by have := i.2; omega), ← hcolP i]
      exact RatVec.vecAt_mono ((hsol₁ i (s i) (hs i)).mono_mem hm₂F) (by omega)
  have hS₂ : GLListAt w z₂.mem (z₂.regs cg) C.gens F₂ := by
    rw [z₂cg]; exact (hgens.mono_mem hm₂x).mono (by omega)
  have hI₀ : GInv w z₂ C P P' F₂ (stepAlloc C.d (beta0 n C.d b βg) C.gens.length)
      (z₂.regs kk) z₂ := by
    rw [z₂kk]
    refine ⟨fun r _ _ _ _ _ _ _ _ _ => rfl, by rw [z₂Ln]; simp, ?_, ?_, by omega, by omega,
      fun c _ => rfl⟩
    · refine ⟨by simp; omega, by rw [z₂Lp, z₂L0]; simp, fun k hk => absurd hk (by simp)⟩
    · rw [z₂allok]; exact (ite_eq_left (fun g hg => absurd hg (by simp))).symm
  have hfitL : Fits w (F₂ + C.gens.length * stepAlloc C.d (beta0 n C.d b βg) C.gens.length) :=
    hfit.of_le (by rw [hA₃]; omega)
  obtain ⟨y₃, hrun₃, hI₃, -⟩ := ExecWithin.loop_count (index := kk) (limit := mm)
    (N := C.gens.length) (body := genBody)
    (GInv w z₂ C P P' F₂ (stepAlloc C.d (beta0 n C.d b βg) C.gens.length))
    (fun y hy => by
      rw [hy.1 mm (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide), z₂mm])
    (gen_step hw z₂dd z₂beta z₂half z₂one z₂zero hS₂ (by rw [z₂P1]; omega) hPc₂ hHP₂ hHQ₂
      hPb hQb hgb' hfitL) (by omega) hI₀
  rw [z₂kk, Nat.sub_zero] at hrun₃
  refine WP.seq (WP.of_execWithin hrun₃ ?_)
  obtain ⟨hregs₃, hLn₃, hGL₃, hall₃, hF0₃, hF₃, hmem₃⟩ := hI₃
  rw [List.take_length] at hLn₃ hGL₃ hall₃
  rw [hA₃] at hF₃
  have q₃ : ∀ r : Fin 221, 192 ≤ r.val → r.val ≤ 207 → r ≠ frontier → y₃.regs r = z₂.regs r :=
    fun r hr hr' h => hregs₃ r hr (Fin.ne_of_val_ne (by simp; omega))
      (Fin.ne_of_val_ne (by simp; omega)) (Fin.ne_of_val_ne (by simp; omega))
      (Fin.ne_of_val_ne (by simp; omega)) (Fin.ne_of_val_ne (by simp; omega))
      (Fin.ne_of_val_ne (by simp; omega)) (Fin.ne_of_val_ne (by simp; omega)) h
  have q₃' : ∀ r : Fin 221, 212 ≤ r.val → r.val ≤ 215 → y₃.regs r = z₂.regs r :=
    fun r hr hr' => hregs₃ r (by omega) (Fin.ne_of_val_ne (by simp; omega))
      (Fin.ne_of_val_ne (by simp; omega)) (Fin.ne_of_val_ne (by simp; omega))
      (Fin.ne_of_val_ne (by simp; omega)) (Fin.ne_of_val_ne (by simp; omega))
      (Fin.ne_of_val_ne (by simp; omega)) (Fin.ne_of_val_ne (by simp; omega))
      (Fin.ne_of_val_ne (by simp; omega))
  have y₃one : y₃.regs one = 1 := by rw [q₃' one (by decide) (by decide), z₂one]
  have y₃zero : y₃.regs zero = 0 := by rw [q₃' zero (by decide) (by decide), z₂zero]
  have y₃two : y₃.regs two = 2 := by
    rw [q₃' two (by decide) (by decide), q₂' two (by decide) (by decide), y₁two]
  have y₃beta : y₃.regs beta = radix w := by
    rw [q₃ beta (by decide) (by decide) (by decide), z₂beta]
  have y₃half : y₃.regs half = w / 2 := by
    rw [q₃ half (by decide) (by decide) (by decide), z₂half]
  have y₃pc : y₃.regs pc = Pc := by
    rw [q₃ pc (by decide) (by decide) (by decide), q₂ pc (by decide) (by decide) (by decide),
      y₁pc]
  have y₃ps : y₃.regs ps = Ps := by
    rw [q₃ ps (by decide) (by decide) (by decide), q₂ ps (by decide) (by decide) (by decide),
      y₁ps]
  have hm₃x : ∀ c < f, y₃.mem c = x.mem c := fun c hc => by
    rw [hmem₃ c (by omega), hm₂x c hc]
  obtain ⟨F₃, hF₃'⟩ : ∃ F, y₃.regs frontier = F := ⟨_, rfl⟩
  rw [hF₃'] at hGL₃ hF0₃ hF₃
  by_cases hallg : ∀ g ∈ C.gens, (conjGL? P P' g).isSome
  · -- all conjugates defined: the new coset
    have hallok : y₃.regs allok = 1 := by rw [hall₃, ite_eq_left hallg]
    have hsome : C.rebase src' =
        some ⟨C.d, src', colComb C.rep P, C.gens.filterMap (conjGL? P P')⟩ := by
      rw [hreb]
      exact ite_eq_left (List.all_eq_true.2 hallg)
    wram_exec [hallok, y₃one]
    obtain ⟨z, hz, hopt, hres, hfr, hmz, hrz⟩ := finish_exec hw y₃ (C := C) (src' := src')
      (P := P) (L := C.gens.filterMap (conjGL? P P')) (F := F₃) (βR := betaR n C.d b βr)
      hF₃'
      (by rw [q₃ dd (by decide) (by decide) (by decide), z₂dd])
      y₃beta y₃half y₃one y₃two
      (by rw [q₃ crep (by decide) (by decide) (by decide),
            q₂ crep (by decide) (by decide) (by decide),
            q₁ crep (by decide) (by decide) (by decide), x₁crep]
          exact SpanBasisW.vecListAt_mono (hrep.mono_mem hm₃x) (by omega))
      (by rw [q₃ P1 (by decide) (by decide) (by decide), z₂P1]; omega)
      (fun i => by
        rw [q₃ P1 (by decide) (by decide) (by decide), hmem₃ _ (by rw [z₂P1]; have := i.2; omega)]
        exact RatVec.vecAt_mono ((hPc₂ i).mono_mem hmem₃) (by omega))
      (by rw [y₃ps]; exact SpanBasisW.vecListAt_mono (hS.mono_mem hm₃x) (by omega))
      hGL₃ (fun k j => (hrb k j).trans (le_max_left _ _)) hPbR
      (hfit.of_le (by rw [← hA₄]; omega))
    refine WP.of_execWithin hz ⟨by unfold time; rw [hA₄] at *; omega, by rw [hsome]; exact hopt,
      by omega, by rw [hal, ← hA₄]; omega, fun c hc => by rw [hmz c (by omega), hm₃x c hc],
      ?_, ?_, ?_, ?_⟩
    · rw [hrz beta (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        y₃beta]
    · rw [hrz half (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        y₃half]
    · rw [hrz pc (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), y₃pc,
        hPc]
    · rw [hrz ps (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), y₃ps,
        hPs]
  · -- some conjugate undefined: the empty coset
    have hallok : y₃.regs allok = 0 := by rw [hall₃, ite_eq_right hallg]
    have hnone : C.rebase src' = none := by
      rw [hreb]
      exact ite_eq_right (fun h => hallg (List.all_eq_true.1 h))
    have hfR : Fits w (F₃ + 2) := hfit.of_le (by omega)
    wram_exec [hallok, y₃one, y₃zero, hF₃']
    refine ⟨by unfold time; omega, ?_, by wram_simp; omega, by wram_simp; rw [hal]; omega,
      fun c hc => by wram_simp [hm₃x c hc], by wram_simp [y₃beta], by wram_simp [y₃half],
      by wram_simp [y₃pc, hPc], by wram_simp [y₃ps, hPs]⟩
    rw [hnone]
    wram_simp
    exact ⟨by omega, by simp⟩

/-- **Rebasing on renamed registers.** -/
theorem exec_rename {r w : ℕ} (gr : Fin 221 → Fin r) (hgr : gr.Injective) (hw : 2 ≤ w)
    (x : Data r) {n n' : ℕ} {C : CosetF n n'} {src' : Fin C.d → Vec n} {f b βg βr : ℕ}
    (hbeta : x.regs (gr beta) = radix w) (hhalf : x.regs (gr half) = w / 2)
    (hf : x.regs (gr frontier) = f) (hC : CosetAt w x.mem (x.regs (gr pc)) C f)
    (hS : VecListAt w x.mem (x.regs (gr ps)) src' f)
    (hsb : ∀ k l, (C.src k l).num.natAbs ≤ 2 ^ b ∧ (C.src k l).den ≤ 2 ^ b)
    (hs'b : ∀ k l, (src' k l).num.natAbs ≤ 2 ^ b ∧ (src' k l).den ≤ 2 ^ b)
    (hgb : ∀ g ∈ C.gens, ∀ i j, ratBits (g.1 i j : ℚ) ≤ βg)
    (hrb : ∀ k l, ratBits (C.rep k l) ≤ βr)
    (hfit : Fits w (f + alloc n n' C.d b βg βr C.gens.length)) :
    ∃ y, ExecWithin w (program.rename gr) x y (time n n' C.d b βg βr C.gens.length) ∧
      OptCosetAt w y.mem (y.regs (gr res)) (C.rebase src') (y.regs (gr frontier)) ∧
      f ≤ y.regs (gr res) ∧ y.regs (gr frontier) ≤ f + alloc n n' C.d b βg βr C.gens.length ∧
      (∀ c < f, y.mem c = x.mem c) ∧ y.regs (gr beta) = radix w ∧
      y.regs (gr half) = w / 2 ∧ y.regs (gr pc) = x.regs (gr pc) ∧
      y.regs (gr ps) = x.regs (gr ps) ∧ ∀ j, (∀ k, gr k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩, hframe⟩ :=
    ExecWithin.rename_post hgr (exec hw (x.comap gr) hbeta hhalf hf hC hS hsb hs'b hgb hrb hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, hframe⟩

end RebaseW

end SingleExponentialLIP.WordRAM

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword Cslib.LinearAlgebra

/-! ### Rebasing to a list: `CosetF.rebaseList` -/

namespace RebaseListW

open Algorithm

/-- Bank register `RebaseW.pc`. -/
abbrev rPc : Fin 232 := 192
/-- Bank register `RebaseW.ps`. -/
abbrev rPs : Fin 232 := 193
/-- Bank register `RebaseW.beta`. -/
abbrev rBeta : Fin 232 := 194
/-- Bank register `RebaseW.half`. -/
abbrev rHalf : Fin 232 := 195
/-- Bank register `RebaseW.frontier`. -/
abbrev rFrontier : Fin 232 := 196
/-- Bank register `RebaseW.res`. -/
abbrev rRes : Fin 232 := 197
/-- The address of the coset `C` (`CosetAt`; preserved). -/
abbrev pc : Fin 232 := 221
/-- The address of the list `S` (`VecListAt`; preserved). -/
abbrev ps : Fin 232 := 222
/-- The radix (preserved). -/
abbrev beta : Fin 232 := 223
/-- The half width `w / 2` (preserved). -/
abbrev half : Fin 232 := 224
/-- The frontier. -/
abbrev frontier : Fin 232 := 225
/-- The result: the address of the optional coset (`OptCosetAt`). -/
abbrev res : Fin 232 := 226
/-- The rank of `C`. -/
abbrev dd : Fin 232 := 227
/-- The length of `S`. -/
abbrev sl : Fin 232 := 228
/-- Constant zero. -/
abbrev zero : Fin 232 := 229
/-- Scratch. -/
abbrev t : Fin 232 := 230
/-- Constant one. -/
abbrev one : Fin 232 := 231

/-- The bank of `RebaseW`. -/
abbrev b221 : Fin 221 → Fin 232 := natBank (by norm_num)

/-- **`C.rebaseList S`**: `RebaseW` if `S` has `C.d` vectors, the empty coset otherwise. -/
def program : Code .standard 232 := ram[
  zero ← #0; one ← #1; dd ← *pc; sl ← *ps;
  if dd = sl then [ rPc ← pc; rPs ← ps; rBeta ← beta; rHalf ← half; rFrontier ← frontier;
    ⟪RebaseW.program.rename b221⟫; res ← rRes; frontier ← rFrontier ]
  else [ res ← frontier; *res ← zero; t ← res + one; *t ← zero; frontier ← t + one ] ]

/-- The instruction bound. -/
def time (n n' d b βg βr m : ℕ) : ℕ := RebaseW.time n n' d b βg βr m + 20

/-- The cells allocated. -/
def alloc (n n' d b βg βr m : ℕ) : ℕ := RebaseW.alloc n n' d b βg βr m + 2

/-- **Rebasing to a list on the word RAM** (refines `CosetF.rebaseList` exactly). For `w ≥ 2`, a
coset `C` at `pc` (`CosetAt`) and a list `S` of vectors at `ps` (`VecListAt`), below the frontier
`f`, the radix in `beta`, `w / 2` in `half`, numerators and denominators of the entries of `C.src`
and of the vectors of `S` at most `2 ^ b`, generator entries of at most `βg` bits, representative
entries of at most `βr` bits and `f + alloc n n' C.d b βg βr |C.gens|` fitting a word, the program
writes the optional coset `C.rebaseList S` (`OptCosetAt`) in `[f, frontier)` and leaves its address
in `res`, within `time n n' C.d b βg βr |C.gens|` instructions (`RebaseW` when `|S| = C.d`).
Memory below `f` and the registers `beta`, `half`, `pc`, `ps` are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 232) {n n' : ℕ} {C : CosetF n n'}
    {S : List (Vec n)} {f b βg βr : ℕ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hC : CosetAt w x.mem (x.regs pc) C f) (hS : VecListAt w x.mem (x.regs ps) S.get f)
    (hsb : ∀ k l, (C.src k l).num.natAbs ≤ 2 ^ b ∧ (C.src k l).den ≤ 2 ^ b)
    (hSb : ∀ v ∈ S, ∀ l, (v l).num.natAbs ≤ 2 ^ b ∧ (v l).den ≤ 2 ^ b)
    (hgb : ∀ g ∈ C.gens, ∀ i j, ratBits (g.1 i j : ℚ) ≤ βg)
    (hrb : ∀ k l, ratBits (C.rep k l) ≤ βr)
    (hfit : Fits w (f + alloc n n' C.d b βg βr C.gens.length)) :
    ∃ y, ExecWithin w program x y (time n n' C.d b βg βr C.gens.length) ∧
      OptCosetAt w y.mem (y.regs res) (C.rebaseList S) (y.regs frontier) ∧
      f ≤ y.regs res ∧ y.regs frontier ≤ f + alloc n n' C.d b βg βr C.gens.length ∧
      (∀ c < f, y.mem c = x.mem c) ∧ y.regs beta = radix w ∧ y.regs half = w / 2 ∧
      y.regs pc = x.regs pc ∧ y.regs ps = x.regs ps := by
  obtain ⟨Pc, hPc⟩ : ∃ p, x.regs pc = p := ⟨_, rfl⟩
  obtain ⟨Ps, hPs⟩ : ∃ p, x.regs ps = p := ⟨_, rfl⟩
  have hd : x.mem Pc = C.d := by rw [← hPc]; exact hC.2.1
  have hsl : x.mem Ps = S.length := by rw [← hPs]; exact hS.2.1
  have hal : alloc n n' C.d b βg βr C.gens.length =
      RebaseW.alloc n n' C.d b βg βr C.gens.length + 2 := rfl
  have h1 : Fits w 1 := fits_one (by omega)
  unfold program
  wram_exec [hPc, hPs, hd, hsl]
  · -- `|S| = C.d`
    have hlen : C.d = S.length := hc
    refine WP.name fun x₁ hx₁ => ?_
    have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
    have hS' : VecListAt w x.mem Ps (fun i : Fin C.d => S.get (Fin.cast hlen i)) f := by
      have := VecListAt.cast_cosets (hPs ▸ hS) hlen.symm
      simpa using this
    have hSb' : ∀ k l, (S.get (Fin.cast hlen k) l).num.natAbs ≤ 2 ^ b ∧
        (S.get (Fin.cast hlen k) l).den ≤ 2 ^ b := fun k l => hSb _ (List.get_mem _ _) l
    have hreb : C.rebaseList S = C.rebase fun i => S.get (Fin.cast hlen i) := by
      unfold CosetF.rebaseList
      exact dite_eq_left hlen
    wram_call (RebaseW.exec hw (x₁.comap b221) (C := C) (src' := fun i => S.get (Fin.cast hlen i))
        (f := f) (b := b) (βg := βg) (βr := βr)
        (by show x₁.regs rBeta = radix w; subst hx₁; wram_simp [hbeta])
        (by show x₁.regs rHalf = w / 2; subst hx₁; wram_simp [hhalf])
        (by show x₁.regs rFrontier = f; subst hx₁; wram_simp [hf])
        (by show CosetAt w x₁.mem (x₁.regs rPc) C f
            rw [em₁, show x₁.regs rPc = Pc by subst hx₁; wram_simp [hPc], ← hPc]; exact hC)
        (by show VecListAt w x₁.mem (x₁.regs rPs) _ f
            rw [em₁, show x₁.regs rPs = Ps by subst hx₁; wram_simp [hPs]]; exact hS')
        hsb hSb' hgb hrb (hfit.of_le (by rw [hal]; omega)))
      renamed (natBank_injective _) with y₁ ⟨⟨hopt₁, hlo₁, hhi₁, hmem₁, -, -, -, -⟩, hout₁⟩
    obtain ⟨R, hR⟩ : ∃ R, y₁.regs rRes = R := ⟨_, rfl⟩
    obtain ⟨F₁, hF₁⟩ : ∃ F, y₁.regs rFrontier = F := ⟨_, rfl⟩
    have hopt₁' : OptCosetAt w y₁.mem R (C.rebaseList S) F₁ := by
      rw [hreb, ← hR, ← hF₁]; exact hopt₁
    have hlo₁' : f ≤ R := hR ▸ hlo₁
    have hhi₁' : F₁ ≤ f + RebaseW.alloc n n' C.d b βg βr C.gens.length := hF₁ ▸ hhi₁
    have k₁ : ∀ r : Fin 232, 221 ≤ r.val → y₁.regs r = x₁.regs r :=
      fun r hr => hout₁ r (natBank_ne _ hr)
    have j₁ : ∀ r : Fin 232, 221 ≤ r.val → r.val ≤ 224 → x₁.regs r = x.regs r := by
      intro r hr hr'
      have n₁ : r ≠ rPc := Fin.ne_of_val_ne (by simp; omega)
      have n₂ : r ≠ rPs := Fin.ne_of_val_ne (by simp; omega)
      have n₃ : r ≠ rBeta := Fin.ne_of_val_ne (by simp; omega)
      have n₄ : r ≠ rHalf := Fin.ne_of_val_ne (by simp; omega)
      have n₅ : r ≠ rFrontier := Fin.ne_of_val_ne (by simp; omega)
      have n₆ : r ≠ zero := Fin.ne_of_val_ne (by simp; omega)
      have n₇ : r ≠ one := Fin.ne_of_val_ne (by simp; omega)
      have n₈ : r ≠ dd := Fin.ne_of_val_ne (by simp; omega)
      have n₉ : r ≠ sl := Fin.ne_of_val_ne (by simp; omega)
      subst hx₁; wram_simp
    wram_exec [hR, hF₁]
    refine ⟨by unfold time; omega, by wram_simp; exact hopt₁', by wram_simp; exact hlo₁',
      by wram_simp; rw [hal]; omega, fun c hc => by wram_simp [hmem₁ c hc, em₁], ?_, ?_, ?_, ?_⟩
    · wram_simp; rw [k₁ beta (by decide), j₁ beta (by decide) (by decide), hbeta]
    · wram_simp; rw [k₁ half (by decide), j₁ half (by decide) (by decide), hhalf]
    · wram_simp; rw [k₁ pc (by decide), j₁ pc (by decide) (by decide)]
    · wram_simp; rw [k₁ ps (by decide), j₁ ps (by decide) (by decide)]
  · -- `|S| ≠ C.d`: the empty coset
    have hlen : ¬ C.d = S.length := hc
    have hnone : C.rebaseList S = none := by
      unfold CosetF.rebaseList
      exact dite_eq_right hlen
    have hf2 : Fits w (f + 1) := hfit.of_le (by rw [hal]; omega)
    have hf3 : Fits w (f + 1 + 1) := hfit.of_le (by rw [hal]; omega)
    refine ⟨by unfold time; omega, ?_, by wram_simp [hf]; exact le_rfl,
      by wram_simp [hf]; rw [hal]; omega,
      fun c hc => by wram_simp [hf], by wram_simp [hbeta], by wram_simp [hhalf], by wram_simp,
      by wram_simp⟩
    rw [hnone]
    wram_simp [hf]
    exact ⟨by omega, by simp⟩

/-- **Rebasing to a list on renamed registers.** -/
theorem exec_rename {r w : ℕ} (gr : Fin 232 → Fin r) (hgr : gr.Injective) (hw : 2 ≤ w)
    (x : Data r) {n n' : ℕ} {C : CosetF n n'} {S : List (Vec n)} {f b βg βr : ℕ}
    (hbeta : x.regs (gr beta) = radix w) (hhalf : x.regs (gr half) = w / 2)
    (hf : x.regs (gr frontier) = f) (hC : CosetAt w x.mem (x.regs (gr pc)) C f)
    (hS : VecListAt w x.mem (x.regs (gr ps)) S.get f)
    (hsb : ∀ k l, (C.src k l).num.natAbs ≤ 2 ^ b ∧ (C.src k l).den ≤ 2 ^ b)
    (hSb : ∀ v ∈ S, ∀ l, (v l).num.natAbs ≤ 2 ^ b ∧ (v l).den ≤ 2 ^ b)
    (hgb : ∀ g ∈ C.gens, ∀ i j, ratBits (g.1 i j : ℚ) ≤ βg)
    (hrb : ∀ k l, ratBits (C.rep k l) ≤ βr)
    (hfit : Fits w (f + alloc n n' C.d b βg βr C.gens.length)) :
    ∃ y, ExecWithin w (program.rename gr) x y (time n n' C.d b βg βr C.gens.length) ∧
      OptCosetAt w y.mem (y.regs (gr res)) (C.rebaseList S) (y.regs (gr frontier)) ∧
      f ≤ y.regs (gr res) ∧ y.regs (gr frontier) ≤ f + alloc n n' C.d b βg βr C.gens.length ∧
      (∀ c < f, y.mem c = x.mem c) ∧ y.regs (gr beta) = radix w ∧
      y.regs (gr half) = w / 2 ∧ y.regs (gr pc) = x.regs (gr pc) ∧
      y.regs (gr ps) = x.regs (gr ps) ∧ ∀ j, (∀ k, gr k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩, hframe⟩ :=
    ExecWithin.rename_post hgr (exec hw (x.comap gr) hbeta hhalf hf hC hS hsb hSb hgb hrb hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, hframe⟩

end RebaseListW

end SingleExponentialLIP.WordRAM

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword Cslib.LinearAlgebra

namespace ColCombW

/-- **Closed form of `time`.** -/
theorem time_le (e m n β : ℕ) :
    time e m n β ≤ 41030 * (e + 1) * (m + 1) * (n + 1) ^ 3 * (β + 1) ^ 3 := by
  have hL := LinComb.time_le m n β β
  have hZ : 1 ≤ (m + 1) * (n + 1) ^ 3 * (β + 1) ^ 3 := Nat.one_le_iff_ne_zero.2 (by positivity)
  have hL' : LinComb.time m n β β ≤ 41000 * ((m + 1) * (n + 1) ^ 3 * (β + 1) ^ 3) := by
    calc LinComb.time m n β β ≤ 41000 * (m + 1) * (n + 1) ^ 3 * (β + 1) * (β + 1) ^ 2 := hL
      _ = 41000 * ((m + 1) * (n + 1) ^ 3 * (β + 1) ^ 3) := by ring
  have h₁ : e * (LinComb.time m n β β + 15) ≤
      (e + 1) * (41015 * ((m + 1) * (n + 1) ^ 3 * (β + 1) ^ 3)) :=
    Nat.mul_le_mul (by omega) (by omega)
  have h₂ : 1 ≤ (e + 1) * ((m + 1) * (n + 1) ^ 3 * (β + 1) ^ 3) :=
    Nat.one_le_iff_ne_zero.2 (by positivity)
  have e₁ : 41030 * (e + 1) * (m + 1) * (n + 1) ^ 3 * (β + 1) ^ 3 =
      41030 * ((e + 1) * ((m + 1) * (n + 1) ^ 3 * (β + 1) ^ 3)) := by ring
  have e₂ : (e + 1) * (41015 * ((m + 1) * (n + 1) ^ 3 * (β + 1) ^ 3)) =
      41015 * ((e + 1) * ((m + 1) * (n + 1) ^ 3 * (β + 1) ^ 3)) := by ring
  unfold time
  omega

/-- **Closed form of `alloc`.** -/
theorem alloc_le (e m n β : ℕ) :
    alloc e m n β ≤ 1003 * (e + 1) * (m + 1) * (n + 1) ^ 3 * (β + 1) ^ 2 := by
  have hL := LinComb.alloc_le m n β β
  have hL' : LinComb.alloc m n β β ≤ 1000 * ((m + 1) * (n + 1) ^ 3 * (β + 1) ^ 2) := by
    calc LinComb.alloc m n β β ≤ 1000 * (m + 1) * (n + 1) ^ 3 * (β + 1) * (β + 1) := hL
      _ = 1000 * ((m + 1) * (n + 1) ^ 3 * (β + 1) ^ 2) := by ring
  have hZ : 1 ≤ (m + 1) * (n + 1) ^ 3 * (β + 1) ^ 2 := Nat.one_le_iff_ne_zero.2 (by positivity)
  have h₁ : e * LinComb.alloc m n β β ≤ (e + 1) * (1000 * ((m + 1) * (n + 1) ^ 3 * (β + 1) ^ 2)) :=
    Nat.mul_le_mul (by omega) hL'
  have h₂ : e + 1 ≤ (e + 1) * ((m + 1) * (n + 1) ^ 3 * (β + 1) ^ 2) :=
    Nat.le_mul_of_pos_right _ (by omega)
  have e₁ : 1003 * (e + 1) * (m + 1) * (n + 1) ^ 3 * (β + 1) ^ 2 =
      1003 * ((e + 1) * ((m + 1) * (n + 1) ^ 3 * (β + 1) ^ 2)) := by ring
  have e₂ : (e + 1) * (1000 * ((m + 1) * (n + 1) ^ 3 * (β + 1) ^ 2)) =
      1000 * ((e + 1) * ((m + 1) * (n + 1) ^ 3 * (β + 1) ^ 2)) := by ring
  unfold alloc
  omega

end ColCombW

namespace ColsOfIntW

/-- `time` as a polynomial bound. -/
theorem time_le (d : ℕ) : time d ≤ 50 * (d + 1) ^ 2 := by
  unfold time
  nlinarith

/-- `alloc` as a polynomial bound. -/
theorem alloc_le (d : ℕ) : alloc d ≤ 5 * (d + 1) ^ 2 := by
  unfold alloc
  nlinarith

end ColsOfIntW

namespace ImageW

/-- **Closed form of `time`.** `ImageW.time d n' β ≤ 41100 (d + 1)⁴ (n' + 1) (β + 1)³`. -/
theorem time_le (d n' β : ℕ) : time d n' β ≤ 41100 * (d + 1) ^ 4 * (n' + 1) * (β + 1) ^ 3 := by
  have h₁ := ColsOfIntW.time_le d
  have h₂ := ColCombW.time_le d n' d β
  have hZ : (d + 1) ^ 2 ≤ (d + 1) ^ 4 * (n' + 1) * (β + 1) ^ 3 := by
    calc (d + 1) ^ 2 = (d + 1) ^ 2 * 1 * 1 := by ring
      _ ≤ (d + 1) ^ 4 * (n' + 1) * (β + 1) ^ 3 :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) (by omega)) (by omega))
          (Nat.one_le_iff_ne_zero.2 (by positivity))
  have h1 : 1 ≤ (d + 1) ^ 2 := Nat.one_le_iff_ne_zero.2 (by positivity)
  have e₁ : 41030 * (d + 1) * (n' + 1) * (d + 1) ^ 3 * (β + 1) ^ 3 =
      41030 * ((d + 1) ^ 4 * (n' + 1) * (β + 1) ^ 3) := by ring
  have e₂ : 41100 * (d + 1) ^ 4 * (n' + 1) * (β + 1) ^ 3 =
      41100 * ((d + 1) ^ 4 * (n' + 1) * (β + 1) ^ 3) := by ring
  unfold time
  omega

/-- **Closed form of `alloc`.** `ImageW.alloc d n' β ≤ 1010 (d + 1)⁴ (n' + 1) (β + 1)²`. -/
theorem alloc_le (d n' β : ℕ) : alloc d n' β ≤ 1010 * (d + 1) ^ 4 * (n' + 1) * (β + 1) ^ 2 := by
  have h₁ := ColsOfIntW.alloc_le d
  have h₂ := ColCombW.alloc_le d n' d β
  have hZ : (d + 1) ^ 2 ≤ (d + 1) ^ 4 * (n' + 1) * (β + 1) ^ 2 := by
    calc (d + 1) ^ 2 = (d + 1) ^ 2 * 1 * 1 := by ring
      _ ≤ (d + 1) ^ 4 * (n' + 1) * (β + 1) ^ 2 :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) (by omega)) (by omega))
          (Nat.one_le_iff_ne_zero.2 (by positivity))
  have e₁ : 1003 * (d + 1) * (n' + 1) * (d + 1) ^ 3 * (β + 1) ^ 2 =
      1003 * ((d + 1) ^ 4 * (n' + 1) * (β + 1) ^ 2) := by ring
  have e₂ : 1010 * (d + 1) ^ 4 * (n' + 1) * (β + 1) ^ 2 =
      1010 * ((d + 1) ^ 4 * (n' + 1) * (β + 1) ^ 2) := by ring
  unfold alloc
  omega

end ImageW

namespace GramW

/-- **Closed form of `time`.** `GramW.time n d β ≤ 3000050 (d + 1)² (n + 1)⁶ (β + 1)³`. -/
theorem time_le (n d β : ℕ) : time n d β ≤ 3000050 * (d + 1) ^ 2 * (n + 1) ^ 6 * (β + 1) ^ 3 := by
  have hF := Form.time_le n β β
  have hF' : Form.time n β β ≤ 3000000 * ((n + 1) ^ 6 * (β + 1) ^ 3) := by
    calc Form.time n β β ≤ 3000000 * (n + 1) ^ 6 * (β + 1) * (β + 1) ^ 2 := hF
      _ = 3000000 * ((n + 1) ^ 6 * (β + 1) ^ 3) := by ring
  have hZ : 1 ≤ (n + 1) ^ 6 * (β + 1) ^ 3 := Nat.one_le_iff_ne_zero.2 (by positivity)
  have hdd : d * d ≤ (d + 1) ^ 2 := by nlinarith
  have h₁ : d * d * (Form.time n β β + 20) ≤ (d + 1) ^ 2 * (3000020 * ((n + 1) ^ 6 * (β + 1) ^ 3)) :=
    Nat.mul_le_mul hdd (by omega)
  have h₂ : 1 ≤ (d + 1) ^ 2 * ((n + 1) ^ 6 * (β + 1) ^ 3) :=
    Nat.one_le_iff_ne_zero.2 (by positivity)
  have e₁ : (d + 1) ^ 2 * (3000020 * ((n + 1) ^ 6 * (β + 1) ^ 3)) =
      3000020 * ((d + 1) ^ 2 * ((n + 1) ^ 6 * (β + 1) ^ 3)) := by ring
  have e₂ : 3000050 * (d + 1) ^ 2 * (n + 1) ^ 6 * (β + 1) ^ 3 =
      3000050 * ((d + 1) ^ 2 * ((n + 1) ^ 6 * (β + 1) ^ 3)) := by ring
  unfold time GramTableW.time
  omega

/-- **Closed form of `alloc`.** `GramW.alloc n d β ≤ 16003 (d + 1)² (n + 1)⁵ (β + 1)²`. -/
theorem alloc_le (n d β : ℕ) : alloc n d β ≤ 16003 * (d + 1) ^ 2 * (n + 1) ^ 5 * (β + 1) ^ 2 := by
  have hF := Form.alloc_le n β β
  have hF' : Form.alloc n β β ≤ 16000 * ((n + 1) ^ 5 * (β + 1) ^ 2) := by
    calc Form.alloc n β β ≤ 16000 * (n + 1) ^ 5 * (β + 1) * (β + 1) := hF
      _ = 16000 * ((n + 1) ^ 5 * (β + 1) ^ 2) := by ring
  have hZ : 1 ≤ (n + 1) ^ 5 * (β + 1) ^ 2 := Nat.one_le_iff_ne_zero.2 (by positivity)
  have hdd : d * d ≤ (d + 1) ^ 2 := by nlinarith
  have h₁ : d * d * Form.alloc n β β ≤ (d + 1) ^ 2 * (16000 * ((n + 1) ^ 5 * (β + 1) ^ 2)) :=
    Nat.mul_le_mul hdd hF'
  have h₂ : (d + 1) ^ 2 ≤ (d + 1) ^ 2 * ((n + 1) ^ 5 * (β + 1) ^ 2) :=
    Nat.le_mul_of_pos_right _ (by omega)
  have h₃ : 1 ≤ (d + 1) ^ 2 := Nat.one_le_iff_ne_zero.2 (by positivity)
  have e₁ : (d + 1) ^ 2 * (16000 * ((n + 1) ^ 5 * (β + 1) ^ 2)) =
      16000 * ((d + 1) ^ 2 * ((n + 1) ^ 5 * (β + 1) ^ 2)) := by ring
  have e₂ : 16003 * (d + 1) ^ 2 * (n + 1) ^ 5 * (β + 1) ^ 2 =
      16003 * ((d + 1) ^ 2 * ((n + 1) ^ 5 * (β + 1) ^ 2)) := by ring
  unfold alloc GramTableW.alloc
  omega

end GramW

end SingleExponentialLIP.WordRAM

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword Cslib.LinearAlgebra

/-! ### Rebasing to an integral basis of a span: `CosetF.rebaseList (spanBasis H X)` -/

namespace RebaseSpanW

open Algorithm

variable {O : SquareHNFOracle} {SC : SquareHNFCode O}

/-- Bank register `SpanBasisW.pv`. -/
abbrev sPv : Fin (SC.r + 409) := ⟨SC.r + 150, by omega⟩
/-- Bank register `SpanBasisW.beta`. -/
abbrev sBeta : Fin (SC.r + 409) := ⟨SC.r + 151, by omega⟩
/-- Bank register `SpanBasisW.half`. -/
abbrev sHalf : Fin (SC.r + 409) := ⟨SC.r + 152, by omega⟩
/-- Bank register `SpanBasisW.frontier`. -/
abbrev sFrontier : Fin (SC.r + 409) := ⟨SC.r + 153, by omega⟩
/-- Bank register `SpanBasisW.res`. -/
abbrev sRes : Fin (SC.r + 409) := ⟨SC.r + 154, by omega⟩
/-- Bank register `RebaseListW.pc`. -/
abbrev lPc : Fin (SC.r + 409) := ⟨SC.r + 391, by omega⟩
/-- Bank register `RebaseListW.ps`. -/
abbrev lPs : Fin (SC.r + 409) := ⟨SC.r + 392, by omega⟩
/-- Bank register `RebaseListW.beta`. -/
abbrev lBeta : Fin (SC.r + 409) := ⟨SC.r + 393, by omega⟩
/-- Bank register `RebaseListW.half`. -/
abbrev lHalf : Fin (SC.r + 409) := ⟨SC.r + 394, by omega⟩
/-- Bank register `RebaseListW.frontier`. -/
abbrev lFrontier : Fin (SC.r + 409) := ⟨SC.r + 395, by omega⟩
/-- Bank register `RebaseListW.res`. -/
abbrev lRes : Fin (SC.r + 409) := ⟨SC.r + 396, by omega⟩
/-- The address of the coset `C` (`CosetAt`; preserved). -/
abbrev pc : Fin (SC.r + 409) := ⟨SC.r + 402, by omega⟩
/-- The address of the list `X` (`VecListAt`; preserved). -/
abbrev px : Fin (SC.r + 409) := ⟨SC.r + 403, by omega⟩
/-- The radix (preserved). -/
abbrev beta : Fin (SC.r + 409) := ⟨SC.r + 404, by omega⟩
/-- The half width `w / 2` (preserved). -/
abbrev half : Fin (SC.r + 409) := ⟨SC.r + 405, by omega⟩
/-- The frontier. -/
abbrev frontier : Fin (SC.r + 409) := ⟨SC.r + 406, by omega⟩
/-- The result: the address of the optional coset (`OptCosetAt`). -/
abbrev res : Fin (SC.r + 409) := ⟨SC.r + 407, by omega⟩
/-- The basis `spanBasis H X`. -/
abbrev t : Fin (SC.r + 409) := ⟨SC.r + 408, by omega⟩

/-- The bank of `SpanBasisW`. -/
abbrev sbank (SC : SquareHNFCode O) : Fin (SC.r + 170) → Fin (SC.r + 409) := Fin.castLE (by omega)

/-- The bank of `RebaseListW`. -/
abbrev lbank (SC : SquareHNFCode O) : Fin 232 → Fin (SC.r + 409) :=
  shiftBank SC.r 170 (by norm_num)

/-- **`C.rebaseList (spanBasis H X)`** for `H` derived from the cited normal form: the basis
(`SpanBasisW`, calling the cited code `SC`), then the rebasing (`RebaseListW`). -/
def program (SC : SquareHNFCode O) : Code .standard (SC.r + 409) := ram[
  sPv ← px; sBeta ← beta; sHalf ← half; sFrontier ← frontier;
  ⟪(SpanBasisW.program SC).rename (sbank SC)⟫; t ← sRes; frontier ← sFrontier;
  lPc ← pc; lPs ← t; lBeta ← beta; lHalf ← half; lFrontier ← frontier;
  ⟪RebaseListW.program.rename (lbank SC)⟫; res ← lRes; frontier ← lFrontier ]

/-- The instruction bound. -/
def time (SC : SquareHNFCode O) {n : ℕ} (X : List (Vec n)) (n' d b βg βr m : ℕ) : ℕ :=
  SpanBasisW.time SC X + RebaseListW.time n n' d b βg βr m + 20

/-- The cells allocated. -/
def alloc (SC : SquareHNFCode O) {n : ℕ} (X : List (Vec n)) (n' d b βg βr m : ℕ) : ℕ :=
  SpanBasisW.alloc SC X + RebaseListW.alloc n n' d b βg βr m

/-- Registers outside the bank of `SpanBasisW`. -/
theorem sbank_ne (SC : SquareHNFCode O) {c : ℕ} (hc : SC.r + c < SC.r + 409) (hc' : 170 ≤ c)
    (j : Fin (SC.r + 170)) : sbank SC j ≠ (⟨SC.r + c, hc⟩ : Fin (SC.r + 409)) := by
  intro hij
  have := congrArg Fin.val hij
  simp only [Fin.val_castLE] at this
  have := j.2
  omega

/-- Registers outside the bank of `RebaseListW`. -/
theorem lbank_ne (SC : SquareHNFCode O) {c : ℕ} (hc : SC.r + c < SC.r + 409) (hc' : 402 ≤ c)
    (j : Fin 232) : lbank SC j ≠ (⟨SC.r + c, hc⟩ : Fin (SC.r + 409)) :=
  shiftBank_ne_of_le _ _ _ j hc (Or.inr (by omega))

/-- **Rebasing to the integral basis of the span of `X` on the word RAM** (refines
`C.rebaseList (spanBasis (SquareHNFOracle.toHNFOracle O).toHermiteOracle X)`, the rebasing of
Step 3, `step3F`). For the cited program `SC` of [KB79] (`SquareHNFCode O`), `w ≥ 2`, a coset `C`
at `pc` (`CosetAt`) and a list `X` at `px` (`VecListAt`), below the frontier `f`, the radix in
`beta`, `w / 2` in `half`, numerators and denominators of the entries of `C.src` and of the basis
`spanBasis … X` at most `2 ^ b` (a height bound, from `Cost/Heights.lean`), generator entries of at
most `βg` bits, representative entries of at most `βr` bits and the largest address fitting a word,
the program writes the optional coset (`OptCosetAt`) in `[f, frontier)` and leaves its address in
`res`. The outputs of the cited program may share cells below its call frontier; nothing is
reserved before the call and everything after it is written above its final frontier. -/
theorem exec (SC : SquareHNFCode O) {w : ℕ} (hw : 2 ≤ w) (x : Data (SC.r + 409)) {n n' : ℕ}
    {C : CosetF n n'} {X : List (Vec n)} {f b βg βr : ℕ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hC : CosetAt w x.mem (x.regs pc) C f) (hX : VecListAt w x.mem (x.regs px) X.get f)
    (hsb : ∀ k l, (C.src k l).num.natAbs ≤ 2 ^ b ∧ (C.src k l).den ≤ 2 ^ b)
    (hSb : ∀ v ∈ spanBasis (SquareHNFOracle.toHNFOracle O).toHermiteOracle X, ∀ l,
      (v l).num.natAbs ≤ 2 ^ b ∧ (v l).den ≤ 2 ^ b)
    (hgb : ∀ g ∈ C.gens, ∀ i j, ratBits (g.1 i j : ℚ) ≤ βg)
    (hrb : ∀ k l, ratBits (C.rep k l) ≤ βr)
    (hfit : Fits w (f + alloc SC X n' C.d b βg βr C.gens.length)) :
    ∃ y, ExecWithin w (program SC) x y (time SC X n' C.d b βg βr C.gens.length) ∧
      OptCosetAt w y.mem (y.regs res)
        (C.rebaseList (spanBasis (SquareHNFOracle.toHNFOracle O).toHermiteOracle X))
        (y.regs frontier) ∧
      f ≤ y.regs res ∧ y.regs frontier ≤ f + alloc SC X n' C.d b βg βr C.gens.length ∧
      (∀ c < f, y.mem c = x.mem c) ∧ y.regs beta = radix w ∧ y.regs half = w / 2 ∧
      y.regs pc = x.regs pc ∧ y.regs px = x.regs px := by
  have hal : alloc SC X n' C.d b βg βr C.gens.length =
      SpanBasisW.alloc SC X + RebaseListW.alloc n n' C.d b βg βr C.gens.length := rfl
  unfold program
  wram_exec
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have g₁ : ∀ c (hc : SC.r + c < SC.r + 409), 402 ≤ c →
      x₁.regs ⟨SC.r + c, hc⟩ = x.regs ⟨SC.r + c, hc⟩ := by
    intro c hc hc'
    have n₁ : (⟨SC.r + c, hc⟩ : Fin (SC.r + 409)) ≠ sPv := Fin.ne_of_val_ne (by simp; omega)
    have n₂ : (⟨SC.r + c, hc⟩ : Fin (SC.r + 409)) ≠ sBeta := Fin.ne_of_val_ne (by simp; omega)
    have n₃ : (⟨SC.r + c, hc⟩ : Fin (SC.r + 409)) ≠ sHalf := Fin.ne_of_val_ne (by simp; omega)
    have n₄ : (⟨SC.r + c, hc⟩ : Fin (SC.r + 409)) ≠ sFrontier :=
      Fin.ne_of_val_ne (by simp; omega)
    subst hx₁; wram_simp
  obtain ⟨y₁, hy₁, hB₁, -, -, hlo₁, hhi₁, hm₁, -, -, -, hout₁⟩ :=
    SpanBasisW.exec_rename SC (sbank SC) (Fin.castLE_injective _) hw x₁ (B := X) (f := f)
      (by show x₁.regs sBeta = radix w; subst hx₁; wram_simp [hbeta])
      (by show x₁.regs sHalf = w / 2; subst hx₁; wram_simp [hhalf])
      (by show x₁.regs sFrontier = f; subst hx₁; wram_simp [hf])
      (by show VecListAt w x₁.mem (x₁.regs sPv) X.get f
          rw [em₁, show x₁.regs sPv = x.regs px by subst hx₁; wram_simp]; exact hX)
      (hfit.of_le (by rw [hal]; omega))
  refine WP.of_execWithin hy₁ ?_
  obtain ⟨B, hB⟩ : ∃ B, y₁.regs sRes = B := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁⟩ : ∃ F, y₁.regs sFrontier = F := ⟨_, rfl⟩
  have hB₁' : VecListAt w y₁.mem B
      (spanBasis (SquareHNFOracle.toHNFOracle O).toHermiteOracle X).get F₁ := by
    rw [← hB, ← hF₁]; exact hB₁
  have hlo₁' : f ≤ F₁ := hF₁ ▸ hlo₁
  have hhi₁' : F₁ ≤ f + SpanBasisW.alloc SC X := hF₁ ▸ hhi₁
  have k₁ : ∀ c (hc : SC.r + c < SC.r + 409), 402 ≤ c →
      y₁.regs ⟨SC.r + c, hc⟩ = x.regs ⟨SC.r + c, hc⟩ := fun c hc hc' => by
    rw [hout₁ _ fun j => sbank_ne SC hc (by omega) j, g₁ c hc hc']
  have hm1 : ∀ c < f, y₁.mem c = x.mem c := fun c hc => by rw [hm₁ c hc, em₁]
  wram_exec [hB, hF₁]
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
  obtain ⟨y₂, hy₂, hopt₂, hlo₂, hhi₂, hm₂, -, -, -, -, hout₂⟩ :=
    RebaseListW.exec_rename (lbank SC) (shiftBank_injective _ _ _) hw x₂ (C := C)
      (S := spanBasis (SquareHNFOracle.toHNFOracle O).toHermiteOracle X) (f := F₁) (b := b)
      (βg := βg) (βr := βr)
      (by show x₂.regs lBeta = radix w; subst hx₂; wram_simp
          rw [k₁ 404 _ (by norm_num), hbeta])
      (by show x₂.regs lHalf = w / 2; subst hx₂; wram_simp
          rw [k₁ 405 _ (by norm_num), hhalf])
      (by show x₂.regs lFrontier = F₁; subst hx₂; wram_simp)
      (by show CosetAt w x₂.mem (x₂.regs lPc) C F₁
          rw [em₂, show x₂.regs lPc = x.regs pc by subst hx₂; wram_simp; rw [k₁ 402 _ (by norm_num)]]
          exact (hC.mono_mem hm1).mono hlo₁')
      (by show VecListAt w x₂.mem (x₂.regs lPs) _ F₁
          rw [em₂, show x₂.regs lPs = B by subst hx₂; wram_simp]; exact hB₁')
      hsb hSb hgb hrb (hfit.of_le (by rw [hal]; omega))
  refine WP.of_execWithin hy₂ ?_
  obtain ⟨R, hR⟩ : ∃ R, y₂.regs lRes = R := ⟨_, rfl⟩
  obtain ⟨F₂, hF₂⟩ : ∃ F, y₂.regs lFrontier = F := ⟨_, rfl⟩
  have hopt₂' : OptCosetAt w y₂.mem R
      (C.rebaseList (spanBasis (SquareHNFOracle.toHNFOracle O).toHermiteOracle X)) F₂ := by
    rw [← hR, ← hF₂]; exact hopt₂
  have hlo₂' : F₁ ≤ R := hR ▸ hlo₂
  have hhi₂' : F₂ ≤ F₁ + RebaseListW.alloc n n' C.d b βg βr C.gens.length := hF₂ ▸ hhi₂
  have k₂ : ∀ c (hc : SC.r + c < SC.r + 409), 402 ≤ c → c ≠ 406 → c ≠ 408 →
      y₂.regs ⟨SC.r + c, hc⟩ = x.regs ⟨SC.r + c, hc⟩ := fun c hc hc' h₁ h₂ => by
    rw [hout₂ _ fun j => lbank_ne SC hc (by omega) j]
    have n₁ : (⟨SC.r + c, hc⟩ : Fin (SC.r + 409)) ≠ lPc := Fin.ne_of_val_ne (by simp; omega)
    have n₂ : (⟨SC.r + c, hc⟩ : Fin (SC.r + 409)) ≠ lPs := Fin.ne_of_val_ne (by simp; omega)
    have n₃ : (⟨SC.r + c, hc⟩ : Fin (SC.r + 409)) ≠ lBeta := Fin.ne_of_val_ne (by simp; omega)
    have n₄ : (⟨SC.r + c, hc⟩ : Fin (SC.r + 409)) ≠ lHalf := Fin.ne_of_val_ne (by simp; omega)
    have n₅ : (⟨SC.r + c, hc⟩ : Fin (SC.r + 409)) ≠ lFrontier :=
      Fin.ne_of_val_ne (by simp; omega)
    have n₆ : (⟨SC.r + c, hc⟩ : Fin (SC.r + 409)) ≠ frontier := Fin.ne_of_val_ne (by simp; omega)
    have n₇ : (⟨SC.r + c, hc⟩ : Fin (SC.r + 409)) ≠ t := Fin.ne_of_val_ne (by simp; omega)
    have : x₂.regs ⟨SC.r + c, hc⟩ = y₁.regs ⟨SC.r + c, hc⟩ := by subst hx₂; wram_simp
    rw [this, k₁ c hc hc']
  wram_exec [hR, hF₂]
  refine ⟨by unfold time; omega, by wram_simp; exact hopt₂', by wram_simp; omega,
    by wram_simp; rw [hal]; omega, fun c hc => by wram_simp [hm₂ c (by omega), em₂, hm1 c hc],
    ?_, ?_, ?_, ?_⟩
  · wram_simp; rw [k₂ 404 _ (by norm_num) (by norm_num) (by norm_num), hbeta]
  · wram_simp; rw [k₂ 405 _ (by norm_num) (by norm_num) (by norm_num), hhalf]
  · wram_simp; rw [k₂ 402 _ (by norm_num) (by norm_num) (by norm_num)]
  · wram_simp; rw [k₂ 403 _ (by norm_num) (by norm_num) (by norm_num)]

/-- **Rebasing to the integral basis of a span, on renamed registers.** -/
theorem exec_rename (SC : SquareHNFCode O) {r' w : ℕ} (gr : Fin (SC.r + 409) → Fin r')
    (hgr : gr.Injective) (hw : 2 ≤ w) (x : Data r') {n n' : ℕ} {C : CosetF n n'}
    {X : List (Vec n)} {f b βg βr : ℕ}
    (hbeta : x.regs (gr beta) = radix w) (hhalf : x.regs (gr half) = w / 2)
    (hf : x.regs (gr frontier) = f) (hC : CosetAt w x.mem (x.regs (gr pc)) C f)
    (hX : VecListAt w x.mem (x.regs (gr px)) X.get f)
    (hsb : ∀ k l, (C.src k l).num.natAbs ≤ 2 ^ b ∧ (C.src k l).den ≤ 2 ^ b)
    (hSb : ∀ v ∈ spanBasis (SquareHNFOracle.toHNFOracle O).toHermiteOracle X, ∀ l,
      (v l).num.natAbs ≤ 2 ^ b ∧ (v l).den ≤ 2 ^ b)
    (hgb : ∀ g ∈ C.gens, ∀ i j, ratBits (g.1 i j : ℚ) ≤ βg)
    (hrb : ∀ k l, ratBits (C.rep k l) ≤ βr)
    (hfit : Fits w (f + alloc SC X n' C.d b βg βr C.gens.length)) :
    ∃ y, ExecWithin w ((program SC).rename gr) x y (time SC X n' C.d b βg βr C.gens.length) ∧
      OptCosetAt w y.mem (y.regs (gr res))
        (C.rebaseList (spanBasis (SquareHNFOracle.toHNFOracle O).toHermiteOracle X))
        (y.regs (gr frontier)) ∧
      f ≤ y.regs (gr res) ∧ y.regs (gr frontier) ≤ f + alloc SC X n' C.d b βg βr C.gens.length ∧
      (∀ c < f, y.mem c = x.mem c) ∧ y.regs (gr beta) = radix w ∧ y.regs (gr half) = w / 2 ∧
      y.regs (gr pc) = x.regs (gr pc) ∧ y.regs (gr px) = x.regs (gr px) ∧
      ∀ j, (∀ k, gr k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩, hframe⟩ :=
    ExecWithin.rename_post hgr (exec SC hw (x.comap gr) hbeta hhalf hf hC hX hsb hSb hgb hrb hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, hframe⟩

end RebaseSpanW

end SingleExponentialLIP.WordRAM
