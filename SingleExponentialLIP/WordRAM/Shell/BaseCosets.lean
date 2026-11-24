import SingleExponentialLIP.Algorithm.BaseCosets
import SingleExponentialLIP.WordRAM.Shell.GramGraph
import SingleExponentialLIP.WordRAM.Shell.ShellData
import SingleExponentialLIP.WordRAM.Lattice.SpanBasis
import SingleExponentialLIP.WordRAM.Groups.CosetRelGL
import SingleExponentialLIP.WordRAM.Shell.Dichotomy
import SingleExponentialLIP.Cost.Heights

/-!
# Compact cosets of the base cases and of `R_D` on the word RAM (Step 1 of `Shell_D`, Lemma 4)

The finite comparison `Shell_D` of §3.3 of *Lattice Isomorphism in Single-Exponential Time via the
Geometry of Shortest Vectors* builds compact cosets from scratch in two places: Step 1's base case
(the transporter of small configurations, from the Gram-graph isomorphisms of [Bab16]) and the
centering `R_D` of Lemma 4. At Level F these are the functions of `Algorithm/BaseCosets.lean`,
which also proves them correct. This file implements them exactly (same outputs) on
cslib-frontier's word RAM: `zeroCosetF`, `lineCosetF`, `centerExtend`, `rD` around its recursive
call, `pointCoset` (with `pointMap` and `permGL`) and `baseCaseF`. Cosets are in the `CosetAt`
layout of `WordRAM/Groups/Cosets.lean` (`OptCosetAt` for an `Option`). The cited programs are
structure arguments: a `SquareHNFCode` ([KB79], called by `SpanBasisW` for `spanBasis`, Lemma 1)
and a `GraphIsoCode` ([Bab16], called by `GramTransporterW` for `gramTransporter`). No numbered
lemma of the paper is proved here.

## Programs

* `ZeroCosetW` (8 registers) and `LineCosetW` (9): the records of `zeroCosetF n n'` and of
  `lineCosetF o o'` (which points to the vectors `o`, `o'` in place).
* `CenterExtendW` (38): `centerExtend C o o'`; the coset itself for `o = 0`, otherwise the
  orthogonal product `C.prod (lineCosetF o o')`, built directly (the basis and the images with the
  centers appended, each generator extended by the identity on the center line).
* `RDPreW` (187) and `RDPostW` (47): by `rD_eq_ite`, `rD shell G G' F F'` is
  `if rDTest G G' F F' then (shell (centeredF G F) (centeredF G' F')).map (centerExtend · o o')
  else none` with `o = centerF G F`, `o' = centerF G' F'`. `RDPreW` evaluates the test (the sizes,
  then the squared center norms by `Form` and `RatEqW`) and, when it passes, leaves the centers and
  the centered fibers for the solver; `RDPostW` maps the solver's answer through `CenterExtendW`.
* `CoeffsW` (152): the coordinates `pointCoeffs X (s i)` of vectors `s i` in the points `X`
  (`pointCoeffs_eq_coordsF`; `ColTableW`, then `DichotomyW.Coord`).
* `PointImagesW` (124): the images `Σⱼ cᵢⱼ • Y[τ j]` (`pointMap X Y τ (s i)` for
  `cᵢ = pointCoeffs X (s i)`).
* `PermGLW` (181): `permGL s X π`, which is `relGL` of these images for `τ = π`
  (`permGL_eq_relGL`, `RelGLW`).
* `PointCosetTail` (202) and `PointCosetW` (`C.r + 211`): `pointCoset H X X' σ S` for the Hermite
  oracle `H` derived from `C : SquareHNFCode O`: the basis `s = spanBasis H X` (`SpanBasisW`), the
  coordinates of `s` (computed once and shared by all maps), the representative images under `σ`,
  and the generators `S.filterMap (permGL s X)`.
* `BaseCaseW` (`CG.r + CH.r + 228`): `baseCaseF`; the empty coset for unequal sizes, the zero-space
  map for at most one point, otherwise the Gram matrices (`GramTableW`), `GramTransporterW` and
  `PointCosetW`.

Each program has `exec` and `exec_rename` (on renamed registers, through `Code.rename`).

## Costs and heights

The named `time` and `alloc` bounds are composed from the named bounds of the called routines,
evaluated at size parameters derived at Level F from a height bound `H` of the inputs: the
height `spanHt A n H = A² + A (A n + 1) H + 2` of `spanBasis` (`ht_spanBasis_le`), the bit bounds
`coeffBits`, `imgBits`, `relBits` (from `coordsF_num_den_le` and `RatVec.sizes_dotPrefix`), the
digits `gramDigits` of the Gram matrices (`GramMatW.sizes_gramMatF`) and `|S| ≤ A²` for the
generators of the Gram automorphism group (`length_autGens_le`). The costs of the cited programs
enter through `SpanBasisW.time C X` and `GramTransporterW.time CG A ℓ`.

## Memory discipline

Every write is at or above the current frontier: no cell is reserved before a call, results of
loops are built as chains (`DichotomyW.ChainAt`) and copied to arrays afterwards
(`DichotomyW.ChainToArray`), and records are written last. Hence no cell below the frontier of a
cited call (inside `SpanBasisW` and `GramTransporterW`) is written after the call, as the aliasing
hazard of cited outputs requires, and memory below the initial frontier is never written.
-/

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword Cslib.LinearAlgebra

namespace BaseCosetsW

/-! ### The zero coset -/

namespace ZeroCosetW

/-- The source dimension `n` (preserved). -/
abbrev nn : Fin 8 := 0
/-- The target dimension `n'` (preserved). -/
abbrev nn2 : Fin 8 := 1
/-- The frontier. -/
abbrev frontier : Fin 8 := 2
/-- The result: the address of the coset, the initial frontier. -/
abbrev res : Fin 8 := 3
/-- The write pointer. -/
abbrev p : Fin 8 := 4
/-- Scratch. -/
abbrev s : Fin 8 := 5
/-- Constant one. -/
abbrev one : Fin 8 := 6
/-- Constant zero. -/
abbrev zero : Fin 8 := 7

/-- **The zero coset** `zeroCosetF n n'` at the frontier `f`: the record `[0, f + 4, f + 6, f + 8]`,
the empty lists of vectors `[0, n]` and `[0, n']`, and the empty list of matrices `[0]`. -/
def program : Code .standard 8 := ram[
  one ← #1; zero ← #0; res ← frontier; p ← frontier; s ← #4; s ← res + s;
  *p ← zero; p ← p + one; *p ← s; p ← p + one; s ← s + one; s ← s + one; *p ← s; p ← p + one;
  s ← s + one; s ← s + one; *p ← s; p ← p + one;
  *p ← zero; p ← p + one; *p ← nn; p ← p + one; *p ← zero; p ← p + one; *p ← nn2; p ← p + one;
  *p ← zero; p ← p + one; frontier ← p ]

/-- The instruction bound. -/
def time : ℕ := 30

/-- The cells allocated. -/
def alloc : ℕ := 9

/-- **The zero coset.** With `n` in `nn`, `n'` in `nn2` and `f + 9` fitting a word, the program
writes `zeroCosetF n n'` at the frontier `f` (`CosetAt`), leaves `f` in `res` and the frontier at
`f + 9`, within `time` instructions. Memory below `f` and the registers `nn`, `nn2` are
unchanged. -/
theorem exec {w : ℕ} (x : Data 8) {n n' f : ℕ} (hn : x.regs nn = n) (hn' : x.regs nn2 = n')
    (hf : x.regs frontier = f) (hfit : Fits w (f + alloc)) :
    ∃ y, ExecWithin w program x y time ∧ y.regs res = f ∧
      CosetAt w y.mem f (Algorithm.zeroCosetF n n') (y.regs frontier) ∧
      y.regs frontier = f + alloc ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs nn = n ∧ y.regs nn2 = n' := by
  have hal : alloc = 9 := rfl
  rw [hal] at hfit ⊢
  have h1 : Fits w 1 := hfit.of_le (by omega)
  have h4 : Fits w 4 := hfit.of_le (by omega)
  refine WP.exists_execWithin (WP.mono (Q := fun y t => t ≤ time ∧ y.regs res = f ∧
    y.regs frontier = f + 9 ∧ (∀ a < f, y.mem a = x.mem a) ∧ y.regs nn = n ∧ y.regs nn2 = n' ∧
    y.mem f = 0 ∧ y.mem (f + 1) = f + 4 ∧ y.mem (f + 2) = f + 6 ∧ y.mem (f + 3) = f + 8 ∧
    y.mem (f + 4) = 0 ∧ y.mem (f + 5) = n ∧ y.mem (f + 6) = 0 ∧ y.mem (f + 7) = n' ∧
    y.mem (f + 8) = 0) ?_ ?_)
  · unfold program time
    wram_exec [hf, hn, hn']
    refine ⟨by wram_simp, by wram_simp, fun a ha => by wram_simp, by wram_simp [hn],
      by wram_simp [hn'], by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp,
      by wram_simp [hn], by wram_simp, by wram_simp [hn'], by wram_simp⟩
  · rintro y t ⟨ht, hres, hfr, hmem, hnn, hnn2, c0, c1, c2, c3, c4, c5, c6, c7, c8⟩
    refine ⟨ht, hres, ⟨by omega, by rw [c0], ?_, ?_, ?_⟩, hfr, hmem, hnn, hnn2⟩
    · rw [c1]
      exact ⟨by show f + 4 + 1 + 0 < _; omega, by rw [c4], by rw [c5], fun j => j.elim0⟩
    · rw [c2]
      exact ⟨by show f + 6 + 1 + 0 < _; omega, by rw [c6], by rw [c7], fun j => j.elim0⟩
    · rw [c3]
      exact ⟨by show f + 8 + 1 + 0 ≤ _; omega, by rw [c8]; rfl, fun k hk => absurd hk (by simp)⟩

/-- **The zero coset on renamed registers.** -/
theorem exec_rename {r w : ℕ} (g : Fin 8 → Fin r) (hg : g.Injective) (x : Data r) {n n' f : ℕ}
    (hn : x.regs (g nn) = n) (hn' : x.regs (g nn2) = n') (hf : x.regs (g frontier) = f)
    (hfit : Fits w (f + alloc)) :
    ∃ y, ExecWithin w (program.rename g) x y time ∧ y.regs (g res) = f ∧
      CosetAt w y.mem f (Algorithm.zeroCosetF n n') (y.regs (g frontier)) ∧
      y.regs (g frontier) = f + alloc ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs (g nn) = n ∧ y.regs (g nn2) = n' ∧ ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec (x.comap g) hn hn' hf hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, hframe⟩

end ZeroCosetW

/-! ### The line coset -/

namespace LineCosetW

/-- The vector `o` (`VecAt`; preserved). -/
abbrev po : Fin 9 := 0
/-- The vector `o'` (`VecAt`; preserved). -/
abbrev po2 : Fin 9 := 1
/-- The frontier. -/
abbrev frontier : Fin 9 := 2
/-- The result: the address of the coset, the initial frontier. -/
abbrev res : Fin 9 := 3
/-- The write pointer. -/
abbrev p : Fin 9 := 4
/-- Scratch. -/
abbrev s : Fin 9 := 5
/-- Constant one. -/
abbrev one : Fin 9 := 6
/-- Constant zero. -/
abbrev zero : Fin 9 := 7
/-- Scratch. -/
abbrev t : Fin 9 := 8

/-- **The line coset** `lineCosetF o o'` at the frontier `f`: the record `[1, f + 4, f + 7,
f + 10]`, the lists `[1, n, →o]` and `[1, n', →o']`, and the empty list of matrices `[0]`. -/
def program : Code .standard 9 := ram[
  one ← #1; zero ← #0; res ← frontier; p ← frontier; s ← #4; s ← res + s;
  *p ← one; p ← p + one; *p ← s; p ← p + one; s ← s + one; s ← s + one; s ← s + one; *p ← s;
  p ← p + one; s ← s + one; s ← s + one; s ← s + one; *p ← s; p ← p + one;
  *p ← one; p ← p + one; t ← *po; *p ← t; p ← p + one; *p ← po; p ← p + one;
  *p ← one; p ← p + one; t ← *po2; *p ← t; p ← p + one; *p ← po2; p ← p + one;
  *p ← zero; p ← p + one; frontier ← p ]

/-- The instruction bound. -/
def time : ℕ := 40

/-- The cells allocated. -/
def alloc : ℕ := 11

/-- **The line coset.** For vectors `o` at `po` and `o'` at `po2` (`VecAt`) below the frontier `f`
and `f + 11` fitting a word, the program writes `lineCosetF o o'` at `f` (`CosetAt`), leaves `f` in
`res` and the frontier at `f + 11`, within `time` instructions. Memory below `f` and the registers
`po`, `po2` are unchanged. -/
theorem exec {w : ℕ} (x : Data 9) {n n' f : ℕ} {o : Algorithm.Vec n} {o' : Algorithm.Vec n'}
    (ho : VecAt w x.mem (x.regs po) o f) (ho' : VecAt w x.mem (x.regs po2) o' f)
    (hf : x.regs frontier = f) (hfit : Fits w (f + alloc)) :
    ∃ y, ExecWithin w program x y time ∧ y.regs res = f ∧
      CosetAt w y.mem f (Algorithm.lineCosetF o o') (y.regs frontier) ∧
      y.regs frontier = f + alloc ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs po = x.regs po ∧ y.regs po2 = x.regs po2 := by
  have hal : alloc = 11 := rfl
  rw [hal] at hfit ⊢
  obtain ⟨P, hP⟩ : ∃ v, x.regs po = v := ⟨_, rfl⟩
  obtain ⟨P', hP'⟩ : ∃ v, x.regs po2 = v := ⟨_, rfl⟩
  rw [hP] at ho ⊢
  rw [hP'] at ho' ⊢
  have hon : x.mem P = n := ho.2.1
  have hon' : x.mem P' = n' := ho'.2.1
  have hPf : P < f := by have := ho.1; omega
  have hP'f : P' < f := by have := ho'.1; omega
  have h1 : Fits w 1 := hfit.of_le (by omega)
  have h4 : Fits w 4 := hfit.of_le (by omega)
  refine WP.exists_execWithin (WP.mono (Q := fun y t => t ≤ time ∧ y.regs res = f ∧
    y.regs frontier = f + 11 ∧ (∀ a < f, y.mem a = x.mem a) ∧ y.regs po = P ∧ y.regs po2 = P' ∧
    y.mem f = 1 ∧ y.mem (f + 1) = f + 4 ∧ y.mem (f + 2) = f + 7 ∧ y.mem (f + 3) = f + 10 ∧
    y.mem (f + 4) = 1 ∧ y.mem (f + 5) = n ∧ y.mem (f + 6) = P ∧ y.mem (f + 7) = 1 ∧
    y.mem (f + 8) = n' ∧ y.mem (f + 9) = P' ∧ y.mem (f + 10) = 0) ?_ ?_)
  · unfold program time
    wram_exec [hf, hP, hP', hon, hon']
    refine ⟨by wram_simp, by wram_simp, fun a ha => by wram_simp, by wram_simp [hP],
      by wram_simp [hP'], by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp,
      by wram_simp, by wram_simp [hP], by wram_simp, by wram_simp, by wram_simp [hP'],
      by wram_simp⟩
  · rintro y t ⟨ht, hres, hfr, hmem, hpo, hpo2, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10⟩
    refine ⟨ht, hres, ⟨by omega, by rw [c0], ?_, ?_, ?_⟩, hfr, hmem, hpo, hpo2⟩
    · rw [c1]
      refine ⟨by show f + 4 + 1 + 1 < _; omega, by rw [c4], by rw [c5], fun j => ?_⟩
      have hj : (j : ℕ) = 0 := Nat.lt_one_iff.1 j.2
      rw [hj, show f + 4 + 2 + 0 = f + 6 by omega, c6]
      exact (ho.mono_mem hmem).mono (by omega)
    · rw [c2]
      refine ⟨by show f + 7 + 1 + 1 < _; omega, by rw [c7], by rw [c8], fun j => ?_⟩
      have hj : (j : ℕ) = 0 := Nat.lt_one_iff.1 j.2
      rw [hj, show f + 7 + 2 + 0 = f + 9 by omega, c9]
      exact (ho'.mono_mem hmem).mono (by omega)
    · rw [c3]
      exact ⟨by show f + 10 + 1 + 0 ≤ _; omega, by rw [c10]; rfl, fun k hk => absurd hk (by simp)⟩

/-- **The line coset on renamed registers.** -/
theorem exec_rename {r w : ℕ} (g : Fin 9 → Fin r) (hg : g.Injective) (x : Data r) {n n' f : ℕ}
    {o : Algorithm.Vec n} {o' : Algorithm.Vec n'}
    (ho : VecAt w x.mem (x.regs (g po)) o f) (ho' : VecAt w x.mem (x.regs (g po2)) o' f)
    (hf : x.regs (g frontier) = f) (hfit : Fits w (f + alloc)) :
    ∃ y, ExecWithin w (program.rename g) x y time ∧ y.regs (g res) = f ∧
      CosetAt w y.mem f (Algorithm.lineCosetF o o') (y.regs (g frontier)) ∧
      y.regs (g frontier) = f + alloc ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs (g po) = x.regs (g po) ∧ y.regs (g po2) = x.regs (g po2) ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec (x.comap g) ho ho' hf hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, hframe⟩

end LineCosetW

/-! ### Level F: the extension by the center line -/

section CenterExtendF

open Algorithm

variable {n n' : ℕ}

/-- For `o = 0` the extension is the coset itself. -/
theorem centerExtend_of_eq_zero {C : CosetF n n'} {o : Vec n} {o' : Vec n'} (h : o = 0) :
    centerExtend C o o' = C := by
  unfold centerExtend
  exact ite_eq_left h

/-- For `o ≠ 0` the extension is the orthogonal product with the line coset. -/
theorem centerExtend_of_ne_zero {C : CosetF n n'} {o : Vec n} {o' : Vec n'} (h : o ≠ 0) :
    centerExtend C o o' = C.prod (lineCosetF o o') := by
  unfold centerExtend
  exact ite_eq_right h

/-- The generators of the product with a line coset: `diag(g, 1)` for the generators `g`. -/
theorem prod_lineCosetF_gens (C : CosetF n n') (o : Vec n) (o' : Vec n') :
    (C.prod (lineCosetF o o')).gens = C.gens.map fun g => blockGL g 1 := by
  show C.gens.map (fun g => blockGL g 1) ++ ([] : List (GL (Fin 1) ℤ)).map _ = _
  rw [List.map_nil, List.append_nil]

/-- The entries of `diag(A, 1)`. -/
theorem blockMat_one_apply {d : ℕ} (A : Matrix (Fin d) (Fin d) ℤ) (i j : Fin (d + 1)) :
    blockMat A (1 : Matrix (Fin 1) (Fin 1) ℤ) i j =
      if hi : (i : ℕ) < d then (if hj : (j : ℕ) < d then A ⟨i, hi⟩ ⟨j, hj⟩ else 0)
      else (if (j : ℕ) < d then 0 else 1) := by
  induction i using Fin.addCases with
  | left i =>
    induction j using Fin.addCases with
    | left j => simp
    | right j => simp
  | right i =>
    induction j using Fin.addCases with
    | left j => simp
    | right j =>
      have hi : i = 0 := Subsingleton.elim _ _
      have hj : j = 0 := Subsingleton.elim _ _
      subst hi hj
      simp

/-- A vector is zero exactly when all its entries have numerator `0`. -/
theorem vec_eq_zero_iff_num {o : Vec n} : o = 0 ↔ ∀ k : Fin n, (o k).num.natAbs = 0 := by
  constructor
  · rintro rfl k
    simp
  · intro h
    funext k
    have := h k
    rw [Int.natAbs_eq_zero, Rat.num_eq_zero] at this
    exact this

end CenterExtendF

/-! ### Memory helpers -/

/-- A write above an address does not change it. -/
theorem upd_lt {m : ℕ → ℕ} {a b v : ℕ} (h : a < b) : Function.update m b v a = m a :=
  Function.update_of_ne (Nat.ne_of_lt h) v m

/-! ### Small integers in memory -/

namespace SectionsZero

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

end SectionsZero

/-! ### The extension by the center line on the word RAM -/

namespace CenterExtendW

open Algorithm

/-- The coset `C` (`CosetAt`; preserved). -/
abbrev pc : Fin 38 := 0
/-- The vector `o` (`VecAt`; preserved). -/
abbrev po : Fin 38 := 1
/-- The vector `o'` (`VecAt`; preserved). -/
abbrev po2 : Fin 38 := 2
/-- The frontier. -/
abbrev frontier : Fin 38 := 3
/-- The result: the address of the extended coset. -/
abbrev res : Fin 38 := 4
/-- The flag `o = 0` of the zero test. -/
abbrev z : Fin 38 := 5
/-- Loop index. -/
abbrev i : Fin 38 := 6
/-- Scratch. -/
abbrev t : Fin 38 := 7
/-- Scratch. -/
abbrev s : Fin 38 := 8
/-- Constant one. -/
abbrev one : Fin 38 := 9
/-- Constant zero. -/
abbrev zero : Fin 38 := 10
/-- Constant two. -/
abbrev two : Fin 38 := 11
/-- Constant three. -/
abbrev three : Fin 38 := 12
/-- The dimension `n` of `o`. -/
abbrev nn : Fin 38 := 13
/-- The dimension `n'` of `o'`. -/
abbrev nn2 : Fin 38 := 14
/-- The rank `d` of `C`. -/
abbrev dd : Fin 38 := 15
/-- `d + 1`. -/
abbrev d1 : Fin 38 := 16
/-- The basis of `C`. -/
abbrev csrc : Fin 38 := 17
/-- The representative images of `C`. -/
abbrev crep : Fin 38 := 18
/-- The generators of `C`. -/
abbrev cgl : Fin 38 := 19
/-- Their number `m`. -/
abbrev mm : Fin 38 := 20
/-- The new basis. -/
abbrev S2 : Fin 38 := 21
/-- The new representative images. -/
abbrev R2 : Fin 38 := 22
/-- The integer `0`. -/
abbrev Z0 : Fin 38 := 23
/-- The integer `1`. -/
abbrev Z1 : Fin 38 := 24
/-- The first new table. -/
abbrev TB : Fin 38 := 25
/-- The new list of generators. -/
abbrev GL2 : Fin 38 := 26
/-- The new coset record. -/
abbrev P2 : Fin 38 := 27
/-- `(d + 1)²`. -/
abbrev sq : Fin 38 := 28
/-- `(d + 1)² + 2`: the size of a new table. -/
abbrev stride : Fin 38 := 29
/-- Generator index. -/
abbrev k : Fin 38 := 30
/-- The current new table. -/
abbrev T : Fin 38 := 31
/-- The table of the current generator. -/
abbrev G : Fin 38 := 32
/-- Entry index. -/
abbrev e : Fin 38 := 33
/-- Row of the entry. -/
abbrev ii : Fin 38 := 34
/-- Column of the entry. -/
abbrev jj : Fin 38 := 35
/-- The pointer written. -/
abbrev ptr : Fin 38 := 36
/-- Source address of a copy. -/
abbrev u : Fin 38 := 37

/-- One entry of the zero test: `z ← 0` if the numerator of `o i` is nonzero (its block has a
nonzero digit count). -/
def zeroBody : Code .standard 38 := ram[
  t ← po + one; t ← t + i; t ← *t; t ← *t; t ← t + one; t ← *t;
  if t = zero then [ z ← z ] else [ z ← zero ]; i ← i + one ]

/-- The zero test of `o`. -/
def zeroLoop : Code .standard 38 := .loop (.lt i nn) zeroBody

/-- The invariant of the zero test after `j` entries. -/
def ZInv (y₀ : Data 38) {n : ℕ} (o : Vec n) (j : ℕ) (y : Data 38) : Prop :=
  (∀ q : Fin 38, q ≠ t → q ≠ z → q ≠ i → y.regs q = y₀.regs q) ∧ y.mem = y₀.mem ∧
    y.regs z = if ∀ l : Fin n, (l : ℕ) < j → o l = 0 then 1 else 0

/-- **One entry of the zero test.** -/
theorem zeroBody_exec {w : ℕ} (y₀ : Data 38) {n P f : ℕ} {o : Vec n} (hpo : y₀.regs po = P)
    (hone : y₀.regs one = 1) (hzero : y₀.regs zero = 0) (ho : VecAt w y₀.mem P o f)
    (hfit : Fits w f) (y : Data 38) (hy : ZInv y₀ o (y.regs i) y) (hlt : y.regs i < n) :
    ∃ y', ExecWithin w zeroBody y y' 10 ∧ ZInv y₀ o (y.regs i + 1) y' ∧
      y'.regs i = y.regs i + 1 := by
  obtain ⟨j, hj⟩ : ∃ j, y.regs i = j := ⟨_, rfl⟩
  rw [hj] at hy hlt ⊢
  obtain ⟨hregs, hmem, hz⟩ := hy
  have r_po : y.regs po = P := by rw [hregs po (by decide) (by decide) (by decide), hpo]
  have r_one : y.regs one = 1 := by rw [hregs one (by decide) (by decide) (by decide), hone]
  have r_zero : y.regs zero = 0 := by rw [hregs zero (by decide) (by decide) (by decide), hzero]
  obtain ⟨hPf, -, hent⟩ := ho
  obtain ⟨hR1, hnum, -⟩ := hent ⟨j, hlt⟩
  obtain ⟨R, hR⟩ : ∃ v, y₀.mem (P + 1 + j) = v := ⟨_, rfl⟩
  rw [hR] at hR1 hnum
  obtain ⟨N, hN⟩ : ∃ v, y₀.mem R = v := ⟨_, rfl⟩
  rw [hN] at hnum
  obtain ⟨-, hNat⟩ := hnum
  have hNlt : N + 1 < f := by have := hNat.2; unfold blockEnd at this; omega
  obtain ⟨D, hD⟩ : ∃ v, y₀.mem (N + 1) = v := ⟨_, rfl⟩
  have hiff : o ⟨j, hlt⟩ = 0 ↔ D = 0 := by
    rw [← hD, ← holds_eq_zero_iff_cosets hNat.1, Int.natAbs_eq_zero, Rat.num_eq_zero]
  have hm₁ : y.mem (P + 1 + j) = R := by rw [hmem, hR]
  have hm₂ : y.mem R = N := by rw [hmem, hN]
  have hm₃ : y.mem (N + 1) = D := by rw [hmem, hD]
  have hf₁ : Fits w (P + 1 + j) := hfit.of_le (by omega)
  have hf₂ : Fits w (N + 1) := hfit.of_le (by omega)
  have hf₃ : Fits w (j + 1) := hfit.of_le (by omega)
  have hf₄ : Fits w (P + 1) := hfit.of_le (by omega)
  unfold zeroBody
  by_cases hD0 : D = 0
  · wram_exec [r_po, r_one, hj, hm₁, hm₂, hm₃, hD0, r_zero]
    refine ⟨⟨fun q h₁ h₂ h₃ => ?_, by wram_simp [hmem], ?_⟩, by wram_simp⟩
    · wram_simp; exact hregs q h₁ h₂ h₃
    · wram_simp
      rw [hz]
      refine if_congr ⟨fun h l hl => ?_, fun h l hl => h l (by omega)⟩ rfl rfl
      rcases Nat.lt_succ_iff_lt_or_eq.1 hl with hl' | hl'
      · exact h l hl'
      · have : l = ⟨j, hlt⟩ := Fin.ext hl'
        rw [this]
        exact hiff.2 hD0
  · wram_exec [r_po, r_one, hj, hm₁, hm₂, hm₃, r_zero]
    refine ⟨⟨fun q h₁ h₂ h₃ => ?_, by wram_simp [hmem], ?_⟩, by wram_simp⟩
    · wram_simp; exact hregs q h₁ h₂ h₃
    · wram_simp
      rw [ite_eq_right]
      intro h
      exact hD0 (hiff.1 (h ⟨j, hlt⟩ (by simp)))

/-! #### Copying pointer cells -/

/-- Copy one cell: `mem (ptr + i) ← mem (u + i)`. -/
def copyBody : Code .standard 38 := ram[ s ← u + i; s ← *s; t ← ptr + i; *t ← s; i ← i + one ]

/-- Copy `dd` cells from `u` to `ptr`. -/
def copyLoop : Code .standard 38 := .loop (.lt i dd) copyBody

/-- **Copying `N` cells** from `U` to `D ≥ U + N`. -/
theorem copyLoop_exec {w : ℕ} (y₀ : Data 38) {U D N : ℕ} (hu : y₀.regs u = U)
    (hptr : y₀.regs ptr = D) (hdd : y₀.regs dd = N) (hi : y₀.regs i = 0) (hone : y₀.regs one = 1)
    (hUD : U + N ≤ D) (hfit : Fits w (D + N)) :
    ∃ y, ExecWithin w copyLoop y₀ y (N * 7 + 2) ∧
      (∀ q : Fin 38, q ≠ s → q ≠ t → q ≠ i → y.regs q = y₀.regs q) ∧
      (∀ l < N, y.mem (D + l) = y₀.mem (U + l)) ∧
      (∀ a, ¬(D ≤ a ∧ a < D + N) → y.mem a = y₀.mem a) := by
  obtain ⟨y, hrun, hR, -, hpre, hout⟩ := DichotomyW.prefix_loop (idx := i) (lim := dd) (N := N)
    (T := 5) (D := D) (body := copyBody)
    (fun y => ∀ q : Fin 38, q ≠ s → q ≠ t → q ≠ i → y.regs q = y₀.regs q)
    (fun l => y₀.mem (U + l)) y₀.mem
    (fun y hy => by rw [hy dd (by decide) (by decide) (by decide), hdd])
    (fun y hy hlt hm => by
      obtain ⟨l, hl⟩ : ∃ l, y.regs i = l := ⟨_, rfl⟩
      rw [hl] at hlt hm ⊢
      have r_u : y.regs u = U := by rw [hy u (by decide) (by decide) (by decide), hu]
      have r_ptr : y.regs ptr = D := by rw [hy ptr (by decide) (by decide) (by decide), hptr]
      have r_one : y.regs one = 1 := by rw [hy one (by decide) (by decide) (by decide), hone]
      have c₁ : y.mem (U + l) = y₀.mem (U + l) := hm _ (by omega)
      have hf₁ : Fits w (U + l) := hfit.of_le (by omega)
      have hf₂ : Fits w (D + l) := hfit.of_le (by omega)
      have hf₃ : Fits w (l + 1) := hfit.of_le (by omega)
      unfold copyBody
      wram_exec [r_u, hl, c₁, r_ptr, r_one]
      refine ⟨fun q h₁ h₂ h₃ => ?_, by wram_simp, by wram_simp⟩
      wram_simp
      exact hy q h₁ h₂ h₃)
    (fun _ _ _ _ => rfl) hi rfl
  exact ⟨y, hrun, hR, hpre, hout⟩

/-! #### The tables of the new generators -/

/-- The pointer written into the cell `e` of the table of `diag(g, 1)`, for the table of `g` at
`Gv` (rank `d`) and the integers `0`, `1` at `z0`, `z1`. -/
def entryVal (m : ℕ → ℕ) (Gv d z0 z1 e : ℕ) : ℕ :=
  if e / (d + 1) < d then
    (if e % (d + 1) < d then m (e / (d + 1) * d + e % (d + 1) + Gv + 2) else z0)
  else (if e % (d + 1) < d then z0 else z1)

/-- `entryVal` reads only the table of `g`. -/
theorem entryVal_congr {m m' : ℕ → ℕ} {Gv d z0 z1 e : ℕ}
    (h : ∀ a, Gv + 2 ≤ a → a < Gv + 2 + d * d → m' a = m a) :
    entryVal m' Gv d z0 z1 e = entryVal m Gv d z0 z1 e := by
  unfold entryVal
  split_ifs with h₁ h₂
  · exact h _ (by omega) (by have := rowMajor_lt (k := d) (l := d) h₁ h₂; omega)
  · rfl
  · rfl
  · rfl

/-- One entry of a new table. -/
def entryBody : Code .standard 38 := ram[
  ii ← e / d1; jj ← e % d1;
  if ii < dd then [
    if jj < dd then [ t ← ii * dd; t ← t + jj; t ← t + G; t ← t + two; ptr ← *t ]
    else [ ptr ← Z0 ] ]
  else [ if jj < dd then [ ptr ← Z0 ] else [ ptr ← Z1 ] ];
  t ← T + two; t ← t + e; *t ← ptr; e ← e + one ]

/-- All entries of a new table. -/
def entryLoop : Code .standard 38 := .loop (.lt e sq) entryBody

/-- **The entries of a new table.** -/
theorem entryLoop_exec {w : ℕ} (y₀ : Data 38) {d Gv z0 z1 Tv Q : ℕ}
    (hQ : (d + 1) * (d + 1) = Q)
    (hdd : y₀.regs dd = d) (hd1 : y₀.regs d1 = d + 1) (hG : y₀.regs G = Gv)
    (hZ0 : y₀.regs Z0 = z0) (hZ1 : y₀.regs Z1 = z1) (hT : y₀.regs T = Tv)
    (htwo : y₀.regs two = 2) (hone : y₀.regs one = 1) (hsq : y₀.regs sq = Q)
    (he : y₀.regs e = 0) (hGT : Gv + 2 + d * d ≤ Tv)
    (hfit : Fits w (Tv + 2 + Q)) :
    ∃ y, ExecWithin w entryLoop y₀ y (Q * 17 + 2) ∧
      (∀ q : Fin 38, q ≠ t → q ≠ ii → q ≠ jj → q ≠ ptr → q ≠ e → y.regs q = y₀.regs q) ∧
      (∀ l < Q, y.mem (Tv + 2 + l) = entryVal y₀.mem Gv d z0 z1 l) ∧
      (∀ a, ¬(Tv + 2 ≤ a ∧ a < Tv + 2 + Q) → y.mem a = y₀.mem a) := by
  subst hQ
  obtain ⟨y, hrun, hR, -, hpre, hout⟩ := DichotomyW.prefix_loop (idx := e) (lim := sq)
    (N := (d + 1) * (d + 1)) (T := 15) (D := Tv + 2) (body := entryBody)
    (fun y => ∀ q : Fin 38, q ≠ t → q ≠ ii → q ≠ jj → q ≠ ptr → q ≠ e → y.regs q = y₀.regs q)
    (entryVal y₀.mem Gv d z0 z1) y₀.mem
    (fun y hy => by
      rw [hy sq (by decide) (by decide) (by decide) (by decide) (by decide), hsq])
    (fun y hy hlt hm => by
      obtain ⟨l, hl⟩ : ∃ l, y.regs e = l := ⟨_, rfl⟩
      rw [hl] at hlt hm ⊢
      have r_dd : y.regs dd = d := by
        rw [hy dd (by decide) (by decide) (by decide) (by decide) (by decide), hdd]
      have r_d1 : y.regs d1 = d + 1 := by
        rw [hy d1 (by decide) (by decide) (by decide) (by decide) (by decide), hd1]
      have r_G : y.regs G = Gv := by
        rw [hy G (by decide) (by decide) (by decide) (by decide) (by decide), hG]
      have r_Z0 : y.regs Z0 = z0 := by
        rw [hy Z0 (by decide) (by decide) (by decide) (by decide) (by decide), hZ0]
      have r_Z1 : y.regs Z1 = z1 := by
        rw [hy Z1 (by decide) (by decide) (by decide) (by decide) (by decide), hZ1]
      have r_T : y.regs T = Tv := by
        rw [hy T (by decide) (by decide) (by decide) (by decide) (by decide), hT]
      have r_two : y.regs two = 2 := by
        rw [hy two (by decide) (by decide) (by decide) (by decide) (by decide), htwo]
      have r_one : y.regs one = 1 := by
        rw [hy one (by decide) (by decide) (by decide) (by decide) (by decide), hone]
      have hdl : l / (d + 1) * (d + 1) + l % (d + 1) = l := by
        rw [Nat.mul_comm]; exact Nat.div_add_mod l (d + 1)
      have hf₀ : Fits w (Tv + 2 + l) := hfit.of_le (by omega)
      have hf₁ : Fits w (l + 1) := hfit.of_le (by omega)
      have hf₂ : Fits w (l / (d + 1)) := hfit.of_le (by have := Nat.div_le_self l (d + 1); omega)
      have hf₃ : Fits w (l % (d + 1)) := hfit.of_le (by have := Nat.mod_le l (d + 1); omega)
      have hf₄ : Fits w (Tv + 2) := hfit.of_le (by omega)
      unfold entryBody
      by_cases h₁ : l / (d + 1) < d
      · by_cases h₂ : l % (d + 1) < d
        · have hrm := rowMajor_lt (k := d) (l := d) h₁ h₂
          have c₁ : y.mem (l / (d + 1) * d + l % (d + 1) + Gv + 2) =
              y₀.mem (l / (d + 1) * d + l % (d + 1) + Gv + 2) := hm _ (by omega)
          have hf₅ : Fits w (l / (d + 1) * d) := hfit.of_le (by omega)
          have hf₆ : Fits w (l / (d + 1) * d + l % (d + 1)) := hfit.of_le (by omega)
          have hf₇ : Fits w (l / (d + 1) * d + l % (d + 1) + Gv) := hfit.of_le (by omega)
          have hf₈ : Fits w (l / (d + 1) * d + l % (d + 1) + Gv + 2) := hfit.of_le (by omega)
          have hv : entryVal y₀.mem Gv d z0 z1 l =
              y₀.mem (l / (d + 1) * d + l % (d + 1) + Gv + 2) := by
            unfold entryVal; rw [ite_eq_left h₁, ite_eq_left h₂]
          wram_exec [hl, r_d1, r_dd, h₁, h₂, r_G, r_two, c₁, r_T, r_one]
          refine ⟨fun q q₁ q₂ q₃ q₄ q₅ => ?_, by wram_simp, ?_⟩
          · wram_simp; exact hy q q₁ q₂ q₃ q₄ q₅
          · rw [hv]; wram_simp
        · have hv : entryVal y₀.mem Gv d z0 z1 l = z0 := by
            unfold entryVal; rw [ite_eq_left h₁, ite_eq_right h₂]
          wram_exec [hl, r_d1, r_dd, h₁, h₂, r_Z0, r_two, r_T, r_one]
          refine ⟨fun q q₁ q₂ q₃ q₄ q₅ => ?_, by wram_simp, ?_⟩
          · wram_simp; exact hy q q₁ q₂ q₃ q₄ q₅
          · rw [hv]; wram_simp
      · by_cases h₂ : l % (d + 1) < d
        · have hv : entryVal y₀.mem Gv d z0 z1 l = z0 := by
            unfold entryVal; rw [ite_eq_right h₁, ite_eq_left h₂]
          wram_exec [hl, r_d1, r_dd, h₁, h₂, r_Z0, r_two, r_T, r_one]
          refine ⟨fun q q₁ q₂ q₃ q₄ q₅ => ?_, by wram_simp, ?_⟩
          · wram_simp; exact hy q q₁ q₂ q₃ q₄ q₅
          · rw [hv]; wram_simp
        · have hv : entryVal y₀.mem Gv d z0 z1 l = z1 := by
            unfold entryVal; rw [ite_eq_right h₁, ite_eq_right h₂]
          wram_exec [hl, r_d1, r_dd, h₁, h₂, r_Z1, r_two, r_T, r_one]
          refine ⟨fun q q₁ q₂ q₃ q₄ q₅ => ?_, by wram_simp, ?_⟩
          · wram_simp; exact hy q q₁ q₂ q₃ q₄ q₅
          · rw [hv]; wram_simp)
    (fun _ _ _ _ _ _ => rfl) he rfl
  exact ⟨y, hrun, hR, hpre, hout⟩

/-- One new table: the pointer to the table of the generator `k`, the header `d + 1, d + 1`, and
the entries. -/
def tableBody : Code .standard 38 := ram[
  t ← cgl + one; t ← t + k; G ← *t; *T ← d1; t ← T + one; *t ← d1; e ← #0; ⟪entryLoop⟫;
  T ← T + stride; k ← k + one ]

/-- All new tables. -/
def tablesLoop : Code .standard 38 := .loop (.lt k mm) tableBody

/-- The invariant of the tables loop after `kk` tables of size `S = Q + 2` (`Q = (d + 1)²`),
from the data `y₀` at its start. -/
def TInv (y₀ : Data 38) (d TBv cglv z0 z1 S Q : ℕ) (kk : ℕ) (y : Data 38) : Prop :=
  (∀ q : Fin 38, q ≠ t → q ≠ ii → q ≠ jj → q ≠ ptr → q ≠ e → q ≠ G → q ≠ T → q ≠ k →
    y.regs q = y₀.regs q) ∧
  y.regs T = TBv + kk * S ∧
  (∀ k' < kk, y.mem (TBv + k' * S) = d + 1 ∧ y.mem (TBv + k' * S + 1) = d + 1 ∧
    ∀ l < Q, y.mem (TBv + k' * S + 2 + l) = entryVal y₀.mem (y₀.mem (cglv + 1 + k')) d z0 z1 l) ∧
  (∀ a, ¬(TBv ≤ a ∧ a < TBv + kk * S) → y.mem a = y₀.mem a)

/-- **One new table.** -/
theorem tableBody_exec {w : ℕ} (y₀ : Data 38) {d m TBv cglv z0 z1 S Q : ℕ}
    (hQ : (d + 1) * (d + 1) = Q) (hSQ : S = Q + 2)
    (hdd : y₀.regs dd = d) (hd1 : y₀.regs d1 = d + 1) (hcgl : y₀.regs cgl = cglv)
    (hZ0 : y₀.regs Z0 = z0) (hZ1 : y₀.regs Z1 = z1) (htwo : y₀.regs two = 2)
    (hone : y₀.regs one = 1) (hsq : y₀.regs sq = Q) (hstride : y₀.regs stride = S)
    (hcglT : cglv + 1 + m ≤ TBv)
    (hGT : ∀ k' < m, y₀.mem (cglv + 1 + k') + 2 + d * d ≤ TBv)
    (hfit : Fits w (TBv + m * S)) (y : Data 38)
    (hy : TInv y₀ d TBv cglv z0 z1 S Q (y.regs k) y) (hlt : y.regs k < m) :
    ∃ y', ExecWithin w tableBody y y' (Q * 17 + 11) ∧
      TInv y₀ d TBv cglv z0 z1 S Q (y.regs k + 1) y' ∧ y'.regs k = y.regs k + 1 := by
  obtain ⟨kk, hkk⟩ : ∃ v, y.regs k = v := ⟨_, rfl⟩
  rw [hkk] at hy hlt ⊢
  obtain ⟨hregs, hT, hdone, hout⟩ := hy
  have r q (h₁ : q ≠ t) (h₂ : q ≠ ii) (h₃ : q ≠ jj) (h₄ : q ≠ ptr) (h₅ : q ≠ e) (h₆ : q ≠ G)
      (h₇ : q ≠ T) (h₈ : q ≠ k) : y.regs q = y₀.regs q := hregs q h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
  have r_cgl : y.regs cgl = cglv := by rw [r cgl (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide), hcgl]
  have r_one : y.regs one = 1 := by rw [r one (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide), hone]
  have r_d1 : y.regs d1 = d + 1 := by rw [r d1 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide), hd1]
  have r_stride : y.regs stride = S := by rw [r stride (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hstride]
  have hTk : TBv + kk * S + S ≤ TBv + m * S := by
    have := Nat.mul_le_mul_right S (show kk + 1 ≤ m by omega)
    rw [Nat.succ_mul] at this
    omega
  have hmS : m ≤ m * S := Nat.le_mul_of_pos_right m (by omega)
  have c₁ : y.mem (cglv + 1 + kk) = y₀.mem (cglv + 1 + kk) := hout _ (by omega)
  obtain ⟨Gv, hGv⟩ : ∃ v, y₀.mem (cglv + 1 + kk) = v := ⟨_, rfl⟩
  have hGvT := hGT kk hlt
  rw [hGv] at hGvT c₁
  have hf₁ : Fits w (cglv + 1 + kk) := hfit.of_le (by omega)
  have hf₂ : Fits w (TBv + kk * S + 1) := hfit.of_le (by omega)
  have hf₃ : Fits w (cglv + 1) := hfit.of_le (by omega)
  have hf₄ : Fits w (TBv + kk * S + S) := hfit.of_le (by omega)
  have hf₅ : Fits w (kk + 1) := hfit.of_le (by omega)
  unfold tableBody
  wram_exec [r_cgl, r_one, hkk, c₁, hT, r_d1]
  refine WP.name fun y₁ hy₁ => ?_
  have hm₁ : y₁.mem = Function.update (Function.update y.mem (TBv + kk * S) (d + 1))
      (TBv + kk * S + 1) (d + 1) := by subst hy₁; wram_simp
  have e₁ : ∀ q : Fin 38, q ≠ t → q ≠ G → q ≠ e → y₁.regs q = y.regs q := by
    intro q h₁ h₂ h₃; subst hy₁; wram_simp
  have y₁G : y₁.regs G = Gv := by subst hy₁; wram_simp
  have y₁e : y₁.regs e = 0 := by subst hy₁; wram_simp
  have y₁T : y₁.regs T = TBv + kk * S := by
    rw [e₁ T (by decide) (by decide) (by decide), hT]
  have y₁dd : y₁.regs dd = d := by
    rw [e₁ dd (by decide) (by decide) (by decide), r dd (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide), hdd]
  have y₁d1 : y₁.regs d1 = d + 1 := by rw [e₁ d1 (by decide) (by decide) (by decide), r_d1]
  have y₁Z0 : y₁.regs Z0 = z0 := by
    rw [e₁ Z0 (by decide) (by decide) (by decide), r Z0 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide), hZ0]
  have y₁Z1 : y₁.regs Z1 = z1 := by
    rw [e₁ Z1 (by decide) (by decide) (by decide), r Z1 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide), hZ1]
  have y₁two : y₁.regs two = 2 := by
    rw [e₁ two (by decide) (by decide) (by decide), r two (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide), htwo]
  have y₁one : y₁.regs one = 1 := by rw [e₁ one (by decide) (by decide) (by decide), r_one]
  have y₁sq : y₁.regs sq = Q := by
    rw [e₁ sq (by decide) (by decide) (by decide), r sq (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide), hsq]
  wram_call (entryLoop_exec y₁ hQ y₁dd y₁d1 y₁G y₁Z0 y₁Z1 y₁T y₁two y₁one y₁sq y₁e (by omega)
    (hfit.of_le (by omega))) with y₂ ⟨hR₂, hpre₂, hout₂⟩
  have y₂T : y₂.regs T = TBv + kk * S := by
    rw [hR₂ T (by decide) (by decide) (by decide) (by decide) (by decide), y₁T]
  have y₂k : y₂.regs k = kk := by
    rw [hR₂ k (by decide) (by decide) (by decide) (by decide) (by decide),
      e₁ k (by decide) (by decide) (by decide), hkk]
  have y₂stride : y₂.regs stride = S := by
    rw [hR₂ stride (by decide) (by decide) (by decide) (by decide) (by decide),
      e₁ stride (by decide) (by decide) (by decide), r_stride]
  have y₂one : y₂.regs one = 1 := by
    rw [hR₂ one (by decide) (by decide) (by decide) (by decide) (by decide), y₁one]
  wram_exec [y₂T, y₂stride, y₂k, y₂one]
  -- the memory of the new table and outside it
  have hentry : ∀ l < Q, entryVal y₁.mem Gv d z0 z1 l = entryVal y₀.mem Gv d z0 z1 l := by
    intro l _
    refine entryVal_congr fun a ha₁ ha₂ => ?_
    rw [hm₁, Function.update_of_ne (by omega), Function.update_of_ne (by omega), hout a (by omega)]
  have hsucc : (kk + 1) * S = kk * S + S := Nat.succ_mul kk S
  refine ⟨⟨fun q h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ => ?_, ?_, fun k' hk' => ?_, fun a ha => ?_⟩,
    by wram_simp⟩
  · wram_simp
    rw [hR₂ q h₁ h₂ h₃ h₄ h₅, e₁ q h₁ h₆ h₅]
    exact r q h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
  · wram_simp [y₂T, y₂stride]
    omega
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hk' with hk'' | hk''
    · -- an earlier table: unchanged
      have hb : TBv + k' * S + S ≤ TBv + kk * S := by
        have := Nat.mul_le_mul_right S (show k' + 1 ≤ kk by omega)
        rw [Nat.succ_mul] at this
        omega
      obtain ⟨d₁, d₂, d₃⟩ := hdone k' hk''
      have hsame : ∀ a, a < TBv + kk * S → y₂.mem a = y.mem a := by
        intro a ha
        rw [hout₂ a (by omega), hm₁, Function.update_of_ne (by omega),
          Function.update_of_ne (by omega)]
      refine ⟨by wram_simp; rw [hsame _ (by omega), d₁],
        by wram_simp; rw [hsame _ (by omega), d₂], fun l hl => ?_⟩
      wram_simp
      rw [hsame _ (by omega), d₃ l hl]
    · -- the new table
      subst hk''
      refine ⟨?_, ?_, fun l hl => ?_⟩
      · wram_simp
        rw [hout₂ _ (by omega), hm₁, Function.update_of_ne (by omega), Function.update_self]
      · wram_simp
        rw [hout₂ _ (by omega), hm₁, Function.update_self]
      · wram_simp
        rw [hpre₂ l hl, hentry l hl, hGv]
  · wram_simp
    have ha' : ¬(TBv ≤ a ∧ a < TBv + kk * S) := by
      intro h; apply ha; refine ⟨h.1, ?_⟩; omega
    have ha'' : ¬(TBv + kk * S ≤ a ∧ a < TBv + kk * S + S) := by
      intro h; apply ha; refine ⟨by omega, ?_⟩; omega
    rw [hout₂ a (by omega), hm₁, Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), hout a ha']

/-- **All new tables.** -/
theorem tablesLoop_exec {w : ℕ} (y₀ : Data 38) {d m TBv cglv z0 z1 S Q : ℕ}
    (hQ : (d + 1) * (d + 1) = Q) (hSQ : S = Q + 2)
    (hdd : y₀.regs dd = d) (hd1 : y₀.regs d1 = d + 1) (hcgl : y₀.regs cgl = cglv)
    (hZ0 : y₀.regs Z0 = z0) (hZ1 : y₀.regs Z1 = z1) (htwo : y₀.regs two = 2)
    (hone : y₀.regs one = 1) (hsq : y₀.regs sq = Q) (hstride : y₀.regs stride = S)
    (hmm : y₀.regs mm = m) (hT : y₀.regs T = TBv) (hk : y₀.regs k = 0)
    (hcglT : cglv + 1 + m ≤ TBv)
    (hGT : ∀ k' < m, y₀.mem (cglv + 1 + k') + 2 + d * d ≤ TBv)
    (hfit : Fits w (TBv + m * S)) :
    ∃ y, ExecWithin w tablesLoop y₀ y (m * (Q * 17 + 13) + 2) ∧
      TInv y₀ d TBv cglv z0 z1 S Q m y ∧ y.regs k = m := by
  obtain ⟨y, hrun, hI, hk'⟩ := ExecWithin.loop_count (index := k) (limit := mm) (N := m)
    (T := Q * 17 + 11) (body := tableBody) (TInv y₀ d TBv cglv z0 z1 S Q)
    (fun y hy => by
      rw [hy.1 mm (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide), hmm])
    (tableBody_exec y₀ hQ hSQ hdd hd1 hcgl hZ0 hZ1 htwo hone hsq hstride hcglT hGT hfit)
    (by rw [hk]; omega)
    (by
      rw [hk]
      exact ⟨fun q _ _ _ _ _ _ _ _ => rfl, by rw [hT]; simp, fun k' hk' => absurd hk' (by omega),
        fun a _ => rfl⟩)
  rw [hk, Nat.sub_zero] at hrun
  exact ⟨y, hrun, hI, hk'⟩

/-- One pointer of the new list of generators. -/
def ptrBody : Code .standard 38 := ram[
  t ← GL2 + one; t ← t + k; *t ← T; T ← T + stride; k ← k + one ]

/-- All pointers of the new list of generators. -/
def ptrsLoop : Code .standard 38 := .loop (.lt k mm) ptrBody

/-- **The pointers of the new list of generators**: `TBv + l S` at `GLv + 1 + l`. -/
theorem ptrsLoop_exec {w : ℕ} (y₀ : Data 38) {m GLv TBv S : ℕ} (hGL : y₀.regs GL2 = GLv)
    (hT : y₀.regs T = TBv) (hk : y₀.regs k = 0) (hmm : y₀.regs mm = m)
    (hstride : y₀.regs stride = S) (hone : y₀.regs one = 1) (hfit : Fits w (GLv + 1 + m))
    (hfitT : Fits w (TBv + m * S)) :
    ∃ y, ExecWithin w ptrsLoop y₀ y (m * 7 + 2) ∧
      (∀ q : Fin 38, q ≠ t → q ≠ T → q ≠ k → y.regs q = y₀.regs q) ∧
      (∀ l < m, y.mem (GLv + 1 + l) = TBv + l * S) ∧
      (∀ a, ¬(GLv + 1 ≤ a ∧ a < GLv + 1 + m) → y.mem a = y₀.mem a) := by
  obtain ⟨y, hrun, hR, -, hpre, hout⟩ := DichotomyW.prefix_loop (idx := k) (lim := mm) (N := m)
    (T := 5) (D := GLv + 1) (body := ptrBody)
    (fun y => (∀ q : Fin 38, q ≠ t → q ≠ T → q ≠ k → y.regs q = y₀.regs q) ∧
      y.regs T = TBv + y.regs k * S)
    (fun l => TBv + l * S) y₀.mem
    (fun y hy => by rw [hy.1 mm (by decide) (by decide) (by decide), hmm])
    (fun y hy hlt hm => by
      obtain ⟨l, hl⟩ : ∃ l, y.regs k = l := ⟨_, rfl⟩
      rw [hl] at hlt hm hy ⊢
      obtain ⟨hy₁, hy₂⟩ := hy
      have r_GL : y.regs GL2 = GLv := by rw [hy₁ GL2 (by decide) (by decide) (by decide), hGL]
      have r_one : y.regs one = 1 := by rw [hy₁ one (by decide) (by decide) (by decide), hone]
      have r_stride : y.regs stride = S := by
        rw [hy₁ stride (by decide) (by decide) (by decide), hstride]
      have hsucc : (l + 1) * S = l * S + S := Nat.succ_mul l S
      have hlS : (l + 1) * S ≤ m * S := Nat.mul_le_mul_right S (by omega)
      have hf₁ : Fits w (GLv + 1 + l) := hfit.of_le (by omega)
      have hf₂ : Fits w (GLv + 1) := hfit.of_le (by omega)
      have hf₃ : Fits w (TBv + l * S + S) := hfitT.of_le (by omega)
      have hf₄ : Fits w (l + 1) := hfit.of_le (by omega)
      unfold ptrBody
      wram_exec [r_GL, r_one, hl, hy₂, r_stride]
      refine ⟨⟨fun q h₁ h₂ h₃ => ?_, ?_⟩, by wram_simp, by wram_simp⟩
      · wram_simp; exact hy₁ q h₁ h₂ h₃
      · wram_simp; omega)
    ⟨fun _ _ _ _ => rfl, by rw [hT, hk]; simp⟩ hk rfl
  exact ⟨y, hrun, hR.1, hpre, hout⟩

/-- The cells allocated by the extension, for rank `d` and `m` generators. -/
def alloc (d m : ℕ) : ℕ := 2 * d + 16 + (m + 1) * ((d + 1) * (d + 1) + 3)

/-- **The extended coset from its cells.** If a memory `M` holds, at `P2v` and with the layout of
`build` (new basis at `F`, new images at `R2v = F + d + 3`, the integers `0`, `1` at
`Z0v = F + 2 d + 6` and `Z1v = Z0v + 2`, the tables of `diag(g, 1)` from `TBv = Z1v + 3`, the
list of generators at `GLv = TBv + m S` and the record at `P2v = GLv + 1 + m`), the cells written
by `build`, and agrees with `x` below `F`, then it holds `C.prod (lineCosetF o o')` at `P2v`. -/
theorem assemble {w : ℕ} (hw : 2 ≤ w) {n n' : ℕ} {C : CosetF n n'} {o : Vec n} {o' : Vec n'}
    {xm M : ℕ → ℕ} {Pc Po Po2 F : ℕ} (hC : CosetAt w xm Pc C F) (ho : VecAt w xm Po o F)
    (ho' : VecAt w xm Po2 o' F)
    {S Q : ℕ} (hQ : (C.d + 1) * (C.d + 1) = Q) (hSQ : S = Q + 2)
    (hm₀ : ∀ a < F, M a = xm a)
    (hS0 : M F = C.d + 1) (hS1 : M (F + 1) = n)
    (hSc : ∀ l < C.d, M (F + 2 + l) = xm (xm (Pc + 1) + 2 + l)) (hSo : M (F + 2 + C.d) = Po)
    (hR0 : M (F + C.d + 3) = C.d + 1) (hR1 : M (F + C.d + 3 + 1) = n')
    (hRc : ∀ l < C.d, M (F + C.d + 3 + 2 + l) = xm (xm (Pc + 2) + 2 + l))
    (hRo : M (F + C.d + 3 + 2 + C.d) = Po2)
    (hZ00 : M (F + 2 * C.d + 6) = 0) (hZ01 : M (F + 2 * C.d + 6 + 1) = 0)
    (hZ10 : M (F + 2 * C.d + 8) = 0) (hZ11 : M (F + 2 * C.d + 8 + 1) = 1)
    (hZ12 : M (F + 2 * C.d + 8 + 2) = 1)
    (hT0 : ∀ k' < C.gens.length, M (F + 2 * C.d + 11 + k' * S) = C.d + 1)
    (hT1 : ∀ k' < C.gens.length, M (F + 2 * C.d + 11 + k' * S + 1) = C.d + 1)
    (hTe : ∀ k' < C.gens.length, ∀ l < Q, M (F + 2 * C.d + 11 + k' * S + 2 + l) =
      entryVal xm (xm (xm (Pc + 3) + 1 + k')) C.d (F + 2 * C.d + 6) (F + 2 * C.d + 8) l)
    (hG0 : M (F + 2 * C.d + 11 + C.gens.length * S) = C.gens.length)
    (hGp : ∀ l < C.gens.length,
      M (F + 2 * C.d + 11 + C.gens.length * S + 1 + l) = F + 2 * C.d + 11 + l * S)
    (hP0 : M (F + 2 * C.d + 11 + C.gens.length * S + 1 + C.gens.length) = C.d + 1)
    (hP1 : M (F + 2 * C.d + 11 + C.gens.length * S + 1 + C.gens.length + 1) = F)
    (hP2 : M (F + 2 * C.d + 11 + C.gens.length * S + 1 + C.gens.length + 2) = F + C.d + 3)
    (hP3 : M (F + 2 * C.d + 11 + C.gens.length * S + 1 + C.gens.length + 3) =
      F + 2 * C.d + 11 + C.gens.length * S) :
    CosetAt w M (F + 2 * C.d + 11 + C.gens.length * S + 1 + C.gens.length)
      (C.prod (lineCosetF o o'))
      (F + 2 * C.d + 11 + C.gens.length * S + 1 + C.gens.length + 4) := by
  obtain ⟨hPcF, hCd, hCsrc, hCrep, hCgens⟩ := hC
  obtain ⟨hs₁, hs₂, hs₃, hs₄⟩ := hCsrc
  obtain ⟨hr₁, hr₂, hr₃, hr₄⟩ := hCrep
  obtain ⟨hg₁, hg₂, hg₃⟩ := hCgens
  set d := C.d with hd
  set m := C.gens.length with hm
  set E := F + 2 * d + 11 + m * S + 1 + m with hE
  have hFE : F + 2 * d + 11 + m * S + 1 + m + 4 = E + 4 := rfl
  have hPoF : Po < F := by have := ho.1; omega
  have hPo2F : Po2 < F := by have := ho'.1; omega
  refine ⟨by omega, by rw [hP0], ?_, ?_, ?_⟩
  · -- the new basis
    rw [hP1]
    refine ⟨by show F + 1 + (d + 1) < _; omega, by rw [hS0], hS1, fun j => ?_⟩
    induction j using Fin.addCases with
    | left j =>
      have hj := j.2
      rw [show F + 2 + ((Fin.castAdd 1 j : Fin (d + 1)) : ℕ) = F + 2 + j from rfl, hSc j hj]
      show VecAt w M _ (Fin.append C.src (fun _ : Fin 1 => o) (Fin.castAdd 1 j)) _
      rw [Fin.append_left]
      have := hs₄ j
      exact (this.mono_mem fun a ha => hm₀ a ha).mono (by omega)
    | right j =>
      rw [show F + 2 + ((Fin.natAdd d j : Fin (d + 1)) : ℕ) = F + 2 + d by simp, hSo]
      show VecAt w M _ (Fin.append C.src (fun _ : Fin 1 => o) (Fin.natAdd d j)) _
      rw [Fin.append_right]
      exact (ho.mono_mem fun a ha => hm₀ a ha).mono (by omega)
  · -- the new representative images
    rw [hP2]
    refine ⟨by show F + d + 3 + 1 + (d + 1) < _; omega, by rw [hR0], by rw [hR1], fun j => ?_⟩
    induction j using Fin.addCases with
    | left j =>
      have hj := j.2
      rw [show F + d + 3 + 2 + ((Fin.castAdd 1 j : Fin (d + 1)) : ℕ) = F + d + 3 + 2 + j from rfl,
        hRc j hj]
      show VecAt w M _ (Fin.append C.rep (fun _ : Fin 1 => o') (Fin.castAdd 1 j)) _
      rw [Fin.append_left]
      have := hr₄ j
      exact (this.mono_mem fun a ha => hm₀ a ha).mono (by omega)
    | right j =>
      rw [show F + d + 3 + 2 + ((Fin.natAdd d j : Fin (d + 1)) : ℕ) = F + d + 3 + 2 + d by
        simp, hRo]
      show VecAt w M _ (Fin.append C.rep (fun _ : Fin 1 => o') (Fin.natAdd d j)) _
      rw [Fin.append_right]
      exact (ho'.mono_mem fun a ha => hm₀ a ha).mono (by omega)
  · -- the new generators
    rw [hP3, prod_lineCosetF_gens]
    refine ⟨by simp only [List.length_map]; omega, by rw [hG0, List.length_map], fun kk hk => ?_⟩
    rw [List.length_map] at hk
    rw [List.getElem_map, hGp kk hk, blockGL_val, Units.val_one]
    have hgk := intMatTableAt_iff.1 (hg₃ kk hk)
    obtain ⟨hgsz, hgr, hgc, hgent⟩ := hgk
    obtain ⟨Gv, hGv⟩ : ∃ v, xm (xm (Pc + 3) + 1 + kk) = v := ⟨_, rfl⟩
    rw [hGv] at hgsz hgr hgc hgent
    have hkS : kk * S + S ≤ m * S := by
      have := Nat.mul_le_mul_right S (show kk + 1 ≤ m by omega)
      rw [Nat.succ_mul] at this
      exact this
    have hPQ : (C.prod (lineCosetF o o')).d * (C.prod (lineCosetF o o')).d = Q := hQ
    refine intMatTableAt_iff.2 ⟨by omega, hT0 kk hk, hT1 kk hk, fun i j => ?_⟩
    have hij : (i : ℕ) * (d + 1) + j < Q := by rw [← hQ]; exact rowMajor_lt i.2 j.2
    obtain ⟨hdiv, hmod⟩ := ColTableW.rowcol_div_mod_cosets (D := d + 1) (a := i) j.2
    rw [hTe kk hk _ hij, hGv, blockMat_one_apply]
    unfold entryVal
    rw [hdiv, hmod]
    by_cases hi : (i : ℕ) < d
    · by_cases hj : (j : ℕ) < d
      · rw [dite_eq_left hi, dite_eq_left hj, ite_eq_left hi, ite_eq_left hj]
        have := hgent ⟨i, hi⟩ ⟨j, hj⟩
        rw [show Gv + 2 + ((i : ℕ) * d + j) = (i : ℕ) * d + j + Gv + 2 by ring] at this
        exact (this.mono_mem fun a ha => hm₀ a ha).mono (by omega)
      · rw [dite_eq_left hi, dite_eq_right hj, ite_eq_left hi, ite_eq_right hj]
        exact SectionsZero.intAt_zero_cells hZ00 hZ01 (by omega)
    · by_cases hj : (j : ℕ) < d
      · rw [dite_eq_right hi, ite_eq_right hi, ite_eq_left hj, ite_eq_left hj]
        exact SectionsZero.intAt_zero_cells hZ00 hZ01 (by omega)
      · rw [dite_eq_right hi, ite_eq_right hi, ite_eq_right hj, ite_eq_right hj]
        exact SectionsZero.intAt_one_cells hw hZ10 hZ11 hZ12 (by omega)

/-- **The cells written by `headA`**, from the memories after its steps (pure memory reasoning). -/
theorem headA_cells {xm m₁ m₂ m₃ m₄ M : ℕ → ℕ} {F d n n' Po Po2 csv crv : ℕ}
    (hcs : csv + 1 + d < F) (hcr : crv + 1 + d < F)
    (hm₁ : m₁ = Function.update (Function.update xm F (d + 1)) (F + 1) n)
    (hout₂ : ∀ a, ¬(F + 2 ≤ a ∧ a < F + 2 + d) → m₂ a = m₁ a)
    (hpre₂ : ∀ l < d, m₂ (F + 2 + l) = m₁ (csv + 2 + l))
    (hm₃ : m₃ = Function.update (Function.update (Function.update m₂ (F + 2 + d) Po)
      (F + 2 + d + 1) (d + 1)) (F + 2 + d + 1 + 1) n')
    (hout₄ : ∀ a, ¬(F + 2 + d + 1 + 2 ≤ a ∧ a < F + 2 + d + 1 + 2 + d) → m₄ a = m₃ a)
    (hpre₄ : ∀ l < d, m₄ (F + 2 + d + 1 + 2 + l) = m₃ (crv + 2 + l))
    (hM : M = Function.update (Function.update (Function.update (Function.update
      (Function.update (Function.update m₄ (F + 2 + d + 1 + 2 + d) Po2)
      (F + 2 + d + 1 + 2 + d + 1) 0) (F + 2 + d + 1 + 2 + d + 1 + 1) 0)
      (F + 2 + d + 1 + 2 + d + 1 + 1 + 1) 0) (F + 2 + d + 1 + 2 + d + 1 + 1 + 1 + 1) 1)
      (F + 2 + d + 1 + 2 + d + 1 + 1 + 1 + 1 + 1) 1) :
    (∀ a < F, M a = xm a) ∧ (∀ a, F + 2 * d + 11 ≤ a → M a = xm a) ∧
      M F = d + 1 ∧ M (F + 1) = n ∧ (∀ l < d, M (F + 2 + l) = xm (csv + 2 + l)) ∧
      M (F + 2 + d) = Po ∧ M (F + d + 3) = d + 1 ∧ M (F + d + 3 + 1) = n' ∧
      (∀ l < d, M (F + d + 3 + 2 + l) = xm (crv + 2 + l)) ∧
      M (F + d + 3 + 2 + d) = Po2 ∧ M (F + 2 * d + 6) = 0 ∧ M (F + 2 * d + 6 + 1) = 0 ∧
      M (F + 2 * d + 8) = 0 ∧ M (F + 2 * d + 8 + 1) = 1 ∧ M (F + 2 * d + 8 + 2) = 1 := by
  -- frames of the steps
  have b₁ : ∀ a, a < F ∨ F + 2 ≤ a → m₁ a = xm a := fun a ha => by
    rw [hm₁, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
  have b₃ : ∀ a, a < F + 2 + d ∨ F + 2 + d + 1 + 2 ≤ a → m₃ a = m₂ a := fun a ha => by
    rw [hm₃, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega)]
  have b₅ : ∀ a, a < F + 2 + d + 1 + 2 + d ∨ F + 2 * d + 11 ≤ a → M a = m₄ a := fun a ha => by
    rw [hM]
    simp only [Function.update_apply]
    split_ifs <;> first | rfl | omega
  have hM₄ : ∀ a, a < F + 2 + d + 1 + 2 ∨ F + 2 * d + 11 ≤ a → M a = m₃ a := fun a ha => by
    rw [b₅ a (by omega), hout₄ a (by omega)]
  refine ⟨fun a ha => ?_, fun a ha => ?_, ?_, ?_, fun l hl => ?_, ?_, ?_, ?_, fun l hl => ?_,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hM₄ a (by omega), b₃ a (by omega), hout₂ a (by omega), b₁ a (by omega)]
  · rw [hM₄ a (by omega), b₃ a (by omega), hout₂ a (by omega), b₁ a (by omega)]
  · rw [hM₄ F (by omega), b₃ F (by omega), hout₂ F (by omega), hm₁,
      Function.update_of_ne (by omega), Function.update_self]
  · rw [hM₄ (F + 1) (by omega), b₃ (F + 1) (by omega), hout₂ (F + 1) (by omega), hm₁,
      Function.update_self]
  · rw [hM₄ _ (by omega), b₃ _ (by omega), hpre₂ l hl, b₁ _ (by omega)]
  · rw [hM₄ _ (by omega), hm₃, Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), Function.update_self]
  · rw [hM₄ _ (by omega), hm₃, Function.update_of_ne (by omega),
      show F + d + 3 = F + 2 + d + 1 by omega, Function.update_self]
  · rw [hM₄ _ (by omega), hm₃, show F + d + 3 + 1 = F + 2 + d + 1 + 1 by omega,
      Function.update_self]
  · rw [b₅ _ (by omega), show F + d + 3 + 2 + l = F + 2 + d + 1 + 2 + l by omega, hpre₄ l hl,
      b₃ _ (by omega), hout₂ _ (by omega), b₁ _ (by omega)]
  all_goals rw [hM]; simp only [Function.update_apply]; split_ifs <;> first | rfl | omega

/-- The new basis and representative images (copies of the pointers of `C` with `o`, `o'`
appended) and the integers `0` and `1`; then the registers of the tables loop. -/
def headA : Code .standard 38 := ram[
  dd ← *pc; d1 ← dd + one; t ← pc + one; csrc ← *t; t ← pc + two; crep ← *t; t ← pc + three;
  cgl ← *t; mm ← *cgl; nn2 ← *po2;
  S2 ← frontier; *S2 ← d1; t ← S2 + one; *t ← nn; u ← csrc + two; ptr ← S2 + two; i ← #0;
  ⟪copyLoop⟫;
  t ← ptr + dd; *t ← po; R2 ← t + one; *R2 ← d1; t ← R2 + one; *t ← nn2; u ← crep + two;
  ptr ← R2 + two; i ← #0;
  ⟪copyLoop⟫;
  t ← ptr + dd; *t ← po2; Z0 ← t + one; *Z0 ← zero; t ← Z0 + one; *t ← zero; Z1 ← t + one;
  *Z1 ← zero; t ← Z1 + one; *t ← one; t ← t + one; *t ← one; TB ← t + one; sq ← d1 * d1;
  stride ← sq + two; T ← TB; k ← #0 ]

set_option maxHeartbeats 4000000 in
/-- **The new basis, images and small integers.** -/
theorem headA_exec {w : ℕ} (x : Data 38) {n n' : ℕ} {C : CosetF n n'}
    {o : Vec n} {o' : Vec n'} {Pc Po Po2 F : ℕ}
    (hpc : x.regs pc = Pc) (hpo : x.regs po = Po) (hpo2 : x.regs po2 = Po2)
    (hf : x.regs frontier = F) (hone : x.regs one = 1) (hzero : x.regs zero = 0)
    (htwo : x.regs two = 2) (hthree : x.regs three = 3) (hnn : x.regs nn = n)
    (hC : CosetAt w x.mem Pc C F) (ho : VecAt w x.mem Po o F) (ho' : VecAt w x.mem Po2 o' F)
    (hfit : Fits w (F + 2 * C.d + 13 + (C.d + 1) * (C.d + 1))) :
    ∃ y, ExecWithin w headA x y (14 * C.d + 47) ∧
      y.regs pc = Pc ∧ y.regs po = Po ∧ y.regs po2 = Po2 ∧ y.regs one = 1 ∧ y.regs two = 2 ∧
      y.regs dd = C.d ∧ y.regs d1 = C.d + 1 ∧ y.regs cgl = x.mem (Pc + 3) ∧
      y.regs mm = C.gens.length ∧ y.regs S2 = F ∧ y.regs R2 = F + C.d + 3 ∧
      y.regs Z0 = F + 2 * C.d + 6 ∧ y.regs Z1 = F + 2 * C.d + 8 ∧
      y.regs TB = F + 2 * C.d + 11 ∧ y.regs T = F + 2 * C.d + 11 ∧ y.regs k = 0 ∧
      y.regs sq = (C.d + 1) * (C.d + 1) ∧ y.regs stride = (C.d + 1) * (C.d + 1) + 2 ∧
      (∀ a < F, y.mem a = x.mem a) ∧ (∀ a, F + 2 * C.d + 11 ≤ a → y.mem a = x.mem a) ∧
      y.mem F = C.d + 1 ∧ y.mem (F + 1) = n ∧
      (∀ l < C.d, y.mem (F + 2 + l) = x.mem (x.mem (Pc + 1) + 2 + l)) ∧
      y.mem (F + 2 + C.d) = Po ∧ y.mem (F + C.d + 3) = C.d + 1 ∧ y.mem (F + C.d + 3 + 1) = n' ∧
      (∀ l < C.d, y.mem (F + C.d + 3 + 2 + l) = x.mem (x.mem (Pc + 2) + 2 + l)) ∧
      y.mem (F + C.d + 3 + 2 + C.d) = Po2 ∧ y.mem (F + 2 * C.d + 6) = 0 ∧
      y.mem (F + 2 * C.d + 6 + 1) = 0 ∧ y.mem (F + 2 * C.d + 8) = 0 ∧
      y.mem (F + 2 * C.d + 8 + 1) = 1 ∧ y.mem (F + 2 * C.d + 8 + 2) = 1 := by
  obtain ⟨hPcF, hCd, hCsrc, hCrep, hCgens⟩ := hC
  obtain ⟨hs₁, hs₂, hs₃, -⟩ := hCsrc
  obtain ⟨hr₁, hr₂, hr₃, -⟩ := hCrep
  obtain ⟨hg₁, hg₂, -⟩ := hCgens
  obtain ⟨csv, hcsv⟩ : ∃ v, x.mem (Pc + 1) = v := ⟨_, rfl⟩
  obtain ⟨crv, hcrv⟩ : ∃ v, x.mem (Pc + 2) = v := ⟨_, rfl⟩
  obtain ⟨cgv, hcgv⟩ : ∃ v, x.mem (Pc + 3) = v := ⟨_, rfl⟩
  rw [hcsv] at hs₁ hs₂ hs₃ ⊢
  rw [hcrv] at hr₁ hr₂ hr₃ ⊢
  rw [hcgv] at hg₁ hg₂ ⊢
  obtain ⟨d, hd⟩ : ∃ v, C.d = v := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ v, C.gens.length = v := ⟨_, rfl⟩
  rw [hd] at hCd hs₁ hs₂ hr₁ hr₂ hfit
  rw [hm] at hg₁ hg₂
  rw [hm, hd]
  have hon : x.mem Po = n := ho.2.1
  have hon' : x.mem Po2 = n' := ho'.2.1
  have hPoF : Po < F := by have := ho.1; omega
  have hPo2F : Po2 < F := by have := ho'.1; omega
  have h1 : Fits w 1 := hfit.of_le (by omega)
  have h2 : Fits w 2 := hfit.of_le (by omega)
  have h3 : Fits w 3 := hfit.of_le (by omega)
  have hfP : Fits w (Pc + 3) := hfit.of_le (by omega)
  have hfd : Fits w (d + 1) := hfit.of_le (by omega)
  have hfF : Fits w (F + 2) := hfit.of_le (by omega)
  have hfcs : Fits w (csv + 2) := hfit.of_le (by omega)
  have hfcr : Fits w (crv + 2) := hfit.of_le (by omega)
  unfold headA
  wram_exec [hpc, hCd, hone, htwo, hthree, hcsv, hcrv, hcgv, hg₂, hpo2, hon', hf, hnn]
  refine WP.name fun y₁ hy₁ => ?_
  have hm₁ : y₁.mem = Function.update (Function.update x.mem F (d + 1)) (F + 1) n := by
    subst hy₁; wram_simp
  have e₁ : ∀ q : Fin 38, q ≠ dd → q ≠ d1 → q ≠ t → q ≠ csrc → q ≠ crep → q ≠ cgl → q ≠ mm →
      q ≠ nn2 → q ≠ S2 → q ≠ u → q ≠ ptr → q ≠ i → y₁.regs q = x.regs q := by
    intro q h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂; subst hy₁; wram_simp
  obtain ⟨y₁u, y₁ptr, y₁dd, y₁i, y₁d1, y₁nn2, y₁crep, y₁cgl, y₁mm, y₁S2⟩ :
      y₁.regs u = csv + 2 ∧ y₁.regs ptr = F + 2 ∧ y₁.regs dd = d ∧ y₁.regs i = 0 ∧
      y₁.regs d1 = d + 1 ∧ y₁.regs nn2 = n' ∧ y₁.regs crep = crv ∧ y₁.regs cgl = cgv ∧
      y₁.regs mm = m ∧ y₁.regs S2 = F := by
    subst hy₁; wram_simp
  clear hy₁
  have y₁one : y₁.regs one = 1 := by rw [e₁ one (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide), hone]
  wram_call (copyLoop_exec y₁ y₁u y₁ptr y₁dd y₁i y₁one (by omega) (hfit.of_le (by omega)))
    with y₂ ⟨hR₂, hpre₂, hout₂⟩
  have y₂r : ∀ q : Fin 38, q ≠ s → q ≠ t → q ≠ i → y₂.regs q = y₁.regs q := hR₂
  have y₂ptr : y₂.regs ptr = F + 2 := by rw [y₂r ptr (by decide) (by decide) (by decide), y₁ptr]
  have y₂dd : y₂.regs dd = d := by rw [y₂r dd (by decide) (by decide) (by decide), y₁dd]
  have y₂one : y₂.regs one = 1 := by rw [y₂r one (by decide) (by decide) (by decide), y₁one]
  have y₂po : y₂.regs po = Po := by
    rw [y₂r po (by decide) (by decide) (by decide), e₁ po (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), hpo]
  have y₂d1 : y₂.regs d1 = d + 1 := by rw [y₂r d1 (by decide) (by decide) (by decide), y₁d1]
  have y₂nn2 : y₂.regs nn2 = n' := by rw [y₂r nn2 (by decide) (by decide) (by decide), y₁nn2]
  have y₂crep : y₂.regs crep = crv := by
    rw [y₂r crep (by decide) (by decide) (by decide), y₁crep]
  have y₂two : y₂.regs two = 2 := by
    rw [y₂r two (by decide) (by decide) (by decide), e₁ two (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), htwo]
  have hfR : Fits w (F + 2 + d + 1 + 1) := hfit.of_le (by omega)
  have hfR2 : Fits w (F + 2 + d + 1 + 2) := hfit.of_le (by omega)
  wram_exec [y₂ptr, y₂dd, y₂po, y₂one, y₂d1, y₂nn2, y₂crep, y₂two]
  refine WP.name fun y₃ hy₃ => ?_
  have hm₃ : y₃.mem = Function.update (Function.update (Function.update y₂.mem (F + 2 + d) Po)
      (F + 2 + d + 1) (d + 1)) (F + 2 + d + 1 + 1) n' := by subst hy₃; wram_simp
  have e₃ : ∀ q : Fin 38, q ≠ t → q ≠ R2 → q ≠ u → q ≠ ptr → q ≠ i → y₃.regs q = y₂.regs q := by
    intro q h₁ h₂ h₃ h₄ h₅; subst hy₃; wram_simp
  obtain ⟨y₃u, y₃ptr, y₃i, y₃R2⟩ : y₃.regs u = crv + 2 ∧ y₃.regs ptr = F + 2 + d + 1 + 2 ∧
      y₃.regs i = 0 ∧ y₃.regs R2 = F + 2 + d + 1 := by
    subst hy₃; wram_simp
  clear hy₃
  have y₃dd : y₃.regs dd = d := by rw [e₃ dd (by decide) (by decide) (by decide) (by decide)
    (by decide), y₂dd]
  have y₃one : y₃.regs one = 1 := by rw [e₃ one (by decide) (by decide) (by decide) (by decide)
    (by decide), y₂one]
  wram_call (copyLoop_exec y₃ y₃u y₃ptr y₃dd y₃i y₃one (by omega) (hfit.of_le (by omega)))
    with y₄ ⟨hR₄, hpre₄, hout₄⟩
  have y₄r : ∀ q : Fin 38, q ≠ s → q ≠ t → q ≠ i → y₄.regs q = y₃.regs q := hR₄
  have y₄r' : ∀ q : Fin 38, q ≠ s → q ≠ t → q ≠ i → q ≠ R2 → q ≠ u → q ≠ ptr →
      y₄.regs q = y₂.regs q := fun q h₁ h₂ h₃ h₄ h₅ h₆ =>
    (y₄r q h₁ h₂ h₃).trans (e₃ q h₂ h₄ h₅ h₆ h₃)
  have y₄ptr : y₄.regs ptr = F + 2 + d + 1 + 2 := by
    rw [y₄r ptr (by decide) (by decide) (by decide), y₃ptr]
  have y₄dd : y₄.regs dd = d := by rw [y₄r dd (by decide) (by decide) (by decide), y₃dd]
  have y₄one : y₄.regs one = 1 := by rw [y₄r one (by decide) (by decide) (by decide), y₃one]
  have y₄two : y₄.regs two = 2 := by rw [y₄r' two (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide), y₂two]
  have y₄d1 : y₄.regs d1 = d + 1 := by rw [y₄r' d1 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide), y₂d1]
  have y₄zero : y₄.regs zero = 0 := by
    rw [y₄r' zero (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      y₂r zero (by decide) (by decide) (by decide), e₁ zero (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), hzero]
  have y₄po2 : y₄.regs po2 = Po2 := by
    rw [y₄r' po2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      y₂r po2 (by decide) (by decide) (by decide), e₁ po2 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), hpo2]
  have y₄k (q : Fin 38) (h₁ : q ≠ s) (h₂ : q ≠ t) (h₃ : q ≠ i) (h₄ : q ≠ R2) (h₅ : q ≠ u)
      (h₆ : q ≠ ptr) : y₄.regs q = y₁.regs q := by
    rw [y₄r' q h₁ h₂ h₃ h₄ h₅ h₆, y₂r q h₁ h₂ h₃]
  have y₄pc : y₄.regs pc = Pc := by
    rw [y₄k pc (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      e₁ pc (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide), hpc]
  have y₄po : y₄.regs po = Po := by
    rw [y₄r' po (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), y₂po]
  have y₄cgl : y₄.regs cgl = cgv := by
    rw [y₄k cgl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), y₁cgl]
  have y₄mm : y₄.regs mm = m := by
    rw [y₄k mm (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), y₁mm]
  have y₄S2 : y₄.regs S2 = F := by
    rw [y₄k S2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), y₁S2]
  have y₄R2 : y₄.regs R2 = F + 2 + d + 1 := by
    rw [y₄r R2 (by decide) (by decide) (by decide), y₃R2]
  have hfZ : Fits w (F + 2 + d + 1 + 2 + d + 1 + 1 + 1 + 1 + 1 + 1) := hfit.of_le (by omega)
  have hfQ : Fits w ((d + 1) * (d + 1)) := hfit.of_le (by omega)
  have hfS : Fits w ((d + 1) * (d + 1) + 2) := hfit.of_le (by omega)
  refine WP.mono (Q := fun Y tt => tt ≤ 17 ∧ Y.regs pc = Pc ∧ Y.regs po = Po ∧ Y.regs po2 = Po2 ∧
    Y.regs one = 1 ∧ Y.regs two = 2 ∧ Y.regs dd = d ∧ Y.regs d1 = d + 1 ∧ Y.regs cgl = cgv ∧
    Y.regs mm = m ∧ Y.regs S2 = F ∧ Y.regs R2 = F + 2 + d + 1 ∧
    Y.regs Z0 = F + 2 + d + 1 + 2 + d + 1 ∧ Y.regs Z1 = F + 2 + d + 1 + 2 + d + 1 + 1 + 1 ∧
    Y.regs TB = F + 2 + d + 1 + 2 + d + 1 + 1 + 1 + 1 + 1 + 1 ∧
    Y.regs T = F + 2 + d + 1 + 2 + d + 1 + 1 + 1 + 1 + 1 + 1 ∧ Y.regs k = 0 ∧
    Y.regs sq = (d + 1) * (d + 1) ∧ Y.regs stride = (d + 1) * (d + 1) + 2 ∧
    Y.mem = Function.update (Function.update (Function.update (Function.update
      (Function.update (Function.update y₄.mem (F + 2 + d + 1 + 2 + d) Po2)
      (F + 2 + d + 1 + 2 + d + 1) 0) (F + 2 + d + 1 + 2 + d + 1 + 1) 0)
      (F + 2 + d + 1 + 2 + d + 1 + 1 + 1) 0) (F + 2 + d + 1 + 2 + d + 1 + 1 + 1 + 1) 1)
      (F + 2 + d + 1 + 2 + d + 1 + 1 + 1 + 1 + 1) 1) ?_ (fun Y tt h => ?_)
  · wram_exec [y₄ptr, y₄dd, y₄po2, y₄one, y₄zero, y₄d1, y₄two]
    exact ⟨by wram_simp [y₄pc], by wram_simp [y₄po], by wram_simp [y₄po2], by wram_simp [y₄one],
      by wram_simp [y₄two], by wram_simp [y₄dd], by wram_simp [y₄d1], by wram_simp [y₄cgl],
      by wram_simp [y₄mm], by wram_simp [y₄S2], by wram_simp [y₄R2], by wram_simp,
      by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp,
      by wram_simp⟩
  · obtain ⟨ht, r₁, r₂, r₃, r₄, r₅, r₆, r₇, r₈, r₉, r₁₀, r₁₁, r₁₂, r₁₃, r₁₄, r₁₅, r₁₆, r₁₇, r₁₈,
      hM⟩ := h
    have hcells := headA_cells hs₁ hr₁ hm₁ hout₂ hpre₂ hm₃ hout₄ hpre₄ hM
    obtain ⟨c₁, c₂, c₃, c₄, c₅, c₆, c₇, c₈, c₉, c₁₀, c₁₁, c₁₂, c₁₃, c₁₄, c₁₅⟩ := hcells
    exact ⟨by omega, r₁, r₂, r₃, r₄, r₅, r₆, r₇, r₈, r₉, r₁₀, by rw [r₁₁]; omega,
      by rw [r₁₂]; omega, by rw [r₁₃]; omega, by rw [r₁₄]; omega, by rw [r₁₅]; omega, r₁₆, r₁₇,
      r₁₈, c₁, c₂, c₃, c₄, c₅, c₆, c₇, c₈, c₉, c₁₀, c₁₁, c₁₂, c₁₃, c₁₄, c₁₅⟩

/-- The list of the new generators (pointers to the tables) and the new coset record. -/
def tailB : Code .standard 38 := ram[
  GL2 ← T; *GL2 ← mm; T ← TB; k ← #0;
  ⟪ptrsLoop⟫;
  t ← GL2 + one; P2 ← t + mm; *P2 ← d1; t ← P2 + one; *t ← S2; t ← t + one; *t ← R2;
  t ← t + one; *t ← GL2; res ← P2; t ← t + one; frontier ← t ]

/-- **The list of the new generators and the record.** -/
theorem tailB_exec {w : ℕ} (x : Data 38) {GLv m TBv S d F R2v : ℕ}
    (hT : x.regs T = GLv) (hmm : x.regs mm = m) (hTB : x.regs TB = TBv)
    (hstride : x.regs stride = S) (hone : x.regs one = 1) (hd1 : x.regs d1 = d + 1)
    (hS2 : x.regs S2 = F) (hR2 : x.regs R2 = R2v) (hGLT : TBv + m * S ≤ GLv)
    (hfit : Fits w (GLv + m + 5)) :
    ∃ y, ExecWithin w tailB x y (7 * m + 18) ∧
      y.regs res = GLv + 1 + m ∧ y.regs frontier = GLv + 1 + m + 4 ∧
      (∀ q : Fin 38, q ≠ GL2 → q ≠ T → q ≠ k → q ≠ t → q ≠ P2 → q ≠ res → q ≠ frontier →
        y.regs q = x.regs q) ∧
      (∀ a < GLv, y.mem a = x.mem a) ∧ y.mem GLv = m ∧
      (∀ l < m, y.mem (GLv + 1 + l) = TBv + l * S) ∧
      y.mem (GLv + 1 + m) = d + 1 ∧ y.mem (GLv + 1 + m + 1) = F ∧
      y.mem (GLv + 1 + m + 2) = R2v ∧ y.mem (GLv + 1 + m + 3) = GLv := by
  have h1 : Fits w 1 := hfit.of_le (by omega)
  have hfG : Fits w (GLv + 1 + m) := hfit.of_le (by omega)
  have hfG4 : Fits w (GLv + 1 + m + 1 + 1 + 1 + 1) := hfit.of_le (by omega)
  unfold tailB
  wram_exec [hT, hmm, hTB]
  refine WP.name fun y₁ hy₁ => ?_
  obtain ⟨y₁GL, y₁T, y₁k, hm₁, e₁⟩ : y₁.regs GL2 = GLv ∧ y₁.regs T = TBv ∧ y₁.regs k = 0 ∧
      y₁.mem = Function.update x.mem GLv m ∧
      (∀ q : Fin 38, q ≠ GL2 → q ≠ T → q ≠ k → y₁.regs q = x.regs q) := by
    subst hy₁
    exact ⟨by wram_simp, by wram_simp [hTB], by wram_simp, by wram_simp, fun q h₁ h₂ h₃ => by
      wram_simp⟩
  clear hy₁
  have y₁mm : y₁.regs mm = m := by rw [e₁ mm (by decide) (by decide) (by decide), hmm]
  have y₁stride : y₁.regs stride = S := by
    rw [e₁ stride (by decide) (by decide) (by decide), hstride]
  have y₁one : y₁.regs one = 1 := by rw [e₁ one (by decide) (by decide) (by decide), hone]
  wram_call (ptrsLoop_exec y₁ y₁GL y₁T y₁k y₁mm y₁stride y₁one (hfit.of_le (by omega))
    (hfit.of_le (by omega))) with y₂ ⟨hR₂, hpre₂, hout₂⟩
  have r₂ : ∀ q : Fin 38, q ≠ t → q ≠ T → q ≠ k → y₂.regs q = y₁.regs q := hR₂
  have y₂GL : y₂.regs GL2 = GLv := by rw [r₂ GL2 (by decide) (by decide) (by decide), y₁GL]
  have y₂one : y₂.regs one = 1 := by rw [r₂ one (by decide) (by decide) (by decide), y₁one]
  have y₂mm : y₂.regs mm = m := by rw [r₂ mm (by decide) (by decide) (by decide), y₁mm]
  have y₂d1 : y₂.regs d1 = d + 1 := by
    rw [r₂ d1 (by decide) (by decide) (by decide), e₁ d1 (by decide) (by decide) (by decide), hd1]
  have y₂S2 : y₂.regs S2 = F := by
    rw [r₂ S2 (by decide) (by decide) (by decide), e₁ S2 (by decide) (by decide) (by decide), hS2]
  have y₂R2 : y₂.regs R2 = R2v := by
    rw [r₂ R2 (by decide) (by decide) (by decide), e₁ R2 (by decide) (by decide) (by decide), hR2]
  refine WP.mono (Q := fun Y tt => tt ≤ 12 ∧ Y.regs res = GLv + 1 + m ∧
    Y.regs frontier = GLv + 1 + m + 1 + 1 + 1 + 1 ∧
    (∀ q : Fin 38, q ≠ t → q ≠ P2 → q ≠ res → q ≠ frontier → Y.regs q = y₂.regs q) ∧
    Y.mem = Function.update (Function.update (Function.update (Function.update y₂.mem
      (GLv + 1 + m) (d + 1)) (GLv + 1 + m + 1) F) (GLv + 1 + m + 1 + 1) R2v)
      (GLv + 1 + m + 1 + 1 + 1) GLv) ?_ (fun Y tt h => ?_)
  · wram_exec [y₂GL, y₂one, y₂mm, y₂d1, y₂S2, y₂R2]
    exact ⟨by wram_simp, by wram_simp, fun q h₁ h₂ h₃ h₄ => by wram_simp, by wram_simp⟩
  · obtain ⟨ht, hres, hfr, hR, hM⟩ := h
    have b₂ : ∀ a < GLv + 1 + m, Y.mem a = y₂.mem a := fun a ha => by
      rw [hM, upd_lt (show a < GLv + 1 + m + 1 + 1 + 1 by omega),
        upd_lt (show a < GLv + 1 + m + 1 + 1 by omega), upd_lt (show a < GLv + 1 + m + 1 by omega),
        upd_lt ha]
    refine ⟨by omega, hres, by rw [hfr], fun q h₁ h₂ h₃ h₄ h₅ h₆ h₇ => ?_, fun a ha => ?_, ?_,
      fun l hl => ?_, ?_, ?_, ?_, ?_⟩
    · rw [hR q h₄ h₅ h₆ h₇, r₂ q h₄ h₂ h₃, e₁ q h₁ h₂ h₃]
    · rw [b₂ a (by omega), hout₂ a (by omega), hm₁, upd_lt ha]
    · rw [b₂ GLv (by omega), hout₂ GLv (by omega), hm₁, Function.update_self]
    · rw [b₂ _ (by omega), hpre₂ l hl]
    · rw [hM, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), Function.update_self]
    · rw [hM, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_self]
    · rw [hM, Function.update_of_ne (by omega), show GLv + 1 + m + 2 = GLv + 1 + m + 1 + 1 by
        omega, Function.update_self]
    · rw [hM, show GLv + 1 + m + 3 = GLv + 1 + m + 1 + 1 + 1 by omega, Function.update_self]

/-- **The memory of `build`** (pure memory reasoning): from the cells written by `headA`, the
tables loop and `tailB`, the extended coset is at the record. -/
theorem build_mem {w : ℕ} (hw : 2 ≤ w) {n n' : ℕ} {C : CosetF n n'} {o : Vec n} {o' : Vec n'}
    {xm m₁ m₂ m₃ : ℕ → ℕ} {Pc Po Po2 F S Q : ℕ} (hC : CosetAt w xm Pc C F)
    (ho : VecAt w xm Po o F) (ho' : VecAt w xm Po2 o' F)
    (hQ : (C.d + 1) * (C.d + 1) = Q) (hSQ : S = Q + 2)
    (c₁ : ∀ a < F, m₁ a = xm a) (c₃ : m₁ F = C.d + 1) (c₄ : m₁ (F + 1) = n)
    (c₅ : ∀ l < C.d, m₁ (F + 2 + l) = xm (xm (Pc + 1) + 2 + l)) (c₆ : m₁ (F + 2 + C.d) = Po)
    (c₇ : m₁ (F + C.d + 3) = C.d + 1) (c₈ : m₁ (F + C.d + 3 + 1) = n')
    (c₉ : ∀ l < C.d, m₁ (F + C.d + 3 + 2 + l) = xm (xm (Pc + 2) + 2 + l))
    (c₁₀ : m₁ (F + C.d + 3 + 2 + C.d) = Po2) (c₁₁ : m₁ (F + 2 * C.d + 6) = 0)
    (c₁₂ : m₁ (F + 2 * C.d + 6 + 1) = 0) (c₁₃ : m₁ (F + 2 * C.d + 8) = 0)
    (c₁₄ : m₁ (F + 2 * C.d + 8 + 1) = 1) (c₁₅ : m₁ (F + 2 * C.d + 8 + 2) = 1)
    (hdone₂ : ∀ k' < C.gens.length, m₂ (F + 2 * C.d + 11 + k' * S) = C.d + 1 ∧
      m₂ (F + 2 * C.d + 11 + k' * S + 1) = C.d + 1 ∧
      ∀ l < Q, m₂ (F + 2 * C.d + 11 + k' * S + 2 + l) =
        entryVal m₁ (m₁ (xm (Pc + 3) + 1 + k')) C.d (F + 2 * C.d + 6) (F + 2 * C.d + 8) l)
    (hout₂ : ∀ a, ¬(F + 2 * C.d + 11 ≤ a ∧ a < F + 2 * C.d + 11 + C.gens.length * S) →
      m₂ a = m₁ a)
    (b₄ : ∀ a < F + 2 * C.d + 11 + C.gens.length * S, m₃ a = m₂ a)
    (b₅ : m₃ (F + 2 * C.d + 11 + C.gens.length * S) = C.gens.length)
    (b₆ : ∀ l < C.gens.length,
      m₃ (F + 2 * C.d + 11 + C.gens.length * S + 1 + l) = F + 2 * C.d + 11 + l * S)
    (b₇ : m₃ (F + 2 * C.d + 11 + C.gens.length * S + 1 + C.gens.length) = C.d + 1)
    (b₈ : m₃ (F + 2 * C.d + 11 + C.gens.length * S + 1 + C.gens.length + 1) = F)
    (b₉ : m₃ (F + 2 * C.d + 11 + C.gens.length * S + 1 + C.gens.length + 2) = F + C.d + 3)
    (b₁₀ : m₃ (F + 2 * C.d + 11 + C.gens.length * S + 1 + C.gens.length + 3) =
      F + 2 * C.d + 11 + C.gens.length * S) :
    CosetAt w m₃ (F + 2 * C.d + 11 + C.gens.length * S + 1 + C.gens.length)
      (C.prod (lineCosetF o o'))
      (F + 2 * C.d + 11 + C.gens.length * S + 1 + C.gens.length + 4) ∧
    (∀ a < F, m₃ a = xm a) := by
  have hGt : ∀ k' < C.gens.length, xm (xm (Pc + 3) + 1 + k') + 2 + C.d * C.d ≤ F :=
    fun k' hk' => (intMatTableAt_iff.1 (hC.2.2.2.2.2.2 k' hk')).1
  have hg₁ := hC.2.2.2.2.1
  have hfr₃ : ∀ a < F + 2 * C.d + 11, m₃ a = m₁ a := fun a ha => by
    rw [b₄ a (by omega), hout₂ a (by omega)]
  refine ⟨assemble hw hC ho ho' hQ hSQ (fun a ha => by rw [hfr₃ a (by omega), c₁ a ha])
      (by rw [hfr₃ F (by omega), c₃]) (by rw [hfr₃ (F + 1) (by omega), c₄])
      (fun l hl => by rw [hfr₃ _ (by omega), c₅ l hl])
      (by rw [hfr₃ _ (by omega), c₆]) (by rw [hfr₃ _ (by omega), c₇])
      (by rw [hfr₃ _ (by omega), c₈]) (fun l hl => by rw [hfr₃ _ (by omega), c₉ l hl])
      (by rw [hfr₃ _ (by omega), c₁₀]) (by rw [hfr₃ _ (by omega), c₁₁])
      (by rw [hfr₃ _ (by omega), c₁₂]) (by rw [hfr₃ _ (by omega), c₁₃])
      (by rw [hfr₃ _ (by omega), c₁₄]) (by rw [hfr₃ _ (by omega), c₁₅])
      (fun k' hk' => ?_) (fun k' hk' => ?_) (fun k' hk' l hl => ?_) b₅ b₆ b₇ b₈ b₉ b₁₀,
    fun a ha => by rw [hfr₃ a (by omega), c₁ a ha]⟩
  · have hkS : k' * S + S ≤ C.gens.length * S := by
      have := Nat.mul_le_mul_right S (show k' + 1 ≤ C.gens.length by omega)
      rw [Nat.succ_mul] at this; exact this
    rw [b₄ _ (by omega), (hdone₂ k' hk').1]
  · have hkS : k' * S + S ≤ C.gens.length * S := by
      have := Nat.mul_le_mul_right S (show k' + 1 ≤ C.gens.length by omega)
      rw [Nat.succ_mul] at this; exact this
    rw [b₄ _ (by omega), (hdone₂ k' hk').2.1]
  · have hkS : k' * S + S ≤ C.gens.length * S := by
      have := Nat.mul_le_mul_right S (show k' + 1 ≤ C.gens.length by omega)
      rw [Nat.succ_mul] at this; exact this
    rw [b₄ _ (by omega), (hdone₂ k' hk').2.2 l hl, c₁ _ (by omega)]
    refine entryVal_congr fun a h₁ h₂ => ?_
    have := hGt k' hk'
    rw [c₁ a (by omega)]

/-- **The product with the line coset**: the new basis, images and small integers (`headA`), the
tables of `diag(g, 1)` (`tablesLoop`), and the list of the new generators and the record
(`tailB`). -/
def build : Code .standard 38 := ram[ ⟪headA⟫; ⟪tablesLoop⟫; ⟪tailB⟫ ]

/-- The instruction bound of `build`, for rank `d` and `m` generators. -/
def buildTime (d m : ℕ) : ℕ := 14 * d + m * (17 * ((d + 1) * (d + 1)) + 20) + 70

set_option maxHeartbeats 4000000 in
/-- **The product with the line coset.** -/
theorem build_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 38) {n n' : ℕ} {C : CosetF n n'}
    {o : Vec n} {o' : Vec n'} {Pc Po Po2 F : ℕ}
    (hpc : x.regs pc = Pc) (hpo : x.regs po = Po) (hpo2 : x.regs po2 = Po2)
    (hf : x.regs frontier = F) (hone : x.regs one = 1) (hzero : x.regs zero = 0)
    (htwo : x.regs two = 2) (hthree : x.regs three = 3) (hnn : x.regs nn = n)
    (hC : CosetAt w x.mem Pc C F) (ho : VecAt w x.mem Po o F) (ho' : VecAt w x.mem Po2 o' F)
    (hfit : Fits w (F + alloc C.d C.gens.length)) :
    ∃ y, ExecWithin w build x y (buildTime C.d C.gens.length) ∧
      CosetAt w y.mem (y.regs res) (C.prod (lineCosetF o o')) (y.regs frontier) ∧
      F ≤ y.regs frontier ∧ y.regs frontier ≤ F + alloc C.d C.gens.length ∧
      (∀ a < F, y.mem a = x.mem a) ∧
      y.regs pc = Pc ∧ y.regs po = Po ∧ y.regs po2 = Po2 := by
  have hgen := hC.2.2.2.2
  obtain ⟨hg₁, hg₂, hg₃⟩ := hgen
  obtain ⟨Q, hQ⟩ : ∃ v, (C.d + 1) * (C.d + 1) = v := ⟨_, rfl⟩
  obtain ⟨S, hSQ⟩ : ∃ v, v = Q + 2 := ⟨_, rfl⟩
  have hmS : (C.gens.length + 1) * ((C.d + 1) * (C.d + 1) + 3) =
      C.gens.length * S + C.gens.length + (Q + 3) := by rw [hQ, hSQ]; ring
  have hal : alloc C.d C.gens.length = 2 * C.d + 16 + (C.gens.length * S + C.gens.length + (Q + 3)) :=
    by unfold alloc; rw [hmS]
  rw [hal] at hfit
  clear hmS
  have hGt : ∀ k' < C.gens.length, x.mem (x.mem (Pc + 3) + 1 + k') + 2 + C.d * C.d ≤ F :=
    fun k' hk' => (intMatTableAt_iff.1 (hg₃ k' hk')).1
  unfold build
  wram_exec
  wram_call (headA_exec x hpc hpo hpo2 hf hone hzero htwo hthree hnn hC ho ho'
    (hfit.of_le (by rw [hQ]; omega))) with y₁ ⟨a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈, a₉, a₁₀, a₁₁, a₁₂,
      a₁₃, a₁₄, a₁₅, a₁₆, a₁₇, a₁₈, c₁, c₂, c₃, c₄, c₅, c₆, c₇, c₈, c₉, c₁₀, c₁₁, c₁₂, c₁₃,
      c₁₄, c₁₅⟩
  have hGT₁ : ∀ k' < C.gens.length, y₁.mem (x.mem (Pc + 3) + 1 + k') + 2 + C.d * C.d ≤
      F + 2 * C.d + 11 := fun k' hk' => by
    rw [c₁ _ (by omega)]; have := hGt k' hk'; omega
  wram_exec
  wram_call (tablesLoop_exec y₁ hQ hSQ a₆ a₇ a₈ a₁₂ a₁₃ a₅ a₄ (a₁₇.trans hQ)
    (a₁₈.trans (by rw [hQ, hSQ])) a₉ a₁₅ a₁₆ (by omega) hGT₁ (hfit.of_le (by omega)))
    with y₂ ⟨hI₂, hk₂⟩
  obtain ⟨hR₂, hT₂, hdone₂, hout₂⟩ := hI₂
  have r₂ (q : Fin 38) (h₁ : q ≠ t) (h₂ : q ≠ ii) (h₃ : q ≠ jj) (h₄ : q ≠ ptr) (h₅ : q ≠ e)
      (h₆ : q ≠ G) (h₇ : q ≠ T) (h₈ : q ≠ k) : y₂.regs q = y₁.regs q :=
    hR₂ q h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
  wram_call (tailB_exec y₂ (GLv := F + 2 * C.d + 11 + C.gens.length * S) (d := C.d)
    hT₂ ((r₂ mm (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)).trans a₉)
    ((r₂ TB (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)).trans a₁₄)
    ((r₂ stride (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)).trans (a₁₈.trans (by rw [hQ, hSQ])))
    ((r₂ one (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)).trans a₄)
    ((r₂ d1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)).trans a₇)
    ((r₂ S2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)).trans a₁₀)
    ((r₂ R2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)).trans a₁₁) le_rfl (hfit.of_le (by omega)))
    with y₃ ⟨b₁, b₂, b₃, b₄, b₅, b₆, b₇, b₈, b₉, b₁₀⟩
  have hpcy : y₃.regs pc = Pc := by
    rw [b₃ pc (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      r₂ pc (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), a₁]
  have hpoy : y₃.regs po = Po := by
    rw [b₃ po (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      r₂ po (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), a₂]
  have hpo2y : y₃.regs po2 = Po2 := by
    rw [b₃ po2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), r₂ po2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), a₃]
  obtain ⟨hcos, hlow⟩ := build_mem hw hC ho ho' hQ hSQ c₁ c₃ c₄ c₅ c₆ c₇ c₈ c₉ c₁₀ c₁₁ c₁₂ c₁₃
    c₁₄ c₁₅ hdone₂ hout₂ b₄ b₅ b₆ b₇ b₈ b₉ b₁₀
  have hbt : buildTime C.d C.gens.length = 14 * C.d + C.gens.length * (Q * 17 + 13) +
      C.gens.length * 7 + 70 := by
    unfold buildTime; rw [hQ]; ring
  rw [b₁, b₂]
  refine ⟨by rw [hbt]; omega, hcos, by omega, by omega, hlow, hpcy, hpoy, hpo2y⟩

/-- **The extension by the center line** (`centerExtend C o o'`): the zero test of `o`; the coset
itself for `o = 0`, and otherwise the product with the line coset (`build`). -/
def program : Code .standard 38 := ram[
  one ← #1; zero ← #0; two ← #2; three ← #3; nn ← *po; z ← #1; i ← #0;
  ⟪zeroLoop⟫;
  if z = one then [ res ← pc ] else [ ⟪build⟫ ] ]

/-- The instruction bound, for `o` of dimension `n`, rank `d` and `m` generators. -/
def time (n d m : ℕ) : ℕ := 12 * n + buildTime d m + 15

/-- **The extension by the center line on the word RAM.** For a compact coset `C` at `pc`
(`CosetAt`) and vectors `o` at `po`, `o'` at `po2` (`VecAt`) below the frontier `f`, and
`f + alloc C.d |C.gens|` fitting a word, the program leaves in `res` the address of
`centerExtend C o o'` (`CosetAt`): the input record itself for `o = 0`, and otherwise a new record
in `[f, frontier)` sharing the vectors and generator entries of `C`. Memory below `f` and the input
registers are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 38) {n n' : ℕ} {C : CosetF n n'} {o : Vec n}
    {o' : Vec n'} {f : ℕ} (hf : x.regs frontier = f) (hC : CosetAt w x.mem (x.regs pc) C f)
    (ho : VecAt w x.mem (x.regs po) o f) (ho' : VecAt w x.mem (x.regs po2) o' f)
    (hfit : Fits w (f + alloc C.d C.gens.length)) :
    ∃ y, ExecWithin w program x y (time n C.d C.gens.length) ∧
      CosetAt w y.mem (y.regs res) (centerExtend C o o') (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc C.d C.gens.length ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      y.regs pc = x.regs pc ∧ y.regs po = x.regs po ∧ y.regs po2 = x.regs po2 := by
  obtain ⟨Pc, hPc⟩ : ∃ v, x.regs pc = v := ⟨_, rfl⟩
  obtain ⟨Po, hPo⟩ : ∃ v, x.regs po = v := ⟨_, rfl⟩
  obtain ⟨Po2, hPo2⟩ : ∃ v, x.regs po2 = v := ⟨_, rfl⟩
  rw [hPc] at hC ⊢; rw [hPo] at ho ⊢; rw [hPo2] at ho' ⊢
  have hon : x.mem Po = n := ho.2.1
  have hPof : Po < f := by have := ho.1; omega
  have hfo : Fits w f := hfit.of_le (by omega)
  have h3 : Fits w 3 := hfit.of_le (by unfold alloc; omega)
  unfold program
  wram_exec [hPo, hon]
  refine WP.name fun x₀ hx₀ => ?_
  obtain ⟨x₀i, x₀po, x₀one, x₀zero, x₀two, x₀three, x₀nn, x₀pc, x₀po2, x₀fr, em₀, x₀z⟩ :
      x₀.regs i = 0 ∧ x₀.regs po = Po ∧ x₀.regs one = 1 ∧ x₀.regs zero = 0 ∧ x₀.regs two = 2 ∧
      x₀.regs three = 3 ∧ x₀.regs nn = n ∧ x₀.regs pc = Pc ∧ x₀.regs po2 = Po2 ∧
      x₀.regs frontier = f ∧ x₀.mem = x.mem ∧ x₀.regs z = 1 := by
    subst hx₀
    exact ⟨by wram_simp, by wram_simp [hPo], by wram_simp, by wram_simp, by wram_simp,
      by wram_simp, by wram_simp [hPo, hon], by wram_simp [hPc], by wram_simp [hPo2],
      by wram_simp [hf], rfl, by wram_simp⟩
  clear hx₀
  obtain ⟨y₁, hrun₁, ⟨hR₁, hm₁, hz₁⟩, -⟩ := ExecWithin.loop_count (index := i) (limit := nn)
    (N := n) (T := 10) (body := zeroBody) (ZInv x₀ o)
    (fun y hy => by rw [hy.1 nn (by decide) (by decide) (by decide), x₀nn])
    (zeroBody_exec x₀ x₀po x₀one x₀zero (by rw [em₀]; exact ho) hfo) (by rw [x₀i]; omega)
    ⟨fun _ _ _ _ => rfl, rfl, by
      rw [x₀i, x₀z]
      exact (ite_eq_left fun l hl => absurd hl (Nat.not_lt_zero _)).symm⟩
  rw [x₀i, Nat.sub_zero] at hrun₁
  refine WP.of_execWithin hrun₁ ?_
  have hz₁' : y₁.regs z = if o = 0 then 1 else 0 := by
    rw [hz₁]
    exact if_congr ⟨fun h => funext fun l => h l l.2, fun h l _ => by rw [h]; rfl⟩ rfl rfl
  have r₁ : ∀ q : Fin 38, q ≠ t → q ≠ z → q ≠ i → y₁.regs q = x₀.regs q := hR₁
  have y₁one : y₁.regs one = 1 := by rw [r₁ one (by decide) (by decide) (by decide), x₀one]
  have y₁pc : y₁.regs pc = Pc := by rw [r₁ pc (by decide) (by decide) (by decide), x₀pc]
  have y₁po : y₁.regs po = Po := by rw [r₁ po (by decide) (by decide) (by decide), x₀po]
  have y₁po2 : y₁.regs po2 = Po2 := by rw [r₁ po2 (by decide) (by decide) (by decide), x₀po2]
  have y₁fr : y₁.regs frontier = f := by
    rw [r₁ frontier (by decide) (by decide) (by decide), x₀fr]
  have hm₁' : y₁.mem = x.mem := by rw [hm₁, em₀]
  by_cases ho0 : o = 0
  · have hz1 : y₁.regs z = 1 := by rw [hz₁', ite_eq_left ho0]
    wram_exec [hz1, y₁one, y₁pc]
    rw [centerExtend_of_eq_zero ho0]
    refine ⟨by unfold time; omega, by wram_simp [y₁fr, hm₁']; exact hC,
      by wram_simp [y₁fr]; omega, by wram_simp [y₁fr]; omega,
      fun a _ => by wram_simp [hm₁'], by wram_simp [y₁pc],
      by wram_simp [y₁po], by wram_simp [y₁po2]⟩
  · have hz0 : y₁.regs z = 0 := by rw [hz₁', ite_eq_right ho0]
    wram_exec [hz0, y₁one]
    rw [centerExtend_of_ne_zero ho0]
    wram_call (build_exec hw y₁ y₁pc y₁po y₁po2 y₁fr y₁one
      (by rw [r₁ zero (by decide) (by decide) (by decide), x₀zero])
      (by rw [r₁ two (by decide) (by decide) (by decide), x₀two])
      (by rw [r₁ three (by decide) (by decide) (by decide), x₀three])
      (by rw [r₁ nn (by decide) (by decide) (by decide), x₀nn])
      (by rw [hm₁']; exact hC) (by rw [hm₁']; exact ho) (by rw [hm₁']; exact ho') hfit)
      with y₂ ⟨hC₂, hlo₂, hhi₂, hmem₂, hpc₂, hpo₂, hpo2₂⟩
    refine ⟨by unfold time; omega, hC₂, hlo₂, hhi₂, fun a ha => by rw [hmem₂ a ha, hm₁'],
      hpc₂, hpo₂, hpo2₂⟩

/-- **The extension by the center line on renamed registers.** -/
theorem exec_rename {r w : ℕ} (g : Fin 38 → Fin r) (hg : g.Injective) (hw : 2 ≤ w) (x : Data r)
    {n n' : ℕ} {C : CosetF n n'} {o : Vec n} {o' : Vec n'} {f : ℕ}
    (hf : x.regs (g frontier) = f) (hC : CosetAt w x.mem (x.regs (g pc)) C f)
    (ho : VecAt w x.mem (x.regs (g po)) o f) (ho' : VecAt w x.mem (x.regs (g po2)) o' f)
    (hfit : Fits w (f + alloc C.d C.gens.length)) :
    ∃ y, ExecWithin w (program.rename g) x y (time n C.d C.gens.length) ∧
      CosetAt w y.mem (y.regs (g res)) (centerExtend C o o') (y.regs (g frontier)) ∧
      f ≤ y.regs (g frontier) ∧ y.regs (g frontier) ≤ f + alloc C.d C.gens.length ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      y.regs (g pc) = x.regs (g pc) ∧ y.regs (g po) = x.regs (g po) ∧
      y.regs (g po2) = x.regs (g po2) ∧ ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hf hC ho ho' hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, hframe⟩

end CenterExtendW

/-! ### The part of `R_D` after the recursive call -/

namespace RDPostW

open Algorithm

/-- Bank register `CenterExtendW.pc`. -/
abbrev cPc : Fin 47 := 0
/-- Bank register `CenterExtendW.po`. -/
abbrev cPo : Fin 47 := 1
/-- Bank register `CenterExtendW.po2`. -/
abbrev cPo2 : Fin 47 := 2
/-- Bank register `CenterExtendW.frontier`. -/
abbrev cFrontier : Fin 47 := 3
/-- Bank register `CenterExtendW.res`. -/
abbrev cRes : Fin 47 := 4
/-- The answer `a` of the recursive call (`OptCosetAt`; preserved). -/
abbrev pa : Fin 47 := 38
/-- The center `o` (`VecAt`; preserved). -/
abbrev po : Fin 47 := 39
/-- The center `o'` (`VecAt`; preserved). -/
abbrev po2 : Fin 47 := 40
/-- The frontier. -/
abbrev frontier : Fin 47 := 41
/-- The result: the address of the optional extended coset (`OptCosetAt`). -/
abbrev res : Fin 47 := 42
/-- Scratch. -/
abbrev t : Fin 47 := 43
/-- Constant one. -/
abbrev one : Fin 47 := 44
/-- Constant zero. -/
abbrev zero : Fin 47 := 45
/-- Scratch. -/
abbrev s : Fin 47 := 46

/-- **The part of `R_D` after the recursive call**: the answer `none` stays `none`; an answer
`some C` becomes `some (centerExtend C o o')` (`CenterExtendW`). -/
def program : Code .standard 47 := ram[
  one ← #1; zero ← #0; t ← *pa;
  if t = zero then [ res ← frontier; *res ← zero; s ← res + one; *s ← zero; frontier ← s + one ]
  else [
    t ← pa + one; t ← *t; cPc ← t; cPo ← po; cPo2 ← po2; cFrontier ← frontier;
    ⟪CenterExtendW.program.rename (natBank (by norm_num))⟫;
    t ← cRes; frontier ← cFrontier; res ← frontier; *res ← one; s ← res + one; *s ← t;
    frontier ← s + one ] ]

/-- The instruction bound, for an answer `a` and `o` of dimension `n`. -/
def time {n n' : ℕ} (k : ℕ) : Option (Algorithm.CosetF n n') → ℕ
  | none => 12
  | some C => CenterExtendW.time k C.d C.gens.length + 20

/-- The cells allocated. -/
def alloc {n n' : ℕ} : Option (Algorithm.CosetF n n') → ℕ
  | none => 2
  | some C => CenterExtendW.alloc C.d C.gens.length + 2

/-- **The part of `R_D` after the recursive call on the word RAM.** For an answer `a` of the
recursive call at `pa` (`OptCosetAt`) and the centers `o` at `po`, `o'` at `po2` (`VecAt`) below
the frontier `f`, and `f + alloc a` fitting a word, the program leaves in `res` the address of
`a.map (centerExtend · o o')` (`OptCosetAt`), within `time n a` instructions. Memory below `f` and
the input registers are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 47) {n n' : ℕ} {a : Option (CosetF n n')}
    {o : Vec n} {o' : Vec n'} {f : ℕ} (hf : x.regs frontier = f)
    (ha : OptCosetAt w x.mem (x.regs pa) a f) (ho : VecAt w x.mem (x.regs po) o f)
    (ho' : VecAt w x.mem (x.regs po2) o' f) (hfit : Fits w (f + alloc a)) :
    ∃ y, ExecWithin w program x y (time n a) ∧
      OptCosetAt w y.mem (y.regs res) (a.map fun C => centerExtend C o o') (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc a ∧ (∀ c < f, y.mem c = x.mem c) ∧
      y.regs pa = x.regs pa ∧ y.regs po = x.regs po ∧ y.regs po2 = x.regs po2 := by
  obtain ⟨PA, hPA⟩ : ∃ v, x.regs pa = v := ⟨_, rfl⟩
  obtain ⟨PO, hPO⟩ : ∃ v, x.regs po = v := ⟨_, rfl⟩
  obtain ⟨PO2, hPO2⟩ : ∃ v, x.regs po2 = v := ⟨_, rfl⟩
  rw [hPA] at ha ⊢; rw [hPO] at ho ⊢; rw [hPO2] at ho' ⊢
  have h1 : Fits w 1 := fits_one (by omega)
  unfold program
  cases a with
  | none =>
    obtain ⟨hPAf, h0⟩ := ha
    have hal : alloc (none : Option (CosetF n n')) = 2 := rfl
    rw [hal] at hfit ⊢
    have hf1 : Fits w (f + 1) := hfit.of_le (by omega)
    wram_exec [hPA, h0, hf]
    have ht : time n (none : Option (CosetF n n')) = 12 := rfl
    refine ⟨by rw [ht]; omega, ⟨by wram_simp; omega, by wram_simp⟩, by wram_simp; omega,
      by wram_simp; omega, fun c hc => by wram_simp, by wram_simp [hPA], by wram_simp [hPO],
      by wram_simp [hPO2]⟩
  | some C =>
    obtain ⟨hPAf, h1', hC⟩ := ha
    have hal : alloc (some C) = CenterExtendW.alloc C.d C.gens.length + 2 := rfl
    rw [hal] at hfit ⊢
    have hfP : Fits w (PA + 1) := hfit.of_le (by omega)
    wram_exec [hPA, h1']
    refine WP.name fun x₁ hx₁ => ?_
    obtain ⟨em₁, k₁, e₁, e₂, e₃, e₄, e₅⟩ : x₁.mem = x.mem ∧
        (∀ q : Fin 47, 38 ≤ q.val → q ≠ t → q ≠ one → q ≠ zero → x₁.regs q = x.regs q) ∧
        x₁.regs cPc = x.mem (PA + 1) ∧ x₁.regs cPo = PO ∧ x₁.regs cPo2 = PO2 ∧
        x₁.regs cFrontier = f ∧ x₁.regs one = 1 := by
      subst hx₁
      exact ⟨rfl, fun q hq h₁ h₂ h₃ => by
        have n₁ : q ≠ cPc := RatVec.fin_ne_of_lt hq (by decide)
        have n₂ : q ≠ cPo := RatVec.fin_ne_of_lt hq (by decide)
        have n₃ : q ≠ cPo2 := RatVec.fin_ne_of_lt hq (by decide)
        have n₄ : q ≠ cFrontier := RatVec.fin_ne_of_lt hq (by decide)
        wram_simp, by wram_simp, by wram_simp [hPO], by wram_simp [hPO2], by wram_simp [hf],
        by wram_simp⟩
    clear hx₁
    wram_call (CenterExtendW.exec hw (x₁.comap (natBank (k := 38) (n := 47) (by norm_num)))
        (C := C) (o := o) (o' := o') (f := f) (by show x₁.regs cFrontier = f; exact e₄)
        (by show CosetAt w x₁.mem (x₁.regs cPc) C f; rw [em₁, e₁]; exact hC)
        (by show VecAt w x₁.mem (x₁.regs cPo) o f; rw [em₁, e₂]; exact ho)
        (by show VecAt w x₁.mem (x₁.regs cPo2) o' f; rw [em₁, e₃]; exact ho')
        (hfit.of_le (by omega)))
      renamed (natBank_injective _) with y₁ ⟨⟨hC₁, hlo₁, hhi₁, hmem₁, -, -, -⟩, hout₁⟩
    obtain ⟨R, hR⟩ : ∃ v, y₁.regs cRes = v := ⟨_, rfl⟩
    obtain ⟨F₁, hF₁⟩ : ∃ v, y₁.regs cFrontier = v := ⟨_, rfl⟩
    have hC₁' : CosetAt w y₁.mem R (centerExtend C o o') F₁ := by
      have := hC₁; rw [show y₁.regs (natBank _ CenterExtendW.res) = y₁.regs cRes from rfl, hR,
        show y₁.regs (natBank _ CenterExtendW.frontier) = y₁.regs cFrontier from rfl, hF₁] at this
      exact this
    have hlo₁' : f ≤ F₁ := hF₁ ▸ hlo₁
    have hhi₁' : F₁ ≤ f + CenterExtendW.alloc C.d C.gens.length := hF₁ ▸ hhi₁
    have o₁ : ∀ q : Fin 47, 38 ≤ q.val → y₁.regs q = x₁.regs q := fun q hq =>
      hout₁ q (natBank_ne _ (by omega))
    have y₁one : y₁.regs one = 1 := by rw [o₁ one (by decide), e₅]
    have hf2 : Fits w (F₁ + 1 + 1) := hfit.of_le (by omega)
    wram_exec [hR, hF₁, y₁one]
    have ht : time n (some C) = CenterExtendW.time n C.d C.gens.length + 20 := rfl
    refine ⟨by rw [ht]; omega, ⟨by wram_simp; omega, by wram_simp, ?_⟩, by wram_simp; omega,
      by wram_simp; omega, fun c hc => ?_, ?_, ?_, ?_⟩
    · wram_simp
      refine (hC₁'.mono_mem fun c hc => ?_).mono (by omega)
      exact (upd_lt (show c < F₁ + 1 by omega)).trans (upd_lt hc)
    · wram_simp
      rw [hmem₁ c hc, em₁]
    · wram_simp
      rw [o₁ pa (by decide), k₁ pa (by decide) (by decide) (by decide) (by decide), hPA]
    · wram_simp
      rw [o₁ po (by decide), k₁ po (by decide) (by decide) (by decide) (by decide), hPO]
    · wram_simp
      rw [o₁ po2 (by decide), k₁ po2 (by decide) (by decide) (by decide) (by decide), hPO2]

/-- **The part of `R_D` after the recursive call, on renamed registers.** -/
theorem exec_rename {r w : ℕ} (g : Fin 47 → Fin r) (hg : g.Injective) (hw : 2 ≤ w) (x : Data r)
    {n n' : ℕ} {a : Option (CosetF n n')} {o : Vec n} {o' : Vec n'} {f : ℕ}
    (hf : x.regs (g frontier) = f) (ha : OptCosetAt w x.mem (x.regs (g pa)) a f)
    (ho : VecAt w x.mem (x.regs (g po)) o f) (ho' : VecAt w x.mem (x.regs (g po2)) o' f)
    (hfit : Fits w (f + alloc a)) :
    ∃ y, ExecWithin w (program.rename g) x y (time n a) ∧
      OptCosetAt w y.mem (y.regs (g res)) (a.map fun C => centerExtend C o o')
        (y.regs (g frontier)) ∧
      f ≤ y.regs (g frontier) ∧ y.regs (g frontier) ≤ f + alloc a ∧
      (∀ c < f, y.mem c = x.mem c) ∧ y.regs (g pa) = x.regs (g pa) ∧
      y.regs (g po) = x.regs (g po) ∧ y.regs (g po2) = x.regs (g po2) ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hf ha ho ho' hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, hframe⟩

end RDPostW

/-! ### Level F: the tests of `R_D` -/

section RDF

open Algorithm

variable {n n' : ℕ}

/-- **The tests of `R_D`**: equal sizes and equal squared center norms. -/
def rDTest (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ) (F : List (Vec n))
    (F' : List (Vec n')) : Bool :=
  decide (F.length = F'.length) &&
    decide (form G (centerF G F) (centerF G F) = form G' (centerF G' F') (centerF G' F'))

/-- **`R_D` split at the recursive call**: the tests (`rDTest`), the call on the centered
configurations, and the extension of its answer by the centers (`centerExtend`). -/
theorem rD_eq_ite (shell : List (Vec n) → List (Vec n') → Option (CosetF n n'))
    (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ) (F : List (Vec n))
    (F' : List (Vec n')) :
    rD shell G G' F F' = if rDTest G G' F F' then
      (shell (centeredF G F) (centeredF G' F')).map
        (fun C => centerExtend C (centerF G F) (centerF G' F')) else none := by
  unfold rDTest
  by_cases h₁ : F.length = F'.length
  · by_cases h₂ : form G (centerF G F) (centerF G F) = form G' (centerF G' F') (centerF G' F')
    · rw [rD_eq_map h₁ h₂]
      simp [h₁, h₂]
    · rw [rD_eq_none_of_form_ne h₂]
      simp [h₂]
  · rw [rD_eq_none_of_length_ne h₁]
    simp [h₁]

end RDF

/-! ### The part of `R_D` before the recursive call -/

namespace RDPreW

open Algorithm ShellW

/-- Bank register `CenterW.pg`. -/
abbrev kPg : Fin 187 := 155
/-- Bank register `CenterW.pv`. -/
abbrev kPv : Fin 187 := 156
/-- Bank register `CenterW.beta`. -/
abbrev kBeta : Fin 187 := 157
/-- Bank register `CenterW.half`. -/
abbrev kHalf : Fin 187 := 158
/-- Bank register `CenterW.frontier`. -/
abbrev kFrontier : Fin 187 := 159
/-- Bank register `CenterW.res`. -/
abbrev kRes : Fin 187 := 160
/-- Bank register `Form.pg`. -/
abbrev fPg : Fin 187 := 103
/-- Bank register `Form.px`. -/
abbrev fPx : Fin 187 := 104
/-- Bank register `Form.py`. -/
abbrev fPy : Fin 187 := 105
/-- Bank register `Form.beta`. -/
abbrev fBeta : Fin 187 := 106
/-- Bank register `Form.half`. -/
abbrev fHalf : Fin 187 := 107
/-- Bank register `Form.frontier`. -/
abbrev fFrontier : Fin 187 := 108
/-- Bank register `Form.res`. -/
abbrev fRes : Fin 187 := 109
/-- Bank register `RatEqW.pa`. -/
abbrev ePa : Fin 187 := 18
/-- Bank register `RatEqW.pb`. -/
abbrev ePb : Fin 187 := 19
/-- Bank register `RatEqW.flag`. -/
abbrev eFlag : Fin 187 := 20
/-- Bank register `MapSubW.pv`. -/
abbrev mPv : Fin 187 := 89
/-- Bank register `MapSubW.pc`. -/
abbrev mPc : Fin 187 := 90
/-- Bank register `MapSubW.beta`. -/
abbrev mBeta : Fin 187 := 91
/-- Bank register `MapSubW.half`. -/
abbrev mHalf : Fin 187 := 92
/-- Bank register `MapSubW.frontier`. -/
abbrev mFrontier : Fin 187 := 93
/-- Bank register `MapSubW.res`. -/
abbrev mRes : Fin 187 := 94
/-- The Gram matrix `G` (`MatAt`; preserved). -/
abbrev pg : Fin 187 := 169
/-- The Gram matrix `G'` (`MatAt`; preserved). -/
abbrev pg2 : Fin 187 := 170
/-- The configuration `F` (`VecListAt`; preserved). -/
abbrev pf : Fin 187 := 171
/-- The configuration `F'` (`VecListAt`; preserved). -/
abbrev pf2 : Fin 187 := 172
/-- The radix (preserved). -/
abbrev beta : Fin 187 := 173
/-- The half width `w / 2` (preserved). -/
abbrev half : Fin 187 := 174
/-- The frontier. -/
abbrev frontier : Fin 187 := 175
/-- Output: `1` if the tests of `R_D` pass. -/
abbrev flag : Fin 187 := 176
/-- Output: the center `o_F`. -/
abbrev ro : Fin 187 := 177
/-- Output: the center `o_{F'}`. -/
abbrev ro2 : Fin 187 := 178
/-- Output: the centered configuration `F − o_F`. -/
abbrev rc : Fin 187 := 179
/-- Output: the centered configuration `F' − o_{F'}`. -/
abbrev rc2 : Fin 187 := 180
/-- Constant one. -/
abbrev one : Fin 187 := 181
/-- Constant zero. -/
abbrev zero : Fin 187 := 182
/-- The size of `F`. -/
abbrev a : Fin 187 := 183
/-- The size of `F'`. -/
abbrev b : Fin 187 := 184
/-- The squared norm of `o_F`. -/
abbrev q1 : Fin 187 := 185
/-- The squared norm of `o_{F'}`. -/
abbrev q2 : Fin 187 := 186

/-- The centered configurations (`MapSubW`), when the tests pass. -/
def tail : Code .standard 187 := ram[
  mPv ← pf; mPc ← ro; mBeta ← beta; mHalf ← half; mFrontier ← frontier;
  ⟪MapSubW.program.rename (natBank (by norm_num))⟫; rc ← mRes; frontier ← mFrontier;
  mPv ← pf2; mPc ← ro2; mBeta ← beta; mHalf ← half; mFrontier ← frontier;
  ⟪MapSubW.program.rename (natBank (by norm_num))⟫; rc2 ← mRes; frontier ← mFrontier;
  flag ← one ]

/-- The centers (`CenterW`), their squared norms (`Form`), their comparison (`RatEqW`), and the
centered configurations if they agree. -/
def main : Code .standard 187 := ram[
  kPg ← pg; kPv ← pf; kBeta ← beta; kHalf ← half; kFrontier ← frontier;
  ⟪CenterW.program.rename (natBank (by norm_num))⟫; ro ← kRes; frontier ← kFrontier;
  kPg ← pg2; kPv ← pf2; kBeta ← beta; kHalf ← half; kFrontier ← frontier;
  ⟪CenterW.program.rename (natBank (by norm_num))⟫; ro2 ← kRes; frontier ← kFrontier;
  fPg ← pg; fPx ← ro; fPy ← ro; fBeta ← beta; fHalf ← half; fFrontier ← frontier;
  ⟪Form.program.rename (natBank (by norm_num))⟫; q1 ← fRes; frontier ← fFrontier;
  fPg ← pg2; fPx ← ro2; fPy ← ro2; fBeta ← beta; fHalf ← half; fFrontier ← frontier;
  ⟪Form.program.rename (natBank (by norm_num))⟫; q2 ← fRes; frontier ← fFrontier;
  ePa ← q1; ePb ← q2;
  ⟪RatEqW.program.rename (natBank (by norm_num))⟫;
  if eFlag = one then [ ⟪tail⟫ ] else [ flag ← zero ] ]

/-- **The part of `R_D` before the recursive call**: the size test, then `main`. -/
def program : Code .standard 187 := ram[
  one ← #1; zero ← #0; a ← *pf; b ← *pf2;
  if a = b then [ ⟪main⟫ ] else [ flag ← zero ] ]

/-- The bits of the entries of the centers, for `k` points. -/
abbrev cβ (n k β : ℕ) : ℕ := centerBits n k β

/-- The digits of the entries of the centers, for `k` points. -/
abbrev cℓ (n k β ℓ : ℕ) : ℕ := centerDigits n k β ℓ

/-- The instruction bound of `tail`. -/
def tailTime (n n' k β ℓ : ℕ) : ℕ :=
  MapSubW.time n k (cβ n k β) (cℓ n k β ℓ) + MapSubW.time n' k (cβ n' k β) (cℓ n' k β ℓ) + 20

/-- The cells allocated by `tail`. -/
def tailAlloc (n n' k β ℓ : ℕ) : ℕ :=
  MapSubW.alloc n k (cβ n k β) (cℓ n k β ℓ) + MapSubW.alloc n' k (cβ n' k β) (cℓ n' k β ℓ)

/-- The instruction bound of `main`. -/
def mainTime (n n' k β ℓ : ℕ) : ℕ :=
  CenterW.time n k β ℓ + CenterW.time n' k β ℓ + Form.time n (cβ n k β) (cℓ n k β ℓ) +
    Form.time n' (cβ n' k β) (cℓ n' k β ℓ) +
    RatEqW.time (Proj.formDigits n (cℓ n k β ℓ)) (Proj.formDigits n' (cℓ n' k β ℓ)) +
    tailTime n n' k β ℓ + 40

/-- The instruction bound of `R_D`'s tests and centering, for dimensions `n`, `n'`, `k` points and
entries of at most `β` bits and `ℓ` digits. -/
def time (n n' k β ℓ : ℕ) : ℕ := mainTime n n' k β ℓ + 10

/-- The cells allocated. -/
def alloc (n n' k β ℓ : ℕ) : ℕ :=
  CenterW.alloc n k β ℓ + CenterW.alloc n' k β ℓ + Form.alloc n (cβ n k β) (cℓ n k β ℓ) +
    Form.alloc n' (cβ n' k β) (cℓ n' k β ℓ) + tailAlloc n n' k β ℓ

/-- **The centered configurations.** -/
theorem tail_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 187) {n n' : ℕ} {F : List (Vec n)}
    {F' : List (Vec n')} {o : Vec n} {o' : Vec n'} {f β₁ ℓ₁ β₂ ℓ₂ : ℕ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hone : x.regs one = 1)
    (hpf : VecListAt w x.mem (x.regs pf) F.get f) (hpf2 : VecListAt w x.mem (x.regs pf2) F'.get f)
    (hro : VecAt w x.mem (x.regs ro) o f) (hro2 : VecAt w x.mem (x.regs ro2) o' f)
    (hFb : ∀ v ∈ F, ∀ i, ratBits (v i) ≤ β₁) (hFd : ∀ v ∈ F, ∀ i, ratDigits w (v i) ≤ ℓ₁)
    (hob : ∀ i, ratBits (o i) ≤ β₁) (hod : ∀ i, ratDigits w (o i) ≤ ℓ₁)
    (hF'b : ∀ v ∈ F', ∀ i, ratBits (v i) ≤ β₂) (hF'd : ∀ v ∈ F', ∀ i, ratDigits w (v i) ≤ ℓ₂)
    (ho'b : ∀ i, ratBits (o' i) ≤ β₂) (ho'd : ∀ i, ratDigits w (o' i) ≤ ℓ₂)
    (hfit : Fits w (f + MapSubW.alloc n F.length β₁ ℓ₁ + MapSubW.alloc n' F'.length β₂ ℓ₂)) :
    ∃ y, ExecWithin w tail x y
        (MapSubW.time n F.length β₁ ℓ₁ + MapSubW.time n' F'.length β₂ ℓ₂ + 20) ∧
      y.regs flag = 1 ∧
      VecListAt w y.mem (y.regs rc) (F.map (· - o)).get (y.regs frontier) ∧
      VecListAt w y.mem (y.regs rc2) (F'.map (· - o')).get (y.regs frontier) ∧
      f ≤ y.regs frontier ∧
      y.regs frontier ≤ f + MapSubW.alloc n F.length β₁ ℓ₁ + MapSubW.alloc n' F'.length β₂ ℓ₂ ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      (∀ q : Fin 187, 169 ≤ q.val → q ≠ rc → q ≠ rc2 → q ≠ frontier → q ≠ flag →
        y.regs q = x.regs q) := by
  unfold tail
  wram_exec [hf]
  refine WP.name fun x₁ hx₁ => ?_
  obtain ⟨e₁, e₂, e₃, e₄, e₅, em₁, k₁⟩ : x₁.regs mPv = x.regs pf ∧ x₁.regs mPc = x.regs ro ∧
      x₁.regs mBeta = radix w ∧ x₁.regs mHalf = w / 2 ∧ x₁.regs mFrontier = f ∧ x₁.mem = x.mem ∧
      (∀ q : Fin 187, 169 ≤ q.val → x₁.regs q = x.regs q) := by
    subst hx₁
    exact ⟨by wram_simp, by wram_simp, by wram_simp [hbeta], by wram_simp [hhalf],
      by wram_simp [hf], rfl, fun q hq => by
        have n₁ : q ≠ mPv := RatVec.fin_ne_of_lt hq (by decide)
        have n₂ : q ≠ mPc := RatVec.fin_ne_of_lt hq (by decide)
        have n₃ : q ≠ mBeta := RatVec.fin_ne_of_lt hq (by decide)
        have n₄ : q ≠ mHalf := RatVec.fin_ne_of_lt hq (by decide)
        have n₅ : q ≠ mFrontier := RatVec.fin_ne_of_lt hq (by decide)
        wram_simp⟩
  clear hx₁
  wram_call (MapSubW.exec hw (x₁.comap (natBank (k := 102) (n := 187) (by norm_num)))
      (L := F) (c := o) (f := f) (β := β₁) (ℓ := ℓ₁)
      (by show x₁.regs mBeta = radix w; exact e₃) (by show x₁.regs mHalf = w / 2; exact e₄)
      (by show x₁.regs mFrontier = f; exact e₅)
      (by show VecListAt w x₁.mem (x₁.regs mPv) F.get f; rw [e₁, em₁]; exact hpf)
      (by show VecAt w x₁.mem (x₁.regs mPc) o f; rw [e₂, em₁]; exact hro)
      hFb hFd hob hod (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₁ ⟨⟨hres₁, hL₁, -, hfr₁, hmem₁, -, -, -, -⟩, hout₁⟩
  have hres₁' : y₁.regs mRes = f := hres₁
  obtain ⟨F₁, hF₁⟩ : ∃ v, y₁.regs mFrontier = v := ⟨_, rfl⟩
  have hfr₁' : F₁ ≤ f + MapSubW.alloc n F.length β₁ ℓ₁ := hF₁ ▸ hfr₁
  have hL₁' : VecListAt w y₁.mem f (F.map (· - o)).get F₁ := hF₁ ▸ hL₁
  have hfF₁ : f ≤ F₁ := by have := hL₁'.1; omega
  have o₁ : ∀ q : Fin 187, 169 ≤ q.val → y₁.regs q = x₁.regs q := fun q hq =>
    hout₁ q (natBank_ne _ (by omega))
  have m₁ : ∀ a < f, y₁.mem a = x.mem a := fun a ha => by rw [hmem₁ a ha, em₁]
  wram_exec [hres₁', hF₁]
  refine WP.name fun x₂ hx₂ => ?_
  obtain ⟨e₆, e₇, e₈, e₉, e₁₀, em₂, k₂, x₂rc, x₂fr⟩ : x₂.regs mPv = x.regs pf2 ∧
      x₂.regs mPc = x.regs ro2 ∧ x₂.regs mBeta = radix w ∧ x₂.regs mHalf = w / 2 ∧
      x₂.regs mFrontier = F₁ ∧ x₂.mem = y₁.mem ∧
      (∀ q : Fin 187, 169 ≤ q.val → q ≠ rc → q ≠ frontier → x₂.regs q = x.regs q) ∧
      x₂.regs rc = f ∧ x₂.regs frontier = F₁ := by
    subst hx₂
    refine ⟨?_, ?_, ?_, ?_, by wram_simp, rfl, fun q hq h₁ h₂ => ?_, by wram_simp, by wram_simp⟩
    · wram_simp; rw [o₁ pf2 (by decide), k₁ pf2 (by decide)]
    · wram_simp; rw [o₁ ro2 (by decide), k₁ ro2 (by decide)]
    · wram_simp; rw [o₁ beta (by decide), k₁ beta (by decide), hbeta]
    · wram_simp; rw [o₁ half (by decide), k₁ half (by decide), hhalf]
    · have n₁ : q ≠ mPv := RatVec.fin_ne_of_lt hq (by decide)
      have n₂ : q ≠ mPc := RatVec.fin_ne_of_lt hq (by decide)
      have n₃ : q ≠ mBeta := RatVec.fin_ne_of_lt hq (by decide)
      have n₄ : q ≠ mHalf := RatVec.fin_ne_of_lt hq (by decide)
      have n₅ : q ≠ mFrontier := RatVec.fin_ne_of_lt hq (by decide)
      wram_simp
      rw [o₁ q hq, k₁ q hq]
  clear hx₂
  wram_call (MapSubW.exec hw (x₂.comap (natBank (k := 102) (n := 187) (by norm_num)))
      (L := F') (c := o') (f := F₁) (β := β₂) (ℓ := ℓ₂)
      (by show x₂.regs mBeta = radix w; exact e₈) (by show x₂.regs mHalf = w / 2; exact e₉)
      (by show x₂.regs mFrontier = F₁; exact e₁₀)
      (by
        show VecListAt w x₂.mem (x₂.regs mPv) F'.get F₁
        rw [e₆, em₂]
        exact (hpf2.mono_mem fun a ha => m₁ a ha).mono_cosets hfF₁)
      (by
        show VecAt w x₂.mem (x₂.regs mPc) o' F₁
        rw [e₇, em₂]
        exact VecAt.mono (hro2.mono_mem fun a ha => m₁ a ha) hfF₁)
      hF'b hF'd ho'b ho'd (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₂ ⟨⟨hres₂, hL₂, -, hfr₂, hmem₂, -, -, -, -⟩, hout₂⟩
  have hres₂' : y₂.regs mRes = F₁ := hres₂
  obtain ⟨F₂, hF₂⟩ : ∃ v, y₂.regs mFrontier = v := ⟨_, rfl⟩
  have hfr₂' : F₂ ≤ F₁ + MapSubW.alloc n' F'.length β₂ ℓ₂ := hF₂ ▸ hfr₂
  have hL₂' : VecListAt w y₂.mem F₁ (F'.map (· - o')).get F₂ := hF₂ ▸ hL₂
  have hfF₂ : F₁ ≤ F₂ := by have := hL₂'.1; omega
  have o₂ : ∀ q : Fin 187, 169 ≤ q.val → y₂.regs q = x₂.regs q := fun q hq =>
    hout₂ q (natBank_ne _ (by omega))
  have m₂ : ∀ a < F₁, y₂.mem a = y₁.mem a := fun a ha => by rw [hmem₂ a ha, em₂]
  have hrc : y₂.regs rc = f := by rw [o₂ rc (by decide), x₂rc]
  have y₂one : y₂.regs one = 1 := by
    rw [o₂ one (by decide), k₂ one (by decide) (by decide) (by decide), hone]
  wram_exec [hres₂', hF₂, y₂one]
  refine ⟨by wram_simp, ?_, ?_, by wram_simp; omega, by wram_simp; omega, fun a ha => ?_,
    fun q hq h₁ h₂ h₃ h₄ => ?_⟩
  · wram_simp
    rw [hrc]
    exact (hL₁'.mono_mem fun a ha => m₂ a ha).mono_cosets hfF₂
  · wram_simp
    exact hL₂'
  · wram_simp
    rw [m₂ a (by omega), m₁ a ha]
  · wram_simp
    rw [o₂ q hq, k₂ q hq h₁ h₃]

set_option maxHeartbeats 4000000 in
/-- **The centers, their squared norms, and the centered configurations.** -/
theorem main_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 187) {n n' : ℕ} {G : Matrix (Fin n) (Fin n) ℚ}
    {G' : Matrix (Fin n') (Fin n') ℚ} {F : List (Vec n)} {F' : List (Vec n')} {f β ℓ : ℕ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hone : x.regs one = 1) (hzero : x.regs zero = 0)
    (hpg : MatAt w x.mem (x.regs pg) G f) (hpg2 : MatAt w x.mem (x.regs pg2) G' f)
    (hpf : VecListAt w x.mem (x.regs pf) F.get f) (hpf2 : VecListAt w x.mem (x.regs pf2) F'.get f)
    (hlen : F.length = F'.length)
    (hGb : ∀ i j, ratBits (G i j) ≤ β) (hGd : ∀ i j, ratDigits w (G i j) ≤ ℓ)
    (hG'b : ∀ i j, ratBits (G' i j) ≤ β) (hG'd : ∀ i j, ratDigits w (G' i j) ≤ ℓ)
    (hFb : ∀ v ∈ F, ∀ i, ratBits (v i) ≤ β) (hFd : ∀ v ∈ F, ∀ i, ratDigits w (v i) ≤ ℓ)
    (hF'b : ∀ v ∈ F', ∀ i, ratBits (v i) ≤ β) (hF'd : ∀ v ∈ F', ∀ i, ratDigits w (v i) ≤ ℓ)
    (hfit : Fits w (f + alloc n n' F.length β ℓ)) :
    ∃ y, ExecWithin w main x y (mainTime n n' F.length β ℓ) ∧
      y.regs flag = (if form G (centerF G F) (centerF G F) =
        form G' (centerF G' F') (centerF G' F') then 1 else 0) ∧
      (form G (centerF G F) (centerF G F) = form G' (centerF G' F') (centerF G' F') →
        VecAt w y.mem (y.regs ro) (centerF G F) (y.regs frontier) ∧
        VecAt w y.mem (y.regs ro2) (centerF G' F') (y.regs frontier) ∧
        VecListAt w y.mem (y.regs rc) (centeredF G F).get (y.regs frontier) ∧
        VecListAt w y.mem (y.regs rc2) (centeredF G' F').get (y.regs frontier)) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc n n' F.length β ℓ ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      (∀ q : Fin 187, 169 ≤ q.val → q.val ≤ 174 → y.regs q = x.regs q) := by
  obtain ⟨k, hk⟩ : ∃ k, F.length = k := ⟨_, rfl⟩
  have hk' : F'.length = k := hlen ▸ hk
  have hal : alloc n n' F.length β ℓ = CenterW.alloc n k β ℓ + CenterW.alloc n' k β ℓ +
      Form.alloc n (cβ n k β) (cℓ n k β ℓ) + Form.alloc n' (cβ n' k β) (cℓ n' k β ℓ) +
      (MapSubW.alloc n k (cβ n k β) (cℓ n k β ℓ) + MapSubW.alloc n' k (cβ n' k β) (cℓ n' k β ℓ)) :=
    by rw [hk]; rfl
  rw [hal] at hfit
  -- sizes of the centers
  have hcF : ∀ i, ratBits (centerF G F i) ≤ cβ n k β ∧ ratDigits w (centerF G F i) ≤ cℓ n k β ℓ :=
    fun i => hk ▸ sizes_centerF hw hGb hGd hFb hFd i
  have hcF' : ∀ i, ratBits (centerF G' F' i) ≤ cβ n' k β ∧
      ratDigits w (centerF G' F' i) ≤ cℓ n' k β ℓ :=
    fun i => hk' ▸ sizes_centerF hw hG'b hG'd hF'b hF'd i
  have hβ₁ : β ≤ cβ n k β := le_centerBits n k β
  have hβ₂ : β ≤ cβ n' k β := le_centerBits n' k β
  have hℓ₁ : ℓ ≤ cℓ n k β ℓ := le_centerDigits n k β ℓ
  have hℓ₂ : ℓ ≤ cℓ n' k β ℓ := le_centerDigits n' k β ℓ
  have hq₁ := Proj.sizes_form hw (G := G) (u := centerF G F) (v := centerF G F)
    (fun i j => (hGb i j).trans hβ₁) (fun i j => (hGd i j).trans hℓ₁)
    (fun i => (hcF i).1) (fun i => (hcF i).2) (fun i => (hcF i).1) (fun i => (hcF i).2)
  have hq₂ := Proj.sizes_form hw (G := G') (u := centerF G' F') (v := centerF G' F')
    (fun i j => (hG'b i j).trans hβ₂) (fun i j => (hG'd i j).trans hℓ₂)
    (fun i => (hcF' i).1) (fun i => (hcF' i).2) (fun i => (hcF' i).1) (fun i => (hcF' i).2)
  have hT₁ : CenterW.time n F.length β ℓ = CenterW.time n k β ℓ := by rw [hk]
  have hT₂ : CenterW.time n' F'.length β ℓ = CenterW.time n' k β ℓ := by rw [hk']
  have hT₃ : MapSubW.time n F.length (cβ n k β) (cℓ n k β ℓ) =
      MapSubW.time n k (cβ n k β) (cℓ n k β ℓ) := by rw [hk]
  have hT₄ : MapSubW.time n' F'.length (cβ n' k β) (cℓ n' k β ℓ) =
      MapSubW.time n' k (cβ n' k β) (cℓ n' k β ℓ) := by rw [hk']
  have hT₅ : RatEqW.time (ratDigits w (form G (centerF G F) (centerF G F)))
      (ratDigits w (form G' (centerF G' F') (centerF G' F'))) ≤
      RatEqW.time (Proj.formDigits n (cℓ n k β ℓ)) (Proj.formDigits n' (cℓ n' k β ℓ)) := by
    unfold RatEqW.time; have := hq₁.2; have := hq₂.2; omega
  have hmt : mainTime n n' F.length β ℓ = CenterW.time n k β ℓ + CenterW.time n' k β ℓ +
      Form.time n (cβ n k β) (cℓ n k β ℓ) + Form.time n' (cβ n' k β) (cℓ n' k β ℓ) +
      RatEqW.time (Proj.formDigits n (cℓ n k β ℓ)) (Proj.formDigits n' (cℓ n' k β ℓ)) +
      (MapSubW.time n k (cβ n k β) (cℓ n k β ℓ) + MapSubW.time n' k (cβ n' k β) (cℓ n' k β ℓ) +
        20) + 40 := by rw [hk]; rfl
  rw [hmt]
  obtain ⟨PG, hPG⟩ : ∃ v, x.regs pg = v := ⟨_, rfl⟩
  obtain ⟨PG2, hPG2⟩ : ∃ v, x.regs pg2 = v := ⟨_, rfl⟩
  obtain ⟨PF, hPF⟩ : ∃ v, x.regs pf = v := ⟨_, rfl⟩
  obtain ⟨PF2, hPF2⟩ : ∃ v, x.regs pf2 = v := ⟨_, rfl⟩
  rw [hPG] at hpg; rw [hPG2] at hpg2; rw [hPF] at hpf; rw [hPF2] at hpf2
  unfold main
  -- the center of `F`
  wram_exec [hPG, hPF, hbeta, hhalf, hf]
  refine WP.name fun x₁ hx₁ => ?_
  obtain ⟨em₁, k₁⟩ : x₁.mem = x.mem ∧ ∀ q : Fin 187, 169 ≤ q.val → x₁.regs q = x.regs q := by
    subst hx₁
    exact ⟨rfl, fun q hq => by
      have n₁ : q ≠ kPg := RatVec.fin_ne_of_lt hq (by decide)
      have n₂ : q ≠ kPv := RatVec.fin_ne_of_lt hq (by decide)
      have n₃ : q ≠ kBeta := RatVec.fin_ne_of_lt hq (by decide)
      have n₄ : q ≠ kHalf := RatVec.fin_ne_of_lt hq (by decide)
      have n₅ : q ≠ kFrontier := RatVec.fin_ne_of_lt hq (by decide)
      wram_simp⟩
  wram_call (CenterW.exec hw (x₁.comap (natBank (k := 169) (n := 187) (by norm_num)))
      (G := G) (F := F) (f := f) (β := β) (ℓ := ℓ)
      (by show x₁.regs kBeta = radix w; subst hx₁; wram_simp [hbeta])
      (by show x₁.regs kHalf = w / 2; subst hx₁; wram_simp [hhalf])
      (by show x₁.regs kFrontier = f; subst hx₁; wram_simp [hf])
      (by show MatAt w x₁.mem (x₁.regs kPg) G f; rw [em₁]; subst hx₁; wram_simp [hPG]; exact hpg)
      (by
        show VecListAt w x₁.mem (x₁.regs kPv) F.get f
        rw [em₁]; subst hx₁; wram_simp [hPF]; exact hpf)
      hGb hGd hFb hFd (hfit.of_le (by rw [hk]; omega)))
    renamed (natBank_injective _) with y₁ ⟨⟨hres₁, hV₁, hfr₁, hmem₁, -, -, -, -⟩, hout₁⟩
  clear hx₁
  have hres₁' : y₁.regs kRes = f := hres₁
  obtain ⟨F₁, hF₁⟩ : ∃ v, y₁.regs kFrontier = v := ⟨_, rfl⟩
  have hfr₁' : F₁ ≤ f + CenterW.alloc n k β ℓ := by rw [← hk]; exact hF₁ ▸ hfr₁
  have hV₁' : VecAt w y₁.mem f (centerF G F) F₁ := hF₁ ▸ hV₁
  have hfF₁ : f ≤ F₁ := by have := hV₁'.1; omega
  have o₁ : ∀ q : Fin 187, 169 ≤ q.val → y₁.regs q = x.regs q := fun q hq => by
    rw [hout₁ q (natBank_ne _ (by omega)), k₁ q hq]
  have m₁ : ∀ a < f, y₁.mem a = x.mem a := fun a ha => by rw [hmem₁ a ha, em₁]
  have y₁pg2 : y₁.regs pg2 = PG2 := by rw [o₁ pg2 (by decide), hPG2]
  have y₁pf2 : y₁.regs pf2 = PF2 := by rw [o₁ pf2 (by decide), hPF2]
  have y₁beta : y₁.regs beta = radix w := by rw [o₁ beta (by decide), hbeta]
  have y₁half : y₁.regs half = w / 2 := by rw [o₁ half (by decide), hhalf]
  -- the center of `F'`
  wram_exec [hres₁', hF₁, y₁pg2, y₁pf2, y₁beta, y₁half]
  refine WP.name fun x₂ hx₂ => ?_
  obtain ⟨em₂, k₂, x₂ro, x₂fr⟩ : x₂.mem = y₁.mem ∧
      (∀ q : Fin 187, 169 ≤ q.val → q ≠ ro → q ≠ frontier → x₂.regs q = x.regs q) ∧
      x₂.regs ro = f ∧ x₂.regs frontier = F₁ := by
    subst hx₂
    refine ⟨rfl, fun q hq h₁ h₂ => ?_, by wram_simp, by wram_simp⟩
    have n₁ : q ≠ kPg := RatVec.fin_ne_of_lt hq (by decide)
    have n₂ : q ≠ kPv := RatVec.fin_ne_of_lt hq (by decide)
    have n₃ : q ≠ kBeta := RatVec.fin_ne_of_lt hq (by decide)
    have n₄ : q ≠ kHalf := RatVec.fin_ne_of_lt hq (by decide)
    have n₅ : q ≠ kFrontier := RatVec.fin_ne_of_lt hq (by decide)
    wram_simp
    exact o₁ q hq
  wram_call (CenterW.exec hw (x₂.comap (natBank (k := 169) (n := 187) (by norm_num)))
      (G := G') (F := F') (f := F₁) (β := β) (ℓ := ℓ)
      (by show x₂.regs kBeta = radix w; subst hx₂; wram_simp [y₁beta])
      (by show x₂.regs kHalf = w / 2; subst hx₂; wram_simp [y₁half])
      (by show x₂.regs kFrontier = F₁; subst hx₂; wram_simp [hF₁])
      (by
        show MatAt w x₂.mem (x₂.regs kPg) G' F₁
        rw [em₂]; subst hx₂; wram_simp [y₁pg2]
        exact RatVec.matAt_mono (hpg2.mono_mem fun a ha => m₁ a ha) hfF₁)
      (by
        show VecListAt w x₂.mem (x₂.regs kPv) F'.get F₁
        rw [em₂]; subst hx₂; wram_simp [y₁pf2]
        exact (hpf2.mono_mem fun a ha => m₁ a ha).mono_cosets hfF₁)
      hG'b hG'd hF'b hF'd (hfit.of_le (by rw [hk']; omega)))
    renamed (natBank_injective _) with y₂ ⟨⟨hres₂, hV₂, hfr₂, hmem₂, -, -, -, -⟩, hout₂⟩
  clear hx₂
  have hres₂' : y₂.regs kRes = F₁ := hres₂
  obtain ⟨F₂, hF₂⟩ : ∃ v, y₂.regs kFrontier = v := ⟨_, rfl⟩
  have hfr₂' : F₂ ≤ F₁ + CenterW.alloc n' k β ℓ := by rw [← hk']; exact hF₂ ▸ hfr₂
  have hV₂' : VecAt w y₂.mem F₁ (centerF G' F') F₂ := hF₂ ▸ hV₂
  have hfF₂ : F₁ ≤ F₂ := by have := hV₂'.1; omega
  have o₂ : ∀ q : Fin 187, 169 ≤ q.val → q ≠ ro → q ≠ frontier → y₂.regs q = x.regs q :=
    fun q hq h₁ h₂ => by rw [hout₂ q (natBank_ne _ (by omega)), k₂ q hq h₁ h₂]
  have y₂ro : y₂.regs ro = f := by rw [hout₂ ro (natBank_ne _ (by decide)), x₂ro]
  have m₂ : ∀ a < F₁, y₂.mem a = y₁.mem a := fun a ha => by rw [hmem₂ a ha, em₂]
  have y₂pg : y₂.regs pg = PG := by rw [o₂ pg (by decide) (by decide) (by decide), hPG]
  have y₂pg2 : y₂.regs pg2 = PG2 := by rw [o₂ pg2 (by decide) (by decide) (by decide), hPG2]
  have y₂beta : y₂.regs beta = radix w := by
    rw [o₂ beta (by decide) (by decide) (by decide), hbeta]
  have y₂half : y₂.regs half = w / 2 := by rw [o₂ half (by decide) (by decide) (by decide), hhalf]
  -- the squared norm of `o_F`
  wram_exec [hres₂', hF₂, y₂pg, y₂ro, y₂beta, y₂half]
  refine WP.name fun x₃ hx₃ => ?_
  obtain ⟨em₃, k₃, x₃ro2, x₃fr⟩ : x₃.mem = y₂.mem ∧
      (∀ q : Fin 187, 169 ≤ q.val → q ≠ ro2 → q ≠ frontier → x₃.regs q = y₂.regs q) ∧
      x₃.regs ro2 = F₁ ∧ x₃.regs frontier = F₂ := by
    subst hx₃
    refine ⟨rfl, fun q hq h₁ h₂ => ?_, by wram_simp, by wram_simp⟩
    have n₁ : q ≠ fPg := RatVec.fin_ne_of_lt hq (by decide)
    have n₂ : q ≠ fPx := RatVec.fin_ne_of_lt hq (by decide)
    have n₃ : q ≠ fPy := RatVec.fin_ne_of_lt hq (by decide)
    have n₄ : q ≠ fBeta := RatVec.fin_ne_of_lt hq (by decide)
    have n₅ : q ≠ fHalf := RatVec.fin_ne_of_lt hq (by decide)
    have n₆ : q ≠ fFrontier := RatVec.fin_ne_of_lt hq (by decide)
    wram_simp
  have m₁₂ : ∀ a < f, y₂.mem a = x.mem a := fun a ha => by rw [m₂ a (by omega), m₁ a ha]
  wram_call (Form.exec hw (x₃.comap (natBank (k := 113) (n := 187) (by norm_num)))
      (G := G) (u := centerF G F) (v := centerF G F) (f := F₂) (β := cβ n k β)
      (ℓ := cℓ n k β ℓ)
      (by show x₃.regs fBeta = radix w; subst hx₃; wram_simp [y₂beta])
      (by show x₃.regs fHalf = w / 2; subst hx₃; wram_simp [y₂half])
      (by show x₃.regs fFrontier = F₂; subst hx₃; wram_simp [hF₂])
      (by
        show MatAt w x₃.mem (x₃.regs fPg) G F₂
        rw [em₃]; subst hx₃; wram_simp [y₂pg]
        exact RatVec.matAt_mono (hpg.mono_mem fun a ha => m₁₂ a ha) (by omega))
      (by
        show VecAt w x₃.mem (x₃.regs fPx) (centerF G F) F₂
        rw [em₃]; subst hx₃; wram_simp [y₂ro]
        exact VecAt.mono (hV₁'.mono_mem fun a ha => m₂ a ha) hfF₂)
      (by
        show VecAt w x₃.mem (x₃.regs fPy) (centerF G F) F₂
        rw [em₃]; subst hx₃; wram_simp [y₂ro]
        exact VecAt.mono (hV₁'.mono_mem fun a ha => m₂ a ha) hfF₂)
      (fun i j => (hGb i j).trans hβ₁) (fun i j => (hGd i j).trans hℓ₁)
      (fun i => (hcF i).1) (fun i => (hcF i).2) (fun i => (hcF i).1) (fun i => (hcF i).2)
      (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₃ ⟨⟨hres₃, hQ₃, -, -, hfr₃, hmem₃, -, -, -, -, -⟩, hout₃⟩
  clear hx₃
  have hres₃' : y₃.regs fRes = F₂ := hres₃
  obtain ⟨F₃, hF₃⟩ : ∃ v, y₃.regs fFrontier = v := ⟨_, rfl⟩
  have hfr₃' : F₃ ≤ F₂ + Form.alloc n (cβ n k β) (cℓ n k β ℓ) := hF₃ ▸ hfr₃
  have hQ₃' : RatAt w y₃.mem F₂ (form G (centerF G F) (centerF G F)) F₃ := hF₃ ▸ hQ₃
  have hfF₃ : F₂ ≤ F₃ := by have := hQ₃'.1; omega
  have o₃ : ∀ q : Fin 187, 169 ≤ q.val → q ≠ ro2 → q ≠ frontier → y₃.regs q = y₂.regs q :=
    fun q hq h₁ h₂ => by rw [hout₃ q (natBank_ne _ (by omega)), k₃ q hq h₁ h₂]
  have y₃ro2 : y₃.regs ro2 = F₁ := by rw [hout₃ ro2 (natBank_ne _ (by decide)), x₃ro2]
  have m₃ : ∀ a < F₂, y₃.mem a = y₂.mem a := fun a ha => by rw [hmem₃ a ha, em₃]
  have y₃pg2 : y₃.regs pg2 = PG2 := by rw [o₃ pg2 (by decide) (by decide) (by decide), y₂pg2]
  have y₃beta : y₃.regs beta = radix w := by
    rw [o₃ beta (by decide) (by decide) (by decide), y₂beta]
  have y₃half : y₃.regs half = w / 2 := by rw [o₃ half (by decide) (by decide) (by decide), y₂half]
  -- the squared norm of `o_{F'}`
  wram_exec [hres₃', hF₃, y₃pg2, y₃ro2, y₃beta, y₃half]
  refine WP.name fun x₄ hx₄ => ?_
  obtain ⟨em₄, k₄, x₄q1, x₄fr⟩ : x₄.mem = y₃.mem ∧
      (∀ q : Fin 187, 169 ≤ q.val → q ≠ q1 → q ≠ frontier → x₄.regs q = y₃.regs q) ∧
      x₄.regs q1 = F₂ ∧ x₄.regs frontier = F₃ := by
    subst hx₄
    refine ⟨rfl, fun q hq h₁ h₂ => ?_, by wram_simp, by wram_simp⟩
    have n₁ : q ≠ fPg := RatVec.fin_ne_of_lt hq (by decide)
    have n₂ : q ≠ fPx := RatVec.fin_ne_of_lt hq (by decide)
    have n₃ : q ≠ fPy := RatVec.fin_ne_of_lt hq (by decide)
    have n₄ : q ≠ fBeta := RatVec.fin_ne_of_lt hq (by decide)
    have n₅ : q ≠ fHalf := RatVec.fin_ne_of_lt hq (by decide)
    have n₆ : q ≠ fFrontier := RatVec.fin_ne_of_lt hq (by decide)
    wram_simp
  have m₂₃ : ∀ a < F₁, y₃.mem a = y₁.mem a := fun a ha => by rw [m₃ a (by omega), m₂ a ha]
  have m₁₃ : ∀ a < f, y₃.mem a = x.mem a := fun a ha => by rw [m₂₃ a (by omega), m₁ a ha]
  wram_call (Form.exec hw (x₄.comap (natBank (k := 113) (n := 187) (by norm_num)))
      (G := G') (u := centerF G' F') (v := centerF G' F') (f := F₃) (β := cβ n' k β)
      (ℓ := cℓ n' k β ℓ)
      (by show x₄.regs fBeta = radix w; subst hx₄; wram_simp [y₃beta])
      (by show x₄.regs fHalf = w / 2; subst hx₄; wram_simp [y₃half])
      (by show x₄.regs fFrontier = F₃; subst hx₄; wram_simp [hF₃])
      (by
        show MatAt w x₄.mem (x₄.regs fPg) G' F₃
        rw [em₄]; subst hx₄; wram_simp [y₃pg2]
        exact RatVec.matAt_mono (hpg2.mono_mem fun a ha => m₁₃ a ha) (by omega))
      (by
        show VecAt w x₄.mem (x₄.regs fPx) (centerF G' F') F₃
        rw [em₄]; subst hx₄; wram_simp [y₃ro2]
        exact VecAt.mono (hV₂'.mono_mem fun a ha => m₃ a ha) (by omega))
      (by
        show VecAt w x₄.mem (x₄.regs fPy) (centerF G' F') F₃
        rw [em₄]; subst hx₄; wram_simp [y₃ro2]
        exact VecAt.mono (hV₂'.mono_mem fun a ha => m₃ a ha) (by omega))
      (fun i j => (hG'b i j).trans hβ₂) (fun i j => (hG'd i j).trans hℓ₂)
      (fun i => (hcF' i).1) (fun i => (hcF' i).2) (fun i => (hcF' i).1) (fun i => (hcF' i).2)
      (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₄ ⟨⟨hres₄, hQ₄, -, -, hfr₄, hmem₄, -, -, -, -, -⟩, hout₄⟩
  clear hx₄
  have hres₄' : y₄.regs fRes = F₃ := hres₄
  obtain ⟨F₄, hF₄⟩ : ∃ v, y₄.regs fFrontier = v := ⟨_, rfl⟩
  have hfr₄' : F₄ ≤ F₃ + Form.alloc n' (cβ n' k β) (cℓ n' k β ℓ) := hF₄ ▸ hfr₄
  have hQ₄' : RatAt w y₄.mem F₃ (form G' (centerF G' F') (centerF G' F')) F₄ := hF₄ ▸ hQ₄
  have hfF₄ : F₃ ≤ F₄ := by have := hQ₄'.1; omega
  have o₄ : ∀ q : Fin 187, 169 ≤ q.val → q ≠ q1 → q ≠ frontier → y₄.regs q = y₃.regs q :=
    fun q hq h₁ h₂ => by rw [hout₄ q (natBank_ne _ (by omega)), k₄ q hq h₁ h₂]
  have y₄q1 : y₄.regs q1 = F₂ := by rw [hout₄ q1 (natBank_ne _ (by decide)), x₄q1]
  have m₄ : ∀ a < F₃, y₄.mem a = y₃.mem a := fun a ha => by rw [hmem₄ a ha, em₄]
  -- the comparison
  wram_exec [hres₄', hF₄, y₄q1]
  refine WP.name fun x₅ hx₅ => ?_
  obtain ⟨em₅, k₅, x₅a, x₅b, x₅q2, x₅fr⟩ : x₅.mem = y₄.mem ∧
      (∀ q : Fin 187, 169 ≤ q.val → q ≠ q2 → q ≠ frontier → x₅.regs q = y₄.regs q) ∧
      x₅.regs ePa = F₂ ∧ x₅.regs ePb = F₃ ∧ x₅.regs q2 = F₃ ∧ x₅.regs frontier = F₄ := by
    subst hx₅
    refine ⟨rfl, fun q hq h₁ h₂ => ?_, by wram_simp [y₄q1], by wram_simp, by wram_simp,
      by wram_simp⟩
    have n₁ : q ≠ ePa := RatVec.fin_ne_of_lt hq (by decide)
    have n₂ : q ≠ ePb := RatVec.fin_ne_of_lt hq (by decide)
    wram_simp
  have hQ₃'' : RatAt w x₅.mem F₂ (form G (centerF G F) (centerF G F)) F₄ := by
    rw [em₅]; exact (hQ₃'.mono_mem fun a ha => m₄ a (by omega)).mono (by omega)
  have hQ₄'' : RatAt w x₅.mem F₃ (form G' (centerF G' F') (centerF G' F')) F₄ := by
    rw [em₅]; exact hQ₄'
  wram_call (RatEqW.exec hw (x₅.comap (natBank (k := 24) (n := 187) (by norm_num)))
      (q₁ := form G (centerF G F) (centerF G F)) (q₂ := form G' (centerF G' F') (centerF G' F'))
      (f := F₄)
      (by show RatAt w x₅.mem (x₅.regs ePa) _ F₄; rw [x₅a]; exact hQ₃'')
      (by show RatAt w x₅.mem (x₅.regs ePb) _ F₄; rw [x₅b]; exact hQ₄'')
      (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₅ ⟨⟨hfl₅, hmem₅, -, -⟩, hout₅⟩
  clear hx₅
  have o₅ : ∀ q : Fin 187, 169 ≤ q.val → y₅.regs q = x₅.regs q :=
    fun q hq => hout₅ q (natBank_ne _ (by omega))
  have hfl₅' : y₅.regs eFlag = if form G (centerF G F) (centerF G F) =
      form G' (centerF G' F') (centerF G' F') then 1 else 0 := hfl₅
  -- registers after the comparison
  have r₅ : ∀ q : Fin 187, 169 ≤ q.val → q ≠ ro → q ≠ frontier → q ≠ ro2 → q ≠ q1 → q ≠ q2 →
      y₅.regs q = x.regs q := fun q hq h₁ h₂ h₃ h₄ h₅ => by
    rw [o₅ q hq, k₅ q hq h₅ h₂, o₄ q hq h₄ h₂, o₃ q hq h₃ h₂, o₂ q hq h₁ h₂]
  have y₅one : y₅.regs one = 1 := by
    rw [r₅ one (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hone]
  have y₅zero : y₅.regs zero = 0 := by
    rw [r₅ zero (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hzero]
  have y₅fr : y₅.regs frontier = F₄ := by rw [o₅ frontier (by decide), x₅fr]
  have y₅ro : y₅.regs ro = f := by
    rw [o₅ ro (by decide), k₅ ro (by decide) (by decide) (by decide), o₄ ro (by decide)
      (by decide) (by decide), o₃ ro (by decide) (by decide) (by decide), y₂ro]
  have y₅ro2 : y₅.regs ro2 = F₁ := by
    rw [o₅ ro2 (by decide), k₅ ro2 (by decide) (by decide) (by decide), o₄ ro2 (by decide)
      (by decide) (by decide), y₃ro2]
  have m₅ : ∀ a < F₄, y₅.mem a = y₄.mem a := fun a _ => by rw [hmem₅, em₅]
  have m₁₅ : ∀ a < f, y₅.mem a = x.mem a := fun a ha => by
    rw [m₅ a (by omega), m₄ a (by omega), m₁₃ a ha]
  by_cases hq : form G (centerF G F) (centerF G F) = form G' (centerF G' F') (centerF G' F')
  · have hfl1 : y₅.regs eFlag = 1 := by rw [hfl₅', ite_eq_left hq]
    wram_exec [hfl1, y₅one]
    wram_call (tail_exec hw y₅ (F := F) (F' := F') (o := centerF G F) (o' := centerF G' F')
        (f := F₄) (β₁ := cβ n k β) (ℓ₁ := cℓ n k β ℓ) (β₂ := cβ n' k β) (ℓ₂ := cℓ n' k β ℓ)
        (by rw [r₅ beta (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide), hbeta])
        (by rw [r₅ half (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide), hhalf]) y₅fr y₅one
        (by
          rw [r₅ pf (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hPF]
          exact (hpf.mono_mem fun a ha => m₁₅ a ha).mono_cosets (by omega))
        (by
          rw [r₅ pf2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            hPF2]
          exact (hpf2.mono_mem fun a ha => m₁₅ a ha).mono_cosets (by omega))
        (by
          rw [y₅ro]
          exact VecAt.mono (hV₁'.mono_mem fun a ha => by
            rw [m₅ a (by omega), m₄ a (by omega), m₂₃ a ha]) (by omega))
        (by
          rw [y₅ro2]
          exact VecAt.mono (hV₂'.mono_mem fun a ha => by
            rw [m₅ a (by omega), m₄ a (by omega), m₃ a ha]) (by omega))
        (fun v hv i => (hFb v hv i).trans hβ₁) (fun v hv i => (hFd v hv i).trans hℓ₁)
        (fun i => (hcF i).1) (fun i => (hcF i).2)
        (fun v hv i => (hF'b v hv i).trans hβ₂) (fun v hv i => (hF'd v hv i).trans hℓ₂)
        (fun i => (hcF' i).1) (fun i => (hcF' i).2)
        (hfit.of_le (by rw [hk, hk']; omega)))
      with y₆ ⟨hfl₆, hrc₆, hrc2₆, hlo₆, hhi₆, hmem₆, hr₆⟩
    refine ⟨by rw [hT₁, hT₂, ← hT₃, ← hT₄]; omega, by rw [hfl₆, ite_eq_left hq], fun _ => ?_,
      by omega, by rw [hk, hk'] at hhi₆; omega, fun a ha => by rw [hmem₆ a (by omega), m₁₅ a ha],
      fun q hq₁ hq₂ => ?_⟩
    · have h6 : ∀ a < F₄, y₆.mem a = y₅.mem a := hmem₆
      refine ⟨?_, ?_, hrc₆, hrc2₆⟩
      · rw [hr₆ ro (by decide) (by decide) (by decide) (by decide) (by decide), y₅ro]
        exact VecAt.mono (hV₁'.mono_mem fun a ha => by
          rw [h6 a (by omega), m₅ a (by omega), m₄ a (by omega), m₂₃ a ha]) (by omega)
      · rw [hr₆ ro2 (by decide) (by decide) (by decide) (by decide) (by decide), y₅ro2]
        exact VecAt.mono (hV₂'.mono_mem fun a ha => by
          rw [h6 a (by omega), m₅ a (by omega), m₄ a (by omega), m₃ a ha]) (by omega)
    · have hne₁ : q ≠ rc := fun h => by subst h; simp at hq₂
      have hne₂ : q ≠ rc2 := fun h => by subst h; simp at hq₂
      have hne₃ : q ≠ frontier := fun h => by subst h; simp at hq₂
      have hne₄ : q ≠ flag := fun h => by subst h; simp at hq₂
      have hne₅ : q ≠ ro := fun h => by subst h; simp at hq₂
      have hne₆ : q ≠ ro2 := fun h => by subst h; simp at hq₂
      have hne₇ : q ≠ q1 := fun h => by subst h; simp at hq₂
      have hne₈ : q ≠ q2 := fun h => by subst h; simp at hq₂
      rw [hr₆ q hq₁ hne₁ hne₂ hne₃ hne₄, r₅ q hq₁ hne₅ hne₃ hne₆ hne₇ hne₈]
  · have hfl0 : y₅.regs eFlag = 0 := by rw [hfl₅', ite_eq_right hq]
    wram_exec [hfl0, y₅one, y₅zero]
    refine ⟨by wram_simp; rw [ite_eq_right hq], fun h => absurd h hq,
      by wram_simp [y₅fr]; omega, by wram_simp [y₅fr]; omega, fun a ha => by
        wram_simp; exact m₁₅ a ha, fun q hq₁ hq₂ => ?_⟩
    have hne₃ : q ≠ frontier := fun h => by subst h; simp at hq₂
    have hne₄ : q ≠ flag := fun h => by subst h; simp at hq₂
    have hne₅ : q ≠ ro := fun h => by subst h; simp at hq₂
    have hne₆ : q ≠ ro2 := fun h => by subst h; simp at hq₂
    have hne₇ : q ≠ q1 := fun h => by subst h; simp at hq₂
    have hne₈ : q ≠ q2 := fun h => by subst h; simp at hq₂
    wram_simp
    rw [r₅ q hq₁ hne₅ hne₃ hne₆ hne₇ hne₈]

/-- **The part of `R_D` before the recursive call.** For Gram matrices `G` at `pg`, `G'` at `pg2`
(`MatAt`) and configurations `F` at `pf`, `F'` at `pf2` (`VecListAt`) below the frontier `f`,
entries of at most `β` bits and `ℓ` digits, the radix in `beta`, `w / 2` in `half`, and
`f + alloc n n' |F| β ℓ` fitting a word, the program sets `flag` to `1` exactly when the tests of
`R_D` pass (`rDTest`: equal sizes and equal squared center norms), and then leaves in `ro`, `ro2`
the centers `centerF G F`, `centerF G' F'` (`VecAt`) and in `rc`, `rc2` the centered
configurations `centeredF G F`, `centeredF G' F'` (`VecListAt`), the arguments of the recursive
call. Memory below `f` and the input registers are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 187) {n n' : ℕ} {G : Matrix (Fin n) (Fin n) ℚ}
    {G' : Matrix (Fin n') (Fin n') ℚ} {F : List (Vec n)} {F' : List (Vec n')} {f β ℓ : ℕ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hpg : MatAt w x.mem (x.regs pg) G f) (hpg2 : MatAt w x.mem (x.regs pg2) G' f)
    (hpf : VecListAt w x.mem (x.regs pf) F.get f) (hpf2 : VecListAt w x.mem (x.regs pf2) F'.get f)
    (hGb : ∀ i j, ratBits (G i j) ≤ β) (hGd : ∀ i j, ratDigits w (G i j) ≤ ℓ)
    (hG'b : ∀ i j, ratBits (G' i j) ≤ β) (hG'd : ∀ i j, ratDigits w (G' i j) ≤ ℓ)
    (hFb : ∀ v ∈ F, ∀ i, ratBits (v i) ≤ β) (hFd : ∀ v ∈ F, ∀ i, ratDigits w (v i) ≤ ℓ)
    (hF'b : ∀ v ∈ F', ∀ i, ratBits (v i) ≤ β) (hF'd : ∀ v ∈ F', ∀ i, ratDigits w (v i) ≤ ℓ)
    (hfit : Fits w (f + alloc n n' F.length β ℓ)) :
    ∃ y, ExecWithin w program x y (time n n' F.length β ℓ) ∧
      y.regs flag = (if rDTest G G' F F' then 1 else 0) ∧
      (rDTest G G' F F' = true →
        VecAt w y.mem (y.regs ro) (centerF G F) (y.regs frontier) ∧
        VecAt w y.mem (y.regs ro2) (centerF G' F') (y.regs frontier) ∧
        VecListAt w y.mem (y.regs rc) (centeredF G F).get (y.regs frontier) ∧
        VecListAt w y.mem (y.regs rc2) (centeredF G' F').get (y.regs frontier)) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc n n' F.length β ℓ ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      y.regs pg = x.regs pg ∧ y.regs pg2 = x.regs pg2 ∧ y.regs pf = x.regs pf ∧
      y.regs pf2 = x.regs pf2 ∧ y.regs beta = radix w ∧ y.regs half = w / 2 := by
  obtain ⟨PF, hPF⟩ : ∃ v, x.regs pf = v := ⟨_, rfl⟩
  obtain ⟨PF2, hPF2⟩ : ∃ v, x.regs pf2 = v := ⟨_, rfl⟩
  have hFl : x.mem PF = F.length := by rw [← hPF]; exact hpf.2.1
  have hF'l : x.mem PF2 = F'.length := by rw [← hPF2]; exact hpf2.2.1
  have h1 : Fits w 1 := fits_one (by omega)
  unfold program
  by_cases hlen : F.length = F'.length
  · wram_exec [hPF, hPF2, hFl, hF'l, hlen]
    refine WP.name fun x₁ hx₁ => ?_
    obtain ⟨em₁, k₁, x₁one, x₁zero⟩ : x₁.mem = x.mem ∧
        (∀ q : Fin 187, q ≠ one → q ≠ zero → q ≠ a → q ≠ b → x₁.regs q = x.regs q) ∧
        x₁.regs one = 1 ∧ x₁.regs zero = 0 := by
      subst hx₁
      exact ⟨rfl, fun q h₁ h₂ h₃ h₄ => by wram_simp, by wram_simp, by wram_simp⟩
    clear hx₁
    have kk : ∀ q : Fin 187, 169 ≤ q.val → q.val ≤ 180 → x₁.regs q = x.regs q :=
      fun q h₁ h₂ => k₁ q (fun h => by subst h; simp at h₂) (fun h => by subst h; simp at h₂)
        (fun h => by subst h; simp at h₂) (fun h => by subst h; simp at h₂)
    rw [← em₁] at hpg hpg2 hpf hpf2
    rw [← kk pg (by decide) (by decide)] at hpg
    rw [← kk pg2 (by decide) (by decide)] at hpg2
    rw [← kk pf (by decide) (by decide)] at hpf
    rw [← kk pf2 (by decide) (by decide)] at hpf2
    wram_call (main_exec hw x₁ (by rw [kk beta (by decide) (by decide), hbeta])
        (by rw [kk half (by decide) (by decide), hhalf])
        (by rw [kk frontier (by decide) (by decide), hf]) x₁one x₁zero hpg hpg2 hpf hpf2 hlen
        hGb hGd hG'b hG'd hFb hFd hF'b hF'd hfit)
      with y ⟨hfl, hres, hlo, hhi, hmem, hregs⟩
    have htest : rDTest G G' F F' = decide (form G (centerF G F) (centerF G F) =
        form G' (centerF G' F') (centerF G' F')) := by
      simp [rDTest, hlen]
    refine ⟨by unfold time; omega, ?_, fun h => hres (by rw [htest] at h; exact of_decide_eq_true h),
      hlo, hhi, fun c hc => by rw [hmem c hc, em₁], ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hfl, htest]
      by_cases hq : form G (centerF G F) (centerF G F) = form G' (centerF G' F') (centerF G' F')
      · simp [hq]
      · simp [hq]
    · rw [hregs pg (by decide) (by decide), kk pg (by decide) (by decide)]
    · rw [hregs pg2 (by decide) (by decide), kk pg2 (by decide) (by decide)]
    · rw [hregs pf (by decide) (by decide), kk pf (by decide) (by decide)]
    · rw [hregs pf2 (by decide) (by decide), kk pf2 (by decide) (by decide)]
    · rw [hregs beta (by decide) (by decide), kk beta (by decide) (by decide), hbeta]
    · rw [hregs half (by decide) (by decide), kk half (by decide) (by decide), hhalf]
  · wram_exec [hPF, hPF2, hFl, hF'l, hlen]
    have htest : rDTest G G' F F' = false := by simp [rDTest, hlen]
    refine ⟨by unfold time; omega, by wram_simp [htest]; simp,
      fun h => by rw [htest] at h; exact absurd h (by simp),
      by wram_simp [hf]; omega, by wram_simp [hf]; omega, fun c _ => by wram_simp, by wram_simp,
      by wram_simp, by wram_simp, by wram_simp, by wram_simp [hbeta], by wram_simp [hhalf]⟩

/-- **The part of `R_D` before the recursive call, on renamed registers.** -/
theorem exec_rename {r w : ℕ} (g : Fin 187 → Fin r) (hg : g.Injective) (hw : 2 ≤ w)
    (x : Data r) {n n' : ℕ} {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ}
    {F : List (Vec n)} {F' : List (Vec n')} {f β ℓ : ℕ}
    (hbeta : x.regs (g beta) = radix w) (hhalf : x.regs (g half) = w / 2)
    (hf : x.regs (g frontier) = f)
    (hpg : MatAt w x.mem (x.regs (g pg)) G f) (hpg2 : MatAt w x.mem (x.regs (g pg2)) G' f)
    (hpf : VecListAt w x.mem (x.regs (g pf)) F.get f)
    (hpf2 : VecListAt w x.mem (x.regs (g pf2)) F'.get f)
    (hGb : ∀ i j, ratBits (G i j) ≤ β) (hGd : ∀ i j, ratDigits w (G i j) ≤ ℓ)
    (hG'b : ∀ i j, ratBits (G' i j) ≤ β) (hG'd : ∀ i j, ratDigits w (G' i j) ≤ ℓ)
    (hFb : ∀ v ∈ F, ∀ i, ratBits (v i) ≤ β) (hFd : ∀ v ∈ F, ∀ i, ratDigits w (v i) ≤ ℓ)
    (hF'b : ∀ v ∈ F', ∀ i, ratBits (v i) ≤ β) (hF'd : ∀ v ∈ F', ∀ i, ratDigits w (v i) ≤ ℓ)
    (hfit : Fits w (f + alloc n n' F.length β ℓ)) :
    ∃ y, ExecWithin w (program.rename g) x y (time n n' F.length β ℓ) ∧
      y.regs (g flag) = (if rDTest G G' F F' then 1 else 0) ∧
      (rDTest G G' F F' = true →
        VecAt w y.mem (y.regs (g ro)) (centerF G F) (y.regs (g frontier)) ∧
        VecAt w y.mem (y.regs (g ro2)) (centerF G' F') (y.regs (g frontier)) ∧
        VecListAt w y.mem (y.regs (g rc)) (centeredF G F).get (y.regs (g frontier)) ∧
        VecListAt w y.mem (y.regs (g rc2)) (centeredF G' F').get (y.regs (g frontier))) ∧
      f ≤ y.regs (g frontier) ∧ y.regs (g frontier) ≤ f + alloc n n' F.length β ℓ ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      y.regs (g pg) = x.regs (g pg) ∧ y.regs (g pg2) = x.regs (g pg2) ∧
      y.regs (g pf) = x.regs (g pf) ∧ y.regs (g pf2) = x.regs (g pf2) ∧
      y.regs (g beta) = radix w ∧ y.regs (g half) = w / 2 ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hbeta hhalf hf hpg hpg2 hpf hpf2 hGb hGd hG'b
      hG'd hFb hFd hF'b hF'd hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, hframe⟩

end RDPreW

/-! ### Level F: coordinates in the points -/

section CoeffsF

open Algorithm

variable {n : ℕ}

/-- `pointCoeffs` is the coordinate function `coordsF` of Lemma 7's computation (both read the
solution of the same system, with `0` as default). -/
theorem pointCoeffs_eq_coordsF (X : List (Vec n)) (y : Vec n) :
    pointCoeffs X y = coordsF X y := by
  funext k
  unfold pointCoeffs coordsIn coordsF
  show ((ratSolve ⟨colTable X, List.ofFn y⟩).solution.map
      fun x (k : Fin X.length) => x.getD k 0).getD 0 k =
    ((ratSolve ⟨colTable X, List.ofFn y⟩).solution.getD []).getD k 0
  rcases (ratSolve ⟨colTable X, List.ofFn y⟩).solution with _ | x
  · simp
  · simp

end CoeffsF

/-! ### The coordinates of a list of vectors in the points -/

namespace CoeffsW

open Algorithm DichotomyW

/-- Bank register `ColTableW.pv`. -/
abbrev tPv : Fin 152 := 0
/-- Bank register `ColTableW.frontier`. -/
abbrev tFrontier : Fin 152 := 1
/-- Bank register `ColTableW.res`. -/
abbrev tRes : Fin 152 := 2
/-- Bank register `ChainToArray.hd`. -/
abbrev hHd : Fin 152 := 0
/-- Bank register `ChainToArray.cnt`. -/
abbrev hCnt : Fin 152 := 1
/-- Bank register `ChainToArray.frontier`. -/
abbrev hFrontier : Fin 152 := 2
/-- Bank register `Coord.ct`. -/
abbrev kCt : Fin 152 := 124
/-- Bank register `Coord.bb`. -/
abbrev kBb : Fin 152 := 125
/-- Bank register `Coord.cnt`. -/
abbrev kCnt : Fin 152 := 126
/-- Bank register `Coord.dd`. -/
abbrev kDd : Fin 152 := 127
/-- Bank register `Coord.beta`. -/
abbrev kBeta : Fin 152 := 128
/-- Bank register `Coord.half`. -/
abbrev kHalf : Fin 152 := 129
/-- Bank register `Coord.frontier`. -/
abbrev kFrontier : Fin 152 := 130
/-- Bank register `Coord.head`. -/
abbrev kHead : Fin 152 := 131
/-- The points `X` (`VecListAt`; preserved). -/
abbrev px : Fin 152 := 140
/-- The vectors `s` (`VecListAt`; preserved). -/
abbrev ps : Fin 152 := 141
/-- The radix (preserved). -/
abbrev beta : Fin 152 := 142
/-- The half width `w / 2` (preserved). -/
abbrev half : Fin 152 := 143
/-- The frontier. -/
abbrev frontier : Fin 152 := 144
/-- The result: the list of coordinate vectors (`VecListAt`). -/
abbrev res : Fin 152 := 145
/-- Scratch. -/
abbrev t : Fin 152 := 146
/-- Constant one. -/
abbrev one : Fin 152 := 147
/-- Constant two. -/
abbrev two : Fin 152 := 148
/-- The column table of `X`. -/
abbrev ct : Fin 152 := 149
/-- The number of vectors `s`. -/
abbrev dd : Fin 152 := 150
/-- The number of points. -/
abbrev aa : Fin 152 := 151

/-- **The coordinates `pointCoeffs X (s i)`** of a list of vectors `s` in the points `X`: the
column table of `X` (`ColTableW`), the coordinate vectors as a chain (`Coord`), and the list of
them (header, then `ChainToArray`). -/
def program : Code .standard 152 := ram[
  one ← #1; two ← #2; tPv ← px; tFrontier ← frontier;
  ⟪ColTableW.program.rename (natBank (by norm_num))⟫; ct ← tRes; frontier ← tFrontier;
  dd ← *ps; aa ← *px; kCt ← ct; kBb ← ps; kCnt ← dd; kDd ← aa; kBeta ← beta; kHalf ← half;
  kFrontier ← frontier;
  ⟪Coord.program.rename (natBank (by norm_num))⟫; frontier ← kFrontier; hHd ← kHead;
  res ← frontier; *res ← dd; t ← res + one; *t ← aa; frontier ← res + two;
  hCnt ← dd; hFrontier ← frontier;
  ⟪ChainToArray.program.rename (natBank (by norm_num))⟫; frontier ← hFrontier ]

/-- The instruction bound, for `d` vectors of length `n` and `A` points with entries of at most
`β` bits. -/
def time (n A β d : ℕ) : ℕ :=
  ColTableW.time n A + Coord.time n A β d + ChainToArray.time d + 30

/-- The cells allocated. -/
def alloc (n A β d : ℕ) : ℕ := ColTableW.alloc n A + Coord.alloc n A β d + d + 4

set_option maxHeartbeats 2000000 in
/-- **The coordinates `pointCoeffs X (s i)` on the word RAM.** For points `X` at `px` and vectors
`B` at `ps` (`VecListAt`) below the frontier `f`, with entries of at most `β` bits, the radix in
`beta`, `w / 2` in `half`, and `f + alloc n |X| β |B|` fitting a word, the program leaves in `res`
the list of the coordinate vectors `pointCoeffs X (B i)` (`VecListAt`), within
`time n |X| β |B|` instructions. Memory below `f` and the input registers are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 152) {n : ℕ} {X B : List (Vec n)} {f β : ℕ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hpx : VecListAt w x.mem (x.regs px) X.get f) (hps : VecListAt w x.mem (x.regs ps) B.get f)
    (hXb : ∀ v ∈ X, ∀ j, ratBits (v j) ≤ β) (hBb : ∀ v ∈ B, ∀ j, ratBits (v j) ≤ β)
    (hfit : Fits w (f + alloc n X.length β B.length)) :
    ∃ y, ExecWithin w program x y (time n X.length β B.length) ∧
      VecListAt w y.mem (y.regs res) (fun i => pointCoeffs X (B.get i)) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc n X.length β B.length ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs px = x.regs px ∧ y.regs ps = x.regs ps ∧
      y.regs beta = radix w ∧ y.regs half = w / 2 := by
  obtain ⟨PX, hPX⟩ : ∃ v, x.regs px = v := ⟨_, rfl⟩
  obtain ⟨PS, hPS⟩ : ∃ v, x.regs ps = v := ⟨_, rfl⟩
  rw [hPX] at hpx ⊢; rw [hPS] at hps ⊢
  have hXl : x.mem PX = X.length := hpx.2.1
  have hXn : x.mem (PX + 1) = n := hpx.2.2.1
  have hBl : x.mem PS = B.length := hps.2.1
  have hPXf : PX < f := by have := hpx.1; omega
  have hPSf : PS < f := by have := hps.1; omega
  have hal : alloc n X.length β B.length = ColTableW.alloc n X.length +
      Coord.alloc n X.length β B.length + B.length + 4 := rfl
  rw [hal] at hfit ⊢
  have h1 : Fits w 1 := fits_one (by omega)
  have h2 : Fits w 2 := (fits_self w).of_le hw
  unfold program
  wram_exec [hf, hPX]
  refine WP.name fun x₁ hx₁ => ?_
  obtain ⟨em₁, k₁, x₁pv, x₁fr, x₁one, x₁two⟩ : x₁.mem = x.mem ∧
      (∀ q : Fin 152, 140 ≤ q.val → q ≠ one → q ≠ two → x₁.regs q = x.regs q) ∧
      x₁.regs tPv = PX ∧ x₁.regs tFrontier = f ∧ x₁.regs one = 1 ∧ x₁.regs two = 2 := by
    subst hx₁
    exact ⟨rfl, fun q hq h₁ h₂ => by
      have n₁ : q ≠ tPv := RatVec.fin_ne_of_lt hq (by decide)
      have n₂ : q ≠ tFrontier := RatVec.fin_ne_of_lt hq (by decide)
      wram_simp, by wram_simp [hPX], by wram_simp [hf], by wram_simp, by wram_simp⟩
  clear hx₁
  wram_call (ColTableW.exec (x₁.comap (natBank (k := 16) (n := 152) (by norm_num)))
      (B := X.get) (f := f) (by show x₁.regs tFrontier = f; exact x₁fr)
      (by show VecListAt w x₁.mem (x₁.regs tPv) X.get f; rw [em₁, x₁pv]; exact hpx)
      (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₁ ⟨⟨hres₁, hT₁, hfr₁, hmem₁, -⟩, hout₁⟩
  have hres₁' : y₁.regs tRes = f := hres₁
  have hfr₁' : y₁.regs tFrontier = f + ColTableW.alloc n X.length := hfr₁
  have hT₁' : RatTableAt w y₁.mem f (colTable X) (f + ColTableW.alloc n X.length) :=
    hfr₁ ▸ hT₁
  have o₁ : ∀ q : Fin 152, 140 ≤ q.val → y₁.regs q = x₁.regs q := fun q hq =>
    hout₁ q (natBank_ne _ (by omega))
  have m₁ : ∀ a < f, y₁.mem a = x.mem a := fun a ha => by rw [hmem₁ a ha, em₁]
  have y₁ps : y₁.regs ps = PS := by
    rw [o₁ ps (by decide), k₁ ps (by decide) (by decide) (by decide), hPS]
  have y₁px : y₁.regs px = PX := by
    rw [o₁ px (by decide), k₁ px (by decide) (by decide) (by decide), hPX]
  have y₁beta : y₁.regs beta = radix w := by
    rw [o₁ beta (by decide), k₁ beta (by decide) (by decide) (by decide), hbeta]
  have y₁half : y₁.regs half = w / 2 := by
    rw [o₁ half (by decide), k₁ half (by decide) (by decide) (by decide), hhalf]
  have hm₁PS : y₁.mem PS = B.length := by rw [m₁ PS hPSf, hBl]
  have hm₁PX : y₁.mem PX = X.length := by rw [m₁ PX hPXf, hXl]
  wram_exec [hres₁', hfr₁', y₁ps, y₁px, hm₁PS, hm₁PX, y₁beta, y₁half]
  refine WP.name fun x₂ hx₂ => ?_
  obtain ⟨em₂, k₂, x₂ct, x₂bb, x₂cnt, x₂dd, x₂beta, x₂half, x₂fr, x₂ddv, x₂aa⟩ : x₂.mem = y₁.mem ∧
      (∀ q : Fin 152, 140 ≤ q.val → q ≠ ct → q ≠ frontier → q ≠ dd → q ≠ aa →
        x₂.regs q = y₁.regs q) ∧
      x₂.regs kCt = f ∧ x₂.regs kBb = PS ∧ x₂.regs kCnt = B.length ∧ x₂.regs kDd = X.length ∧
      x₂.regs kBeta = radix w ∧ x₂.regs kHalf = w / 2 ∧
      x₂.regs kFrontier = f + ColTableW.alloc n X.length ∧ x₂.regs dd = B.length ∧
      x₂.regs aa = X.length := by
    subst hx₂
    exact ⟨rfl, fun q hq h₁ h₂ h₃ h₄ => by
      have n₁ : q ≠ kCt := RatVec.fin_ne_of_lt hq (by decide)
      have n₂ : q ≠ kBb := RatVec.fin_ne_of_lt hq (by decide)
      have n₃ : q ≠ kCnt := RatVec.fin_ne_of_lt hq (by decide)
      have n₄ : q ≠ kDd := RatVec.fin_ne_of_lt hq (by decide)
      have n₅ : q ≠ kBeta := RatVec.fin_ne_of_lt hq (by decide)
      have n₆ : q ≠ kHalf := RatVec.fin_ne_of_lt hq (by decide)
      have n₇ : q ≠ kFrontier := RatVec.fin_ne_of_lt hq (by decide)
      wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp,
      by wram_simp, by wram_simp, by wram_simp, by wram_simp⟩
  clear hx₂
  obtain ⟨y₂, hrun₂, ⟨hlo₂, hhi₂, ⟨v, hch₂, hvec₂⟩, hmem₂, -⟩, hout₂⟩ :=
    ExecWithin.rename_post (natBank_injective (k := 140) (n := 152) (by norm_num))
      (Coord.exec hw (x₂.comap (natBank (k := 140) (n := 152) (by norm_num))) (BV := X) (B := B)
        (β := β) (f := f + ColTableW.alloc n X.length)
        (by show RatTableAt w x₂.mem (x₂.regs kCt) (colTable X) _; rw [em₂, x₂ct]; exact hT₁')
        (by
          show VecListAt w x₂.mem (x₂.regs kBb) B.get _
          rw [em₂, x₂bb]
          exact (hps.mono_mem fun a ha => m₁ a ha).mono_cosets (by omega))
        hXb hBb (by show x₂.regs kCnt = B.length; exact x₂cnt)
        (by show x₂.regs kDd = X.length; exact x₂dd)
        (by show x₂.regs kBeta = radix w; exact x₂beta)
        (by show x₂.regs kHalf = w / 2; exact x₂half)
        (by show x₂.regs kFrontier = _; exact x₂fr) (hfit.of_le (by omega)))
  refine WP.of_execWithin hrun₂ ?_
  simp only [Data.comap_regs, Data.comap_mem] at hlo₂ hhi₂ hch₂ hvec₂ hmem₂
  obtain ⟨F₂, hF₂⟩ : ∃ v, y₂.regs kFrontier = v := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ v, y₂.regs kHead = v := ⟨_, rfl⟩
  have hF₂' : y₂.regs (natBank (k := 140) (n := 152) (by norm_num) Coord.frontier) = F₂ := hF₂
  have hH' : y₂.regs (natBank (k := 140) (n := 152) (by norm_num) Coord.head) = H := hH
  rw [hF₂'] at hlo₂ hhi₂ hch₂ hvec₂
  rw [hH'] at hch₂
  have o₂ : ∀ q : Fin 152, 140 ≤ q.val → y₂.regs q = x₂.regs q := fun q hq =>
    hout₂ q (natBank_ne _ (by omega))
  have m₂ : ∀ a < f + ColTableW.alloc n X.length, y₂.mem a = y₁.mem a := fun a ha => by
    rw [hmem₂ a ha, em₂]
  have y₂dd : y₂.regs dd = B.length := by rw [o₂ dd (by decide), x₂ddv]
  have y₂aa : y₂.regs aa = X.length := by rw [o₂ aa (by decide), x₂aa]
  have y₂one : y₂.regs one = 1 := by
    rw [o₂ one (by decide), k₂ one (by decide) (by decide) (by decide) (by decide) (by decide),
      o₁ one (by decide), x₁one]
  have y₂two : y₂.regs two = 2 := by
    rw [o₂ two (by decide), k₂ two (by decide) (by decide) (by decide) (by decide) (by decide),
      o₁ two (by decide), x₁two]
  have hfF2 : Fits w (F₂ + 2) := hfit.of_le (by omega)
  wram_exec [hF₂, hH, y₂dd, y₂aa, y₂one, y₂two]
  refine WP.name fun x₃ hx₃ => ?_
  obtain ⟨hm₃, k₃, x₃hd, x₃cnt, x₃fr, x₃res, x₃f⟩ : x₃.mem =
      Function.update (Function.update y₂.mem F₂ B.length) (F₂ + 1) X.length ∧
      (∀ q : Fin 152, 140 ≤ q.val → q ≠ frontier → q ≠ res → q ≠ t → x₃.regs q = y₂.regs q) ∧
      x₃.regs hHd = H ∧ x₃.regs hCnt = B.length ∧ x₃.regs hFrontier = F₂ + 2 ∧
      x₃.regs res = F₂ ∧ x₃.regs frontier = F₂ + 2 := by
    subst hx₃
    exact ⟨by wram_simp, fun q hq h₁ h₂ h₃ => by
      have n₁ : q ≠ hHd := RatVec.fin_ne_of_lt hq (by decide)
      have n₂ : q ≠ hCnt := RatVec.fin_ne_of_lt hq (by decide)
      have n₃ : q ≠ hFrontier := RatVec.fin_ne_of_lt hq (by decide)
      wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp⟩
  clear hx₃
  have hch₃ : ChainAt x₃.mem B.length H v (F₂ + 2) := by
    rw [hm₃]
    exact (hch₂.mono_mem fun a ha => (upd_lt (show a < F₂ + 1 by omega)).trans (upd_lt ha)).mono
      (by omega)
  wram_call (ChainToArray.exec_rename (natBank (k := 10) (n := 152) (by norm_num))
      (natBank_injective _) x₃ (v := v) (h := H) (N := B.length) (f := F₂ + 2) x₃hd x₃cnt x₃fr
      hch₃ (hfit.of_le (by omega)))
    with y₃ ⟨hres₃, hfr₃, hcells₃, hmem₃, hout₃⟩
  have o₃ : ∀ q : Fin 152, 140 ≤ q.val → y₃.regs q = x₃.regs q := fun q hq =>
    hout₃ q (fun j => natBank_ne _ (by omega) j)
  have hy₃F : ∀ a < F₂, y₃.mem a = y₂.mem a := fun a ha => by
    rw [hmem₃ a (by omega), hm₃, upd_lt (show a < F₂ + 1 by omega), upd_lt ha]
  have hrr : y₃.regs res = F₂ := by rw [o₃ res (by decide), x₃res]
  have hfr₃' : y₃.regs hFrontier = F₂ + 2 + B.length := hfr₃
  wram_exec [hfr₃']
  -- the result
  have hT : time n X.length β B.length = ColTableW.time n X.length +
      Coord.time n X.length β B.length + ChainToArray.time B.length + 30 := rfl
  refine ⟨by rw [hT]; omega, ?_, by wram_simp; omega, by wram_simp; omega, fun a ha => ?_, ?_, ?_,
    ?_, ?_⟩
  · wram_simp
    rw [hrr]
    refine ⟨by omega, ?_, ?_, fun j => ?_⟩
    · rw [hmem₃ F₂ (by omega), hm₃, Function.update_of_ne (by omega), Function.update_self]
    · rw [hmem₃ (F₂ + 1) (by omega), hm₃, Function.update_self]
    · have hj := j.2
      show VecAt w _ (y₃.mem (F₂ + 2 + (j : ℕ))) (pointCoeffs X (B.get j)) _
      rw [hcells₃ j hj, pointCoeffs_eq_coordsF]
      have hv := hvec₂ j hj
      rw [show B.get ⟨(j : ℕ), hj⟩ = B.get j from rfl] at hv
      refine VecAt.mono (hv.mono_mem fun a ha => ?_) (by omega)
      rw [hmem₃ a (by omega), hm₃, upd_lt (show a < F₂ + 1 by omega), upd_lt ha]
  · wram_simp
    rw [hmem₃ a (by omega), hm₃, upd_lt (show a < F₂ + 1 by omega), upd_lt (by omega),
      m₂ a (by omega), m₁ a ha]
  · wram_simp
    rw [o₃ px (by decide), k₃ px (by decide) (by decide) (by decide) (by decide), o₂ px (by decide),
      k₂ px (by decide) (by decide) (by decide) (by decide) (by decide), y₁px]
  · wram_simp
    rw [o₃ ps (by decide), k₃ ps (by decide) (by decide) (by decide) (by decide), o₂ ps (by decide),
      k₂ ps (by decide) (by decide) (by decide) (by decide) (by decide), y₁ps]
  · wram_simp
    rw [o₃ beta (by decide), k₃ beta (by decide) (by decide) (by decide) (by decide),
      o₂ beta (by decide), k₂ beta (by decide) (by decide) (by decide) (by decide) (by decide),
      y₁beta]
  · wram_simp
    rw [o₃ half (by decide), k₃ half (by decide) (by decide) (by decide) (by decide),
      o₂ half (by decide), k₂ half (by decide) (by decide) (by decide) (by decide) (by decide),
      y₁half]

/-- **The coordinates on renamed registers.** -/
theorem exec_rename {r w : ℕ} (g : Fin 152 → Fin r) (hg : g.Injective) (hw : 2 ≤ w) (x : Data r)
    {n : ℕ} {X B : List (Vec n)} {f β : ℕ}
    (hbeta : x.regs (g beta) = radix w) (hhalf : x.regs (g half) = w / 2)
    (hf : x.regs (g frontier) = f)
    (hpx : VecListAt w x.mem (x.regs (g px)) X.get f)
    (hps : VecListAt w x.mem (x.regs (g ps)) B.get f)
    (hXb : ∀ v ∈ X, ∀ j, ratBits (v j) ≤ β) (hBb : ∀ v ∈ B, ∀ j, ratBits (v j) ≤ β)
    (hfit : Fits w (f + alloc n X.length β B.length)) :
    ∃ y, ExecWithin w (program.rename g) x y (time n X.length β B.length) ∧
      VecListAt w y.mem (y.regs (g res)) (fun i => pointCoeffs X (B.get i))
        (y.regs (g frontier)) ∧
      f ≤ y.regs (g frontier) ∧ y.regs (g frontier) ≤ f + alloc n X.length β B.length ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs (g px) = x.regs (g px) ∧
      y.regs (g ps) = x.regs (g ps) ∧ y.regs (g beta) = radix w ∧ y.regs (g half) = w / 2 ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hbeta hhalf hf hpx hps hXb hBb hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, hframe⟩

end CoeffsW

/-! ### The images of a list of vectors under the map induced by a map of points -/

namespace PointImagesW

open Algorithm DichotomyW

/-- Bank register `LinComb.pv`. -/
abbrev lPv : Fin 124 := 90
/-- Bank register `LinComb.pc`. -/
abbrev lPc : Fin 124 := 91
/-- Bank register `LinComb.beta`. -/
abbrev lBeta : Fin 124 := 92
/-- Bank register `LinComb.half`. -/
abbrev lHalf : Fin 124 := 93
/-- Bank register `LinComb.frontier`. -/
abbrev lFrontier : Fin 124 := 94
/-- Bank register `LinComb.res`. -/
abbrev lRes : Fin 124 := 95
/-- Bank register `ChainToArray.hd`. -/
abbrev hHd : Fin 124 := 0
/-- Bank register `ChainToArray.cnt`. -/
abbrev hCnt : Fin 124 := 1
/-- Bank register `ChainToArray.frontier`. -/
abbrev hFrontier : Fin 124 := 2
/-- The coefficient vectors `cs` (`VecListAt`; preserved). -/
abbrev pcs : Fin 124 := 106
/-- The target points `Y` (`VecListAt`; preserved). -/
abbrev py : Fin 124 := 107
/-- The map of points `τ` (a word array of length `A`; preserved). -/
abbrev pt : Fin 124 := 108
/-- The radix (preserved). -/
abbrev beta : Fin 124 := 109
/-- The half width `w / 2` (preserved). -/
abbrev half : Fin 124 := 110
/-- The frontier. -/
abbrev frontier : Fin 124 := 111
/-- The result: the list of images (`VecListAt`). -/
abbrev res : Fin 124 := 112
/-- Constant one. -/
abbrev one : Fin 124 := 113
/-- Constant two. -/
abbrev two : Fin 124 := 114
/-- The number `d` of coefficient vectors. -/
abbrev dd : Fin 124 := 115
/-- The number `A` of source points. -/
abbrev aa : Fin 124 := 116
/-- The dimension `n'` of the target points. -/
abbrev nn2 : Fin 124 := 117
/-- The list `Y ∘ τ`. -/
abbrev YT : Fin 124 := 118
/-- Index of the permuted list. -/
abbrev j : Fin 124 := 119
/-- Scratch. -/
abbrev t : Fin 124 := 120
/-- The newest node of the chain of images. -/
abbrev head : Fin 124 := 121
/-- Scratch. -/
abbrev s : Fin 124 := 122
/-- Index of the coefficient vectors. -/
abbrev i : Fin 124 := 123

/-- One pointer of the list `Y ∘ τ`: the pointer to `Y[τ j]`. -/
def permBody : Code .standard 124 := ram[
  t ← pt + one; t ← t + j; t ← *t; t ← t + two; t ← t + py; t ← *t; s ← YT + two; s ← s + j;
  *s ← t; j ← j + one ]

/-- The pointers of the list `Y ∘ τ`. -/
def permLoop : Code .standard 124 := .loop (.lt j aa) permBody

/-- One image: the combination `Σⱼ cs i j • Y[τ j]` (`LinComb`), pushed onto the chain. -/
def imgBody : Code .standard 124 := ram[
  t ← pcs + two; t ← t + i; t ← *t;
  lPv ← YT; lPc ← t; lBeta ← beta; lHalf ← half; lFrontier ← frontier;
  ⟪LinComb.program.rename (natBank (by norm_num))⟫;
  t ← lRes; frontier ← lFrontier;
  s ← frontier; *s ← t; s ← s + one; *s ← head; head ← frontier; frontier ← s + one;
  i ← i + one ]

/-- All images. -/
def imgLoop : Code .standard 124 := .loop (.lt i dd) imgBody

/-- **The images `Σⱼ cs i j • Y[τ j]`** of the coefficient vectors `cs i` under the map of points
`τ`: the list `Y ∘ τ` (`permLoop`), the images as a chain (`imgLoop`), and the list of them
(header, then `ChainToArray`). For `cs i = pointCoeffs X (s i)` the image `i` is
`pointMap X Y τ (s i)`. -/
def program : Code .standard 124 := ram[
  one ← #1; two ← #2; dd ← *pcs; aa ← *pt; t ← py + one; nn2 ← *t;
  YT ← frontier; *YT ← aa; t ← YT + one; *t ← nn2; t ← YT + two; frontier ← t + aa; j ← #0;
  ⟪permLoop⟫;
  head ← #0; i ← #0;
  ⟪imgLoop⟫;
  res ← frontier; *res ← dd; t ← res + one; *t ← nn2; frontier ← res + two;
  hHd ← head; hCnt ← dd; hFrontier ← frontier;
  ⟪ChainToArray.program.rename (natBank (by norm_num))⟫; frontier ← hFrontier ]

/-- The instruction bound of one image. -/
def imgTime (n' A β ℓ : ℕ) : ℕ := LinComb.time n' A β ℓ + 17

/-- The instruction bound, for `d` coefficient vectors of length `A` and target points of
dimension `n'`, entries of at most `β` bits and `ℓ` digits. -/
def time (n' A d β ℓ : ℕ) : ℕ :=
  A * 12 + d * (imgTime n' A β ℓ + 2) + ChainToArray.time d + 30

/-- The cells allocated by one image. -/
def imgAlloc (n' A β ℓ : ℕ) : ℕ := LinComb.alloc n' A β ℓ + 2

/-- The cells allocated. -/
def alloc (n' A d β ℓ : ℕ) : ℕ := A + 2 + d * imgAlloc n' A β ℓ + d + 3

/-- **The list `Y ∘ τ`.** -/
theorem permLoop_exec {w : ℕ} (y₀ : Data 124) {A P PY YTv : ℕ} {τ : ℕ → ℕ}
    (hpt : y₀.regs pt = P) (hpy : y₀.regs py = PY) (hYT : y₀.regs YT = YTv)
    (haa : y₀.regs aa = A) (hj : y₀.regs j = 0) (hone : y₀.regs one = 1) (htwo : y₀.regs two = 2)
    (hτ : ∀ l < A, y₀.mem (P + 1 + l) = τ l)
    (hrd : ∀ l < A, P + 1 + l < YTv + 2 ∧ τ l + 2 + PY < YTv + 2)
    (hfit : Fits w (YTv + 2 + A)) :
    ∃ y, ExecWithin w permLoop y₀ y (A * 12 + 2) ∧
      (∀ q : Fin 124, q ≠ t → q ≠ s → q ≠ j → y.regs q = y₀.regs q) ∧
      (∀ l < A, y.mem (YTv + 2 + l) = y₀.mem (τ l + 2 + PY)) ∧
      (∀ a, ¬(YTv + 2 ≤ a ∧ a < YTv + 2 + A) → y.mem a = y₀.mem a) := by
  obtain ⟨y, hrun, hR, -, hpre, hout⟩ := prefix_loop (idx := j) (lim := aa) (N := A)
    (T := 10) (D := YTv + 2) (body := permBody)
    (fun y => ∀ q : Fin 124, q ≠ t → q ≠ s → q ≠ j → y.regs q = y₀.regs q)
    (fun l => y₀.mem (τ l + 2 + PY)) y₀.mem
    (fun y hy => by rw [hy aa (by decide) (by decide) (by decide), haa])
    (fun y hy hlt hm => by
      obtain ⟨l, hl⟩ : ∃ l, y.regs j = l := ⟨_, rfl⟩
      rw [hl] at hlt hm ⊢
      have r_pt : y.regs pt = P := by rw [hy pt (by decide) (by decide) (by decide), hpt]
      have r_py : y.regs py = PY := by rw [hy py (by decide) (by decide) (by decide), hpy]
      have r_YT : y.regs YT = YTv := by rw [hy YT (by decide) (by decide) (by decide), hYT]
      have r_one : y.regs one = 1 := by rw [hy one (by decide) (by decide) (by decide), hone]
      have r_two : y.regs two = 2 := by rw [hy two (by decide) (by decide) (by decide), htwo]
      obtain ⟨hr₁, hr₂⟩ := hrd l hlt
      have c₁ : y.mem (P + 1 + l) = τ l := by rw [hm _ (by omega), hτ l hlt]
      have c₂ : y.mem (τ l + 2 + PY) = y₀.mem (τ l + 2 + PY) := hm _ (by omega)
      have hf₀ : Fits w (YTv + 2) := hfit.of_le (by omega)
      have hf₁ : Fits w (P + 1 + l) := hfit.of_le (by omega)
      have hf₂ : Fits w (τ l + 2 + PY) := hfit.of_le (by omega)
      have hf₃ : Fits w (YTv + 2 + l) := hfit.of_le (by omega)
      have hf₄ : Fits w (l + 1) := hfit.of_le (by omega)
      have hf₅ : Fits w (P + 1) := hfit.of_le (by omega)
      have hf₆ : Fits w (τ l + 2) := hfit.of_le (by omega)
      unfold permBody
      wram_exec [r_pt, r_one, hl, c₁, r_two, r_py, c₂, r_YT]
      refine ⟨fun q h₁ h₂ h₃ => ?_, by wram_simp, by wram_simp⟩
      wram_simp
      exact hy q h₁ h₂ h₃)
    (fun _ _ _ _ => rfl) hj rfl
  exact ⟨y, hrun, hR, hpre, hout⟩

/-- The invariant of the image loop after `k` images, from the data `y₀` at its start, the
initial frontier `F₀` and the cells `B` allocated by an image. -/
def IInv (w : ℕ) (y₀ : Data 124) {n' d : ℕ} (img : Fin d → Fin n' → ℚ) (F₀ B k : ℕ)
    (y : Data 124) : Prop :=
  (∀ q : Fin 124, 106 ≤ q.val → q ≠ t → q ≠ s → q ≠ head → q ≠ frontier → q ≠ i →
    y.regs q = y₀.regs q) ∧
  F₀ ≤ y.regs frontier ∧ y.regs frontier ≤ F₀ + k * B ∧
  (∃ v : ℕ → ℕ, ChainAt y.mem k (y.regs head) v (y.regs frontier) ∧
    ∀ (l : ℕ) (hl : l < d), l < k → VecAt w y.mem (v l) (img ⟨l, hl⟩) (y.regs frontier)) ∧
  (∀ a < F₀, y.mem a = y₀.mem a)

set_option maxHeartbeats 2000000 in
/-- **One image.** -/
theorem imgBody_exec {w : ℕ} (hw : 2 ≤ w) (y₀ : Data 124) {n' d A : ℕ} {Y : List (Vec n')}
    {τ : Fin A → Fin Y.length} {cs : Fin d → Fin A → ℚ} {PCS YTv F₀ β ℓ : ℕ}
    (hpcs : y₀.regs pcs = PCS) (hYT : y₀.regs YT = YTv) (hbeta : y₀.regs beta = radix w)
    (hhalf : y₀.regs half = w / 2) (hone : y₀.regs one = 1) (htwo : y₀.regs two = 2)
    (hcs : VecListAt w y₀.mem PCS cs F₀)
    (hYTl : VecListAt w y₀.mem YTv (fun l => Y.get (τ l)) F₀)
    (hYb : ∀ v ∈ Y, ∀ i, ratBits (v i) ≤ β) (hYd : ∀ v ∈ Y, ∀ i, ratDigits w (v i) ≤ ℓ)
    (hcb : ∀ i l, ratBits (cs i l) ≤ β) (hcd : ∀ i l, ratDigits w (cs i l) ≤ ℓ)
    (hfit : Fits w (F₀ + d * imgAlloc n' A β ℓ)) (y : Data 124)
    (hy : IInv w y₀ (fun r => ∑ l, cs r l • Y.get (τ l)) F₀ (imgAlloc n' A β ℓ) (y.regs i) y)
    (hlt : y.regs i < d) :
    ∃ z, ExecWithin w imgBody y z (imgTime n' A β ℓ) ∧
      IInv w y₀ (fun r => ∑ l, cs r l • Y.get (τ l)) F₀ (imgAlloc n' A β ℓ) (y.regs i + 1) z ∧
      z.regs i = y.regs i + 1 := by
  obtain ⟨k, hk⟩ : ∃ k, y.regs i = k := ⟨_, rfl⟩
  rw [hk] at hy hlt ⊢
  obtain ⟨hregs, hF0, hF1, ⟨v, hch, hvec⟩, hmem⟩ := hy
  obtain ⟨F, hFr⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
  rw [hFr] at hF0 hF1 hch hvec
  obtain ⟨Hd, hHd⟩ : ∃ h, y.regs head = h := ⟨_, rfl⟩
  rw [hHd] at hch
  have r q (h₁ : 106 ≤ q.val) (h₂ : q ≠ t) (h₃ : q ≠ s) (h₄ : q ≠ head) (h₅ : q ≠ frontier)
      (h₆ : q ≠ i) : y.regs q = y₀.regs q := hregs q h₁ h₂ h₃ h₄ h₅ h₆
  have r_pcs : y.regs pcs = PCS := by rw [r pcs (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide), hpcs]
  have r_YT : y.regs YT = YTv := by rw [r YT (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide), hYT]
  have r_beta : y.regs beta = radix w := by rw [r beta (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide), hbeta]
  have r_half : y.regs half = w / 2 := by rw [r half (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide), hhalf]
  have r_one : y.regs one = 1 := by rw [r one (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide), hone]
  have r_two : y.regs two = 2 := by rw [r two (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide), htwo]
  have hiA : (k + 1) * imgAlloc n' A β ℓ ≤ d * imgAlloc n' A β ℓ := Nat.mul_le_mul_right _ hlt
  have hsA : (k + 1) * imgAlloc n' A β ℓ = k * imgAlloc n' A β ℓ + imgAlloc n' A β ℓ :=
    Nat.succ_mul _ _
  have hia : imgAlloc n' A β ℓ = LinComb.alloc n' A β ℓ + 2 := rfl
  have hpk : PCS + 2 + k < F₀ := by have := hcs.1; omega
  obtain ⟨Ck, hCk⟩ : ∃ v, y₀.mem (PCS + 2 + k) = v := ⟨_, rfl⟩
  have c₁ : y.mem (PCS + 2 + k) = Ck := by rw [hmem _ hpk, hCk]
  have hf₁ : Fits w (PCS + 2) := hfit.of_le (by omega)
  have hf₂ : Fits w (PCS + 2 + k) := hfit.of_le (by omega)
  unfold imgBody
  wram_exec [r_pcs, r_two, hk, c₁, r_YT, r_beta, r_half, hFr]
  refine WP.name fun x₁ hx₁ => ?_
  obtain ⟨em₁, k₁, e₁, e₂, e₃, e₄, e₅⟩ : x₁.mem = y.mem ∧
      (∀ q : Fin 124, 106 ≤ q.val → q ≠ t → x₁.regs q = y.regs q) ∧ x₁.regs lPv = YTv ∧
      x₁.regs lPc = Ck ∧ x₁.regs lBeta = radix w ∧ x₁.regs lHalf = w / 2 ∧
      x₁.regs lFrontier = F := by
    subst hx₁
    exact ⟨rfl, fun q hq h₁ => by
      have n₁ : q ≠ lPv := RatVec.fin_ne_of_lt hq (by decide)
      have n₂ : q ≠ lPc := RatVec.fin_ne_of_lt hq (by decide)
      have n₃ : q ≠ lBeta := RatVec.fin_ne_of_lt hq (by decide)
      have n₄ : q ≠ lHalf := RatVec.fin_ne_of_lt hq (by decide)
      have n₅ : q ≠ lFrontier := RatVec.fin_ne_of_lt hq (by decide)
      wram_simp, by wram_simp [r_YT], by wram_simp, by wram_simp [r_beta], by wram_simp [r_half],
      by wram_simp [hFr]⟩
  clear hx₁
  have hM₁ : ∀ a < F₀, x₁.mem a = y₀.mem a := fun a ha => by rw [em₁, hmem a ha]
  have hck : VecAt w x₁.mem Ck (cs ⟨k, hlt⟩) F := by
    rw [← hCk]
    exact VecAt.mono ((hcs.2.2.2 ⟨k, hlt⟩).mono_mem hM₁) hF0
  wram_call (LinComb.exec hw (x₁.comap (natBank (k := 106) (n := 124) (by norm_num)))
      (V := fun l => Y.get (τ l)) (c := cs ⟨k, hlt⟩) (f := F) (β := β) (ℓ := ℓ)
      (by show x₁.regs lBeta = radix w; exact e₃) (by show x₁.regs lHalf = w / 2; exact e₄)
      (by show x₁.regs lFrontier = F; exact e₅)
      (by
        show VecListAt w x₁.mem (x₁.regs lPv) _ F
        rw [e₁]
        exact (hYTl.mono_mem hM₁).mono_cosets hF0)
      (by show VecAt w x₁.mem (x₁.regs lPc) _ F; rw [e₂]; exact hck)
      (fun l r => hYb _ (List.get_mem _ _) r) (fun l r => hYd _ (List.get_mem _ _) r)
      (fun l => hcb _ l) (fun l => hcd _ l) (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₁ ⟨⟨hres₁, hV₁, -, hfr₁, hmem₁, -, -, -, -⟩, hout₁⟩
  have hres₁' : y₁.regs lRes = F := hres₁
  obtain ⟨F₁, hF₁⟩ : ∃ v, y₁.regs lFrontier = v := ⟨_, rfl⟩
  have hfr₁' : F₁ ≤ F + LinComb.alloc n' A β ℓ := hF₁ ▸ hfr₁
  have hV₁' : VecAt w y₁.mem F (∑ l, cs ⟨k, hlt⟩ l • Y.get (τ l)) F₁ := hF₁ ▸ hV₁
  have hFF₁ : F ≤ F₁ := by have := hV₁'.1; omega
  have o₁ : ∀ q : Fin 124, 106 ≤ q.val → y₁.regs q = x₁.regs q := fun q hq =>
    hout₁ q (natBank_ne _ (by omega))
  have m₁ : ∀ a < F, y₁.mem a = y.mem a := fun a ha => by rw [hmem₁ a ha, em₁]
  have y₁head : y₁.regs head = Hd := by
    rw [o₁ head (by decide), k₁ head (by decide) (by decide), hHd]
  have y₁one : y₁.regs one = 1 := by rw [o₁ one (by decide), k₁ one (by decide) (by decide), r_one]
  have y₁i : y₁.regs i = k := by rw [o₁ i (by decide), k₁ i (by decide) (by decide), hk]
  have hfF₁ : Fits w (F₁ + 1 + 1) := hfit.of_le (by omega)
  have hfk : Fits w (k + 1) := hfit.of_le (by
    have : k + 1 ≤ (k + 1) * imgAlloc n' A β ℓ := Nat.le_mul_of_pos_right _ (by rw [hia]; omega)
    omega)
  wram_exec [hres₁', hF₁, y₁head, y₁one, y₁i]
  refine ⟨by unfold imgTime; omega, ⟨fun q h₁ h₂ h₃ h₄ h₅ h₆ => ?_, by wram_simp; omega,
    by wram_simp; omega, ?_, fun a ha => ?_⟩, by wram_simp⟩
  · wram_simp
    rw [o₁ q h₁, k₁ q h₁ h₂, r q h₁ h₂ h₃ h₄ h₅ h₆]
  · refine ⟨Function.update v k F, ?_, fun l hl hlk => ?_⟩
    · wram_simp
      exact ChainAt.push (G := F₁) hch hFF₁ (fun a ha => by
        rw [upd_lt (show a < F₁ + 1 by omega), upd_lt (show a < F₁ by omega), m₁ a ha])
        (by rw [Function.update_of_ne (by omega), Function.update_self])
        (by rw [Function.update_self]) (by omega)
    · wram_simp
      rcases Nat.lt_succ_iff_lt_or_eq.1 hlk with hlk' | hlk'
      · rw [Function.update_of_ne (by omega)]
        refine VecAt.mono ((hvec l hl hlk').mono_mem fun a ha => ?_) (by omega)
        rw [upd_lt (show a < F₁ + 1 by omega), upd_lt (show a < F₁ by omega), m₁ a ha]
      · subst hlk'
        rw [Function.update_self]
        refine VecAt.mono (hV₁'.mono_mem fun a ha => ?_) (by omega)
        rw [upd_lt (show a < F₁ + 1 by omega), upd_lt ha]
  · wram_simp
    rw [m₁ a (by omega), hmem a ha]

set_option maxHeartbeats 4000000 in
/-- **The images under a map of points on the word RAM.** For coefficient vectors `cs` at `pcs`,
target points `Y` at `py` (`VecListAt`) and a map `τ : Fin A → Fin |Y|` as a word array at `pt`
(the layout of `FinEquivAt`/`PermAt`), all below the frontier `f`, entries of at most `β` bits and
`ℓ` digits, the radix in `beta`, `w / 2` in `half`, and `f + alloc n' A d β ℓ` fitting a word, the
program leaves in `res` the list of the images `Σⱼ cs i j • Y[τ j]` (`VecListAt`), within
`time n' A d β ℓ` instructions. Memory below `f` and the input registers are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 124) {n' d A : ℕ} {Y : List (Vec n')}
    {τ : Fin A → Fin Y.length} {cs : Fin d → Fin A → ℚ} {f β ℓ : ℕ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hcs : VecListAt w x.mem (x.regs pcs) cs f) (hy : VecListAt w x.mem (x.regs py) Y.get f)
    (hτ₀ : x.mem (x.regs pt) = A) (hτb : x.regs pt + 1 + A ≤ f)
    (hτ : ∀ l : Fin A, x.mem (x.regs pt + 1 + l) = τ l)
    (hYb : ∀ v ∈ Y, ∀ i, ratBits (v i) ≤ β) (hYd : ∀ v ∈ Y, ∀ i, ratDigits w (v i) ≤ ℓ)
    (hcb : ∀ i l, ratBits (cs i l) ≤ β) (hcd : ∀ i l, ratDigits w (cs i l) ≤ ℓ)
    (hfit : Fits w (f + alloc n' A d β ℓ)) :
    ∃ y, ExecWithin w program x y (time n' A d β ℓ) ∧
      VecListAt w y.mem (y.regs res) (fun r => ∑ l, cs r l • Y.get (τ l)) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc n' A d β ℓ ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs pcs = x.regs pcs ∧ y.regs py = x.regs py ∧
      y.regs pt = x.regs pt ∧ y.regs beta = radix w ∧ y.regs half = w / 2 := by
  obtain ⟨PCS, hPCS⟩ : ∃ v, x.regs pcs = v := ⟨_, rfl⟩
  obtain ⟨PY, hPY⟩ : ∃ v, x.regs py = v := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ v, x.regs pt = v := ⟨_, rfl⟩
  rw [hPCS] at hcs ⊢; rw [hPY] at hy ⊢; rw [hP] at hτ₀ hτb hτ ⊢
  have hcsd : x.mem PCS = d := hcs.2.1
  have hyn : x.mem (PY + 1) = n' := hy.2.2.1
  have hPYf : PY + 1 + Y.length < f := hy.1
  have hPCSf : PCS + 1 + d < f := hcs.1
  have hal : alloc n' A d β ℓ = A + 2 + d * imgAlloc n' A β ℓ + d + 3 := rfl
  rw [hal] at hfit ⊢
  have h1 : Fits w 1 := fits_one (by omega)
  have h2 : Fits w 2 := (fits_self w).of_le hw
  have hfA : Fits w (f + 2 + A) := hfit.of_le (by omega)
  have hfP : Fits w (PY + 1) := hfit.of_le (by omega)
  have hfF1 : Fits w (f + 1) := hfit.of_le (by omega)
  have hfF2 : Fits w (f + 2) := hfit.of_le (by omega)
  unfold program
  wram_exec [hPCS, hcsd, hP, hτ₀, hPY, hyn, hf]
  refine WP.name fun x₁ hx₁ => ?_
  obtain ⟨hm₁, k₁, x₁pt, x₁py, x₁YT, x₁aa, x₁j, x₁one, x₁two, x₁dd, x₁nn2, x₁fr⟩ :
      x₁.mem = Function.update (Function.update x.mem f A) (f + 1) n' ∧
      (∀ q : Fin 124, q.val < 113 → 106 ≤ q.val → q ≠ frontier → q ≠ res → x₁.regs q = x.regs q) ∧
      x₁.regs pt = P ∧ x₁.regs py = PY ∧ x₁.regs YT = f ∧ x₁.regs aa = A ∧ x₁.regs j = 0 ∧
      x₁.regs one = 1 ∧ x₁.regs two = 2 ∧ x₁.regs dd = d ∧ x₁.regs nn2 = n' ∧
      x₁.regs frontier = f + 2 + A := by
    subst hx₁
    exact ⟨by wram_simp, fun q h₁ h₂ h₃ h₄ => by
      have n₁ : q ≠ one := fun h => by subst h; simp at h₁
      have n₂ : q ≠ two := fun h => by subst h; simp at h₁
      have n₃ : q ≠ dd := fun h => by subst h; simp at h₁
      have n₄ : q ≠ aa := fun h => by subst h; simp at h₁
      have n₅ : q ≠ t := fun h => by subst h; simp at h₁
      have n₆ : q ≠ nn2 := fun h => by subst h; simp at h₁
      have n₇ : q ≠ YT := fun h => by subst h; simp at h₁
      have n₈ : q ≠ j := fun h => by subst h; simp at h₁
      wram_simp, by wram_simp [hP], by wram_simp [hPY], by wram_simp [hf], by wram_simp,
      by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp⟩
  clear hx₁
  have hτm : ∀ l < A, x₁.mem (P + 1 + l) = x.mem (P + 1 + l) := fun l hl => by
    rw [hm₁, upd_lt (show P + 1 + l < f + 1 by omega), upd_lt (show P + 1 + l < f by omega)]
  have hτlt : ∀ l < A, x.mem (P + 1 + l) < Y.length := fun l hl => by
    rw [hτ ⟨l, hl⟩]; exact (τ ⟨l, hl⟩).2
  wram_call (permLoop_exec x₁ (τ := fun l => x.mem (P + 1 + l)) x₁pt x₁py x₁YT x₁aa x₁j x₁one
      x₁two hτm (fun l hl => ⟨by omega, by have := hτlt l hl; omega⟩) hfA)
    with x₂ ⟨hR₂, hpre₂, hout₂⟩
  have r₂ : ∀ q : Fin 124, q ≠ t → q ≠ s → q ≠ j → x₂.regs q = x₁.regs q := hR₂
  have hτ' : ∀ l : Fin A, x.mem (P + 1 + l) = τ l := hτ
  have hcell : ∀ l : Fin A, x₂.mem (f + 2 + l) = x.mem (PY + 2 + τ l) := fun l => by
    rw [hpre₂ l l.2, hτ' l, hm₁, upd_lt (show (τ l : ℕ) + 2 + PY < f + 1 by
      have := (τ l).2; omega), upd_lt (show (τ l : ℕ) + 2 + PY < f by have := (τ l).2; omega),
      show (τ l : ℕ) + 2 + PY = PY + 2 + τ l by omega]
  have hx₂m : ∀ a < f, x₂.mem a = x.mem a := fun a ha => by
    rw [hout₂ a (by omega), hm₁, upd_lt (show a < f + 1 by omega), upd_lt ha]
  have hx₂f : x₂.mem f = A := by
    rw [hout₂ f (by omega), hm₁, Function.update_of_ne (by omega), Function.update_self]
  have hx₂f1 : x₂.mem (f + 1) = n' := by
    rw [hout₂ (f + 1) (by omega), hm₁, Function.update_self]
  have hYTl : VecListAt w x₂.mem f (fun l => Y.get (τ l)) (f + 2 + A) := by
    refine ⟨by omega, hx₂f, hx₂f1, fun l => ?_⟩
    rw [hcell l]
    have := hy.2.2.2 (τ l)
    exact VecAt.mono (this.mono_mem fun a ha => hx₂m a ha) (by omega)
  wram_exec
  refine WP.name fun x₃ hx₃ => ?_
  obtain ⟨em₃, k₃, x₃head, x₃i⟩ : x₃.mem = x₂.mem ∧
      (∀ q : Fin 124, q ≠ head → q ≠ i → x₃.regs q = x₂.regs q) ∧ x₃.regs head = 0 ∧
      x₃.regs i = 0 := by
    subst hx₃
    exact ⟨rfl, fun q h₁ h₂ => by wram_simp, by wram_simp, by wram_simp⟩
  clear hx₃
  have k₃₁ : ∀ q : Fin 124, q ≠ head → q ≠ i → q ≠ t → q ≠ s → q ≠ j →
      x₃.regs q = x₁.regs q := fun q h₁ h₂ h₃ h₄ h₅ => by rw [k₃ q h₁ h₂, r₂ q h₃ h₄ h₅]
  have x₃pcs : x₃.regs pcs = PCS := by
    rw [k₃₁ pcs (by decide) (by decide) (by decide) (by decide) (by decide),
      k₁ pcs (by decide) (by decide) (by decide) (by decide), hPCS]
  have x₃YT : x₃.regs YT = f := by
    rw [k₃₁ YT (by decide) (by decide) (by decide) (by decide) (by decide), x₁YT]
  have x₃beta : x₃.regs beta = radix w := by
    rw [k₃₁ beta (by decide) (by decide) (by decide) (by decide) (by decide),
      k₁ beta (by decide) (by decide) (by decide) (by decide), hbeta]
  have x₃half : x₃.regs half = w / 2 := by
    rw [k₃₁ half (by decide) (by decide) (by decide) (by decide) (by decide),
      k₁ half (by decide) (by decide) (by decide) (by decide), hhalf]
  have x₃one : x₃.regs one = 1 := by
    rw [k₃₁ one (by decide) (by decide) (by decide) (by decide) (by decide), x₁one]
  have x₃two : x₃.regs two = 2 := by
    rw [k₃₁ two (by decide) (by decide) (by decide) (by decide) (by decide), x₁two]
  have x₃dd : x₃.regs dd = d := by
    rw [k₃₁ dd (by decide) (by decide) (by decide) (by decide) (by decide), x₁dd]
  have x₃fr : x₃.regs frontier = f + 2 + A := by
    rw [k₃₁ frontier (by decide) (by decide) (by decide) (by decide) (by decide), x₁fr]
  have hcs₃ : VecListAt w x₃.mem PCS cs (f + 2 + A) := by
    rw [em₃]; exact (hcs.mono_mem fun a ha => hx₂m a ha).mono_cosets (by omega)
  have hYTl₃ : VecListAt w x₃.mem f (fun l => Y.get (τ l)) (f + 2 + A) := by
    rw [em₃]; exact hYTl
  obtain ⟨y₃, hrun₃, hI₃, -⟩ := ExecWithin.loop_count (index := i) (limit := dd) (N := d)
    (T := imgTime n' A β ℓ) (body := imgBody)
    (IInv w x₃ (fun r => ∑ l, cs r l • Y.get (τ l)) (f + 2 + A) (imgAlloc n' A β ℓ))
    (fun y hy => by
      rw [hy.1 dd (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), x₃dd])
    (imgBody_exec hw x₃ x₃pcs x₃YT x₃beta x₃half x₃one x₃two hcs₃ hYTl₃ hYb hYd hcb hcd
      (hfit.of_le (by omega)))
    (by rw [x₃i]; omega)
    (by
      rw [x₃i]
      exact ⟨fun _ _ _ _ _ _ _ => rfl, by rw [x₃fr], by rw [x₃fr]; simp, ⟨fun _ => 0, trivial,
        fun l _ hl => absurd hl (Nat.not_lt_zero _)⟩, fun _ _ => rfl⟩)
  rw [x₃i, Nat.sub_zero] at hrun₃
  refine WP.of_execWithin hrun₃ ?_
  obtain ⟨hR₄, hlo₄, hhi₄, ⟨v, hch₄, hvec₄⟩, hmem₄⟩ := hI₃
  obtain ⟨F₄, hF₄⟩ : ∃ v, y₃.regs frontier = v := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ v, y₃.regs head = v := ⟨_, rfl⟩
  rw [hF₄] at hlo₄ hhi₄ hch₄ hvec₄
  rw [hH] at hch₄
  have r₄ q (h₁ : 106 ≤ q.val) (h₂ : q ≠ t) (h₃ : q ≠ s) (h₄ : q ≠ head) (h₅ : q ≠ frontier)
      (h₆ : q ≠ i) : y₃.regs q = x₃.regs q := hR₄ q h₁ h₂ h₃ h₄ h₅ h₆
  have y₃dd : y₃.regs dd = d := by rw [r₄ dd (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide), x₃dd]
  have y₃one : y₃.regs one = 1 := by rw [r₄ one (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide), x₃one]
  have y₃two : y₃.regs two = 2 := by rw [r₄ two (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide), x₃two]
  have y₃nn2 : y₃.regs nn2 = n' := by
    rw [r₄ nn2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      k₃₁ nn2 (by decide) (by decide) (by decide) (by decide) (by decide), x₁nn2]
  have hfF4 : Fits w (F₄ + 2) := hfit.of_le (by omega)
  wram_exec [hF₄, y₃dd, y₃one, y₃two, y₃nn2, hH]
  refine WP.name fun x₅ hx₅ => ?_
  obtain ⟨hm₅, k₅, x₅hd, x₅cnt, x₅fr, x₅res⟩ : x₅.mem =
      Function.update (Function.update y₃.mem F₄ d) (F₄ + 1) n' ∧
      (∀ q : Fin 124, 106 ≤ q.val → q ≠ res → q ≠ t → q ≠ frontier → x₅.regs q = y₃.regs q) ∧
      x₅.regs hHd = H ∧ x₅.regs hCnt = d ∧ x₅.regs hFrontier = F₄ + 2 ∧ x₅.regs res = F₄ := by
    subst hx₅
    exact ⟨by wram_simp, fun q hq h₁ h₂ h₃ => by
      have n₁ : q ≠ hHd := RatVec.fin_ne_of_lt hq (by decide)
      have n₂ : q ≠ hCnt := RatVec.fin_ne_of_lt hq (by decide)
      have n₃ : q ≠ hFrontier := RatVec.fin_ne_of_lt hq (by decide)
      wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp⟩
  clear hx₅
  have hch₅ : ChainAt x₅.mem d H v (F₄ + 2) := by
    rw [hm₅]
    exact (hch₄.mono_mem fun a ha => (upd_lt (show a < F₄ + 1 by omega)).trans (upd_lt ha)).mono
      (by omega)
  wram_call (ChainToArray.exec_rename (natBank (k := 10) (n := 124) (by norm_num))
      (natBank_injective _) x₅ (v := v) (h := H) (N := d) (f := F₄ + 2) x₅hd x₅cnt x₅fr hch₅
      (hfit.of_le (by omega)))
    with y₅ ⟨hres₆, hfr₆, hcells₆, hmem₆, hout₆⟩
  have o₆ : ∀ q : Fin 124, 106 ≤ q.val → y₅.regs q = x₅.regs q := fun q hq =>
    hout₆ q (fun l => natBank_ne _ (by omega) l)
  have hfr₆' : y₅.regs hFrontier = F₄ + 2 + d := hfr₆
  have hrr : y₅.regs res = F₄ := by rw [o₆ res (by decide), x₅res]
  have hlow : ∀ a < F₄, y₅.mem a = y₃.mem a := fun a ha => by
    rw [hmem₆ a (by omega), hm₅, upd_lt (show a < F₄ + 1 by omega), upd_lt ha]
  wram_exec [hfr₆']
  have hT : time n' A d β ℓ = A * 12 + d * (imgTime n' A β ℓ + 2) + ChainToArray.time d + 30 :=
    rfl
  refine ⟨by rw [hT]; omega, ?_, by wram_simp; omega, by wram_simp; omega, fun a ha => ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · wram_simp
    rw [hrr]
    refine ⟨by omega, ?_, ?_, fun r => ?_⟩
    · rw [hmem₆ F₄ (by omega), hm₅, Function.update_of_ne (by omega), Function.update_self]
    · rw [hmem₆ (F₄ + 1) (by omega), hm₅, Function.update_self]
    · have hr := r.2
      rw [hcells₆ r hr]
      refine VecAt.mono ((hvec₄ r hr hr).mono_mem fun a ha => ?_) (by omega)
      rw [hmem₆ a (by omega), hm₅, upd_lt (show a < F₄ + 1 by omega), upd_lt ha]
  · wram_simp
    rw [hlow a (by omega), hmem₄ a (by omega), em₃, hx₂m a ha]
  · wram_simp
    rw [o₆ pcs (by decide), k₅ pcs (by decide) (by decide) (by decide) (by decide),
      r₄ pcs (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), x₃pcs]
  · wram_simp
    rw [o₆ py (by decide), k₅ py (by decide) (by decide) (by decide) (by decide),
      r₄ py (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      k₃₁ py (by decide) (by decide) (by decide) (by decide) (by decide), x₁py]
  · wram_simp
    rw [o₆ pt (by decide), k₅ pt (by decide) (by decide) (by decide) (by decide),
      r₄ pt (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      k₃₁ pt (by decide) (by decide) (by decide) (by decide) (by decide), x₁pt]
  · wram_simp
    rw [o₆ beta (by decide), k₅ beta (by decide) (by decide) (by decide) (by decide),
      r₄ beta (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), x₃beta]
  · wram_simp
    rw [o₆ half (by decide), k₅ half (by decide) (by decide) (by decide) (by decide),
      r₄ half (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), x₃half]

/-- **The images under a map of points, on renamed registers.** -/
theorem exec_rename {r w : ℕ} (g : Fin 124 → Fin r) (hg : g.Injective) (hw : 2 ≤ w) (x : Data r)
    {n' d A : ℕ} {Y : List (Vec n')} {τ : Fin A → Fin Y.length} {cs : Fin d → Fin A → ℚ}
    {f β ℓ : ℕ}
    (hbeta : x.regs (g beta) = radix w) (hhalf : x.regs (g half) = w / 2)
    (hf : x.regs (g frontier) = f)
    (hcs : VecListAt w x.mem (x.regs (g pcs)) cs f)
    (hy : VecListAt w x.mem (x.regs (g py)) Y.get f)
    (hτ₀ : x.mem (x.regs (g pt)) = A) (hτb : x.regs (g pt) + 1 + A ≤ f)
    (hτ : ∀ l : Fin A, x.mem (x.regs (g pt) + 1 + l) = τ l)
    (hYb : ∀ v ∈ Y, ∀ i, ratBits (v i) ≤ β) (hYd : ∀ v ∈ Y, ∀ i, ratDigits w (v i) ≤ ℓ)
    (hcb : ∀ i l, ratBits (cs i l) ≤ β) (hcd : ∀ i l, ratDigits w (cs i l) ≤ ℓ)
    (hfit : Fits w (f + alloc n' A d β ℓ)) :
    ∃ y, ExecWithin w (program.rename g) x y (time n' A d β ℓ) ∧
      VecListAt w y.mem (y.regs (g res)) (fun r => ∑ l, cs r l • Y.get (τ l))
        (y.regs (g frontier)) ∧
      f ≤ y.regs (g frontier) ∧ y.regs (g frontier) ≤ f + alloc n' A d β ℓ ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs (g pcs) = x.regs (g pcs) ∧
      y.regs (g py) = x.regs (g py) ∧ y.regs (g pt) = x.regs (g pt) ∧
      y.regs (g beta) = radix w ∧ y.regs (g half) = w / 2 ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy', ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hbeta hhalf hf hcs hy hτ₀ hτb hτ hYb hYd hcb
      hcd hfit)
  exact ⟨y, hy', h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, hframe⟩

end PointImagesW

/-! ### The integral matrix of a permutation of the points (`permGL`) -/

namespace PermGLW

open Algorithm

/-- Bank register `PointImagesW.pcs`. -/
abbrev iPcs : Fin 181 := 106
/-- Bank register `PointImagesW.py`. -/
abbrev iPy : Fin 181 := 107
/-- Bank register `PointImagesW.pt`. -/
abbrev iPt : Fin 181 := 108
/-- Bank register `PointImagesW.beta`. -/
abbrev iBeta : Fin 181 := 109
/-- Bank register `PointImagesW.half`. -/
abbrev iHalf : Fin 181 := 110
/-- Bank register `PointImagesW.frontier`. -/
abbrev iFrontier : Fin 181 := 111
/-- Bank register `PointImagesW.res`. -/
abbrev iRes : Fin 181 := 112
/-- Bank register `RelGLW.pB`. -/
abbrev gPB : Fin 181 := 152
/-- Bank register `RelGLW.pY`. -/
abbrev gPY : Fin 181 := 153
/-- Bank register `RelGLW.beta`. -/
abbrev gBeta : Fin 181 := 154
/-- Bank register `RelGLW.half`. -/
abbrev gHalf : Fin 181 := 155
/-- Bank register `RelGLW.frontier`. -/
abbrev gFrontier : Fin 181 := 156
/-- Bank register `RelGLW.flag`. -/
abbrev gFlag : Fin 181 := 157
/-- Bank register `RelGLW.res`. -/
abbrev gRes : Fin 181 := 158
/-- The basis `s` (`VecListAt`; preserved). -/
abbrev ps : Fin 181 := 171
/-- The coordinates `pointCoeffs X (s i)` (`VecListAt`; preserved). -/
abbrev pcs : Fin 181 := 172
/-- The points `X` (`VecListAt`; preserved). -/
abbrev px : Fin 181 := 173
/-- The permutation `π` (`PermAt`; preserved). -/
abbrev pp : Fin 181 := 174
/-- The radix (preserved). -/
abbrev beta : Fin 181 := 175
/-- The half width `w / 2` (preserved). -/
abbrev half : Fin 181 := 176
/-- The frontier. -/
abbrev frontier : Fin 181 := 177
/-- Output: `1` if the matrix is defined. -/
abbrev flag : Fin 181 := 178
/-- Output: the matrix (`IntMatTableAt`). -/
abbrev res : Fin 181 := 179
/-- Scratch. -/
abbrev t : Fin 181 := 180

/-- **The matrix of the map induced by a permutation `π` of the points** (`permGL s X π`): the
images `pointMap X X π (s i)` (`PointImagesW`), then the relative map to the basis `s`
(`RelGLW`). -/
def program : Code .standard 181 := ram[
  iPcs ← pcs; iPy ← px; iPt ← pp; iBeta ← beta; iHalf ← half; iFrontier ← frontier;
  ⟪PointImagesW.program.rename (natBank (by norm_num))⟫; t ← iRes; frontier ← iFrontier;
  gPB ← ps; gPY ← t; gBeta ← beta; gHalf ← half; gFrontier ← frontier;
  ⟪RelGLW.program.rename (natBank (by norm_num))⟫; flag ← gFlag; res ← gRes;
  frontier ← gFrontier ]

/-- The instruction bound, for a basis of `d` vectors of length `n`, `A` points, the bounds `β`,
`ℓ` of `PointImagesW` and the bit bound `b` of `RelGLW`. -/
def time (n A d β ℓ b : ℕ) : ℕ := PointImagesW.time n A d β ℓ + RelGLW.time n d b + 20

/-- The cells allocated. -/
def alloc (n A d β ℓ b : ℕ) : ℕ := PointImagesW.alloc n A d β ℓ + RelGLW.alloc n d b

set_option maxHeartbeats 2000000 in
/-- **The matrix of the map induced by a permutation on the word RAM.** For a family `s` at `ps`,
coefficient vectors `cs` at `pcs`, points `X` at `px` (`VecListAt`) and a permutation `π` at `pp`
(`PermAt`) below the frontier `f`, with the bounds `β`, `ℓ` on the entries of `X` and `cs` and the
bit bound `b` on the entries of `s` and of the images `Σⱼ cs k j • X[π j]`, the program sets `flag`
to `1` exactly when `relGL s (k ↦ Σⱼ cs k j • X[π j])` is defined, and then leaves its matrix in
`res` (`IntMatTableAt`). For `cs k = pointCoeffs X (s k)` this is `permGL s X π`. Memory below `f`
and the input registers are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 181) {n d : ℕ} {X : List (Vec n)}
    {s : Fin d → Vec n} {cs : Fin d → Fin X.length → ℚ} {π : Equiv.Perm (Fin X.length)}
    {f β ℓ b : ℕ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hps : VecListAt w x.mem (x.regs ps) s f) (hpcs : VecListAt w x.mem (x.regs pcs) cs f)
    (hpx : VecListAt w x.mem (x.regs px) X.get f) (hpp : PermAt w x.mem (x.regs pp) π f)
    (hXb : ∀ v ∈ X, ∀ i, ratBits (v i) ≤ β) (hXd : ∀ v ∈ X, ∀ i, ratDigits w (v i) ≤ ℓ)
    (hcb : ∀ i l, ratBits (cs i l) ≤ β) (hcd : ∀ i l, ratDigits w (cs i l) ≤ ℓ)
    (hsb : ∀ k l, (s k l).num.natAbs ≤ 2 ^ b ∧ (s k l).den ≤ 2 ^ b)
    (hYb : ∀ k l, ((∑ j, cs k j • X.get (π j)) l).num.natAbs ≤ 2 ^ b ∧
      ((∑ j, cs k j • X.get (π j)) l).den ≤ 2 ^ b)
    (hfit : Fits w (f + alloc n X.length d β ℓ b)) :
    ∃ y, ExecWithin w program x y (time n X.length d β ℓ b) ∧
      y.regs flag = (if (relGL s fun k => ∑ j, cs k j • X.get (π j)).isSome then 1 else 0) ∧
      (∀ g, relGL s (fun k => ∑ j, cs k j • X.get (π j)) = some g →
        IntMatTableAt w y.mem (y.regs res) g.1 (y.regs frontier)) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc n X.length d β ℓ b ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs ps = x.regs ps ∧ y.regs pcs = x.regs pcs ∧
      y.regs px = x.regs px ∧ y.regs pp = x.regs pp ∧ y.regs beta = radix w ∧
      y.regs half = w / 2 := by
  obtain ⟨PS, hPS⟩ : ∃ v, x.regs ps = v := ⟨_, rfl⟩
  obtain ⟨PCS, hPCS⟩ : ∃ v, x.regs pcs = v := ⟨_, rfl⟩
  obtain ⟨PX, hPX⟩ : ∃ v, x.regs px = v := ⟨_, rfl⟩
  obtain ⟨PP, hPP⟩ : ∃ v, x.regs pp = v := ⟨_, rfl⟩
  rw [hPS] at hps ⊢; rw [hPCS] at hpcs ⊢; rw [hPX] at hpx ⊢; rw [hPP] at hpp ⊢
  have hal : alloc n X.length d β ℓ b = PointImagesW.alloc n X.length d β ℓ +
      RelGLW.alloc n d b := rfl
  rw [hal] at hfit ⊢
  unfold program
  wram_exec [hPCS, hPX, hPP, hbeta, hhalf, hf]
  refine WP.name fun x₁ hx₁ => ?_
  obtain ⟨em₁, k₁, e₁, e₂, e₃, e₄, e₅, e₆⟩ : x₁.mem = x.mem ∧
      (∀ q : Fin 181, 171 ≤ q.val → x₁.regs q = x.regs q) ∧ x₁.regs iPcs = PCS ∧
      x₁.regs iPy = PX ∧ x₁.regs iPt = PP ∧ x₁.regs iBeta = radix w ∧ x₁.regs iHalf = w / 2 ∧
      x₁.regs iFrontier = f := by
    subst hx₁
    exact ⟨rfl, fun q hq => by
      have n₁ : q ≠ iPcs := RatVec.fin_ne_of_lt hq (by decide)
      have n₂ : q ≠ iPy := RatVec.fin_ne_of_lt hq (by decide)
      have n₃ : q ≠ iPt := RatVec.fin_ne_of_lt hq (by decide)
      have n₄ : q ≠ iBeta := RatVec.fin_ne_of_lt hq (by decide)
      have n₅ : q ≠ iHalf := RatVec.fin_ne_of_lt hq (by decide)
      have n₆ : q ≠ iFrontier := RatVec.fin_ne_of_lt hq (by decide)
      wram_simp, by wram_simp [hPCS], by wram_simp [hPX], by wram_simp [hPP],
      by wram_simp [hbeta], by wram_simp [hhalf], by wram_simp [hf]⟩
  clear hx₁
  obtain ⟨hpp₁, hpp₂, hpp₃⟩ := hpp
  wram_call (PointImagesW.exec hw (x₁.comap (natBank (k := 124) (n := 181) (by norm_num)))
      (Y := X) (τ := ⇑π) (cs := cs) (f := f) (β := β) (ℓ := ℓ)
      (by show x₁.regs iBeta = radix w; exact e₄) (by show x₁.regs iHalf = w / 2; exact e₅)
      (by show x₁.regs iFrontier = f; exact e₆)
      (by show VecListAt w x₁.mem (x₁.regs iPcs) cs f; rw [em₁, e₁]; exact hpcs)
      (by show VecListAt w x₁.mem (x₁.regs iPy) X.get f; rw [em₁, e₂]; exact hpx)
      (by show x₁.mem (x₁.regs iPt) = X.length; rw [em₁, e₃]; exact hpp₂)
      (by show x₁.regs iPt + 1 + X.length ≤ f; rw [e₃]; exact hpp₁)
      (fun l => by show x₁.mem (x₁.regs iPt + 1 + l) = _; rw [em₁, e₃]; exact hpp₃ l)
      hXb hXd hcb hcd (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₁ ⟨⟨hY₁, hlo₁, hhi₁, hmem₁, -, -, -, -, -⟩, hout₁⟩
  obtain ⟨R₁, hR₁⟩ : ∃ v, y₁.regs iRes = v := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁⟩ : ∃ v, y₁.regs iFrontier = v := ⟨_, rfl⟩
  have hY₁' : VecListAt w y₁.mem R₁ (fun k => ∑ j, cs k j • X.get (π j)) F₁ := by
    have := hY₁
    rw [show y₁.regs (natBank _ PointImagesW.res) = y₁.regs iRes from rfl, hR₁,
      show y₁.regs (natBank _ PointImagesW.frontier) = y₁.regs iFrontier from rfl, hF₁] at this
    exact this
  have hlo₁' : f ≤ F₁ := hF₁ ▸ hlo₁
  have hhi₁' : F₁ ≤ f + PointImagesW.alloc n X.length d β ℓ := hF₁ ▸ hhi₁
  have o₁ : ∀ q : Fin 181, 171 ≤ q.val → y₁.regs q = x₁.regs q := fun q hq =>
    hout₁ q (natBank_ne _ (by omega))
  have m₁ : ∀ a < f, y₁.mem a = x.mem a := fun a ha => by rw [hmem₁ a ha, em₁]
  have y₁ps : y₁.regs ps = PS := by rw [o₁ ps (by decide), k₁ ps (by decide), hPS]
  have y₁beta : y₁.regs beta = radix w := by rw [o₁ beta (by decide), k₁ beta (by decide), hbeta]
  have y₁half : y₁.regs half = w / 2 := by rw [o₁ half (by decide), k₁ half (by decide), hhalf]
  wram_exec [hR₁, hF₁, y₁ps, y₁beta, y₁half]
  refine WP.name fun x₂ hx₂ => ?_
  obtain ⟨em₂, k₂, e₇, e₈, e₉, e₁₀, e₁₁⟩ : x₂.mem = y₁.mem ∧
      (∀ q : Fin 181, 171 ≤ q.val → q ≠ t → q ≠ frontier → x₂.regs q = y₁.regs q) ∧
      x₂.regs gPB = PS ∧ x₂.regs gPY = R₁ ∧ x₂.regs gBeta = radix w ∧ x₂.regs gHalf = w / 2 ∧
      x₂.regs gFrontier = F₁ := by
    subst hx₂
    exact ⟨rfl, fun q hq h₁ h₂ => by
      have n₁ : q ≠ gPB := RatVec.fin_ne_of_lt hq (by decide)
      have n₂ : q ≠ gPY := RatVec.fin_ne_of_lt hq (by decide)
      have n₃ : q ≠ gBeta := RatVec.fin_ne_of_lt hq (by decide)
      have n₄ : q ≠ gHalf := RatVec.fin_ne_of_lt hq (by decide)
      have n₅ : q ≠ gFrontier := RatVec.fin_ne_of_lt hq (by decide)
      wram_simp, by wram_simp [y₁ps], by wram_simp, by wram_simp [y₁beta], by wram_simp [y₁half],
      by wram_simp⟩
  clear hx₂
  wram_call (RelGLW.exec hw (x₂.comap (natBank (k := 171) (n := 181) (by norm_num)))
      (B := s) (Y := fun k => ∑ j, cs k j • X.get (π j)) (f := F₁) (b := b)
      (by show x₂.regs gBeta = radix w; exact e₉) (by show x₂.regs gHalf = w / 2; exact e₁₀)
      (by show x₂.regs gFrontier = F₁; exact e₁₁)
      (by
        show VecListAt w x₂.mem (x₂.regs gPB) s F₁
        rw [em₂, e₇]
        exact (hps.mono_mem fun a ha => m₁ a ha).mono_cosets hlo₁')
      (by show VecListAt w x₂.mem (x₂.regs gPY) _ F₁; rw [em₂, e₈]; exact hY₁')
      hsb hYb (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₂ ⟨⟨hfl₂, hres₂, hlo₂, hhi₂, hmem₂, -, -, -, -⟩, hout₂⟩
  have o₂ : ∀ q : Fin 181, 171 ≤ q.val → y₂.regs q = x₂.regs q := fun q hq =>
    hout₂ q (natBank_ne _ (by omega))
  obtain ⟨F₂, hF₂⟩ : ∃ v, y₂.regs gFrontier = v := ⟨_, rfl⟩
  have hfl₂' : y₂.regs gFlag =
      (if (relGL s fun k => ∑ j, cs k j • X.get (π j)).isSome then 1 else 0) := hfl₂
  have hres₂' : ∀ g, relGL s (fun k => ∑ j, cs k j • X.get (π j)) = some g →
      IntMatTableAt w y₂.mem (y₂.regs gRes) g.1 F₂ := fun g hg => hF₂ ▸ hres₂ g hg
  have hlo₂' : F₁ ≤ F₂ := hF₂ ▸ hlo₂
  have hhi₂' : F₂ ≤ F₁ + RelGLW.alloc n d b := hF₂ ▸ hhi₂
  have m₂ : ∀ a < F₁, y₂.mem a = y₁.mem a := fun a ha => by rw [hmem₂ a ha, em₂]
  obtain ⟨Rg, hRg⟩ : ∃ v, y₂.regs gRes = v := ⟨_, rfl⟩
  rw [hRg] at hres₂'
  wram_exec [hfl₂', hRg, hF₂]
  have hT : time n X.length d β ℓ b = PointImagesW.time n X.length d β ℓ +
      RelGLW.time n d b + 20 := rfl
  have kk : ∀ q : Fin 181, 171 ≤ q.val → q ≠ t → q ≠ frontier → q ≠ flag → q ≠ res →
      y₂.regs q = x.regs q := fun q hq h₁ h₂ h₃ h₄ => by
    rw [o₂ q hq, k₂ q hq h₁ h₂, o₁ q hq, k₁ q hq]
  refine ⟨by rw [hT]; omega, by wram_simp, fun g hg => by wram_simp; exact hres₂' g hg,
    by wram_simp; omega, by wram_simp; omega, fun a ha => by
      wram_simp; rw [m₂ a (by omega), m₁ a ha], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · wram_simp
    rw [kk ps (by decide) (by decide) (by decide) (by decide) (by decide), hPS]
  · wram_simp
    rw [kk pcs (by decide) (by decide) (by decide) (by decide) (by decide), hPCS]
  · wram_simp
    rw [kk px (by decide) (by decide) (by decide) (by decide) (by decide), hPX]
  · wram_simp
    rw [kk pp (by decide) (by decide) (by decide) (by decide) (by decide), hPP]
  · wram_simp
    rw [kk beta (by decide) (by decide) (by decide) (by decide) (by decide), hbeta]
  · wram_simp
    rw [kk half (by decide) (by decide) (by decide) (by decide) (by decide), hhalf]

/-- **The matrix of the map induced by a permutation, on renamed registers.** -/
theorem exec_rename {r w : ℕ} (g : Fin 181 → Fin r) (hg : g.Injective) (hw : 2 ≤ w) (x : Data r)
    {n d : ℕ} {X : List (Vec n)} {s : Fin d → Vec n} {cs : Fin d → Fin X.length → ℚ}
    {π : Equiv.Perm (Fin X.length)} {f β ℓ b : ℕ}
    (hbeta : x.regs (g beta) = radix w) (hhalf : x.regs (g half) = w / 2)
    (hf : x.regs (g frontier) = f)
    (hps : VecListAt w x.mem (x.regs (g ps)) s f)
    (hpcs : VecListAt w x.mem (x.regs (g pcs)) cs f)
    (hpx : VecListAt w x.mem (x.regs (g px)) X.get f) (hpp : PermAt w x.mem (x.regs (g pp)) π f)
    (hXb : ∀ v ∈ X, ∀ i, ratBits (v i) ≤ β) (hXd : ∀ v ∈ X, ∀ i, ratDigits w (v i) ≤ ℓ)
    (hcb : ∀ i l, ratBits (cs i l) ≤ β) (hcd : ∀ i l, ratDigits w (cs i l) ≤ ℓ)
    (hsb : ∀ k l, (s k l).num.natAbs ≤ 2 ^ b ∧ (s k l).den ≤ 2 ^ b)
    (hYb : ∀ k l, ((∑ j, cs k j • X.get (π j)) l).num.natAbs ≤ 2 ^ b ∧
      ((∑ j, cs k j • X.get (π j)) l).den ≤ 2 ^ b)
    (hfit : Fits w (f + alloc n X.length d β ℓ b)) :
    ∃ y, ExecWithin w (program.rename g) x y (time n X.length d β ℓ b) ∧
      y.regs (g flag) = (if (relGL s fun k => ∑ j, cs k j • X.get (π j)).isSome then 1 else 0) ∧
      (∀ h, relGL s (fun k => ∑ j, cs k j • X.get (π j)) = some h →
        IntMatTableAt w y.mem (y.regs (g res)) h.1 (y.regs (g frontier))) ∧
      f ≤ y.regs (g frontier) ∧ y.regs (g frontier) ≤ f + alloc n X.length d β ℓ b ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs (g ps) = x.regs (g ps) ∧
      y.regs (g pcs) = x.regs (g pcs) ∧ y.regs (g px) = x.regs (g px) ∧
      y.regs (g pp) = x.regs (g pp) ∧ y.regs (g beta) = radix w ∧ y.regs (g half) = w / 2 ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hbeta hhalf hf hps hpcs hpx hpp hXb hXd hcb
      hcd hsb hYb hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, hframe⟩

end PermGLW

/-! ### Level F: the data of `pointCoset` -/

section PointCosetF

open Algorithm

variable {n n' : ℕ}

/-- `permGL` reads the coordinates `pointCoeffs X (s i)` once per basis vector. -/
theorem permGL_eq_relGL {d : ℕ} (s : Fin d → Vec n) (X : List (Vec n))
    (π : Equiv.Perm (Fin X.length)) :
    permGL s X π = relGL s (fun i => ∑ j, pointCoeffs X (s i) j • X.get (π j)) := rfl

/-- The generators of `pointCoset` after the first `k` permutations. -/
theorem filterMap_take_succ {α β : Type*} (f : α → Option β) (S : List α) {k : ℕ}
    (hk : k < S.length) :
    (S.take (k + 1)).filterMap f = (S.take k).filterMap f ++ (f S[k]).toList := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, List.filterMap_append]
  congr 1

/-- **Sizes of a linear combination**: with entries of the coefficients and of the vectors of at
most `β` bits and `ℓ` digits, every entry of `Σⱼ cⱼ • Vⱼ` (`k` terms) has at most `4 β k + 3`
bits and `(4 ℓ + 1) k + 2` digits (`RatVec.sizes_dotPrefix`). -/
theorem sizes_sum_smul {w : ℕ} (hw : 2 ≤ w) {k m : ℕ} {V : Fin k → Fin m → ℚ} {c : Fin k → ℚ}
    {β ℓ : ℕ} (hVb : ∀ j i, ratBits (V j i) ≤ β) (hVd : ∀ j i, ratDigits w (V j i) ≤ ℓ)
    (hcb : ∀ j, ratBits (c j) ≤ β) (hcd : ∀ j, ratDigits w (c j) ≤ ℓ) (i : Fin m) :
    ratBits ((∑ j, c j • V j) i) ≤ 4 * β * k + 3 ∧
      ratDigits w ((∑ j, c j • V j) i) ≤ (4 * ℓ + 1) * k + 2 := by
  rw [LinComb.sum_smul_apply, ← RatVec.dotPrefix_full]
  exact RatVec.sizes_dotPrefix hw le_rfl hcb hcd (fun j => hVb j i) (fun j => hVd j i)

/-- Bits of a rational of height at most `H`. -/
theorem ratBits_le_of_ht {q : ℚ} {H : ℕ} (h : ht q ≤ H) : ratBits q ≤ 2 * (H + 1) := by
  have h₁ := (natAbs_num_le_two_pow_ht q).trans (Nat.pow_le_pow_right (by norm_num) h)
  have h₂ := (den_le_two_pow_ht q).trans (Nat.pow_le_pow_right (by norm_num) h)
  have := ratBits_le_of_le h₁ h₂
  rwa [Nat.log_pow (by norm_num)] at this

end PointCosetF

/-! ### The coset of a point bijection, after the basis -/

namespace PointCosetTail

open Algorithm DichotomyW

/-- Bank register `CoeffsW.px`. -/
abbrev cPx : Fin 202 := 140
/-- Bank register `CoeffsW.ps`. -/
abbrev cPs : Fin 202 := 141
/-- Bank register `CoeffsW.beta`. -/
abbrev cBeta : Fin 202 := 142
/-- Bank register `CoeffsW.half`. -/
abbrev cHalf : Fin 202 := 143
/-- Bank register `CoeffsW.frontier`. -/
abbrev cFrontier : Fin 202 := 144
/-- Bank register `CoeffsW.res`. -/
abbrev cRes : Fin 202 := 145
/-- Bank register `PointImagesW.pcs`. -/
abbrev iPcs : Fin 202 := 106
/-- Bank register `PointImagesW.py`. -/
abbrev iPy : Fin 202 := 107
/-- Bank register `PointImagesW.pt`. -/
abbrev iPt : Fin 202 := 108
/-- Bank register `PointImagesW.beta`. -/
abbrev iBeta : Fin 202 := 109
/-- Bank register `PointImagesW.half`. -/
abbrev iHalf : Fin 202 := 110
/-- Bank register `PointImagesW.frontier`. -/
abbrev iFrontier : Fin 202 := 111
/-- Bank register `PointImagesW.res`. -/
abbrev iRes : Fin 202 := 112
/-- Bank register `PermGLW.ps`. -/
abbrev pPs : Fin 202 := 171
/-- Bank register `PermGLW.pcs`. -/
abbrev pPcs : Fin 202 := 172
/-- Bank register `PermGLW.px`. -/
abbrev pPx : Fin 202 := 173
/-- Bank register `PermGLW.pp`. -/
abbrev pPp : Fin 202 := 174
/-- Bank register `PermGLW.beta`. -/
abbrev pBeta : Fin 202 := 175
/-- Bank register `PermGLW.half`. -/
abbrev pHalf : Fin 202 := 176
/-- Bank register `PermGLW.frontier`. -/
abbrev pFrontier : Fin 202 := 177
/-- Bank register `PermGLW.flag`. -/
abbrev pFlag : Fin 202 := 178
/-- Bank register `PermGLW.res`. -/
abbrev pRes : Fin 202 := 179
/-- Bank register `ChainToArray.hd`. -/
abbrev hHd : Fin 202 := 0
/-- Bank register `ChainToArray.cnt`. -/
abbrev hCnt : Fin 202 := 1
/-- Bank register `ChainToArray.frontier`. -/
abbrev hFrontier : Fin 202 := 2
/-- The points `X` (`VecListAt`; preserved). -/
abbrev px : Fin 202 := 181
/-- The points `X'` (`VecListAt`; preserved). -/
abbrev px2 : Fin 202 := 182
/-- The bijection `σ` (`FinEquivAt`; preserved). -/
abbrev psg : Fin 202 := 183
/-- The permutations `S` (`PermListAt`; preserved). -/
abbrev pS : Fin 202 := 184
/-- The reference basis `s` (`VecListAt`; preserved). -/
abbrev sb : Fin 202 := 185
/-- The radix (preserved). -/
abbrev beta : Fin 202 := 186
/-- The half width `w / 2` (preserved). -/
abbrev half : Fin 202 := 187
/-- The frontier. -/
abbrev frontier : Fin 202 := 188
/-- The result: the coset record (`CosetAt`). -/
abbrev res : Fin 202 := 189
/-- The coordinates `pointCoeffs X (s i)`. -/
abbrev cs : Fin 202 := 190
/-- The representative images. -/
abbrev rp : Fin 202 := 191
/-- The rank `d`. -/
abbrev dd : Fin 202 := 192
/-- Constant one. -/
abbrev one : Fin 202 := 193
/-- Constant two. -/
abbrev two : Fin 202 := 194
/-- Index of the permutations. -/
abbrev k : Fin 202 := 195
/-- The number of generators found. -/
abbrev L : Fin 202 := 196
/-- The newest node of the chain of generators. -/
abbrev head : Fin 202 := 197
/-- Scratch. -/
abbrev t : Fin 202 := 198
/-- Scratch. -/
abbrev u : Fin 202 := 199
/-- The list of generators. -/
abbrev gq : Fin 202 := 200
/-- The number of permutations. -/
abbrev mS : Fin 202 := 201

/-- One permutation `π = S[k]`: its matrix (`PermGLW`), pushed onto the chain when it is
defined. -/
def genBody : Code .standard 202 := ram[
  t ← pS + one; t ← t + k; t ← *t;
  pPs ← sb; pPcs ← cs; pPx ← px; pPp ← t; pBeta ← beta; pHalf ← half; pFrontier ← frontier;
  ⟪PermGLW.program.rename (natBank (by norm_num))⟫; frontier ← pFrontier; t ← pRes;
  if pFlag = one then [
    u ← frontier; *u ← t; u ← u + one; *u ← head; head ← frontier; frontier ← u + one;
    L ← L + one ]
  else [ L ← L ];
  k ← k + one ]

/-- All permutations. -/
def genLoop : Code .standard 202 := .loop (.lt k mS) genBody

/-- **The coset of a point bijection over a given basis `s`**: the coordinates of the basis
(`CoeffsW`), the representative images (`PointImagesW` with `σ`), the generators (`genLoop`), the
list of generators (header, then `ChainToArray`), and the record. -/
def program : Code .standard 202 := ram[
  one ← #1; two ← #2;
  cPx ← px; cPs ← sb; cBeta ← beta; cHalf ← half; cFrontier ← frontier;
  ⟪CoeffsW.program.rename (natBank (by norm_num))⟫; cs ← cRes; frontier ← cFrontier;
  iPcs ← cs; iPy ← px2; iPt ← psg; iBeta ← beta; iHalf ← half; iFrontier ← frontier;
  ⟪PointImagesW.program.rename (natBank (by norm_num))⟫; rp ← iRes; frontier ← iFrontier;
  mS ← *pS; k ← #0; L ← #0; head ← #0;
  ⟪genLoop⟫;
  gq ← frontier; *gq ← L; t ← gq + one; frontier ← t; hHd ← head; hCnt ← L; hFrontier ← frontier;
  ⟪ChainToArray.program.rename (natBank (by norm_num))⟫; frontier ← hFrontier;
  dd ← *sb; res ← frontier; *res ← dd; t ← res + one; *t ← sb; t ← t + one; *t ← rp;
  t ← t + one; *t ← gq; t ← t + one; frontier ← t ]

/-- The instruction bound of one permutation. -/
def genTime (n A d β ℓ b : ℕ) : ℕ := PermGLW.time n A d β ℓ b + 22

/-- The cells allocated by one permutation. -/
def genAlloc (n A d β ℓ b : ℕ) : ℕ := PermGLW.alloc n A d β ℓ b + 2

/-- The instruction bound, for `d` basis vectors of length `n`, `A` points (of dimensions `n`,
`n'`), `M` permutations, the bit bounds `β₁` of `CoeffsW`, `β` and `ℓ` of the images and `b` of
`RelGLW`. -/
def time (n n' A d M β₁ β ℓ b : ℕ) : ℕ :=
  CoeffsW.time n A β₁ d + PointImagesW.time n' A d β ℓ + M * (genTime n A d β ℓ b + 2) +
    ChainToArray.time M + 60

/-- The cells allocated. -/
def alloc (n n' A d M β₁ β ℓ b : ℕ) : ℕ :=
  CoeffsW.alloc n A β₁ d + PointImagesW.alloc n' A d β ℓ + M * genAlloc n A d β ℓ b + M + 10

/-- The invariant of the generator loop after `kk` permutations, from the data `y₀` at its start,
the initial frontier `F₀` and the cells `B` allocated by a permutation. -/
def GInv (w : ℕ) (y₀ : Data 202) {n d : ℕ} (s : Fin d → Vec n) (X : List (Vec n))
    (S : List (Equiv.Perm (Fin X.length))) (F₀ B kk : ℕ) (y : Data 202) : Prop :=
  (∀ q : Fin 202, 181 ≤ q.val → q ≠ t → q ≠ u → q ≠ head → q ≠ frontier → q ≠ L → q ≠ k →
    y.regs q = y₀.regs q) ∧
  F₀ ≤ y.regs frontier ∧ y.regs frontier ≤ F₀ + kk * B ∧
  y.regs L = ((S.take kk).filterMap (permGL s X)).length ∧
  (∃ v : ℕ → ℕ, ChainAt y.mem ((S.take kk).filterMap (permGL s X)).length (y.regs head) v
      (y.regs frontier) ∧
    ∀ (l : ℕ) (hl : l < ((S.take kk).filterMap (permGL s X)).length),
      IntMatTableAt w y.mem (v l) ((S.take kk).filterMap (permGL s X))[l].1 (y.regs frontier)) ∧
  (∀ a < F₀, y.mem a = y₀.mem a)

set_option maxHeartbeats 2000000 in
/-- **One permutation.** -/
theorem genBody_exec {w : ℕ} (hw : 2 ≤ w) (y₀ : Data 202) {n d : ℕ} {X : List (Vec n)}
    {s : Fin d → Vec n} {cv : Fin d → Fin X.length → ℚ} {S : List (Equiv.Perm (Fin X.length))}
    {SB CS PX PS F₀ β ℓ b : ℕ}
    (hsbr : y₀.regs sb = SB) (hcsr : y₀.regs cs = CS) (hpxr : y₀.regs px = PX)
    (hpSr : y₀.regs pS = PS) (hbeta : y₀.regs beta = radix w) (hhalf : y₀.regs half = w / 2)
    (hone : y₀.regs one = 1)
    (hs : VecListAt w y₀.mem SB s F₀) (hcs : VecListAt w y₀.mem CS cv F₀)
    (hX : VecListAt w y₀.mem PX X.get F₀) (hS : PermListAt w y₀.mem PS S F₀)
    (hcs_eq : ∀ i, cv i = pointCoeffs X (s i))
    (hXb : ∀ v ∈ X, ∀ i, ratBits (v i) ≤ β) (hXd : ∀ v ∈ X, ∀ i, ratDigits w (v i) ≤ ℓ)
    (hcb : ∀ i l, ratBits (cv i l) ≤ β) (hcd : ∀ i l, ratDigits w (cv i l) ≤ ℓ)
    (hsB : ∀ k l, (s k l).num.natAbs ≤ 2 ^ b ∧ (s k l).den ≤ 2 ^ b)
    (hYB : ∀ (π : Equiv.Perm (Fin X.length)) k l,
      ((∑ j, cv k j • X.get (π j)) l).num.natAbs ≤ 2 ^ b ∧
        ((∑ j, cv k j • X.get (π j)) l).den ≤ 2 ^ b)
    (hfit : Fits w (F₀ + S.length * genAlloc n X.length d β ℓ b)) (y : Data 202)
    (hy : GInv w y₀ s X S F₀ (genAlloc n X.length d β ℓ b) (y.regs k) y)
    (hlt : y.regs k < S.length) :
    ∃ z, ExecWithin w genBody y z (genTime n X.length d β ℓ b) ∧
      GInv w y₀ s X S F₀ (genAlloc n X.length d β ℓ b) (y.regs k + 1) z ∧
      z.regs k = y.regs k + 1 := by
  obtain ⟨kk, hkk⟩ : ∃ v, y.regs k = v := ⟨_, rfl⟩
  rw [hkk] at hy hlt ⊢
  obtain ⟨hregs, hF0, hF1, hL, ⟨v, hch, hmat⟩, hmem⟩ := hy
  obtain ⟨F, hFr⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
  rw [hFr] at hF0 hF1 hch hmat
  obtain ⟨Hd, hHd⟩ : ∃ h, y.regs head = h := ⟨_, rfl⟩
  rw [hHd] at hch
  have r q (h₁ : 181 ≤ q.val) (h₂ : q ≠ t) (h₃ : q ≠ u) (h₄ : q ≠ head) (h₅ : q ≠ frontier)
      (h₆ : q ≠ L) (h₇ : q ≠ k) : y.regs q = y₀.regs q := hregs q h₁ h₂ h₃ h₄ h₅ h₆ h₇
  have r_sb : y.regs sb = SB := by rw [r sb (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide), hsbr]
  have r_cs : y.regs cs = CS := by rw [r cs (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide), hcsr]
  have r_px : y.regs px = PX := by rw [r px (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide), hpxr]
  have r_pS : y.regs pS = PS := by rw [r pS (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide), hpSr]
  have r_beta : y.regs beta = radix w := by rw [r beta (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide), hbeta]
  have r_half : y.regs half = w / 2 := by rw [r half (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide), hhalf]
  have r_one : y.regs one = 1 := by rw [r one (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide), hone]
  have hiA : (kk + 1) * genAlloc n X.length d β ℓ b ≤ S.length * genAlloc n X.length d β ℓ b :=
    Nat.mul_le_mul_right _ hlt
  have hsA : (kk + 1) * genAlloc n X.length d β ℓ b =
      kk * genAlloc n X.length d β ℓ b + genAlloc n X.length d β ℓ b := Nat.succ_mul _ _
  have hga : genAlloc n X.length d β ℓ b = PermGLW.alloc n X.length d β ℓ b + 2 := rfl
  have hSb : PS + 1 + S.length ≤ F₀ := hS.1
  obtain ⟨Pk, hPk⟩ : ∃ v, y₀.mem (PS + 1 + kk) = v := ⟨_, rfl⟩
  have c₁ : y.mem (PS + 1 + kk) = Pk := by rw [hmem _ (by omega), hPk]
  have hπ : PermAt w y₀.mem Pk S[kk] F₀ := by rw [← hPk]; exact hS.2.2 kk hlt
  have hf₁ : Fits w (PS + 1) := hfit.of_le (by omega)
  have hf₂ : Fits w (PS + 1 + kk) := hfit.of_le (by omega)
  unfold genBody
  wram_exec [r_pS, r_one, hkk, c₁, r_sb, r_cs, r_px, r_beta, r_half, hFr]
  refine WP.name fun x₁ hx₁ => ?_
  obtain ⟨em₁, k₁, e₁, e₂, e₃, e₄, e₅, e₆, e₇⟩ : x₁.mem = y.mem ∧
      (∀ q : Fin 202, 181 ≤ q.val → q ≠ t → x₁.regs q = y.regs q) ∧ x₁.regs pPs = SB ∧
      x₁.regs pPcs = CS ∧ x₁.regs pPx = PX ∧ x₁.regs pPp = Pk ∧ x₁.regs pBeta = radix w ∧
      x₁.regs pHalf = w / 2 ∧ x₁.regs pFrontier = F := by
    subst hx₁
    exact ⟨rfl, fun q hq h₁ => by
      have n₁ : q ≠ pPs := RatVec.fin_ne_of_lt hq (by decide)
      have n₂ : q ≠ pPcs := RatVec.fin_ne_of_lt hq (by decide)
      have n₃ : q ≠ pPx := RatVec.fin_ne_of_lt hq (by decide)
      have n₄ : q ≠ pPp := RatVec.fin_ne_of_lt hq (by decide)
      have n₅ : q ≠ pBeta := RatVec.fin_ne_of_lt hq (by decide)
      have n₆ : q ≠ pHalf := RatVec.fin_ne_of_lt hq (by decide)
      have n₇ : q ≠ pFrontier := RatVec.fin_ne_of_lt hq (by decide)
      wram_simp, by wram_simp [r_sb], by wram_simp [r_cs], by wram_simp [r_px], by wram_simp,
      by wram_simp [r_beta], by wram_simp [r_half], by wram_simp [hFr]⟩
  clear hx₁
  have hM₁ : ∀ a < F₀, x₁.mem a = y₀.mem a := fun a ha => by rw [em₁, hmem a ha]
  wram_call (PermGLW.exec hw (x₁.comap (natBank (k := 181) (n := 202) (by norm_num)))
      (X := X) (s := s) (cs := cv) (π := S[kk]) (f := F) (β := β) (ℓ := ℓ) (b := b)
      (by show x₁.regs pBeta = radix w; exact e₅) (by show x₁.regs pHalf = w / 2; exact e₆)
      (by show x₁.regs pFrontier = F; exact e₇)
      (by show VecListAt w x₁.mem (x₁.regs pPs) s F; rw [e₁]
          exact (hs.mono_mem hM₁).mono_cosets hF0)
      (by show VecListAt w x₁.mem (x₁.regs pPcs) cv F; rw [e₂]
          exact (hcs.mono_mem hM₁).mono_cosets hF0)
      (by show VecListAt w x₁.mem (x₁.regs pPx) X.get F; rw [e₃]
          exact (hX.mono_mem hM₁).mono_cosets hF0)
      (by show PermAt w x₁.mem (x₁.regs pPp) S[kk] F; rw [e₄]
          exact (hπ.mono_mem hM₁).mono hF0)
      hXb hXd hcb hcd hsB (hYB S[kk]) (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₁ ⟨⟨hfl₁, hres₁, hlo₁, hhi₁, hmem₁, -, -, -, -, -, -⟩,
      hout₁⟩
  have hcsf : (fun k => ∑ j, cv k j • X.get (S[kk] j)) =
      fun k => ∑ j, pointCoeffs X (s k) j • X.get (S[kk] j) := by
    funext k'; rw [hcs_eq k']
  have hpg : relGL s (fun k => ∑ j, cv k j • X.get (S[kk] j)) = permGL s X S[kk] := by
    rw [hcsf, permGL_eq_relGL]
  rw [hpg] at hfl₁ hres₁
  have hfl₁' : y₁.regs pFlag = if (permGL s X S[kk]).isSome then 1 else 0 := hfl₁
  obtain ⟨F₁, hF₁⟩ : ∃ v, y₁.regs pFrontier = v := ⟨_, rfl⟩
  obtain ⟨Rg, hRg⟩ : ∃ v, y₁.regs pRes = v := ⟨_, rfl⟩
  have hres₁' : ∀ g, permGL s X S[kk] = some g → IntMatTableAt w y₁.mem Rg g.1 F₁ := by
    intro g hg
    have := hres₁ g hg
    rw [show y₁.regs (natBank _ PermGLW.res) = y₁.regs pRes from rfl, hRg,
      show y₁.regs (natBank _ PermGLW.frontier) = y₁.regs pFrontier from rfl, hF₁] at this
    exact this
  have hlo₁' : F ≤ F₁ := hF₁ ▸ hlo₁
  have hhi₁' : F₁ ≤ F + PermGLW.alloc n X.length d β ℓ b := hF₁ ▸ hhi₁
  have o₁ : ∀ q : Fin 202, 181 ≤ q.val → y₁.regs q = x₁.regs q := fun q hq =>
    hout₁ q (natBank_ne _ (by omega))
  have m₁ : ∀ a < F, y₁.mem a = y.mem a := fun a ha => by rw [hmem₁ a ha, em₁]
  have y₁one : y₁.regs one = 1 := by rw [o₁ one (by decide), k₁ one (by decide) (by decide), r_one]
  have y₁head : y₁.regs head = Hd := by
    rw [o₁ head (by decide), k₁ head (by decide) (by decide), hHd]
  have y₁L : y₁.regs L = ((S.take kk).filterMap (permGL s X)).length := by
    rw [o₁ L (by decide), k₁ L (by decide) (by decide), hL]
  have y₁k : y₁.regs k = kk := by rw [o₁ k (by decide), k₁ k (by decide) (by decide), hkk]
  have hstep := filterMap_take_succ (permGL s X) S hlt
  have hfk : Fits w (kk + 1) := hfit.of_le (by
    have : kk + 1 ≤ (kk + 1) * genAlloc n X.length d β ℓ b :=
      Nat.le_mul_of_pos_right _ (by rw [hga]; omega)
    omega)
  rcases hgk : permGL s X S[kk] with _ | g
  · -- no matrix: the chain is unchanged
    have hfl0 : y₁.regs pFlag = 0 := by rw [hfl₁', hgk]; rfl
    rw [hgk] at hstep
    simp only [Option.toList_none, List.append_nil] at hstep
    wram_exec [hF₁, hRg, hfl0, y₁one, y₁L, y₁k]
    refine ⟨by unfold genTime; omega, ⟨fun q h₁ h₂ h₃ h₄ h₅ h₆ h₇ => ?_, by wram_simp; omega,
      by wram_simp; omega, by wram_simp [hstep], ?_, fun a ha => ?_⟩, by wram_simp⟩
    · wram_simp
      rw [o₁ q h₁, k₁ q h₁ h₂, r q h₁ h₂ h₃ h₄ h₅ h₆ h₇]
    · rw [hstep]
      refine ⟨v, ?_, fun l hl => ?_⟩
      · wram_simp [y₁head]
        exact (hch.mono_mem fun a ha => m₁ a ha).mono hlo₁'
      · wram_simp
        exact ((hmat l hl).mono_mem fun a ha => m₁ a ha).mono hlo₁'
    · wram_simp
      rw [m₁ a (by omega), hmem a ha]
  · -- a matrix: pushed onto the chain
    have hfl1 : y₁.regs pFlag = 1 := by rw [hfl₁', hgk]; rfl
    rw [hgk] at hstep
    simp only [Option.toList_some] at hstep
    have hR := hres₁' g hgk
    have hfF₁ : Fits w (F₁ + 1 + 1) := hfit.of_le (by omega)
    have hfL : Fits w (((S.take kk).filterMap (permGL s X)).length + 1) := hfit.of_le (by
      have h₁ := List.length_filterMap_le (permGL s X) (S.take kk)
      have h₂ : (S.take kk).length ≤ kk := List.length_take_le _ _
      have : kk + 1 ≤ (kk + 1) * genAlloc n X.length d β ℓ b :=
        Nat.le_mul_of_pos_right _ (by rw [hga]; omega)
      omega)
    wram_exec [hF₁, hRg, hfl1, y₁one, y₁L, y₁k, y₁head]
    refine ⟨by unfold genTime; omega, ⟨fun q h₁ h₂ h₃ h₄ h₅ h₆ h₇ => ?_, by wram_simp; omega,
      by wram_simp; omega, by wram_simp [hstep]; simp, ?_, fun a ha => ?_⟩, by wram_simp⟩
    · wram_simp
      rw [o₁ q h₁, k₁ q h₁ h₂, r q h₁ h₂ h₃ h₄ h₅ h₆ h₇]
    · rw [hstep]
      refine ⟨Function.update v ((S.take kk).filterMap (permGL s X)).length Rg, ?_,
        fun l hl => ?_⟩
      · wram_simp
        rw [List.length_append, List.length_singleton]
        exact ChainAt.push (G := F₁) hch hlo₁' (fun a ha => by
          rw [upd_lt (show a < F₁ + 1 by omega), upd_lt (show a < F₁ by omega), m₁ a ha])
          (by rw [Function.update_of_ne (by omega), Function.update_self])
          (by rw [Function.update_self]) (by omega)
      · wram_simp
        rw [List.length_append, List.length_singleton] at hl
        rcases Nat.lt_succ_iff_lt_or_eq.1 hl with hl' | hl'
        · rw [Function.update_of_ne (by omega), List.getElem_append_left hl']
          refine ((hmat l hl').mono_mem fun a ha => ?_).mono (by omega)
          rw [upd_lt (show a < F₁ + 1 by omega), upd_lt (show a < F₁ by omega), m₁ a ha]
        · subst hl'
          rw [Function.update_self, List.getElem_append_right (le_refl _)]
          simp only [Nat.sub_self, List.getElem_singleton]
          refine (hR.mono_mem fun a ha => ?_).mono (by omega)
          rw [upd_lt (show a < F₁ + 1 by omega), upd_lt ha]
    · wram_simp
      rw [m₁ a (by omega), hmem a ha]

set_option maxHeartbeats 8000000 in
/-- **The coset of a point bijection over a basis, on the word RAM.** For points `X` at `px`,
`X'` at `px2`, a basis `sl` at `sb` (`VecListAt`), a bijection `σ` at `psg` (`FinEquivAt`) and
permutations `S` at `pS` (`PermListAt`) below the frontier `f`, with the size bounds `β₁` (bits of
`X` and `sl`, for the coordinates), `β`, `ℓ` (bits and digits of the points and of the
coordinates `pointCoeffs X (sl i)`, for the images) and `b` (bits of `sl` and of the images of
`sl` under the permutations, for `RelGLW`), the program leaves in `res` the compact coset
`⟨|sl|, sl, pointMap X X' σ ∘ sl, S.filterMap (permGL sl X)⟩` (`CosetAt`; the basis is shared).
Memory below `f` and the input registers are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 202) {n n' : ℕ} {X : List (Vec n)}
    {X' : List (Vec n')} {sl : List (Vec n)} {σ : Fin X.length ≃ Fin X'.length}
    {S : List (Equiv.Perm (Fin X.length))} {f β₁ β ℓ b : ℕ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hpx : VecListAt w x.mem (x.regs px) X.get f)
    (hpx2 : VecListAt w x.mem (x.regs px2) X'.get f)
    (hpsg : FinEquivAt w x.mem (x.regs psg) σ f) (hpS : PermListAt w x.mem (x.regs pS) S f)
    (hsb : VecListAt w x.mem (x.regs sb) sl.get f)
    (hXb₁ : ∀ v ∈ X, ∀ j, ratBits (v j) ≤ β₁) (hsb₁ : ∀ v ∈ sl, ∀ j, ratBits (v j) ≤ β₁)
    (hXb : ∀ v ∈ X, ∀ j, ratBits (v j) ≤ β) (hXd : ∀ v ∈ X, ∀ j, ratDigits w (v j) ≤ ℓ)
    (hX'b : ∀ v ∈ X', ∀ j, ratBits (v j) ≤ β) (hX'd : ∀ v ∈ X', ∀ j, ratDigits w (v j) ≤ ℓ)
    (hcb : ∀ i j, ratBits (pointCoeffs X (sl.get i) j) ≤ β)
    (hcd : ∀ i j, ratDigits w (pointCoeffs X (sl.get i) j) ≤ ℓ)
    (hsB : ∀ i l, (sl.get i l).num.natAbs ≤ 2 ^ b ∧ (sl.get i l).den ≤ 2 ^ b)
    (hYB : ∀ (π : Equiv.Perm (Fin X.length)) i l,
      ((∑ j, pointCoeffs X (sl.get i) j • X.get (π j)) l).num.natAbs ≤ 2 ^ b ∧
        ((∑ j, pointCoeffs X (sl.get i) j • X.get (π j)) l).den ≤ 2 ^ b)
    (hfit : Fits w (f + alloc n n' X.length sl.length S.length β₁ β ℓ b)) :
    ∃ y, ExecWithin w program x y (time n n' X.length sl.length S.length β₁ β ℓ b) ∧
      CosetAt w y.mem (y.regs res) ⟨sl.length, sl.get, fun i => pointMap X X' σ (sl.get i),
        S.filterMap (permGL sl.get X)⟩ (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc n n' X.length sl.length S.length β₁ β ℓ b ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs px = x.regs px ∧ y.regs px2 = x.regs px2 ∧
      y.regs psg = x.regs psg ∧ y.regs pS = x.regs pS ∧ y.regs sb = x.regs sb ∧
      y.regs beta = radix w ∧ y.regs half = w / 2 := by
  obtain ⟨PX, hPX⟩ : ∃ v, x.regs px = v := ⟨_, rfl⟩
  obtain ⟨PX2, hPX2⟩ : ∃ v, x.regs px2 = v := ⟨_, rfl⟩
  obtain ⟨PSG, hPSG⟩ : ∃ v, x.regs psg = v := ⟨_, rfl⟩
  obtain ⟨PS, hPS⟩ : ∃ v, x.regs pS = v := ⟨_, rfl⟩
  obtain ⟨SB, hSB⟩ : ∃ v, x.regs sb = v := ⟨_, rfl⟩
  rw [hPX] at hpx ⊢; rw [hPX2] at hpx2 ⊢; rw [hPSG] at hpsg ⊢; rw [hPS] at hpS ⊢
  rw [hSB] at hsb ⊢
  have hal : alloc n n' X.length sl.length S.length β₁ β ℓ b =
      CoeffsW.alloc n X.length β₁ sl.length + PointImagesW.alloc n' X.length sl.length β ℓ +
      S.length * genAlloc n X.length sl.length β ℓ b + S.length + 10 := rfl
  rw [hal] at hfit ⊢
  have h1 : Fits w 1 := fits_one (by omega)
  have h2 : Fits w 2 := (fits_self w).of_le hw
  have hSl : x.mem PS = S.length := hpS.2.1
  have hsl : x.mem SB = sl.length := hsb.2.1
  have hPSf : PS < f := by have := hpS.1; omega
  have hSBf : SB < f := by have := hsb.1; omega
  unfold program
  -- 1. the coordinates
  wram_exec [hPX, hSB, hbeta, hhalf, hf]
  refine WP.name fun x₁ hx₁ => ?_
  obtain ⟨em₁, k₁, e₁, e₂, e₃, e₄, e₅, x₁one, x₁two⟩ : x₁.mem = x.mem ∧
      (∀ q : Fin 202, 181 ≤ q.val → q ≠ one → q ≠ two → x₁.regs q = x.regs q) ∧
      x₁.regs cPx = PX ∧ x₁.regs cPs = SB ∧ x₁.regs cBeta = radix w ∧ x₁.regs cHalf = w / 2 ∧
      x₁.regs cFrontier = f ∧ x₁.regs one = 1 ∧ x₁.regs two = 2 := by
    subst hx₁
    exact ⟨rfl, fun q hq h₁ h₂ => by
      have n₁ : q ≠ cPx := RatVec.fin_ne_of_lt hq (by decide)
      have n₂ : q ≠ cPs := RatVec.fin_ne_of_lt hq (by decide)
      have n₃ : q ≠ cBeta := RatVec.fin_ne_of_lt hq (by decide)
      have n₄ : q ≠ cHalf := RatVec.fin_ne_of_lt hq (by decide)
      have n₅ : q ≠ cFrontier := RatVec.fin_ne_of_lt hq (by decide)
      wram_simp, by wram_simp [hPX], by wram_simp [hSB], by wram_simp [hbeta],
      by wram_simp [hhalf], by wram_simp [hf], by wram_simp, by wram_simp⟩
  clear hx₁
  wram_call (CoeffsW.exec hw (x₁.comap (natBank (k := 152) (n := 202) (by norm_num)))
      (X := X) (B := sl) (f := f) (β := β₁)
      (by show x₁.regs cBeta = radix w; exact e₃) (by show x₁.regs cHalf = w / 2; exact e₄)
      (by show x₁.regs cFrontier = f; exact e₅)
      (by show VecListAt w x₁.mem (x₁.regs cPx) X.get f; rw [em₁, e₁]; exact hpx)
      (by show VecListAt w x₁.mem (x₁.regs cPs) sl.get f; rw [em₁, e₂]; exact hsb)
      hXb₁ hsb₁ (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₁ ⟨⟨hcs₁, hlo₁, hhi₁, hmem₁, -, -, -, -⟩, hout₁⟩
  obtain ⟨CS, hCS⟩ : ∃ v, y₁.regs cRes = v := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁⟩ : ∃ v, y₁.regs cFrontier = v := ⟨_, rfl⟩
  have hcs₁' : VecListAt w y₁.mem CS (fun i => pointCoeffs X (sl.get i)) F₁ := by
    have := hcs₁
    rw [show y₁.regs (natBank _ CoeffsW.res) = y₁.regs cRes from rfl, hCS,
      show y₁.regs (natBank _ CoeffsW.frontier) = y₁.regs cFrontier from rfl, hF₁] at this
    exact this
  have hlo₁' : f ≤ F₁ := hF₁ ▸ hlo₁
  have hhi₁' : F₁ ≤ f + CoeffsW.alloc n X.length β₁ sl.length := hF₁ ▸ hhi₁
  have o₁ : ∀ q : Fin 202, 181 ≤ q.val → y₁.regs q = x₁.regs q := fun q hq =>
    hout₁ q (natBank_ne _ (by omega))
  have m₁ : ∀ a < f, y₁.mem a = x.mem a := fun a ha => by rw [hmem₁ a ha, em₁]
  have k₁' : ∀ q : Fin 202, 181 ≤ q.val → q ≠ one → q ≠ two → y₁.regs q = x.regs q :=
    fun q hq h₁ h₂ => by rw [o₁ q hq, k₁ q hq h₁ h₂]
  have y₁px2 : y₁.regs px2 = PX2 := by rw [k₁' px2 (by decide) (by decide) (by decide), hPX2]
  have y₁psg : y₁.regs psg = PSG := by rw [k₁' psg (by decide) (by decide) (by decide), hPSG]
  have y₁beta : y₁.regs beta = radix w := by
    rw [k₁' beta (by decide) (by decide) (by decide), hbeta]
  have y₁half : y₁.regs half = w / 2 := by rw [k₁' half (by decide) (by decide) (by decide), hhalf]
  -- 2. the representative images
  wram_exec [hCS, hF₁, y₁px2, y₁psg, y₁beta, y₁half]
  refine WP.name fun x₂ hx₂ => ?_
  obtain ⟨em₂, k₂, e₆, e₇, e₈, e₉, e₁₀, e₁₁, x₂cs⟩ : x₂.mem = y₁.mem ∧
      (∀ q : Fin 202, 181 ≤ q.val → q ≠ cs → q ≠ frontier → x₂.regs q = y₁.regs q) ∧
      x₂.regs iPcs = CS ∧ x₂.regs iPy = PX2 ∧ x₂.regs iPt = PSG ∧ x₂.regs iBeta = radix w ∧
      x₂.regs iHalf = w / 2 ∧ x₂.regs iFrontier = F₁ ∧ x₂.regs cs = CS := by
    subst hx₂
    exact ⟨rfl, fun q hq h₁ h₂ => by
      have n₁ : q ≠ iPcs := RatVec.fin_ne_of_lt hq (by decide)
      have n₂ : q ≠ iPy := RatVec.fin_ne_of_lt hq (by decide)
      have n₃ : q ≠ iPt := RatVec.fin_ne_of_lt hq (by decide)
      have n₄ : q ≠ iBeta := RatVec.fin_ne_of_lt hq (by decide)
      have n₅ : q ≠ iHalf := RatVec.fin_ne_of_lt hq (by decide)
      have n₆ : q ≠ iFrontier := RatVec.fin_ne_of_lt hq (by decide)
      wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp,
      by wram_simp, by wram_simp⟩
  clear hx₂
  obtain ⟨hsg₁, hsg₂, hsg₃⟩ := hpsg
  wram_call (PointImagesW.exec hw (x₂.comap (natBank (k := 124) (n := 202) (by norm_num)))
      (Y := X') (τ := ⇑σ) (cs := fun i => pointCoeffs X (sl.get i)) (f := F₁) (β := β) (ℓ := ℓ)
      (by show x₂.regs iBeta = radix w; exact e₉) (by show x₂.regs iHalf = w / 2; exact e₁₀)
      (by show x₂.regs iFrontier = F₁; exact e₁₁)
      (by show VecListAt w x₂.mem (x₂.regs iPcs) _ F₁; rw [em₂, e₆]; exact hcs₁')
      (by
        show VecListAt w x₂.mem (x₂.regs iPy) X'.get F₁
        rw [em₂, e₇]; exact (hpx2.mono_mem fun a ha => m₁ a ha).mono_cosets hlo₁')
      (by show x₂.mem (x₂.regs iPt) = X.length; rw [em₂, e₈, m₁ _ (by omega)]; exact hsg₂)
      (by show x₂.regs iPt + 1 + X.length ≤ F₁; rw [e₈]; omega)
      (fun l => by
        show x₂.mem (x₂.regs iPt + 1 + l) = _
        rw [em₂, e₈, m₁ _ (by have := l.2; omega)]; exact hsg₃ l)
      hX'b hX'd hcb hcd (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₂ ⟨⟨hrp₂, hlo₂, hhi₂, hmem₂, -, -, -, -, -⟩, hout₂⟩
  obtain ⟨RP, hRP⟩ : ∃ v, y₂.regs iRes = v := ⟨_, rfl⟩
  obtain ⟨F₂, hF₂⟩ : ∃ v, y₂.regs iFrontier = v := ⟨_, rfl⟩
  have hrp₂' : VecListAt w y₂.mem RP (fun i => pointMap X X' σ (sl.get i)) F₂ := by
    have := hrp₂
    rw [show y₂.regs (natBank _ PointImagesW.res) = y₂.regs iRes from rfl, hRP,
      show y₂.regs (natBank _ PointImagesW.frontier) = y₂.regs iFrontier from rfl, hF₂] at this
    exact this
  have hlo₂' : F₁ ≤ F₂ := hF₂ ▸ hlo₂
  have hhi₂' : F₂ ≤ F₁ + PointImagesW.alloc n' X.length sl.length β ℓ := hF₂ ▸ hhi₂
  have o₂ : ∀ q : Fin 202, 181 ≤ q.val → y₂.regs q = x₂.regs q := fun q hq =>
    hout₂ q (natBank_ne _ (by omega))
  have m₂ : ∀ a < F₁, y₂.mem a = y₁.mem a := fun a ha => by rw [hmem₂ a ha, em₂]
  have m₁₂ : ∀ a < f, y₂.mem a = x.mem a := fun a ha => by rw [m₂ a (by omega), m₁ a ha]
  have k₂' : ∀ q : Fin 202, 181 ≤ q.val → q ≠ one → q ≠ two → q ≠ cs → q ≠ frontier →
      y₂.regs q = x.regs q := fun q hq h₁ h₂ h₃ h₄ => by
    rw [o₂ q hq, k₂ q hq h₃ h₄, k₁' q hq h₁ h₂]
  have y₂pS : y₂.regs pS = PS := by
    rw [k₂' pS (by decide) (by decide) (by decide) (by decide) (by decide), hPS]
  have hm₂PS : y₂.mem PS = S.length := by rw [m₁₂ PS hPSf, hSl]
  -- 3. the generators
  wram_exec [hRP, hF₂, y₂pS, hm₂PS]
  refine WP.name fun x₃ hx₃ => ?_
  obtain ⟨em₃, k₃, x₃rp, x₃fr, x₃mS, x₃k, x₃L, x₃head⟩ : x₃.mem = y₂.mem ∧
      (∀ q : Fin 202, 181 ≤ q.val → q ≠ rp → q ≠ frontier → q ≠ mS → q ≠ k → q ≠ L →
        q ≠ head → x₃.regs q = y₂.regs q) ∧
      x₃.regs rp = RP ∧ x₃.regs frontier = F₂ ∧ x₃.regs mS = S.length ∧ x₃.regs k = 0 ∧
      x₃.regs L = 0 ∧ x₃.regs head = 0 := by
    subst hx₃
    exact ⟨rfl, fun q hq h₁ h₂ h₃ h₄ h₅ h₆ => by wram_simp, by wram_simp, by wram_simp,
      by wram_simp, by wram_simp, by wram_simp, by wram_simp⟩
  clear hx₃
  have hreg₃ : ∀ q : Fin 202, 181 ≤ q.val → q ≠ rp → q ≠ frontier → q ≠ mS → q ≠ k → q ≠ L →
      q ≠ head → q ≠ one → q ≠ two → q ≠ cs → x₃.regs q = x.regs q :=
    fun q hq h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ => by rw [k₃ q hq h₁ h₂ h₃ h₄ h₅ h₆, k₂' q hq h₇ h₈ h₉ h₂]
  have x₃sb : x₃.regs sb = SB := by
    rw [hreg₃ sb (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide), hSB]
  have x₃cs : x₃.regs cs = CS := by
    rw [k₃ cs (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), o₂ cs (by decide), x₂cs]
  have x₃px : x₃.regs px = PX := by
    rw [hreg₃ px (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide), hPX]
  have x₃pS : x₃.regs pS = PS := by
    rw [hreg₃ pS (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide), hPS]
  have x₃beta : x₃.regs beta = radix w := by
    rw [hreg₃ beta (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide), hbeta]
  have x₃half : x₃.regs half = w / 2 := by
    rw [hreg₃ half (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide), hhalf]
  have x₃one : x₃.regs one = 1 := by
    rw [k₃ one (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), o₂ one (by decide), k₂ one (by decide) (by decide) (by decide), o₁ one
      (by decide), x₁one]
  have hM₃ : ∀ a < F₁, x₃.mem a = y₁.mem a := fun a ha => by rw [em₃, m₂ a ha]
  have hM₃f : ∀ a < f, x₃.mem a = x.mem a := fun a ha => by rw [em₃, m₁₂ a ha]
  obtain ⟨y₃, hrun₃, hI₃, -⟩ := ExecWithin.loop_count (index := k) (limit := mS) (N := S.length)
    (T := genTime n X.length sl.length β ℓ b) (body := genBody)
    (GInv w x₃ sl.get X S F₂ (genAlloc n X.length sl.length β ℓ b))
    (fun y hy => by
      rw [hy.1 mS (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide), x₃mS])
    (genBody_exec hw x₃ (cv := fun i => pointCoeffs X (sl.get i)) x₃sb x₃cs x₃px x₃pS x₃beta
      x₃half x₃one
      ((hsb.mono_mem fun a ha => hM₃f a ha).mono_cosets (by omega))
      ((hcs₁'.mono_mem fun a ha => hM₃ a ha).mono_cosets (by omega))
      ((hpx.mono_mem fun a ha => hM₃f a ha).mono_cosets (by omega))
      ((hpS.mono_mem fun a ha => hM₃f a ha).mono (by omega))
      (fun i => rfl) hXb hXd hcb hcd hsB hYB (hfit.of_le (by omega)))
    (by rw [x₃k]; omega)
    (by
      rw [x₃k]
      refine ⟨fun _ _ _ _ _ _ _ _ => rfl, by rw [x₃fr], by rw [x₃fr]; simp, by
        rw [x₃L]; simp, ⟨fun _ => 0, ?_, fun l hl => absurd hl (by simp)⟩, fun _ _ => rfl⟩
      simp only [List.take_zero, List.filterMap_nil, List.length_nil]
      trivial)
  rw [x₃k, Nat.sub_zero] at hrun₃
  refine WP.of_execWithin hrun₃ ?_
  obtain ⟨hR₄, hlo₄, hhi₄, hL₄, ⟨v, hch₄, hmat₄⟩, hmem₄⟩ := hI₃
  rw [List.take_length] at hL₄ hch₄ hmat₄
  obtain ⟨F₄, hF₄⟩ : ∃ v, y₃.regs frontier = v := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ v, y₃.regs head = v := ⟨_, rfl⟩
  rw [hF₄] at hlo₄ hhi₄ hch₄ hmat₄
  rw [hH] at hch₄
  set gens := S.filterMap (permGL sl.get X) with hgens
  have r₄ q (h₁ : 181 ≤ q.val) (h₂ : q ≠ t) (h₃ : q ≠ u) (h₄ : q ≠ head) (h₅ : q ≠ frontier)
      (h₆ : q ≠ L) (h₇ : q ≠ k) : y₃.regs q = x₃.regs q := hR₄ q h₁ h₂ h₃ h₄ h₅ h₆ h₇
  have y₃one : y₃.regs one = 1 := by rw [r₄ one (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide), x₃one]
  have hgl : gens.length ≤ S.length := List.length_filterMap_le _ _
  have hfF4 : Fits w (F₄ + 1) := hfit.of_le (by omega)
  wram_exec [hF₄, hL₄, y₃one, hH]
  refine WP.name fun x₅ hx₅ => ?_
  obtain ⟨hm₅, k₅, x₅hd, x₅cnt, x₅fr, x₅gq⟩ : x₅.mem = Function.update y₃.mem F₄ gens.length ∧
      (∀ q : Fin 202, 181 ≤ q.val → q ≠ gq → q ≠ t → q ≠ frontier → x₅.regs q = y₃.regs q) ∧
      x₅.regs hHd = H ∧ x₅.regs hCnt = gens.length ∧ x₅.regs hFrontier = F₄ + 1 ∧
      x₅.regs gq = F₄ := by
    subst hx₅
    exact ⟨by wram_simp, fun q hq h₁ h₂ h₃ => by
      have n₁ : q ≠ hHd := RatVec.fin_ne_of_lt hq (by decide)
      have n₂ : q ≠ hCnt := RatVec.fin_ne_of_lt hq (by decide)
      have n₃ : q ≠ hFrontier := RatVec.fin_ne_of_lt hq (by decide)
      wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp⟩
  clear hx₅
  have hch₅ : ChainAt x₅.mem gens.length H v (F₄ + 1) := by
    rw [hm₅]
    exact (hch₄.mono_mem fun a ha => upd_lt ha).mono (by omega)
  wram_call (ChainToArray.exec_rename (natBank (k := 10) (n := 202) (by norm_num))
      (natBank_injective _) x₅ (v := v) (h := H) (N := gens.length) (f := F₄ + 1) x₅hd x₅cnt
      x₅fr hch₅ (hfit.of_le (by omega)))
    with y₅ ⟨hres₆, hfr₆, hcells₆, hmem₆, hout₆⟩
  have o₆ : ∀ q : Fin 202, 181 ≤ q.val → y₅.regs q = x₅.regs q := fun q hq =>
    hout₆ q (fun l => natBank_ne _ (by omega) l)
  have hfr₆' : y₅.regs hFrontier = F₄ + 1 + gens.length := hfr₆
  have hlow₆ : ∀ a < F₄, y₅.mem a = y₃.mem a := fun a ha => by
    rw [hmem₆ a (by omega), hm₅, upd_lt ha]
  -- registers for the record
  have hk₅ : ∀ q : Fin 202, 181 ≤ q.val → q ≠ gq → q ≠ t → q ≠ frontier → q ≠ u → q ≠ head →
      q ≠ L → q ≠ k → y₅.regs q = x₃.regs q := fun q hq h₁ h₂ h₃ h₄ h₅ h₆ h₇ => by
    rw [o₆ q hq, k₅ q hq h₁ h₂ h₃, r₄ q hq h₂ h₄ h₅ h₃ h₆ h₇]
  have y₅sb : y₅.regs sb = SB := by
    rw [hk₅ sb (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), x₃sb]
  have y₅rp : y₅.regs rp = RP := by
    rw [hk₅ rp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), x₃rp]
  have y₅gq : y₅.regs gq = F₄ := by rw [o₆ gq (by decide), x₅gq]
  have y₅one : y₅.regs one = 1 := by
    rw [hk₅ one (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), x₃one]
  have hmSB : y₅.mem SB = sl.length := by
    rw [hlow₆ SB (by omega), hmem₄ SB (by omega), hM₃f SB hSBf, hsl]
  have hfP : Fits w (F₄ + 1 + gens.length + 1 + 1 + 1 + 1) := hfit.of_le (by omega)
  refine WP.mono (Q := fun Y tt => tt ≤ 13 ∧ Y.regs res = F₄ + 1 + gens.length ∧
    Y.regs frontier = F₄ + 1 + gens.length + 1 + 1 + 1 + 1 ∧
    (∀ q : Fin 202, 181 ≤ q.val → q ≠ res → q ≠ t → q ≠ frontier → q ≠ dd →
      Y.regs q = y₅.regs q) ∧
    Y.mem = Function.update (Function.update (Function.update (Function.update y₅.mem
      (F₄ + 1 + gens.length) sl.length) (F₄ + 1 + gens.length + 1) SB)
      (F₄ + 1 + gens.length + 1 + 1) RP) (F₄ + 1 + gens.length + 1 + 1 + 1) F₄) ?_
    (fun Y tt h => ?_)
  · wram_exec [hfr₆', y₅sb, hmSB, y₅one, y₅rp, y₅gq]
    exact ⟨by wram_simp, by wram_simp, fun q h₁ h₂ h₃ h₄ h₅ => by wram_simp, by wram_simp⟩
  · obtain ⟨ht, hres, hfr, hR, hM⟩ := h
    have hP : ∀ a < F₄ + 1 + gens.length, Y.mem a = y₅.mem a := fun a ha => by
      rw [hM, upd_lt (show a < F₄ + 1 + gens.length + 1 + 1 + 1 by omega),
        upd_lt (show a < F₄ + 1 + gens.length + 1 + 1 by omega),
        upd_lt (show a < F₄ + 1 + gens.length + 1 by omega), upd_lt ha]
    have hlowY : ∀ a < F₄, Y.mem a = y₃.mem a := fun a ha => by
      rw [hP a (by omega), hlow₆ a ha]
    have hT : time n n' X.length sl.length S.length β₁ β ℓ b = CoeffsW.time n X.length β₁ sl.length +
        PointImagesW.time n' X.length sl.length β ℓ +
        S.length * (genTime n X.length sl.length β ℓ b + 2) + ChainToArray.time S.length + 60 :=
      rfl
    have hCT : ChainToArray.time gens.length ≤ ChainToArray.time S.length := by
      unfold ChainToArray.time; omega
    refine ⟨by rw [hT]; omega, ?_, by rw [hfr]; omega, by rw [hfr]; omega, fun a ha => ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_⟩
    · rw [hres, hfr]
      refine ⟨by omega, ?_, ?_, ?_, ?_⟩
      · rw [hM, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), Function.update_self]
      · have c1 : Y.mem (F₄ + 1 + gens.length + 1) = SB := by
          rw [hM, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_self]
        rw [c1]
        exact (hsb.mono_mem fun a ha => by
          rw [hlowY a (by omega), hmem₄ a (by omega), hM₃f a ha]).mono_cosets (by omega)
      · have c2 : Y.mem (F₄ + 1 + gens.length + 2) = RP := by
          rw [hM, Function.update_of_ne (by omega),
            show F₄ + 1 + gens.length + 2 = F₄ + 1 + gens.length + 1 + 1 by omega,
            Function.update_self]
        rw [c2]
        exact (hrp₂'.mono_mem fun a ha => by
          rw [hlowY a (by omega), hmem₄ a (by omega), em₃]).mono_cosets (by omega)
      · have c3 : Y.mem (F₄ + 1 + gens.length + 3) = F₄ := by
          rw [hM, show F₄ + 1 + gens.length + 3 = F₄ + 1 + gens.length + 1 + 1 + 1 by omega,
            Function.update_self]
        rw [c3]
        refine ⟨by show F₄ + 1 + gens.length ≤ _; omega, ?_, fun l hl => ?_⟩
        · rw [hP F₄ (by omega), hmem₆ F₄ (by omega), hm₅, Function.update_self]
        · have hl' : l < gens.length := hl
          rw [hP _ (by omega), hcells₆ l hl']
          exact ((hmat₄ l hl').mono_mem fun a ha => by rw [hlowY a ha]).mono (by omega)
    · rw [hlowY a (by omega), hmem₄ a (by omega), hM₃f a ha]
    · rw [hR px (by decide) (by decide) (by decide) (by decide) (by decide),
        hk₅ px (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide), x₃px]
    · rw [hR px2 (by decide) (by decide) (by decide) (by decide) (by decide),
        hk₅ px2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide), hreg₃ px2 (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hPX2]
    · rw [hR psg (by decide) (by decide) (by decide) (by decide) (by decide),
        hk₅ psg (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide), hreg₃ psg (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hPSG]
    · rw [hR pS (by decide) (by decide) (by decide) (by decide) (by decide),
        hk₅ pS (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide), x₃pS]
    · rw [hR sb (by decide) (by decide) (by decide) (by decide) (by decide), y₅sb]
    · rw [hR beta (by decide) (by decide) (by decide) (by decide) (by decide),
        hk₅ beta (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide), x₃beta]
    · rw [hR half (by decide) (by decide) (by decide) (by decide) (by decide),
        hk₅ half (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide), x₃half]

/-- **The coset of a point bijection over a basis, on renamed registers.** -/
theorem exec_rename {r w : ℕ} (g : Fin 202 → Fin r) (hg : g.Injective) (hw : 2 ≤ w) (x : Data r)
    {n n' : ℕ} {X : List (Vec n)} {X' : List (Vec n')} {sl : List (Vec n)}
    {σ : Fin X.length ≃ Fin X'.length} {S : List (Equiv.Perm (Fin X.length))} {f β₁ β ℓ b : ℕ}
    (hbeta : x.regs (g beta) = radix w) (hhalf : x.regs (g half) = w / 2)
    (hf : x.regs (g frontier) = f)
    (hpx : VecListAt w x.mem (x.regs (g px)) X.get f)
    (hpx2 : VecListAt w x.mem (x.regs (g px2)) X'.get f)
    (hpsg : FinEquivAt w x.mem (x.regs (g psg)) σ f)
    (hpS : PermListAt w x.mem (x.regs (g pS)) S f)
    (hsb : VecListAt w x.mem (x.regs (g sb)) sl.get f)
    (hXb₁ : ∀ v ∈ X, ∀ j, ratBits (v j) ≤ β₁) (hsb₁ : ∀ v ∈ sl, ∀ j, ratBits (v j) ≤ β₁)
    (hXb : ∀ v ∈ X, ∀ j, ratBits (v j) ≤ β) (hXd : ∀ v ∈ X, ∀ j, ratDigits w (v j) ≤ ℓ)
    (hX'b : ∀ v ∈ X', ∀ j, ratBits (v j) ≤ β) (hX'd : ∀ v ∈ X', ∀ j, ratDigits w (v j) ≤ ℓ)
    (hcb : ∀ i j, ratBits (pointCoeffs X (sl.get i) j) ≤ β)
    (hcd : ∀ i j, ratDigits w (pointCoeffs X (sl.get i) j) ≤ ℓ)
    (hsB : ∀ i l, (sl.get i l).num.natAbs ≤ 2 ^ b ∧ (sl.get i l).den ≤ 2 ^ b)
    (hYB : ∀ (π : Equiv.Perm (Fin X.length)) i l,
      ((∑ j, pointCoeffs X (sl.get i) j • X.get (π j)) l).num.natAbs ≤ 2 ^ b ∧
        ((∑ j, pointCoeffs X (sl.get i) j • X.get (π j)) l).den ≤ 2 ^ b)
    (hfit : Fits w (f + alloc n n' X.length sl.length S.length β₁ β ℓ b)) :
    ∃ y, ExecWithin w (program.rename g) x y
        (time n n' X.length sl.length S.length β₁ β ℓ b) ∧
      CosetAt w y.mem (y.regs (g res)) ⟨sl.length, sl.get,
        fun i => pointMap X X' σ (sl.get i), S.filterMap (permGL sl.get X)⟩
        (y.regs (g frontier)) ∧
      f ≤ y.regs (g frontier) ∧
      y.regs (g frontier) ≤ f + alloc n n' X.length sl.length S.length β₁ β ℓ b ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs (g px) = x.regs (g px) ∧
      y.regs (g px2) = x.regs (g px2) ∧ y.regs (g psg) = x.regs (g psg) ∧
      y.regs (g pS) = x.regs (g pS) ∧ y.regs (g sb) = x.regs (g sb) ∧
      y.regs (g beta) = radix w ∧ y.regs (g half) = w / 2 ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hbeta hhalf hf hpx hpx2 hpsg hpS hsb hXb₁
      hsb₁ hXb hXd hX'b hX'd hcb hcd hsB hYB hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, hframe⟩

end PointCosetTail

/-! ### Level F: heights for `pointCoset` -/

section PointCosetHeights

open Algorithm

variable {n : ℕ}

/-- The height bound `A² + A (A n + 1) H + 2` of the entries of `spanBasis` of `A` points of
dimension `n` with entries of height at most `H` (Lemma 1, `ht_spanBasis_le`). -/
def spanHt (A n H : ℕ) : ℕ := A * A + A * ((A * n + 1) * H) + 2

/-- The bit bound `2 (spanHt + H + 1)` of the points and of the basis (for `CoeffsW`). -/
def coeffBits (A n H : ℕ) : ℕ := 2 * (spanHt A n H + H + 1)

/-- The bit (and digit) bound of the points and of the coordinates of the basis (for the
images). -/
def imgBits (A n H : ℕ) : ℕ :=
  2 * (DichotomyW.coordBits n A (coeffBits A n H) + 1) + coeffBits A n H

/-- The bit bound of the basis and of its images under the permutations (for `RelGLW`). -/
def relBits (A n H : ℕ) : ℕ := spanHt A n H + 4 * imgBits A n H * A + 3

/-- The bit bound `coeffBits` covers the inputs. -/
theorem le_coeffBits (A n H : ℕ) : 2 * (H + 1) ≤ coeffBits A n H := by
  unfold coeffBits; omega

/-- The bit bound `coeffBits` covers the reference basis. -/
theorem spanHt_le_coeffBits (A n H : ℕ) : 2 * (spanHt A n H + 1) ≤ coeffBits A n H := by
  unfold coeffBits; omega

/-- The bit bound of the images covers `coeffBits`. -/
theorem coeffBits_le_imgBits (A n H : ℕ) : coeffBits A n H ≤ imgBits A n H := by
  unfold imgBits; omega

/-- **Heights of the reference basis** `spanBasis` of the points. -/
theorem ht_mem_spanBasis_le (O : SquareHNFOracle) {X : List (Vec n)} {H : ℕ}
    (hX : ∀ v ∈ X, ∀ j, ht (v j) ≤ H) {v : Vec n}
    (hv : v ∈ spanBasis O.toHNFOracle.toHermiteOracle X) (j : Fin n) :
    ht (v j) ≤ spanHt X.length n H :=
  ht_spanBasis_le O.toHNFOracle hX hv j

/-- **Bits of the coordinates** `pointCoeffs X u` of a vector `u` whose entries, and those of the
points, have at most `β₁` bits (`coordsF_num_den_le`). -/
theorem ratBits_pointCoeffs_le {X : List (Vec n)} {u : Vec n} {β₁ : ℕ}
    (hX : ∀ v ∈ X, ∀ j, ratBits (v j) ≤ β₁) (hu : ∀ j, ratBits (u j) ≤ β₁) (k : Fin X.length) :
    ratBits (pointCoeffs X u k) ≤ 2 * (DichotomyW.coordBits n X.length β₁ + 1) := by
  rw [pointCoeffs_eq_coordsF]
  obtain ⟨h₁, h₂⟩ := DichotomyW.coordsF_num_den_le hX hu k
  have := ratBits_le_of_le h₁ h₂
  rwa [Nat.log_pow (by norm_num)] at this

end PointCosetHeights

/-! ### The coset of a point bijection (`pointCoset`) -/

namespace PointCosetW

open Algorithm

variable {O : SquareHNFOracle}

/-- The bank of `SpanBasisW` (registers `0, …, C.r + 169`). -/
def gS (C : SquareHNFCode O) : Fin (C.r + 170) → Fin (C.r + 211) := Fin.castLE (by omega)
/-- The bank of `PointCosetTail` (registers `0, …, 201`). -/
def gT (C : SquareHNFCode O) : Fin 202 → Fin (C.r + 211) := Fin.castLE (by omega)

/-- The bank of `SpanBasisW` is injective. -/
theorem gS_injective (C : SquareHNFCode O) : (gS C).Injective := Fin.castLE_injective _
/-- The bank of `PointCosetTail` is injective. -/
theorem gT_injective (C : SquareHNFCode O) : (gT C).Injective := Fin.castLE_injective _

/-- The registers from `C.r + 202` on are outside the bank of `SpanBasisW`. -/
theorem gS_ne (C : SquareHNFCode O) {q : Fin (C.r + 211)} (hq : C.r + 202 ≤ q.val)
    (j : Fin (C.r + 170)) : gS C j ≠ q := fun h => by
  have := j.2; have := congrArg Fin.val h; simp [gS] at this; omega

/-- The registers from `C.r + 202` on are outside the bank of `PointCosetTail`. -/
theorem gT_ne (C : SquareHNFCode O) {q : Fin (C.r + 211)} (hq : C.r + 202 ≤ q.val)
    (j : Fin 202) : gT C j ≠ q := fun h => by
  have := j.2; have := congrArg Fin.val h; simp [gT] at this; omega

/-- The points `X` (`VecListAt`; preserved). -/
def px (C : SquareHNFCode O) : Fin (C.r + 211) := ⟨C.r + 202, by omega⟩
/-- The points `X'` (`VecListAt`; preserved). -/
def px2 (C : SquareHNFCode O) : Fin (C.r + 211) := ⟨C.r + 203, by omega⟩
/-- The bijection `σ` (`FinEquivAt`; preserved). -/
def psg (C : SquareHNFCode O) : Fin (C.r + 211) := ⟨C.r + 204, by omega⟩
/-- The permutations `S` (`PermListAt`; preserved). -/
def pS (C : SquareHNFCode O) : Fin (C.r + 211) := ⟨C.r + 205, by omega⟩
/-- The radix (preserved). -/
def beta (C : SquareHNFCode O) : Fin (C.r + 211) := ⟨C.r + 206, by omega⟩
/-- The half width `w / 2` (preserved). -/
def half (C : SquareHNFCode O) : Fin (C.r + 211) := ⟨C.r + 207, by omega⟩
/-- The frontier. -/
def frontier (C : SquareHNFCode O) : Fin (C.r + 211) := ⟨C.r + 208, by omega⟩
/-- The result: the coset record (`CosetAt`). -/
def res (C : SquareHNFCode O) : Fin (C.r + 211) := ⟨C.r + 209, by omega⟩
/-- The reference basis `spanBasis H X`. -/
def sb (C : SquareHNFCode O) : Fin (C.r + 211) := ⟨C.r + 210, by omega⟩

/-- **The compact coset of a point bijection** (`pointCoset H X X' σ S` for the Hermite oracle
derived from the cited [KB79] program): the reference basis `spanBasis H X` (`SpanBasisW`), then
the coordinates, the representative images and the generators over it (`PointCosetTail`). -/
def program (C : SquareHNFCode O) : Code .standard (C.r + 211) :=
  let px := px C; let px2 := px2 C; let psg := psg C; let pS := pS C; let beta := beta C
  let half := half C; let frontier := frontier C; let res := res C; let sb := sb C
  let sPv := gS C (SpanBasisW.pv C); let sBeta := gS C (SpanBasisW.beta C)
  let sHalf := gS C (SpanBasisW.half C); let sFrontier := gS C (SpanBasisW.frontier C)
  let sRes := gS C (SpanBasisW.res C)
  let tPx := gT C PointCosetTail.px; let tPx2 := gT C PointCosetTail.px2
  let tPsg := gT C PointCosetTail.psg; let tPS := gT C PointCosetTail.pS
  let tSb := gT C PointCosetTail.sb; let tBeta := gT C PointCosetTail.beta
  let tHalf := gT C PointCosetTail.half; let tFrontier := gT C PointCosetTail.frontier
  let tRes := gT C PointCosetTail.res
  ram[ sPv ← px; sBeta ← beta; sHalf ← half; sFrontier ← frontier;
    ⟪(SpanBasisW.program C).rename (gS C)⟫; sb ← sRes; frontier ← sFrontier;
    tPx ← px; tPx2 ← px2; tPsg ← psg; tPS ← pS; tSb ← sb; tBeta ← beta; tHalf ← half;
    tFrontier ← frontier;
    ⟪PointCosetTail.program.rename (gT C)⟫; res ← tRes; frontier ← tFrontier ]

/-- The polynomial part of the instruction bound: `PointCosetTail` at the size bounds derived
from the input height `H`, for `A` points of dimensions `n`, `n'`, a basis of `d` vectors and `M`
permutations. -/
def tailTime (n n' A d M H : ℕ) : ℕ :=
  PointCosetTail.time n n' A d M (coeffBits A n H) (imgBits A n H) (imgBits A n H)
    (relBits A n H)

/-- The cells allocated by `PointCosetTail`. -/
def tailAlloc (n n' A d M H : ℕ) : ℕ :=
  PointCosetTail.alloc n n' A d M (coeffBits A n H) (imgBits A n H) (imgBits A n H)
    (relBits A n H)

/-- **The instruction bound**: `SpanBasisW.time C X` (the contract's bound of [KB79] at the actual
call argument, plus a polynomial in the size of `X`) and the polynomial `tailTime`. -/
def time (C : SquareHNFCode O) {n : ℕ} (X : List (Vec n)) (n' M H : ℕ) : ℕ :=
  SpanBasisW.time C X +
    tailTime n n' X.length (spanBasis O.toHNFOracle.toHermiteOracle X).length M H + 30

/-- The cells allocated. -/
def alloc (C : SquareHNFCode O) {n : ℕ} (X : List (Vec n)) (n' M H : ℕ) : ℕ :=
  SpanBasisW.alloc C X +
    tailAlloc n n' X.length (spanBasis O.toHNFOracle.toHermiteOracle X).length M H

set_option maxHeartbeats 4000000 in
/-- **The compact coset of a point bijection on the word RAM** (`pointCoset`). For the cited
program `C` of [KB79] (`SquareHNFCode O`), points `X` at `px`, `X'` at `px2` (`VecListAt`) with
entries of height at most `H`, a bijection `σ` at `psg` (`FinEquivAt`) and permutations `S` at
`pS` (`PermListAt`), all below the frontier `f`, the radix in `beta`, `w / 2` in `half`, and
`f + alloc C X n' |S| H` fitting a word, the program leaves in `res` the compact coset
`pointCoset H X X' σ S` (`CosetAt`) for the Hermite oracle `H` derived from `O`, within
`time C X n' |S| H` instructions. Memory below `f` and the input registers are unchanged. -/
theorem exec (C : SquareHNFCode O) {w : ℕ} (hw : 2 ≤ w) (x : Data (C.r + 211)) {n n' : ℕ}
    {X : List (Vec n)} {X' : List (Vec n')} {σ : Fin X.length ≃ Fin X'.length}
    {S : List (Equiv.Perm (Fin X.length))} {f H : ℕ}
    (hbeta : x.regs (beta C) = radix w) (hhalf : x.regs (half C) = w / 2)
    (hf : x.regs (frontier C) = f)
    (hpx : VecListAt w x.mem (x.regs (px C)) X.get f)
    (hpx2 : VecListAt w x.mem (x.regs (px2 C)) X'.get f)
    (hpsg : FinEquivAt w x.mem (x.regs (psg C)) σ f)
    (hpS : PermListAt w x.mem (x.regs (pS C)) S f)
    (hXH : ∀ v ∈ X, ∀ j, ht (v j) ≤ H) (hX'H : ∀ v ∈ X', ∀ j, ht (v j) ≤ H)
    (hfit : Fits w (f + alloc C X n' S.length H)) :
    ∃ y, ExecWithin w (program C) x y (time C X n' S.length H) ∧
      CosetAt w y.mem (y.regs (res C)) (pointCoset O.toHNFOracle.toHermiteOracle X X' σ S)
        (y.regs (frontier C)) ∧
      f ≤ y.regs (frontier C) ∧ y.regs (frontier C) ≤ f + alloc C X n' S.length H ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs (px C) = x.regs (px C) ∧
      y.regs (px2 C) = x.regs (px2 C) ∧ y.regs (psg C) = x.regs (psg C) ∧
      y.regs (pS C) = x.regs (pS C) ∧ y.regs (beta C) = radix w ∧
      y.regs (half C) = w / 2 := by
  obtain ⟨PX, hPX⟩ : ∃ v, x.regs (px C) = v := ⟨_, rfl⟩
  obtain ⟨PX2, hPX2⟩ : ∃ v, x.regs (px2 C) = v := ⟨_, rfl⟩
  obtain ⟨PSG, hPSG⟩ : ∃ v, x.regs (psg C) = v := ⟨_, rfl⟩
  obtain ⟨PS, hPS⟩ : ∃ v, x.regs (pS C) = v := ⟨_, rfl⟩
  rw [hPX] at hpx ⊢; rw [hPX2] at hpx2 ⊢; rw [hPSG] at hpsg ⊢; rw [hPS] at hpS ⊢
  set Hb := O.toHNFOracle.toHermiteOracle with hHb
  set sl := spanBasis Hb X with hsl
  have hal : alloc C X n' S.length H = SpanBasisW.alloc C X +
      tailAlloc n n' X.length sl.length S.length H := rfl
  rw [hal] at hfit ⊢
  have hinjS := gS_injective C
  have hinjT := gT_injective C
  -- sizes
  have hsH : ∀ v ∈ sl, ∀ j, ht (v j) ≤ spanHt X.length n H := fun v hv j =>
    ht_mem_spanBasis_le O hXH hv j
  have hXb₁ : ∀ v ∈ X, ∀ j, ratBits (v j) ≤ coeffBits X.length n H := fun v hv j =>
    (ratBits_le_of_ht (hXH v hv j)).trans (le_coeffBits _ _ _)
  have hsb₁ : ∀ v ∈ sl, ∀ j, ratBits (v j) ≤ coeffBits X.length n H := fun v hv j =>
    (ratBits_le_of_ht (hsH v hv j)).trans (spanHt_le_coeffBits _ _ _)
  have hXb : ∀ v ∈ X, ∀ j, ratBits (v j) ≤ imgBits X.length n H := fun v hv j =>
    (hXb₁ v hv j).trans (coeffBits_le_imgBits _ _ _)
  have hXd : ∀ v ∈ X, ∀ j, ratDigits w (v j) ≤ imgBits X.length n H := fun v hv j =>
    (GramMatW.ratDigits_le_ratBits hw _).trans (hXb v hv j)
  have hX'b : ∀ v ∈ X', ∀ j, ratBits (v j) ≤ imgBits X.length n H := fun v hv j =>
    ((ratBits_le_of_ht (hX'H v hv j)).trans (le_coeffBits _ _ _)).trans
      (coeffBits_le_imgBits _ _ _)
  have hX'd : ∀ v ∈ X', ∀ j, ratDigits w (v j) ≤ imgBits X.length n H := fun v hv j =>
    (GramMatW.ratDigits_le_ratBits hw _).trans (hX'b v hv j)
  have hcb : ∀ i j, ratBits (pointCoeffs X (sl.get i) j) ≤ imgBits X.length n H := fun i j =>
    (ratBits_pointCoeffs_le hXb₁ (hsb₁ _ (List.get_mem sl i)) j).trans (by unfold imgBits; omega)
  have hcd : ∀ i j, ratDigits w (pointCoeffs X (sl.get i) j) ≤ imgBits X.length n H :=
    fun i j => (GramMatW.ratDigits_le_ratBits hw _).trans (hcb i j)
  have hsB : ∀ i l, (sl.get i l).num.natAbs ≤ 2 ^ relBits X.length n H ∧
      (sl.get i l).den ≤ 2 ^ relBits X.length n H := by
    intro i l
    have h := hsH _ (List.get_mem sl i) l
    have hle : spanHt X.length n H ≤ relBits X.length n H := by unfold relBits; omega
    exact ⟨(natAbs_num_le_two_pow_ht _).trans (Nat.pow_le_pow_right (by norm_num) (h.trans hle)),
      (den_le_two_pow_ht _).trans (Nat.pow_le_pow_right (by norm_num) (h.trans hle))⟩
  have hYB : ∀ (π : Equiv.Perm (Fin X.length)) i l,
      ((∑ j, pointCoeffs X (sl.get i) j • X.get (π j)) l).num.natAbs ≤
        2 ^ relBits X.length n H ∧
      ((∑ j, pointCoeffs X (sl.get i) j • X.get (π j)) l).den ≤ 2 ^ relBits X.length n H := by
    intro π i l
    have h := (sizes_sum_smul hw (V := fun j => X.get (π j))
      (c := fun j => pointCoeffs X (sl.get i) j) (β := imgBits X.length n H)
      (ℓ := imgBits X.length n H) (fun j r => hXb _ (List.get_mem X (π j)) r)
      (fun j r => hXd _ (List.get_mem X (π j)) r) (fun j => hcb i j) (fun j => hcd i j) l).1
    have hle : 4 * imgBits X.length n H * X.length + 3 ≤ relBits X.length n H := by
      unfold relBits; omega
    obtain ⟨h₁, h₂⟩ := Proj.num_den_le_two_pow (h.trans hle)
    exact ⟨h₁, h₂⟩
  unfold program
  dsimp only
  wram_exec [hPX, hbeta, hhalf, hf]
  refine WP.name fun x₁ hx₁ => ?_
  obtain ⟨em₁, k₁, e₁, e₂, e₃, e₄⟩ : x₁.mem = x.mem ∧
      (∀ q : Fin (C.r + 211), C.r + 202 ≤ q.val → x₁.regs q = x.regs q) ∧
      x₁.regs (gS C (SpanBasisW.pv C)) = PX ∧ x₁.regs (gS C (SpanBasisW.beta C)) = radix w ∧
      x₁.regs (gS C (SpanBasisW.half C)) = w / 2 ∧
      x₁.regs (gS C (SpanBasisW.frontier C)) = f := by
    subst hx₁
    refine ⟨rfl, fun q hq => ?_, by wram_simp [hPX], by wram_simp [hbeta], by wram_simp [hhalf],
      by wram_simp [hf]⟩
    have n₁ := gS_ne C hq (SpanBasisW.pv C)
    have n₂ := gS_ne C hq (SpanBasisW.beta C)
    have n₃ := gS_ne C hq (SpanBasisW.half C)
    have n₄ := gS_ne C hq (SpanBasisW.frontier C)
    wram_simp
  clear hx₁
  wram_call (SpanBasisW.exec C hw (x₁.comap (gS C)) (B := X) (f := f) e₂ e₃ e₄
      (by show VecListAt w x₁.mem (x₁.regs (gS C (SpanBasisW.pv C))) X.get f; rw [em₁, e₁]
          exact hpx)
      (hfit.of_le (by omega)))
    renamed hinjS with y₁ ⟨⟨hsl₁, -, -, hlo₁, hhi₁, hmem₁, -, -, -⟩, hout₁⟩
  obtain ⟨SB, hSB⟩ : ∃ v, y₁.regs (gS C (SpanBasisW.res C)) = v := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁⟩ : ∃ v, y₁.regs (gS C (SpanBasisW.frontier C)) = v := ⟨_, rfl⟩
  have hsl₁' : VecListAt w y₁.mem SB sl.get F₁ := by rw [← hSB, ← hF₁]; exact hsl₁
  have hlo₁' : f ≤ F₁ := hF₁ ▸ hlo₁
  have hhi₁' : F₁ ≤ f + SpanBasisW.alloc C X := hF₁ ▸ hhi₁
  have o₁ : ∀ q : Fin (C.r + 211), C.r + 202 ≤ q.val → y₁.regs q = x₁.regs q := fun q hq =>
    hout₁ q (gS_ne C hq)
  have m₁ : ∀ a < f, y₁.mem a = x.mem a := fun a ha => by rw [hmem₁ a ha, em₁]
  have k₁' : ∀ q : Fin (C.r + 211), C.r + 202 ≤ q.val → y₁.regs q = x.regs q := fun q hq => by
    rw [o₁ q hq, k₁ q hq]
  have y₁px : y₁.regs (px C) = PX := by rw [k₁' _ (by simp [px]), hPX]
  have y₁px2 : y₁.regs (px2 C) = PX2 := by rw [k₁' _ (by simp [px2]), hPX2]
  have y₁psg : y₁.regs (psg C) = PSG := by rw [k₁' _ (by simp [psg]), hPSG]
  have y₁pS : y₁.regs (pS C) = PS := by rw [k₁' _ (by simp [pS]), hPS]
  have y₁beta : y₁.regs (beta C) = radix w := by rw [k₁' _ (by simp [beta]), hbeta]
  have y₁half : y₁.regs (half C) = w / 2 := by rw [k₁' _ (by simp [half]), hhalf]
  wram_exec [hSB, hF₁, y₁px, y₁px2, y₁psg, y₁pS, y₁beta, y₁half]
  refine WP.name fun x₂ hx₂ => ?_
  obtain ⟨em₂, k₂, f₁, f₂, f₃, f₄, f₅, f₆, f₇, f₈⟩ : x₂.mem = y₁.mem ∧
      (∀ q : Fin (C.r + 211), C.r + 202 ≤ q.val → q ≠ sb C → q ≠ frontier C →
        x₂.regs q = y₁.regs q) ∧
      x₂.regs (gT C PointCosetTail.px) = PX ∧ x₂.regs (gT C PointCosetTail.px2) = PX2 ∧
      x₂.regs (gT C PointCosetTail.psg) = PSG ∧ x₂.regs (gT C PointCosetTail.pS) = PS ∧
      x₂.regs (gT C PointCosetTail.sb) = SB ∧ x₂.regs (gT C PointCosetTail.beta) = radix w ∧
      x₂.regs (gT C PointCosetTail.half) = w / 2 ∧
      x₂.regs (gT C PointCosetTail.frontier) = F₁ := by
    subst hx₂
    refine ⟨rfl, fun q hq h₁ h₂ => ?_, by wram_simp, by wram_simp, by wram_simp, by wram_simp,
      by wram_simp, by wram_simp, by wram_simp, by wram_simp⟩
    have n₁ := gT_ne C hq PointCosetTail.px
    have n₂ := gT_ne C hq PointCosetTail.px2
    have n₃ := gT_ne C hq PointCosetTail.psg
    have n₄ := gT_ne C hq PointCosetTail.pS
    have n₅ := gT_ne C hq PointCosetTail.sb
    have n₆ := gT_ne C hq PointCosetTail.beta
    have n₇ := gT_ne C hq PointCosetTail.half
    have n₈ := gT_ne C hq PointCosetTail.frontier
    wram_simp
  clear hx₂
  wram_call (PointCosetTail.exec hw (x₂.comap (gT C)) (X := X) (X' := X') (sl := sl) (σ := σ)
      (S := S) (f := F₁) (β₁ := coeffBits X.length n H) (β := imgBits X.length n H)
      (ℓ := imgBits X.length n H) (b := relBits X.length n H) f₆ f₇ f₈
      (by show VecListAt w x₂.mem (x₂.regs (gT C PointCosetTail.px)) X.get F₁; rw [em₂, f₁]
          exact (hpx.mono_mem fun a ha => m₁ a ha).mono_cosets hlo₁')
      (by show VecListAt w x₂.mem (x₂.regs (gT C PointCosetTail.px2)) X'.get F₁; rw [em₂, f₂]
          exact (hpx2.mono_mem fun a ha => m₁ a ha).mono_cosets hlo₁')
      (by show FinEquivAt w x₂.mem (x₂.regs (gT C PointCosetTail.psg)) σ F₁; rw [em₂, f₃]
          exact (hpsg.mono_mem fun a ha => m₁ a ha).mono hlo₁')
      (by show PermListAt w x₂.mem (x₂.regs (gT C PointCosetTail.pS)) S F₁; rw [em₂, f₄]
          exact (hpS.mono_mem fun a ha => m₁ a ha).mono hlo₁')
      (by show VecListAt w x₂.mem (x₂.regs (gT C PointCosetTail.sb)) sl.get F₁; rw [em₂, f₅]
          exact hsl₁')
      hXb₁ hsb₁ hXb hXd hX'b hX'd hcb hcd hsB hYB (hfit.of_le (by unfold tailAlloc; omega)))
    renamed hinjT with y₂ ⟨⟨hC₂, hlo₂, hhi₂, hmem₂, -, -, -, -, -, -, -⟩, hout₂⟩
  obtain ⟨R, hR⟩ : ∃ v, y₂.regs (gT C PointCosetTail.res) = v := ⟨_, rfl⟩
  obtain ⟨F₂, hF₂⟩ : ∃ v, y₂.regs (gT C PointCosetTail.frontier) = v := ⟨_, rfl⟩
  have hC₂' : CosetAt w y₂.mem R (pointCoset Hb X X' σ S) F₂ := by
    rw [← hR, ← hF₂]; exact hC₂
  have hlo₂' : F₁ ≤ F₂ := hF₂ ▸ hlo₂
  have hhi₂' : F₂ ≤ F₁ + tailAlloc n n' X.length sl.length S.length H := hF₂ ▸ hhi₂
  have o₂ : ∀ q : Fin (C.r + 211), C.r + 202 ≤ q.val → y₂.regs q = x₂.regs q := fun q hq =>
    hout₂ q (gT_ne C hq)
  have m₂ : ∀ a < F₁, y₂.mem a = y₁.mem a := fun a ha => by rw [hmem₂ a ha, em₂]
  wram_exec [hR, hF₂]
  have hT : time C X n' S.length H = SpanBasisW.time C X +
      tailTime n n' X.length sl.length S.length H + 30 := rfl
  have hreg : ∀ q : Fin (C.r + 211), C.r + 202 ≤ q.val → q ≠ sb C → q ≠ frontier C →
      q ≠ res C → y₂.regs q = x.regs q := fun q hq h₁ h₂ h₃ => by
    rw [o₂ q hq, k₂ q hq h₁ h₂, k₁' q hq]
  refine ⟨by rw [hT]; unfold tailTime at *; omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · wram_simp
    exact hC₂'
  · wram_simp; omega
  · wram_simp; omega
  · intro a ha; wram_simp; rw [m₂ a (by omega), m₁ a ha]
  · wram_simp
    rw [hreg _ (by simp [px]) (by simp [px, sb]) (by simp [px, frontier]) (by simp [px, res]),
      hPX]
  · wram_simp
    rw [hreg _ (by simp [px2]) (by simp [px2, sb]) (by simp [px2, frontier])
      (by simp [px2, res]), hPX2]
  · wram_simp
    rw [hreg _ (by simp [psg]) (by simp [psg, sb]) (by simp [psg, frontier])
      (by simp [psg, res]), hPSG]
  · wram_simp
    rw [hreg _ (by simp [pS]) (by simp [pS, sb]) (by simp [pS, frontier]) (by simp [pS, res]),
      hPS]
  · wram_simp
    rw [hreg _ (by simp [beta]) (by simp [beta, sb]) (by simp [beta, frontier])
      (by simp [beta, res]), hbeta]
  · wram_simp
    rw [hreg _ (by simp [half]) (by simp [half, sb]) (by simp [half, frontier])
      (by simp [half, res]), hhalf]

/-- **The compact coset of a point bijection on renamed registers.** -/
theorem exec_rename (C : SquareHNFCode O) {r w : ℕ} (g : Fin (C.r + 211) → Fin r)
    (hg : g.Injective) (hw : 2 ≤ w) (x : Data r) {n n' : ℕ}
    {X : List (Vec n)} {X' : List (Vec n')} {σ : Fin X.length ≃ Fin X'.length}
    {S : List (Equiv.Perm (Fin X.length))} {f H : ℕ}
    (hbeta : x.regs (g (beta C)) = radix w) (hhalf : x.regs (g (half C)) = w / 2)
    (hf : x.regs (g (frontier C)) = f)
    (hpx : VecListAt w x.mem (x.regs (g (px C))) X.get f)
    (hpx2 : VecListAt w x.mem (x.regs (g (px2 C))) X'.get f)
    (hpsg : FinEquivAt w x.mem (x.regs (g (psg C))) σ f)
    (hpS : PermListAt w x.mem (x.regs (g (pS C))) S f)
    (hXH : ∀ v ∈ X, ∀ j, ht (v j) ≤ H) (hX'H : ∀ v ∈ X', ∀ j, ht (v j) ≤ H)
    (hfit : Fits w (f + alloc C X n' S.length H)) :
    ∃ y, ExecWithin w ((program C).rename g) x y (time C X n' S.length H) ∧
      CosetAt w y.mem (y.regs (g (res C))) (pointCoset O.toHNFOracle.toHermiteOracle X X' σ S)
        (y.regs (g (frontier C))) ∧
      f ≤ y.regs (g (frontier C)) ∧ y.regs (g (frontier C)) ≤ f + alloc C X n' S.length H ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs (g (px C)) = x.regs (g (px C)) ∧
      y.regs (g (px2 C)) = x.regs (g (px2 C)) ∧ y.regs (g (psg C)) = x.regs (g (psg C)) ∧
      y.regs (g (pS C)) = x.regs (g (pS C)) ∧ y.regs (g (beta C)) = radix w ∧
      y.regs (g (half C)) = w / 2 ∧ ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec C hw (x.comap g) hbeta hhalf hf hpx hpx2 hpsg hpS hXH hX'H
      hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, hframe⟩

/-- The instruction bound grows with the number of permutations. -/
theorem time_mono (C : SquareHNFCode O) {n : ℕ} (X : List (Vec n)) (n' H : ℕ) {M M' : ℕ}
    (h : M ≤ M') : time C X n' M H ≤ time C X n' M' H := by
  unfold time tailTime PointCosetTail.time DichotomyW.ChainToArray.time
  gcongr

/-- The allocation grows with the number of permutations. -/
theorem alloc_mono (C : SquareHNFCode O) {n : ℕ} (X : List (Vec n)) (n' H : ℕ) {M M' : ℕ}
    (h : M ≤ M') : alloc C X n' M H ≤ alloc C X n' M' H := by
  unfold alloc tailAlloc PointCosetTail.alloc
  gcongr

end PointCosetW

/-! ### The base cases of Step 1 (`baseCaseF`) -/

namespace BaseCaseW

open Algorithm

variable {OG : GraphIsoOracle} {OH : SquareHNFOracle}

/-- The size of the register file. -/
abbrev R (CG : GraphIsoCode OG) (CH : SquareHNFCode OH) : ℕ := CG.r + CH.r + 228

/-- The bank of `GramTableW` (registers `0, …, 126`). -/
def gG (CG : GraphIsoCode OG) (CH : SquareHNFCode OH) : Fin 127 → Fin (R CG CH) :=
  Fin.castLE (by unfold R; omega)
/-- The bank of `GramTransporterW` (registers `0, …, CG.r + 139`). -/
def gT (CG : GraphIsoCode OG) (CH : SquareHNFCode OH) : Fin (CG.r + 140) → Fin (R CG CH) :=
  Fin.castLE (by unfold R; omega)
/-- The bank of `ZeroCosetW` (registers `0, …, 7`). -/
def gZ (CG : GraphIsoCode OG) (CH : SquareHNFCode OH) : Fin 8 → Fin (R CG CH) :=
  Fin.castLE (by unfold R; omega)
/-- The bank of `PointCosetW` (registers `0, …, CH.r + 210`). -/
def gP (CG : GraphIsoCode OG) (CH : SquareHNFCode OH) : Fin (CH.r + 211) → Fin (R CG CH) :=
  Fin.castLE (by unfold R; omega)

/-- The registers from `CG.r + CH.r + 211` on are outside the bank of `GramTableW`. -/
theorem gG_ne (CG : GraphIsoCode OG) (CH : SquareHNFCode OH) {q : Fin (R CG CH)}
    (hq : CG.r + CH.r + 211 ≤ q.val) (j : Fin 127) : gG CG CH j ≠ q := fun h => by
  have := j.2; have := congrArg Fin.val h; simp [gG] at this; omega
/-- The registers from `CG.r + CH.r + 211` on are outside the bank of `GramTransporterW`. -/
theorem gT_ne (CG : GraphIsoCode OG) (CH : SquareHNFCode OH) {q : Fin (R CG CH)}
    (hq : CG.r + CH.r + 211 ≤ q.val) (j : Fin (CG.r + 140)) : gT CG CH j ≠ q := fun h => by
  have := j.2; have := congrArg Fin.val h; simp [gT] at this; omega
/-- The registers from `CG.r + CH.r + 211` on are outside the bank of `ZeroCosetW`. -/
theorem gZ_ne (CG : GraphIsoCode OG) (CH : SquareHNFCode OH) {q : Fin (R CG CH)}
    (hq : CG.r + CH.r + 211 ≤ q.val) (j : Fin 8) : gZ CG CH j ≠ q := fun h => by
  have := j.2; have := congrArg Fin.val h; simp [gZ] at this; omega
/-- The registers from `CG.r + CH.r + 211` on are outside the bank of `PointCosetW`. -/
theorem gP_ne (CG : GraphIsoCode OG) (CH : SquareHNFCode OH) {q : Fin (R CG CH)}
    (hq : CG.r + CH.r + 211 ≤ q.val) (j : Fin (CH.r + 211)) : gP CG CH j ≠ q := fun h => by
  have := j.2; have := congrArg Fin.val h; simp [gP] at this; omega

/-- The Gram matrix `G` (`MatAt`; preserved). -/
def pg (CG : GraphIsoCode OG) (CH : SquareHNFCode OH) : Fin (R CG CH) :=
  ⟨CG.r + CH.r + 211, by unfold R; omega⟩
/-- The Gram matrix `G'` (`MatAt`; preserved). -/
def pg2 (CG : GraphIsoCode OG) (CH : SquareHNFCode OH) : Fin (R CG CH) :=
  ⟨CG.r + CH.r + 212, by unfold R; omega⟩
/-- The points `X` (`VecListAt`; preserved). -/
def px (CG : GraphIsoCode OG) (CH : SquareHNFCode OH) : Fin (R CG CH) :=
  ⟨CG.r + CH.r + 213, by unfold R; omega⟩
/-- The points `X'` (`VecListAt`; preserved). -/
def px2 (CG : GraphIsoCode OG) (CH : SquareHNFCode OH) : Fin (R CG CH) :=
  ⟨CG.r + CH.r + 214, by unfold R; omega⟩
/-- The radix (preserved). -/
def beta (CG : GraphIsoCode OG) (CH : SquareHNFCode OH) : Fin (R CG CH) :=
  ⟨CG.r + CH.r + 215, by unfold R; omega⟩
/-- The half width `w / 2` (preserved). -/
def half (CG : GraphIsoCode OG) (CH : SquareHNFCode OH) : Fin (R CG CH) :=
  ⟨CG.r + CH.r + 216, by unfold R; omega⟩
/-- The frontier. -/
def frontier (CG : GraphIsoCode OG) (CH : SquareHNFCode OH) : Fin (R CG CH) :=
  ⟨CG.r + CH.r + 217, by unfold R; omega⟩
/-- The result: the optional coset (`OptCosetAt`). -/
def res (CG : GraphIsoCode OG) (CH : SquareHNFCode OH) : Fin (R CG CH) :=
  ⟨CG.r + CH.r + 218, by unfold R; omega⟩
/-- Constant one. -/
def one (CG : GraphIsoCode OG) (CH : SquareHNFCode OH) : Fin (R CG CH) :=
  ⟨CG.r + CH.r + 219, by unfold R; omega⟩
/-- Constant zero. -/
def zero (CG : GraphIsoCode OG) (CH : SquareHNFCode OH) : Fin (R CG CH) :=
  ⟨CG.r + CH.r + 220, by unfold R; omega⟩
/-- Constant two. -/
def two (CG : GraphIsoCode OG) (CH : SquareHNFCode OH) : Fin (R CG CH) :=
  ⟨CG.r + CH.r + 221, by unfold R; omega⟩
/-- The number of points of `X`. -/
def a (CG : GraphIsoCode OG) (CH : SquareHNFCode OH) : Fin (R CG CH) :=
  ⟨CG.r + CH.r + 222, by unfold R; omega⟩
/-- The number of points of `X'`. -/
def b (CG : GraphIsoCode OG) (CH : SquareHNFCode OH) : Fin (R CG CH) :=
  ⟨CG.r + CH.r + 223, by unfold R; omega⟩
/-- Scratch. -/
def t (CG : GraphIsoCode OG) (CH : SquareHNFCode OH) : Fin (R CG CH) :=
  ⟨CG.r + CH.r + 224, by unfold R; omega⟩
/-- Scratch. -/
def s (CG : GraphIsoCode OG) (CH : SquareHNFCode OH) : Fin (R CG CH) :=
  ⟨CG.r + CH.r + 225, by unfold R; omega⟩
/-- The Gram matrix of `X`. -/
def g1 (CG : GraphIsoCode OG) (CH : SquareHNFCode OH) : Fin (R CG CH) :=
  ⟨CG.r + CH.r + 226, by unfold R; omega⟩
/-- The Gram matrix of `X'`. -/
def g2 (CG : GraphIsoCode OG) (CH : SquareHNFCode OH) : Fin (R CG CH) :=
  ⟨CG.r + CH.r + 227, by unfold R; omega⟩

/-- The record of the empty coset: `[0, 0]` at the frontier. -/
def noneRec (CG : GraphIsoCode OG) (CH : SquareHNFCode OH) : Code .standard (R CG CH) :=
  let res := res CG CH; let frontier := frontier CG CH; let zero := zero CG CH
  let one := one CG CH; let t := t CG CH
  ram[ res ← frontier; *res ← zero; t ← res + one; *t ← zero; frontier ← t + one ]

/-- The zero-space map: `zeroCosetF n n'` (`ZeroCosetW`) and the record of `some` of it. -/
def zeroBranch (CG : GraphIsoCode OG) (CH : SquareHNFCode OH) : Code .standard (R CG CH) :=
  let res := res CG CH; let frontier := frontier CG CH; let one := one CG CH; let t := t CG CH
  let s := s CG CH; let px := px CG CH; let px2 := px2 CG CH
  let zN := gZ CG CH ZeroCosetW.nn; let zN2 := gZ CG CH ZeroCosetW.nn2
  let zFrontier := gZ CG CH ZeroCosetW.frontier; let zRes := gZ CG CH ZeroCosetW.res
  ram[ t ← px + one; t ← *t; zN ← t; t ← px2 + one; t ← *t; zN2 ← t; zFrontier ← frontier;
    ⟪ZeroCosetW.program.rename (gZ CG CH)⟫; t ← zRes; frontier ← zFrontier;
    res ← frontier; *res ← one; s ← res + one; *s ← t; frontier ← s + one ]

/-- The coset of the Gram-graph transporter: the Gram matrices (`GramTableW`), the transporter
(`GramTransporterW`), and if it exists the coset of its data (`PointCosetW`) and the record of
`some` of it; otherwise the empty coset. -/
def mainBranch (CG : GraphIsoCode OG) (CH : SquareHNFCode OH) : Code .standard (R CG CH) :=
  let res := res CG CH; let frontier := frontier CG CH; let one := one CG CH; let t := t CG CH
  let s := s CG CH; let px := px CG CH; let px2 := px2 CG CH; let pg := pg CG CH
  let pg2 := pg2 CG CH; let beta := beta CG CH; let half := half CG CH; let g1 := g1 CG CH
  let g2 := g2 CG CH
  let mPg := gG CG CH GramTableW.pg; let mPv := gG CG CH GramTableW.pv
  let mBeta := gG CG CH GramTableW.beta; let mHalf := gG CG CH GramTableW.half
  let mFrontier := gG CG CH GramTableW.frontier; let mRes := gG CG CH GramTableW.res
  let tPg := gT CG CH (GramTransporterW.pg CG); let tPg2 := gT CG CH (GramTransporterW.pg2 CG)
  let tBeta := gT CG CH (GramTransporterW.beta CG); let tHalf := gT CG CH (GramTransporterW.half CG)
  let tFrontier := gT CG CH (GramTransporterW.frontier CG)
  let tFlag := gT CG CH (GramTransporterW.flag CG)
  let tResσ := gT CG CH (GramTransporterW.resσ CG); let tResS := gT CG CH (GramTransporterW.resS CG)
  let pPx := gP CG CH (PointCosetW.px CH); let pPx2 := gP CG CH (PointCosetW.px2 CH)
  let pPsg := gP CG CH (PointCosetW.psg CH); let pPS := gP CG CH (PointCosetW.pS CH)
  let pBeta := gP CG CH (PointCosetW.beta CH); let pHalf := gP CG CH (PointCosetW.half CH)
  let pFrontier := gP CG CH (PointCosetW.frontier CH); let pRes := gP CG CH (PointCosetW.res CH)
  ram[ mPg ← pg; mPv ← px; mBeta ← beta; mHalf ← half; mFrontier ← frontier;
    ⟪GramTableW.program.rename (gG CG CH)⟫; g1 ← mRes; frontier ← mFrontier;
    mPg ← pg2; mPv ← px2; mBeta ← beta; mHalf ← half; mFrontier ← frontier;
    ⟪GramTableW.program.rename (gG CG CH)⟫; g2 ← mRes; frontier ← mFrontier;
    tPg ← g1; tPg2 ← g2; tBeta ← beta; tHalf ← half; tFrontier ← frontier;
    ⟪(GramTransporterW.program CG).rename (gT CG CH)⟫; frontier ← tFrontier; t ← tFlag;
    g1 ← tResσ; g2 ← tResS;
    if t = one then [
      pPx ← px; pPx2 ← px2; pPsg ← g1; pPS ← g2; pBeta ← beta; pHalf ← half;
      pFrontier ← frontier;
      ⟪(PointCosetW.program CH).rename (gP CG CH)⟫; t ← pRes; frontier ← pFrontier;
      res ← frontier; *res ← one; s ← res + one; *s ← t; frontier ← s + one ]
    else [ ⟪noneRec CG CH⟫ ] ]

/-- **The base cases of Step 1** (`baseCaseF`): unequal sizes give the empty coset; sizes at most
one give the zero-space map; otherwise the coset of the Gram-graph transporter. -/
def program (CG : GraphIsoCode OG) (CH : SquareHNFCode OH) : Code .standard (R CG CH) :=
  let a := a CG CH; let b := b CG CH; let px := px CG CH; let px2 := px2 CG CH
  let one := one CG CH; let zero := zero CG CH; let two := two CG CH
  ram[ one ← #1; zero ← #0; two ← #2; a ← *px; b ← *px2;
    if a = b then [ if a < two then [ ⟪zeroBranch CG CH⟫ ] else [ ⟪mainBranch CG CH⟫ ] ]
    else [ ⟪noneRec CG CH⟫ ] ]

/-- The bit (and digit) bound `2 (H + 1)` of the inputs of height at most `H`. -/
abbrev inBits (H : ℕ) : ℕ := 2 * (H + 1)

/-- The digit bound of the entries of both Gram matrices. -/
abbrev gramDigits (n n' H : ℕ) : ℕ := Proj.formDigits n (inBits H) + Proj.formDigits n' (inBits H)

/-- The instruction bound of the main branch, for `A` points of dimensions `n`, `n'` and height
`H`: two Gram tables, the transporter ([Bab16] contract), and `pointCoset` ([KB79] contract) with
at most `A²` generators (`length_autGens_le`). -/
def mainTime (CG : GraphIsoCode OG) (CH : SquareHNFCode OH) {n : ℕ} (X : List (Vec n))
    (n' H : ℕ) : ℕ :=
  GramTableW.time n X.length (inBits H) (inBits H) +
    GramTableW.time n' X.length (inBits H) (inBits H) +
    GramTransporterW.time CG X.length (gramDigits n n' H) +
    PointCosetW.time CH X n' (X.length * X.length) H + 40

/-- **The instruction bound of the base cases.** -/
def time (CG : GraphIsoCode OG) (CH : SquareHNFCode OH) {n : ℕ} (X : List (Vec n))
    (n' H : ℕ) : ℕ :=
  mainTime CG CH X n' H + ZeroCosetW.time + 40

/-- The cells allocated. -/
def alloc (CG : GraphIsoCode OG) (CH : SquareHNFCode OH) {n : ℕ} (X : List (Vec n))
    (n' H : ℕ) : ℕ :=
  GramTableW.alloc n X.length (inBits H) (inBits H) +
    GramTableW.alloc n' X.length (inBits H) (inBits H) +
    GramTransporterW.alloc CG X.length X.length +
    PointCosetW.alloc CH X n' (X.length * X.length) H + ZeroCosetW.alloc + 4

/-- **The record of the empty coset.** -/
theorem noneRec_exec (CG : GraphIsoCode OG) (CH : SquareHNFCode OH) {w : ℕ} (x : Data (R CG CH))
    {n n' F : ℕ} (hf : x.regs (frontier CG CH) = F) (hone : x.regs (one CG CH) = 1)
    (hzero : x.regs (zero CG CH) = 0) (hfit : Fits w (F + 2)) :
    ∃ y, ExecWithin w (noneRec CG CH) x y 5 ∧
      OptCosetAt w y.mem (y.regs (res CG CH)) (none : Option (CosetF n n'))
        (y.regs (frontier CG CH)) ∧
      y.regs (frontier CG CH) = F + 2 ∧ (∀ c < F, y.mem c = x.mem c) ∧
      ∀ q : Fin (R CG CH), q ≠ res CG CH → q ≠ t CG CH → q ≠ frontier CG CH →
        y.regs q = x.regs q := by
  have h1 : Fits w 1 := hfit.of_le (by omega)
  have hf1 : Fits w (F + 1) := hfit.of_le (by omega)
  unfold noneRec
  dsimp only
  wram_exec [hf, hzero, hone]
  exact ⟨⟨by wram_simp; omega, by wram_simp⟩, by wram_simp, fun c hc => by wram_simp,
    fun q h₁ h₂ h₃ => by wram_simp⟩

/-- **The zero-space map.** -/
theorem zeroBranch_exec (CG : GraphIsoCode OG) (CH : SquareHNFCode OH) {w : ℕ}
    (x : Data (R CG CH)) {n n' : ℕ} {X : List (Vec n)} {X' : List (Vec n')} {F : ℕ}
    (hf : x.regs (frontier CG CH) = F) (hone : x.regs (one CG CH) = 1)
    (hpx : VecListAt w x.mem (x.regs (px CG CH)) X.get F)
    (hpx2 : VecListAt w x.mem (x.regs (px2 CG CH)) X'.get F)
    (hfit : Fits w (F + ZeroCosetW.alloc + 2)) :
    ∃ y, ExecWithin w (zeroBranch CG CH) x y (ZeroCosetW.time + 15) ∧
      OptCosetAt w y.mem (y.regs (res CG CH)) (some (zeroCosetF n n'))
        (y.regs (frontier CG CH)) ∧
      y.regs (frontier CG CH) = F + ZeroCosetW.alloc + 2 ∧ (∀ c < F, y.mem c = x.mem c) ∧
      ∀ q : Fin (R CG CH), CG.r + CH.r + 211 ≤ q.val → q ≠ res CG CH → q ≠ t CG CH →
        q ≠ s CG CH → q ≠ frontier CG CH → y.regs q = x.regs q := by
  obtain ⟨PX, hPX⟩ : ∃ v, x.regs (px CG CH) = v := ⟨_, rfl⟩
  obtain ⟨PX2, hPX2⟩ : ∃ v, x.regs (px2 CG CH) = v := ⟨_, rfl⟩
  rw [hPX] at hpx; rw [hPX2] at hpx2
  have hn : x.mem (PX + 1) = n := hpx.2.2.1
  have hn' : x.mem (PX2 + 1) = n' := hpx2.2.2.1
  have hPXf : PX + 1 < F := by have := hpx.1; omega
  have hPX2f : PX2 + 1 < F := by have := hpx2.1; omega
  have hal : ZeroCosetW.alloc = 9 := rfl
  have h1 : Fits w 1 := hfit.of_le (by omega)
  have hinj : (gZ CG CH).Injective := Fin.castLE_injective _
  unfold zeroBranch
  dsimp only
  wram_exec [hPX, hone, hn, hPX2, hn', hf]
  refine WP.name fun x₁ hx₁ => ?_
  obtain ⟨em₁, k₁, e₁, e₂, e₃⟩ : x₁.mem = x.mem ∧
      (∀ q : Fin (R CG CH), CG.r + CH.r + 211 ≤ q.val → q ≠ t CG CH → x₁.regs q = x.regs q) ∧
      x₁.regs (gZ CG CH ZeroCosetW.nn) = n ∧ x₁.regs (gZ CG CH ZeroCosetW.nn2) = n' ∧
      x₁.regs (gZ CG CH ZeroCosetW.frontier) = F := by
    subst hx₁
    refine ⟨rfl, fun q hq h₁ => ?_, by wram_simp, by wram_simp, by wram_simp⟩
    have n₁ := gZ_ne CG CH hq ZeroCosetW.nn
    have n₂ := gZ_ne CG CH hq ZeroCosetW.nn2
    have n₃ := gZ_ne CG CH hq ZeroCosetW.frontier
    wram_simp
  clear hx₁
  wram_call (ZeroCosetW.exec_rename (gZ CG CH) hinj x₁ e₁ e₂ e₃ (hfit.of_le (by omega)))
    with y₁ ⟨hres₁, hC₁, hfr₁, hmem₁, -, -, hout₁⟩
  have o₁ : ∀ q : Fin (R CG CH), CG.r + CH.r + 211 ≤ q.val → y₁.regs q = x₁.regs q :=
    fun q hq => hout₁ q (fun j => gZ_ne CG CH hq j)
  have y₁one : y₁.regs (one CG CH) = 1 := by
    rw [o₁ _ (by simp [one]), k₁ _ (by simp [one]) (by simp [one, t]), hone]
  rw [hal] at hfr₁
  have hfF : Fits w (F + 9 + 1 + 1) := hfit.of_le (by rw [hal] at hfit; omega)
  wram_exec [hres₁, hfr₁, y₁one]
  refine ⟨⟨by wram_simp; omega, by wram_simp, ?_⟩, by wram_simp; omega, fun c hc => ?_,
    fun q hq h₁ h₂ h₃ h₄ => ?_⟩
  · wram_simp
    rw [hfr₁] at hC₁
    refine (hC₁.mono_mem fun c hc => ?_).mono (by omega)
    exact (upd_lt (show c < F + 9 + 1 by omega)).trans (upd_lt hc)
  · wram_simp
    rw [hmem₁ c hc, em₁]
  · wram_simp
    rw [o₁ q hq, k₁ q hq h₂]

/-- The generators returned by `gramTransporter` are `autGens`. -/
theorem snd_eq_autGens_of_gramTransporter {A A' : ℕ} {O : GraphIsoOracle}
    {Γ : Fin A → Fin A → ℚ} {Γ' : Fin A' → Fin A' → ℚ} {σ : Fin A ≃ Fin A'}
    {S : List (Equiv.Perm (Fin A))} (h : gramTransporter O Γ Γ' = some (σ, S)) :
    S = autGens O Γ := by
  unfold gramTransporter at h
  obtain ⟨σ', -, h'⟩ := Option.map_eq_some_iff.1 h
  exact (Prod.ext_iff.1 h').2.symm

set_option maxHeartbeats 8000000 in
/-- **The coset of the Gram-graph transporter.** -/
theorem mainBranch_exec (CG : GraphIsoCode OG) (CH : SquareHNFCode OH) {w : ℕ} (hw : 2 ≤ w)
    (x : Data (R CG CH)) {n n' : ℕ} {G : Matrix (Fin n) (Fin n) ℚ}
    {G' : Matrix (Fin n') (Fin n') ℚ} {X : List (Vec n)} {X' : List (Vec n')} {F H : ℕ}
    (hbeta : x.regs (beta CG CH) = radix w) (hhalf : x.regs (half CG CH) = w / 2)
    (hf : x.regs (frontier CG CH) = F) (hone : x.regs (one CG CH) = 1)
    (hzero : x.regs (zero CG CH) = 0)
    (hpg : MatAt w x.mem (x.regs (pg CG CH)) G F) (hpg2 : MatAt w x.mem (x.regs (pg2 CG CH)) G' F)
    (hpx : VecListAt w x.mem (x.regs (px CG CH)) X.get F)
    (hpx2 : VecListAt w x.mem (x.regs (px2 CG CH)) X'.get F)
    (hGH : ∀ i j, ht (G i j) ≤ H) (hG'H : ∀ i j, ht (G' i j) ≤ H)
    (hXH : ∀ v ∈ X, ∀ j, ht (v j) ≤ H) (hX'H : ∀ v ∈ X', ∀ j, ht (v j) ≤ H)
    (hlen : X.length = X'.length) (hfit : Fits w (F + alloc CG CH X n' H)) :
    ∃ y, ExecWithin w (mainBranch CG CH) x y (mainTime CG CH X n' H) ∧
      OptCosetAt w y.mem (y.regs (res CG CH))
        ((gramTransporter OG (gramMatF G X) (gramMatF G' X')).map
          fun p => pointCoset OH.toHNFOracle.toHermiteOracle X X' p.1 p.2)
        (y.regs (frontier CG CH)) ∧
      F ≤ y.regs (frontier CG CH) ∧ y.regs (frontier CG CH) ≤ F + alloc CG CH X n' H ∧
      (∀ c < F, y.mem c = x.mem c) ∧
      ∀ q : Fin (R CG CH), CG.r + CH.r + 211 ≤ q.val → q.val ≤ CG.r + CH.r + 216 →
        y.regs q = x.regs q := by
  obtain ⟨PG, hPG⟩ : ∃ v, x.regs (pg CG CH) = v := ⟨_, rfl⟩
  obtain ⟨PG2, hPG2⟩ : ∃ v, x.regs (pg2 CG CH) = v := ⟨_, rfl⟩
  obtain ⟨PX, hPX⟩ : ∃ v, x.regs (px CG CH) = v := ⟨_, rfl⟩
  obtain ⟨PX2, hPX2⟩ : ∃ v, x.regs (px2 CG CH) = v := ⟨_, rfl⟩
  rw [hPG] at hpg; rw [hPG2] at hpg2; rw [hPX] at hpx; rw [hPX2] at hpx2
  have hGb : ∀ i j, ratBits (G i j) ≤ inBits H := fun i j => ratBits_le_of_ht (hGH i j)
  have hGd : ∀ i j, ratDigits w (G i j) ≤ inBits H := fun i j =>
    (GramMatW.ratDigits_le_ratBits hw _).trans (hGb i j)
  have hG'b : ∀ i j, ratBits (G' i j) ≤ inBits H := fun i j => ratBits_le_of_ht (hG'H i j)
  have hG'd : ∀ i j, ratDigits w (G' i j) ≤ inBits H := fun i j =>
    (GramMatW.ratDigits_le_ratBits hw _).trans (hG'b i j)
  have hXb : ∀ v ∈ X, ∀ i, ratBits (v i) ≤ inBits H := fun v hv i => ratBits_le_of_ht (hXH v hv i)
  have hXd : ∀ v ∈ X, ∀ i, ratDigits w (v i) ≤ inBits H := fun v hv i =>
    (GramMatW.ratDigits_le_ratBits hw _).trans (hXb v hv i)
  have hX'b : ∀ v ∈ X', ∀ i, ratBits (v i) ≤ inBits H := fun v hv i =>
    ratBits_le_of_ht (hX'H v hv i)
  have hX'd : ∀ v ∈ X', ∀ i, ratDigits w (v i) ≤ inBits H := fun v hv i =>
    (GramMatW.ratDigits_le_ratBits hw _).trans (hX'b v hv i)
  have hΓd : ∀ a b, ratDigits w (gramMatF G X a b) ≤ gramDigits n n' H := fun a b =>
    (GramMatW.sizes_gramMatF hw hGb hGd hXb hXd a b).2.trans (by unfold gramDigits; omega)
  have hΓ'd : ∀ a b, ratDigits w (gramMatF G' X' a b) ≤ gramDigits n n' H := fun a b =>
    (GramMatW.sizes_gramMatF hw hG'b hG'd hX'b hX'd a b).2.trans (by unfold gramDigits; omega)
  have hal : alloc CG CH X n' H = GramTableW.alloc n X.length (inBits H) (inBits H) +
      GramTableW.alloc n' X.length (inBits H) (inBits H) +
      GramTransporterW.alloc CG X.length X.length +
      PointCosetW.alloc CH X n' (X.length * X.length) H + ZeroCosetW.alloc + 4 := rfl
  rw [hal] at hfit ⊢
  have hinjG : (gG CG CH).Injective := Fin.castLE_injective _
  have hinjT : (gT CG CH).Injective := Fin.castLE_injective _
  have hinjP : (gP CG CH).Injective := Fin.castLE_injective _
  have h1 : Fits w 1 := fits_one (by omega)
  unfold mainBranch
  dsimp only
  -- 1. the Gram matrix of `X`
  wram_exec [hPG, hPX, hbeta, hhalf, hf]
  refine WP.name fun x₁ hx₁ => ?_
  obtain ⟨em₁, k₁, e₁, e₂, e₃, e₄, e₅⟩ : x₁.mem = x.mem ∧
      (∀ q : Fin (R CG CH), CG.r + CH.r + 211 ≤ q.val → x₁.regs q = x.regs q) ∧
      x₁.regs (gG CG CH GramTableW.pg) = PG ∧ x₁.regs (gG CG CH GramTableW.pv) = PX ∧
      x₁.regs (gG CG CH GramTableW.beta) = radix w ∧ x₁.regs (gG CG CH GramTableW.half) = w / 2 ∧
      x₁.regs (gG CG CH GramTableW.frontier) = F := by
    subst hx₁
    refine ⟨rfl, fun q hq => ?_, by wram_simp [hPG], by wram_simp [hPX], by wram_simp [hbeta],
      by wram_simp [hhalf], by wram_simp [hf]⟩
    have n₁ := gG_ne CG CH hq GramTableW.pg
    have n₂ := gG_ne CG CH hq GramTableW.pv
    have n₃ := gG_ne CG CH hq GramTableW.beta
    have n₄ := gG_ne CG CH hq GramTableW.half
    have n₅ := gG_ne CG CH hq GramTableW.frontier
    wram_simp
  clear hx₁
  wram_call (GramMatW.exec hw (x₁.comap (gG CG CH)) (G := G) (X := X) (f := F) (β := inBits H)
      (ℓ := inBits H) e₃ e₄ e₅
      (by show MatAt w x₁.mem (x₁.regs (gG CG CH GramTableW.pg)) G F; rw [em₁, e₁]; exact hpg)
      (by show VecListAt w x₁.mem (x₁.regs (gG CG CH GramTableW.pv)) X.get F; rw [em₁, e₂]
          exact hpx)
      hGb hGd hXb hXd (hfit.of_le (by omega)))
    renamed hinjG with y₁ ⟨⟨hres₁, hM₁, hfr₁, hmem₁, -, -⟩, hout₁⟩
  obtain ⟨F₁, hF₁⟩ : ∃ v, y₁.regs (gG CG CH GramTableW.frontier) = v := ⟨_, rfl⟩
  have hres₁' : y₁.regs (gG CG CH GramTableW.res) = F := hres₁
  have hM₁' : MatAt w y₁.mem F (gramMatF G X) F₁ := by rw [← hF₁]; exact hM₁
  have hlo₁ : F ≤ F₁ := by have := hM₁'.1; omega
  have hhi₁ : F₁ ≤ F + GramTableW.alloc n X.length (inBits H) (inBits H) := hF₁ ▸ hfr₁
  have o₁ : ∀ q : Fin (R CG CH), CG.r + CH.r + 211 ≤ q.val → y₁.regs q = x.regs q := fun q hq =>
    by rw [hout₁ q (gG_ne CG CH hq), k₁ q hq]
  have m₁ : ∀ c < F, y₁.mem c = x.mem c := fun c hc => by rw [hmem₁ c hc, em₁]
  have y₁pg2 : y₁.regs (pg2 CG CH) = PG2 := by rw [o₁ _ (by simp [pg2]), hPG2]
  have y₁px2 : y₁.regs (px2 CG CH) = PX2 := by rw [o₁ _ (by simp [px2]), hPX2]
  have y₁beta : y₁.regs (beta CG CH) = radix w := by rw [o₁ _ (by simp [beta]), hbeta]
  have y₁half : y₁.regs (half CG CH) = w / 2 := by rw [o₁ _ (by simp [half]), hhalf]
  -- 2. the Gram matrix of `X'`
  wram_exec [hres₁', hF₁, y₁pg2, y₁px2, y₁beta, y₁half]
  refine WP.name fun x₂ hx₂ => ?_
  obtain ⟨em₂, k₂, f₁, f₂, f₃, f₄, f₅, x₂g1⟩ : x₂.mem = y₁.mem ∧
      (∀ q : Fin (R CG CH), CG.r + CH.r + 211 ≤ q.val → q ≠ g1 CG CH → q ≠ frontier CG CH →
        x₂.regs q = y₁.regs q) ∧
      x₂.regs (gG CG CH GramTableW.pg) = PG2 ∧ x₂.regs (gG CG CH GramTableW.pv) = PX2 ∧
      x₂.regs (gG CG CH GramTableW.beta) = radix w ∧ x₂.regs (gG CG CH GramTableW.half) = w / 2 ∧
      x₂.regs (gG CG CH GramTableW.frontier) = F₁ ∧ x₂.regs (g1 CG CH) = F := by
    subst hx₂
    refine ⟨rfl, fun q hq h₁ h₂ => ?_, by wram_simp, by wram_simp, by wram_simp, by wram_simp,
      by wram_simp, by wram_simp⟩
    have n₁ := gG_ne CG CH hq GramTableW.pg
    have n₂ := gG_ne CG CH hq GramTableW.pv
    have n₃ := gG_ne CG CH hq GramTableW.beta
    have n₄ := gG_ne CG CH hq GramTableW.half
    have n₅ := gG_ne CG CH hq GramTableW.frontier
    wram_simp
  clear hx₂
  wram_call (GramMatW.exec hw (x₂.comap (gG CG CH)) (G := G') (X := X') (f := F₁) (β := inBits H)
      (ℓ := inBits H) f₃ f₄ f₅
      (by show MatAt w x₂.mem (x₂.regs (gG CG CH GramTableW.pg)) G' F₁; rw [em₂, f₁]
          exact RatVec.matAt_mono (hpg2.mono_mem fun c hc => m₁ c hc) hlo₁)
      (by show VecListAt w x₂.mem (x₂.regs (gG CG CH GramTableW.pv)) X'.get F₁; rw [em₂, f₂]
          exact (hpx2.mono_mem fun c hc => m₁ c hc).mono_cosets hlo₁)
      hG'b hG'd hX'b hX'd (hfit.of_le (by rw [← hlen]; omega)))
    renamed hinjG with y₂ ⟨⟨hres₂, hM₂, hfr₂, hmem₂, -, -⟩, hout₂⟩
  obtain ⟨F₂, hF₂⟩ : ∃ v, y₂.regs (gG CG CH GramTableW.frontier) = v := ⟨_, rfl⟩
  have hres₂' : y₂.regs (gG CG CH GramTableW.res) = F₁ := hres₂
  have hM₂' : MatAt w y₂.mem F₁ (gramMatF G' X') F₂ := by rw [← hF₂]; exact hM₂
  have hlo₂ : F₁ ≤ F₂ := by have := hM₂'.1; omega
  have hhi₂ : F₂ ≤ F₁ + GramTableW.alloc n' X.length (inBits H) (inBits H) := by
    rw [hlen]; exact hF₂ ▸ hfr₂
  have o₂ : ∀ q : Fin (R CG CH), CG.r + CH.r + 211 ≤ q.val → q ≠ g1 CG CH →
      q ≠ frontier CG CH → y₂.regs q = y₁.regs q := fun q hq h₁ h₂ => by
    rw [hout₂ q (gG_ne CG CH hq), k₂ q hq h₁ h₂]
  have m₂ : ∀ c < F₁, y₂.mem c = y₁.mem c := fun c hc => by rw [hmem₂ c hc, em₂]
  have y₂g1 : y₂.regs (g1 CG CH) = F := by rw [hout₂ _ (gG_ne CG CH (by simp [g1])), x₂g1]
  have y₂beta : y₂.regs (beta CG CH) = radix w := by
    rw [o₂ _ (by simp [beta]) (by simp [beta, g1]) (by simp [beta, frontier]), y₁beta]
  have y₂half : y₂.regs (half CG CH) = w / 2 := by
    rw [o₂ _ (by simp [half]) (by simp [half, g1]) (by simp [half, frontier]), y₁half]
  -- 3. the transporter
  wram_exec [hres₂', hF₂, y₂g1, y₂beta, y₂half]
  refine WP.name fun x₃ hx₃ => ?_
  obtain ⟨em₃, k₃, g₁, g₂, g₃, g₄, g₅⟩ : x₃.mem = y₂.mem ∧
      (∀ q : Fin (R CG CH), CG.r + CH.r + 211 ≤ q.val → q ≠ g2 CG CH → q ≠ frontier CG CH →
        x₃.regs q = y₂.regs q) ∧
      x₃.regs (gT CG CH (GramTransporterW.pg CG)) = F ∧
      x₃.regs (gT CG CH (GramTransporterW.pg2 CG)) = F₁ ∧
      x₃.regs (gT CG CH (GramTransporterW.beta CG)) = radix w ∧
      x₃.regs (gT CG CH (GramTransporterW.half CG)) = w / 2 ∧
      x₃.regs (gT CG CH (GramTransporterW.frontier CG)) = F₂ := by
    subst hx₃
    refine ⟨rfl, fun q hq h₁ h₂ => ?_, by wram_simp, by wram_simp, by wram_simp, by wram_simp,
      by wram_simp⟩
    have n₁ := gT_ne CG CH hq (GramTransporterW.pg CG)
    have n₂ := gT_ne CG CH hq (GramTransporterW.pg2 CG)
    have n₃ := gT_ne CG CH hq (GramTransporterW.beta CG)
    have n₄ := gT_ne CG CH hq (GramTransporterW.half CG)
    have n₅ := gT_ne CG CH hq (GramTransporterW.frontier CG)
    wram_simp
  clear hx₃
  wram_call (GramTransporterW.exec CG hw (x₃.comap (gT CG CH)) (Γ := gramMatF G X)
      (Γ' := gramMatF G' X') (ℓ := gramDigits n n' H) (f := F₂) g₃ g₄ g₅
      (by show MatAt w x₃.mem (x₃.regs (gT CG CH (GramTransporterW.pg CG))) _ F₂; rw [em₃, g₁]
          exact RatVec.matAt_mono (hM₁'.mono_mem fun c hc => m₂ c hc) hlo₂)
      (by show MatAt w x₃.mem (x₃.regs (gT CG CH (GramTransporterW.pg2 CG))) _ F₂; rw [em₃, g₂]
          exact hM₂')
      hΓd hΓ'd (by rw [← hlen]; exact hfit.of_le (by omega)))
    renamed hinjT with y₃ ⟨⟨hfl₃, hσS₃, hlo₃, hhi₃, hmem₃, -, -, -, -⟩, hout₃⟩
  obtain ⟨F₃, hF₃⟩ : ∃ v, y₃.regs (gT CG CH (GramTransporterW.frontier CG)) = v := ⟨_, rfl⟩
  have hlo₃' : F₂ ≤ F₃ := hF₃ ▸ hlo₃
  have hhi₃' : F₃ ≤ F₂ + GramTransporterW.alloc CG X.length X.length := by
    have h := hF₃ ▸ hhi₃
    rwa [← hlen] at h
  have o₃ : ∀ q : Fin (R CG CH), CG.r + CH.r + 211 ≤ q.val → q ≠ g2 CG CH →
      q ≠ frontier CG CH → y₃.regs q = y₂.regs q := fun q hq h₁ h₂ => by
    rw [hout₃ q (gT_ne CG CH hq), k₃ q hq h₁ h₂]
  have m₃ : ∀ c < F₂, y₃.mem c = y₂.mem c := fun c hc => by rw [hmem₃ c hc, em₃]
  have m₁₃ : ∀ c < F, y₃.mem c = x.mem c := fun c hc => by
    rw [m₃ c (by omega), m₂ c (by omega), m₁ c hc]
  have hreg₃ : ∀ q : Fin (R CG CH), CG.r + CH.r + 211 ≤ q.val → q ≠ g1 CG CH → q ≠ g2 CG CH →
      q ≠ frontier CG CH → y₃.regs q = x.regs q := fun q hq h₁ h₂ h₃ => by
    rw [o₃ q hq h₂ h₃, o₂ q hq h₁ h₃, o₁ q hq]
  have y₃one : y₃.regs (one CG CH) = 1 := by
    rw [hreg₃ _ (by simp [one]) (by simp [one, g1]) (by simp [one, g2]) (by simp [one, frontier]),
      hone]
  have hfl₃' : y₃.regs (gT CG CH (GramTransporterW.flag CG)) =
      (gramTransporter OG (gramMatF G X) (gramMatF G' X')).isSome.toNat := hfl₃
  have hT₁ : GramTableW.time n' X'.length (inBits H) (inBits H) =
      GramTableW.time n' X.length (inBits H) (inBits H) := by rw [hlen]
  have hmt : mainTime CG CH X n' H = GramTableW.time n X.length (inBits H) (inBits H) +
      GramTableW.time n' X.length (inBits H) (inBits H) +
      GramTransporterW.time CG X.length (gramDigits n n' H) +
      PointCosetW.time CH X n' (X.length * X.length) H + 40 := rfl
  rcases hgt : gramTransporter OG (gramMatF G X) (gramMatF G' X') with _ | ⟨σ, S⟩
  · -- no Gram isomorphism: the empty coset
    have hfl0 : y₃.regs (gT CG CH (GramTransporterW.flag CG)) = 0 := by rw [hfl₃', hgt]; rfl
    wram_exec [hF₃, hfl0, y₃one]
    wram_call (noneRec_exec CG CH (n := n) (n' := n') _ (F := F₃) (by wram_simp)
        (by wram_simp [y₃one])
        (by wram_simp; rw [hreg₃ _ (by simp [zero]) (by simp [zero, g1]) (by simp [zero, g2])
          (by simp [zero, frontier]), hzero])
        (hfit.of_le (by omega)))
      with y₄ ⟨hN₄, hfr₄, hmem₄, hR₄⟩
    refine ⟨by rw [hmt]; omega, hN₄, by omega, by omega,
      fun c hc => by rw [hmem₄ c (by omega)]; wram_simp; exact m₁₃ c hc, fun q h₁ h₂ => ?_⟩
    rw [hR₄ q (fun h => by subst h; simp [res] at h₂) (fun h => by subst h; simp [t] at h₂)
      (fun h => by subst h; simp [frontier] at h₂)]
    wram_simp
    rw [hreg₃ q h₁ (fun h => by subst h; simp [g1] at h₂) (fun h => by subst h; simp [g2] at h₂)
      (fun h => by subst h; simp [frontier] at h₂)]
  · -- a Gram isomorphism: the coset of its data
    have hfl1 : y₃.regs (gT CG CH (GramTransporterW.flag CG)) = 1 := by rw [hfl₃', hgt]; rfl
    obtain ⟨hσ₃, hS₃⟩ := hσS₃ σ S hgt
    have hSeq := snd_eq_autGens_of_gramTransporter hgt
    have hSl : S.length ≤ X.length * X.length := by rw [hSeq]; exact length_autGens_le OG _
    obtain ⟨Pσ, hPσ⟩ : ∃ v, y₃.regs (gT CG CH (GramTransporterW.resσ CG)) = v := ⟨_, rfl⟩
    obtain ⟨PS, hPS⟩ : ∃ v, y₃.regs (gT CG CH (GramTransporterW.resS CG)) = v := ⟨_, rfl⟩
    rw [hPσ, hF₃] at hσ₃
    rw [hPS, hF₃] at hS₃
    have y₃px : y₃.regs (px CG CH) = PX := by
      rw [hreg₃ _ (by simp [px]) (by simp [px, g1]) (by simp [px, g2]) (by simp [px, frontier]),
        hPX]
    have y₃px2 : y₃.regs (px2 CG CH) = PX2 := by
      rw [hreg₃ _ (by simp [px2]) (by simp [px2, g1]) (by simp [px2, g2])
        (by simp [px2, frontier]), hPX2]
    have y₃beta : y₃.regs (beta CG CH) = radix w := by
      rw [hreg₃ _ (by simp [beta]) (by simp [beta, g1]) (by simp [beta, g2])
        (by simp [beta, frontier]), hbeta]
    have y₃half : y₃.regs (half CG CH) = w / 2 := by
      rw [hreg₃ _ (by simp [half]) (by simp [half, g1]) (by simp [half, g2])
        (by simp [half, frontier]), hhalf]
    have hPA := PointCosetW.alloc_mono CH X n' H hSl
    have hPT := PointCosetW.time_mono CH X n' H hSl
    wram_exec [hF₃, hfl1, y₃one, y₃px, y₃px2, hPσ, hPS, y₃beta, y₃half]
    refine WP.name fun x₄ hx₄ => ?_
    obtain ⟨em₄, k₄, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ : x₄.mem = y₃.mem ∧
        (∀ q : Fin (R CG CH), CG.r + CH.r + 211 ≤ q.val → q ≠ frontier CG CH → q ≠ t CG CH →
          q ≠ g1 CG CH → q ≠ g2 CG CH → x₄.regs q = y₃.regs q) ∧
        x₄.regs (gP CG CH (PointCosetW.px CH)) = PX ∧
        x₄.regs (gP CG CH (PointCosetW.px2 CH)) = PX2 ∧
        x₄.regs (gP CG CH (PointCosetW.psg CH)) = Pσ ∧
        x₄.regs (gP CG CH (PointCosetW.pS CH)) = PS ∧
        x₄.regs (gP CG CH (PointCosetW.beta CH)) = radix w ∧
        x₄.regs (gP CG CH (PointCosetW.half CH)) = w / 2 ∧
        x₄.regs (gP CG CH (PointCosetW.frontier CH)) = F₃ := by
      subst hx₄
      refine ⟨rfl, fun q hq h₁ h₂ h₃ h₄ => ?_, by wram_simp, by wram_simp, by wram_simp,
        by wram_simp, by wram_simp, by wram_simp, by wram_simp⟩
      have n₁ := gP_ne CG CH hq (PointCosetW.px CH)
      have n₂ := gP_ne CG CH hq (PointCosetW.px2 CH)
      have n₃ := gP_ne CG CH hq (PointCosetW.psg CH)
      have n₄ := gP_ne CG CH hq (PointCosetW.pS CH)
      have n₅ := gP_ne CG CH hq (PointCosetW.beta CH)
      have n₆ := gP_ne CG CH hq (PointCosetW.half CH)
      have n₇ := gP_ne CG CH hq (PointCosetW.frontier CH)
      wram_simp
    clear hx₄
    wram_call (PointCosetW.exec CH hw (x₄.comap (gP CG CH)) (X := X) (X' := X') (σ := σ)
        (S := S) (f := F₃) (H := H) h₅ h₆ h₇
        (by show VecListAt w x₄.mem (x₄.regs (gP CG CH (PointCosetW.px CH))) X.get F₃
            rw [em₄, h₁]; exact (hpx.mono_mem fun c hc => m₁₃ c hc).mono_cosets (by omega))
        (by show VecListAt w x₄.mem (x₄.regs (gP CG CH (PointCosetW.px2 CH))) X'.get F₃
            rw [em₄, h₂]; exact (hpx2.mono_mem fun c hc => m₁₃ c hc).mono_cosets (by omega))
        (by show FinEquivAt w x₄.mem (x₄.regs (gP CG CH (PointCosetW.psg CH))) σ F₃
            rw [em₄, h₃]; exact hσ₃)
        (by show PermListAt w x₄.mem (x₄.regs (gP CG CH (PointCosetW.pS CH))) S F₃
            rw [em₄, h₄]; exact hS₃)
        hXH hX'H (hfit.of_le (by omega)))
      renamed hinjP with y₄ ⟨⟨hC₄, hlo₄, hhi₄, hmem₄, -, -, -, -, -, -⟩, hout₄⟩
    obtain ⟨RC, hRC⟩ : ∃ v, y₄.regs (gP CG CH (PointCosetW.res CH)) = v := ⟨_, rfl⟩
    obtain ⟨F₄, hF₄⟩ : ∃ v, y₄.regs (gP CG CH (PointCosetW.frontier CH)) = v := ⟨_, rfl⟩
    have hC₄' : CosetAt w y₄.mem RC (pointCoset OH.toHNFOracle.toHermiteOracle X X' σ S) F₄ := by
      rw [← hRC, ← hF₄]; exact hC₄
    have hlo₄' : F₃ ≤ F₄ := hF₄ ▸ hlo₄
    have hhi₄' : F₄ ≤ F₃ + PointCosetW.alloc CH X n' S.length H := hF₄ ▸ hhi₄
    have o₄ : ∀ q : Fin (R CG CH), CG.r + CH.r + 211 ≤ q.val → y₄.regs q = x₄.regs q :=
      fun q hq => hout₄ q (gP_ne CG CH hq)
    have m₄ : ∀ c < F₃, y₄.mem c = y₃.mem c := fun c hc => by rw [hmem₄ c hc, em₄]
    have y₄one : y₄.regs (one CG CH) = 1 := by
      rw [o₄ _ (by simp [one]), k₄ _ (by simp [one]) (by simp [one, frontier]) (by simp [one, t])
        (by simp [one, g1]) (by simp [one, g2]), y₃one]
    have hfF₄ : Fits w (F₄ + 1 + 1) := hfit.of_le (by omega)
    wram_exec [hRC, hF₄, y₄one]
    refine ⟨⟨by wram_simp; omega, by wram_simp, ?_⟩,
      by wram_simp; omega, by wram_simp; omega, fun c hc => ?_, fun q h₁ h₂ => ?_⟩
    · wram_simp
      refine (hC₄'.mono_mem fun c hc => ?_).mono (by omega)
      exact (upd_lt (show c < F₄ + 1 by omega)).trans (upd_lt hc)
    · wram_simp
      rw [m₄ c (by omega), m₁₃ c hc]
    · wram_simp
      rw [o₄ q h₁, k₄ q h₁ (fun h => by subst h; simp [frontier] at h₂)
        (fun h => by subst h; simp [t] at h₂) (fun h => by subst h; simp [g1] at h₂)
        (fun h => by subst h; simp [g2] at h₂),
        hreg₃ q h₁ (fun h => by subst h; simp [g1] at h₂) (fun h => by subst h; simp [g2] at h₂)
        (fun h => by subst h; simp [frontier] at h₂)]

set_option maxHeartbeats 4000000 in
/-- **The base cases of Step 1 on the word RAM** (`baseCaseF`). For the cited programs `CG` of
[Bab16] (`GraphIsoCode OG`) and `CH` of [KB79] (`SquareHNFCode OH`), Gram matrices `G` at `pg`,
`G'` at `pg2` (`MatAt`) and points `X` at `px`, `X'` at `px2` (`VecListAt`) below the frontier
`f`, all entries of height at most `H`, the radix in `beta`, `w / 2` in `half`, and
`f + alloc CG CH X n' H` fitting a word, the program leaves in `res` the address of
`baseCaseF OG H G G' X X'` (`OptCosetAt`) for the Hermite oracle `H` derived from `OH`, within
`time CG CH X n' H` instructions. Memory below `f` and the input registers are unchanged. -/
theorem exec (CG : GraphIsoCode OG) (CH : SquareHNFCode OH) {w : ℕ} (hw : 2 ≤ w)
    (x : Data (R CG CH)) {n n' : ℕ} {G : Matrix (Fin n) (Fin n) ℚ}
    {G' : Matrix (Fin n') (Fin n') ℚ} {X : List (Vec n)} {X' : List (Vec n')} {f H : ℕ}
    (hbeta : x.regs (beta CG CH) = radix w) (hhalf : x.regs (half CG CH) = w / 2)
    (hf : x.regs (frontier CG CH) = f)
    (hpg : MatAt w x.mem (x.regs (pg CG CH)) G f) (hpg2 : MatAt w x.mem (x.regs (pg2 CG CH)) G' f)
    (hpx : VecListAt w x.mem (x.regs (px CG CH)) X.get f)
    (hpx2 : VecListAt w x.mem (x.regs (px2 CG CH)) X'.get f)
    (hGH : ∀ i j, ht (G i j) ≤ H) (hG'H : ∀ i j, ht (G' i j) ≤ H)
    (hXH : ∀ v ∈ X, ∀ j, ht (v j) ≤ H) (hX'H : ∀ v ∈ X', ∀ j, ht (v j) ≤ H)
    (hfit : Fits w (f + alloc CG CH X n' H)) :
    ∃ y, ExecWithin w (program CG CH) x y (time CG CH X n' H) ∧
      OptCosetAt w y.mem (y.regs (res CG CH))
        (baseCaseF OG OH.toHNFOracle.toHermiteOracle G G' X X') (y.regs (frontier CG CH)) ∧
      f ≤ y.regs (frontier CG CH) ∧ y.regs (frontier CG CH) ≤ f + alloc CG CH X n' H ∧
      (∀ c < f, y.mem c = x.mem c) ∧ y.regs (pg CG CH) = x.regs (pg CG CH) ∧
      y.regs (pg2 CG CH) = x.regs (pg2 CG CH) ∧ y.regs (px CG CH) = x.regs (px CG CH) ∧
      y.regs (px2 CG CH) = x.regs (px2 CG CH) ∧ y.regs (beta CG CH) = radix w ∧
      y.regs (half CG CH) = w / 2 := by
  obtain ⟨PX, hPX⟩ : ∃ v, x.regs (px CG CH) = v := ⟨_, rfl⟩
  obtain ⟨PX2, hPX2⟩ : ∃ v, x.regs (px2 CG CH) = v := ⟨_, rfl⟩
  have hXl : x.mem PX = X.length := by rw [← hPX]; exact hpx.2.1
  have hX'l : x.mem PX2 = X'.length := by rw [← hPX2]; exact hpx2.2.1
  have h1 : Fits w 1 := fits_one (by omega)
  have h2 : Fits w 2 := (fits_self w).of_le hw
  have hal : alloc CG CH X n' H = GramTableW.alloc n X.length (inBits H) (inBits H) +
      GramTableW.alloc n' X.length (inBits H) (inBits H) +
      GramTransporterW.alloc CG X.length X.length +
      PointCosetW.alloc CH X n' (X.length * X.length) H + ZeroCosetW.alloc + 4 := rfl
  have hT : time CG CH X n' H = mainTime CG CH X n' H + ZeroCosetW.time + 40 := rfl
  -- the registers preserved by every branch
  have keep : ∀ (y : Data (R CG CH)), (∀ q : Fin (R CG CH), CG.r + CH.r + 211 ≤ q.val →
      q.val ≤ CG.r + CH.r + 216 → y.regs q = x.regs q) →
      y.regs (pg CG CH) = x.regs (pg CG CH) ∧ y.regs (pg2 CG CH) = x.regs (pg2 CG CH) ∧
      y.regs (px CG CH) = x.regs (px CG CH) ∧ y.regs (px2 CG CH) = x.regs (px2 CG CH) ∧
      y.regs (beta CG CH) = radix w ∧ y.regs (half CG CH) = w / 2 := fun y hy =>
    ⟨hy _ (by simp [pg]) (by simp [pg]), hy _ (by simp [pg2]) (by simp [pg2]),
      hy _ (by simp [px]) (by simp [px]), hy _ (by simp [px2]) (by simp [px2]),
      (hy _ (by simp [beta]) (by simp [beta])).trans hbeta,
      (hy _ (by simp [half]) (by simp [half])).trans hhalf⟩
  unfold program
  dsimp only
  by_cases hlen : X.length = X'.length
  · by_cases hA : X'.length < 2
    · -- `|X| = |X'| ≤ 1`: the zero-space map
      rw [baseCaseF_eq_zeroCosetF hlen (by omega)]
      wram_exec [hPX, hPX2, hXl, hX'l, hlen, hA]
      refine WP.name fun x₁ hx₁ => ?_
      obtain ⟨em₁, k₁, x₁fr, x₁one⟩ : x₁.mem = x.mem ∧
          (∀ q : Fin (R CG CH), q ≠ one CG CH → q ≠ zero CG CH → q ≠ two CG CH → q ≠ a CG CH →
            q ≠ b CG CH → x₁.regs q = x.regs q) ∧
          x₁.regs (frontier CG CH) = f ∧ x₁.regs (one CG CH) = 1 := by
        subst hx₁
        exact ⟨rfl, fun q h₁ h₂ h₃ h₄ h₅ => by wram_simp, by wram_simp [hf], by wram_simp⟩
      clear hx₁
      have kk : ∀ q : Fin (R CG CH), CG.r + CH.r + 211 ≤ q.val → q.val ≤ CG.r + CH.r + 216 →
          x₁.regs q = x.regs q := fun q h₁ h₂ =>
        k₁ q (fun h => by subst h; simp [one] at h₂) (fun h => by subst h; simp [zero] at h₂)
          (fun h => by subst h; simp [two] at h₂) (fun h => by subst h; simp [a] at h₂)
          (fun h => by subst h; simp [b] at h₂)
      wram_call (zeroBranch_exec CG CH x₁ (X := X) (X' := X') (F := f) x₁fr x₁one
          (by rw [em₁, kk _ (by simp [px]) (by simp [px])]; exact hpx)
          (by rw [em₁, kk _ (by simp [px2]) (by simp [px2])]; exact hpx2)
          (hfit.of_le (by rw [hal]; omega)))
        with y ⟨hC, hfr, hmem, hR⟩
      refine ⟨by rw [hT]; omega, hC, by omega, by rw [hfr, hal]; omega,
        fun c hc => by rw [hmem c hc, em₁], keep y fun q h₁ h₂ => ?_⟩
      rw [hR q h₁ (fun h => by subst h; simp [res] at h₂) (fun h => by subst h; simp [t] at h₂)
        (fun h => by subst h; simp [s] at h₂) (fun h => by subst h; simp [frontier] at h₂),
        kk q h₁ h₂]
    · -- `|X| = |X'| ≥ 2`: the coset of the Gram-graph transporter
      rw [baseCaseF_eq_map hlen (by omega)]
      wram_exec [hPX, hPX2, hXl, hX'l, hlen, hA]
      refine WP.name fun x₁ hx₁ => ?_
      obtain ⟨em₁, k₁, x₁fr, x₁one, x₁zero⟩ : x₁.mem = x.mem ∧
          (∀ q : Fin (R CG CH), q ≠ one CG CH → q ≠ zero CG CH → q ≠ two CG CH → q ≠ a CG CH →
            q ≠ b CG CH → x₁.regs q = x.regs q) ∧
          x₁.regs (frontier CG CH) = f ∧ x₁.regs (one CG CH) = 1 ∧ x₁.regs (zero CG CH) = 0 := by
        subst hx₁
        exact ⟨rfl, fun q h₁ h₂ h₃ h₄ h₅ => by wram_simp, by wram_simp [hf], by wram_simp,
          by wram_simp⟩
      clear hx₁
      have kk : ∀ q : Fin (R CG CH), CG.r + CH.r + 211 ≤ q.val → q.val ≤ CG.r + CH.r + 216 →
          x₁.regs q = x.regs q := fun q h₁ h₂ =>
        k₁ q (fun h => by subst h; simp [one] at h₂) (fun h => by subst h; simp [zero] at h₂)
          (fun h => by subst h; simp [two] at h₂) (fun h => by subst h; simp [a] at h₂)
          (fun h => by subst h; simp [b] at h₂)
      wram_call (mainBranch_exec CG CH hw x₁ (G := G) (G' := G') (X := X) (X' := X') (F := f)
          (H := H) (by rw [kk _ (by simp [beta]) (by simp [beta]), hbeta])
          (by rw [kk _ (by simp [half]) (by simp [half]), hhalf]) x₁fr x₁one x₁zero
          (by rw [em₁, kk _ (by simp [pg]) (by simp [pg])]; exact hpg)
          (by rw [em₁, kk _ (by simp [pg2]) (by simp [pg2])]; exact hpg2)
          (by rw [em₁, kk _ (by simp [px]) (by simp [px])]; exact hpx)
          (by rw [em₁, kk _ (by simp [px2]) (by simp [px2])]; exact hpx2)
          hGH hG'H hXH hX'H hlen hfit)
        with y ⟨hC, hlo, hhi, hmem, hR⟩
      refine ⟨by rw [hT]; omega, hC, hlo, hhi, fun c hc => by rw [hmem c hc, em₁],
        keep y fun q h₁ h₂ => by rw [hR q h₁ h₂, kk q h₁ h₂]⟩
  · -- unequal sizes: the empty coset
    rw [baseCaseF_eq_none_of_length_ne hlen]
    wram_exec [hPX, hPX2, hXl, hX'l, hlen]
    refine WP.name fun x₁ hx₁ => ?_
    obtain ⟨em₁, k₁, x₁fr, x₁one, x₁zero⟩ : x₁.mem = x.mem ∧
        (∀ q : Fin (R CG CH), q ≠ one CG CH → q ≠ zero CG CH → q ≠ two CG CH → q ≠ a CG CH →
          q ≠ b CG CH → x₁.regs q = x.regs q) ∧
        x₁.regs (frontier CG CH) = f ∧ x₁.regs (one CG CH) = 1 ∧ x₁.regs (zero CG CH) = 0 := by
      subst hx₁
      exact ⟨rfl, fun q h₁ h₂ h₃ h₄ h₅ => by wram_simp, by wram_simp [hf], by wram_simp,
        by wram_simp⟩
    clear hx₁
    have kk : ∀ q : Fin (R CG CH), CG.r + CH.r + 211 ≤ q.val → q.val ≤ CG.r + CH.r + 216 →
        x₁.regs q = x.regs q := fun q h₁ h₂ =>
      k₁ q (fun h => by subst h; simp [one] at h₂) (fun h => by subst h; simp [zero] at h₂)
        (fun h => by subst h; simp [two] at h₂) (fun h => by subst h; simp [a] at h₂)
        (fun h => by subst h; simp [b] at h₂)
    wram_call (noneRec_exec CG CH (n := n) (n' := n') x₁ (F := f) x₁fr x₁one x₁zero
        (hfit.of_le (by rw [hal]; omega)))
      with y ⟨hN, hfr, hmem, hR⟩
    refine ⟨by rw [hT]; omega, hN, by omega, by rw [hfr, hal]; omega,
      fun c hc => by rw [hmem c hc, em₁], keep y fun q h₁ h₂ => ?_⟩
    rw [hR q (fun h => by subst h; simp [res] at h₂) (fun h => by subst h; simp [t] at h₂)
      (fun h => by subst h; simp [frontier] at h₂), kk q h₁ h₂]

/-- **The base cases of Step 1 on renamed registers.** -/
theorem exec_rename (CG : GraphIsoCode OG) (CH : SquareHNFCode OH) {r w : ℕ}
    (g : Fin (R CG CH) → Fin r) (hg : g.Injective) (hw : 2 ≤ w) (x : Data r) {n n' : ℕ}
    {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ} {X : List (Vec n)}
    {X' : List (Vec n')} {f H : ℕ}
    (hbeta : x.regs (g (beta CG CH)) = radix w) (hhalf : x.regs (g (half CG CH)) = w / 2)
    (hf : x.regs (g (frontier CG CH)) = f)
    (hpg : MatAt w x.mem (x.regs (g (pg CG CH))) G f)
    (hpg2 : MatAt w x.mem (x.regs (g (pg2 CG CH))) G' f)
    (hpx : VecListAt w x.mem (x.regs (g (px CG CH))) X.get f)
    (hpx2 : VecListAt w x.mem (x.regs (g (px2 CG CH))) X'.get f)
    (hGH : ∀ i j, ht (G i j) ≤ H) (hG'H : ∀ i j, ht (G' i j) ≤ H)
    (hXH : ∀ v ∈ X, ∀ j, ht (v j) ≤ H) (hX'H : ∀ v ∈ X', ∀ j, ht (v j) ≤ H)
    (hfit : Fits w (f + alloc CG CH X n' H)) :
    ∃ y, ExecWithin w ((program CG CH).rename g) x y (time CG CH X n' H) ∧
      OptCosetAt w y.mem (y.regs (g (res CG CH)))
        (baseCaseF OG OH.toHNFOracle.toHermiteOracle G G' X X') (y.regs (g (frontier CG CH))) ∧
      f ≤ y.regs (g (frontier CG CH)) ∧ y.regs (g (frontier CG CH)) ≤ f + alloc CG CH X n' H ∧
      (∀ c < f, y.mem c = x.mem c) ∧ y.regs (g (pg CG CH)) = x.regs (g (pg CG CH)) ∧
      y.regs (g (pg2 CG CH)) = x.regs (g (pg2 CG CH)) ∧
      y.regs (g (px CG CH)) = x.regs (g (px CG CH)) ∧
      y.regs (g (px2 CG CH)) = x.regs (g (px2 CG CH)) ∧ y.regs (g (beta CG CH)) = radix w ∧
      y.regs (g (half CG CH)) = w / 2 ∧ ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec CG CH hw (x.comap g) hbeta hhalf hf hpg hpg2 hpx hpx2 hGH
      hG'H hXH hX'H hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, hframe⟩

end BaseCaseW

end BaseCosetsW

end SingleExponentialLIP.WordRAM
