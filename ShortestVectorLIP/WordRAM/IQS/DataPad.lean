import ShortestVectorLIP.WordRAM.IQS.Data
import ShortestVectorLIP.WordRAM.IQS.Layout

/-!
# [IQS18] on the word RAM, II: the input family

The oracle `Algorithm.iqsShrunkRun` reads a family `A` of `p` integer `m × n` matrices, given by the contract
`WordRAM.ShrunkSubspaceCode` as `IntMatFamilyAt` (a header `p, m, n` and pointers to `p` integer tables). Its main loop
runs on the zero-padded square family `squarePad A : Fin p → Matrix (Fin (m + n)) (Fin (m + n)) ℚ`, and its last step
on the rational family `castQ A`. This module writes both as rational families (`RatFamAt`) with one program. It proves
no numbered lemma of the paper.

## The program

`PadFamW.program` (29 registers) writes `padFam A R C`, the family `A` cast to `ℚ` and padded with zeros (or truncated)
to `R × C`, for `R` and `C` in two registers, at the frontier `f`:

* the rational `0` in the six cells `f, …, f + 5` (`RatVec.ratAt_zero`), whose denominator block `[1, 1]` at `f + 4`
  serves as the denominator of every entry;
* the family header `p, R, C` at `f + 6` and `p` pointers at `f + 9 + g` to the matrices, which are laid out one after
  the other with the fixed stride `S = 3 R C + 2` from `f + 9 + p` on;
* for every matrix, its header `R, C`, its `R C` entry pointers, and `R C` record slots of two cells each: the entry
  `(i, j)` with `i < m` and `j < n` points to its slot, which holds a pointer to the integer `A g i j` of the input
  (shared, not copied) and a pointer to the block `[1, 1]`; every other entry points to the rational `0`.

The entries are visited by one counted loop per matrix over `e < R C`, with `i = e / C` and `j = e % C`. Rationals are
shared through pointers, so the program never reads a digit: its time and memory depend on the dimensions only.

`PadFamW.squareProgram` reads `m, n` from the header and runs the program with `R = C = m + n`; by `squarePad_apply`
(`Layout.lean`) it writes `squarePad A`. `PadFamW.castProgram` runs it with `R = m`, `C = n` and writes `castQ A`.

## Costs

* `PadFamW.time p R C = p (22 R C + 20) + 42` instructions and `PadFamW.alloc p R C = (p + 1)(3 R C + 2) + p + 9`
  cells (the factor `p + 1` keeps the products `R C` and `3 R C + 2` of the prologue below the bound when `p = 0`);
  the frontier advances by exactly `9 + p + p (3 R C + 2)`.
* `squareProgram` and `castProgram` add `8` instructions: `time p (m + n) (m + n) + 8` and `time p m n + 8`.

## Main results

* `padFam_square`, `padFam_cast`: `padFam A (m + n) (m + n) = squarePad A` and `padFam A m n = castQ A`.
* `PadFamW.exec`, `PadFamW.squareExec`, `PadFamW.castExec`: the three programs, with `*_rename` forms.
* `PadFamW.time_mono`, `PadFamW.alloc_mono`.
-/

namespace ShortestVectorLIP.WordRAM.IqsW

open Cslib.WordRAM ShortestVectorLIP.ShrunkSubspace

/-! ### The padded family -/

section Pad

variable {p m n : ℕ}

/-- The integer family `A` cast to `ℚ` and padded with zeros (or truncated) to `R × C`: entry `(i, j)` of matrix `g`
is `A g i j` for `i < m`, `j < n`, and `0` otherwise. -/
def padFam (A : Fin p → Matrix (Fin m) (Fin n) ℤ) (R C : ℕ) : Fin p → Matrix (Fin R) (Fin C) ℚ :=
  fun g i j => if h : (i : ℕ) < m ∧ (j : ℕ) < n then (A g ⟨i, h.1⟩ ⟨j, h.2⟩ : ℚ) else 0

/-- **The zero padding of the main loop** is the padded family at `R = C = m + n` (`squarePad_apply`). -/
theorem padFam_square (A : Fin p → Matrix (Fin m) (Fin n) ℤ) : padFam A (m + n) (m + n) = squarePad A := by
  funext g i j
  rw [squarePad_apply]
  rfl

/-- **The cast family of the last step** is the padded family at `R = m`, `C = n`. -/
theorem padFam_cast (A : Fin p → Matrix (Fin m) (Fin n) ℤ) : padFam A m n = castQ A := by
  funext g i j
  simp only [padFam, castQ]
  rw [dite_eq_left ⟨i.2, j.2⟩]
  rfl

end Pad

namespace PadFamW

/-- Input: the integer family (preserved). -/
abbrev pa : Fin 29 := 0
/-- Input: the number `R` of rows (preserved). -/
abbrev pr : Fin 29 := 1
/-- Input: the number `C` of columns (preserved). -/
abbrev pc : Fin 29 := 2
/-- The frontier. -/
abbrev frontier : Fin 29 := 3
/-- Output: the family, at `f + 6`. -/
abbrev res : Fin 29 := 4
/-- Constant one. -/
abbrev one : Fin 29 := 5
/-- Constant two. -/
abbrev two : Fin 29 := 6
/-- Constant three. -/
abbrev three : Fin 29 := 7
/-- Constant zero. -/
abbrev zero : Fin 29 := 8
/-- The rational `0`, at `f`. -/
abbrev z : Fin 29 := 9
/-- The block `[1, 1]`, at `f + 4`. -/
abbrev ob : Fin 29 := 10
/-- The number `p` of matrices. -/
abbrev np : Fin 29 := 11
/-- The number `m` of rows of the input. -/
abbrev nm : Fin 29 := 12
/-- The number `n` of columns of the input. -/
abbrev nn : Fin 29 := 13
/-- `R C`. -/
abbrev rc : Fin 29 := 14
/-- The stride `S = 3 R C + 2` of the matrices. -/
abbrev sz : Fin 29 := 15
/-- The family pointer cells, at `f + 9`. -/
abbrev fb : Fin 29 := 16
/-- The first matrix, at `f + 9 + p`. -/
abbrev mb : Fin 29 := 17
/-- The matrix index `g`. -/
abbrev gi : Fin 29 := 18
/-- The address of matrix `g`. -/
abbrev mg : Fin 29 := 19
/-- The input table of matrix `g`. -/
abbrev tg : Fin 29 := 20
/-- The entry index `e`. -/
abbrev ix : Fin 29 := 21
/-- The row `e / C`. -/
abbrev ii : Fin 29 := 22
/-- The column `e % C`. -/
abbrev jj : Fin 29 := 23
/-- Scratch. -/
abbrev t : Fin 29 := 24
/-- Scratch. -/
abbrev s : Fin 29 := 25
/-- Scratch: the pointer to an input integer. -/
abbrev u : Fin 29 := 26
/-- The entry pointer cell. -/
abbrev cell : Fin 29 := 27
/-- The record slot of an entry. -/
abbrev rec : Fin 29 := 28

/-- One family pointer cell: matrix `g` at `mg`. -/
def ptrBody : Code .standard 29 := ram[ s ← fb + gi; *s ← mg; mg ← mg + sz; gi ← gi + one ]

/-- The rational `0` at `f`, the family header `p, R, C` at `f + 6`, the frontier at the end, and the family pointer
cells `f + 9 + g ↦ f + 9 + p + g S`. -/
def prologue : Code .standard 29 := ram[
  one ← #1; two ← #2; three ← #3; zero ← #0;
  z ← frontier; t ← z + two; *z ← t; ob ← t + two; s ← z + one; *s ← ob;
  *t ← zero; s ← t + one; *s ← zero; *ob ← one; s ← ob + one; *s ← one;
  res ← s + one;
  np ← *pa; s ← pa + one; nm ← *s; s ← pa + two; nn ← *s;
  *res ← np; s ← res + one; *s ← pr; s ← s + one; *s ← pc;
  fb ← s + one; mb ← fb + np;
  rc ← pr * pc; sz ← rc + rc; sz ← sz + rc; sz ← sz + two;
  t ← np * sz; frontier ← mb + t;
  gi ← #0; mg ← mb;
  while gi < np do [ ⟪ptrBody⟫ ] ]

/-- One entry `e` of matrix `g`, with `i = e / C`, `j = e % C`: for `i < m`, `j < n` the record slot at
`mg + 2 + R C + 2 e` gets the pointer to the input integer `A g i j` and the pointer to the block `[1, 1]`, and the
entry pointer cell `mg + 2 + e` points to it; otherwise the entry pointer cell points to the rational `0`. -/
def cellBody : Code .standard 29 := ram[
  ii ← ix / pc; jj ← ix % pc; t ← mg + two; cell ← t + ix;
  if ii < nm then [
    if jj < nn then [
      t ← ii * nn; t ← t + jj; t ← t + two; t ← tg + t; u ← *t;
      s ← mg + two; s ← s + rc; t ← ix + ix; rec ← s + t;
      *rec ← u; s ← rec + one; *s ← ob; *cell ← rec ]
    else [ *cell ← z ] ]
  else [ *cell ← z ];
  ix ← ix + one ]

/-- Matrix `g`: its address from the family pointer cell, its input table, its header, and the loop over its
entries. -/
def matBody : Code .standard 29 := ram[
  s ← fb + gi; mg ← *s; t ← pa + three; t ← t + gi; tg ← *t;
  *mg ← pr; s ← mg + one; *s ← pc;
  ix ← #0;
  while ix < rc do [ ⟪cellBody⟫ ];
  gi ← gi + one ]

/-- **The padded family** `padFam A R C` at the frontier, for `R` and `C` in `pr` and `pc`. -/
def program : Code .standard 29 := ram[ ⟪prologue⟫; gi ← #0; while gi < np do [ ⟪matBody⟫ ] ]

/-- **The zero-padded square family** `squarePad A`: `padFam` with `R = C = m + n`. -/
def squareProgram : Code .standard 29 := ram[
  t ← #1; s ← pa + t; pr ← *s; t ← #2; s ← pa + t; pc ← *s; pr ← pr + pc; pc ← pr; ⟪program⟫ ]

/-- **The cast family** `castQ A`: `padFam` with `R = m`, `C = n`. -/
def castProgram : Code .standard 29 := ram[
  t ← #1; s ← pa + t; pr ← *s; t ← #2; s ← pa + t; pc ← *s; ⟪program⟫ ]

/-- The instruction bound. -/
def time (p R C : ℕ) : ℕ := p * (22 * (R * C) + 20) + 42

/-- The cells allocated at the frontier (an upper bound; the frontier advances by `9 + p + p (3 R C + 2)`). -/
def alloc (p R C : ℕ) : ℕ := (p + 1) * (3 * (R * C) + 2) + p + 9

/-- `time` is monotone. -/
theorem time_mono {p p' R R' C C' : ℕ} (hp : p ≤ p') (hR : R ≤ R') (hC : C ≤ C') :
    time p R C ≤ time p' R' C' := by
  unfold time
  have h1 : R * C ≤ R' * C' := Nat.mul_le_mul hR hC
  have h2 : 22 * (R * C) + 20 ≤ 22 * (R' * C') + 20 := by omega
  have h3 := Nat.mul_le_mul hp h2
  omega

/-- `alloc` is monotone. -/
theorem alloc_mono {p p' R R' C C' : ℕ} (hp : p ≤ p') (hR : R ≤ R') (hC : C ≤ C') :
    alloc p R C ≤ alloc p' R' C' := by
  unfold alloc
  have h1 : R * C ≤ R' * C' := Nat.mul_le_mul hR hC
  have h2 : 3 * (R * C) + 2 ≤ 3 * (R' * C') + 2 := by omega
  have h3 := Nat.mul_le_mul (Nat.add_le_add_right hp 1) h2
  omega

/-- **Closed form** of `time`. -/
theorem time_le (p R C : ℕ) : time p R C ≤ 42 * ((p + 1) * (R * C + 1)) := by
  unfold time
  have : p * (22 * (R * C) + 20) ≤ p * (42 * (R * C + 1)) := Nat.mul_le_mul_left p (by omega)
  have h2 : (p + 1) * (R * C + 1) = p * (R * C + 1) + (R * C + 1) := by ring
  nlinarith

/-- **Closed form** of `alloc`. -/
theorem alloc_le (p R C : ℕ) : alloc p R C ≤ 11 * ((p + 1) * (R * C + 1)) := by
  unfold alloc
  have h1 : (p + 1) * (3 * (R * C) + 2) ≤ (p + 1) * (3 * (R * C + 1)) := Nat.mul_le_mul_left _ (by omega)
  have h2 : p + 1 ≤ (p + 1) * (R * C + 1) := Nat.le_mul_of_pos_right _ (by omega)
  nlinarith

/-- **Closed form in the input size** of the square family: for `s ≥ p + m + n`,
`time p (m + n) (m + n) + 8 ≤ 50 (s + 1)³`. -/
theorem squareTime_le_size {p m n s : ℕ} (hs : p + m + n ≤ s) :
    time p (m + n) (m + n) + 8 ≤ 50 * (s + 1) ^ 3 := by
  have h1 := time_le p (m + n) (m + n)
  have h2 : p + 1 ≤ s + 1 := by omega
  have h3 : (m + n) * (m + n) + 1 ≤ (s + 1) ^ 2 := by nlinarith
  have h4 : (p + 1) * ((m + n) * (m + n) + 1) ≤ (s + 1) * (s + 1) ^ 2 := Nat.mul_le_mul h2 h3
  have h5 : 1 ≤ (s + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
  have h6 : (s + 1) * (s + 1) ^ 2 = (s + 1) ^ 3 := by ring
  omega

/-- **Closed form in the input size** of the allocation of the square family: for `s ≥ p + m + n`,
`alloc p (m + n) (m + n) ≤ 11 (s + 1)³`. -/
theorem squareAlloc_le_size {p m n s : ℕ} (hs : p + m + n ≤ s) :
    alloc p (m + n) (m + n) ≤ 11 * (s + 1) ^ 3 := by
  have h1 := alloc_le p (m + n) (m + n)
  have h2 : p + 1 ≤ s + 1 := by omega
  have h3 : (m + n) * (m + n) + 1 ≤ (s + 1) ^ 2 := by nlinarith
  have h4 : (p + 1) * ((m + n) * (m + n) + 1) ≤ (s + 1) * (s + 1) ^ 2 := Nat.mul_le_mul h2 h3
  have h6 : (s + 1) * (s + 1) ^ 2 = (s + 1) ^ 3 := by ring
  omega

/-! #### The prologue -/

/-- The invariant of the loop of family pointer cells after `j` rounds, from the data `y₀` at its start. -/
def PtrInv (y₀ : Data 29) (fb₀ mb₀ S : ℕ) (j : ℕ) (y : Data 29) : Prop :=
  (∀ q : Fin 29, q ≠ s → q ≠ mg → q ≠ gi → y.regs q = y₀.regs q) ∧ y.regs mg = mb₀ + j * S ∧
    (∀ i < j, y.mem (fb₀ + i) = mb₀ + i * S) ∧ (∀ a, ¬(fb₀ ≤ a ∧ a < fb₀ + j) → y.mem a = y₀.mem a)

/-- One family pointer cell. -/
theorem ptrBody_exec {w : ℕ} (y₀ : Data 29) {fb₀ mb₀ S p : ℕ} (hfb : y₀.regs fb = fb₀)
    (hsz : y₀.regs sz = S) (hone : y₀.regs one = 1) (hfit₁ : Fits w (fb₀ + p))
    (hfit₂ : Fits w (mb₀ + p * S)) (y : Data 29) (hy : PtrInv y₀ fb₀ mb₀ S (y.regs gi) y)
    (hlt : y.regs gi < p) :
    ∃ z, ExecWithin w ptrBody y z 4 ∧ PtrInv y₀ fb₀ mb₀ S (y.regs gi + 1) z ∧
      z.regs gi = y.regs gi + 1 := by
  obtain ⟨j, hj⟩ : ∃ j, y.regs gi = j := ⟨_, rfl⟩
  rw [hj] at hy hlt ⊢
  obtain ⟨hregs, hmg, hpre, hrest⟩ := hy
  have r_fb : y.regs fb = fb₀ := by rw [hregs fb (by decide) (by decide) (by decide), hfb]
  have r_sz : y.regs sz = S := by rw [hregs sz (by decide) (by decide) (by decide), hsz]
  have r_one : y.regs one = 1 := by rw [hregs one (by decide) (by decide) (by decide), hone]
  have hjS : (j + 1) * S ≤ p * S := Nat.mul_le_mul_right S hlt
  have hstep : (j + 1) * S = j * S + S := by ring
  have hf₁ : Fits w (fb₀ + j) := hfit₁.of_le (by omega)
  have hf₂ : Fits w (mb₀ + j * S + S) := hfit₂.of_le (by omega)
  have hf₃ : Fits w (j + 1) := hfit₁.of_le (by omega)
  obtain ⟨hc', hr'⟩ := prefix_write_step (e := fun i => mb₀ + i * S) hpre hrest rfl
  unfold ptrBody
  wram_exec [r_fb, hj, hmg, r_sz, r_one]
  refine ⟨⟨fun q h₁ h₂ h₃ => ?_, ?_, hc', hr'⟩, by wram_simp⟩
  · wram_simp
    exact hregs q h₁ h₂ h₃
  · wram_simp
    rw [hstep]
    omega

/-- The data after the prologue. -/
structure PrologueOut (w : ℕ) (x y : Data 29) (P R C f p m n : ℕ) : Prop where
  regs_pa : y.regs pa = P
  regs_pr : y.regs pr = R
  regs_pc : y.regs pc = C
  regs_frontier : y.regs frontier = f + 9 + p + p * (3 * (R * C) + 2)
  regs_res : y.regs res = f + 6
  regs_one : y.regs one = 1
  regs_two : y.regs two = 2
  regs_three : y.regs three = 3
  regs_z : y.regs z = f
  regs_ob : y.regs ob = f + 4
  regs_np : y.regs np = p
  regs_nm : y.regs nm = m
  regs_nn : y.regs nn = n
  regs_rc : y.regs rc = R * C
  regs_sz : y.regs sz = 3 * (R * C) + 2
  regs_fb : y.regs fb = f + 9
  mem_lt : ∀ a < f, y.mem a = x.mem a
  mem_zero : y.mem f = f + 2 ∧ y.mem (f + 1) = f + 4 ∧ y.mem (f + 2) = 0 ∧ y.mem (f + 3) = 0 ∧
    y.mem (f + 4) = 1 ∧ y.mem (f + 5) = 1
  mem_head : y.mem (f + 6) = p ∧ y.mem (f + 7) = R ∧ y.mem (f + 8) = C
  mem_ptr : ∀ g < p, y.mem (f + 9 + g) = f + 9 + p + g * (3 * (R * C) + 2)

/-- **The prologue.** -/
theorem prologue_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 29) {P R C f p m n : ℕ}
    (hf : x.regs frontier = f) (hpa : x.regs pa = P) (hpr : x.regs pr = R) (hpc : x.regs pc = C)
    (hP : P + 2 < f) (hmp : x.mem P = p) (hmm : x.mem (P + 1) = m) (hmn : x.mem (P + 2) = n)
    (hfit : Fits w (f + alloc p R C)) :
    ∃ y, ExecWithin w prologue x y (6 * p + 39) ∧ PrologueOut w x y P R C f p m n := by
  obtain ⟨RC, hRC⟩ : ∃ v, R * C = v := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ v, 3 * RC + 2 = v := ⟨_, rfl⟩
  obtain ⟨pS, hpS⟩ : ∃ v, p * S = v := ⟨_, rfl⟩
  have hal : alloc p R C = (p + 1) * S + p + 9 := by rw [alloc, hRC, hS]
  rw [hal] at hfit
  have hpS' : (p + 1) * S = pS + S := by rw [← hpS]; ring
  have h1 : Fits w 1 := fits_one (by omega)
  have h2 : Fits w 2 := (fits_self w).of_le hw
  have h3 : Fits w 3 := hfit.of_le (by omega)
  have hf₁ : Fits w (f + 2) := hfit.of_le (by omega)
  have hf₂ : Fits w (f + 2 + 2) := hfit.of_le (by omega)
  have hf₃ : Fits w (f + 1) := hfit.of_le (by omega)
  have hf₄ : Fits w (f + 2 + 1) := hfit.of_le (by omega)
  have hf₅ : Fits w (f + 2 + 2 + 1) := hfit.of_le (by omega)
  have hf₆ : Fits w (f + 2 + 2 + 1 + 1) := hfit.of_le (by omega)
  have hf₇ : Fits w (P + 1) := hfit.of_le (by omega)
  have hf₈ : Fits w (P + 2) := hfit.of_le (by omega)
  have hf₉ : Fits w (f + 2 + 2 + 1 + 1 + 1) := hfit.of_le (by omega)
  have hf₁₀ : Fits w (f + 2 + 2 + 1 + 1 + 1 + 1) := hfit.of_le (by omega)
  have hf₁₁ : Fits w (f + 2 + 2 + 1 + 1 + 1 + 1 + 1) := hfit.of_le (by omega)
  have hf₁₂ : Fits w (f + 2 + 2 + 1 + 1 + 1 + 1 + 1 + p) := hfit.of_le (by omega)
  have hf₁₃ : Fits w RC := hfit.of_le (by omega)
  have hf₁₄ : Fits w (RC + RC) := hfit.of_le (by omega)
  have hf₁₅ : Fits w (RC + RC + RC) := hfit.of_le (by omega)
  have hf₁₆ : Fits w (RC + RC + RC + 2) := hfit.of_le (by omega)
  have hf₁₇ : Fits w pS := hfit.of_le (by omega)
  have hf₁₈ : Fits w (f + 2 + 2 + 1 + 1 + 1 + 1 + 1 + p + pS) := hfit.of_le (by omega)
  have e3 : RC + RC + RC + 2 = S := by omega
  have e4 : p * (RC + RC + RC + 2) = pS := by rw [e3, hpS]
  unfold prologue
  wram_exec [hf, hpa, hpr, hpc, hmp, hmm, hmn, hRC, e4]
  refine WP.name fun y₀ hy₀ => ?_
  have e₀ : y₀.regs fb = f + 9 := by subst hy₀; wram_simp
  have e₁ : y₀.regs sz = S := by subst hy₀; wram_simp [hRC, e3]
  have e₂ : y₀.regs one = 1 := by subst hy₀; wram_simp
  have e₃ : y₀.regs gi = 0 := by subst hy₀; wram_simp
  have e₄ : y₀.regs np = p := by subst hy₀; wram_simp [hmp]
  have e₅ : y₀.regs mg = f + 9 + p := by subst hy₀; wram_simp
  have e₆ : y₀.regs frontier = f + 9 + p + pS := by subst hy₀; wram_simp
  have e₇ : y₀.regs pa = P := by subst hy₀; wram_simp [hpa]
  have e₈ : y₀.regs pr = R := by subst hy₀; wram_simp [hpr]
  have e₉ : y₀.regs pc = C := by subst hy₀; wram_simp [hpc]
  have e₁₀ : y₀.regs res = f + 6 := by subst hy₀; wram_simp
  have e₁₁ : y₀.regs two = 2 := by subst hy₀; wram_simp
  have e₁₂ : y₀.regs three = 3 := by subst hy₀; wram_simp
  have e₁₃ : y₀.regs z = f := by subst hy₀; wram_simp [hf]
  have e₁₄ : y₀.regs ob = f + 4 := by subst hy₀; wram_simp
  have e₁₅ : y₀.regs nm = m := by subst hy₀; wram_simp [hmm]
  have e₁₆ : y₀.regs nn = n := by subst hy₀; wram_simp [hmn]
  have e₁₇ : y₀.regs rc = RC := by subst hy₀; wram_simp [hRC]
  have cm : ∀ a < f, y₀.mem a = x.mem a := fun a ha => by subst hy₀; wram_simp
  have cz : y₀.mem f = f + 2 ∧ y₀.mem (f + 1) = f + 4 ∧ y₀.mem (f + 2) = 0 ∧ y₀.mem (f + 3) = 0 ∧
      y₀.mem (f + 4) = 1 ∧ y₀.mem (f + 5) = 1 := by
    subst hy₀; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> wram_simp
  have ch : y₀.mem (f + 6) = p ∧ y₀.mem (f + 7) = R ∧ y₀.mem (f + 8) = C := by
    subst hy₀; refine ⟨?_, ?_, ?_⟩ <;> wram_simp [hmp, hpr, hpc]
  obtain ⟨y, hrun, ⟨hregs, -, hpre, hrest⟩, -⟩ := ExecWithin.loop_count (index := gi) (limit := np)
    (N := p) (T := 4) (body := ptrBody) (PtrInv y₀ (f + 9) (f + 9 + p) S)
    (fun y hy => by rw [hy.1 np (by decide) (by decide) (by decide), e₄])
    (ptrBody_exec y₀ e₀ e₁ e₂ (hfit.of_le (by omega)) (hfit.of_le (by omega))) (by omega)
    ⟨fun _ _ _ _ => rfl, by rw [e₃, e₅]; simp, fun i hi => by rw [e₃] at hi; omega, fun a _ => rfl⟩
  rw [e₃, Nat.sub_zero] at hrun
  refine WP.of_execWithin hrun ?_
  have rr : ∀ q : Fin 29, q ≠ s → q ≠ mg → q ≠ gi → y.regs q = y₀.regs q := hregs
  have mr : ∀ a, a < f + 9 → y.mem a = y₀.mem a := fun a ha => hrest a (by omega)
  refine ⟨by omega, ?_⟩
  exact {
    regs_pa := by rw [rr pa (by decide) (by decide) (by decide), e₇]
    regs_pr := by rw [rr pr (by decide) (by decide) (by decide), e₈]
    regs_pc := by rw [rr pc (by decide) (by decide) (by decide), e₉]
    regs_frontier := by
      rw [rr frontier (by decide) (by decide) (by decide), e₆, ← hpS, ← hS, ← hRC]
    regs_res := by rw [rr res (by decide) (by decide) (by decide), e₁₀]
    regs_one := by rw [rr one (by decide) (by decide) (by decide), e₂]
    regs_two := by rw [rr two (by decide) (by decide) (by decide), e₁₁]
    regs_three := by rw [rr three (by decide) (by decide) (by decide), e₁₂]
    regs_z := by rw [rr z (by decide) (by decide) (by decide), e₁₃]
    regs_ob := by rw [rr ob (by decide) (by decide) (by decide), e₁₄]
    regs_np := by rw [rr np (by decide) (by decide) (by decide), e₄]
    regs_nm := by rw [rr nm (by decide) (by decide) (by decide), e₁₅]
    regs_nn := by rw [rr nn (by decide) (by decide) (by decide), e₁₆]
    regs_rc := by rw [rr rc (by decide) (by decide) (by decide), e₁₇, hRC]
    regs_sz := by rw [rr sz (by decide) (by decide) (by decide), e₁, ← hS, ← hRC]
    regs_fb := by rw [rr fb (by decide) (by decide) (by decide), e₀]
    mem_lt := fun a ha => by rw [mr a (by omega), cm a ha]
    mem_zero := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [mr _ (by omega), cz.1]
      · rw [mr _ (by omega), cz.2.1]
      · rw [mr _ (by omega), cz.2.2.1]
      · rw [mr _ (by omega), cz.2.2.2.1]
      · rw [mr _ (by omega), cz.2.2.2.2.1]
      · rw [mr _ (by omega), cz.2.2.2.2.2]
    mem_head := ⟨by rw [mr _ (by omega), ch.1], by rw [mr _ (by omega), ch.2.1],
      by rw [mr _ (by omega), ch.2.2]⟩
    mem_ptr := fun g hg => by rw [hpre g hg, ← hS, ← hRC] }

/-! #### The entries of one matrix -/

/-- The registers written by `cellBody`. -/
def cellRegs : List (Fin 29) := [ii, jj, t, s, u, cell, rec, ix]

/-- The facts of entry `e` of the matrix at `Mg`, once written: for `e / C < m` and `e % C < n`, the entry pointer
cell `Mg + 2 + e` points to the record slot `Mg + 2 + RC + 2 e`, which holds the pointer of the input integer (the
cell `Tg + (e / C · n + e % C + 2)` of the input memory `M₀`) and the address `f + 4` of the block `[1, 1]`; otherwise
the entry pointer cell points to the rational `0` at `f`. -/
def CellOK (mem M₀ : ℕ → ℕ) (f m n C RC Mg Tg e : ℕ) : Prop :=
  (e / C < m ∧ e % C < n → mem (Mg + 2 + e) = Mg + 2 + RC + (e + e) ∧
      mem (Mg + 2 + RC + (e + e)) = M₀ (Tg + (e / C * n + e % C + 2)) ∧
      mem (Mg + 2 + RC + (e + e) + 1) = f + 4) ∧
    (¬(e / C < m ∧ e % C < n) → mem (Mg + 2 + e) = f)

/-- `CellOK` only reads three cells. -/
theorem CellOK.congr {mem mem' M₀ : ℕ → ℕ} {f m n C RC Mg Tg e : ℕ} (h : CellOK mem M₀ f m n C RC Mg Tg e)
    (h₁ : mem' (Mg + 2 + e) = mem (Mg + 2 + e))
    (h₂ : mem' (Mg + 2 + RC + (e + e)) = mem (Mg + 2 + RC + (e + e)))
    (h₃ : mem' (Mg + 2 + RC + (e + e) + 1) = mem (Mg + 2 + RC + (e + e) + 1)) :
    CellOK mem' M₀ f m n C RC Mg Tg e := by
  unfold CellOK at h ⊢
  rw [h₁, h₂, h₃]
  exact h

/-- The invariant of the loop over the entries of the matrix at `Mg` after `e` rounds, from the data `y₀` at its
start: the registers other than those of `cellRegs`, the memory below the entry pointer cells, and the facts of the
entries written. -/
def CellInv (y₀ : Data 29) (M₀ : ℕ → ℕ) (f m n C RC Mg Tg : ℕ) (e : ℕ) (y : Data 29) : Prop :=
  (∀ q : Fin 29, q ∉ cellRegs → y.regs q = y₀.regs q) ∧ (∀ a < Mg + 2, y.mem a = y₀.mem a) ∧
    ∀ e' < e, CellOK y.mem M₀ f m n C RC Mg Tg e'

/-- **One entry.** -/
theorem cellBody_exec {w : ℕ} (y₀ : Data 29) {M₀ : ℕ → ℕ} {f m n R C RC Mg Tg : ℕ}
    (hpc : y₀.regs pc = C) (hnm : y₀.regs nm = m) (hnn : y₀.regs nn = n) (hrc : y₀.regs rc = RC)
    (hmg : y₀.regs mg = Mg) (htg : y₀.regs tg = Tg) (hone : y₀.regs one = 1) (htwo : y₀.regs two = 2)
    (hz : y₀.regs z = f) (hob : y₀.regs ob = f + 4) (hRC : R * C = RC) (hfMg : f ≤ Mg)
    (hM₀ : ∀ a < f, y₀.mem a = M₀ a) (hTg : ∀ i < m, ∀ j < n, Tg + (i * n + j + 2) < f)
    (hfit : Fits w (Mg + 3 * RC + 2)) (y : Data 29) (hy : CellInv y₀ M₀ f m n C RC Mg Tg (y.regs ix) y)
    (hlt : y.regs ix < RC) :
    ∃ z, ExecWithin w cellBody y z 20 ∧ CellInv y₀ M₀ f m n C RC Mg Tg (y.regs ix + 1) z ∧
      z.regs ix = y.regs ix + 1 := by
  obtain ⟨e, he⟩ : ∃ e, y.regs ix = e := ⟨_, rfl⟩
  rw [he] at hy hlt ⊢
  obtain ⟨hregs, hmem, hcells⟩ := hy
  have hC : 0 < C := by
    rcases Nat.eq_zero_or_pos C with h0 | h0
    · rw [h0, Nat.mul_zero] at hRC; omega
    · exact h0
  have rg : ∀ q : Fin 29, q ∉ cellRegs → y.regs q = y₀.regs q := hregs
  have r_pc : y.regs pc = C := by rw [rg pc (by decide), hpc]
  have r_nm : y.regs nm = m := by rw [rg nm (by decide), hnm]
  have r_nn : y.regs nn = n := by rw [rg nn (by decide), hnn]
  have r_rc : y.regs rc = RC := by rw [rg rc (by decide), hrc]
  have r_mg : y.regs mg = Mg := by rw [rg mg (by decide), hmg]
  have r_tg : y.regs tg = Tg := by rw [rg tg (by decide), htg]
  have r_one : y.regs one = 1 := by rw [rg one (by decide), hone]
  have r_two : y.regs two = 2 := by rw [rg two (by decide), htwo]
  have r_z : y.regs z = f := by rw [rg z (by decide), hz]
  have r_ob : y.regs ob = f + 4 := by rw [rg ob (by decide), hob]
  have hdiv : e / C ≤ e := Nat.div_le_self e C
  have hmod : e % C ≤ e := Nat.mod_le e C
  have hf₁ : Fits w (e / C) := hfit.of_le (by omega)
  have hf₂ : Fits w (e % C) := hfit.of_le (by omega)
  have hf₃ : Fits w (Mg + 2) := hfit.of_le (by omega)
  have hf₄ : Fits w (Mg + 2 + e) := hfit.of_le (by omega)
  have hf₁₃ : Fits w (e + 1) := hfit.of_le (by omega)
  -- the cells written by this entry differ from those of the earlier entries
  have hold : ∀ (mem' : ℕ → ℕ), (∀ a, a ≠ Mg + 2 + e → a ≠ Mg + 2 + RC + (e + e) →
      a ≠ Mg + 2 + RC + (e + e) + 1 → mem' a = y.mem a) →
      ∀ e' < e, CellOK mem' M₀ f m n C RC Mg Tg e' := fun mem' hm e' he' =>
    (hcells e' (by omega)).congr (hm _ (by omega) (by omega) (by omega))
      (hm _ (by omega) (by omega) (by omega)) (hm _ (by omega) (by omega) (by omega))
  have hlow : ∀ (mem' : ℕ → ℕ), (∀ a, a ≠ Mg + 2 + e → a ≠ Mg + 2 + RC + (e + e) →
      a ≠ Mg + 2 + RC + (e + e) + 1 → mem' a = y.mem a) →
      ∀ a < Mg + 2, mem' a = y₀.mem a := fun mem' hm a ha => by
    rw [hm a (by omega) (by omega) (by omega), hmem a ha]
  have hregs' : ∀ q : Fin 29, q ∉ cellRegs → q ≠ ii ∧ q ≠ jj ∧ q ≠ t ∧ q ≠ s ∧ q ≠ u ∧ q ≠ cell ∧
      q ≠ rec ∧ q ≠ ix := by
    intro q hq
    simp only [cellRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
    exact hq
  by_cases hin : e / C < m ∧ e % C < n
  · obtain ⟨hi, hj⟩ := hin
    have hsrc := hTg _ hi _ hj
    have hf₅ : Fits w (e / C * n) := hfit.of_le (by omega)
    have hf₆ : Fits w (e / C * n + e % C) := hfit.of_le (by omega)
    have hf₇ : Fits w (e / C * n + e % C + 2) := hfit.of_le (by omega)
    have hf₈ : Fits w (Tg + (e / C * n + e % C + 2)) := hfit.of_le (by omega)
    have hf₉ : Fits w (Mg + 2 + RC) := hfit.of_le (by omega)
    have hf₁₀ : Fits w (e + e) := hfit.of_le (by omega)
    have hf₁₁ : Fits w (Mg + 2 + RC + (e + e)) := hfit.of_le (by omega)
    have hf₁₂ : Fits w (Mg + 2 + RC + (e + e) + 1) := hfit.of_le (by omega)
    have hval : y.mem (Tg + (e / C * n + e % C + 2)) = M₀ (Tg + (e / C * n + e % C + 2)) := by
      rw [hmem _ (by omega), hM₀ _ hsrc]
    unfold cellBody
    wram_exec [he, r_pc, r_nm, r_nn, r_rc, r_mg, r_tg, r_one, r_two, r_z, r_ob, hi, hj, hval]
    refine ⟨⟨fun q hq => ?_, hlow _ (fun a h₁ h₂ h₃ => by wram_simp), fun e' he' => ?_⟩, by wram_simp⟩
    · obtain ⟨n₁, n₂, n₃, n₄, n₅, n₆, n₇, n₈⟩ := hregs' q hq
      wram_simp
      exact hregs q hq
    · rcases Nat.lt_succ_iff_lt_or_eq.mp he' with he'' | rfl
      · exact hold _ (fun a h₁ h₂ h₃ => by wram_simp) e' he''
      · refine ⟨fun _ => ⟨by wram_simp, by wram_simp, by wram_simp⟩, fun h => absurd ⟨hi, hj⟩ h⟩
  · unfold cellBody
    by_cases hi : e / C < m
    · have hj : ¬ e % C < n := fun hj => hin ⟨hi, hj⟩
      wram_exec [he, r_pc, r_nm, r_nn, r_rc, r_mg, r_tg, r_one, r_two, r_z, r_ob, hi, hj]
      refine ⟨⟨fun q hq => ?_, hlow _ (fun a h₁ h₂ h₃ => by wram_simp), fun e' he' => ?_⟩, by wram_simp⟩
      · obtain ⟨n₁, n₂, n₃, n₄, n₅, n₆, n₇, n₈⟩ := hregs' q hq
        wram_simp
        exact hregs q hq
      · rcases Nat.lt_succ_iff_lt_or_eq.mp he' with he'' | rfl
        · exact hold _ (fun a h₁ h₂ h₃ => by wram_simp) e' he''
        · exact ⟨fun h => absurd h hin, fun _ => by wram_simp⟩
    · wram_exec [he, r_pc, r_nm, r_nn, r_rc, r_mg, r_tg, r_one, r_two, r_z, r_ob, hi]
      refine ⟨⟨fun q hq => ?_, hlow _ (fun a h₁ h₂ h₃ => by wram_simp), fun e' he' => ?_⟩, by wram_simp⟩
      · obtain ⟨n₁, n₂, n₃, n₄, n₅, n₆, n₇, n₈⟩ := hregs' q hq
        wram_simp
        exact hregs q hq
      · rcases Nat.lt_succ_iff_lt_or_eq.mp he' with he'' | rfl
        · exact hold _ (fun a h₁ h₂ h₃ => by wram_simp) e' he''
        · exact ⟨fun h => absurd h hin, fun _ => by wram_simp⟩

/-! #### One matrix -/

/-- `(i C + j) / C = i` and `(i C + j) % C = j` for `j < C`. -/
theorem rowMajor_div_mod {i j C : ℕ} (hj : j < C) : (i * C + j) / C = i ∧ (i * C + j) % C = j :=
  ⟨by rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega : 0 < C), Nat.div_eq_of_lt hj, Nat.zero_add],
    by rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]⟩

/-- **A matrix from the facts of its entries**: if the header of the matrix at `Mg` holds `R, C`, the rational `0`
and the block `[1, 1]` lie at `f`, the input memory `M₀` holds the table of `A g` below `f`, and every entry satisfies
`CellOK`, then the matrix at `Mg` is `padFam A R C g`, with all its cells below `Mg + 3 R C + 2`. -/
theorem matAt_of_cells {w : ℕ} (hw : 2 ≤ w) {mem M₀ : ℕ → ℕ} {f p m n R C Mg Tg : ℕ}
    {A : Fin p → Matrix (Fin m) (Fin n) ℤ} (g : Fin p) (hT : IntMatTableAt w M₀ Tg (A g) f)
    (hM₀ : ∀ a < f, mem a = M₀ a)
    (hz : mem f = f + 2 ∧ mem (f + 1) = f + 4 ∧ mem (f + 2) = 0 ∧ mem (f + 3) = 0 ∧ mem (f + 4) = 1 ∧
      mem (f + 5) = 1)
    (hfMg : f + 6 ≤ Mg) (hR : mem Mg = R) (hC : mem (Mg + 1) = C)
    (hcells : ∀ e' < R * C, CellOK mem M₀ f m n C (R * C) Mg Tg e') :
    MatAt w mem Mg (padFam A R C g) (Mg + (3 * (R * C) + 2)) := by
  obtain ⟨T, hTT, hTr, hTc, hTe⟩ := hT
  refine ⟨by omega, hR, hC, fun i j => ?_⟩
  have he' : (i : ℕ) * C + j < R * C := idx_lt i.2 j.2
  obtain ⟨hdiv, hmod⟩ := rowMajor_div_mod (i := (i : ℕ)) j.2
  have hc := hcells _ he'
  unfold CellOK at hc
  rw [hdiv, hmod] at hc
  by_cases hin : (i : ℕ) < m ∧ (j : ℕ) < n
  · obtain ⟨h1, h2, h3⟩ := hc.1 hin
    have hval : padFam A R C g i j = (A g ⟨i, hin.1⟩ ⟨j, hin.2⟩ : ℚ) := by
      simp only [padFam]
      rw [dite_eq_left hin]
    rw [h1, hval]
    refine ⟨by have := idx_lt i.2 j.2; omega, ?_, ?_⟩
    · rw [Rat.num_intCast, h2]
      have hent := hTT.2.2.2.2 i (by rw [hTr]; exact hin.1) j (by rw [hTc]; exact hin.2)
      rw [hTc, hTe ⟨i, hin.1⟩ ⟨j, hin.2⟩] at hent
      have ea : Tg + ((i : ℕ) * n + j + 2) = Tg + 2 + ((i : ℕ) * n + j) := by omega
      rw [ea]
      exact (hent.mono_mem fun a ha => hM₀ a ha).mono (by omega)
    · rw [Rat.den_intCast, h3]
      refine ⟨NatAddBit.holds_one hw hz.2.2.2.2.1 (by rw [show f + 4 + 1 = f + 5 by omega]; exact hz.2.2.2.2.2),
        ?_⟩
      unfold blockEnd
      rw [NatAddBit.digitLen_one hw]
      omega
  · have hval : padFam A R C g i j = 0 := by
      simp only [padFam]
      rw [dite_eq_right hin]
    rw [hc.2 hin, hval]
    exact RatVec.ratAt_zero hw hz.1 hz.2.1 hz.2.2.1 hz.2.2.2.1 hz.2.2.2.2.1 hz.2.2.2.2.2 (by omega)

/-- The registers written by `matBody`. -/
def matRegs : List (Fin 29) := [ii, jj, t, s, u, cell, rec, ix, mg, tg, gi]

/-- The invariant of the loop over the matrices after `g` rounds, from the data `y₀` after the prologue: the
registers other than those of `matRegs`, the memory below the first matrix, and the matrices `g' < g`, each with its
cells below the next one. -/
def MatInv (w : ℕ) {p m n : ℕ} (A : Fin p → Matrix (Fin m) (Fin n) ℤ) (R C f : ℕ) (y₀ : Data 29) (g : ℕ)
    (y : Data 29) : Prop :=
  (∀ q : Fin 29, q ∉ matRegs → y.regs q = y₀.regs q) ∧ (∀ a < f + 9 + p, y.mem a = y₀.mem a) ∧
    ∀ g' : Fin p, (g' : ℕ) < g → MatAt w y.mem (f + 9 + p + g' * (3 * (R * C) + 2)) (padFam A R C g')
      (f + 9 + p + g' * (3 * (R * C) + 2) + (3 * (R * C) + 2))

/-- **One matrix.** -/
theorem matBody_exec {w : ℕ} (hw : 2 ≤ w) (x y₀ : Data 29) {P R C f p m n : ℕ}
    {A : Fin p → Matrix (Fin m) (Fin n) ℤ} (hA : IntMatFamilyAt w x.mem P A f)
    (hpro : PrologueOut w x y₀ P R C f p m n) (hfit : Fits w (f + alloc p R C)) (y : Data 29)
    (hy : MatInv w A R C f y₀ (y.regs gi) y) (hlt : y.regs gi < p) :
    ∃ z, ExecWithin w matBody y z (22 * (R * C) + 12) ∧ MatInv w A R C f y₀ (y.regs gi + 1) z ∧
      z.regs gi = y.regs gi + 1 := by
  obtain ⟨g, hg⟩ : ∃ g, y.regs gi = g := ⟨_, rfl⟩
  rw [hg] at hy hlt ⊢
  obtain ⟨hregs, hmem, hmats⟩ := hy
  obtain ⟨RC, hRC⟩ : ∃ v, R * C = v := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ v, 3 * RC + 2 = v := ⟨_, rfl⟩
  obtain ⟨gS, hgS⟩ : ∃ v, g * S = v := ⟨_, rfl⟩
  obtain ⟨pS, hpS⟩ : ∃ v, p * S = v := ⟨_, rfl⟩
  have hgS' : gS + S ≤ pS := by
    rw [← hgS, ← hpS]
    have := Nat.mul_le_mul_right S hlt
    rw [Nat.succ_mul] at this
    exact this
  have hal : alloc p R C = (p + 1) * S + p + 9 := by rw [alloc, hRC, hS]
  have hpS' : (p + 1) * S = pS + S := by rw [← hpS]; ring
  rw [hal, hpS'] at hfit
  obtain ⟨hPf, -, -, -, htabs⟩ := hA
  have hTg := htabs ⟨g, hlt⟩
  obtain ⟨Tg, hTgdef⟩ : ∃ v, x.mem (P + 3 + g) = v := ⟨_, rfl⟩
  rw [show ((⟨g, hlt⟩ : Fin p) : ℕ) = g from rfl, hTgdef] at hTg
  have hTgf : ∀ i < m, ∀ j < n, Tg + (i * n + j + 2) < f := by
    intro i hi j hj
    obtain ⟨T, hTT, hTr, hTc, -⟩ := hTg
    have h1 := hTT.2.1
    have h2 : i * n + j < m * n := idx_lt hi hj
    rw [hTr, hTc] at h1
    omega
  have rg : ∀ q : Fin 29, q ∉ matRegs → y.regs q = y₀.regs q := hregs
  have r_fb : y.regs fb = f + 9 := by rw [rg fb (by decide), hpro.regs_fb]
  have r_pa : y.regs pa = P := by rw [rg pa (by decide), hpro.regs_pa]
  have r_pr : y.regs pr = R := by rw [rg pr (by decide), hpro.regs_pr]
  have r_pc : y.regs pc = C := by rw [rg pc (by decide), hpro.regs_pc]
  have r_three : y.regs three = 3 := by rw [rg three (by decide), hpro.regs_three]
  have r_one : y.regs one = 1 := by rw [rg one (by decide), hpro.regs_one]
  have hm_ptr : y.mem (f + 9 + g) = f + 9 + p + gS := by
    rw [hmem _ (by omega), hpro.mem_ptr g hlt, ← hgS, ← hS, ← hRC]
  have hm_tab : y.mem (P + 3 + g) = Tg := by
    rw [hmem _ (by omega), hpro.mem_lt _ (by omega), hTgdef]
  have hf₁ : Fits w (f + 9 + g) := hfit.of_le (by omega)
  have hf₂ : Fits w (P + 3) := hfit.of_le (by omega)
  have hf₃ : Fits w (P + 3 + g) := hfit.of_le (by omega)
  have hf₄ : Fits w (f + 9 + p + gS + 1) := hfit.of_le (by omega)
  unfold matBody
  wram_exec [hg, r_fb, r_pa, r_pr, r_pc, r_three, r_one, hm_ptr, hm_tab]
  refine WP.name fun y₁ hy₁ => ?_
  obtain ⟨Mg, hMg⟩ : ∃ v, f + 9 + p + gS = v := ⟨_, rfl⟩
  have g₁ : ∀ q : Fin 29, q ≠ s → q ≠ mg → q ≠ t → q ≠ tg → q ≠ ix → y₁.regs q = y.regs q := by
    intro q h₁ h₂ h₃ h₄ h₅; subst hy₁; wram_simp
  have g₂ : y₁.regs mg = Mg := by subst hy₁; wram_simp [hMg]
  have g₃ : y₁.regs tg = Tg := by subst hy₁; wram_simp
  have g₄ : y₁.regs ix = 0 := by subst hy₁; wram_simp
  have g₅ : y₁.mem Mg = R ∧ y₁.mem (Mg + 1) = C := by
    subst hy₁; rw [← hMg]; constructor <;> wram_simp [r_pr, r_pc]
  have g₆ : ∀ a, a ≠ Mg → a ≠ Mg + 1 → y₁.mem a = y.mem a := by
    intro a h₁ h₂; subst hy₁; rw [← hMg] at h₁ h₂; wram_simp
  have q₁ : ∀ q : Fin 29, q ∉ matRegs → y₁.regs q = y₀.regs q := by
    intro q hq
    have hq' := hq
    simp only [matRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hq'
    obtain ⟨-, -, n₃, n₄, -, -, -, n₈, n₉, n₁₀, -⟩ := hq'
    rw [g₁ q n₄ n₉ n₃ n₁₀ n₈, rg q hq]
  have hfMg : f + 9 + p ≤ Mg := by omega
  have hM₁ : ∀ a < f, y₁.mem a = x.mem a := fun a ha => by
    rw [g₆ a (by omega) (by omega), hmem a (by omega), hpro.mem_lt a ha]
  obtain ⟨y₂, hrun, ⟨hregs₂, hmem₂, hcells₂⟩, hix₂⟩ := ExecWithin.loop_count (index := ix) (limit := rc)
    (N := RC) (T := 20) (body := cellBody) (CellInv y₁ x.mem f m n C RC Mg Tg)
    (fun y' hy' => by rw [hy'.1 rc (by decide), q₁ rc (by decide), hpro.regs_rc, hRC])
    (cellBody_exec y₁ (R := R) (by rw [q₁ pc (by decide), hpro.regs_pc])
      (by rw [q₁ nm (by decide), hpro.regs_nm]) (by rw [q₁ nn (by decide), hpro.regs_nn])
      (by rw [q₁ rc (by decide), hpro.regs_rc, hRC]) g₂ g₃ (by rw [q₁ one (by decide), hpro.regs_one])
      (by rw [q₁ two (by decide), hpro.regs_two]) (by rw [q₁ z (by decide), hpro.regs_z])
      (by rw [q₁ ob (by decide), hpro.regs_ob]) hRC (by omega) hM₁ hTgf (hfit.of_le (by omega)))
    (by omega) ⟨fun _ _ => rfl, fun _ _ => rfl, fun e' he' => by rw [g₄] at he'; omega⟩
  rw [g₄, Nat.sub_zero] at hrun
  refine WP.of_execWithin hrun ?_
  have k₁ : y₂.regs gi = g := by
    rw [hregs₂ gi (by decide), g₁ gi (by decide) (by decide) (by decide) (by decide) (by decide), hg]
  have k₂ : y₂.regs one = 1 := by rw [hregs₂ one (by decide), q₁ one (by decide), hpro.regs_one]
  have hf₅ : Fits w (g + 1) := hfit.of_le (by omega)
  have htime : 22 * RC + 12 = 22 * (R * C) + 12 := by rw [hRC]
  wram_exec [k₁, k₂]
  have hz₂ : ∀ a, a < Mg → y₂.mem a = y.mem a := fun a ha => by
    rw [hmem₂ a (by omega), g₆ a (by omega) (by omega)]
  refine ⟨⟨fun q hq => ?_, fun a ha => ?_, fun g' hg' => ?_⟩, by wram_simp⟩
  · have hqc : q ∉ cellRegs := by
      intro h
      apply hq
      simp only [cellRegs, List.mem_cons, List.not_mem_nil, or_false] at h
      simp only [matRegs, List.mem_cons, List.not_mem_nil, or_false]
      rcases h with h | h | h | h | h | h | h | h <;> simp [h]
    have hq' := hq
    simp only [matRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hq'
    obtain ⟨-, -, -, -, -, -, -, -, -, -, n₁₁⟩ := hq'
    wram_simp
    rw [hregs₂ q hqc, q₁ q hq]
  · wram_simp
    rw [hz₂ a (by omega), hmem a ha]
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hg' with hg'' | hg''
    · have hle : (g' : ℕ) * (3 * (R * C) + 2) + (3 * (R * C) + 2) ≤ gS := by
        rw [← hgS, ← hS, ← hRC]
        have := Nat.mul_le_mul_right (3 * (R * C) + 2) hg''
        rw [Nat.succ_mul] at this
        exact this
      refine (hmats g' hg'').mono_mem fun a ha => ?_
      wram_simp
      exact hz₂ a (by omega)
    · have hgg : g' = ⟨g, hlt⟩ := Fin.ext hg''
      subst hgg
      have hfin : f + 9 + p + g * (3 * (R * C) + 2) = Mg := by rw [← hMg, ← hgS, ← hS, ← hRC]
      rw [hfin]
      have hzero := hpro.mem_zero
      refine matAt_of_cells hw ⟨g, hlt⟩ hTg (fun a ha => ?_) ?_ (by omega) ?_ ?_ ?_
      · wram_simp
        rw [hmem₂ a (by omega), hM₁ a ha]
      · have r : ∀ a, a < f + 6 → (y₂.set gi (g + 1)).mem a = y₀.mem a := fun a ha => by
          wram_simp
          rw [hz₂ a (by omega), hmem a (by omega)]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [r _ (by omega), hzero.1]
        · rw [r _ (by omega), hzero.2.1]
        · rw [r _ (by omega), hzero.2.2.1]
        · rw [r _ (by omega), hzero.2.2.2.1]
        · rw [r _ (by omega), hzero.2.2.2.2.1]
        · rw [r _ (by omega), hzero.2.2.2.2.2]
      · wram_simp
        rw [hmem₂ _ (by omega), g₅.1]
      · wram_simp
        rw [hmem₂ _ (by omega), g₅.2]
      · intro e' he'
        rw [hRC] at he' ⊢
        exact (hcells₂ e' he').congr (by wram_simp) (by wram_simp) (by wram_simp)

/-! #### The program -/

/-- **The padded family on the word RAM.** For a family `A` of `p` integer `m × n` matrices at `pa`
(`IntMatFamilyAt`) below the frontier `f`, and `R`, `C` in `pr`, `pc`, the program writes the family
`padFam A R C` (`RatFamAt`) at `f + 6` and leaves its address in `res`, within `time p R C` instructions and
`alloc p R C` cells. The entries share the integers of the input. Memory below `f`, `pa`, `pr` and `pc` are
unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 29) {P R C f p m n : ℕ} {A : Fin p → Matrix (Fin m) (Fin n) ℤ}
    (hf : x.regs frontier = f) (hpa : x.regs pa = P) (hpr : x.regs pr = R) (hpc : x.regs pc = C)
    (hA : IntMatFamilyAt w x.mem P A f) (hfit : Fits w (f + alloc p R C)) :
    ∃ y, ExecWithin w program x y (time p R C) ∧
      RatFamAt w y.mem (y.regs res) (padFam A R C) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc p R C ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs pa = P ∧ y.regs pr = R ∧ y.regs pc = C := by
  have hA' := hA
  obtain ⟨hPf, hmp, hmm, hmn, -⟩ := hA'
  obtain ⟨RC, hRC⟩ : ∃ v, R * C = v := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ v, 3 * RC + 2 = v := ⟨_, rfl⟩
  obtain ⟨pS, hpS⟩ : ∃ v, p * S = v := ⟨_, rfl⟩
  have hal : alloc p R C = (p + 1) * S + p + 9 := by rw [alloc, hRC, hS]
  have hpS' : (p + 1) * S = pS + S := by rw [← hpS]; ring
  unfold program
  refine WP.exists_execWithin (WP.seq ?_)
  wram_call (prologue_exec hw x hf hpa hpr hpc (by omega) hmp hmm hmn hfit) with y₀ hpro
  wram_exec
  refine WP.name fun y₁ hy₁ => ?_
  have g₁ : ∀ q : Fin 29, q ≠ gi → y₁.regs q = y₀.regs q := by
    intro q hq; subst hy₁; wram_simp
  have g₂ : y₁.regs gi = 0 := by subst hy₁; wram_simp
  have g₃ : y₁.mem = y₀.mem := by subst hy₁; rfl
  have hI : MatInv w A R C f y₀ (y₁.regs gi) y₁ := by
    refine ⟨fun q hq => g₁ q (fun h => hq (by rw [h]; decide)), fun a _ => by rw [g₃], fun g' hg' => ?_⟩
    rw [g₂] at hg'
    omega
  obtain ⟨y, hrun, ⟨hregs, hmem, hmats⟩, -⟩ := ExecWithin.loop_count (index := gi) (limit := np) (N := p)
    (T := 22 * (R * C) + 12) (body := matBody) (MatInv w A R C f y₀)
    (fun y' hy' => by rw [hy'.1 np (by decide), hpro.regs_np])
    (matBody_exec hw x y₀ hA hpro hfit) (by omega) hI
  rw [g₂, Nat.sub_zero] at hrun
  refine WP.of_execWithin hrun ?_
  have r_res : y.regs res = f + 6 := by rw [hregs res (by decide), hpro.regs_res]
  have r_fr : y.regs frontier = f + 9 + p + pS := by
    rw [hregs frontier (by decide), hpro.regs_frontier, hRC, hS, hpS]
  have htm : p * (22 * RC + 12 + 2) + 6 * p = p * (22 * RC + 20) := by ring
  refine ⟨by unfold time; rw [hRC]; omega, ?_, by omega, by rw [r_fr, hal]; omega,
    fun a ha => by rw [hmem a (by omega), hpro.mem_lt a ha], by rw [hregs pa (by decide), hpro.regs_pa],
    by rw [hregs pr (by decide), hpro.regs_pr], by rw [hregs pc (by decide), hpro.regs_pc]⟩
  rw [r_res, r_fr]
  refine ⟨by omega, by rw [hmem _ (by omega), hpro.mem_head.1],
    by rw [show f + 6 + 1 = f + 7 by omega, hmem _ (by omega), hpro.mem_head.2.1],
    by rw [show f + 6 + 2 = f + 8 by omega, hmem _ (by omega), hpro.mem_head.2.2], fun g => ?_⟩
  have e9 : f + 6 + 3 + (g : ℕ) = f + 9 + g := by omega
  rw [e9, hmem _ (by omega), hpro.mem_ptr g g.2]
  have hle : (g : ℕ) * (3 * (R * C) + 2) + (3 * (R * C) + 2) ≤ pS := by
    rw [← hpS, ← hS, ← hRC]
    have := Nat.mul_le_mul_right (3 * (R * C) + 2) g.2
    rw [Nat.succ_mul] at this
    exact this
  exact RatVec.matAt_mono (hmats g g.2) (by omega)

/-- **The padded family on renamed registers.** `PadFamW.exec` for the program run on the registers chosen by an
injective `g`; the registers outside the image of `g` are unchanged. -/
theorem exec_rename {r w : ℕ} (g : Fin 29 → Fin r) (hg : g.Injective) (hw : 2 ≤ w) (x : Data r)
    {P R C f p m n : ℕ} {A : Fin p → Matrix (Fin m) (Fin n) ℤ} (hf : x.regs (g frontier) = f)
    (hpa : x.regs (g pa) = P) (hpr : x.regs (g pr) = R) (hpc : x.regs (g pc) = C)
    (hA : IntMatFamilyAt w x.mem P A f) (hfit : Fits w (f + alloc p R C)) :
    ∃ y, ExecWithin w (program.rename g) x y (time p R C) ∧
      RatFamAt w y.mem (y.regs (g res)) (padFam A R C) (y.regs (g frontier)) ∧
      f ≤ y.regs (g frontier) ∧ y.regs (g frontier) ≤ f + alloc p R C ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs (g pa) = P ∧ y.regs (g pr) = R ∧ y.regs (g pc) = C ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hf hpa hpr hpc hA hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, hframe⟩

/-- `m + n` is below the allocation bound of the square family. -/
theorem add_le_alloc_square (p m n : ℕ) : m + n ≤ alloc p (m + n) (m + n) := by
  unfold alloc
  have h1 := Nat.le_mul_self (m + n)
  have h2 : 3 * ((m + n) * (m + n)) + 2 ≤ (p + 1) * (3 * ((m + n) * (m + n)) + 2) :=
    Nat.le_mul_of_pos_left _ (by omega)
  omega

/-- **The zero-padded square family on the word RAM** (the input of the main loop). For a family `A` of `p` integer
`m × n` matrices at `pa` (`IntMatFamilyAt`) below the frontier `f`, the program writes `squarePad A` (`RatFamAt`)
and leaves its address in `res`, within `time p (m + n) (m + n) + 8` instructions and `alloc p (m + n) (m + n)` cells.
Memory below `f` and `pa` are unchanged. -/
theorem squareExec {w : ℕ} (hw : 2 ≤ w) (x : Data 29) {P f p m n : ℕ} {A : Fin p → Matrix (Fin m) (Fin n) ℤ}
    (hf : x.regs frontier = f) (hpa : x.regs pa = P) (hA : IntMatFamilyAt w x.mem P A f)
    (hfit : Fits w (f + alloc p (m + n) (m + n))) :
    ∃ y, ExecWithin w squareProgram x y (time p (m + n) (m + n) + 8) ∧
      RatFamAt w y.mem (y.regs res) (squarePad A) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc p (m + n) (m + n) ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs pa = P := by
  have hA' := hA
  obtain ⟨hPf, -, hmm, hmn, -⟩ := hA'
  have h1 : Fits w 1 := fits_one (by omega)
  have h2 : Fits w 2 := (fits_self w).of_le hw
  have hf₁ : Fits w (P + 1) := hfit.of_le (by omega)
  have hf₂ : Fits w (P + 2) := hfit.of_le (by omega)
  have hf₃ : Fits w (m + n) := hfit.of_le (by have := add_le_alloc_square p m n; omega)
  unfold squareProgram
  wram_exec [hpa, hmm, hmn]
  refine WP.name fun y₁ hy₁ => ?_
  have e₁ : y₁.regs frontier = f := by subst hy₁; wram_simp [hf]
  have e₂ : y₁.regs pa = P := by subst hy₁; wram_simp [hpa]
  have e₃ : y₁.regs pr = m + n := by subst hy₁; wram_simp
  have e₄ : y₁.regs pc = m + n := by subst hy₁; wram_simp
  have e₅ : y₁.mem = x.mem := by subst hy₁; rfl
  wram_call (exec hw y₁ e₁ e₂ e₃ e₄ (by rw [e₅]; exact hA) hfit) with y ⟨k₁, k₂, k₃, k₄, k₅, -, -⟩
  rw [padFam_square] at k₁
  exact ⟨by omega, k₁, k₂, k₃, fun a ha => by rw [k₄ a ha, e₅], k₅⟩

/-- **The cast family on the word RAM** (the input of the last step). For a family `A` of `p` integer `m × n`
matrices at `pa` (`IntMatFamilyAt`) below the frontier `f`, the program writes `castQ A` (`RatFamAt`) and leaves its
address in `res`, within `time p m n + 8` instructions and `alloc p m n` cells. Memory below `f` and `pa` are
unchanged. -/
theorem castExec {w : ℕ} (hw : 2 ≤ w) (x : Data 29) {P f p m n : ℕ} {A : Fin p → Matrix (Fin m) (Fin n) ℤ}
    (hf : x.regs frontier = f) (hpa : x.regs pa = P) (hA : IntMatFamilyAt w x.mem P A f)
    (hfit : Fits w (f + alloc p m n)) :
    ∃ y, ExecWithin w castProgram x y (time p m n + 8) ∧
      RatFamAt w y.mem (y.regs res) (castQ A) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc p m n ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs pa = P := by
  have hA' := hA
  obtain ⟨hPf, -, hmm, hmn, -⟩ := hA'
  have h1 : Fits w 1 := fits_one (by omega)
  have h2 : Fits w 2 := (fits_self w).of_le hw
  have hf₁ : Fits w (P + 1) := hfit.of_le (by omega)
  have hf₂ : Fits w (P + 2) := hfit.of_le (by omega)
  unfold castProgram
  wram_exec [hpa, hmm, hmn]
  refine WP.name fun y₁ hy₁ => ?_
  have e₁ : y₁.regs frontier = f := by subst hy₁; wram_simp [hf]
  have e₂ : y₁.regs pa = P := by subst hy₁; wram_simp [hpa]
  have e₃ : y₁.regs pr = m := by subst hy₁; wram_simp
  have e₄ : y₁.regs pc = n := by subst hy₁; wram_simp
  have e₅ : y₁.mem = x.mem := by subst hy₁; rfl
  wram_call (exec hw y₁ e₁ e₂ e₃ e₄ (by rw [e₅]; exact hA) hfit) with y ⟨k₁, k₂, k₃, k₄, k₅, -, -⟩
  rw [padFam_cast] at k₁
  exact ⟨by omega, k₁, k₂, k₃, fun a ha => by rw [k₄ a ha, e₅], k₅⟩

/-- `PadFamW.squareExec` on renamed registers. -/
theorem squareExec_rename {r w : ℕ} (g : Fin 29 → Fin r) (hg : g.Injective) (hw : 2 ≤ w) (x : Data r)
    {P f p m n : ℕ} {A : Fin p → Matrix (Fin m) (Fin n) ℤ} (hf : x.regs (g frontier) = f)
    (hpa : x.regs (g pa) = P) (hA : IntMatFamilyAt w x.mem P A f)
    (hfit : Fits w (f + alloc p (m + n) (m + n))) :
    ∃ y, ExecWithin w (squareProgram.rename g) x y (time p (m + n) (m + n) + 8) ∧
      RatFamAt w y.mem (y.regs (g res)) (squarePad A) (y.regs (g frontier)) ∧
      f ≤ y.regs (g frontier) ∧ y.regs (g frontier) ≤ f + alloc p (m + n) (m + n) ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs (g pa) = P ∧ ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅⟩, hframe⟩ :=
    ExecWithin.rename_post hg (squareExec hw (x.comap g) hf hpa hA hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, hframe⟩

/-- `PadFamW.castExec` on renamed registers. -/
theorem castExec_rename {r w : ℕ} (g : Fin 29 → Fin r) (hg : g.Injective) (hw : 2 ≤ w) (x : Data r)
    {P f p m n : ℕ} {A : Fin p → Matrix (Fin m) (Fin n) ℤ} (hf : x.regs (g frontier) = f)
    (hpa : x.regs (g pa) = P) (hA : IntMatFamilyAt w x.mem P A f) (hfit : Fits w (f + alloc p m n)) :
    ∃ y, ExecWithin w (castProgram.rename g) x y (time p m n + 8) ∧
      RatFamAt w y.mem (y.regs (g res)) (castQ A) (y.regs (g frontier)) ∧
      f ≤ y.regs (g frontier) ∧ y.regs (g frontier) ≤ f + alloc p m n ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs (g pa) = P ∧ ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅⟩, hframe⟩ :=
    ExecWithin.rename_post hg (castExec hw (x.comap g) hf hpa hA hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, hframe⟩

end PadFamW

end ShortestVectorLIP.WordRAM.IqsW
