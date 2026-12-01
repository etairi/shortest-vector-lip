import ShortestVectorLIP.WordRAM.Factoring.IntPolyW2
import ShortestVectorLIP.WordRAM.FactorLLL82.LatTable
import ShortestVectorLIP.Factoring.Algorithm

/-!
# The first rows of an integer table on the word RAM

Algorithm (3.1) of Lenstra–Lenstra–Lovász [LLL82] returns `h₀ = gcd(b_1, …, b_t)` for the first
`t` vectors of the reduced basis; at Level F the gcd is taken of `Factoring.firstRows b t`, the
first `t` rows of the matrix `b` as coefficient lists. This file copies them from an integer table
(`IntMatTableAt`) into a list of integer lists (`IntListListAt`) on the word RAM. No numbered
statement of the paper is proved here.

## The program

`FirstRowsW.program` (`16` registers, no subroutine): for the table of `b : Fin r → Fin r → ℤ` at
`pb` and a word `t ≤ r` in `tt`, it writes at the frontier `f` the length `t` and `t` pointer
cells, and then, for every row `j < t`, the list of the row at `L_j = j (r + 1) + f + t + 1`: the
length `r` and the `r` pointers of the row copied from the table (the integers are shared). Two
nested loops; all addresses are linear in the loop counters.

## Costs

The copy costs at most `FirstRowsW.time t r = t (8 r + 15) + 13` instructions and sets the frontier
to `f + FirstRowsW.alloc t r`, `alloc t r = t + 1 + t (r + 1)`, so `O(t (r + 1))`
(`FirstRowsW.time_le_poly`, `FirstRowsW.alloc_le_poly`).

## References

* [LLL82] A. K. Lenstra, H. W. Lenstra, Jr., L. Lovász, *Factoring polynomials with rational
  coefficients*, Math. Ann. 261 (1982), 515–534.
-/

namespace ShortestVectorLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword ShortestVectorLIP.Factoring

namespace FirstRowsW

/-! ### Level-F facts -/

/-- The length of `firstRows b t`. -/
theorem length_firstRows {r : ℕ} (b : Matrix (Fin r) (Fin r) ℤ) (t : ℕ) :
    (firstRows b t).length = t := by
  simp [firstRows]

/-- Row `j < r` of `firstRows b t`. -/
theorem getElem_firstRows {r : ℕ} (b : Matrix (Fin r) (Fin r) ℤ) {t j : ℕ} (hj : j < r)
    (h : j < (firstRows b t).length) : (firstRows b t)[j] = List.ofFn (b ⟨j, hj⟩) := by
  simp only [firstRows, List.getElem_map, List.getElem_range]
  exact dite_eq_left hj

/-! ### The program -/

/-- Input: the address of the table (preserved). -/
abbrev pb : Fin 16 := 0
/-- Input: the number `t` of rows (preserved). -/
abbrev tt : Fin 16 := 1
/-- The frontier. -/
abbrev frontier : Fin 16 := 2
/-- Output: the address of the list of rows. -/
abbrev res : Fin 16 := 3
/-- Constant one. -/
abbrev one : Fin 16 := 4
/-- Constant two. -/
abbrev two : Fin 16 := 5
/-- The number `r` of columns. -/
abbrev rr : Fin 16 := 6
/-- `r + 1`. -/
abbrev r1 : Fin 16 := 7
/-- `f + t + 1`, the address of the first row list. -/
abbrev base : Fin 16 := 8
/-- The row index `j`. -/
abbrev jj : Fin 16 := 9
/-- The address `L_j` of the list of row `j`. -/
abbrev lj : Fin 16 := 10
/-- The address of the first pointer of row `j` in the table. -/
abbrev sj : Fin 16 := 11
/-- The column index `c`. -/
abbrev cc : Fin 16 := 12
/-- Address scratch. -/
abbrev addr : Fin 16 := 13
/-- The pointer copied. -/
abbrev v : Fin 16 := 14
/-- Scratch. -/
abbrev tmp : Fin 16 := 15

/-- One pointer of row `j`: the cell `S_j + c` of the table to the cell `L_j + c + 1`. -/
def inner : Code .standard 16 := ram[
  addr ← sj + cc; v ← *addr; addr ← lj + cc; addr ← addr + one; *addr ← v; cc ← cc + one ]

/-- Row `j`: its pointer cell, its length cell, then its `r` pointers. -/
def outer : Code .standard 16 := ram[
  lj ← jj * r1; lj ← lj + base; addr ← res + jj; addr ← addr + one; *addr ← lj; *lj ← rr;
  sj ← jj * rr; sj ← sj + pb; sj ← sj + two; cc ← #0;
  while cc < rr do [ ⟪inner⟫ ];
  jj ← jj + one ]

/-- **The first `t` rows**: the length `t` at the frontier, then one row list per row. -/
def program : Code .standard 16 := ram[
  one ← #1; two ← #2; rr ← *pb; r1 ← rr + one; res ← frontier; *res ← tt; base ← res + tt;
  base ← base + one; tmp ← tt * r1; frontier ← base + tmp; jj ← #0;
  while jj < tt do [ ⟪outer⟫ ] ]

/-- The instruction bound. -/
def time (t r : ℕ) : ℕ := t * (8 * r + 15) + 13

/-- The cells allocated: the length and pointer cells, and the row lists. -/
def alloc (t r : ℕ) : ℕ := t + 1 + t * (r + 1)

/-- The invariant of the inner loop after `c` pointers of row `j`, from the memory `Y₀`. -/
def InnerInv (PB t r f j L S : ℕ) (Y₀ : ℕ → ℕ) (c : ℕ) (y : Data 16) : Prop :=
  y.regs pb = PB ∧ y.regs tt = t ∧ y.regs rr = r ∧ y.regs r1 = r + 1 ∧ y.regs res = f ∧
    y.regs base = f + t + 1 ∧ y.regs one = 1 ∧ y.regs two = 2 ∧
    y.regs frontier = f + t + 1 + t * (r + 1) ∧ y.regs jj = j ∧ y.regs lj = L ∧ y.regs sj = S ∧
    (∀ a, ¬(L + 1 ≤ a ∧ a < L + 1 + c) → y.mem a = Y₀ a) ∧
    ∀ c' < c, y.mem (L + c' + 1) = Y₀ (S + c')

/-- **One pointer** keeps the inner invariant. -/
theorem inner_step {w : ℕ} {PB t r f j L S : ℕ} {Y₀ : ℕ → ℕ} (hS : S + r ≤ L)
    (hfit : Fits w (L + r + 1)) (y : Data 16) (hy : InnerInv PB t r f j L S Y₀ (y.regs cc) y)
    (hn : y.regs cc < r) :
    ∃ z, ExecWithin w inner y z 6 ∧ InnerInv PB t r f j L S Y₀ (y.regs cc + 1) z ∧
      z.regs cc = y.regs cc + 1 := by
  obtain ⟨hpb, htt, hrr, hr1, hres, hbase, hone, htwo, hfr, hjj, hlj, hsj, hfr0, hcp⟩ := hy
  obtain ⟨c, hcv⟩ : ∃ c, y.regs cc = c := ⟨_, rfl⟩
  rw [hcv] at hn hfr0 hcp ⊢
  have hrd : y.mem (S + c) = Y₀ (S + c) := hfr0 _ (by omega)
  have hf1 : Fits w (S + c) := hfit.of_le (by omega)
  have hf2 : Fits w (L + c) := hfit.of_le (by omega)
  have hf3 : Fits w (L + c + 1) := hfit.of_le (by omega)
  have hf4 : Fits w (c + 1) := hfit.of_le (by omega)
  unfold inner
  wram_exec [hsj, hcv, hrd, hlj, hone]
  refine ⟨?_, by wram_simp⟩
  unfold InnerInv
  wram_simp [hpb, htt, hrr, hr1, hres, hbase, hone, htwo, hfr, hjj, hlj, hsj]
  simp only [Data.write_mem, Data.set_mem]
  refine ⟨fun a ha => ?_, fun c' hc' => ?_⟩
  · rw [Function.update_of_ne (by omega)]
    exact hfr0 a (by omega)
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hc' with hc' | rfl
    · rw [Function.update_of_ne (by omega)]
      exact hcp c' hc'
    · rw [Function.update_self]

/-- The invariant of the outer loop after `n` rows. -/
def OuterInv (PB t r f : ℕ) (M₀ : ℕ → ℕ) (n : ℕ) (y : Data 16) : Prop :=
  y.regs pb = PB ∧ y.regs tt = t ∧ y.regs rr = r ∧ y.regs r1 = r + 1 ∧ y.regs res = f ∧
    y.regs base = f + t + 1 ∧ y.regs one = 1 ∧ y.regs two = 2 ∧
    y.regs frontier = f + t + 1 + t * (r + 1) ∧ y.mem f = t ∧ (∀ a < f, y.mem a = M₀ a) ∧
    ∀ j < n, y.mem (f + j + 1) = j * (r + 1) + (f + t + 1) ∧
      y.mem (j * (r + 1) + (f + t + 1)) = r ∧
      ∀ c < r, y.mem (j * (r + 1) + (f + t + 1) + c + 1) = M₀ (j * r + PB + 2 + c)

/-- **One row** keeps the outer invariant. -/
theorem outer_step {w : ℕ} {PB t r f : ℕ} {M₀ : ℕ → ℕ} (htr : t ≤ r) (hPB : PB + 2 + r * r ≤ f)
    (hfit : Fits w (f + alloc t r)) (y : Data 16) (hy : OuterInv PB t r f M₀ (y.regs jj) y)
    (hn : y.regs jj < t) :
    ∃ z, ExecWithin w outer y z (8 * r + 13) ∧ OuterInv PB t r f M₀ (y.regs jj + 1) z ∧
      z.regs jj = y.regs jj + 1 := by
  obtain ⟨hpb, htt, hrr, hr1, hres, hbase, hone, htwo, hfr, hf0, hM, hrows⟩ := hy
  obtain ⟨n, hnv⟩ : ∃ n, y.regs jj = n := ⟨_, rfl⟩
  rw [hnv] at hn hrows ⊢
  unfold alloc at hfit
  have hnr1 : (n + 1) * (r + 1) ≤ t * (r + 1) := Nat.mul_le_mul_right _ hn
  have hsr1 : (n + 1) * (r + 1) = n * (r + 1) + (r + 1) := Nat.succ_mul n (r + 1)
  have hnr : (n + 1) * r ≤ r * r := Nat.mul_le_mul_right _ (by omega)
  have hsr : (n + 1) * r = n * r + r := Nat.succ_mul n r
  have hf1 : Fits w (n * (r + 1)) := hfit.of_le (by omega)
  have hf2 : Fits w (n * (r + 1) + (f + t + 1)) := hfit.of_le (by omega)
  have hf3 : Fits w (f + n) := hfit.of_le (by omega)
  have hf4 : Fits w (f + n + 1) := hfit.of_le (by omega)
  have hf5 : Fits w (n * r) := hfit.of_le (by omega)
  have hf6 : Fits w (n * r + PB) := hfit.of_le (by omega)
  have hf7 : Fits w (n * r + PB + 2) := hfit.of_le (by omega)
  have hf8 : Fits w (n + 1) := hfit.of_le (by omega)
  have h2 : Fits w 2 := hfit.of_le (by omega)
  unfold outer
  wram_exec [hnv, hr1, hbase, hres, hone, hrr, hpb, htwo]
  refine WP.name fun y₁ hy₁ => ?_
  have hc₀ : y₁.regs cc = 0 := by subst hy₁; wram_simp
  have hI : InnerInv PB t r f n (n * (r + 1) + (f + t + 1)) (n * r + PB + 2) y₁.mem
      (y₁.regs cc) y₁ := by
    rw [hc₀]
    subst hy₁
    unfold InnerInv
    wram_simp [hpb, htt, hrr, hr1, hres, hbase, hone, htwo, hfr, hnv]
    exact ⟨fun _ _ => trivial, fun c' hc' => hc'.elim⟩
  have hSL : n * r + PB + 2 + r ≤ n * (r + 1) + (f + t + 1) := by omega
  have hLfit : Fits w (n * (r + 1) + (f + t + 1) + r + 1) := hfit.of_le (by omega)
  obtain ⟨y₂, hy₂, hI₂, -⟩ := ExecWithin.loop_count (index := cc) (limit := rr) (N := r) (T := 6)
    (body := inner)
    (fun c y => InnerInv PB t r f n (n * (r + 1) + (f + t + 1)) (n * r + PB + 2) y₁.mem c y)
    (fun y hy => hy.2.2.1)
    (fun y hy hc => inner_step hSL hLfit y hy hc) (by omega) hI
  rw [hc₀, Nat.sub_zero] at hy₂
  refine WP.of_execWithin hy₂ ?_
  obtain ⟨hpb₂, htt₂, hrr₂, hr1₂, hres₂, hbase₂, hone₂, htwo₂, hfr₂, hjj₂, -, -, hfr0₂, hcp₂⟩ := hI₂
  have hm₁ : ∀ a, a ≠ f + n + 1 → a ≠ n * (r + 1) + (f + t + 1) → y₁.mem a = y.mem a := by
    intro a h₁ h₂
    subst hy₁
    simp only [Data.write_mem, Data.set_mem]
    rw [Function.update_of_ne h₂, Function.update_of_ne h₁]
  have hp₁ : y₁.mem (f + n + 1) = n * (r + 1) + (f + t + 1) := by
    subst hy₁
    simp only [Data.write_mem, Data.set_mem]
    rw [Function.update_of_ne (by omega), Function.update_self]
  have hl₁ : y₁.mem (n * (r + 1) + (f + t + 1)) = r := by
    subst hy₁
    simp only [Data.write_mem, Data.set_mem]
    rw [Function.update_self]
  wram_exec [hjj₂, hone₂]
  refine ⟨?_, by wram_simp⟩
  unfold OuterInv
  wram_simp [hpb₂, htt₂, hrr₂, hr1₂, hres₂, hbase₂, hone₂, htwo₂, hfr₂]
  have hout : ∀ a, ¬(n * (r + 1) + (f + t + 1) + 1 ≤ a ∧ a < n * (r + 1) + (f + t + 1) + 1 + r) →
      a ≠ f + n + 1 → a ≠ n * (r + 1) + (f + t + 1) → y₂.mem a = y.mem a := fun a h₁ h₂ h₃ => by
    rw [hfr0₂ a h₁, hm₁ a h₂ h₃]
  refine ⟨by rw [hout f (by omega) (by omega) (by omega), hf0],
    fun a ha => by rw [hout a (by omega) (by omega) (by omega), hM a ha], fun j hj => ?_⟩
  rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
  · have hjr1 : (j + 1) * (r + 1) ≤ n * (r + 1) := Nat.mul_le_mul_right _ hj
    have hsj1 : (j + 1) * (r + 1) = j * (r + 1) + (r + 1) := Nat.succ_mul j (r + 1)
    obtain ⟨hp, hl, hc⟩ := hrows j hj
    refine ⟨by rw [hout _ (by omega) (by omega) (by omega), hp],
      by rw [hout _ (by omega) (by omega) (by omega), hl], fun c hc' => ?_⟩
    rw [hout _ (by omega) (by omega) (by omega), hc c hc']
  · refine ⟨by rw [hfr0₂ _ (by omega), hp₁], by rw [hfr0₂ _ (by omega), hl₁], fun c hc => ?_⟩
    rw [hcp₂ c hc, hm₁ _ (by omega) (by omega), hM _ (by omega)]

/-- **The first rows on the word RAM.** For the integer table of `b : Fin r → Fin r → ℤ`
(`IntMatTableAt`) at `pb` below the frontier `f` and a word `t ≤ r` in `tt`, the program writes
`firstRows b t` (`IntListListAt`: fresh length and pointer cells, the integers shared with the
table) at `f`, leaves its address in `res` and sets the frontier to `f + alloc t r`, within
`time t r` instructions. Memory below `f`, `pb` and `tt` are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 16) {r t f : ℕ} {b : Matrix (Fin r) (Fin r) ℤ}
    (hf : x.regs frontier = f) (hb : IntMatTableAt w x.mem (x.regs pb) b f)
    (htt : x.regs tt = t) (htr : t ≤ r) (hfit : Fits w (f + alloc t r)) :
    ∃ y, ExecWithin w program x y (time t r) ∧
      f ≤ y.regs res ∧ IntListListAt w y.mem (y.regs res) (firstRows b t) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc t r ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs pb = x.regs pb ∧ y.regs tt = t := by
  obtain ⟨PB, hPB⟩ : ∃ p, x.regs pb = p := ⟨_, rfl⟩
  rw [hPB] at hb ⊢
  obtain ⟨hsz, hr0, -, hent⟩ := LatBasisW.intMatTableAt_cells.1 hb
  have hrr : r ≤ r * r := Nat.le_mul_self r
  unfold alloc at hfit
  have h1 : Fits w 1 := fits_one (by omega)
  have h2 : Fits w 2 := (fits_self w).of_le hw
  have hfr1 : Fits w (r + 1) := hfit.of_le (by omega)
  have hff : Fits w (f + t) := hfit.of_le (by omega)
  have hff1 : Fits w (f + t + 1) := hfit.of_le (by omega)
  have hftr : Fits w (t * (r + 1)) := hfit.of_le (by omega)
  have hfend : Fits w (f + t + 1 + t * (r + 1)) := hfit.of_le (by omega)
  have hfit' : Fits w (f + alloc t r) := by unfold alloc; exact hfit
  unfold program
  wram_exec [hPB, hr0, hf, htt]
  refine WP.name fun x₀ hx₀ => ?_
  have hj₀ : x₀.regs jj = 0 := by subst hx₀; wram_simp
  have hI : OuterInv PB t r f x.mem (x₀.regs jj) x₀ := by
    rw [hj₀]
    subst hx₀
    unfold OuterInv
    wram_simp [hPB, htt, hf]
    simp only [Data.write_mem, Data.set_mem]
    refine ⟨fun a ha => by rw [Function.update_of_ne (by omega)],
      fun j hj => absurd hj (by simp)⟩
  obtain ⟨y, hy, hyI, -⟩ := ExecWithin.loop_count (index := jj) (limit := tt) (N := t)
    (T := 8 * r + 13) (body := outer) (fun n y => OuterInv PB t r f x.mem n y)
    (fun y hy => hy.2.1)
    (fun y hy hn => outer_step htr hsz hfit' y hy hn) (by omega) hI
  rw [hj₀, Nat.sub_zero] at hy
  refine WP.of_execWithin hy ?_
  obtain ⟨hpb', htt', -, -, hres', -, -, -, hfr', hf0', hM', hrows'⟩ := hyI
  have hT : t * (8 * r + 13 + 2) = t * (8 * r + 15) := by ring
  refine ⟨by unfold time; omega, by omega, ?_, by omega, by unfold alloc; omega, hM', hpb',
    htt'⟩
  rw [hres', hfr']
  refine ⟨by rw [length_firstRows]; omega, by rw [length_firstRows, hf0'], fun j hj => ?_⟩
  have hjt : j < t := by have := length_firstRows b t; omega
  have hjr : j < r := by omega
  obtain ⟨hp, hl, hc⟩ := hrows' j hjt
  have hjr1 : (j + 1) * (r + 1) ≤ t * (r + 1) := Nat.mul_le_mul_right _ hjt
  have hsj1 : (j + 1) * (r + 1) = j * (r + 1) + (r + 1) := Nat.succ_mul j (r + 1)
  rw [show f + 1 + j = f + j + 1 by omega, hp, getElem_firstRows b hjr hj]
  refine ⟨by rw [List.length_ofFn]; omega, by rw [hl, List.length_ofFn], fun c hc' => ?_⟩
  have hcr : c < r := by simpa using hc'
  have hidx : j * r + PB + 2 + c = PB + 2 + (j * r + c) := by omega
  rw [show j * (r + 1) + (f + t + 1) + 1 + c = j * (r + 1) + (f + t + 1) + c + 1 by omega,
    hc c hcr, List.getElem_ofFn, hidx]
  exact ((hent ⟨j, hjr⟩ ⟨c, hcr⟩).mono_mem hM').mono (by omega)

/-- `FirstRowsW.exec` on renamed registers. -/
theorem exec_rename {k w : ℕ} (g : Fin 16 → Fin k) (hg : g.Injective) (hw : 2 ≤ w) (x : Data k)
    {r t f : ℕ} {b : Matrix (Fin r) (Fin r) ℤ} (hf : x.regs (g frontier) = f)
    (hb : IntMatTableAt w x.mem (x.regs (g pb)) b f) (htt : x.regs (g tt) = t) (htr : t ≤ r)
    (hfit : Fits w (f + alloc t r)) :
    ∃ y, ExecWithin w (program.rename g) x y (time t r) ∧
      f ≤ y.regs (g res) ∧
      IntListListAt w y.mem (y.regs (g res)) (firstRows b t) (y.regs (g frontier)) ∧
      f ≤ y.regs (g frontier) ∧ y.regs (g frontier) ≤ f + alloc t r ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs (g pb) = x.regs (g pb) ∧ y.regs (g tt) = t ∧
      ∀ j, (∀ i, g i ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hf hb htt htr hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, hframe⟩

/-- Call `FirstRowsW.program` in the bank `0, …, 15` of a file of `n ≥ 16` registers: copy the
arguments from `rpb, rtt, rfr`, run, copy the address of the rows to `rres` and the new frontier to
`rfr`. -/
def call {n : ℕ} (h : 16 ≤ n) (rpb rtt rfr rres : Fin n) : Code .standard n :=
  let g := natBank h
  let bpb := g pb; let btt := g tt; let bfr := g frontier; let bres := g res
  ram[ bpb ← rpb; btt ← rtt; bfr ← rfr; ⟪program.rename g⟫; rres ← bres; rfr ← bfr ]

/-- **Calling the copy of the first rows.** `FirstRowsW.exec` through `call`, for caller registers
outside the bank: `firstRows b t` (`IntListListAt`) at the address in `rres` (at least the
frontier `f`) and the new frontier in `rfr`; every register outside the bank other than `rres` and
`rfr` is unchanged. -/
theorem call_exec {n w : ℕ} (h : 16 ≤ n) {rpb rtt rfr rres : Fin n}
    (hrtt : ∀ i, natBank h i ≠ rtt) (hrfr : ∀ i, natBank h i ≠ rfr)
    (hrres : ∀ i, natBank h i ≠ rres) (hrf : rres ≠ rfr) (hw : 2 ≤ w) (x : Data n)
    {r t f : ℕ} {b : Matrix (Fin r) (Fin r) ℤ} (hfr : x.regs rfr = f)
    (hb : IntMatTableAt w x.mem (x.regs rpb) b f) (htt : x.regs rtt = t) (htr : t ≤ r)
    (hfit : Fits w (f + alloc t r)) :
    ∃ y, ExecWithin w (call h rpb rtt rfr rres) x y (time t r + 5) ∧
      f ≤ y.regs rres ∧ IntListListAt w y.mem (y.regs rres) (firstRows b t) (y.regs rfr) ∧
      f ≤ y.regs rfr ∧ y.regs rfr ≤ f + alloc t r ∧ (∀ a < f, y.mem a = x.mem a) ∧
      ∀ j, (∀ i, natBank h i ≠ j) → j ≠ rres → j ≠ rfr → y.regs j = x.regs j := by
  unfold call
  dsimp only
  wram_exec
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have e₁ : x₁.regs (natBank h frontier) = f := by subst hx₁; wram_simp [hfr]
  have e₂ : x₁.regs (natBank h pb) = x.regs rpb := by subst hx₁; wram_simp
  have e₃ : x₁.regs (natBank h tt) = t := by subst hx₁; wram_simp [htt]
  have ex : ∀ j, (∀ i, natBank h i ≠ j) → x₁.regs j = x.regs j := by
    intro j hj; subst hx₁; wram_simp
  wram_call (FirstRowsW.exec hw (x₁.comap (natBank h)) (b := b) (f := f) e₁
    (by show IntMatTableAt w x₁.mem (x₁.regs (natBank h pb)) b f; rw [em₁, e₂]; exact hb) e₃ htr
    hfit)
    renamed (natBank_injective h) with y ⟨⟨hlo, hrows, hflo, hhi, hmem, -, -⟩, hout⟩
  wram_exec
  refine ⟨by wram_simp; exact hlo, ?_, ?_, ?_, fun a ha => ?_, fun j hj h1 h2 => ?_⟩
  · wram_simp
    exact hrows
  · wram_simp
    exact hflo
  · wram_simp
    exact hhi
  · wram_simp
    rw [hmem a ha, em₁]
  · wram_simp
    rw [hout j hj, ex j hj]

/-! ### Costs -/

/-- `FirstRowsW.time` is monotone. -/
theorem time_mono {t t' r r' : ℕ} (ht : t ≤ t') (hr : r ≤ r') : time t r ≤ time t' r' := by
  unfold time
  have := Nat.mul_le_mul ht (show 8 * r + 15 ≤ 8 * r' + 15 by omega)
  omega

/-- `FirstRowsW.alloc` is monotone. -/
theorem alloc_mono {t t' r r' : ℕ} (ht : t ≤ t') (hr : r ≤ r') : alloc t r ≤ alloc t' r' := by
  unfold alloc
  have := Nat.mul_le_mul ht (show r + 1 ≤ r' + 1 by omega)
  omega

/-- **The instruction bound is polynomial**: `time t r ≤ 30 (P + 1)^2` for `t, r ≤ P`. -/
theorem time_le_poly {t r P : ℕ} (ht : t ≤ P) (hr : r ≤ P) : time t r ≤ 30 * (P + 1) ^ 2 := by
  have h₁ := time_mono ht hr
  have h₂ : time P P ≤ 30 * (P + 1) ^ 2 := by
    unfold time
    ring_nf
    omega
  omega

/-- **The memory bound is polynomial**: `alloc t r ≤ 3 (P + 1)^2` for `t, r ≤ P`. -/
theorem alloc_le_poly {t r P : ℕ} (ht : t ≤ P) (hr : r ≤ P) : alloc t r ≤ 3 * (P + 1) ^ 2 := by
  have h₁ := alloc_mono ht hr
  have h₂ : alloc P P ≤ 3 * (P + 1) ^ 2 := by
    unfold alloc
    ring_nf
    omega
  omega

end FirstRowsW

end ShortestVectorLIP.WordRAM
