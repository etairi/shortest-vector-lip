import ShortestVectorLIP.WordRAM.Factoring.IntPolyW2

/-!
# Prefixes and trimmed copies of integer lists on the word RAM

The word-RAM implementation of the factoring algorithm (3.5) of Lenstra–Lenstra–Lovász [LLL82]
(`WordRAM/FactorLLL82/`) often has to turn an integer view (`IntView`: pointer cells only, the
length in a register) into an integer list in the layout `IntListAt` (a length cell, then the
pointer cells): for the trimmed lists `trim l` of Level F (`Factoring.trim`), which are prefixes
of `l` (`PolyW.trim_eq_take`), and for the results of the algorithms (3.1), (3.3), (3.5). This file
provides the copy. No numbered statement of the paper is proved here.

## Programs

* `TakeW.program` (`10` registers): for an integer view `l` at `pa` and a word `t ≤ |l|` in `nn`,
  the list `l.take t` at the frontier `f` (`IntListAt`: the length cell `t`, then the `t` pointer
  cells copied, the integers shared), with the frontier `f + t + 1`, within `9 t + 10`
  instructions.
* `TrimListW.program` (`20` registers; `TrimZ` and `TakeW` in the bank `0, …, 12`): for an
  integer view `l` at `pa` with its length in `la`, the trimmed list `trim l` (`IntListAt`) at
  `f + 2`, with `(trim l).length`, `deg l` and a pointer to `lead l` in registers (`TrimZ`), the
  frontier `f + 3 + (trim l).length`, within `TrimListW.time |l| = 23 |l| + 50` instructions.

Both have `exec`, `exec_rename` and a calling convention `call`, `call_exec` (arguments copied
into a low bank `natBank h`, results copied back).

## References

* [LLL82] A. K. Lenstra, H. W. Lenstra, Jr., L. Lovász, *Factoring polynomials with rational
  coefficients*, Math. Ann. 261 (1982), 515–534.
-/

namespace ShortestVectorLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword ShortestVectorLIP.Factoring

/-! ### The prefix of an integer view -/

namespace TakeW

/-- Input: the integer view `l` (preserved). -/
abbrev pa : Fin 10 := 0
/-- Input: the number `t` of entries to copy (preserved). -/
abbrev nn : Fin 10 := 1
/-- The frontier. -/
abbrev frontier : Fin 10 := 2
/-- Output: the address of the list `l.take t`. -/
abbrev res : Fin 10 := 3
/-- Constant one. -/
abbrev one : Fin 10 := 4
/-- The loop index `i`. -/
abbrev ii : Fin 10 := 5
/-- Address scratch. -/
abbrev addr : Fin 10 := 6
/-- The pointer of entry `i`. -/
abbrev v : Fin 10 := 7

/-- One entry: the pointer cell `pa + 1 + i` copied to the cell `f + 1 + i`. -/
def body : Code .standard 10 := ram[
  addr ← pa + ii; addr ← addr + one; v ← *addr;
  addr ← res + ii; addr ← addr + one; *addr ← v;
  ii ← ii + one ]

/-- **The prefix `l.take t` of an integer view**: the length `t` at the frontier `f`, then the
pointer cells. -/
def program : Code .standard 10 := ram[
  one ← #1; res ← frontier; *res ← nn; addr ← res + nn; frontier ← addr + one; ii ← #0;
  while ii < nn do [ ⟪body⟫ ] ]

/-- The instruction bound for `t` entries. -/
def time (t : ℕ) : ℕ := 9 * t + 10

/-- The loop invariant after `n` entries. -/
def Inv (A t f : ℕ) (M₀ : ℕ → ℕ) (n : ℕ) (y : Data 10) : Prop :=
  y.regs pa = A ∧ y.regs nn = t ∧ y.regs res = f ∧ y.regs one = 1 ∧
    y.regs frontier = f + t + 1 ∧ (∀ a < f, y.mem a = M₀ a) ∧ y.mem f = t ∧
    ∀ j < n, y.mem (f + 1 + j) = M₀ (A + 1 + j)

/-- **One entry** keeps the invariant. -/
theorem body_step {w : ℕ} (hw : 2 ≤ w) {l : List ℤ} {A t f : ℕ} {M₀ : ℕ → ℕ}
    (hl : IntView w M₀ A l f) (ht : t ≤ l.length) (hfit : Fits w (f + t + 1)) (y : Data 10)
    (hy : Inv A t f M₀ (y.regs ii) y) (hn : y.regs ii < t) :
    ∃ z, ExecWithin w body y z 7 ∧ Inv A t f M₀ (y.regs ii + 1) z ∧
      z.regs ii = y.regs ii + 1 := by
  obtain ⟨hpa, hnn, hres, hone, hfr, hM, hf, hdone⟩ := hy
  obtain ⟨n, hnv⟩ : ∃ n, y.regs ii = n := ⟨_, rfl⟩
  rw [hnv] at hn hdone ⊢
  have hAf : A + l.length < f := hl.1
  have h1 : Fits w 1 := fits_one (by omega)
  have hread : y.mem (A + n + 1) = M₀ (A + 1 + n) := by
    rw [hM _ (by omega), show A + n + 1 = A + 1 + n by omega]
  have hfa : Fits w (A + n + 1) := hfit.of_le (by omega)
  have hfb : Fits w (f + n + 1) := hfit.of_le (by omega)
  have hfn : Fits w (n + 1) := hfit.of_le (by omega)
  unfold body
  wram_exec [hpa, hres, hone, hnv, hread]
  refine ⟨?_, by wram_simp⟩
  unfold Inv
  wram_simp [hpa, hnn, hres, hone, hfr]
  simp only [Data.write_mem, Data.set_mem]
  refine ⟨fun a ha => ?_, ?_, fun j hj => ?_⟩
  · rw [Function.update_of_ne (by omega)]
    exact hM a ha
  · exact hf
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
    · rw [Function.update_of_ne (by omega)]
      exact hdone j hj
    · rw [show f + 1 + j = f + j + 1 by omega, Function.update_self]

/-- **The prefix of an integer view on the word RAM.** For an integer view `l` (`IntView`) at `pa`
below the frontier `f` and `t ≤ |l|` in `nn`, the program writes the list `l.take t`
(`IntListAt`, the integers shared with `l`) at `f`, leaves `f` in `res` and sets the frontier to
`f + t + 1`, within `9 t + 10` instructions. Memory below `f`, `pa` and `nn` are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 10) {l : List ℤ} {t f : ℕ}
    (hf : x.regs frontier = f) (hl : IntView w x.mem (x.regs pa) l f) (hnn : x.regs nn = t)
    (ht : t ≤ l.length) (hfit : Fits w (f + t + 1)) :
    ∃ y, ExecWithin w program x y (time t) ∧
      y.regs res = f ∧ IntListAt w y.mem f (l.take t) (f + t + 1) ∧
      y.regs frontier = f + t + 1 ∧ (∀ q < f, y.mem q = x.mem q) ∧
      y.regs pa = x.regs pa ∧ y.regs nn = t := by
  obtain ⟨A, hA⟩ : ∃ A, x.regs pa = A := ⟨_, rfl⟩
  rw [hA] at hl ⊢
  have h1 : Fits w 1 := fits_one (by omega)
  have hAf : A + l.length < f := hl.1
  have hft : Fits w (f + t) := hfit.of_le (by omega)
  unfold program
  wram_exec [hA, hf, hnn]
  refine WP.name fun x₀ hx₀ => ?_
  have hI : Inv A t f x.mem (x₀.regs ii) x₀ := by
    subst hx₀
    unfold Inv
    wram_simp [hA, hf, hnn]
    exact ⟨fun a ha => Function.update_of_ne (by omega) _ _, fun j hj => hj.elim⟩
  have hi₀ : x₀.regs ii = 0 := by subst hx₀; wram_simp
  obtain ⟨y, hy, hyI, -⟩ := ExecWithin.loop_count (index := ii) (limit := nn) (N := t)
    (T := 7) (body := body) (fun n y => Inv A t f x.mem n y)
    (fun y hy => hy.2.1) (fun y hy hn => body_step hw hl ht hfit y hy hn) (by omega) hI
  rw [hi₀, Nat.sub_zero] at hy
  refine WP.of_execWithin hy ?_
  obtain ⟨hpa', hnn', hres', -, hfr', hM', hf', hdone⟩ := hyI
  have hlen : (l.take t).length = t := by rw [List.length_take]; omega
  refine ⟨by unfold time; omega, hres', ⟨by omega, by rw [hf', hlen], fun i hi => ?_⟩, hfr',
    fun q hq => hM' q hq, hpa', hnn'⟩
  rw [hlen] at hi
  rw [hdone i hi, List.getElem_take]
  have hent := hl.2 i (by omega)
  rw [List.getD_eq_getElem _ _ (by omega)] at hent
  exact (hent.mono_mem hM').mono (by omega)

/-- `TakeW.exec` on renamed registers. -/
theorem exec_rename {r w : ℕ} (g : Fin 10 → Fin r) (hg : g.Injective) (hw : 2 ≤ w) (x : Data r)
    {l : List ℤ} {t f : ℕ} (hf : x.regs (g frontier) = f)
    (hl : IntView w x.mem (x.regs (g pa)) l f) (hnn : x.regs (g nn) = t) (ht : t ≤ l.length)
    (hfit : Fits w (f + t + 1)) :
    ∃ y, ExecWithin w (program.rename g) x y (time t) ∧
      y.regs (g res) = f ∧ IntListAt w y.mem f (l.take t) (f + t + 1) ∧
      y.regs (g frontier) = f + t + 1 ∧ (∀ q < f, y.mem q = x.mem q) ∧
      y.regs (g pa) = x.regs (g pa) ∧ y.regs (g nn) = t ∧
      ∀ j, (∀ i, g i ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hf hl hnn ht hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, hframe⟩

/-- Call `TakeW.program` in the bank `0, …, 9` of a file of `n ≥ 10` registers: copy the
arguments from `rpa`, `rnn`, `rfr`, run, copy the result to `rres` and the new frontier to
`rfr`. -/
def call {n : ℕ} (h : 10 ≤ n) (rpa rnn rfr rres : Fin n) : Code .standard n :=
  let g := natBank h
  let bpa := g pa; let bnn := g nn; let bfr := g frontier; let bres := g res
  ram[ bpa ← rpa; bnn ← rnn; bfr ← rfr; ⟪program.rename g⟫; rres ← bres; rfr ← bfr ]

/-- **Calling the prefix copy.** `TakeW.exec` through `call`, for caller registers outside the
bank: the list `l.take t` at the frontier `f`, its address in `rres` and the new frontier
`f + t + 1` in `rfr`; every register outside the bank other than `rres` and `rfr` is unchanged. -/
theorem call_exec {n w : ℕ} (h : 10 ≤ n) {rpa rnn rfr rres : Fin n}
    (hrnn : ∀ i, natBank h i ≠ rnn) (hrfr : ∀ i, natBank h i ≠ rfr)
    (hrres : ∀ i, natBank h i ≠ rres) (hrf : rres ≠ rfr) (hw : 2 ≤ w) (x : Data n)
    {l : List ℤ} {t f : ℕ} (hf : x.regs rfr = f) (hl : IntView w x.mem (x.regs rpa) l f)
    (hnn : x.regs rnn = t) (ht : t ≤ l.length) (hfit : Fits w (f + t + 1)) :
    ∃ y, ExecWithin w (call h rpa rnn rfr rres) x y (time t + 5) ∧
      y.regs rres = f ∧ IntListAt w y.mem f (l.take t) (f + t + 1) ∧
      y.regs rfr = f + t + 1 ∧ (∀ q < f, y.mem q = x.mem q) ∧
      ∀ j, (∀ i, natBank h i ≠ j) → j ≠ rres → j ≠ rfr → y.regs j = x.regs j := by
  unfold call
  dsimp only
  wram_exec
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have e₁ : x₁.regs (natBank h frontier) = f := by subst hx₁; wram_simp [hf]
  have e₂ : x₁.regs (natBank h pa) = x.regs rpa := by subst hx₁; wram_simp
  have e₃ : x₁.regs (natBank h nn) = t := by
    subst hx₁; wram_simp [hnn]
  have ex : ∀ j, (∀ i, natBank h i ≠ j) → x₁.regs j = x.regs j := by
    intro j hj; subst hx₁; wram_simp
  wram_call (TakeW.exec hw (x₁.comap (natBank h)) (l := l) (t := t) (f := f) e₁
    (by show IntView w x₁.mem (x₁.regs (natBank h pa)) l f; rw [em₁, e₂]; exact hl) e₃ ht hfit)
    renamed (natBank_injective h) with y ⟨⟨hres, hlist, hfr, hmem, -, -⟩, hout⟩
  wram_exec [hres, hfr]
  refine ⟨by wram_simp, hlist, by wram_simp, fun q hq => ?_, fun j hj h1 h2 => ?_⟩
  · wram_simp
    rw [hmem q hq, em₁]
  · wram_simp
    rw [hout j hj, ex j hj]

end TakeW

/-! ### The trimmed copy of an integer view -/

namespace TrimListW

/-- Input: the integer view `l` (preserved). -/
abbrev pa : Fin 20 := 13
/-- Input: the length of `l` (preserved). -/
abbrev la : Fin 20 := 14
/-- The frontier. -/
abbrev frontier : Fin 20 := 15
/-- Output: the address of the list `trim l`. -/
abbrev res : Fin 20 := 16
/-- Output: the length of `trim l`. -/
abbrev tl : Fin 20 := 17
/-- Output: a pointer to the integer `lead l`. -/
abbrev ld : Fin 20 := 18
/-- Output: `deg l`. -/
abbrev dg : Fin 20 := 19

/-- The bank of `TrimZ`. -/
theorem h13 : 13 ≤ 20 := by norm_num
/-- The bank of `TakeW`. -/
theorem h10 : 10 ≤ 20 := by norm_num

/-- A register outside the bank of `TrimZ`. -/
theorem nb13 (j : Fin 20) (hj : 13 ≤ j.val := by decide) : ∀ i, natBank h13 i ≠ j :=
  fun i => natBank_ne h13 (by omega) i
/-- A register outside the bank of `TakeW`. -/
theorem nb10 (j : Fin 20) (hj : 13 ≤ j.val := by decide) : ∀ i, natBank h10 i ≠ j :=
  fun i => natBank_ne h10 (by omega) i

/-- **The trimmed copy of an integer view**: `TrimZ` (the trimmed length, the degree and the
leading coefficient), then the prefix of that length (`TakeW`). -/
def program : Code .standard 20 := ram[
  ⟪TrimZ.call h13 pa la frontier tl ld dg⟫; ⟪TakeW.call h10 pa tl frontier res⟫ ]

/-- The instruction bound for a list of length `L`. -/
def time (L : ℕ) : ℕ := TrimZ.time L + TakeW.time L + 20

/-- **The trimmed copy on the word RAM.** For an integer view `l` at `pa` below the frontier `f`
with its length in `la`, the program writes `trim l` (`IntListAt`, the integers shared with `l`)
at `f + 2`, leaves `f + 2` in `res`, `(trim l).length` in `tl`, `deg l` in `dg` and a pointer to
the integer `lead l` in `ld` (below `f + 2`), and sets the frontier to `f + 3 + (trim l).length`,
within `time |l|` instructions. Memory below `f`, `pa` and `la` are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 20) {l : List ℤ} {f : ℕ}
    (hf : x.regs frontier = f) (hl : IntView w x.mem (x.regs pa) l f)
    (hla : x.regs la = l.length) (hfit : Fits w (f + 3 + l.length)) :
    ∃ y, ExecWithin w program x y (time l.length) ∧
      y.regs res = f + 2 ∧ IntListAt w y.mem (f + 2) (trim l) (f + 3 + (trim l).length) ∧
      y.regs tl = (trim l).length ∧ y.regs dg = deg l ∧
      IntAt w y.mem (y.regs ld) (lead l) (f + 2) ∧
      y.regs frontier = f + 3 + (trim l).length ∧ (∀ q < f, y.mem q = x.mem q) ∧
      y.regs pa = x.regs pa ∧ y.regs la = l.length := by
  have htl : (trim l).length ≤ l.length := length_trim_le l
  unfold program
  refine WP.exists_execWithin (WP.seq ?_)
  wram_call (TrimZ.call_exec h13 (nb13 la) (nb13 frontier) (nb13 tl) (nb13 ld) (nb13 dg)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hw x (l := l) (f := f)
    hf hl hla (hfit.of_le (by omega)))
    with x₁ ⟨h₁tl, h₁dg, h₁ld, h₁fr, h₁m, h₁o⟩
  have g₁ : ∀ r : Fin 20, 13 ≤ r.val → r ≠ tl → r ≠ ld → r ≠ dg → r ≠ frontier →
      x₁.regs r = x.regs r := fun r hr b₁ b₂ b₃ b₄ => h₁o r (nb13 r hr) b₁ b₂ b₃ b₄
  have hpa₁ : x₁.regs pa = x.regs pa := g₁ pa (by decide) (by decide) (by decide) (by decide)
    (by decide)
  have hla₁ : x₁.regs la = l.length := by
    rw [g₁ la (by decide) (by decide) (by decide) (by decide) (by decide), hla]
  have hview : IntView w x₁.mem (x₁.regs pa) l (f + 2) := by
    rw [hpa₁]
    exact (hl.mono_mem h₁m).mono (by omega)
  have htake : l.take (trim l).length = trim l := (PolyW.trim_eq_take l).symm
  wram_call (TakeW.call_exec h10 (nb10 tl) (nb10 frontier) (nb10 res) (by decide) hw x₁
    (l := l) (t := (trim l).length) (f := f + 2) h₁fr hview h₁tl htl (hfit.of_le (by omega)))
    with y ⟨hyres, hylist, hyfr, hym, hyo⟩
  rw [htake] at hylist
  have gy : ∀ r : Fin 20, 13 ≤ r.val → r ≠ res → r ≠ frontier → y.regs r = x₁.regs r :=
    fun r hr b₁ b₂ => hyo r (nb10 r hr) b₁ b₂
  refine ⟨?_, hyres, ?_, ?_, ?_, ?_, ?_, fun q hq => ?_, ?_, ?_⟩
  · have := TakeW.time.eq_1 (trim l).length
    have := TakeW.time.eq_1 l.length
    unfold time
    omega
  · rw [show f + 3 + (trim l).length = f + 2 + (trim l).length + 1 by omega]
    exact hylist
  · rw [gy tl (by decide) (by decide) (by decide), h₁tl]
  · rw [gy dg (by decide) (by decide) (by decide), h₁dg]
  · rw [gy ld (by decide) (by decide) (by decide)]
    exact h₁ld.mono_mem fun a ha => hym a ha
  · rw [hyfr]
    omega
  · rw [hym q (by omega), h₁m q hq]
  · rw [gy pa (by decide) (by decide) (by decide), hpa₁]
  · rw [gy la (by decide) (by decide) (by decide), hla₁]

/-- `TrimListW.exec` on renamed registers. -/
theorem exec_rename {r w : ℕ} (g : Fin 20 → Fin r) (hg : g.Injective) (hw : 2 ≤ w) (x : Data r)
    {l : List ℤ} {f : ℕ} (hf : x.regs (g frontier) = f)
    (hl : IntView w x.mem (x.regs (g pa)) l f) (hla : x.regs (g la) = l.length)
    (hfit : Fits w (f + 3 + l.length)) :
    ∃ y, ExecWithin w (program.rename g) x y (time l.length) ∧
      y.regs (g res) = f + 2 ∧ IntListAt w y.mem (f + 2) (trim l) (f + 3 + (trim l).length) ∧
      y.regs (g tl) = (trim l).length ∧ y.regs (g dg) = deg l ∧
      IntAt w y.mem (y.regs (g ld)) (lead l) (f + 2) ∧
      y.regs (g frontier) = f + 3 + (trim l).length ∧ (∀ q < f, y.mem q = x.mem q) ∧
      y.regs (g pa) = x.regs (g pa) ∧ y.regs (g la) = l.length ∧
      ∀ j, (∀ i, g i ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hf hl hla hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, hframe⟩

/-- Call `TrimListW.program` in the bank `0, …, 19` of a file of `n ≥ 20` registers: copy the
arguments from `rpa`, `rla`, `rfr`, run, copy the results to `rres`, `rtl`, `rld`, `rdg` and the
new frontier to `rfr`. -/
def call {n : ℕ} (h : 20 ≤ n) (rpa rla rfr rres rtl rld rdg : Fin n) : Code .standard n :=
  let g := natBank h
  let bpa := g pa; let bla := g la; let bfr := g frontier; let bres := g res; let btl := g tl
  let bld := g ld; let bdg := g dg
  ram[ bpa ← rpa; bla ← rla; bfr ← rfr; ⟪program.rename g⟫; rres ← bres; rtl ← btl;
    rld ← bld; rdg ← bdg; rfr ← bfr ]

/-- **Calling the trimmed copy.** `TrimListW.exec` through `call`, for caller registers outside
the bank: `trim l` at `f + 2` (address in `rres`), its length in `rtl`, a pointer to `lead l` in
`rld`, `deg l` in `rdg`, the frontier `f + 3 + (trim l).length` in `rfr`; every register outside
the bank other than these is unchanged. -/
theorem call_exec {n w : ℕ} (h : 20 ≤ n) {rpa rla rfr rres rtl rld rdg : Fin n}
    (hrla : ∀ i, natBank h i ≠ rla) (hrfr : ∀ i, natBank h i ≠ rfr)
    (hrres : ∀ i, natBank h i ≠ rres) (hrtl : ∀ i, natBank h i ≠ rtl)
    (hrld : ∀ i, natBank h i ≠ rld) (hrdg : ∀ i, natBank h i ≠ rdg)
    (h₁ : rres ≠ rtl) (h₂ : rres ≠ rld) (h₃ : rres ≠ rdg) (h₄ : rres ≠ rfr) (h₅ : rtl ≠ rld)
    (h₆ : rtl ≠ rdg) (h₇ : rtl ≠ rfr) (h₈ : rld ≠ rdg) (h₉ : rld ≠ rfr) (h₁₀ : rdg ≠ rfr)
    (hw : 2 ≤ w) (x : Data n) {l : List ℤ} {f : ℕ} (hf : x.regs rfr = f)
    (hl : IntView w x.mem (x.regs rpa) l f) (hla : x.regs rla = l.length)
    (hfit : Fits w (f + 3 + l.length)) :
    ∃ y, ExecWithin w (call h rpa rla rfr rres rtl rld rdg) x y (time l.length + 9) ∧
      y.regs rres = f + 2 ∧ IntListAt w y.mem (f + 2) (trim l) (f + 3 + (trim l).length) ∧
      y.regs rtl = (trim l).length ∧ y.regs rdg = deg l ∧
      IntAt w y.mem (y.regs rld) (lead l) (f + 2) ∧
      y.regs rfr = f + 3 + (trim l).length ∧ (∀ q < f, y.mem q = x.mem q) ∧
      ∀ j, (∀ i, natBank h i ≠ j) → j ≠ rres → j ≠ rtl → j ≠ rld → j ≠ rdg → j ≠ rfr →
        y.regs j = x.regs j := by
  unfold call
  dsimp only
  wram_exec
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have e₁ : x₁.regs (natBank h frontier) = f := by subst hx₁; wram_simp [hf]
  have e₂ : x₁.regs (natBank h pa) = x.regs rpa := by subst hx₁; wram_simp
  have e₃ : x₁.regs (natBank h la) = l.length := by
    subst hx₁; wram_simp [hla]
  have ex : ∀ j, (∀ i, natBank h i ≠ j) → x₁.regs j = x.regs j := by
    intro j hj; subst hx₁; wram_simp
  wram_call (TrimListW.exec hw (x₁.comap (natBank h)) (l := l) (f := f) e₁
    (by show IntView w x₁.mem (x₁.regs (natBank h pa)) l f; rw [em₁, e₂]; exact hl) e₃ hfit)
    renamed (natBank_injective h) with y ⟨⟨hres, hlist, htl, hdg, hld, hfr, hmem, -, -⟩, hout⟩
  wram_exec [hres, htl, hdg, hfr]
  refine ⟨by wram_simp, hlist, by wram_simp, by wram_simp, ?_, by wram_simp, fun q hq => ?_,
    fun j hj b₁ b₂ b₃ b₄ b₅ => ?_⟩
  · wram_simp
    exact hld
  · wram_simp
    rw [hmem q hq, em₁]
  · wram_simp
    rw [hout j hj, ex j hj]

end TrimListW

end ShortestVectorLIP.WordRAM
