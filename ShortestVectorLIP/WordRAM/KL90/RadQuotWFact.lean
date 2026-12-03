import ShortestVectorLIP.WordRAM.KL90.RadQuotWFind
import ShortestVectorLIP.WordRAM.KL90.PermFnW

/-!
# [KL90] stage W9 on the word RAM: the action on the socle factors (table of `factFun`)

Word-RAM (Level W) refinement of `factFun O n fs c` (`Algorithm/KL90/RadQuotFactors.lean`): the
function on `Fin n` induced by conjugation by `c` on the indices of the factors `fs` (identity on the
other points, and everywhere when `|fs| > n`), written as a function array (`FunAt`). No result of
the paper is proved here.

## Level F

* `factCell O fs c x`: the value of `factFun` at the point `x`, as a natural number
  (`val_factFun`); `factIdx_eq_find`: `factIdx` is the search of `FactFindW` on the conjugates
  `tableF 0 [c] fs[x]`.

## The program `FactFunW C` (`C.r + 80` registers: `FactFindW` in the first `C.r + 32`, then
`pc, pF, nn, beta, half, frontier, res, …`, then the bank of `TableW` at `C.r + 48`)

At the frontier `f`: the header `n`, the `n` cells of the table, and the record `[1, →c]` of the
list `[c]` at `f + n + 1`. For each point `x < n`: the cell `f + 1 + x` gets `x`; if
`x < |fs| ≤ n`, `TableW` (mode `0`) writes the conjugates `c fs[x] c⁻¹` at the scratch base
`f + n + 3` and `FactFindW` searches the first factor containing them (`work`); the cell gets the
index found. The final frontier is `f + n + 3` (the scratch is dropped).
-/

namespace ShortestVectorLIP.WordRAM.KL90W

open Cslib.WordRAM Cslib.WordRAM.Multiword
open ShortestVectorLIP.WordRAM
open Algorithm Algorithm.KL90

/-! ### Level F -/

section LevelF

variable (O : MembershipOracle) {n : ℕ}

/-- The cell of the table of `factFun` at the point `x`. -/
def factCell (fs : List (List (Equiv.Perm (Fin n)))) (c : Equiv.Perm (Fin n)) (x : ℕ) : ℕ :=
  if x < fs.length ∧ fs.length ≤ n then factIdx O fs c x else x

/-- `factFun` in coordinates. -/
theorem val_factFun (fs : List (List (Equiv.Perm (Fin n)))) (c : Equiv.Perm (Fin n)) (x : Fin n) :
    (factFun O n fs c x : ℕ) = factCell O fs c x := by
  unfold factFun factCell
  by_cases h : x.val < fs.length ∧ fs.length ≤ n
  · rw [dite_eq_left h, ite_eq_left h]
  · rw [dite_eq_right h, ite_eq_right h]

/-- **`factIdx` is the search over the conjugates** `tableF 0 [c] fs[x]`. -/
theorem factIdx_eq_find (fs : List (List (Equiv.Perm (Fin n)))) (c : Equiv.Perm (Fin n)) (x : ℕ) :
    factIdx O fs c x =
      ((List.range fs.length).find? (FactFindW.pred O (tableF 0 [c] (fs.getD x [])) fs)).getD x := by
  rw [radQ_tableF_singleton]
  rfl

end LevelF

namespace FactFunW

variable {O : MembershipOracle} {C : MembershipCode O}

/-- Input: the element `c` (`PermAt`; preserved). -/
abbrev pc : Fin (C.r + 16 + 16 + 48) := ⟨C.r + 32, by omega⟩
/-- Input: the factors `fs` (`PermListListAt`; preserved). -/
abbrev pF : Fin (C.r + 16 + 16 + 48) := ⟨C.r + 33, by omega⟩
/-- Input: the degree `n` (preserved). -/
abbrev nn : Fin (C.r + 16 + 16 + 48) := ⟨C.r + 34, by omega⟩
/-- Holds `radix w` (preserved). -/
abbrev beta : Fin (C.r + 16 + 16 + 48) := ⟨C.r + 35, by omega⟩
/-- Holds `w / 2` (preserved). -/
abbrev half : Fin (C.r + 16 + 16 + 48) := ⟨C.r + 36, by omega⟩
/-- The frontier. -/
abbrev frontier : Fin (C.r + 16 + 16 + 48) := ⟨C.r + 37, by omega⟩
/-- Output: the address of the table (the initial frontier). -/
abbrev res : Fin (C.r + 16 + 16 + 48) := ⟨C.r + 38, by omega⟩
/-- Loop index: the point. -/
abbrev xx : Fin (C.r + 16 + 16 + 48) := ⟨C.r + 39, by omega⟩
/-- The number of factors. -/
abbrev lf : Fin (C.r + 16 + 16 + 48) := ⟨C.r + 40, by omega⟩
/-- The address of the record of `[c]`. -/
abbrev sg : Fin (C.r + 16 + 16 + 48) := ⟨C.r + 41, by omega⟩
/-- The scratch base. -/
abbrev F0 : Fin (C.r + 16 + 16 + 48) := ⟨C.r + 42, by omega⟩
/-- Constant one. -/
abbrev one : Fin (C.r + 16 + 16 + 48) := ⟨C.r + 43, by omega⟩
/-- Constant zero. -/
abbrev zero : Fin (C.r + 16 + 16 + 48) := ⟨C.r + 44, by omega⟩
/-- The address of the current cell. -/
abbrev t : Fin (C.r + 16 + 16 + 48) := ⟨C.r + 45, by omega⟩
/-- Scratch. -/
abbrev u : Fin (C.r + 16 + 16 + 48) := ⟨C.r + 46, by omega⟩
/-- Scratch. -/
abbrev v : Fin (C.r + 16 + 16 + 48) := ⟨C.r + 47, by omega⟩

/-- The bank of `TableW`: register `j` is register `C.r + 48 + j`. -/
def tb (C : MembershipCode O) (j : Fin 32) : Fin (C.r + 16 + 16 + 48) :=
  ⟨C.r + 48 + j.val, by omega⟩

theorem tb_injective (C : MembershipCode O) : (tb C).Injective := by
  intro a b e; have := congrArg Fin.val e; simp only [tb] at this; exact Fin.ext (by omega)

/-- `TableW.pX`. -/
abbrev tX : Fin (C.r + 16 + 16 + 48) := ⟨C.r + 48, by omega⟩
/-- `TableW.pL`. -/
abbrev tL : Fin (C.r + 16 + 16 + 48) := ⟨C.r + 49, by omega⟩
/-- `TableW.frontier`. -/
abbrev tfr : Fin (C.r + 16 + 16 + 48) := ⟨C.r + 50, by omega⟩
/-- `TableW.res`. -/
abbrev tres : Fin (C.r + 16 + 16 + 48) := ⟨C.r + 51, by omega⟩
/-- `TableW.md`. -/
abbrev tmd : Fin (C.r + 16 + 16 + 48) := ⟨C.r + 58, by omega⟩
/-- `FactFindW.pL`. -/
abbrev fL : Fin (C.r + 16 + 16 + 48) := ⟨C.r + 16, by omega⟩
/-- `FactFindW.pF`. -/
abbrev fF : Fin (C.r + 16 + 16 + 48) := ⟨C.r + 17, by omega⟩
/-- `FactFindW.beta`. -/
abbrev fbeta : Fin (C.r + 16 + 16 + 48) := ⟨C.r + 18, by omega⟩
/-- `FactFindW.half`. -/
abbrev fhalf : Fin (C.r + 16 + 16 + 48) := ⟨C.r + 19, by omega⟩
/-- `FactFindW.frontier`. -/
abbrev ffr : Fin (C.r + 16 + 16 + 48) := ⟨C.r + 20, by omega⟩
/-- `FactFindW.idx`. -/
abbrev fidx : Fin (C.r + 16 + 16 + 48) := ⟨C.r + 21, by omega⟩

/-- The bank of `TableW` misses the own registers. -/
theorem tb_ne_mine (C : MembershipCode O) (j : Fin 32) {i : ℕ}
    (hi : C.r + 32 + i < C.r + 16 + 16 + 48) (h16 : i < 16) : tb C j ≠ ⟨C.r + 32 + i, hi⟩ := by
  intro e; have := congrArg Fin.val e; simp only [tb] at this; omega

/-- The registers of `FactFindW` miss the own registers. -/
theorem castAdd_ne_mine (C : MembershipCode O) (k : Fin (C.r + 16 + 16)) {i : ℕ}
    (hi : C.r + 32 + i < C.r + 16 + 16 + 48) : Fin.castAdd 48 k ≠ ⟨C.r + 32 + i, hi⟩ := by
  intro e; have := congrArg Fin.val e; simp only [Fin.val_castAdd] at this; have := k.2; omega

/-- **The cell of a point in the work case**: the conjugates of `fs[x]` by `c` (`TableW`), then the
search (`FactFindW`); the index found in `u`. -/
def work (C : MembershipCode O) : Code .standard (C.r + 16 + 16 + 48) := ram[
  u ← pF + one; u ← u + xx; u ← *u;
  tX ← sg; tL ← u; tmd ← zero; tfr ← F0;
  ⟪TableW.program.rename (tb C)⟫;
  u ← tres; v ← tfr;
  fL ← u; fF ← pF; fbeta ← beta; fhalf ← half; ffr ← v; fidx ← xx;
  ⟪(FactFindW.program C).rename (Fin.castAdd 48)⟫;
  u ← fidx ]

/-- The instruction bound of `work` (degree `n`, factors of length at most `l`, `k` factors). -/
def workTime (C : MembershipCode O) (n l k : ℕ) : ℕ :=
  TableW.time n l + FactFindW.time C n l l k + 20

theorem tableTime_mono {n l l' : ℕ} (h : l ≤ l') : TableW.time n l ≤ TableW.time n l' := by
  unfold TableW.time; have := Nat.mul_le_mul_right (TableW.stepTime n + 6) h; omega

theorem tableAlloc_mono {n l l' : ℕ} (h : l ≤ l') : TableW.alloc n l ≤ TableW.alloc n l' := by
  unfold TableW.alloc; have := Nat.mul_le_mul_right (5 * (n + 1)) h; omega

set_option maxHeartbeats 8000000 in
/-- **The work case** of a point `x < |fs|`. -/
theorem work_exec (C : MembershipCode O) {w : ℕ} (hw : 2 ≤ w) (y : Data (C.r + 16 + 16 + 48))
    {n F l x : ℕ} {c : Equiv.Perm (Fin n)} {fs : List (List (Equiv.Perm (Fin n)))}
    (hF0 : y.regs F0 = F) (hxx : y.regs xx = x) (hx : x < fs.length) (hone : y.regs one = 1)
    (hzero : y.regs zero = 0) (hbeta : y.regs beta = radix w) (hhalf : y.regs half = w / 2)
    (hsg : PermListAt w y.mem (y.regs sg) [c] F)
    (hF : PermListListAt w y.mem (y.regs pF) fs F)
    (hl : ∀ k (hk : k < fs.length), fs[k].length ≤ l)
    (hfit : Fits w (F + TableW.alloc n l + citedPolyBound C.c (n + l))) :
    ∃ z, ExecWithin w (work C) y z (workTime C n l fs.length) ∧ z.regs u = factIdx O fs c x ∧
      (∀ a < F, z.mem a = y.mem a) ∧
      ∀ i (hi : C.r + 32 + i < C.r + 16 + 16 + 48), i < 14 →
        z.regs ⟨C.r + 32 + i, hi⟩ = y.regs ⟨C.r + 32 + i, hi⟩ := by
  obtain ⟨PF, hPF⟩ : ∃ p, y.regs pF = p := ⟨_, rfl⟩
  rw [hPF] at hF
  have hFf := hF.1
  have hFx := hF.2.2 x hx
  have hlx := hl x hx
  have fp1 : Fits w (PF + 1) := hfit.of_le (by omega)
  have fpx : Fits w (PF + 1 + x) := hfit.of_le (by omega)
  have hTm := tableTime_mono (n := n) (show 1 * fs[x].length ≤ l by omega)
  have hAm := tableAlloc_mono (n := n) (show 1 * fs[x].length ≤ l by omega)
  unfold work workTime
  wram_exec [hPF, hone, hxx, hzero, hF0]
  refine WP.name fun y₁ hy₁ => ?_
  have own₁ : ∀ i (hi : C.r + 32 + i < C.r + 16 + 16 + 48), i < 14 →
      y₁.regs ⟨C.r + 32 + i, hi⟩ = y.regs ⟨C.r + 32 + i, hi⟩ := by
    intro i hi h₁
    subst hy₁
    have n₁ : (⟨C.r + 32 + i, hi⟩ : Fin (C.r + 16 + 16 + 48)) ≠ u := fun h => by
      have := congrArg Fin.val h; simp at this; omega
    have n₂ := tb_ne_mine C TableW.pX hi (by omega)
    have n₃ := tb_ne_mine C TableW.pL hi (by omega)
    have n₄ := tb_ne_mine C TableW.md hi (by omega)
    have n₅ := tb_ne_mine C TableW.frontier hi (by omega)
    wram_simp
  have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
  obtain ⟨y₂, hy₂, hres₂, hL₂, hfr₂, hmem₂, -, -, -, hframe₂⟩ :=
    TableW.exec_rename (tb C) (tb_injective C) y₁ (n := n) (f := F) (M := 0) (X := [c])
      (L := fs[x])
      (by show y₁.regs tfr = F; subst hy₁; wram_simp [hF0])
      (by show PermListAt w y₁.mem (y₁.regs tX) [c] F
          rw [em₁]; subst hy₁; wram_simp; exact hsg)
      (by show PermListAt w y₁.mem (y₁.regs tL) fs[x] F
          rw [em₁]
          have e : y₁.regs tL = y.mem (PF + 1 + x) := by subst hy₁; wram_simp
          rw [e]; exact hFx)
      (by show y₁.regs tmd = 0; subst hy₁; wram_simp [hzero])
      (hfit.of_le (by rw [List.length_singleton]; omega))
  refine WP.of_execWithin hy₂ ?_
  obtain ⟨F₁, hF₁⟩ : ∃ q, y₂.regs tfr = q := ⟨_, rfl⟩
  have hres₂' : y₂.regs tres = F := hres₂
  have hL₂' : PermListAt w y₂.mem F (tableF 0 [c] fs[x]) F₁ := by rw [← hF₁]; exact hL₂
  have hfr₂' : F₁ ≤ F + TableW.alloc n ([c].length * fs[x].length) := by rw [← hF₁]; exact hfr₂
  rw [List.length_singleton] at hfr₂'
  have hFF₁ : F ≤ F₁ := by have := hL₂'.1; omega
  have own₂ : ∀ i (hi : C.r + 32 + i < C.r + 16 + 16 + 48), i < 14 →
      y₂.regs ⟨C.r + 32 + i, hi⟩ = y.regs ⟨C.r + 32 + i, hi⟩ :=
    fun i hi h => (hframe₂ _ fun k => tb_ne_mine C k hi (by omega)).trans (own₁ i hi h)
  have m₂ : ∀ a < F, y₂.mem a = y.mem a := fun a ha => by rw [hmem₂ a ha, em₁]
  have pF₂ : y₂.regs pF = PF := (own₂ 1 _ (by omega)).trans hPF
  have beta₂ : y₂.regs beta = radix w := (own₂ 3 _ (by omega)).trans hbeta
  have half₂ : y₂.regs half = w / 2 := (own₂ 4 _ (by omega)).trans hhalf
  have xx₂ : y₂.regs xx = x := (own₂ 7 _ (by omega)).trans hxx
  wram_exec [hres₂', hF₁, pF₂, beta₂, half₂, xx₂]
  refine WP.name fun y₃ hy₃ => ?_
  have own₃ : ∀ i (hi : C.r + 32 + i < C.r + 16 + 16 + 48), i < 14 →
      y₃.regs ⟨C.r + 32 + i, hi⟩ = y.regs ⟨C.r + 32 + i, hi⟩ := by
    intro i hi h₁
    rw [← own₂ i hi h₁]
    subst hy₃
    have n₁ : (⟨C.r + 32 + i, hi⟩ : Fin (C.r + 16 + 16 + 48)) ≠ u := fun h => by
      have := congrArg Fin.val h; simp at this; omega
    have n₂ : (⟨C.r + 32 + i, hi⟩ : Fin (C.r + 16 + 16 + 48)) ≠ v := fun h => by
      have := congrArg Fin.val h; simp at this; omega
    have n₃ := castAdd_ne_mine C (FactFindW.pL (C := C)) hi
    have n₄ := castAdd_ne_mine C (FactFindW.pF (C := C)) hi
    have n₅ := castAdd_ne_mine C (FactFindW.beta (C := C)) hi
    have n₆ := castAdd_ne_mine C (FactFindW.half (C := C)) hi
    have n₇ := castAdd_ne_mine C (FactFindW.frontier (C := C)) hi
    have n₈ := castAdd_ne_mine C (FactFindW.idx (C := C)) hi
    wram_simp
  have em₃ : y₃.mem = y₂.mem := by subst hy₃; rfl
  have m₃ : ∀ a < F₁, y₃.mem a = y₂.mem a := fun a _ => by rw [em₃]
  have hlenLc : (tableF 0 [c] fs[x]).length = fs[x].length := by
    rw [radQ_tableF_singleton, List.length_map]
  obtain ⟨y₄, hy₄, hidx₄, hmem₄, hframe₄⟩ :=
    FactFindW.exec_rename C (Fin.castAdd 48) (Fin.castAdd_injective _ _) hw y₃ (N := n) (f := F₁)
      (l := l) (x₀ := x) (Lc := tableF 0 [c] fs[x]) (fs := fs)
      (by show y₃.regs ffr = F₁; subst hy₃; wram_simp [hF₁])
      (by show y₃.regs fbeta = radix w; subst hy₃; wram_simp [beta₂])
      (by show y₃.regs fhalf = w / 2; subst hy₃; wram_simp [half₂])
      (by show y₃.regs fidx = x; subst hy₃; wram_simp [xx₂])
      (by show PermListAt w y₃.mem (y₃.regs fL) _ F₁
          have e : y₃.regs fL = F := by subst hy₃; wram_simp [hres₂']
          rw [e, em₃]; exact hL₂')
      (by show PermListListAt w y₃.mem (y₃.regs fF) fs F₁
          have e : y₃.regs fF = PF := by subst hy₃; wram_simp [pF₂]
          rw [e, em₃]
          have h' := hF.mono_mem (m' := y₂.mem) fun a ha => m₂ a ha
          exact ⟨by have := h'.1; omega, h'.2.1, fun k hk => (h'.2.2 k hk).mono hFF₁⟩)
      hl (hfit.of_le (by omega))
  refine WP.of_execWithin hy₄ ?_
  have hidx₄' : y₄.regs fidx = factIdx O fs c x := by
    rw [factIdx_eq_find, List.getD_eq_getElem _ _ hx]; exact hidx₄
  have own₄ : ∀ i (hi : C.r + 32 + i < C.r + 16 + 16 + 48), i < 14 →
      y₄.regs ⟨C.r + 32 + i, hi⟩ = y.regs ⟨C.r + 32 + i, hi⟩ :=
    fun i hi h => (hframe₄ _ fun k => castAdd_ne_mine C k hi).trans (own₃ i hi h)
  have hTt : FactFindW.time C n (tableF 0 [c] fs[x]).length l fs.length ≤
      FactFindW.time C n l l fs.length := by
    rw [hlenLc]; exact FactFindW.time_mono C le_rfl hlx le_rfl le_rfl
  wram_exec [hidx₄']
  refine ⟨by rw [List.length_singleton] at hy₂ ⊢; omega, by wram_simp, fun a ha => ?_,
    fun i hi h => ?_⟩
  · wram_simp
    rw [hmem₄ a (by omega), m₃ a (by omega), m₂ a ha]
  · have n₁ : (⟨C.r + 32 + i, hi⟩ : Fin (C.r + 16 + 16 + 48)) ≠ u := fun e => by
      have := congrArg Fin.val e; simp at this; omega
    wram_simp
    exact own₄ i hi h

/-- One point: the default cell `x`, then the work case if `x < |fs| ≤ n`. -/
def body (C : MembershipCode O) : Code .standard (C.r + 16 + 16 + 48) := ram[
  t ← res + one; t ← t + xx; *t ← xx;
  if xx < lf then [
    if nn < lf then [ u ← u ] else [ ⟪work C⟫; *t ← u ] ]
  else [ u ← u ];
  xx ← xx + one ]

/-- **The table of `factFun`**: header, record of `[c]`, then all points. -/
def program (C : MembershipCode O) : Code .standard (C.r + 16 + 16 + 48) := ram[
  one ← #1; zero ← #0; res ← frontier; *res ← nn; sg ← res + one; sg ← sg + nn;
  *sg ← one; t ← sg + one; *t ← pc; F0 ← t + one; lf ← *pF; xx ← #0;
  ⟪.loop (.lt xx nn) (body C)⟫; frontier ← F0 ]

/-- The instruction bound of one point. -/
def bodyTime (C : MembershipCode O) (n l : ℕ) : ℕ := workTime C n l n + 16

/-- The instruction bound (degree `n`, factors of length at most `l`). -/
def time (C : MembershipCode O) (n l : ℕ) : ℕ := n * (bodyTime C n l + 2) + 20

/-- The scratch used above the final frontier. -/
def scratch (C : MembershipCode O) (n l : ℕ) : ℕ := TableW.alloc n l + citedPolyBound C.c (n + l)

/-- The loop invariant after `j` points. -/
def Inv (C : MembershipCode O) (w : ℕ) (x : Data (C.r + 16 + 16 + 48)) {n : ℕ}
    (c : Equiv.Perm (Fin n)) (fs : List (List (Equiv.Perm (Fin n)))) (f j : ℕ)
    (y : Data (C.r + 16 + 16 + 48)) : Prop :=
  y.regs pc = x.regs pc ∧ y.regs pF = x.regs pF ∧ y.regs nn = n ∧ y.regs beta = radix w ∧
    y.regs half = w / 2 ∧ y.regs res = f ∧ y.regs lf = fs.length ∧ y.regs sg = f + 1 + n ∧
    y.regs F0 = f + 1 + n + 2 ∧ y.regs one = 1 ∧ y.regs zero = 0 ∧
    (∀ a < f, y.mem a = x.mem a) ∧ y.mem f = n ∧ y.mem (f + 1 + n) = 1 ∧
    y.mem (f + 1 + n + 1) = x.regs pc ∧ ∀ k < j, y.mem (f + 1 + k) = factCell O fs c k

/-- The invariant for the next point, from the registers and the memory after one point. -/
theorem inv_succ {w : ℕ} {x y z : Data (C.r + 16 + 16 + 48)} {n : ℕ} {c : Equiv.Perm (Fin n)}
    {fs : List (List (Equiv.Perm (Fin n)))} {f j : ℕ} (hy : Inv C w x c fs f j y) (hj : j < n)
    (hreg : ∀ i (hi : C.r + 32 + i < C.r + 16 + 16 + 48), i < 13 → i ≠ 5 → i ≠ 7 →
      z.regs ⟨C.r + 32 + i, hi⟩ = y.regs ⟨C.r + 32 + i, hi⟩)
    (hmem : ∀ a < f + 1 + n + 2, a ≠ f + 1 + j → z.mem a = y.mem a)
    (hcell : z.mem (f + 1 + j) = factCell O fs c j) : Inv C w x c fs f (j + 1) z := by
  obtain ⟨h0, h1, h2, h3, h4, h6, h8, h9, h10, h11, h12, hm, hf, hs1, hs2, hcells⟩ := hy
  refine ⟨(hreg 0 _ (by omega) (by omega) (by omega)).trans h0,
    (hreg 1 _ (by omega) (by omega) (by omega)).trans h1,
    (hreg 2 _ (by omega) (by omega) (by omega)).trans h2,
    (hreg 3 _ (by omega) (by omega) (by omega)).trans h3,
    (hreg 4 _ (by omega) (by omega) (by omega)).trans h4,
    (hreg 6 _ (by omega) (by omega) (by omega)).trans h6,
    (hreg 8 _ (by omega) (by omega) (by omega)).trans h8,
    (hreg 9 _ (by omega) (by omega) (by omega)).trans h9,
    (hreg 10 _ (by omega) (by omega) (by omega)).trans h10,
    (hreg 11 _ (by omega) (by omega) (by omega)).trans h11,
    (hreg 12 _ (by omega) (by omega) (by omega)).trans h12,
    fun a ha => (hmem a (by omega) (by omega)).trans (hm a ha),
    (hmem f (by omega) (by omega)).trans hf, (hmem _ (by omega) (by omega)).trans hs1,
    (hmem _ (by omega) (by omega)).trans hs2, fun k hk => ?_⟩
  rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
  · exact (hmem _ (by omega) (by omega)).trans (hcells k hk)
  · exact hcell

set_option maxHeartbeats 8000000 in
/-- **One point** of the table. -/
theorem body_step (C : MembershipCode O) {w : ℕ} (hw : 2 ≤ w) {x : Data (C.r + 16 + 16 + 48)}
    {n f l : ℕ} {c : Equiv.Perm (Fin n)} {fs : List (List (Equiv.Perm (Fin n)))}
    (hc : PermAt w x.mem (x.regs pc) c f) (hF : PermListListAt w x.mem (x.regs pF) fs f)
    (hl : ∀ k (hk : k < fs.length), fs[k].length ≤ l)
    (hfit : Fits w (f + 1 + n + 2 + scratch C n l)) (y : Data (C.r + 16 + 16 + 48))
    (hy : Inv C w x c fs f (y.regs xx) y) (hlt : y.regs xx < n) :
    ∃ z, ExecWithin w (body C) y z (bodyTime C n l) ∧ Inv C w x c fs f (y.regs xx + 1) z ∧
      z.regs xx = y.regs xx + 1 := by
  obtain ⟨j, hj⟩ : ∃ j, y.regs xx = j := ⟨_, rfl⟩
  rw [hj] at hy hlt ⊢
  have hy' := hy
  obtain ⟨h0, h1, h2, h3, h4, h6, h8, h9, h10, h11, h12, hm, hfn, hs1, hs2, hcells⟩ := hy'
  have fj : Fits w (f + 1 + j) := hfit.of_le (by omega)
  have fj1 : Fits w (j + 1) := hfit.of_le (by omega)
  have f1 : Fits w (f + 1) := hfit.of_le (by omega)
  unfold scratch at hfit
  by_cases hcase : j < fs.length ∧ fs.length ≤ n
  · have hnlt : ¬ n < fs.length := by omega
    unfold body
    wram_exec [h6, h11, hj, h8, h2, hcase.1, hnlt]
    refine WP.name fun y₁ hy₁ => ?_
    have ownr₁ : ∀ i (hi : C.r + 32 + i < C.r + 16 + 16 + 48), i ≠ 13 →
        y₁.regs ⟨C.r + 32 + i, hi⟩ = y.regs ⟨C.r + 32 + i, hi⟩ := by
      intro i hi h
      have n₁ : (⟨C.r + 32 + i, hi⟩ : Fin (C.r + 16 + 16 + 48)) ≠ t := fun e => by
        have := congrArg Fin.val e; simp at this; omega
      subst hy₁; wram_simp
    have t₁ : y₁.regs t = f + 1 + j := by subst hy₁; wram_simp [h6, h11, hj]
    have mem₁ : ∀ a, a ≠ f + 1 + j → y₁.mem a = y.mem a := fun a ha => by
      subst hy₁; wram_simp [h6, h11, hj]
    have cell₁ : y₁.mem (f + 1 + j) = j := by subst hy₁; wram_simp [h6, h11, hj]
    have mlo : ∀ a < f, y₁.mem a = x.mem a := fun a ha =>
      (mem₁ a (by omega)).trans (hm a ha)
    have hsg : PermListAt w y₁.mem (y₁.regs sg) [c] (f + 1 + n + 2) := by
      rw [ownr₁ 9 _ (by omega), h9]
      refine ⟨by simp, by rw [mem₁ _ (by omega), hs1]; rfl, fun k hk => ?_⟩
      have hk0 : k = 0 := by simp at hk; omega
      subst hk0
      rw [show f + 1 + n + 1 + 0 = f + 1 + n + 1 by omega, mem₁ _ (by omega), hs2]
      exact (hc.mono_mem mlo).mono (by omega)
    have hF₁ : PermListListAt w y₁.mem (y₁.regs pF) fs (f + 1 + n + 2) := by
      rw [ownr₁ 1 _ (by omega), h1]
      have h' := hF.mono_mem (m' := y₁.mem) mlo
      exact ⟨by have := h'.1; omega, h'.2.1, fun k hk => (h'.2.2 k hk).mono (by omega)⟩
    obtain ⟨y₂, hy₂, hu₂, hmem₂, hreg₂⟩ :=
      work_exec (O := O) C hw y₁ (n := n) (F := f + 1 + n + 2) (l := l) (x := j) (c := c)
        (fs := fs) (by rw [ownr₁ 10 _ (by omega), h10]) (by rw [ownr₁ 7 _ (by omega), hj])
        hcase.1 (by rw [ownr₁ 11 _ (by omega), h11]) (by rw [ownr₁ 12 _ (by omega), h12])
        (by rw [ownr₁ 3 _ (by omega), h3]) (by rw [ownr₁ 4 _ (by omega), h4]) hsg hF₁ hl
        (hfit.of_le (by omega))
    refine WP.of_execWithin hy₂ ?_
    have t₂ : y₂.regs t = f + 1 + j := (hreg₂ 13 _ (by omega)).trans t₁
    have xx₂ : y₂.regs xx = j := (hreg₂ 7 _ (by omega)).trans ((ownr₁ 7 _ (by omega)).trans hj)
    have one₂ : y₂.regs one = 1 :=
      (hreg₂ 11 _ (by omega)).trans ((ownr₁ 11 _ (by omega)).trans h11)
    have hWm : workTime C n l fs.length ≤ workTime C n l n := by
      unfold workTime
      have := FactFindW.time_mono C (le_refl n) (le_refl l) (le_refl l) hcase.2
      omega
    wram_exec [hu₂, t₂, xx₂, one₂]
    refine ⟨by unfold bodyTime; omega, inv_succ hy hlt (fun i hi h13 h5 h7 => ?_)
      (fun a ha hne => ?_) ?_, by wram_simp [xx₂]⟩
    · have n₁ : (⟨C.r + 32 + i, hi⟩ : Fin (C.r + 16 + 16 + 48)) ≠ xx := fun e => by
        have := congrArg Fin.val e; simp at this; omega
      wram_simp
      rw [hreg₂ i hi (by omega), ownr₁ i hi (by omega)]
    · wram_simp
      rw [hmem₂ a ha, mem₁ a hne]
    · wram_simp
      unfold factCell
      rw [ite_eq_left hcase]
  · by_cases hlt1 : j < fs.length
    · have hnlt : n < fs.length := by omega
      unfold body
      wram_exec [h6, h11, hj, h8, h2, hlt1, hnlt]
      refine ⟨by unfold bodyTime; omega, inv_succ hy hlt (fun i hi h13 h5 h7 => ?_)
        (fun a ha hne => ?_) ?_, by wram_simp⟩
      · have n₁ : (⟨C.r + 32 + i, hi⟩ : Fin (C.r + 16 + 16 + 48)) ≠ xx := fun e => by
          have := congrArg Fin.val e; simp at this; omega
        have n₂ : (⟨C.r + 32 + i, hi⟩ : Fin (C.r + 16 + 16 + 48)) ≠ t := fun e => by
          have := congrArg Fin.val e; simp at this; omega
        have n₃ : (⟨C.r + 32 + i, hi⟩ : Fin (C.r + 16 + 16 + 48)) ≠ u := fun e => by
          have := congrArg Fin.val e; simp at this; omega
        wram_simp
      · wram_simp
      · wram_simp
        unfold factCell
        rw [ite_eq_right hcase]
    · unfold body
      wram_exec [h6, h11, hj, h8, h2, hlt1]
      refine ⟨by unfold bodyTime; omega, inv_succ hy hlt (fun i hi h13 h5 h7 => ?_)
        (fun a ha hne => ?_) ?_, by wram_simp⟩
      · have n₁ : (⟨C.r + 32 + i, hi⟩ : Fin (C.r + 16 + 16 + 48)) ≠ xx := fun e => by
          have := congrArg Fin.val e; simp at this; omega
        have n₂ : (⟨C.r + 32 + i, hi⟩ : Fin (C.r + 16 + 16 + 48)) ≠ t := fun e => by
          have := congrArg Fin.val e; simp at this; omega
        have n₃ : (⟨C.r + 32 + i, hi⟩ : Fin (C.r + 16 + 16 + 48)) ≠ u := fun e => by
          have := congrArg Fin.val e; simp at this; omega
        wram_simp
      · wram_simp
      · wram_simp
        unfold factCell
        rw [ite_eq_right hcase]

set_option maxHeartbeats 8000000 in
/-- **The table of `factFun`.** With `c` (`PermAt`, degree `n` in `nn`) at `pc` and the factors `fs`
(`PermListListAt`, each of length at most `l`) at `pF` below the frontier `f`, `radix w` and `w / 2`
in `beta`, `half`, and `f + n + 3` plus the scratch fitting a word, the program writes the table of
`factFun O n fs c` (`FunAt`) at `res = f`, within `time C n l` instructions; the final frontier is
`f + 1 + n + 2`. Memory below `f` and the inputs are unchanged. -/
theorem exec (C : MembershipCode O) {w : ℕ} (hw : 2 ≤ w) (x : Data (C.r + 16 + 16 + 48))
    {n f l : ℕ} {c : Equiv.Perm (Fin n)} {fs : List (List (Equiv.Perm (Fin n)))}
    (hf : x.regs frontier = f) (hnn : x.regs nn = n) (hbeta : x.regs beta = radix w)
    (hhalf : x.regs half = w / 2) (hc : PermAt w x.mem (x.regs pc) c f)
    (hF : PermListListAt w x.mem (x.regs pF) fs f)
    (hl : ∀ k (hk : k < fs.length), fs[k].length ≤ l)
    (hfit : Fits w (f + 1 + n + 2 + scratch C n l)) :
    ∃ y, ExecWithin w (program C) x y (time C n l) ∧ y.regs res = f ∧
      (f + 1 + n ≤ y.regs frontier ∧ y.mem f = n ∧
        ∀ i : Fin n, y.mem (f + 1 + i) = (factFun O n fs c i : ℕ)) ∧
      y.regs frontier = f + 1 + n + 2 ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs pc = x.regs pc ∧ y.regs pF = x.regs pF ∧
      y.regs nn = n ∧ y.regs beta = radix w ∧ y.regs half = w / 2 := by
  have hFf := hF.1
  have hFl := hF.2.1
  have hcf := hc.1
  have f0 : Fits w 1 := hfit.of_le (by omega)
  have f1 : Fits w (f + 1) := hfit.of_le (by omega)
  have f2 : Fits w (f + 1 + n) := hfit.of_le (by omega)
  have f3 : Fits w (f + 1 + n + 1) := hfit.of_le (by omega)
  have f4 : Fits w (f + 1 + n + 1 + 1) := hfit.of_le (by omega)
  unfold program time
  wram_exec [hf, hnn, hFl]
  refine WP.name fun x₁ hx₁ => ?_
  have hxx₁ : x₁.regs xx = 0 := by subst hx₁; wram_simp
  have h0 : Inv C w x c fs f (x₁.regs xx) x₁ := by
    rw [hxx₁]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun a ha => ?_, ?_, ?_, ?_,
      fun k hk => absurd hk (Nat.not_lt_zero k)⟩
    all_goals subst hx₁; wram_simp [hf, hnn, hFl, hbeta, hhalf]
  obtain ⟨z, hz, hI, -⟩ := ExecWithin.loop_count (index := xx) (limit := nn) (body := body C)
    (N := n) (T := bodyTime C n l) (fun j y => Inv C w x c fs f j y)
    (fun y hy => hy.2.2.1) (fun y hy hlt => body_step C hw hc hF hl hfit y hy hlt)
    (by omega) h0
  refine WP.of_execWithin hz ?_
  obtain ⟨h0, h1, h2, h3, h4, h6, -, -, h10, -, -, hm, hfn, -, -, hcells⟩ := hI
  wram_exec [h10]
  refine ⟨by rw [hxx₁, Nat.sub_zero]; omega, by wram_simp [h6], ⟨by wram_simp; omega,
    by wram_simp [hfn], fun i => ?_⟩, by wram_simp, fun a ha => by wram_simp; exact hm a ha,
    by wram_simp [h0], by wram_simp [h1], by wram_simp [h2], by wram_simp [h3],
    by wram_simp [h4]⟩
  wram_simp
  rw [hcells i i.2, val_factFun]

/-- `time` is monotone. -/
theorem time_mono (C : MembershipCode O) {n l l' : ℕ} (h : l ≤ l') : time C n l ≤ time C n l' := by
  have h1 := tableTime_mono (n := n) h
  have h2 := FactFindW.time_mono C (le_refl n) h h (le_refl n)
  unfold time bodyTime workTime
  gcongr

/-- `scratch` is monotone. -/
theorem scratch_mono (C : MembershipCode O) {n l l' : ℕ} (h : l ≤ l') :
    scratch C n l ≤ scratch C n l' := by
  have h1 := tableAlloc_mono (n := n) h
  have h2 := membership_citedPolyBound_le C.c (show n + l ≤ n + l' by omega)
  unfold scratch
  omega

end FactFunW

end ShortestVectorLIP.WordRAM.KL90W
