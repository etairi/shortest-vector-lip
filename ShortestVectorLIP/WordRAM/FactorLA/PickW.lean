import ShortestVectorLIP.WordRAM.Factoring.IntPolyW2

/-!
# Picking a shifted entry of an integer list on the word RAM

The integer matrices of the factoring algorithm (3.5) of Lenstra–Lenstra–Lovász [LLL82, §3] that
are eliminated by Bareiss's method are built from shifted copies of coefficient lists: the
Sylvester matrix of the resultant `R(f, f′)` (`Factoring.sylTable`) and the gcd matrix
(`Factoring.gcdTable`). Each of their entries is `l_{i − c}` for some list `l`, offset `c` and
index `i` in a window `c ≤ i ≤ c + d`, and `0` outside it (`PickW.pick`). This file computes the
pointer to such an entry on the word RAM, for use by the table builders `SylTableW` and
`GcdTableW`. No numbered statement of the paper is proved here.

`PickW.program` (10 registers, no memory written): for an integer view `l` (`IntView`) at `pl`
with its length in `len`, the offset `c`, the window width `d` and the index `i` in `off`, `lim`
and `idx`, and a pointer to the integer `0` in `zp`, it leaves in `val` the pointer to `l_{i − c}`
if `c ≤ i ≤ c + d` and `i − c < |l|`, and the pointer to `0` otherwise, within `12`
instructions. No new integer is written: the entries of the result are shared.

## References

* [LLL82] A. K. Lenstra, H. W. Lenstra, Jr., L. Lovász, *Factoring polynomials with rational
  coefficients*, Math. Ann. 261 (1982), 515–534.
-/

namespace ShortestVectorLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword

namespace PickW

/-- The entry picked: `l_{i − c}` if `c ≤ i ≤ c + d`, and `0` otherwise. -/
def pick (l : List ℤ) (c d i : ℕ) : ℤ := if c ≤ i ∧ i ≤ c + d then l.getD (i - c) 0 else 0

/-- Input: the integer view `l` (preserved). -/
abbrev pl : Fin 10 := 0
/-- Input: the length of `l` (preserved). -/
abbrev len : Fin 10 := 1
/-- Input: the offset `c` (preserved). -/
abbrev off : Fin 10 := 2
/-- Input: the window width `d` (preserved). -/
abbrev lim : Fin 10 := 3
/-- Input: the index `i` (preserved). -/
abbrev idx : Fin 10 := 4
/-- Input: a pointer to the integer `0` (preserved). -/
abbrev zp : Fin 10 := 5
/-- Output: the pointer to the entry picked. -/
abbrev val : Fin 10 := 6
/-- Scratch: `i − c`. -/
abbrev t : Fin 10 := 7
/-- Address scratch. -/
abbrev addr : Fin 10 := 8
/-- Constant one. -/
abbrev one : Fin 10 := 9

/-- **Pick an entry**: the pointer to `l_{i − c}` inside the window, to `0` outside it. -/
def program : Code .standard 10 := ram[
  one ← #1;
  if idx < off then [ val ← zp ] else [
    t ← idx - off;
    if lim < t then [ val ← zp ] else [
      if t < len then [ addr ← pl + t; addr ← addr + one; val ← *addr ] else [ val ← zp ] ] ] ]

/-- **Picking an entry.** For an integer view `l` at `pl` with its length in `len`, and a pointer
to the integer `0` in `zp`, all below `F`, the program leaves in `val` a pointer to the integer
`pick l c d i` (below `F`) for `c`, `d`, `i` in `off`, `lim`, `idx`, within `12` instructions. Memory
is unchanged, and so are the registers other than `val`, `t`, `addr` and `one`. -/
theorem exec {w : ℕ} (x : Data 10) {l : List ℤ} {F : ℕ}
    (hl : IntView w x.mem (x.regs pl) l F) (hlen : x.regs len = l.length)
    (hz : IntAt w x.mem (x.regs zp) 0 F) (hfit : Fits w F) (h1 : Fits w 1)
    (hfi : Fits w (x.regs idx)) :
    ∃ y, ExecWithin w program x y 12 ∧
      IntAt w y.mem (y.regs val) (pick l (x.regs off) (x.regs lim) (x.regs idx)) F ∧
      y.mem = x.mem ∧ y.regs one = 1 ∧
      ∀ q : Fin 10, q ≠ val → q ≠ t → q ≠ addr → q ≠ one → y.regs q = x.regs q := by
  obtain ⟨P, hP⟩ : ∃ P, x.regs pl = P := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, x.regs off = c := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, x.regs lim = d := ⟨_, rfl⟩
  obtain ⟨i, hi⟩ : ∃ i, x.regs idx = i := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z, x.regs zp = Z := ⟨_, rfl⟩
  rw [hP] at hl
  rw [hZ] at hz
  rw [hi] at hfi
  have hPF := hl.1
  have hfi' : Fits w (i - c) := hfi.of_le (Nat.sub_le _ _)
  unfold program
  by_cases h₁ : i < c
  · wram_exec [hi, hc, hZ]
    refine ⟨?_, rfl, by wram_simp, fun q b₁ b₂ b₃ b₄ => by wram_simp⟩
    wram_simp
    rw [hi, hc, hd, pick, ite_eq_right (by omega)]
    exact hz
  by_cases h₂ : d < i - c
  · wram_exec [hi, hc, hd, hZ]
    refine ⟨?_, rfl, by wram_simp, fun q b₁ b₂ b₃ b₄ => by wram_simp⟩
    wram_simp
    rw [hi, hc, hd, pick, ite_eq_right (by omega)]
    exact hz
  by_cases h₃ : i - c < l.length
  · have hfa : Fits w (P + (i - c)) := hfit.of_le (by omega)
    have hfa' : Fits w (P + (i - c) + 1) := hfit.of_le (by omega)
    wram_exec [hi, hc, hd, hP, hlen]
    refine ⟨?_, rfl, by wram_simp, fun q b₁ b₂ b₃ b₄ => by wram_simp⟩
    wram_simp
    rw [hi, hc, hd, pick, ite_eq_left (by omega), show P + (i - c) + 1 = P + 1 + (i - c) by omega]
    exact hl.2 _ h₃
  · wram_exec [hi, hc, hd, hP, hlen, hZ]
    refine ⟨?_, rfl, by wram_simp, fun q b₁ b₂ b₃ b₄ => by wram_simp⟩
    wram_simp
    rw [hi, hc, hd, pick]
    split_ifs
    · rw [List.getD_eq_default _ _ (by omega)]
      exact hz
    · exact hz

/-- `PickW.exec` on renamed registers. -/
theorem exec_rename {r w : ℕ} (g : Fin 10 → Fin r) (hg : g.Injective) (x : Data r) {l : List ℤ}
    {F : ℕ} (hl : IntView w x.mem (x.regs (g pl)) l F) (hlen : x.regs (g len) = l.length)
    (hz : IntAt w x.mem (x.regs (g zp)) 0 F) (hfit : Fits w F) (h1 : Fits w 1)
    (hfi : Fits w (x.regs (g idx))) :
    ∃ y, ExecWithin w (program.rename g) x y 12 ∧
      IntAt w y.mem (y.regs (g val))
        (pick l (x.regs (g off)) (x.regs (g lim)) (x.regs (g idx))) F ∧
      y.mem = x.mem ∧ y.regs (g one) = 1 ∧
      (∀ q : Fin 10, q ≠ val → q ≠ t → q ≠ addr → q ≠ one → y.regs (g q) = x.regs (g q)) ∧
      ∀ j, (∀ i, g i ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec (x.comap g) hl hlen hz hfit h1 hfi)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, hframe⟩

end PickW

end ShortestVectorLIP.WordRAM
