import ShortestVectorLIP.WordRAM.SW19.ToolBasic

/-!
# [SW19] on the word RAM: the smallest coset containing given ones, `merge` (M9, W1)

`Algorithm.SW19.merge O l` (`Algorithm/SW19/Toolkit.lean`, [SW19, Prelim. 4]): `(1, [])` for the
empty list, and `(c.1, prune O (mergeGens (c :: rest)))` for `l = c :: rest`, with
`mergeGens (c :: rest) = c.2 ++ rest.flatMap (fun d => d.2 ++ [c.1⁻¹ * d.1])`. This file refines it
on the word RAM. It proves no numbered statement of [SW19] or of the paper.

* `MergeNilW` (20 registers; `PermOne` in the bank `8 + j`): the coset node of `(1, [])` for the
  degree `N` given in a register.
* `MergeConsW` (`34 + (9 + (C.r + 16))` registers; `PermInv`, `PermMul`, `PermListAppendW` in the
  bank `22 + j`, `PruneNodeW` in the bank `34 + j`): `c.1⁻¹` (`PermInv`), then for each `d` of
  `rest` the product `c.1⁻¹ d.1` (`PermMul`) and the list `acc ++ d.2 ++ [c.1⁻¹ d.1]` (two calls of
  `PermListAppendW`, the second with a fresh one-entry list); then `PruneNodeW` with the
  representative `c.1`. Every list is a fresh copy, so the cells used are quadratic in the number
  of generators (`iterAlloc N T = N + 2 T + 6` per entry, `T` bounding `|mergeGens l|`).
* `MergeW` (`8 + (34 + (9 + (C.r + 16)))` registers): dispatch on the length of `l`.
-/

namespace ShortestVectorLIP.WordRAM.SW19W

open Cslib.WordRAM Cslib.WordRAM.Multiword
open Algorithm Algorithm.SW19

/-! ### `MergeNilW` -/

namespace MergeNilW

/-- Input: the degree `N` (preserved). -/
abbrev nn : Fin 20 := 0
/-- The frontier. -/
abbrev frontier : Fin 20 := 1
/-- Output: the address of the coset node. -/
abbrev res : Fin 20 := 2
/-- The address of the identity. -/
abbrev e : Fin 20 := 3
/-- The address of the empty list. -/
abbrev el : Fin 20 := 4
/-- Scratch. -/
abbrev t : Fin 20 := 5
/-- Constant one. -/
abbrev one : Fin 20 := 6
/-- Constant zero. -/
abbrev zero : Fin 20 := 7

/-- The bank of `PermOne`: register `j` is register `8 + j`. -/
def obank (j : Fin 12) : Fin 20 := ⟨8 + j.val, by have := j.2; omega⟩

/-- Bank register `PermOne.n`. -/
abbrev oN : Fin 20 := obank PermOne.n
/-- Bank register `PermOne.frontier`. -/
abbrev oFr : Fin 20 := obank PermOne.frontier
/-- Bank register `PermOne.res`. -/
abbrev oRes : Fin 20 := obank PermOne.res

/-- `PermOne` in its bank. -/
def oneCode : Code .standard 20 := PermOne.program.rename obank

theorem obank_injective : obank.Injective := by
  intro a b h
  have := congrArg Fin.val h
  simp only [obank] at this
  exact Fin.ext (by omega)

theorem obank_ne (j : Fin 12) (i : Fin 20) (hi : i.val < 8) : obank j ≠ i := by
  intro h
  have := congrArg Fin.val h
  simp only [obank] at this
  omega

/-- **`merge O [] = (1, [])`**: the identity (`PermOne`), the empty list, the coset node. -/
def program : Code .standard 20 := ram[
  one ← #1; zero ← #0; oN ← nn; oFr ← frontier; ⟪oneCode⟫; e ← oRes; frontier ← oFr;
  el ← frontier; *el ← zero; res ← el + one; *res ← one; t ← res + one; *t ← e; t ← t + one;
  *t ← el; t ← t + one; frontier ← t ]

/-- The instruction bound for degree `N`. -/
def time (N : ℕ) : ℕ := PermOne.time N + 20

/-- The cells allocated for degree `N`. -/
def alloc (N : ℕ) : ℕ := N + 5

set_option maxHeartbeats 400000 in
/-- **The empty merge on the word RAM.** With the degree `N` in `nn` and `f + alloc N` fitting a
word, the program writes the coset node of `(1, [])` (`LCosetAt`) at the address in `res` (at
least `f`), within `time N` instructions; the frontier ends at `f + alloc N`, and memory below `f`
and `nn` are unchanged. -/
theorem exec {w : ℕ} (x : Data 20) {N f : ℕ} (hf : x.regs frontier = f) (hn : x.regs nn = N)
    (hfit : Fits w (f + alloc N)) :
    ∃ y, ExecWithin w program x y (time N) ∧ f ≤ y.regs res ∧
      LCosetAt w y.mem (y.regs res) ((1, []) : LCoset N) (y.regs frontier) ∧
      y.regs frontier = f + alloc N ∧ (∀ c < f, y.mem c = x.mem c) ∧ y.regs nn = N := by
  have hal : alloc N = N + 5 := rfl
  have hOA : PermOne.alloc N = N + 1 := rfl
  unfold program
  wram_exec [hn, hf]
  refine WP.name fun z₁ hz₁ => ?_
  wram_call (PermOne.exec (z₁.comap obank) (N := N) (f := f)
      (by show z₁.regs oFr = f; subst hz₁; wram_simp)
      (by show z₁.regs oN = N; subst hz₁; wram_simp)
      (hfit.of_le (by rw [hal, hOA]; omega)))
    renamed obank_injective with u₁ ⟨⟨hres₁, hone₁, hfr₁, hmem₁, -⟩, hframe₁⟩
  have k₁ : ∀ i : Fin 20, i.val < 8 → u₁.regs i = z₁.regs i :=
    fun i hi => hframe₁ i fun j => obank_ne j i hi
  have hone₁r : PermAt w u₁.mem f (1 : Equiv.Perm (Fin N)) (u₁.regs oFr) := hone₁
  have hfr₁r : u₁.regs oFr ≤ f + PermOne.alloc N := hfr₁
  have hres₁r : u₁.regs oRes = f := hres₁
  have hF₁ : u₁.regs oFr = f + (N + 1) := by
    have := hone₁r.1; rw [hOA] at hfr₁r; omega
  have hone₁' : PermAt w u₁.mem f (1 : Equiv.Perm (Fin N)) (f + (N + 1)) := by
    rw [← hF₁]; exact hone₁r
  have u₁one : u₁.regs one = 1 := by rw [k₁ one (by decide)]; subst hz₁; wram_simp
  have u₁zero : u₁.regs zero = 0 := by rw [k₁ zero (by decide)]; subst hz₁; wram_simp
  have u₁nn : u₁.regs nn = N := by rw [k₁ nn (by decide)]; subst hz₁; wram_simp [hn]
  have f1 : Fits w (f + (N + 1) + 1) := hfit.of_le (by omega)
  have f2 : Fits w (f + (N + 1) + 1 + 1) := hfit.of_le (by omega)
  have f3 : Fits w (f + (N + 1) + 1 + 1 + 1) := hfit.of_le (by omega)
  have f4 : Fits w (f + (N + 1) + 1 + 1 + 1 + 1) := hfit.of_le (by omega)
  wram_exec [hres₁r, hF₁, u₁one, u₁zero]
  refine ⟨by unfold time; omega, by wram_simp; omega, ?_, by wram_simp; omega, fun c hc => ?_,
    by wram_simp [u₁nn]⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · wram_simp
      omega
    · wram_simp
    · wram_simp
      refine (hone₁'.mono_mem fun a ha => ?_).mono (by omega)
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    · wram_simp
      refine ⟨by simp, ?_, fun k hk => absurd hk (by simp)⟩
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), Function.update_self]
      rfl
  · wram_simp
    rw [hmem₁ c hc]
    subst hz₁
    rfl

/-- `MergeNilW.exec` for the program run on the registers chosen by an injective `g`. -/
theorem exec_rename {r' w : ℕ} (g : Fin 20 → Fin r') (hg : g.Injective) (x : Data r') {N f : ℕ}
    (hf : x.regs (g frontier) = f) (hn : x.regs (g nn) = N) (hfit : Fits w (f + alloc N)) :
    ∃ y, ExecWithin w (program.rename g) x y (time N) ∧ f ≤ y.regs (g res) ∧
      LCosetAt w y.mem (y.regs (g res)) ((1, []) : LCoset N) (y.regs (g frontier)) ∧
      y.regs (g frontier) = f + alloc N ∧ (∀ c < f, y.mem c = x.mem c) ∧ y.regs (g nn) = N ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec (x.comap g) hf hn hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, hframe⟩

end MergeNilW

/-! ### `MergeConsW` -/

namespace MergeConsW

open Algorithm.PermGroup

variable {O : MembershipOracle}

/-- The generators appended for the coset `d`, relative to `c`: `d.2 ++ [c.1⁻¹ * d.1]`. -/
def gF {N : ℕ} (c d : LCoset N) : List (Equiv.Perm (Fin N)) := d.2 ++ [c.1⁻¹ * d.1]

/-- `mergeGens` through `gF`. -/
theorem mergeGens_cons {N : ℕ} (c : LCoset N) (rest : List (LCoset N)) :
    mergeGens (c :: rest) = c.2 ++ rest.flatMap (gF c) :=
  rfl

/-- The size of the bank of `PruneNodeW`. -/
abbrev bk (C : MembershipCode O) : ℕ := 9 + PruneNodeW.bk C

/-- Input: the address of the list `l` (`LCosetListAt`; preserved). -/
abbrev pl {M : ℕ} : Fin (34 + M) := ⟨0, by omega⟩
/-- Holds `radix w` (preserved). -/
abbrev beta {M : ℕ} : Fin (34 + M) := ⟨1, by omega⟩
/-- Holds `w / 2` (preserved). -/
abbrev half {M : ℕ} : Fin (34 + M) := ⟨2, by omega⟩
/-- The frontier. -/
abbrev frontier {M : ℕ} : Fin (34 + M) := ⟨3, by omega⟩
/-- Output: the address of the coset node. -/
abbrev res {M : ℕ} : Fin (34 + M) := ⟨4, by omega⟩
/-- The length of `l`. -/
abbrev len {M : ℕ} : Fin (34 + M) := ⟨5, by omega⟩
/-- The address of the node of `c`. -/
abbrev cn {M : ℕ} : Fin (34 + M) := ⟨6, by omega⟩
/-- The address of `c.1`. -/
abbrev c1 {M : ℕ} : Fin (34 + M) := ⟨7, by omega⟩
/-- The address of `c.2`. -/
abbrev c2 {M : ℕ} : Fin (34 + M) := ⟨8, by omega⟩
/-- The address of `c.1⁻¹`. -/
abbrev ci {M : ℕ} : Fin (34 + M) := ⟨9, by omega⟩
/-- The address of the generators so far. -/
abbrev acc {M : ℕ} : Fin (34 + M) := ⟨10, by omega⟩
/-- The index in `rest`. -/
abbrev j {M : ℕ} : Fin (34 + M) := ⟨11, by omega⟩
/-- The length of `rest`. -/
abbrev lr {M : ℕ} : Fin (34 + M) := ⟨12, by omega⟩
/-- The address of the node of `d`. -/
abbrev d {M : ℕ} : Fin (34 + M) := ⟨13, by omega⟩
/-- The address of `d.1`. -/
abbrev d1 {M : ℕ} : Fin (34 + M) := ⟨14, by omega⟩
/-- The address of `d.2`. -/
abbrev d2 {M : ℕ} : Fin (34 + M) := ⟨15, by omega⟩
/-- The address of `c.1⁻¹ d.1`. -/
abbrev q {M : ℕ} : Fin (34 + M) := ⟨16, by omega⟩
/-- The address of the one-entry list `[c.1⁻¹ d.1]`. -/
abbrev sq {M : ℕ} : Fin (34 + M) := ⟨17, by omega⟩
/-- Scratch. -/
abbrev t {M : ℕ} : Fin (34 + M) := ⟨18, by omega⟩
/-- Constant one. -/
abbrev one {M : ℕ} : Fin (34 + M) := ⟨19, by omega⟩
/-- Constant two. -/
abbrev two {M : ℕ} : Fin (34 + M) := ⟨20, by omega⟩
/-- `pl + 2`, the address of the pointer to `rest[0]`. -/
abbrev pl2 {M : ℕ} : Fin (34 + M) := ⟨21, by omega⟩

/-- The shared bank of `PermInv`, `PermMul`, `PermListAppendW`: register `k` is `22 + k`. -/
def abank {M : ℕ} (k : Fin 12) : Fin (34 + M) := ⟨22 + k.val, by have := k.2; omega⟩

/-- The bank of `PruneNodeW`: register `k` is register `34 + k`. -/
def nbank (C : MembershipCode O) (k : Fin (9 + PruneNodeW.bk C)) : Fin (34 + bk C) :=
  ⟨34 + k.val, by have := k.2; unfold bk; omega⟩

/-- Bank register `PermInv.pa`. -/
abbrev iPa {M : ℕ} : Fin (34 + M) := abank PermInv.pa
/-- Bank register `PermInv.frontier`. -/
abbrev iFr {M : ℕ} : Fin (34 + M) := abank PermInv.frontier
/-- Bank register `PermInv.res`. -/
abbrev iRes {M : ℕ} : Fin (34 + M) := abank PermInv.res
/-- Bank register `PermMul.pa`. -/
abbrev mPa {M : ℕ} : Fin (34 + M) := abank PermMul.pa
/-- Bank register `PermMul.pb`. -/
abbrev mPb {M : ℕ} : Fin (34 + M) := abank PermMul.pb
/-- Bank register `PermMul.frontier`. -/
abbrev mFr {M : ℕ} : Fin (34 + M) := abank PermMul.frontier
/-- Bank register `PermMul.res`. -/
abbrev mRes {M : ℕ} : Fin (34 + M) := abank PermMul.res
/-- Bank register `PermListAppendW.pa`. -/
abbrev aPa {M : ℕ} : Fin (34 + M) := abank PermListAppendW.pa
/-- Bank register `PermListAppendW.pb`. -/
abbrev aPb {M : ℕ} : Fin (34 + M) := abank PermListAppendW.pb
/-- Bank register `PermListAppendW.frontier`. -/
abbrev aFr {M : ℕ} : Fin (34 + M) := abank PermListAppendW.frontier
/-- Bank register `PermListAppendW.res`. -/
abbrev aRes {M : ℕ} : Fin (34 + M) := abank PermListAppendW.res

section Roles

variable {C : MembershipCode O}

/-- Bank register `PruneNodeW.prep`. -/
abbrev qPrep : Fin (34 + bk C) := nbank C PruneNodeW.prep
/-- Bank register `PruneNodeW.plist`. -/
abbrev qPlist : Fin (34 + bk C) := nbank C PruneNodeW.plist
/-- Bank register `PruneNodeW.beta`. -/
abbrev qBeta : Fin (34 + bk C) := nbank C PruneNodeW.beta
/-- Bank register `PruneNodeW.half`. -/
abbrev qHalf : Fin (34 + bk C) := nbank C PruneNodeW.half
/-- Bank register `PruneNodeW.frontier`. -/
abbrev qFr : Fin (34 + bk C) := nbank C PruneNodeW.frontier
/-- Bank register `PruneNodeW.res`. -/
abbrev qRes : Fin (34 + bk C) := nbank C PruneNodeW.res

end Roles

/-- `PermInv` in its bank. -/
def invCode {M : ℕ} : Code .standard (34 + M) := PermInv.program.rename abank
/-- `PermMul` in its bank. -/
def mulCode {M : ℕ} : Code .standard (34 + M) := PermMul.program.rename abank
/-- `PermListAppendW` in its bank. -/
def appendCode {M : ℕ} : Code .standard (34 + M) := PermListAppendW.program.rename abank
/-- `PruneNodeW` in its bank. -/
def nodeCode (C : MembershipCode O) : Code .standard (34 + bk C) :=
  (PruneNodeW.program C).rename (nbank C)

/-- The coset `d = rest[j]`: the product `c.1⁻¹ d.1`, then `acc ++ d.2` and `acc ++ [c.1⁻¹ d.1]`. -/
def body {M : ℕ} : Code .standard (34 + M) := ram[
  d ← pl2 + j; d ← *d; d1 ← d + one; d1 ← *d1; d2 ← d + two; d2 ← *d2;
  mPa ← ci; mPb ← d1; mFr ← frontier; ⟪mulCode⟫; q ← mRes; frontier ← mFr;
  aPa ← acc; aPb ← d2; aFr ← frontier; ⟪appendCode⟫; acc ← aRes; frontier ← aFr;
  sq ← frontier; *sq ← one; t ← sq + one; *t ← q; t ← t + one; frontier ← t;
  aPa ← acc; aPb ← sq; aFr ← frontier; ⟪appendCode⟫; acc ← aRes; frontier ← aFr;
  j ← j + one ]

/-- All cosets of `rest`. -/
def loop {M : ℕ} : Code .standard (34 + M) := .loop (.lt j lr) body

/-- **`merge O (c :: rest)`**: `c.1⁻¹`, the generators `mergeGens (c :: rest)`, then the pruned
generators and the coset node with the representative `c.1`. -/
def program (C : MembershipCode O) : Code .standard (34 + bk C) := ram[
  one ← #1; two ← #2; len ← *pl; lr ← len - one; pl2 ← pl + two;
  cn ← pl + one; cn ← *cn; c1 ← cn + one; c1 ← *c1; c2 ← cn + two; c2 ← *c2;
  iPa ← c1; iFr ← frontier; ⟪invCode⟫; ci ← iRes; frontier ← iFr;
  acc ← c2; j ← #0; ⟪loop⟫;
  qPrep ← c1; qPlist ← acc; qBeta ← beta; qHalf ← half; qFr ← frontier; ⟪nodeCode C⟫;
  res ← qRes; frontier ← qFr ]

/-- The instruction bound of one coset of `rest`, for degree `N` and at most `T` generators. -/
def iterTime (N T : ℕ) : ℕ := PermMul.time N + 2 * PermListAppendW.time T T + 32

/-- The cells used by one coset of `rest`. -/
def iterAlloc (N T : ℕ) : ℕ := N + 2 * T + 6

/-- The instruction bound for degree `N`, `n` cosets and at most `T` generators in total. -/
def time (C : MembershipCode O) (N n T : ℕ) : ℕ :=
  PermInv.time N + n * (iterTime N T + 2) + PruneNodeW.time C N T + 40

/-- The cells used above the frontier. -/
def alloc (C : MembershipCode O) (N n T : ℕ) : ℕ :=
  PermInv.alloc N + n * iterAlloc N T + PruneNodeW.alloc C N T

theorem abank_injective {M : ℕ} : (abank (M := M)).Injective := by
  intro a b e
  have := congrArg Fin.val e
  simp only [abank] at this
  exact Fin.ext (by omega)

theorem abank_ne {M : ℕ} (k : Fin 12) (i : Fin (34 + M)) (hi : i.val < 22 ∨ 34 ≤ i.val) :
    abank k ≠ i := by
  intro e
  have h₁ := congrArg Fin.val e
  have h₂ := k.2
  simp only [abank] at h₁
  omega

theorem nbank_injective (C : MembershipCode O) : (nbank C).Injective := by
  intro a b e
  have := congrArg Fin.val e
  simp only [nbank] at this
  exact Fin.ext (by omega)

theorem nbank_ne (C : MembershipCode O) (k : Fin (9 + PruneNodeW.bk C)) (i : Fin (34 + bk C))
    (hi : i.val < 34) : nbank C k ≠ i := by
  intro e
  have := congrArg Fin.val e
  simp only [nbank] at this
  omega

/-- The input roles of `PruneNodeW` are distinct registers. -/
theorem qroles (C : MembershipCode O) :
    (qPrep (C := C)) ≠ qPlist ∧ (qPrep (C := C)) ≠ qBeta ∧ (qPrep (C := C)) ≠ qHalf ∧
      (qPrep (C := C)) ≠ qFr ∧ (qPlist (C := C)) ≠ qBeta ∧ (qPlist (C := C)) ≠ qHalf ∧
      (qPlist (C := C)) ≠ qFr ∧ (qBeta (C := C)) ≠ qHalf ∧ (qBeta (C := C)) ≠ qFr ∧
      (qHalf (C := C)) ≠ qFr := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · intro e
    have h := congrArg Fin.val e
    simp [nbank] at h

/-- The generators after the first `k` cosets of `rest`. -/
def accF {N : ℕ} (c : LCoset N) (rest : List (LCoset N)) (k : ℕ) : List (Equiv.Perm (Fin N)) :=
  c.2 ++ (rest.take k).flatMap (gF c)

theorem accF_succ {N : ℕ} (c : LCoset N) (rest : List (LCoset N)) {k : ℕ}
    (hk : k < rest.length) :
    accF c rest (k + 1) = accF c rest k ++ rest[k].2 ++ [c.1⁻¹ * rest[k].1] := by
  rw [accF, accF, List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some,
    List.flatMap_append, List.flatMap_singleton, gF]
  simp only [List.append_assoc]

theorem length_accF_le {N : ℕ} (c : LCoset N) (rest : List (LCoset N)) (k : ℕ) :
    (accF c rest k).length ≤ (mergeGens (c :: rest)).length := by
  rw [mergeGens_cons, accF, List.length_append, List.length_append]
  have h : ((rest.take k).flatMap (gF c)).length ≤ (rest.flatMap (gF c)).length := by
    conv_rhs => rw [← List.take_append_drop k rest]
    rw [List.flatMap_append, List.length_append]
    omega
  omega

theorem accF_self {N : ℕ} (c : LCoset N) (rest : List (LCoset N)) :
    accF c rest rest.length = mergeGens (c :: rest) := by
  rw [accF, List.take_length, mergeGens_cons]

/-- The loop invariant after `k` cosets of `rest`, from the memory `m₀` at the loop's start
(frontier `F₀`), with `E` cells per coset. -/
def Inv {M : ℕ} (w : ℕ) (m₀ : ℕ → ℕ) {N : ℕ} (c : LCoset N) (rest : List (LCoset N))
    (P Ci R1 B H F₀ E : ℕ) (k : ℕ) (y : Data (34 + M)) : Prop :=
  y.regs pl = P ∧ y.regs pl2 = P + 2 ∧ y.regs lr = rest.length ∧ y.regs ci = Ci ∧
    y.regs c1 = R1 ∧ y.regs one = 1 ∧ y.regs two = 2 ∧ y.regs beta = B ∧ y.regs half = H ∧
    F₀ ≤ y.regs frontier ∧ y.regs frontier ≤ F₀ + k * E ∧ (∀ a < F₀, y.mem a = m₀ a) ∧
    PermListAt w y.mem (y.regs acc) (accF c rest k) (y.regs frontier)

set_option maxHeartbeats 2000000 in
theorem body_step {M w : ℕ} {m₀ : ℕ → ℕ} {N : ℕ} {c : LCoset N} {rest : List (LCoset N)}
    {P Ci R1 B H F₀ T : ℕ} (hl : LCosetListAt w m₀ P (c :: rest) F₀)
    (hci : PermAt w m₀ Ci c.1⁻¹ F₀) (hT : (mergeGens (c :: rest)).length ≤ T)
    (hfit : Fits w (F₀ + rest.length * iterAlloc N T)) (y : Data (34 + M))
    (hy : Inv w m₀ c rest P Ci R1 B H F₀ (iterAlloc N T) (y.regs j) y)
    (hlt : y.regs j < rest.length) :
    ∃ z, ExecWithin w body y z (iterTime N T) ∧
      Inv w m₀ c rest P Ci R1 B H F₀ (iterAlloc N T) (y.regs j + 1) z ∧
      z.regs j = y.regs j + 1 := by
  obtain ⟨k, hk⟩ : ∃ k, y.regs j = k := ⟨_, rfl⟩
  rw [hk] at hy hlt ⊢
  obtain ⟨ypl, ypl2, ylr, yci, yc1, yone, ytwo, ybeta, yhalf, yflo, yfhi, ymem, yacc⟩ := hy
  obtain ⟨F, hF⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, y.regs acc = A := ⟨_, rfl⟩
  rw [hF] at yflo yfhi yacc
  rw [hA] at yacc
  have hIA : iterAlloc N T = N + 2 * T + 6 := rfl
  have hkE : (k + 1) * iterAlloc N T ≤ rest.length * iterAlloc N T :=
    Nat.mul_le_mul_right _ (by omega)
  have hk1 : (k + 1) * iterAlloc N T = k * iterAlloc N T + iterAlloc N T := Nat.succ_mul _ _
  have hFfit : F + iterAlloc N T ≤ F₀ + rest.length * iterAlloc N T := by omega
  obtain ⟨hlq, hllen, hlcells⟩ := hl
  have hlk := hlcells (k + 1) (by simp; omega)
  simp only [List.getElem_cons_succ] at hlk
  obtain ⟨hdq, -, hdρ, hdS⟩ := hlk
  -- the cells read
  set Dn := m₀ (P + 1 + (k + 1)) with hDn
  have rD : y.mem (P + 2 + k) = Dn := by rw [ymem _ (by simp at hlq; omega)]; rw [hDn]; congr 1; omega
  have rD1 : y.mem (Dn + 1) = m₀ (Dn + 1) := ymem _ (by omega)
  have rD2 : y.mem (Dn + 2) = m₀ (Dn + 2) := ymem _ (by omega)
  have hdρ' : PermAt w y.mem (m₀ (Dn + 1)) rest[k].1 F := (hdρ.mono_mem ymem).mono yflo
  have hdS' : PermListAt w y.mem (m₀ (Dn + 2)) rest[k].2 F := (hdS.mono_mem ymem).mono yflo
  have hci' : PermAt w y.mem Ci c.1⁻¹ F := (hci.mono_mem ymem).mono yflo
  have hlenA : (accF c rest k).length + rest[k].2.length + 1 ≤ T := by
    have := length_accF_le c rest (k + 1)
    rw [accF_succ c rest hlt, List.length_append, List.length_append,
      List.length_singleton] at this
    omega
  have hPMA : PermMul.alloc N = N + 1 := rfl
  have f1 : Fits w (P + 2 + k) := hfit.of_le (by simp at hlq; omega)
  have f2 : Fits w (Dn + 1) := hfit.of_le (by omega)
  have f3 : Fits w (Dn + 2) := hfit.of_le (by omega)
  have f4 : Fits w (F + PermMul.alloc N) := hfit.of_le (by omega)
  have f6 : Fits w (k + 1) := hfit.of_le (by simp at hlq; omega)
  -- the product `c.1⁻¹ d.1`
  unfold body
  wram_exec [ypl2, hk, rD, yone, rD1, ytwo, rD2, yci, hF]
  refine WP.name fun z₁ hz₁ => ?_
  have em₁ : z₁.mem = y.mem := by subst hz₁; rfl
  wram_call (PermMul.exec (z₁.comap abank) (σ := c.1⁻¹) (τ := rest[k].1) (f := F)
      (by show z₁.regs mFr = F; subst hz₁; wram_simp)
      (by show PermAt w z₁.mem (z₁.regs mPa) c.1⁻¹ F; rw [em₁]; subst hz₁; wram_simp; exact hci')
      (by show PermAt w z₁.mem (z₁.regs mPb) rest[k].1 F; rw [em₁]; subst hz₁; wram_simp;
          exact hdρ')
      f4)
    renamed abank_injective with u₁ ⟨⟨hres₁, hq₁, hfr₁, hmem₁, -, -⟩, hframe₁⟩
  have hq₁r : PermAt w u₁.mem F (c.1⁻¹ * rest[k].1) (u₁.regs mFr) := hq₁
  have hfr₁r : u₁.regs mFr ≤ F + PermMul.alloc N := hfr₁
  have hres₁r : u₁.regs mRes = F := hres₁
  have hF₁ : u₁.regs mFr = F + (N + 1) := by have := hq₁r.1; rw [hPMA] at hfr₁r; omega
  have hq₁' : PermAt w u₁.mem F (c.1⁻¹ * rest[k].1) (F + (N + 1)) := by rw [← hF₁]; exact hq₁r
  have k₁ : ∀ i : Fin (34 + M), i.val < 22 → u₁.regs i = z₁.regs i :=
    fun i hi => hframe₁ i fun l => abank_ne l i (Or.inl hi)
  have m₁ : ∀ a < F, u₁.mem a = y.mem a := fun a ha => by rw [hmem₁ a ha, em₁]
  have u₁acc : u₁.regs acc = A := by rw [k₁ acc (by simp)]; subst hz₁; wram_simp [hA]
  have u₁d2 : u₁.regs d2 = m₀ (Dn + 2) := by rw [k₁ d2 (by simp)]; subst hz₁; wram_simp
  have hacc₁ : PermListAt w u₁.mem A (accF c rest k) (F + (N + 1)) :=
    (yacc.mono_mem m₁).mono (by omega)
  have hdS₁ : PermListAt w u₁.mem (m₀ (Dn + 2)) rest[k].2 (F + (N + 1)) :=
    (hdS'.mono_mem m₁).mono (by omega)
  have f7 : Fits w (F + (N + 1) + 1 + (accF c rest k).length + rest[k].2.length) :=
    hfit.of_le (by omega)
  -- `acc ++ d.2`
  wram_exec [hres₁r, hF₁, u₁acc, u₁d2]
  refine WP.name fun z₂ hz₂ => ?_
  have em₂ : z₂.mem = u₁.mem := by subst hz₂; rfl
  wram_call (PermListAppendW.exec (z₂.comap abank) (f := F + (N + 1)) (l₁ := accF c rest k)
      (l₂ := rest[k].2)
      (by show z₂.regs aFr = F + (N + 1); subst hz₂; wram_simp)
      (by show PermListAt w z₂.mem (z₂.regs aPa) _ (F + (N + 1)); rw [em₂]; subst hz₂;
          wram_simp; exact hacc₁)
      (by show PermListAt w z₂.mem (z₂.regs aPb) _ (F + (N + 1)); rw [em₂]; subst hz₂;
          wram_simp; exact hdS₁)
      f7)
    renamed abank_injective with u₂ ⟨⟨hres₂, hl₂, hfr₂, hmem₂, -, -⟩, hframe₂⟩
  set F₂ := F + (N + 1) + 1 + (accF c rest k).length + rest[k].2.length with hF₂def
  have k₂ : ∀ i : Fin (34 + M), i.val < 22 → u₂.regs i = z₂.regs i :=
    fun i hi => hframe₂ i fun l => abank_ne l i (Or.inl hi)
  have m₂ : ∀ a < F + (N + 1), u₂.mem a = u₁.mem a := fun a ha => by rw [hmem₂ a ha, em₂]
  have u₂q : u₂.regs q = F := by rw [k₂ q (by simp)]; subst hz₂; wram_simp [hres₁r]
  have u₂one : u₂.regs one = 1 := by
    rw [k₂ one (by simp)]; subst hz₂; wram_simp; rw [k₁ one (by simp)]; subst hz₁; wram_simp [yone]
  have hq₂ : PermAt w u₂.mem F (c.1⁻¹ * rest[k].1) F₂ :=
    (hq₁'.mono_mem m₂).mono (by omega)
  have hl₂' : PermListAt w u₂.mem (F + (N + 1)) (accF c rest k ++ rest[k].2) F₂ := by
    rw [← hfr₂]; exact hl₂
  have f8 : Fits w (F₂ + 1) := hfit.of_le (by omega)
  have f9 : Fits w (F₂ + 1 + 1) := hfit.of_le (by omega)
  have f10 : Fits w (F₂ + 2 + 1 + (accF c rest k ++ rest[k].2).length + 1) := by
    refine hfit.of_le ?_
    rw [List.length_append]
    omega
  -- the one-entry list and `acc ++ [c.1⁻¹ d.1]`
  wram_exec [hres₂, hfr₂, u₂q, u₂one]
  refine WP.name fun z₃ hz₃ => ?_
  have em₃ : ∀ a, a ≠ F₂ → a ≠ F₂ + 1 → z₃.mem a = u₂.mem a := by
    intro a h₁ h₂; subst hz₃; wram_simp [h₁, h₂]
  have hsq : PermListAt w z₃.mem F₂ [c.1⁻¹ * rest[k].1] (F₂ + 1 + 1) := by
    refine ⟨by simp, by subst hz₃; wram_simp; rfl, fun i hi => ?_⟩
    simp only [List.length_singleton, Nat.lt_one_iff] at hi
    subst hi
    simp only [List.getElem_singleton]
    have : z₃.mem (F₂ + 1 + 0) = F := by subst hz₃; wram_simp
    rw [this]
    exact (hq₂.mono_mem fun a ha => em₃ a (by omega) (by omega)).mono (by omega)
  have hl₃ : PermListAt w z₃.mem (F + (N + 1)) (accF c rest k ++ rest[k].2) (F₂ + 1 + 1) :=
    (hl₂'.mono_mem fun a ha => em₃ a (by omega) (by omega)).mono (by omega)
  wram_call (PermListAppendW.exec (z₃.comap abank) (f := F₂ + 1 + 1)
      (l₁ := accF c rest k ++ rest[k].2) (l₂ := [c.1⁻¹ * rest[k].1])
      (by show z₃.regs aFr = F₂ + 1 + 1; subst hz₃; wram_simp)
      (by show PermListAt w z₃.mem (z₃.regs aPa) _ (F₂ + 1 + 1); subst hz₃; wram_simp [hres₂];
          exact hl₃)
      (by show PermListAt w z₃.mem (z₃.regs aPb) _ (F₂ + 1 + 1); subst hz₃; wram_simp; exact hsq)
      (hfit.of_le (by rw [List.length_append, List.length_singleton]; omega)))
    renamed abank_injective with u₃ ⟨⟨hres₃, hl₄, hfr₃, hmem₃, -, -⟩, hframe₃⟩
  have k₃ : ∀ i : Fin (34 + M), i.val < 22 → u₃.regs i = z₃.regs i :=
    fun i hi => hframe₃ i fun l => abank_ne l i (Or.inl hi)
  have keep : ∀ i : Fin (34 + M), i.val < 22 → i ≠ d → i ≠ d1 → i ≠ d2 → i ≠ q → i ≠ sq →
      i ≠ t → i ≠ acc → i ≠ frontier → u₃.regs i = y.regs i := by
    intro i hi h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
    rw [k₃ i hi]; subst hz₃; wram_simp; rw [k₂ i hi]; subst hz₂; wram_simp; rw [k₁ i hi]
    subst hz₁; wram_simp
  rw [← accF_succ c rest hlt] at hl₄
  rw [List.length_append, List.length_singleton] at hfr₃
  have u₃j : u₃.regs j = k := (keep j (by simp) (by simp) (by simp) (by simp) (by simp)
    (by simp) (by simp) (by simp) (by simp)).trans hk
  have u₃one : u₃.regs one = 1 := (keep one (by simp) (by simp) (by simp) (by simp) (by simp)
    (by simp) (by simp) (by simp) (by simp)).trans yone
  have hPLA : ∀ a b, PermListAppendW.time a b = 7 * (a + b) + 18 := fun _ _ => rfl
  wram_exec [hres₃, hfr₃, u₃j, u₃one]
  refine ⟨?_, ?_, by wram_simp⟩
  · unfold iterTime
    simp only [hPLA, List.length_append, List.length_singleton] at *
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by wram_simp; omega, by wram_simp; omega,
    fun a ha => ?_, ?_⟩
  · wram_simp; rw [keep pl (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp), ypl]
  · wram_simp; rw [keep pl2 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp), ypl2]
  · wram_simp; rw [keep lr (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp), ylr]
  · wram_simp; rw [keep ci (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp), yci]
  · wram_simp; rw [keep c1 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp), yc1]
  · wram_simp; exact u₃one
  · wram_simp; rw [keep two (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp), ytwo]
  · wram_simp; rw [keep beta (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp), ybeta]
  · wram_simp; rw [keep half (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp), yhalf]
  · wram_simp
    rw [hmem₃ a (by omega), em₃ a (by omega) (by omega), m₂ a (by omega), m₁ a (by omega),
      ymem a ha]
  · wram_simp
    rw [← hfr₃]
    exact hl₄

set_option maxHeartbeats 2000000 in
/-- **The merge of a nonempty list on the word RAM** (refines `merge O (c :: rest)`). With a list
`c :: rest` of labeling cosets at `pl` (`LCosetListAt`, degree `N`) below the frontier `f`, a bound
`T ≥ |mergeGens (c :: rest)|`, `radix w` in `beta`, `w / 2` in `half`, and
`f + alloc C N |rest| T` fitting a word, the program writes the coset node of
`merge O (c :: rest)` (`LCosetAt`) at the address in `res` (at least `f`), within
`time C N |rest| T` instructions. The frontier ends in `[f, f + alloc C N |rest| T]`; memory below
`f` and the input registers are unchanged. -/
theorem exec (CM : MembershipCode O) {w : ℕ} (hw : 2 ≤ w) (x : Data (34 + bk CM)) {N f T : ℕ}
    {c : LCoset N} {rest : List (LCoset N)} (hf : x.regs frontier = f)
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hl : LCosetListAt w x.mem (x.regs pl) (c :: rest) f)
    (hT : (mergeGens (c :: rest)).length ≤ T) (hfit : Fits w (f + alloc CM N rest.length T)) :
    ∃ y, ExecWithin w (program CM) x y (time CM N rest.length T) ∧ f ≤ y.regs res ∧
      LCosetAt w y.mem (y.regs res) (merge O (c :: rest)) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc CM N rest.length T ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs pl = x.regs pl ∧ y.regs beta = radix w ∧
      y.regs half = w / 2 := by
  obtain ⟨P, hP⟩ : ∃ p, x.regs pl = p := ⟨_, rfl⟩
  rw [hP] at hl
  have hl₀ := hl
  obtain ⟨hlq, hllen, hlcells⟩ := hl
  have hc := hlcells 0 (by simp)
  simp only [List.getElem_cons_zero] at hc
  obtain ⟨hcq, -, hcρ, hcS⟩ := hc
  set Cn := x.mem (P + 1 + 0) with hCn
  have hal : alloc CM N rest.length T =
      PermInv.alloc N + rest.length * iterAlloc N T + PruneNodeW.alloc CM N T := rfl
  have hIA : PermInv.alloc N = N + 1 := rfl
  have hlen : (mergeGens (c :: rest)).length ≤ T := hT
  have hPA := PruneNodeW.alloc_mono CM (le_refl N) hlen
  have hPT := PruneNodeW.time_mono CM (le_refl N) hlen
  obtain ⟨d1', d2', d3', d4', d5', d6', d7', d8', d9', d10'⟩ := qroles CM
  have h1 : Fits w 1 := hfit.of_le (by omega)
  have h2 : Fits w 2 := hfit.of_le (by omega)
  have fP1 : Fits w (P + 1) := hfit.of_le (by simp at hlq; omega)
  have fP2 : Fits w (P + 2) := hfit.of_le (by simp at hlq; omega)
  have fC1 : Fits w (Cn + 1) := hfit.of_le (by omega)
  have fC2 : Fits w (Cn + 2) := hfit.of_le (by omega)
  have hlen' : x.mem P = rest.length + 1 := by rw [hllen]; simp
  have rC : x.mem (P + 1) = Cn := by rw [hCn]
  unfold program
  wram_exec [hP, hlen', rC, hf]
  refine WP.name fun z₁ hz₁ => ?_
  have em₁ : z₁.mem = x.mem := by subst hz₁; rfl
  wram_call (PermInv.exec (z₁.comap abank) (σ := c.1) (f := f)
      (by show z₁.regs iFr = f; subst hz₁; wram_simp)
      (by show PermAt w z₁.mem (z₁.regs iPa) c.1 f; rw [em₁]; subst hz₁; wram_simp; exact hcρ)
      (hfit.of_le (by rw [hal]; omega)))
    renamed abank_injective with u₁ ⟨⟨hres₁, hci₁, hfr₁, hmem₁, -⟩, hframe₁⟩
  have hci₁r : PermAt w u₁.mem f c.1⁻¹ (u₁.regs iFr) := hci₁
  have hfr₁r : u₁.regs iFr ≤ f + PermInv.alloc N := hfr₁
  have hres₁r : u₁.regs iRes = f := hres₁
  have hF₁ : u₁.regs iFr = f + (N + 1) := by have := hci₁r.1; rw [hIA] at hfr₁r; omega
  have k₁ : ∀ i : Fin (34 + bk CM), i.val < 22 → u₁.regs i = z₁.regs i :=
    fun i hi => hframe₁ i fun l => abank_ne l i (Or.inl hi)
  have u₁low : ∀ a < f, u₁.mem a = x.mem a := fun a ha => by rw [hmem₁ a ha, em₁]
  set F₀ := f + (N + 1) with hF₀
  have hci₀ : PermAt w u₁.mem f c.1⁻¹ F₀ := by rw [← hF₁]; exact hci₁r
  have hlF₀ : LCosetListAt w u₁.mem P (c :: rest) F₀ := (hl₀.mono_mem u₁low).mono (by omega)
  have u₁c2 : u₁.regs c2 = x.mem (Cn + 2) := by rw [k₁ c2 (by simp)]; subst hz₁; wram_simp
  have hacc₀ : PermListAt w u₁.mem (x.mem (Cn + 2)) (accF c rest 0) F₀ := by
    rw [accF, List.take_zero, List.flatMap_nil, List.append_nil]
    exact (hcS.mono_mem u₁low).mono (by omega)
  wram_exec [hres₁r, hF₁, u₁c2]
  refine WP.name fun z₂ hz₂ => ?_
  have hj₂ : z₂.regs j = 0 := by subst hz₂; wram_simp
  have hI₂ : Inv w u₁.mem c rest P f (x.mem (Cn + 1)) (radix w) (w / 2) F₀ (iterAlloc N T)
      (z₂.regs j) z₂ := by
    rw [hj₂]
    subst hz₂
    refine ⟨?_, ?_, ?_, by wram_simp [hres₁r], ?_, ?_, ?_, ?_, ?_, by wram_simp; omega,
      by wram_simp; omega, fun a ha => rfl, by wram_simp; exact hacc₀⟩
    · wram_simp; rw [k₁ pl (by simp)]; subst hz₁; wram_simp [hP]
    · wram_simp; rw [k₁ pl2 (by simp)]; subst hz₁; wram_simp [hP]
    · wram_simp; rw [k₁ lr (by simp)]; subst hz₁; wram_simp [hlen']
    · wram_simp; rw [k₁ c1 (by simp)]; subst hz₁; wram_simp
    · wram_simp; rw [k₁ one (by simp)]; subst hz₁; wram_simp
    · wram_simp; rw [k₁ two (by simp)]; subst hz₁; wram_simp
    · wram_simp; rw [k₁ beta (by simp)]; subst hz₁; wram_simp [hbeta]
    · wram_simp; rw [k₁ half (by simp)]; subst hz₁; wram_simp [hhalf]
  obtain ⟨y₃, hy₃, ⟨y₃pl, -, -, -, y₃c1, -, -, y₃beta, y₃half, y₃flo, y₃fhi, y₃mem, y₃acc⟩, -⟩ :=
    ExecWithin.loop_count (index := j) (limit := lr) (body := body) (N := rest.length)
      (T := iterTime N T) (Inv w u₁.mem c rest P f (x.mem (Cn + 1)) (radix w) (w / 2) F₀
        (iterAlloc N T)) (fun z hz => hz.2.2.1)
      (body_step hlF₀ hci₀ hT (hfit.of_le (by rw [hal]; omega))) (by omega) hI₂
  rw [hj₂, Nat.sub_zero] at hy₃
  rw [accF_self] at y₃acc
  refine WP.of_execWithin hy₃ ?_
  obtain ⟨F₃, hF₃⟩ : ∃ F, y₃.regs frontier = F := ⟨_, rfl⟩
  rw [hF₃] at y₃flo y₃fhi y₃acc
  have hcρ₃ : PermAt w y₃.mem (x.mem (Cn + 1)) c.1 F₃ := by
    refine (hcρ.mono_mem fun a ha => ?_).mono (by omega)
    rw [y₃mem a (by omega), u₁low a ha]
  wram_exec [y₃c1, y₃beta, y₃half, hF₃]
  refine WP.name fun z₄ hz₄ => ?_
  have em₄ : z₄.mem = y₃.mem := by subst hz₄; rfl
  wram_call (PruneNodeW.exec CM hw (z₄.comap (nbank CM)) (N := N) (f := F₃) (ρ := c.1)
      (L := mergeGens (c :: rest))
      (by show z₄.regs qFr = F₃; subst hz₄; wram_simp)
      (by show z₄.regs qBeta = radix w; subst hz₄; wram_simp)
      (by show z₄.regs qHalf = w / 2; subst hz₄; wram_simp)
      (by show PermAt w z₄.mem (z₄.regs qPrep) c.1 F₃; rw [em₄]; subst hz₄; wram_simp;
          exact hcρ₃)
      (by show PermListAt w z₄.mem (z₄.regs qPlist) _ F₃; rw [em₄]; subst hz₄; wram_simp;
          exact y₃acc)
      (hfit.of_le (by rw [hal]; omega)))
    renamed (nbank_injective CM) with u₄ ⟨⟨hres₄, hnode₄, hfr₄, hmem₄, -, -, -, -⟩, hframe₄⟩
  have k₄ : ∀ i : Fin (34 + bk CM), i.val < 34 → u₄.regs i = z₄.regs i :=
    fun i hi => hframe₄ i fun l => nbank_ne CM l i hi
  have u₄pl : u₄.regs pl = P := by rw [k₄ pl (by simp)]; subst hz₄; wram_simp [y₃pl]
  have u₄beta : u₄.regs beta = radix w := by rw [k₄ beta (by simp)]; subst hz₄; wram_simp [y₃beta]
  have u₄half : u₄.regs half = w / 2 := by rw [k₄ half (by simp)]; subst hz₄; wram_simp [y₃half]
  have hres₄r : u₄.regs qRes = F₃ + 2 + 2 * (mergeGens (c :: rest)).length := hres₄
  have hfr₄r : u₄.regs qFr = F₃ + 5 + 2 * (mergeGens (c :: rest)).length := hfr₄
  have hnode₄r : LCosetAt w u₄.mem (u₄.regs qRes) (merge O (c :: rest)) (u₄.regs qFr) := hnode₄
  rw [hres₄r, hfr₄r] at hnode₄r
  have hPA5 : PruneNodeW.alloc CM N (mergeGens (c :: rest)).length =
      2 + 2 * (mergeGens (c :: rest)).length +
        citedPolyBound CM.c (N + (mergeGens (c :: rest)).length) + 3 := rfl
  have hlow₄ : ∀ a < f, u₄.mem a = x.mem a := fun a ha => by
    rw [hmem₄ a (by omega), em₄, y₃mem a (by omega), u₁low a ha]
  wram_exec [hres₄r, hfr₄r]
  refine ⟨by unfold time; omega, by wram_simp; omega, by wram_simp; exact hnode₄r,
    by wram_simp; omega, by wram_simp; rw [hal]; omega, fun a ha => by wram_simp; exact hlow₄ a ha,
    by wram_simp [u₄pl]; exact hP.symm, by wram_simp [u₄beta], by wram_simp [u₄half]⟩

/-- `MergeConsW.exec` for the program run on the registers chosen by an injective `g`. -/
theorem exec_rename (CM : MembershipCode O) {r' w : ℕ} (g : Fin (34 + bk CM) → Fin r')
    (hg : g.Injective) (hw : 2 ≤ w) (x : Data r') {N f T : ℕ} {c : LCoset N}
    {rest : List (LCoset N)} (hf : x.regs (g frontier) = f) (hbeta : x.regs (g beta) = radix w)
    (hhalf : x.regs (g half) = w / 2) (hl : LCosetListAt w x.mem (x.regs (g pl)) (c :: rest) f)
    (hT : (mergeGens (c :: rest)).length ≤ T) (hfit : Fits w (f + alloc CM N rest.length T)) :
    ∃ y, ExecWithin w ((program CM).rename g) x y (time CM N rest.length T) ∧
      f ≤ y.regs (g res) ∧
      LCosetAt w y.mem (y.regs (g res)) (merge O (c :: rest)) (y.regs (g frontier)) ∧
      f ≤ y.regs (g frontier) ∧ y.regs (g frontier) ≤ f + alloc CM N rest.length T ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs (g pl) = x.regs (g pl) ∧
      y.regs (g beta) = radix w ∧ y.regs (g half) = w / 2 ∧
      ∀ i, (∀ k, g k ≠ i) → y.regs i = x.regs i := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec CM hw (x.comap g) hf hbeta hhalf hl hT hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, hframe⟩

theorem iterTime_mono {N N' T T' : ℕ} (hN : N ≤ N') (hT : T ≤ T') :
    iterTime N T ≤ iterTime N' T' := by
  unfold iterTime PermMul.time PermListAppendW.time
  omega

theorem iterAlloc_mono {N N' T T' : ℕ} (hN : N ≤ N') (hT : T ≤ T') :
    iterAlloc N T ≤ iterAlloc N' T' := by
  unfold iterAlloc
  omega

/-- `time` is monotone. -/
theorem time_mono (CM : MembershipCode O) {N N' n n' T T' : ℕ} (hN : N ≤ N') (hn : n ≤ n')
    (hT : T ≤ T') : time CM N n T ≤ time CM N' n' T' := by
  unfold time
  have := iterTime_mono hN hT
  have := PruneNodeW.time_mono CM hN hT
  have : PermInv.time N ≤ PermInv.time N' := by unfold PermInv.time; omega
  have : n * (iterTime N T + 2) ≤ n' * (iterTime N' T' + 2) := Nat.mul_le_mul hn (by omega)
  omega

/-- `alloc` is monotone. -/
theorem alloc_mono (CM : MembershipCode O) {N N' n n' T T' : ℕ} (hN : N ≤ N') (hn : n ≤ n')
    (hT : T ≤ T') : alloc CM N n T ≤ alloc CM N' n' T' := by
  unfold alloc
  have h₁ := iterAlloc_mono hN hT
  have := PruneNodeW.alloc_mono CM hN hT
  have : PermInv.alloc N ≤ PermInv.alloc N' := by unfold PermInv.alloc; omega
  have : n * iterAlloc N T ≤ n' * iterAlloc N' T' := Nat.mul_le_mul hn h₁
  omega

end MergeConsW

/-! ### `MergeW` -/

namespace MergeW

open Algorithm.PermGroup

variable {O : MembershipOracle}

/-- The size of the bank of `MergeConsW` (also used by `MergeNilW`). -/
abbrev bk (C : MembershipCode O) : ℕ := 34 + MergeConsW.bk C

/-- Input: the address of the list `l` (`LCosetListAt`; preserved). -/
abbrev pl {M : ℕ} : Fin (8 + M) := ⟨0, by omega⟩
/-- Input: the degree `N` (preserved). -/
abbrev nn {M : ℕ} : Fin (8 + M) := ⟨1, by omega⟩
/-- Holds `radix w` (preserved). -/
abbrev beta {M : ℕ} : Fin (8 + M) := ⟨2, by omega⟩
/-- Holds `w / 2` (preserved). -/
abbrev half {M : ℕ} : Fin (8 + M) := ⟨3, by omega⟩
/-- The frontier. -/
abbrev frontier {M : ℕ} : Fin (8 + M) := ⟨4, by omega⟩
/-- Output: the address of the coset node of `merge O l`. -/
abbrev res {M : ℕ} : Fin (8 + M) := ⟨5, by omega⟩
/-- The length of `l`. -/
abbrev len {M : ℕ} : Fin (8 + M) := ⟨6, by omega⟩
/-- Constant zero. -/
abbrev zero {M : ℕ} : Fin (8 + M) := ⟨7, by omega⟩

/-- The shared bank of `MergeNilW` and `MergeConsW`: register `k` is register `8 + k`. -/
def abank (C : MembershipCode O) {k : ℕ} (hk : k ≤ bk C) (i : Fin k) : Fin (8 + bk C) :=
  ⟨8 + i.val, by have := i.2; omega⟩

theorem le_nil (C : MembershipCode O) : 20 ≤ bk C := by unfold bk; omega

/-- `MergeNilW` in the shared bank. -/
abbrev ebank (C : MembershipCode O) : Fin 20 → Fin (8 + bk C) := abank C (le_nil C)
/-- `MergeConsW` in the shared bank. -/
abbrev cbank (C : MembershipCode O) : Fin (34 + MergeConsW.bk C) → Fin (8 + bk C) :=
  abank C le_rfl

section Roles

variable {C : MembershipCode O}

/-- Bank register `MergeNilW.nn`. -/
abbrev eN : Fin (8 + bk C) := ebank C MergeNilW.nn
/-- Bank register `MergeNilW.frontier`. -/
abbrev eFr : Fin (8 + bk C) := ebank C MergeNilW.frontier
/-- Bank register `MergeNilW.res`. -/
abbrev eRes : Fin (8 + bk C) := ebank C MergeNilW.res
/-- Bank register `MergeConsW.pl`. -/
abbrev cPl : Fin (8 + bk C) := cbank C MergeConsW.pl
/-- Bank register `MergeConsW.beta`. -/
abbrev cBeta : Fin (8 + bk C) := cbank C MergeConsW.beta
/-- Bank register `MergeConsW.half`. -/
abbrev cHalf : Fin (8 + bk C) := cbank C MergeConsW.half
/-- Bank register `MergeConsW.frontier`. -/
abbrev cFr : Fin (8 + bk C) := cbank C MergeConsW.frontier
/-- Bank register `MergeConsW.res`. -/
abbrev cRes : Fin (8 + bk C) := cbank C MergeConsW.res

end Roles

/-- `MergeNilW` in its bank. -/
def nilCode (C : MembershipCode O) : Code .standard (8 + bk C) := MergeNilW.program.rename (ebank C)
/-- `MergeConsW` in its bank. -/
def consCode (C : MembershipCode O) : Code .standard (8 + bk C) :=
  (MergeConsW.program C).rename (cbank C)

/-- **`merge O l`**: `MergeNilW` for the empty list, `MergeConsW` otherwise. -/
def program (C : MembershipCode O) : Code .standard (8 + bk C) := ram[
  zero ← #0; len ← *pl;
  if len = zero then [ eN ← nn; eFr ← frontier; ⟪nilCode C⟫; res ← eRes; frontier ← eFr ]
  else [ cPl ← pl; cBeta ← beta; cHalf ← half; cFr ← frontier; ⟪consCode C⟫; res ← cRes;
    frontier ← cFr ] ]

/-- The instruction bound for degree `N`, `n` cosets, at most `T` generators in total. -/
def time (C : MembershipCode O) (N n T : ℕ) : ℕ :=
  MergeNilW.time N + MergeConsW.time C N n T + 20

/-- The cells used above the frontier. -/
def alloc (C : MembershipCode O) (N n T : ℕ) : ℕ :=
  MergeNilW.alloc N + MergeConsW.alloc C N n T

theorem abank_injective (C : MembershipCode O) {k : ℕ} (hk : k ≤ bk C) :
    (abank C hk).Injective := by
  intro a b e
  have := congrArg Fin.val e
  simp only [abank] at this
  exact Fin.ext (by omega)

theorem abank_ne (C : MembershipCode O) {k : ℕ} (hk : k ≤ bk C) (i : Fin k) (r : Fin (8 + bk C))
    (hr : r.val < 8) : abank C hk i ≠ r := by
  intro e
  have := congrArg Fin.val e
  simp only [abank] at this
  omega

/-- The input roles of `MergeConsW` are distinct registers. -/
theorem croles (C : MembershipCode O) :
    (cPl (C := C)) ≠ cBeta ∧ (cPl (C := C)) ≠ cHalf ∧ (cPl (C := C)) ≠ cFr ∧
      (cBeta (C := C)) ≠ cHalf ∧ (cBeta (C := C)) ≠ cFr ∧ (cHalf (C := C)) ≠ cFr := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · intro e
    have h := congrArg Fin.val e
    simp [abank] at h

theorem eroles (C : MembershipCode O) : (eN (C := C)) ≠ eFr := by
  intro e
  have h := congrArg Fin.val e
  simp [abank] at h

set_option maxHeartbeats 1000000 in
/-- **The smallest labeling coset containing given ones, on the word RAM** (refines `merge`).
With a list `l` of labeling cosets at `pl` (`LCosetListAt`, degree `N` in `nn`) below the frontier
`f`, `|l| ≤ n + 1`, a bound `T ≥ Σ_{c ∈ l} (|c.2| + 1)`, `radix w` in `beta`, `w / 2` in `half`, and
`f + alloc C N n T` fitting a word, the program writes the coset node of `merge O l` (`LCosetAt`)
at the address in `res` (at least `f`), within `time C N n T` instructions. The frontier ends in
`[f, f + alloc C N n T]`; memory below `f` and the input registers are unchanged. -/
theorem exec (CM : MembershipCode O) {w : ℕ} (hw : 2 ≤ w) (x : Data (8 + bk CM)) {N f n T : ℕ}
    {l : List (LCoset N)} (hf : x.regs frontier = f) (hn : x.regs nn = N)
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hl : LCosetListAt w x.mem (x.regs pl) l f) (hln : l.length ≤ n + 1)
    (hT : (l.map fun c => c.2.length + 1).sum ≤ T) (hfit : Fits w (f + alloc CM N n T)) :
    ∃ y, ExecWithin w (program CM) x y (time CM N n T) ∧ f ≤ y.regs res ∧
      LCosetAt w y.mem (y.regs res) (merge O l) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc CM N n T ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs pl = x.regs pl ∧ y.regs nn = N ∧
      y.regs beta = radix w ∧ y.regs half = w / 2 := by
  obtain ⟨P, hP⟩ : ∃ p, x.regs pl = p := ⟨_, rfl⟩
  rw [hP] at hl
  have hal : alloc CM N n T = MergeNilW.alloc N + MergeConsW.alloc CM N n T := rfl
  have hlen := hl.2.1
  cases l with
  | nil =>
    have hz : x.mem P = 0 := by rw [hlen]; rfl
    have he := eroles CM
    unfold program
    wram_exec [hP, hz, hn, hf]
    refine WP.name fun z₁ hz₁ => ?_
    wram_call (MergeNilW.exec (z₁.comap (ebank CM)) (N := N) (f := f)
        (by show z₁.regs eFr = f; subst hz₁; wram_simp)
        (by show z₁.regs eN = N; subst hz₁; wram_simp)
        (hfit.of_le (by rw [hal]; omega)))
      renamed (abank_injective CM _) with u₁ ⟨⟨hlo₁, hnode₁, hfr₁, hmem₁, -⟩, hframe₁⟩
    have k₁ : ∀ i : Fin (8 + bk CM), i.val < 8 → u₁.regs i = z₁.regs i :=
      fun i hi => hframe₁ i fun k => abank_ne CM _ k i hi
    have u₁pl : u₁.regs pl = P := by rw [k₁ pl (by simp)]; subst hz₁; wram_simp [hP]
    have u₁nn : u₁.regs nn = N := by rw [k₁ nn (by simp)]; subst hz₁; wram_simp [hn]
    have u₁beta : u₁.regs beta = radix w := by
      rw [k₁ beta (by simp)]; subst hz₁; wram_simp [hbeta]
    have u₁half : u₁.regs half = w / 2 := by
      rw [k₁ half (by simp)]; subst hz₁; wram_simp [hhalf]
    wram_exec [hfr₁]
    refine ⟨by unfold time; omega, by wram_simp; omega, ?_, by wram_simp; omega,
      by wram_simp; rw [hal]; omega, fun a ha => ?_, by wram_simp [u₁pl]; exact hP.symm,
      by wram_simp [u₁nn], by wram_simp [u₁beta], by wram_simp [u₁half]⟩
    · wram_simp
      rw [← hfr₁]
      exact hnode₁
    · wram_simp
      rw [hmem₁ a ha]
      subst hz₁
      rfl
  | cons c rest =>
    have hnz : x.mem P = rest.length + 1 := by rw [hlen]; rfl
    have hT' : (mergeGens (c :: rest)).length ≤ T := (length_mergeGens_le _).trans hT
    have hrn : rest.length ≤ n := by simp at hln; omega
    have hCA := MergeConsW.alloc_mono CM (le_refl N) hrn (le_refl T)
    have hCT := MergeConsW.time_mono CM (le_refl N) hrn (le_refl T)
    obtain ⟨c₁, c₂, c₃, c₄, c₅, c₆⟩ := croles CM
    unfold program
    wram_exec [hP, hnz, hbeta, hhalf, hf]
    refine WP.name fun z₁ hz₁ => ?_
    have em₁ : z₁.mem = x.mem := by subst hz₁; rfl
    wram_call (MergeConsW.exec CM hw (z₁.comap (cbank CM)) (N := N) (f := f) (T := T) (c := c)
        (rest := rest)
        (by show z₁.regs cFr = f; subst hz₁; wram_simp)
        (by show z₁.regs cBeta = radix w; subst hz₁; wram_simp)
        (by show z₁.regs cHalf = w / 2; subst hz₁; wram_simp)
        (by show LCosetListAt w z₁.mem (z₁.regs cPl) (c :: rest) f; rw [em₁]; subst hz₁;
            wram_simp; exact hl)
        hT' (hfit.of_le (by rw [hal]; omega)))
      renamed (abank_injective CM _) with u₁ ⟨⟨hlo₁, hnode₁, hflo₁, hfhi₁, hmem₁, -, -, -⟩,
        hframe₁⟩
    have k₁ : ∀ i : Fin (8 + bk CM), i.val < 8 → u₁.regs i = z₁.regs i :=
      fun i hi => hframe₁ i fun k => abank_ne CM _ k i hi
    have u₁pl : u₁.regs pl = P := by rw [k₁ pl (by simp)]; subst hz₁; wram_simp [hP]
    have u₁nn : u₁.regs nn = N := by rw [k₁ nn (by simp)]; subst hz₁; wram_simp [hn]
    have u₁beta : u₁.regs beta = radix w := by
      rw [k₁ beta (by simp)]; subst hz₁; wram_simp [hbeta]
    have u₁half : u₁.regs half = w / 2 := by
      rw [k₁ half (by simp)]; subst hz₁; wram_simp [hhalf]
    have hfhi₁r : u₁.regs cFr ≤ f + MergeConsW.alloc CM N rest.length T := hfhi₁
    have hflo₁r : f ≤ u₁.regs cFr := hflo₁
    have hlo₁r : f ≤ u₁.regs cRes := hlo₁
    wram_exec
    refine ⟨by unfold time; omega, by wram_simp; omega, ?_, by wram_simp; omega,
      by wram_simp; rw [hal]; omega, fun a ha => ?_, by wram_simp [u₁pl]; exact hP.symm,
      by wram_simp [u₁nn], by wram_simp [u₁beta], by wram_simp [u₁half]⟩
    · wram_simp
      exact hnode₁
    · wram_simp
      rw [hmem₁ a ha, em₁]

/-- `MergeW.exec` for the program run on the registers chosen by an injective `g`. -/
theorem exec_rename (CM : MembershipCode O) {r' w : ℕ} (g : Fin (8 + bk CM) → Fin r')
    (hg : g.Injective) (hw : 2 ≤ w) (x : Data r') {N f n T : ℕ} {l : List (LCoset N)}
    (hf : x.regs (g frontier) = f) (hn : x.regs (g nn) = N) (hbeta : x.regs (g beta) = radix w)
    (hhalf : x.regs (g half) = w / 2) (hl : LCosetListAt w x.mem (x.regs (g pl)) l f)
    (hln : l.length ≤ n + 1) (hT : (l.map fun c => c.2.length + 1).sum ≤ T)
    (hfit : Fits w (f + alloc CM N n T)) :
    ∃ y, ExecWithin w ((program CM).rename g) x y (time CM N n T) ∧ f ≤ y.regs (g res) ∧
      LCosetAt w y.mem (y.regs (g res)) (merge O l) (y.regs (g frontier)) ∧
      f ≤ y.regs (g frontier) ∧ y.regs (g frontier) ≤ f + alloc CM N n T ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs (g pl) = x.regs (g pl) ∧ y.regs (g nn) = N ∧
      y.regs (g beta) = radix w ∧ y.regs (g half) = w / 2 ∧
      ∀ i, (∀ k, g k ≠ i) → y.regs i = x.regs i := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec CM hw (x.comap g) hf hn hbeta hhalf hl hln hT hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, hframe⟩

/-- `time` is monotone. -/
theorem time_mono (CM : MembershipCode O) {N N' n n' T T' : ℕ} (hN : N ≤ N') (hn : n ≤ n')
    (hT : T ≤ T') : time CM N n T ≤ time CM N' n' T' := by
  unfold time MergeNilW.time
  have := MergeConsW.time_mono CM hN hn hT
  have : PermOne.time N ≤ PermOne.time N' := by unfold PermOne.time; omega
  omega

/-- `alloc` is monotone. -/
theorem alloc_mono (CM : MembershipCode O) {N N' n n' T T' : ℕ} (hN : N ≤ N') (hn : n ≤ n')
    (hT : T ≤ T') : alloc CM N n T ≤ alloc CM N' n' T' := by
  unfold alloc MergeNilW.alloc
  have := MergeConsW.alloc_mono CM hN hn hT
  omega

end MergeW

end ShortestVectorLIP.WordRAM.SW19W
