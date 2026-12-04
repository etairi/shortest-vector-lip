import ShortestVectorLIP.WordRAM.Bab16.AMSize
import ShortestVectorLIP.WordRAM.Numbers

/-!
# [Bab16], route A, stage 2: the word-RAM representation of abstract-machine configurations

Stage 2 of the verified compiler (`docs/notes/Bab16-comp-handoff.md`, §3) runs the abstract
machine of `ShortestVectorLIP/WordRAM/Bab16/AM.lean` on our word RAM. This file fixes the register
file and how values, environments, call stacks and configurations are stored in memory. No
numbered lemma of the paper corresponds to this file; it serves the removal of the cited algorithm
[Bab16] (Shell step 1 of `spherical.tex`).

## Registers

The program has `R = 48` registers. The bank `0, …, 15` is scratch for the multi-word routines of
`ShortestVectorLIP/WordRAM/Bignum/` (run there with `natBank`), and the registers from `16` on
are ours: the label `pcR`, the environment `envR`, the accumulator `accR`, the call stack `stkR`,
the frontier, the radix `beta`, `half` (`w / 2`, kept for the contract), the halting label
`hltR`, the two input pointers `inA`, `inB`, the output `flag`, the two argument registers `a0`,
`a1`, the constants `one`, `zero`, and scratch `t0, …`.

## Values (write-once memory)

Every value of the abstract machine is a word: `unit` any word, `bool` the word `0` or `1`, and
otherwise a pointer to cells below the frontier `f` (`ValAt`):
* `nat`: a canonical block (`NatAt`);
* `prod a b`: `[→a, →b]`;
* `list a`: `[0]` for `[]`, `[1, →x, →xs]` for `x :: xs` (`ListRep`);
* `array a`: `[size, →e₀, …]`;
* `option a`: `[0]` for `none`, `[1, →v]` for `some v`.

Environments are cells `[→value, →parent]` ending in the null pointer `0` (`EnvRep`); call stacks
are cells `[return label, →environment, →next]` (`StkRep`). Memory is only ever written at or
above the frontier, so representations stay valid as the frontier grows (`ValAt.mono`,
`EnvRep.mono`, `StkRep.mono`; and `Grows`, the frame relation between two data).
-/

namespace ShortestVectorLIP.WordRAM.Bab16

open Cslib.WordRAM Cslib.WordRAM.Multiword GraphIso.Cost

/-! ### Registers -/

/-- The number of registers. -/
abbrev R : ℕ := 48

/-- The label of the next abstract-machine instruction. -/
abbrev pcR : Fin R := 16
/-- The environment pointer. -/
abbrev envR : Fin R := 17
/-- The accumulator (a value word). -/
abbrev accR : Fin R := 18
/-- The call-stack pointer. -/
abbrev stkR : Fin R := 19
/-- The frontier: the first free address. -/
abbrev frontier : Fin R := 20
/-- The radix `radix w`. -/
abbrev beta : Fin R := 21
/-- `w / 2`, kept for the contract. -/
abbrev half : Fin R := 22
/-- The halting label. -/
abbrev hltR : Fin R := 23
/-- Input: the first graph. -/
abbrev inA : Fin R := 24
/-- Input: the second graph. -/
abbrev inB : Fin R := 25
/-- Output: the flag. -/
abbrev flag : Fin R := 26
/-- The first argument of a primitive. -/
abbrev a0 : Fin R := 27
/-- The second argument of a primitive. -/
abbrev a1 : Fin R := 28
/-- Constant one. -/
abbrev one : Fin R := 29
/-- Constant zero. -/
abbrev zero : Fin R := 30
/-- Scratch. -/
abbrev t0 : Fin R := 31
/-- Scratch. -/
abbrev t1 : Fin R := 32
/-- Scratch. -/
abbrev t2 : Fin R := 33
/-- Scratch. -/
abbrev t3 : Fin R := 34
/-- Scratch. -/
abbrev t4 : Fin R := 35
/-- Scratch. -/
abbrev t5 : Fin R := 36
/-- Scratch. -/
abbrev t6 : Fin R := 37
/-- Scratch. -/
abbrev t7 : Fin R := 38
/-- Scratch. -/
abbrev t8 : Fin R := 39
/-- Scratch. -/
abbrev t9 : Fin R := 40
/-- Scratch: the dispatch constant. -/
abbrev tD : Fin R := 41

/-- The registers every instruction code keeps. -/
def keepRegs : List (Fin R) := [pcR, envR, stkR, beta, half, hltR, inA, inB, flag, one, zero]

/-! ### Values -/

/-- A list of elements, each represented by `P`, as tagged cons cells below `f`: `[0]` for the
empty list and `[1, →x, →xs]` for `x :: xs`. -/
def ListRep {α : Type} (m : ℕ → ℕ) (f : ℕ) (P : α → ℕ → Prop) : List α → ℕ → Prop
  | [], p => p < f ∧ m p = 0
  | x :: xs, p => p + 3 ≤ f ∧ m p = 1 ∧ P x (m (p + 1)) ∧ ListRep m f P xs (m (p + 2))

/-- **The representation of values**: the value `v` of type `t` is the word `p`, with all cells it
reaches in `m` below `f`. -/
def ValAt (w : ℕ) (m : ℕ → ℕ) (f : ℕ) : (t : Ty) → t.denote → ℕ → Prop
  | .unit, _, _ => True
  | .bool, b, p => p = b.toNat
  | .nat, n, p => NatAt w m p n f
  | .prod a b, v, p => p + 2 ≤ f ∧ ValAt w m f a v.1 (m p) ∧ ValAt w m f b v.2 (m (p + 1))
  | .list a, l, p => ListRep m f (ValAt w m f a) l p
  | .array a, arr, p => p + 1 + arr.size ≤ f ∧ m p = arr.size ∧
      ∀ (i : ℕ) (h : i < arr.size), ValAt w m f a arr[i] (m (p + 1 + i))
  | .option _, none, p => p < f ∧ m p = 0
  | .option a, some v, p => p + 2 ≤ f ∧ m p = 1 ∧ ValAt w m f a v (m (p + 1))

/-- **Frame** for lists. -/
theorem ListRep.mono {α : Type} {m m' : ℕ → ℕ} {f f' : ℕ} {P P' : α → ℕ → Prop}
    (hm : ∀ a < f, m' a = m a) (hf : f ≤ f') (hP : ∀ x q, P x q → P' x q) :
    ∀ (l : List α) (p : ℕ), ListRep m f P l p → ListRep m' f' P' l p
  | [], p, ⟨hp, h0⟩ => ⟨by omega, by rw [hm p hp, h0]⟩
  | x :: xs, p, ⟨hp, h1, hx, hxs⟩ => by
    refine ⟨by omega, by rw [hm p (by omega), h1], ?_, ?_⟩
    · rw [hm (p + 1) (by omega)]
      exact hP x _ hx
    · rw [hm (p + 2) (by omega)]
      exact ListRep.mono hm hf hP xs _ hxs

/-- **Frame** for values: a representation stays valid when memory below `f` is unchanged and
the bound grows. -/
theorem ValAt.mono {w : ℕ} {m m' : ℕ → ℕ} {f f' : ℕ} (hm : ∀ a < f, m' a = m a) (hf : f ≤ f') :
    ∀ (t : Ty) (v : t.denote) (p : ℕ), ValAt w m f t v p → ValAt w m' f' t v p
  | .unit, _, _, _ => trivial
  | .bool, _, _, h => h
  | .nat, _, _, h => (NatAt.mono_mem h hm).mono hf
  | .prod a b, v, p, ⟨hp, h1, h2⟩ => by
    refine ⟨by omega, ?_, ?_⟩
    · rw [hm p (by omega)]
      exact ValAt.mono hm hf a v.1 _ h1
    · rw [hm (p + 1) (by omega)]
      exact ValAt.mono hm hf b v.2 _ h2
  | .list a, l, p, h => ListRep.mono hm hf (fun x q hx => ValAt.mono hm hf a x q hx) l p h
  | .array a, arr, p, ⟨hp, hs, he⟩ => by
    refine ⟨by omega, by rw [hm p (by omega), hs], fun i hi => ?_⟩
    rw [hm (p + 1 + i) (by omega)]
    exact ValAt.mono hm hf a _ _ (he i hi)
  | .option _, none, p, ⟨hp, h0⟩ => ⟨by omega, by rw [hm p hp, h0]⟩
  | .option a, some v, p, ⟨hp, h1, hv⟩ => by
    refine ⟨by omega, by rw [hm p (by omega), h1], ?_⟩
    rw [hm (p + 1) (by omega)]
    exact ValAt.mono hm hf a v _ hv

/-! ### Environments, stacks and configurations -/

/-- An environment as cells `[→value, →parent]` below `f`, ending in the null pointer `0`. -/
def EnvRep (w : ℕ) (m : ℕ → ℕ) (f : ℕ) : List AMVal → ℕ → Prop
  | [], p => p = 0
  | v :: vs, p => 0 < p ∧ p + 2 ≤ f ∧ ValAt w m f v.1 v.2 (m p) ∧ EnvRep w m f vs (m (p + 1))

/-- A call stack as cells `[return label, →environment, →next]` below `f`. -/
def StkRep (w : ℕ) (m : ℕ → ℕ) (f : ℕ) : List (ℕ × List AMVal) → ℕ → Prop
  | [], _ => True
  | fr :: s, p => p + 3 ≤ f ∧ m p = fr.1 ∧ EnvRep w m f fr.2 (m (p + 1)) ∧
      StkRep w m f s (m (p + 2))

/-- **Frame** for environments. -/
theorem EnvRep.mono {w : ℕ} {m m' : ℕ → ℕ} {f f' : ℕ} (hm : ∀ a < f, m' a = m a) (hf : f ≤ f') :
    ∀ (env : List AMVal) (p : ℕ), EnvRep w m f env p → EnvRep w m' f' env p
  | [], _, h => h
  | v :: vs, p, ⟨h0, hp, hv, hvs⟩ => by
    refine ⟨h0, by omega, ?_, ?_⟩
    · rw [hm p (by omega)]
      exact ValAt.mono hm hf _ _ _ hv
    · rw [hm (p + 1) (by omega)]
      exact EnvRep.mono hm hf vs _ hvs

/-- **Frame** for call stacks. -/
theorem StkRep.mono {w : ℕ} {m m' : ℕ → ℕ} {f f' : ℕ} (hm : ∀ a < f, m' a = m a) (hf : f ≤ f') :
    ∀ (s : List (ℕ × List AMVal)) (p : ℕ), StkRep w m f s p → StkRep w m' f' s p
  | [], _, _ => trivial
  | fr :: s, p, ⟨hp, hl, he, hs⟩ => by
    refine ⟨by omega, by rw [hm p (by omega), hl], ?_, ?_⟩
    · rw [hm (p + 1) (by omega)]
      exact EnvRep.mono hm hf _ _ he
    · rw [hm (p + 2) (by omega)]
      exact StkRep.mono hm hf s _ hs

/-- **The representation of a configuration** in the data `x`: the label in `pcR`, the
environment at `envR`, the accumulator in `accR` and the call stack at `stkR`, all below the
frontier. -/
def CfgRep (w : ℕ) (x : Data R) (c : Cfg) : Prop :=
  x.regs pcR = c.pc ∧ EnvRep w x.mem (x.regs frontier) c.env (x.regs envR) ∧
    ValAt w x.mem (x.regs frontier) c.acc.1 c.acc.2 (x.regs accR) ∧
    StkRep w x.mem (x.regs frontier) c.stk (x.regs stkR)

/-- The constant registers: the radix, `one`, `zero`, and a positive frontier (so that no cell
is at the null address `0`). -/
def Glob (w : ℕ) (x : Data R) : Prop :=
  x.regs beta = radix w ∧ x.regs one = 1 ∧ x.regs zero = 0 ∧ 0 < x.regs frontier

/-! ### Growth -/

/-- **`y` grows `x` within `T`**: the frontier moves forward by at most `T`, memory below the old
frontier is unchanged, and the registers of `keepRegs` keep their values. -/
def Grows (x y : Data R) (T : ℕ) : Prop :=
  x.regs frontier ≤ y.regs frontier ∧ y.regs frontier ≤ x.regs frontier + T ∧
    (∀ a < x.regs frontier, y.mem a = x.mem a) ∧ ∀ j ∈ keepRegs, y.regs j = x.regs j

namespace Grows

variable {x y z : Data R} {T T' : ℕ}

theorem refl (x : Data R) : Grows x x 0 :=
  ⟨le_rfl, by omega, fun _ _ => rfl, fun _ _ => rfl⟩

theorem mono (h : Grows x y T) (hT : T ≤ T') : Grows x y T' :=
  ⟨h.1, by have := h.2.1; omega, h.2.2.1, h.2.2.2⟩

theorem trans (h : Grows x y T) (h' : Grows y z T') : Grows x z (T + T') := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨h1', h2', h3', h4'⟩ := h'
  refine ⟨by omega, by omega, fun a ha => ?_, fun j hj => ?_⟩
  · rw [h3' a (by omega), h3 a ha]
  · rw [h4' j hj, h4 j hj]

theorem keep (h : Grows x y T) {j : Fin R} (hj : j ∈ keepRegs := by decide) :
    y.regs j = x.regs j :=
  h.2.2.2 j hj

theorem glob {w : ℕ} (h : Grows x y T) (hx : Glob w x) : Glob w y := by
  obtain ⟨hb, ho, hz, hf⟩ := hx
  exact ⟨by rw [h.keep, hb], by rw [h.keep, ho], by rw [h.keep, hz], by have := h.1; omega⟩

theorem valAt {w : ℕ} (h : Grows x y T) {t : Ty} {v : t.denote} {p : ℕ}
    (hv : ValAt w x.mem (x.regs frontier) t v p) : ValAt w y.mem (y.regs frontier) t v p :=
  ValAt.mono h.2.2.1 h.1 t v p hv

theorem envRep {w : ℕ} (h : Grows x y T) {env : List AMVal} {p : ℕ}
    (hv : EnvRep w x.mem (x.regs frontier) env p) : EnvRep w y.mem (y.regs frontier) env p :=
  EnvRep.mono h.2.2.1 h.1 env p hv

theorem stkRep {w : ℕ} (h : Grows x y T) {s : List (ℕ × List AMVal)} {p : ℕ}
    (hv : StkRep w x.mem (x.regs frontier) s p) : StkRep w y.mem (y.regs frontier) s p :=
  StkRep.mono h.2.2.1 h.1 s p hv

end Grows

/-- A program that writes no register of `keepRegs`. -/
def KeepsAll (c : Code .standard R) : Prop := ∀ j ∈ keepRegs, c.Preserves j

instance (c : Code .standard R) : Decidable (KeepsAll c) :=
  @List.decidableBAll _ (fun j => c.Preserves j) (fun j => Code.decidablePreserves j c) keepRegs

/-- A run of a program that writes no register of `keepRegs` keeps them. -/
theorem ExecWithin.keepAll {w T : ℕ} {c : Code .standard R} {x y : Data R} (hc : KeepsAll c)
    (h : ExecWithin w c x y T) : ∀ j ∈ keepRegs, y.regs j = x.regs j :=
  fun j hj => h.regs_eq (hc j hj)

end ShortestVectorLIP.WordRAM.Bab16
