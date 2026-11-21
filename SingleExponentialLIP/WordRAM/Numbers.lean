import SingleExponentialLIP.WordRAM.Bignum.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.LinearAlgebra.Matrix.Defs

/-!
# Integers, rationals, vectors and matrices in word-RAM memory

The algorithm manipulates rational matrices (Gram matrices, bases, projectors) and integer
matrices (isometries). This module fixes their memory representation on top of the multi-word
natural numbers of `Bignum/Basic.lean`, following the allocation discipline: data structures are
never modified once written, so a structure that lies below the frontier stays valid as long as
memory below the frontier is unchanged (the frame lemmas `*.mono_mem`).

## Representation

* `NatAt w m p N f`: the canonical block of `N` at `p`, ending at or below `f`.
* `IntAt w m p z f`: cell `p` holds the sign (`1` for `z < 0`, else `0`), followed by the block of
  `|z|` at `p + 1`.
* `RatAt w m p q f`: cells `p` and `p + 1` hold pointers to the numerator (an integer) and to the
  denominator (a positive natural number) of `q` in lowest terms (`q.num`, `q.den`).
* `VecAt w m p v f`: cell `p` holds the length of `v`, and cell `p + 1 + i` a pointer to the
  rational `v i`.
* `MatAt w m p A f`: cells `p` and `p + 1` hold the numbers of rows and columns, and cell
  `p + 2 + (i * cols + j)` a pointer to the rational `A i j` (row-major).

Every predicate requires all cells it reads to lie below `f`.
-/

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM

/-- The canonical block of `N` at `p`, ending at or below `f`. -/
def NatAt (w : ℕ) (m : ℕ → ℕ) (p N f : ℕ) : Prop :=
  Holds w m p N ∧ blockEnd w p N ≤ f

/-- An integer at `p`: the sign cell, followed by the block of the magnitude. -/
def IntAt (w : ℕ) (m : ℕ → ℕ) (p : ℕ) (z : ℤ) (f : ℕ) : Prop :=
  m p = (if z < 0 then 1 else 0) ∧ NatAt w m (p + 1) z.natAbs f

/-- A rational at `p`: pointers to its numerator and to its denominator, in lowest terms. -/
def RatAt (w : ℕ) (m : ℕ → ℕ) (p : ℕ) (q : ℚ) (f : ℕ) : Prop :=
  p + 1 < f ∧ IntAt w m (m p) q.num f ∧ NatAt w m (m (p + 1)) q.den f

/-- A vector of rationals at `p`: its length, then pointers to its entries. -/
def VecAt (w : ℕ) (m : ℕ → ℕ) (p : ℕ) {k : ℕ} (v : Fin k → ℚ) (f : ℕ) : Prop :=
  p + k < f ∧ m p = k ∧ ∀ i : Fin k, RatAt w m (m (p + 1 + i)) (v i) f

/-- A matrix of rationals at `p`: its numbers of rows and columns, then pointers to its entries
in row-major order. -/
def MatAt (w : ℕ) (m : ℕ → ℕ) (p : ℕ) {k l : ℕ} (A : Matrix (Fin k) (Fin l) ℚ) (f : ℕ) : Prop :=
  p + 1 + k * l < f ∧ m p = k ∧ m (p + 1) = l ∧
    ∀ (i : Fin k) (j : Fin l), RatAt w m (m (p + 2 + (i * l + j))) (A i j) f

/-! ### Frame lemmas -/

section Frame

variable {w : ℕ} {m m' : ℕ → ℕ} {f : ℕ}

theorem NatAt.mono_mem {p N : ℕ} (h : NatAt w m p N f) (hm : ∀ a < f, m' a = m a) :
    NatAt w m' p N f :=
  ⟨h.1.of_eqOn fun a _ ha => hm a (lt_of_lt_of_le ha h.2), h.2⟩

theorem NatAt.lt {p N : ℕ} (h : NatAt w m p N f) : p < f := by
  have := h.2
  unfold blockEnd at this
  omega

theorem IntAt.mono_mem {p : ℕ} {z : ℤ} (h : IntAt w m p z f) (hm : ∀ a < f, m' a = m a) :
    IntAt w m' p z f := by
  refine ⟨?_, h.2.mono_mem hm⟩
  have hp : p < f := by have := h.2.lt; omega
  rw [hm p hp, h.1]

theorem IntAt.lt {p : ℕ} {z : ℤ} (h : IntAt w m p z f) : p < f := by
  have := h.2.lt
  omega

theorem RatAt.mono_mem {p : ℕ} {q : ℚ} (h : RatAt w m p q f) (hm : ∀ a < f, m' a = m a) :
    RatAt w m' p q f := by
  obtain ⟨hp, hnum, hden⟩ := h
  refine ⟨hp, ?_, ?_⟩
  · rw [hm p (by omega)]
    exact hnum.mono_mem hm
  · rw [hm (p + 1) hp]
    exact hden.mono_mem hm

theorem VecAt.mono_mem {p k : ℕ} {v : Fin k → ℚ} (h : VecAt w m p v f)
    (hm : ∀ a < f, m' a = m a) : VecAt w m' p v f := by
  obtain ⟨hp, hk, hv⟩ := h
  refine ⟨hp, by rw [hm p (by omega), hk], fun i => ?_⟩
  rw [hm (p + 1 + i) (by have := i.2; omega)]
  exact (hv i).mono_mem hm

theorem MatAt.mono_mem {p k l : ℕ} {A : Matrix (Fin k) (Fin l) ℚ} (h : MatAt w m p A f)
    (hm : ∀ a < f, m' a = m a) : MatAt w m' p A f := by
  obtain ⟨hp, hk, hl, hA⟩ := h
  have hidx : ∀ (i : Fin k) (j : Fin l), i * l + j < k * l := by
    intro i j
    have hi := i.2
    have hj := j.2
    nlinarith
  refine ⟨hp, by rw [hm p (by omega), hk], by rw [hm (p + 1) (by
    rcases Nat.eq_zero_or_pos (k * l) with h0 | h0
    · omega
    · omega), hl], fun i j => ?_⟩
  rw [hm (p + 2 + (i * l + j)) (by have := hidx i j; omega)]
  exact (hA i j).mono_mem hm

/-- Raising the bound keeps a structure valid. -/
theorem NatAt.mono {p N f' : ℕ} (h : NatAt w m p N f) (hf : f ≤ f') : NatAt w m p N f' :=
  ⟨h.1, h.2.trans hf⟩

theorem IntAt.mono {p : ℕ} {z : ℤ} {f' : ℕ} (h : IntAt w m p z f) (hf : f ≤ f') :
    IntAt w m p z f' :=
  ⟨h.1, h.2.mono hf⟩

theorem RatAt.mono {p : ℕ} {q : ℚ} {f' : ℕ} (h : RatAt w m p q f) (hf : f ≤ f') :
    RatAt w m p q f' :=
  ⟨by have := h.1; omega, h.2.1.mono hf, h.2.2.mono hf⟩

end Frame

end SingleExponentialLIP.WordRAM
