import ShortestVectorLIP.WordRAM.IQS.CanonCyc
import ShortestVectorLIP.WordRAM.LinAlg.RatVec
import ShortestVectorLIP.WordRAM.LinAlg.RatSolve

/-!
# [IQS18] on the word RAM: representations of the cyclotomic layer

Stage S5.3 of milestone M8, the word-RAM implementation of the oracle `Algorithm.iqsShrunkSubspaceOracle`, which
replaces the cited result [FSG23] behind Lemma 7 of the paper. The rank tests of [IQS17] Algorithm 1 compute in
`ℚ(ζ_d)` on coordinate vectors `CycVec d = Fin φ(d) → ℚ` in the power basis (`IQS/Cyclotomic.lean`). This module fixes
their memory representations, on top of the rational vectors of `WordRAM/Numbers.lean`. It proves no numbered lemma of
the paper.

All data are persistent: a structure valid below a bound `f` stays valid as long as memory below `f` is unchanged
(`mono_mem`) and when the bound is raised (`mono`).

## Representations

* `CycVecAt`: a coordinate vector `v : CycVec d` as the rational vector of its `φ(d)` coordinates (`VecAt`).
* `ZTabAt w m p d f`: the table of the powers of `ζ_d`: the cells `p` and `p + 1` hold `d` and `φ(d)`, and the cell
  `p + 2 + s` (`s < d`) a pointer to the coordinate vector of `ζ_d^s` (`CycVecAt (cycZetaPow d s)`). Every power of
  `ζ_d` is a row of the table after reducing the exponent modulo `d` (`cycZetaPow_mod`).
* `CycMatAt`: a matrix `E : Matrix (Fin R) (Fin C) (CycVec d)`: the cells `p, p + 1, p + 2` hold `R`, `C` and `φ(d)`,
  and the cell `p + 3 + (r C + c)` a pointer to the coordinate vector of `E r c` (row-major). Matrices over enumerated
  index types are stored through the enumerations, as in `FMatAt`.

## The flat block regular representation

`flatRegRep E : Matrix (Fin (R φ(d))) (Fin (C φ(d))) ℚ` is the block regular representation of `E` with the rows
`(r, i)` and the columns `(c, j)` flattened lexicographically to `r φ(d) + i` and `c φ(d) + j` (`Fin.divNat`,
`Fin.modNat`): its entry is coordinate `i` of `E r c · ζ_d^j`, the rotation `cycRot (E r c) j` (`flatRegRep_apply`,
`flatRegRep_eq_submatrix`).
-/

namespace ShortestVectorLIP.WordRAM.IqsW

open Cslib.WordRAM ShortestVectorLIP.ShrunkSubspace

/-! ### Coordinate vectors -/

/-- A coordinate vector `v : CycVec d` of `ℚ(ζ_d)` at `p`: the rational vector of its `φ(d)` coordinates. -/
abbrev CycVecAt (w : ℕ) (m : ℕ → ℕ) (p : ℕ) {d : ℕ} (v : CycVec d) (f : ℕ) : Prop :=
  VecAt w m p v f

/-! ### The table of the powers of `ζ_d` -/

section ZTab

variable {w : ℕ} {m m' : ℕ → ℕ} {f : ℕ}

/-- **The table of the powers of `ζ_d`** at `p`: the cells `p` and `p + 1` hold `d` and `φ(d)`, and the cell
`p + 2 + s` (`s < d`) a pointer to the coordinate vector of `ζ_d^s` (`CycVecAt (cycZetaPow d s)`); all cells below
`f`. -/
def ZTabAt (w : ℕ) (m : ℕ → ℕ) (p d f : ℕ) : Prop :=
  p + 1 + d < f ∧ m p = d ∧ m (p + 1) = d.totient ∧
    ∀ s < d, CycVecAt w m (m (p + 2 + s)) (cycZetaPow d s) f

/-- **Frame.** -/
theorem ZTabAt.mono_mem {p d : ℕ} (h : ZTabAt w m p d f) (hm : ∀ a < f, m' a = m a) : ZTabAt w m' p d f := by
  obtain ⟨hp, hd, hφ, hZ⟩ := h
  refine ⟨hp, by rw [hm p (by omega), hd], by rw [hm (p + 1) (by omega), hφ], fun s hs => ?_⟩
  rw [hm (p + 2 + s) (by omega)]
  exact VecAt.mono_mem (hZ s hs) hm

/-- Raising the bound keeps the table valid. -/
theorem ZTabAt.mono {p d f' : ℕ} (h : ZTabAt w m p d f) (hf : f ≤ f') : ZTabAt w m p d f' :=
  ⟨by have := h.1; omega, h.2.1, h.2.2.1, fun s hs => RatVec.vecAt_mono (h.2.2.2 s hs) hf⟩

/-- The row `s` of the table. -/
theorem ZTabAt.row {p d : ℕ} (h : ZTabAt w m p d f) {s : ℕ} (hs : s < d) :
    CycVecAt w m (m (p + 2 + s)) (cycZetaPow d s) f :=
  h.2.2.2 s hs

/-- Every power of `ζ_d` is a row of the table, after reducing the exponent modulo `d`. -/
theorem ZTabAt.row_mod {p d : ℕ} [NeZero d] (h : ZTabAt w m p d f) (s : ℕ) :
    CycVecAt w m (m (p + 2 + s % d)) (cycZetaPow d s) f := by
  rw [cycZetaPow_mod d s]
  exact h.row (Nat.mod_lt s (NeZero.pos d))

end ZTab

/-! ### Matrices over `ℚ(ζ_d)` -/

section CycMat

variable {w : ℕ} {m m' : ℕ → ℕ} {f : ℕ}

/-- **A matrix over `ℚ(ζ_d)`** `E : Matrix (Fin R) (Fin C) (CycVec d)` at `p`: the cells `p, p + 1, p + 2` hold `R`,
`C` and `φ(d)`, and the cell `p + 3 + (r C + c)` a pointer to the coordinate vector of `E r c` (row-major), all below
`f`. -/
def CycMatAt (w : ℕ) (m : ℕ → ℕ) (p : ℕ) {d R C : ℕ} (E : Matrix (Fin R) (Fin C) (CycVec d)) (f : ℕ) : Prop :=
  p + 2 + R * C < f ∧ m p = R ∧ m (p + 1) = C ∧ m (p + 2) = d.totient ∧
    ∀ (r : Fin R) (c : Fin C), CycVecAt w m (m (p + 3 + (r * C + c))) (E r c) f

/-- The flat index `r C + c` of an entry is below `R C`. -/
theorem flat_index_lt {R C : ℕ} (r : Fin R) (c : Fin C) : (r : ℕ) * C + c < R * C := by
  have h1 : (r : ℕ) * C + C ≤ R * C := by
    have := Nat.mul_le_mul_right C (Nat.succ_le_of_lt r.2)
    rwa [Nat.succ_mul] at this
  have := c.2
  omega

/-- **Frame.** -/
theorem CycMatAt.mono_mem {p d R C : ℕ} {E : Matrix (Fin R) (Fin C) (CycVec d)} (h : CycMatAt w m p E f)
    (hm : ∀ a < f, m' a = m a) : CycMatAt w m' p E f := by
  obtain ⟨hp, hR, hC, hφ, hE⟩ := h
  refine ⟨hp, by rw [hm p (by omega), hR], by rw [hm (p + 1) (by omega), hC],
    by rw [hm (p + 2) (by omega), hφ], fun r c => ?_⟩
  rw [hm (p + 3 + (r * C + c)) (by have := flat_index_lt r c; omega)]
  exact VecAt.mono_mem (hE r c) hm

/-- Raising the bound keeps the matrix valid. -/
theorem CycMatAt.mono {p d R C f' : ℕ} {E : Matrix (Fin R) (Fin C) (CycVec d)} (h : CycMatAt w m p E f)
    (hf : f ≤ f') : CycMatAt w m p E f' :=
  ⟨by have := h.1; omega, h.2.1, h.2.2.1, h.2.2.2.1, fun r c => RatVec.vecAt_mono (h.2.2.2.2 r c) hf⟩

/-- The entry `(r, c)` of the matrix. -/
theorem CycMatAt.entry {p d R C : ℕ} {E : Matrix (Fin R) (Fin C) (CycVec d)} (h : CycMatAt w m p E f)
    (r : Fin R) (c : Fin C) : CycVecAt w m (m (p + 3 + (r * C + c))) (E r c) f :=
  h.2.2.2.2 r c

/-- **The representation determines the matrix.** -/
theorem CycMatAt.unique {p d R C f' : ℕ} {E E' : Matrix (Fin R) (Fin C) (CycVec d)} (h : CycMatAt w m p E f)
    (h' : CycMatAt w m p E' f') : E = E' := by
  funext r c i
  exact RatAt.unique ((h.entry r c).2.2 i) ((h'.entry r c).2.2 i)

end CycMat

/-! ### The flat block regular representation -/

section FlatRegRep

variable {d R C : ℕ}

/-- **The flat block regular representation** of `E : Matrix (Fin R) (Fin C) (CycVec d)`: rows `r φ(d) + i`, columns
`c φ(d) + j`, entry coordinate `i` of the rotation `cycRot (E r c) j` (that is, of `E r c · ζ_d^j`). -/
def flatRegRep (E : Matrix (Fin R) (Fin C) (CycVec d)) : Matrix (Fin (R * d.totient)) (Fin (C * d.totient)) ℚ :=
  fun r c => cycRot (E r.divNat c.divNat) (c.modNat : ℕ) r.modNat

/-- The entries of the flat block regular representation. -/
theorem flatRegRep_apply (E : Matrix (Fin R) (Fin C) (CycVec d)) (r : Fin (R * d.totient))
    (c : Fin (C * d.totient)) : flatRegRep E r c = cycRot (E r.divNat c.divNat) (c.modNat : ℕ) r.modNat :=
  rfl

/-- **The flat block regular representation is the block regular representation**, flattened lexicographically. -/
theorem flatRegRep_eq_submatrix [NeZero d] (E : Matrix (Fin R) (Fin C) (CycVec d)) :
    flatRegRep E = (blockRegRep E).submatrix finProdFinEquiv.symm finProdFinEquiv.symm := by
  funext r c
  rw [flatRegRep_apply, Matrix.submatrix_apply, blockRegRep_apply]
  rfl

end FlatRegRep

end ShortestVectorLIP.WordRAM.IqsW
