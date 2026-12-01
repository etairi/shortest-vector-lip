import ShortestVectorLIP.Algorithm.ShrunkIQS
import ShortestVectorLIP.WordRAM.LinAlg.RatVec
import ShortestVectorLIP.WordRAM.IQS.Layout

/-!
# [IQS18] on the word RAM, I: representations

The memory representations of the data of the word-RAM implementation of the [IQS18]-based
shrunk-subspace oracle (`Algorithm.iqsShrunkRun`, the function behind the cited result [FSG23] of
Lemma 7 of the paper). It proves no numbered lemma of the paper.

All data are persistent, as everywhere in `WordRAM/`: a structure is never modified once written,
every routine writes its results at the frontier, and a structure valid below a bound `f` stays
valid as long as memory below `f` is unchanged (`mono_mem`) and when the bound is raised
(`mono`). Every predicate keeps all the cells it reads below `f`, and the representation
determines the Level-F value (`unique`). Rationals are shared through pointers.

## Representations

Level-F index types other than `Fin k` carry a `FinEnum` instance; a value indexed by such a type
is stored through its enumeration `e = FinEnum.equiv`.

* `FVecAt`: `v : α → ℚ` as the vector `v ∘ e⁻¹` of length `card α` (`VecAt`).
* `FMatAt`: `M : Matrix α β ℚ` as the matrix `M (e⁻¹ ·) (e⁻¹ ·)` (`MatAt`).
* `FVecListAt`: a list of vectors `L : List (α → ℚ)` as the list of the vectors `L[i] ∘ e⁻¹`
  (`VecListAt`): order, duplicates and zero vectors are kept.
* `RatFamAt`: a family `X : Fin p → Matrix (Fin a) (Fin b) ℚ`: the cells `q, q + 1, q + 2` hold
  `p, a, b`, the cell `q + 3 + g` a pointer to the matrix `X g` (`MatAt`); the shape of
  `IntMatFamilyAt`.
* `StateAt`, `OptStateAt`, `RoundResAt`: a state `⟨d, X⟩` of the main loop (the cell `d` and a
  pointer to `RatFamAt X`), an optional state (a tag), and the result of a round (a tag).
* `MinorAt`: a minor `D : MinorData α β`: its size and pointers to the word arrays of its rows and
  columns through the enumerations. It is laid out like the cells `2, 3, 4` of a state of
  Bareiss–Jordan elimination, so the minor found by the Bareiss finder is a view of its final
  state (`MinorAt.of_bareissStateAt`).
* `A0DataAt`: the data of a matrix `A₀` used by the rank increment: pointers to the final state of
  the Bareiss finder, to `δ = bareiss.delta A₀`, to the adjugate of the maximal minor and to
  `bareiss.kerList A₀`.
* `CodeVecAt`: a code vector `c : Fin q → IqsCode q` on the trace of data reduction (every entry
  is `inl j` at position `j`, or `inr k` for a natural number `k`): the word `0` for `inl j` and
  `k + 1` for `inr k`.
* `MaskAt`, `IdxAt`, `FIdxAt`: word arrays of masks (`0`/`1`), of indices in `Fin n`, and of
  indices in an enumerated type (through the enumeration).
* `OptWindowAt`, `OptIdxPairAt`: an optional pair of index maps (a flag and two index arrays),
  for windows and for the minors of `iqsSizedMinor`.
* `IncResAt`: the result of the rank increment: tag `0` and a list of vectors, tag `1` and a
  matrix, or tag `2`.

The representations of the cyclotomic layer (coordinate vectors and matrices over `ℚ(ζ_d)` and the
table of `ζ_d`) are defined by that layer itself, in `WordRAM/IQS/Cyc*.lean`.

## Main results

* `mono_mem`, `mono` and `unique` for every representation.
* `MinorAt.of_bareissStateAt`: the minor of the Bareiss finder as a view of its final state.
* `FMatAt.iff_ratTableAt`, `FMatAt.iff_matAt_fin`, `FVecAt.iff_vecAt_fin`: through the layout lemmas of
  `Layout.lean`, a matrix over enumerated types is the table of the Bareiss finder, and `Fin`-indexed vectors and
  matrices are stored as themselves.
-/

namespace ShortestVectorLIP.WordRAM.IqsW

open Cslib.WordRAM ShortestVectorLIP.ShrunkSubspace

/-! ### Uniqueness for the existing representations -/

section Basic

variable {w : ℕ} {m : ℕ → ℕ}

/-- A vector cell stores at most one vector of a given length. -/
theorem vecAt_unique {p f f' k : ℕ} {v v' : Fin k → ℚ} (h : VecAt w m p v f)
    (h' : VecAt w m p v' f') : v = v' :=
  funext fun i => (h.2.2 i).unique (h'.2.2 i)

/-- A matrix cell stores at most one matrix of given dimensions. -/
theorem matAt_unique {p f f' k l : ℕ} {A A' : Matrix (Fin k) (Fin l) ℚ} (h : MatAt w m p A f)
    (h' : MatAt w m p A' f') : A = A' := by
  ext i j
  exact (h.2.2.2 i j).unique (h'.2.2.2 i j)

/-- A list-of-vectors cell stores at most one list of a given shape. -/
theorem vecListAt_unique {p f f' n k : ℕ} {V V' : Fin n → Fin k → ℚ} (h : VecListAt w m p V f)
    (h' : VecListAt w m p V' f') : V = V' :=
  funext fun j => vecAt_unique (h.2.2.2 j) (h'.2.2.2 j)

/-- Raising the bound keeps a list of vectors valid. -/
theorem vecListAt_mono {p f f' n k : ℕ} {V : Fin n → Fin k → ℚ} (h : VecListAt w m p V f)
    (hf : f ≤ f') : VecListAt w m p V f' :=
  ⟨by have := h.1; omega, h.2.1, h.2.2.1, fun j => (h.2.2.2 j).mono hf⟩

end Basic

/-! ### Vectors, matrices and lists over enumerated types -/

section Enum

variable {w : ℕ} {m m' : ℕ → ℕ} {f : ℕ} {α β : Type*} [FinEnum α] [FinEnum β]

/-- A vector `v : α → ℚ` over an enumerated type at `p`: the vector `v ∘ e⁻¹` of length
`card α` (`VecAt`), for the enumeration `e = FinEnum.equiv` of `α`. -/
def FVecAt (w : ℕ) (m : ℕ → ℕ) (p : ℕ) (v : α → ℚ) (f : ℕ) : Prop :=
  VecAt w m p (v ∘ FinEnum.equiv.symm) f

/-- A matrix `M : Matrix α β ℚ` over enumerated types at `p`: the matrix with entry
`M (e⁻¹ i) (e⁻¹ j)` in row `i` and column `j` (`MatAt`). -/
def FMatAt (w : ℕ) (m : ℕ → ℕ) (p : ℕ) (M : Matrix α β ℚ) (f : ℕ) : Prop :=
  MatAt w m p (M.submatrix FinEnum.equiv.symm FinEnum.equiv.symm) f

/-- A list `L` of vectors over an enumerated type at `p`: the list of the vectors `L[i] ∘ e⁻¹`
(`VecListAt`), in order, with duplicates and zero vectors. -/
def FVecListAt (w : ℕ) (m : ℕ → ℕ) (p : ℕ) (L : List (α → ℚ)) (f : ℕ) : Prop :=
  VecListAt w m p (fun i : Fin L.length => L.get i ∘ FinEnum.equiv.symm) f

/-- **Frame.** -/
theorem FVecAt.mono_mem {p : ℕ} {v : α → ℚ} (h : FVecAt w m p v f) (hm : ∀ a < f, m' a = m a) :
    FVecAt w m' p v f :=
  VecAt.mono_mem h hm

/-- Raising the bound keeps a vector valid. -/
theorem FVecAt.mono {p f' : ℕ} {v : α → ℚ} (h : FVecAt w m p v f) (hf : f ≤ f') :
    FVecAt w m p v f' :=
  VecAt.mono h hf

/-- **The representation determines the vector.** -/
theorem FVecAt.unique {p f' : ℕ} {v v' : α → ℚ} (h : FVecAt w m p v f) (h' : FVecAt w m p v' f') :
    v = v' := by
  have e := vecAt_unique h h'
  funext a
  have := congrFun e (FinEnum.equiv a)
  simpa only [Function.comp_apply, Equiv.symm_apply_apply] using this

/-- **Frame.** -/
theorem FMatAt.mono_mem {p : ℕ} {M : Matrix α β ℚ} (h : FMatAt w m p M f)
    (hm : ∀ a < f, m' a = m a) : FMatAt w m' p M f :=
  MatAt.mono_mem h hm

/-- Raising the bound keeps a matrix valid. -/
theorem FMatAt.mono {p f' : ℕ} {M : Matrix α β ℚ} (h : FMatAt w m p M f) (hf : f ≤ f') :
    FMatAt w m p M f' :=
  RatVec.matAt_mono h hf

/-- **The representation determines the matrix.** -/
theorem FMatAt.unique {p f' : ℕ} {M M' : Matrix α β ℚ} (h : FMatAt w m p M f)
    (h' : FMatAt w m p M' f') : M = M' := by
  have e := matAt_unique h h'
  ext a b
  have := congrFun (congrFun e (FinEnum.equiv a)) (FinEnum.equiv b)
  simpa only [Matrix.submatrix_apply, Equiv.symm_apply_apply] using this

/-- **Frame.** -/
theorem FVecListAt.mono_mem {p : ℕ} {L : List (α → ℚ)} (h : FVecListAt w m p L f)
    (hm : ∀ a < f, m' a = m a) : FVecListAt w m' p L f :=
  VecListAt.mono_mem h hm

/-- Raising the bound keeps a list of vectors valid. -/
theorem FVecListAt.mono {p f' : ℕ} {L : List (α → ℚ)} (h : FVecListAt w m p L f)
    (hf : f ≤ f') : FVecListAt w m p L f' :=
  vecListAt_mono h hf

/-- The length cell of a list of vectors. -/
theorem FVecListAt.length_eq {p : ℕ} {L : List (α → ℚ)} (h : FVecListAt w m p L f) :
    m p = L.length :=
  h.2.1

/-- **The representation determines the list.** -/
theorem FVecListAt.unique {p f' : ℕ} {L L' : List (α → ℚ)} (h : FVecListAt w m p L f)
    (h' : FVecListAt w m p L' f') : L = L' := by
  have hlen : L.length = L'.length := h.2.1.symm.trans h'.2.1
  refine List.ext_get hlen fun i hi hi' => ?_
  have e := vecAt_unique (h.2.2.2 ⟨i, hi⟩) (h'.2.2.2 ⟨i, hi'⟩)
  funext a
  have := congrFun e (FinEnum.equiv a)
  simpa only [Function.comp_apply, Equiv.symm_apply_apply] using this

end Enum

section EnumLayout

variable {w : ℕ} {m : ℕ → ℕ} {p f : ℕ}

/-- **A matrix over enumerated types is the table of the Bareiss finder**: `FMatAt M` and
`RatTableAt (bareissTable M)` are the same cells (`matAt_submatrix_iff_ratTableAt`). -/
theorem FMatAt.iff_ratTableAt {α β : Type} [FinEnum α] [FinEnum β] (M : Matrix α β ℚ) :
    FMatAt w m p M f ↔ RatTableAt w m p (MaxMinorFinder.bareissTable M) f :=
  matAt_submatrix_iff_ratTableAt M

/-- **A `Fin`-indexed matrix is stored as itself** (`matAt_submatrix_fin_iff`). -/
theorem FMatAt.iff_matAt_fin {k l : ℕ} (M : Matrix (Fin k) (Fin l) ℚ) :
    FMatAt w m p M f ↔ MatAt w m p M f :=
  matAt_submatrix_fin_iff M

/-- **A `Fin`-indexed vector is stored as itself** (`vecAt_comp_fin_iff`). -/
theorem FVecAt.iff_vecAt_fin {k : ℕ} (v : Fin k → ℚ) : FVecAt w m p v f ↔ VecAt w m p v f :=
  vecAt_comp_fin_iff v

end EnumLayout

/-! ### Families and states of the main loop -/

section Family

variable {w : ℕ} {mem mem' : ℕ → ℕ} {f : ℕ}

/-- A family `X` of `p` rational `a × b` matrices at `q`: the cells `q, q + 1, q + 2` hold `p`,
`a` and `b`, and the cell `q + 3 + g` a pointer to the matrix `X g` (`MatAt`), all below `f`. The
header records `a` and `b` even for `p = 0`. -/
def RatFamAt (w : ℕ) (mem : ℕ → ℕ) (q : ℕ) {p a b : ℕ} (X : Fin p → Matrix (Fin a) (Fin b) ℚ)
    (f : ℕ) : Prop :=
  q + 2 + p < f ∧ mem q = p ∧ mem (q + 1) = a ∧ mem (q + 2) = b ∧
    ∀ g : Fin p, MatAt w mem (mem (q + 3 + g)) (X g) f

/-- **Frame.** -/
theorem RatFamAt.mono_mem {q p a b : ℕ} {X : Fin p → Matrix (Fin a) (Fin b) ℚ}
    (h : RatFamAt w mem q X f) (hm : ∀ c < f, mem' c = mem c) : RatFamAt w mem' q X f := by
  obtain ⟨hq, hp, ha, hb, hX⟩ := h
  refine ⟨hq, by rw [hm q (by omega), hp], by rw [hm (q + 1) (by omega), ha],
    by rw [hm (q + 2) (by omega), hb], fun g => ?_⟩
  rw [hm (q + 3 + g) (by have := g.2; omega)]
  exact (hX g).mono_mem hm

/-- Raising the bound keeps a family valid. -/
theorem RatFamAt.mono {q p a b f' : ℕ} {X : Fin p → Matrix (Fin a) (Fin b) ℚ}
    (h : RatFamAt w mem q X f) (hf : f ≤ f') : RatFamAt w mem q X f' :=
  ⟨by have := h.1; omega, h.2.1, h.2.2.1, h.2.2.2.1, fun g => RatVec.matAt_mono (h.2.2.2.2 g) hf⟩

/-- **The representation determines the family.** -/
theorem RatFamAt.unique {q p a b f' : ℕ} {X X' : Fin p → Matrix (Fin a) (Fin b) ℚ}
    (h : RatFamAt w mem q X f) (h' : RatFamAt w mem q X' f') : X = X' :=
  funext fun g => matAt_unique (h.2.2.2.2 g) (h'.2.2.2.2 g)

/-- The matrix `X g` of a family. -/
theorem RatFamAt.matAt {q p a b : ℕ} {X : Fin p → Matrix (Fin a) (Fin b) ℚ}
    (h : RatFamAt w mem q X f) (g : Fin p) : MatAt w mem (mem (q + 3 + g)) (X g) f :=
  h.2.2.2.2 g

/-- A state `⟨d, X⟩` of the main loop at `q`: the cell `q` holds `d` and the cell `q + 1` a
pointer to the family `X` of `d × d` matrices (`RatFamAt`), all below `f`. -/
def StateAt (w : ℕ) (mem : ℕ → ℕ) (q : ℕ) {p : ℕ}
    (s : Σ d, (Fin p → Matrix (Fin d) (Fin d) ℚ)) (f : ℕ) : Prop :=
  q + 1 < f ∧ mem q = s.1 ∧ RatFamAt w mem (mem (q + 1)) s.2 f

/-- **Frame.** -/
theorem StateAt.mono_mem {q p : ℕ} {s : Σ d, (Fin p → Matrix (Fin d) (Fin d) ℚ)}
    (h : StateAt w mem q s f) (hm : ∀ c < f, mem' c = mem c) : StateAt w mem' q s f :=
  ⟨h.1, by rw [hm q (by have := h.1; omega), h.2.1], by
    rw [hm (q + 1) h.1]; exact h.2.2.mono_mem hm⟩

/-- Raising the bound keeps a state valid. -/
theorem StateAt.mono {q p f' : ℕ} {s : Σ d, (Fin p → Matrix (Fin d) (Fin d) ℚ)}
    (h : StateAt w mem q s f) (hf : f ≤ f') : StateAt w mem q s f' :=
  ⟨by have := h.1; omega, h.2.1, h.2.2.mono hf⟩

/-- **The representation determines the state.** -/
theorem StateAt.unique {q p f' : ℕ} {s s' : Σ d, (Fin p → Matrix (Fin d) (Fin d) ℚ)}
    (h : StateAt w mem q s f) (h' : StateAt w mem q s' f') : s = s' := by
  obtain ⟨d, X⟩ := s
  obtain ⟨d', X'⟩ := s'
  obtain ⟨-, hd, hX⟩ := h
  obtain ⟨-, hd', hX'⟩ := h'
  have e : d = d' := hd.symm.trans hd'
  subst e
  have e₂ : X = X' := RatFamAt.unique hX hX'
  rw [e₂]

/-- An optional state at `q`: the tag `0` for `none`; the tag `1` and a pointer to the state
(`StateAt`) for `some s`. -/
def OptStateAt (w : ℕ) (mem : ℕ → ℕ) (q : ℕ) {p : ℕ} :
    Option (Σ d, (Fin p → Matrix (Fin d) (Fin d) ℚ)) → ℕ → Prop
  | none, f => q + 1 < f ∧ mem q = 0
  | some s, f => q + 1 < f ∧ mem q = 1 ∧ StateAt w mem (mem (q + 1)) s f

/-- **Frame.** -/
theorem OptStateAt.mono_mem {q p : ℕ} {o : Option (Σ d, (Fin p → Matrix (Fin d) (Fin d) ℚ))}
    (h : OptStateAt w mem q o f) (hm : ∀ c < f, mem' c = mem c) : OptStateAt w mem' q o f := by
  cases o with
  | none => exact ⟨h.1, by rw [hm q (by have := h.1; omega), h.2]⟩
  | some s =>
    exact ⟨h.1, by rw [hm q (by have := h.1; omega), h.2.1], by
      rw [hm (q + 1) h.1]; exact h.2.2.mono_mem hm⟩

/-- Raising the bound keeps an optional state valid. -/
theorem OptStateAt.mono {q p f' : ℕ} {o : Option (Σ d, (Fin p → Matrix (Fin d) (Fin d) ℚ))}
    (h : OptStateAt w mem q o f) (hf : f ≤ f') : OptStateAt w mem q o f' := by
  cases o with
  | none => exact ⟨by have := h.1; omega, h.2⟩
  | some s => exact ⟨by have := h.1; omega, h.2.1, h.2.2.mono hf⟩

/-- **The representation determines the optional state.** -/
theorem OptStateAt.unique {q p f' : ℕ} {o o' : Option (Σ d, (Fin p → Matrix (Fin d) (Fin d) ℚ))}
    (h : OptStateAt w mem q o f) (h' : OptStateAt w mem q o' f') : o = o' := by
  cases o with
  | none =>
    cases o' with
    | none => rfl
    | some s' => exact absurd (h.2.symm.trans h'.2.1) (by decide)
  | some s =>
    cases o' with
    | none => exact absurd (h.2.1.symm.trans h'.2) (by decide)
    | some s' => rw [StateAt.unique h.2.2 h'.2.2]

/-- The result of a round of the main loop at `q`: the tag `0` for `done`, the tag `1` and a
pointer to the state `⟨d, X⟩` (`StateAt`) for `next d X`, and the tag `2` for `fail`. -/
def RoundResAt (w : ℕ) (mem : ℕ → ℕ) (q : ℕ) {p : ℕ} : RoundResult ℚ p → ℕ → Prop
  | .done, f => q + 1 < f ∧ mem q = 0
  | .next d X, f => q + 1 < f ∧ mem q = 1 ∧ StateAt w mem (mem (q + 1)) ⟨d, X⟩ f
  | .fail, f => q + 1 < f ∧ mem q = 2

/-- **Frame.** -/
theorem RoundResAt.mono_mem {q p : ℕ} {o : RoundResult ℚ p} (h : RoundResAt w mem q o f)
    (hm : ∀ c < f, mem' c = mem c) : RoundResAt w mem' q o f := by
  cases o with
  | done => exact ⟨h.1, by rw [hm q (by have := h.1; omega), h.2]⟩
  | next d X =>
    exact ⟨h.1, by rw [hm q (by have := h.1; omega), h.2.1], by
      rw [hm (q + 1) h.1]; exact h.2.2.mono_mem hm⟩
  | fail => exact ⟨h.1, by rw [hm q (by have := h.1; omega), h.2]⟩

/-- Raising the bound keeps the result of a round valid. -/
theorem RoundResAt.mono {q p f' : ℕ} {o : RoundResult ℚ p} (h : RoundResAt w mem q o f)
    (hf : f ≤ f') : RoundResAt w mem q o f' := by
  cases o with
  | done => exact ⟨by have := h.1; omega, h.2⟩
  | next d X => exact ⟨by have := h.1; omega, h.2.1, h.2.2.mono hf⟩
  | fail => exact ⟨by have := h.1; omega, h.2⟩

/-- **The representation determines the result of a round.** -/
theorem RoundResAt.unique {q p f' : ℕ} {o o' : RoundResult ℚ p} (h : RoundResAt w mem q o f)
    (h' : RoundResAt w mem q o' f') : o = o' := by
  cases o with
  | done =>
    cases o' with
    | done => rfl
    | next d' X' => exact absurd (h.2.symm.trans h'.2.1) (by decide)
    | fail => exact absurd (h.2.symm.trans h'.2) (by decide)
  | next d X =>
    cases o' with
    | done => exact absurd (h.2.1.symm.trans h'.2) (by decide)
    | next d' X' =>
      have e := StateAt.unique h.2.2 h'.2.2
      obtain ⟨rfl, hX⟩ := Sigma.mk.inj e
      rw [eq_of_heq hX]
    | fail => exact absurd (h.2.1.symm.trans h'.2) (by decide)
  | fail =>
    cases o' with
    | done => exact absurd (h.2.symm.trans h'.2) (by decide)
    | next d' X' => exact absurd (h.2.symm.trans h'.2.1) (by decide)
    | fail => rfl

end Family

/-! ### Word arrays: masks, indices, minors and windows -/

section Words

variable {mem mem' : ℕ → ℕ} {f : ℕ}

/-- A mask `a : Fin k → Bool` at `p`: the word array of the values `0` and `1` (`WordsAt`). -/
def MaskAt (mem : ℕ → ℕ) (p : ℕ) {k : ℕ} (a : Fin k → Bool) (f : ℕ) : Prop :=
  WordsAt mem p (List.ofFn fun i => (a i).toNat) f

/-- An index map `I : Fin r → Fin n` at `p`: the word array of the indices (`WordsAt`). -/
def IdxAt (mem : ℕ → ℕ) (p : ℕ) {r n : ℕ} (I : Fin r → Fin n) (f : ℕ) : Prop :=
  WordsAt mem p (List.ofFn fun t => (I t : ℕ)) f

/-- An index map `I : Fin r → α` into an enumerated type at `p`: the word array of the indices
`e (I t)` through the enumeration `e = FinEnum.equiv` (`WordsAt`). -/
def FIdxAt {α : Type*} [FinEnum α] (mem : ℕ → ℕ) (p : ℕ) {r : ℕ} (I : Fin r → α) (f : ℕ) :
    Prop :=
  WordsAt mem p (List.ofFn fun t => (FinEnum.equiv (I t) : ℕ)) f

/-- **Frame.** -/
theorem MaskAt.mono_mem {p k : ℕ} {a : Fin k → Bool} (h : MaskAt mem p a f)
    (hm : ∀ c < f, mem' c = mem c) : MaskAt mem' p a f :=
  WordsAt.mono_mem h hm

/-- Raising the bound keeps a mask valid. -/
theorem MaskAt.mono {p k f' : ℕ} {a : Fin k → Bool} (h : MaskAt mem p a f) (hf : f ≤ f') :
    MaskAt mem p a f' :=
  WordsAt.mono h hf

/-- **The representation determines the mask.** -/
theorem MaskAt.unique {p k f' : ℕ} {a a' : Fin k → Bool} (h : MaskAt mem p a f)
    (h' : MaskAt mem p a' f') : a = a' := by
  have e := List.ofFn_injective (WordsAt.unique h h' (by simp))
  funext i
  have := congrFun e i
  cases ha : a i <;> cases ha' : a' i <;> simp_all

/-- The entry `i` of a mask. -/
theorem MaskAt.get {p k : ℕ} {a : Fin k → Bool} (h : MaskAt mem p a f) (i : Fin k) :
    mem (p + i) = (a i).toNat := by
  rw [h.2 i (by simp), List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]

/-- **Frame.** -/
theorem IdxAt.mono_mem {p r n : ℕ} {I : Fin r → Fin n} (h : IdxAt mem p I f)
    (hm : ∀ c < f, mem' c = mem c) : IdxAt mem' p I f :=
  WordsAt.mono_mem h hm

/-- Raising the bound keeps an index array valid. -/
theorem IdxAt.mono {p r n f' : ℕ} {I : Fin r → Fin n} (h : IdxAt mem p I f) (hf : f ≤ f') :
    IdxAt mem p I f' :=
  WordsAt.mono h hf

/-- **The representation determines the index map.** -/
theorem IdxAt.unique {p r n f' : ℕ} {I I' : Fin r → Fin n} (h : IdxAt mem p I f)
    (h' : IdxAt mem p I' f') : I = I' := by
  have e := List.ofFn_injective (WordsAt.unique h h' (by simp))
  funext t
  exact Fin.ext (congrFun e t)

/-- The entry `t` of an index array. -/
theorem IdxAt.get {p r n : ℕ} {I : Fin r → Fin n} (h : IdxAt mem p I f) (t : Fin r) :
    mem (p + t) = I t := by
  rw [h.2 t (by simp), List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]

/-- **Frame.** -/
theorem FIdxAt.mono_mem {α : Type*} [FinEnum α] {p r : ℕ} {I : Fin r → α} (h : FIdxAt mem p I f)
    (hm : ∀ c < f, mem' c = mem c) : FIdxAt mem' p I f :=
  WordsAt.mono_mem h hm

/-- Raising the bound keeps an index array valid. -/
theorem FIdxAt.mono {α : Type*} [FinEnum α] {p r f' : ℕ} {I : Fin r → α} (h : FIdxAt mem p I f)
    (hf : f ≤ f') : FIdxAt mem p I f' :=
  WordsAt.mono h hf

/-- **The representation determines the index map.** -/
theorem FIdxAt.unique {α : Type*} [FinEnum α] {p r f' : ℕ} {I I' : Fin r → α}
    (h : FIdxAt mem p I f) (h' : FIdxAt mem p I' f') : I = I' := by
  have e := List.ofFn_injective (WordsAt.unique h h' (by simp))
  funext t
  exact FinEnum.equiv.injective (Fin.ext (congrFun e t))

/-- The entry `t` of an index array. -/
theorem FIdxAt.get {α : Type*} [FinEnum α] {p r : ℕ} {I : Fin r → α} (h : FIdxAt mem p I f)
    (t : Fin r) : mem (p + t) = FinEnum.equiv (I t) := by
  rw [h.2 t (by simp), List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]

/-- A minor `D` of a matrix with enumerated index types at `q`: the cell `q` holds the size, and
the cells `q + 1` and `q + 2` pointers to the index arrays of its rows and columns (`FIdxAt`), all
below `f`. -/
def MinorAt {α β : Type*} [FinEnum α] [FinEnum β] (mem : ℕ → ℕ) (q : ℕ) (D : MinorData α β)
    (f : ℕ) : Prop :=
  q + 2 < f ∧ mem q = D.size ∧ FIdxAt mem (mem (q + 1)) D.rows f ∧
    FIdxAt mem (mem (q + 2)) D.cols f

section Minor

variable {α β : Type*} [FinEnum α] [FinEnum β]

/-- **Frame.** -/
theorem MinorAt.mono_mem {q : ℕ} {D : MinorData α β} (h : MinorAt mem q D f)
    (hm : ∀ c < f, mem' c = mem c) : MinorAt mem' q D f := by
  obtain ⟨hq, hs, hr, hc⟩ := h
  exact ⟨hq, by rw [hm q (by omega), hs], by rw [hm (q + 1) (by omega)]; exact hr.mono_mem hm,
    by rw [hm (q + 2) hq]; exact hc.mono_mem hm⟩

/-- Raising the bound keeps a minor valid. -/
theorem MinorAt.mono {q f' : ℕ} {D : MinorData α β} (h : MinorAt mem q D f) (hf : f ≤ f') :
    MinorAt mem q D f' :=
  ⟨by have := h.1; omega, h.2.1, h.2.2.1.mono hf, h.2.2.2.mono hf⟩

/-- **The representation determines the minor.** -/
theorem MinorAt.unique {q f' : ℕ} {D D' : MinorData α β} (h : MinorAt mem q D f)
    (h' : MinorAt mem q D' f') : D = D' := by
  obtain ⟨s, r, c⟩ := D
  obtain ⟨s', r', c'⟩ := D'
  obtain ⟨-, hs, hr, hc⟩ := h
  obtain ⟨-, hs', hr', hc'⟩ := h'
  have e : s = s' := hs.symm.trans hs'
  subst e
  have e₁ : r = r' := FIdxAt.unique hr hr'
  have e₂ : c = c' := FIdxAt.unique hc hc'
  rw [e₁, e₂]

end Minor

/-- An optional pair of index maps (a window of [IQS18] Lemma 4.1) at `q`: the flag `0` for
`none`; the flag `1` and pointers to the index arrays of `I` and `J` (`IdxAt`) for
`some (I, J)`. -/
def OptWindowAt (mem : ℕ → ℕ) (q : ℕ) {r m n : ℕ} :
    Option ((Fin r → Fin m) × (Fin r → Fin n)) → ℕ → Prop
  | none, f => q + 2 < f ∧ mem q = 0
  | some IJ, f => q + 2 < f ∧ mem q = 1 ∧ IdxAt mem (mem (q + 1)) IJ.1 f ∧
      IdxAt mem (mem (q + 2)) IJ.2 f

/-- **Frame.** -/
theorem OptWindowAt.mono_mem {q r m n : ℕ} {o : Option ((Fin r → Fin m) × (Fin r → Fin n))}
    (h : OptWindowAt mem q o f) (hm : ∀ c < f, mem' c = mem c) : OptWindowAt mem' q o f := by
  cases o with
  | none => exact ⟨h.1, by rw [hm q (by have := h.1; omega), h.2]⟩
  | some IJ =>
    obtain ⟨hq, h1, hI, hJ⟩ := h
    exact ⟨hq, by rw [hm q (by omega), h1], by rw [hm (q + 1) (by omega)]; exact hI.mono_mem hm,
      by rw [hm (q + 2) hq]; exact hJ.mono_mem hm⟩

/-- Raising the bound keeps an optional window valid. -/
theorem OptWindowAt.mono {q r m n f' : ℕ} {o : Option ((Fin r → Fin m) × (Fin r → Fin n))}
    (h : OptWindowAt mem q o f) (hf : f ≤ f') : OptWindowAt mem q o f' := by
  cases o with
  | none => exact ⟨by have := h.1; omega, h.2⟩
  | some IJ => exact ⟨by have := h.1; omega, h.2.1, h.2.2.1.mono hf, h.2.2.2.mono hf⟩

/-- **The representation determines the optional window.** -/
theorem OptWindowAt.unique {q r m n f' : ℕ} {o o' : Option ((Fin r → Fin m) × (Fin r → Fin n))}
    (h : OptWindowAt mem q o f) (h' : OptWindowAt mem q o' f') : o = o' := by
  cases o with
  | none =>
    cases o' with
    | none => rfl
    | some IJ' => exact absurd (h.2.symm.trans h'.2.1) (by decide)
  | some IJ =>
    cases o' with
    | none => exact absurd (h.2.1.symm.trans h'.2) (by decide)
    | some IJ' =>
      rw [Prod.ext (IdxAt.unique h.2.2.1 h'.2.2.1) (IdxAt.unique h.2.2.2 h'.2.2.2)]

/-- An optional pair of index maps into enumerated types (a minor of `iqsSizedMinor`) at `q`: the
flag `0` for `none`; the flag `1` and pointers to the index arrays of `I` and `J` (`FIdxAt`) for
`some (I, J)`. -/
def OptIdxPairAt {α β : Type*} [FinEnum α] [FinEnum β] (mem : ℕ → ℕ) (q : ℕ) {s : ℕ} :
    Option ((Fin s → α) × (Fin s → β)) → ℕ → Prop
  | none, f => q + 2 < f ∧ mem q = 0
  | some IJ, f => q + 2 < f ∧ mem q = 1 ∧ FIdxAt mem (mem (q + 1)) IJ.1 f ∧
      FIdxAt mem (mem (q + 2)) IJ.2 f

section IdxPair

variable {α β : Type*} [FinEnum α] [FinEnum β]

/-- **Frame.** -/
theorem OptIdxPairAt.mono_mem {q s : ℕ} {o : Option ((Fin s → α) × (Fin s → β))}
    (h : OptIdxPairAt mem q o f) (hm : ∀ c < f, mem' c = mem c) : OptIdxPairAt mem' q o f := by
  cases o with
  | none => exact ⟨h.1, by rw [hm q (by have := h.1; omega), h.2]⟩
  | some IJ =>
    obtain ⟨hq, h1, hI, hJ⟩ := h
    exact ⟨hq, by rw [hm q (by omega), h1], by rw [hm (q + 1) (by omega)]; exact hI.mono_mem hm,
      by rw [hm (q + 2) hq]; exact hJ.mono_mem hm⟩

/-- Raising the bound keeps an optional pair of index maps valid. -/
theorem OptIdxPairAt.mono {q s f' : ℕ} {o : Option ((Fin s → α) × (Fin s → β))}
    (h : OptIdxPairAt mem q o f) (hf : f ≤ f') : OptIdxPairAt mem q o f' := by
  cases o with
  | none => exact ⟨by have := h.1; omega, h.2⟩
  | some IJ => exact ⟨by have := h.1; omega, h.2.1, h.2.2.1.mono hf, h.2.2.2.mono hf⟩

/-- **The representation determines the optional pair of index maps.** -/
theorem OptIdxPairAt.unique {q s f' : ℕ} {o o' : Option ((Fin s → α) × (Fin s → β))}
    (h : OptIdxPairAt mem q o f) (h' : OptIdxPairAt mem q o' f') : o = o' := by
  cases o with
  | none =>
    cases o' with
    | none => rfl
    | some IJ' => exact absurd (h.2.symm.trans h'.2.1) (by decide)
  | some IJ =>
    cases o' with
    | none => exact absurd (h.2.1.symm.trans h'.2) (by decide)
    | some IJ' =>
      rw [Prod.ext (FIdxAt.unique h.2.2.1 h'.2.2.1) (FIdxAt.unique h.2.2.2 h'.2.2.2)]

end IdxPair

/-- A code vector `c : Fin q → IqsCode q` of data reduction at `p`: the cell `p + j` holds `0`
if `c j = inl j` and `k + 1` if `c j = inr k` for a natural number `k`, all below `f`. These are
the codes on the trace of data reduction from `Sum.inl` with the candidates `iqsRatCodes`. -/
def CodeVecAt (mem : ℕ → ℕ) (p : ℕ) {q : ℕ} (c : Fin q → IqsCode q) (f : ℕ) : Prop :=
  p + q ≤ f ∧ ∀ j : Fin q, (c j = .inl j ∧ mem (p + j) = 0) ∨
    ∃ k : ℕ, c j = .inr (k : ℚ) ∧ mem (p + j) = k + 1

/-- **Frame.** -/
theorem CodeVecAt.mono_mem {p q : ℕ} {c : Fin q → IqsCode q} (h : CodeVecAt mem p c f)
    (hm : ∀ a < f, mem' a = mem a) : CodeVecAt mem' p c f := by
  refine ⟨h.1, fun j => ?_⟩
  rw [hm (p + j) (by have := j.2; have := h.1; omega)]
  exact h.2 j

/-- Raising the bound keeps a code vector valid. -/
theorem CodeVecAt.mono {p q f' : ℕ} {c : Fin q → IqsCode q} (h : CodeVecAt mem p c f)
    (hf : f ≤ f') : CodeVecAt mem p c f' :=
  ⟨h.1.trans hf, h.2⟩

/-- **The representation determines the code vector.** -/
theorem CodeVecAt.unique {p q f' : ℕ} {c c' : Fin q → IqsCode q} (h : CodeVecAt mem p c f)
    (h' : CodeVecAt mem p c' f') : c = c' := by
  funext j
  rcases h.2 j with ⟨e, hz⟩ | ⟨k, e, hk⟩ <;> rcases h'.2 j with ⟨e', hz'⟩ | ⟨k', e', hk'⟩
  · rw [e, e']
  · omega
  · omega
  · have : k = k' := by omega
    rw [e, e', this]

end Words

/-! ### The minor of the Bareiss finder -/

section Bareiss

variable {w : ℕ} {mem : ℕ → ℕ} {f : ℕ} {α β : Type} [FinEnum α] [FinEnum β]

/-- The rows of the minor of the Bareiss finder, through the enumeration, are the pivot rows of
the final state. -/
theorem ofFn_rows_bareissMinor (M : Matrix α β ℚ) :
    (List.ofFn fun t => (FinEnum.equiv ((MaxMinorFinder.bareissMinor M).rows t) : ℕ)) =
      (MaxMinorFinder.bareissState M).pivotRows := by
  refine List.ext_getElem (by simp [MaxMinorFinder.bareissMinor]) fun a h₁ h₂ => ?_
  rw [List.getElem_ofFn]
  exact MaxMinorFinder.val_equiv_bareissMinor_rows M ⟨a, by simpa using h₁⟩

/-- The columns of the minor of the Bareiss finder, through the enumeration, are the pivot columns
of the final state. -/
theorem ofFn_cols_bareissMinor (M : Matrix α β ℚ) :
    (List.ofFn fun t => (FinEnum.equiv ((MaxMinorFinder.bareissMinor M).cols t) : ℕ)) =
      (MaxMinorFinder.bareissState M).pivotCols := by
  refine List.ext_getElem (by
    simp only [List.length_ofFn, MaxMinorFinder.bareissMinor]
    exact (MaxMinorFinder.bareissState_inv M).len_eq) fun a h₁ h₂ => ?_
  rw [List.getElem_ofFn]
  exact MaxMinorFinder.val_equiv_bareissMinor_cols M ⟨a, by simpa using h₁⟩

/-- **The minor of the Bareiss finder is a view of its final state**: the cells `q + 2, q + 3,
q + 4` of the final state (the number of pivots and the pivot arrays) represent the minor
`bareissMinor M` (`MinorAt`), without any copy. -/
theorem MinorAt.of_bareissStateAt {q : ℕ} {M : Matrix α β ℚ}
    (h : BareissStateAt w mem q (MaxMinorFinder.bareissState M) f) :
    MinorAt mem (q + 2) (MaxMinorFinder.bareissMinor M) f := by
  obtain ⟨hq, -, -, hk, -, hr, hc, -⟩ := h
  refine ⟨by omega, hk, ?_, ?_⟩
  · unfold FIdxAt
    rw [ofFn_rows_bareissMinor]
    exact hr
  · unfold FIdxAt
    rw [ofFn_cols_bareissMinor]
    exact hc

end Bareiss

/-! ### The data of `A₀` in the rank increment -/

section A0

variable {w : ℕ} {mem mem' : ℕ → ℕ} {f : ℕ} {α β : Type} [Fintype α] [Fintype β] [FinEnum α]
  [FinEnum β] [DecidableEq α] [DecidableEq β]

/-- The data of a matrix `A₀` used by the rank increment at `q`: the cells `q, …, q + 3` hold
pointers to the final state of the Bareiss finder on `A₀` (`BareissStateAt`), to the determinant
`δ = bareiss.delta A₀` of its maximal minor (`RatAt`), to the adjugate of the maximal minor
(`MatAt`) and to the spanning list `bareiss.kerList A₀` of the kernel (`FVecListAt`), all below
`f`. -/
def A0DataAt (w : ℕ) (mem : ℕ → ℕ) (q : ℕ) (A : Matrix α β ℚ) (f : ℕ) : Prop :=
  q + 3 < f ∧ BareissStateAt w mem (mem q) (MaxMinorFinder.bareissState A) f ∧
    RatAt w mem (mem (q + 1)) (MaxMinorFinder.bareiss.delta A) f ∧
    MatAt w mem (mem (q + 2)) (A.submatrix (MaxMinorFinder.bareissMinor A).rows
      (MaxMinorFinder.bareissMinor A).cols).adjugate f ∧
    FVecListAt w mem (mem (q + 3)) (MaxMinorFinder.bareiss.kerList A) f

/-- **Frame.** -/
theorem A0DataAt.mono_mem {q : ℕ} {A : Matrix α β ℚ} (h : A0DataAt w mem q A f)
    (hm : ∀ c < f, mem' c = mem c) : A0DataAt w mem' q A f := by
  obtain ⟨hq, hs, hd, ha, hk⟩ := h
  refine ⟨hq, ?_, ?_, ?_, ?_⟩
  · rw [hm q (by omega)]; exact hs.mono_mem hm
  · rw [hm (q + 1) (by omega)]; exact hd.mono_mem hm
  · rw [hm (q + 2) (by omega)]; exact ha.mono_mem hm
  · rw [hm (q + 3) hq]; exact hk.mono_mem hm

/-- Raising the bound keeps the data of `A₀` valid. -/
theorem A0DataAt.mono {q f' : ℕ} {A : Matrix α β ℚ} (h : A0DataAt w mem q A f) (hf : f ≤ f') :
    A0DataAt w mem q A f' :=
  ⟨by have := h.1; omega, h.2.1.mono hf, h.2.2.1.mono hf, RatVec.matAt_mono h.2.2.2.1 hf,
    h.2.2.2.2.mono hf⟩

/-- **The representation determines the matrix data**: the state, `δ`, the adjugate and the
kernel list stored at `q` are those of `A₀` (only the matrix `A₀` itself is not stored). -/
theorem A0DataAt.unique {q f' : ℕ} {A A' : Matrix α β ℚ} (h : A0DataAt w mem q A f)
    (h' : A0DataAt w mem q A' f') :
    MaxMinorFinder.bareissState A = MaxMinorFinder.bareissState A' ∧
      MaxMinorFinder.bareiss.delta A = MaxMinorFinder.bareiss.delta A' ∧
      MaxMinorFinder.bareiss.kerList A = MaxMinorFinder.bareiss.kerList A' :=
  ⟨BareissStateAt.unique h.2.1 h'.2.1, h.2.2.1.unique h'.2.2.1,
    FVecListAt.unique h.2.2.2.2 h'.2.2.2.2⟩

end A0

/-! ### The result of the rank increment -/

section Increment

variable {w : ℕ} {mem mem' : ℕ → ℕ} {f : ℕ} {α β : Type} [FinEnum α] [FinEnum β] {d' : ℕ}

/-- The result of the rank increment at `q`: the tag `0` and a pointer to the list of vectors
(`FVecListAt`) for `certificate gens`, the tag `1` and a pointer to the matrix (`FMatAt`) for
`increment B`, and the tag `2` for `failure`, all below `f`. -/
def IncResAt (w : ℕ) (mem : ℕ → ℕ) (q : ℕ) : IncrementResult ℚ α β d' → ℕ → Prop
  | .certificate gens, f => q + 1 < f ∧ mem q = 0 ∧ FVecListAt w mem (mem (q + 1)) gens f
  | .increment B, f => q + 1 < f ∧ mem q = 1 ∧ FMatAt w mem (mem (q + 1)) B f
  | .failure, f => q + 1 < f ∧ mem q = 2

/-- **Frame.** -/
theorem IncResAt.mono_mem {q : ℕ} {o : IncrementResult ℚ α β d'} (h : IncResAt w mem q o f)
    (hm : ∀ c < f, mem' c = mem c) : IncResAt w mem' q o f := by
  cases o with
  | certificate gens =>
    exact ⟨h.1, by rw [hm q (by have := h.1; omega), h.2.1], by
      rw [hm (q + 1) h.1]; exact h.2.2.mono_mem hm⟩
  | increment B =>
    exact ⟨h.1, by rw [hm q (by have := h.1; omega), h.2.1], by
      rw [hm (q + 1) h.1]; exact h.2.2.mono_mem hm⟩
  | failure => exact ⟨h.1, by rw [hm q (by have := h.1; omega), h.2]⟩

/-- Raising the bound keeps the result of the rank increment valid. -/
theorem IncResAt.mono {q f' : ℕ} {o : IncrementResult ℚ α β d'} (h : IncResAt w mem q o f)
    (hf : f ≤ f') : IncResAt w mem q o f' := by
  cases o with
  | certificate gens => exact ⟨by have := h.1; omega, h.2.1, h.2.2.mono hf⟩
  | increment B => exact ⟨by have := h.1; omega, h.2.1, h.2.2.mono hf⟩
  | failure => exact ⟨by have := h.1; omega, h.2⟩

/-- **The representation determines the result of the rank increment.** -/
theorem IncResAt.unique {q f' : ℕ} {o o' : IncrementResult ℚ α β d'} (h : IncResAt w mem q o f)
    (h' : IncResAt w mem q o' f') : o = o' := by
  cases o with
  | certificate gens =>
    cases o' with
    | certificate gens' => rw [FVecListAt.unique h.2.2 h'.2.2]
    | increment B' => exact absurd (h.2.1.symm.trans h'.2.1) (by decide)
    | failure => exact absurd (h.2.1.symm.trans h'.2) (by decide)
  | increment B =>
    cases o' with
    | certificate gens' => exact absurd (h.2.1.symm.trans h'.2.1) (by decide)
    | increment B' => rw [FMatAt.unique h.2.2 h'.2.2]
    | failure => exact absurd (h.2.1.symm.trans h'.2) (by decide)
  | failure =>
    cases o' with
    | certificate gens' => exact absurd (h.2.symm.trans h'.2.1) (by decide)
    | increment B' => exact absurd (h.2.symm.trans h'.2.1) (by decide)
    | failure => rfl

end Increment

end ShortestVectorLIP.WordRAM.IqsW
