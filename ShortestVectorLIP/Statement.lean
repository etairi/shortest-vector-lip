import ShortestVectorLIP.Foundations
import CslibFrontier.Computability.WordRAM.ListOutput
import CslibFrontier.Computability.WordRAM.Time
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary

/-!
# The headline statement: Theorem 1 on the word RAM

Theorem 1 of the paper: given two positive definite rational Gram matrices of rank `n` and total
binary length `b`, Algorithm 1.1 returns `∅` precisely when `Iso(G, G')` is empty; otherwise it
returns `(U, S)` with `Uᵀ G' U = G`, `U ∈ GLₙ(ℤ)`, `⟨S⟩ = Aut(G)` and `Iso(G, G') = U ⟨S⟩`. Its
deterministic worst-case cost is `2^{O(n)} poly(b)` bit operations.

`ShortestVectorLIP.CompactLatticeIsomorphismTheorem` states this on cslib-frontier's word RAM
(`Cslib.WordRAM`) with the standard basis of unit-cost word operations. This module only states
the target; it proves nothing about it.

## Conventions

* **Input.** An instance (`ShortestVectorLIP.Instance`) is a pair of square rational
  matrices, possibly of different sizes. It is written as the bit string
  `ShortestVectorLIP.encInstance`, built from cslib-frontier's standard binary encodings
  (`encRat`, `encList`, `encPair`): each matrix is the list of its rows. The word-RAM input holds
  one bit per word (`ShortestVectorLIP.bitWords`), so the input is the bit string itself. The
  total binary length `b` of the paper is the length of this bit string
  (`ShortestVectorLIP.Instance.bits`). Any standard binary encoding has length within a
  constant factor of the paper's sum of entry heights, so `poly(b)` is unaffected.
* **Output.** The program returns a length-prefixed word array (`Cslib.WordRAM.ExecutesList`)
  holding, one bit per word, the encoding `ShortestVectorLIP.encAnswer` of `none` or of a
  pair `(U, S)` of integer matrices. Every correct output is accepted
  (`ShortestVectorLIP.Answer.IsCompactIso`); the representative and the generators are not
  unique.
* **Word size.** The program must run correctly at every word size `w ≥ k (n + ⌊log₂ b⌋ + 1)`,
  for a fixed `k > 0` (`Cslib.WordRAM.logWidth k (2ⁿ b)`). Words of `Θ(n + log b)` bits are
  needed because the algorithm stores `2^{Θ(n)}` words and every address must fit a word. A run
  of `T` instructions at this width is `T · poly(n + log b)` bit operations, so the bound
  `2^{O(n)} poly(b)` on instructions is equivalent to the paper's bound on bit operations.
* **Time.** The bound `2^{c n} (b + 1)^c` holds for one fixed program, with constants `c, k` chosen
  before the input and the width. The final `halt` is counted.
* **Determinism.** The word RAM's `step` is deterministic, and the random-sampling instruction
  faults in deterministic runs, so a successful run of the program is a deterministic computation.

## Main definitions

* `ShortestVectorLIP.Instance`, `ShortestVectorLIP.encInstance`: instances and their
  binary encoding.
* `ShortestVectorLIP.Answer`, `ShortestVectorLIP.encAnswer`,
  `ShortestVectorLIP.Answer.IsCompactIso`: outputs, their encoding and the output
  specification of Theorem 1.
* `ShortestVectorLIP.CompactLatticeIsomorphismTheorem`: Theorem 1 on the word RAM.
-/

namespace ShortestVectorLIP

open Turing.MultiTapeTM Cslib.WordRAM

/-- An instance of the lattice isomorphism problem: two square rational matrices in integral
bases, possibly of different sizes. Theorem 1 concerns instances whose matrices are positive
definite. -/
structure Instance where
  /-- Rank of the source lattice. -/
  n : ℕ
  /-- Gram matrix of the source lattice. -/
  G : Matrix (Fin n) (Fin n) ℚ
  /-- Rank of the target lattice. -/
  n' : ℕ
  /-- Gram matrix of the target lattice. -/
  G' : Matrix (Fin n') (Fin n') ℚ

/-- The rows of a matrix, as a list of lists. -/
def matrixRows {m k : ℕ} {α : Type*} (M : Matrix (Fin m) (Fin k) α) : List (List α) :=
  List.ofFn fun i => List.ofFn (M i)

theorem matrixRows_injective {m k : ℕ} {α : Type*} :
    Function.Injective (matrixRows : Matrix (Fin m) (Fin k) α → List (List α)) := by
  intro M N h
  have h' : (fun i => List.ofFn (M i)) = fun i => List.ofFn (N i) := List.ofFn_injective h
  funext i
  exact List.ofFn_injective (congrFun h' i)

/-- Binary encoding of a square rational matrix of any size: the list of its rows, each a list
of `encRat`-encoded entries. The size is the number of rows. -/
def encSquareRat : (Σ m, Matrix (Fin m) (Fin m) ℚ) ↪ List Bool where
  toFun M := encList (encList encRat) (matrixRows M.2)
  inj' := by
    rintro ⟨m, M⟩ ⟨k, N⟩ h
    have h' : matrixRows M = matrixRows N := (encList (encList encRat)).injective h
    have hmk : m = k := by simpa [matrixRows] using congrArg List.length h'
    subst hmk
    rw [matrixRows_injective h']

/-- Binary encoding of an instance: the framed pair of its two matrix encodings. -/
def encInstance : Instance ↪ List Bool where
  toFun a := encPair encSquareRat encSquareRat (⟨a.n, a.G⟩, ⟨a.n', a.G'⟩)
  inj' := by
    rintro ⟨n, G, n', G'⟩ ⟨m, H, m', H'⟩ h
    have h' := (encPair encSquareRat encSquareRat).injective h
    simp only [Prod.mk.injEq, Sigma.mk.injEq] at h'
    obtain ⟨⟨rfl, hG⟩, ⟨rfl, hG'⟩⟩ := h'
    cases hG
    cases hG'
    rfl

/-- The total binary length `b` of an instance: the length of its encoding. -/
def Instance.bits (a : Instance) : ℕ := (encInstance a).length

/-- A bit string as word-RAM words, one bit per word. -/
def bitWords (l : List Bool) : List ℕ := l.map Bool.toNat

/-- Binary encoding of an integer matrix of a fixed shape, by rows. -/
def encIntMatrix (m k : ℕ) : Matrix (Fin m) (Fin k) ℤ ↪ List Bool where
  toFun M := encList (encList encIntBin) (matrixRows M)
  inj' _ _ h := matrixRows_injective ((encList (encList encIntBin)).injective h)

/-- An output of the compact isomorphism algorithm for source rank `n` and target rank `n'`:
`none` for the empty isometry set, or a representative `U ∈ ℤ^{n' × n}` with a list `S` of
`n × n` integer matrices, the proposed generators of `Aut(G)`. -/
abbrev Answer (n n' : ℕ) : Type :=
  Option (Matrix (Fin n') (Fin n) ℤ × List (Matrix (Fin n) (Fin n) ℤ))

/-- Binary encoding of an output, for given ranks. -/
def encAnswer (n n' : ℕ) : Answer n n' ↪ List Bool :=
  encOption (encPair (encIntMatrix n' n) (encList (encIntMatrix n n)))

/-- The output specification of Theorem 1. The output `none` is correct exactly when
`Iso(G, G')` is empty. An output `(U, S)` is correct when `U ∈ Iso(G, G')`, the matrices of `S`
lie in `GLₙ(ℤ)` and generate `Aut(G)`, and `Iso(G, G') = U ⟨S⟩`. -/
def Answer.IsCompactIso {n n' : ℕ} (G : Matrix (Fin n) (Fin n) ℚ)
    (G' : Matrix (Fin n') (Fin n') ℚ) : Answer n n' → Prop
  | none => isoMatrices G G' = ∅
  | some (U, S) =>
      U ∈ isoMatrices G G' ∧
      (∃ T : List (GL (Fin n) ℤ), T.map (fun g => g.1) = S ∧
        Subgroup.closure {g | g ∈ T} = aut G) ∧
      isoMatrices G G' = (fun g : GL (Fin n) ℤ => U * g.1) '' (aut G)

/-- **Theorem 1** of the paper (compact lattice isomorphism) on the word RAM.

One fixed program over the standard basis, with constants `c` and `k > 0`, does the following
on every instance whose two Gram matrices are positive definite, at every word size
`w ≥ k (n + ⌊log₂ b⌋ + 1)`. It halts within `2^{c n} (b + 1)^c` instructions and outputs the
encoding of a correct answer: `none` exactly when `Iso(G, G')` is empty, and otherwise a
representative together with generators of `Aut(G)`. Here `n` is the rank of the source lattice
and `b` the binary length of the input.

This is the end-to-end target of the formalization. It is a definition, not a theorem, and it is
not assumed anywhere: `compactLatticeIsomorphismTheorem_of_citedResults` (`Main.lean`) proves it
from the cited results. -/
def CompactLatticeIsomorphismTheorem : Prop :=
  ∃ (r : ℕ) (p : Program Basis.standard r) (c k : ℕ), 0 < k ∧
    ∀ a : Instance, a.G.PosDef → a.G'.PosDef →
      ∀ w : ℕ, logWidth k (2 ^ a.n * a.bits) ≤ w →
        ∃ (ans : Answer a.n a.n') (steps : ℕ),
          ExecutesList w p (State.init (bitWords (encInstance a)))
              (bitWords (encAnswer a.n a.n' ans)) steps ∧
            steps ≤ 2 ^ (c * a.n) * (a.bits + 1) ^ c ∧
            ans.IsCompactIso a.G a.G'

end ShortestVectorLIP
