import ShortestVectorLIP.Algorithm.Ambient
import ShortestVectorLIP.Algorithm.SLP
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.RingTheory.Polynomial.Content

/-!
# Cited algorithms as oracles

Each algorithm the paper cites is a structure holding a function together with its
specification. Level-F procedures take these structures as explicit arguments, and their
correctness is proved for every oracle that meets the specification. At Level W, the same
function is computed by word-RAM code. The existence of that code, with a cost contract, is a
hypothesis of the final theorem, attributed to the cited source (`WordRAM/OracleContracts.lean`).
Specifications constrain the output only on valid inputs.

* `HNFOracle` (used in Lemma 1): the row-style Hermite normal form of an integer matrix with
  linearly independent rows. It is canonical, and its entries are bounded by minors, which is what
  keeps heights under control (Lemma 1). The cited result is [KB79, Thms 1–2] for nonsingular square
  matrices (`SquareHNFOracle` in `Algorithm/CitedOracles.lean`); `HNFOracle` is derived from it by
  Gaussian elimination and normalization (`SquareHNFOracle.toHNFOracle`,
  `Algorithm/HNFFromSquare.lean`), so it is not itself a hypothesis.
* `HermiteOracle` is a derived interface (a unimodular multiplier and the rank), not a hypothesis:
  `Algorithm/Hermite.lean` builds it from `HNFOracle` as the identity block of `HNF([A | I])`.
* `VoronoiOracle` ([MV13], Sec. 2 and Thm. 4.10 of the full version, used in Lemma 2 and
  Theorem 2): the Voronoi-relevant vectors of a lattice given by an integer basis. Relevance is
  Voronoi's criterion (`IsRelevantInt`), which characterizes the facet vectors of the Voronoi cell
  by Voronoi's classical theorem.
* `MembershipOracle` ([KL90, Secs. 3–4, 9], the permutation-group operations of Section 4):
  constructive membership in a permutation group given by generators, returning a straight-line
  program (`Algorithm/SLP.lean`). Orbits, stabilizers, kernels, orders and generator pruning are
  built on it as verified Level-F code.
* `GraphIsoOracle` ([Bab16], used in Step 1 of `Shell_D`): decides isomorphism of vertex-colored
  simple graphs. Its specification is satisfiable (`GraphIsoOracle.nonempty`).
* `ShrunkSubspaceOracle` ([FSG23, Thms. 3.14–3.15], used in Lemma 7): for a space of integer
  matrices, a rational matrix whose columns span the smallest complex subspace `U` maximizing
  `dim U − dim A(U)` (RoundSubspaces returns its orthogonal projector, which is rational).
* `FactorOracle` ([LLL82], used in Lemma 15): the distinct irreducible factors of positive degree of
  a nonzero integer polynomial (coefficient lists, lowest degree first).
-/

namespace ShortestVectorLIP.Algorithm

open Matrix

/-- Row-style Hermite normal form of a matrix with nonzero rows: strictly increasing pivot
columns, zeros before each pivot, positive pivots, and entries above each pivot reduced into
`[0, pivot)`. -/
def IsHermite {k N : ℕ} (H : Matrix (Fin k) (Fin N) ℤ) : Prop :=
  ∃ piv : Fin k → Fin N, StrictMono piv ∧ (∀ i j, j < piv i → H i j = 0) ∧
    (∀ i, 0 < H i (piv i)) ∧ ∀ i l, l < i → 0 ≤ H l (piv i) ∧ H l (piv i) < H i (piv i)

/-- **Hermite normal form** (Lemma 1: "Polynomial-time integer normal forms compute the required
lattices [KB79]"): for an integer matrix `B` with linearly independent rows, its row-style Hermite
normal form `V B` for a unimodular `V` (unique). [KB79, Thms 1–2] state the column-style normal form
of a nonsingular square matrix (`SquareHNFOracle`); this interface is derived from it. -/
structure HNFOracle where
  /-- The Hermite normal form. -/
  run : ∀ {k N : ℕ}, Matrix (Fin k) (Fin N) ℤ → Matrix (Fin k) (Fin N) ℤ
  /-- It is in Hermite normal form and row-equivalent to the input. -/
  spec : ∀ {k N : ℕ} (B : Matrix (Fin k) (Fin N) ℤ), LinearIndependent ℤ B →
    IsHermite (run B) ∧ ∃ V : Matrix (Fin k) (Fin k) ℤ, IsUnit V ∧ run B = V * B

/-- A unimodular multiplier bringing an integer matrix to row echelon form, with the rank: for an
integer matrix `A`, `run A = (U, r)` with `U` unimodular such that the rows `i ≥ r` of `U A` vanish
and its first `r` rows are linearly independent. Derived from `HNFOracle` in
`Algorithm/Hermite.lean`; not a hypothesis. -/
structure HermiteOracle where
  /-- The multiplier and the rank. -/
  run : ∀ {k m : ℕ}, Matrix (Fin k) (Fin m) ℤ → Matrix (Fin k) (Fin k) ℤ × ℕ
  /-- The multiplier is unimodular. -/
  isUnit : ∀ {k m : ℕ} (A : Matrix (Fin k) (Fin m) ℤ), IsUnit (run A).1
  /-- The rank is at most the number of rows. -/
  rank_le : ∀ {k m : ℕ} (A : Matrix (Fin k) (Fin m) ℤ), (run A).2 ≤ k
  /-- The rows from the rank on vanish. -/
  zero_row : ∀ {k m : ℕ} (A : Matrix (Fin k) (Fin m) ℤ) (i : Fin k), (run A).2 ≤ i →
    ((run A).1 * A) i = 0
  /-- The first `r` rows are linearly independent. -/
  linearIndependent : ∀ {k m : ℕ} (A : Matrix (Fin k) (Fin m) ℤ),
    LinearIndependent ℤ fun i : Fin (run A).2 => ((run A).1 * A) (Fin.castLE (rank_le A) i)

/-- Membership in the lattice spanned by the rows of an integer matrix. -/
def InRowLattice {r m : ℕ} (B : Matrix (Fin r) (Fin m) ℤ) (v : Fin m → ℤ) : Prop :=
  ∃ c : Fin r → ℤ, v = c ᵥ* B

/-- Voronoi's criterion in `ℤ^m` with the standard dot product: `v` lies in the row lattice `L`
of `B`, is nonzero, and `±v` are the only vectors of `v + 2L` whose squared norm is at most that
of `v`. -/
def IsRelevantInt {r m : ℕ} (B : Matrix (Fin r) (Fin m) ℤ) (v : Fin m → ℤ) : Prop :=
  InRowLattice B v ∧ v ≠ 0 ∧
    ∀ u, InRowLattice B u → (∃ t, InRowLattice B t ∧ u - v = 2 • t) → u ⬝ᵥ u ≤ v ⬝ᵥ v →
      u = v ∨ u = -v

/-- **[MV13]** The deterministic Voronoi cell algorithm (Sec. 2 and Thm. 4.10 of the full
version) returns the relevant vectors of the lattice spanned by the rows of an integer basis `B`,
each once. -/
structure VoronoiOracle where
  /-- The relevant vectors. -/
  run : ∀ {r m : ℕ}, Matrix (Fin r) (Fin m) ℤ → List (Fin m → ℤ)
  /-- No vector is listed twice. -/
  nodup : ∀ {r m : ℕ} (B : Matrix (Fin r) (Fin m) ℤ), LinearIndependent ℤ B → (run B).Nodup
  /-- Exactly the relevant vectors are listed. -/
  mem_iff : ∀ {r m : ℕ} (B : Matrix (Fin r) (Fin m) ℤ), LinearIndependent ℤ B →
    ∀ v, v ∈ run B ↔ IsRelevantInt B v

/-- **Constructive membership** in permutation groups (the Schreier–Sims method: C. C. Sims,
*Computational methods in the study of permutation groups*, 1970; polynomial time by M. Furst,
J. Hopcroft and E. Luks, *Polynomial-time algorithms for permutation groups*, FOCS 1980; [KL90]
cites it for its problem P1 as "[Si]; see [FHL]"): for generators `S` of a permutation group on
`Fin N` and a permutation `g`, a straight-line program over `S` evaluating to `g` when
`g ∈ ⟨S⟩`, and `none` otherwise. -/
structure MembershipOracle where
  /-- A straight-line program for `g`, or `none`. -/
  run : ∀ {N : ℕ}, List (Equiv.Perm (Fin N)) → Equiv.Perm (Fin N) → Option SLP
  /-- A returned program evaluates to `g`. -/
  eval_run : ∀ {N : ℕ} (S : List (Equiv.Perm (Fin N))) (g : Equiv.Perm (Fin N)) (p : SLP),
    run S g = some p → SLP.eval S p = g
  /-- `none` exactly for non-members. -/
  run_eq_none : ∀ {N : ℕ} (S : List (Equiv.Perm (Fin N))) (g : Equiv.Perm (Fin N)),
    run S g = none ↔ g ∉ Subgroup.closure {x | x ∈ S}

/-- A finite graph on `Fin n` with vertex colors. -/
structure ColoredGraph where
  /-- The number of vertices. -/
  n : ℕ
  /-- Adjacency. -/
  adj : Fin n → Fin n → Bool
  /-- Vertex colors. -/
  color : Fin n → ℕ

/-- A simple graph: symmetric and irreflexive adjacency. -/
def ColoredGraph.IsSimple (Γ : ColoredGraph) : Prop :=
  (∀ u v, Γ.adj u v = Γ.adj v u) ∧ ∀ u, Γ.adj u u = false

/-- Isomorphisms of colored graphs: bijections preserving adjacency and colors. -/
def ColoredGraph.IsIso (Γ Δ : ColoredGraph) (e : Fin Γ.n ≃ Fin Δ.n) : Prop :=
  (∀ u v, Δ.adj (e u) (e v) = Γ.adj u v) ∧ ∀ u, Δ.color (e u) = Γ.color u

/-- **[Bab16]** Graph isomorphism in quasipolynomial time: decides whether two vertex-colored
simple graphs are isomorphic. -/
structure GraphIsoOracle where
  /-- The decision. -/
  run : ColoredGraph → ColoredGraph → Bool
  /-- Correctness on simple graphs. -/
  run_iff : ∀ Γ Δ : ColoredGraph, Γ.IsSimple → Δ.IsSimple →
    (run Γ Δ = true ↔ ∃ e : Fin Γ.n ≃ Fin Δ.n, Γ.IsIso Δ e)

/-- The specification of `GraphIsoOracle` is satisfiable: decide (noncomputably) whether an
isomorphism exists. This rules out a vacuous hypothesis; the cited content of [Bab16] is the
running time, in the contract `WordRAM.GraphIsoCode`. -/
theorem GraphIsoOracle.nonempty : Nonempty GraphIsoOracle := by
  classical
  exact ⟨⟨fun Γ Δ => decide (∃ e : Fin Γ.n ≃ Fin Δ.n, Γ.IsIso Δ e),
    fun _ _ _ _ => decide_eq_true_iff⟩⟩

/-- The image `A(U) = Σᵢ Aᵢ U` of a subspace under the matrix space spanned by a family. -/
def matImage {p m n : ℕ} (A : Fin p → Matrix (Fin m) (Fin n) ℂ) (U : Submodule ℂ (Fin n → ℂ)) :
    Submodule ℂ (Fin m → ℂ) :=
  ⨆ i, U.map (A i).mulVecLin

/-- The shrinkage `dim U − dim A(U)`. -/
noncomputable def shrinkage {p m n : ℕ} (A : Fin p → Matrix (Fin m) (Fin n) ℂ)
    (U : Submodule ℂ (Fin n → ℂ)) : ℤ :=
  (Module.finrank ℂ U : ℤ) - Module.finrank ℂ (matImage A U)

/-- `U` is the smallest subspace of maximal shrinkage (the smallest shrunk subspace of
[FSG23]). -/
def IsSmallestShrunk {p m n : ℕ} (A : Fin p → Matrix (Fin m) (Fin n) ℂ)
    (U : Submodule ℂ (Fin n → ℂ)) : Prop :=
  (∀ U', shrinkage A U' ≤ shrinkage A U) ∧ ∀ U', shrinkage A U' = shrinkage A U → U ≤ U'

/-- **[FSG23, Thms. 3.14–3.15]** (RoundSubspaces): for integer matrices `A₁, …, A_p`, a rational
matrix whose columns span, over `ℂ`, the smallest subspace of maximal shrinkage. -/
structure ShrunkSubspaceOracle where
  /-- The (projector) matrix. -/
  run : ∀ {p m n : ℕ}, (Fin p → Matrix (Fin m) (Fin n) ℤ) → Matrix (Fin n) (Fin n) ℚ
  /-- Its columns span the smallest shrunk subspace. -/
  spec : ∀ {p m n : ℕ} (A : Fin p → Matrix (Fin m) (Fin n) ℤ),
    IsSmallestShrunk (fun i => (A i).map (Int.cast : ℤ → ℂ))
      (Submodule.span ℂ (Set.range fun j => fun i => ((run A i j : ℚ) : ℂ)))
  /-- It is the orthogonal projector: symmetric ("the standard orthogonal projector has rational
  entries", Thm. 3.14; RoundSubspaces rounds the projector onto the subspace). -/
  symm : ∀ {p m n : ℕ} (A : Fin p → Matrix (Fin m) (Fin n) ℤ), (run A).transpose = run A
  /-- … and idempotent. -/
  idem : ∀ {p m n : ℕ} (A : Fin p → Matrix (Fin m) (Fin n) ℤ), run A * run A = run A
  /-- The constant in [FSG23, Thm. 3.14]'s denominator bound `exp(O(n⁵ log(Mn)))`. -/
  c : ℕ
  /-- [FSG23, Thm. 3.14]: "The entries of `π_{R*}` are rational numbers with common denominator at
  most `M₁ = e^{O(n⁵ log(Mn))}`", for integer entries of absolute value at most `M` (stated with the
  weaker `(n + m + 1)` in place of `n`). Thm. 3.14 is stated for square matrices; the `m × n` case
  follows by padding with zeros to size `max m n`: padded domain coordinates are killed by every
  `Aᵢ`, so they lie in the smallest shrunk subspace, which becomes `U* ⊕ ⟨new coordinates⟩`, and
  the projector becomes `diag(P*, I)` with the same denominators. -/
  den : ∀ {p m n : ℕ} (A : Fin p → Matrix (Fin m) (Fin n) ℤ) (M : ℕ), (∀ g i j, |A g i j| ≤ M) →
    ∃ D : ℕ, 0 < D ∧ D ≤ 2 ^ (c * (n + m + 1) ^ 5 * (Nat.log 2 ((M + 1) * (n + m + 1)) + 1)) ∧
      ∀ i j, (run A i j).den ∣ D

/-- The integer polynomial with the given coefficients, lowest degree first. -/
noncomputable def toPolyZ (l : List ℤ) : Polynomial ℤ :=
  ∑ i : Fin l.length, Polynomial.C l[i] * Polynomial.X ^ (i : ℕ)

/-- **[LLL82]** Factoring polynomials with rational coefficients in polynomial time: for a nonzero
integer polynomial `f`, its distinct irreducible factors of positive degree, as primitive integer
polynomials, one from each class of associates. -/
structure FactorOracle where
  /-- The factors. -/
  run : List ℤ → List (List ℤ)
  /-- Each factor is primitive, irreducible, of positive degree, and divides `f`. -/
  factor : ∀ f : List ℤ, toPolyZ f ≠ 0 → ∀ g ∈ run f,
    (toPolyZ g).IsPrimitive ∧ Irreducible (toPolyZ g) ∧ 0 < (toPolyZ g).natDegree ∧
      toPolyZ g ∣ toPolyZ f
  /-- Every irreducible factor of positive degree is associated to exactly one listed factor. -/
  complete : ∀ f : List ℤ, toPolyZ f ≠ 0 → ∀ h : Polynomial ℤ, Irreducible h →
    0 < h.natDegree → h ∣ toPolyZ f → ∃! i : Fin (run f).length, Associated h (toPolyZ (run f)[i])

end ShortestVectorLIP.Algorithm
