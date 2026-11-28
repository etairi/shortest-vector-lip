# Lean Certificate for Single-Exponential Lattice Isomorphism

This repository is a Lean 4 formalization of the manuscript
*Lattice Isomorphism in Single-Exponential Time via the Geometry of Shortest Vectors*.
The target is the paper's Theorem 1 together with its running time, stated on the word RAM of
[cslib-frontier](https://github.com/cslib-community/cslib-frontier).

## Status

The headline statement is **proved, relative to the cited results of the paper**:

```lean
theorem compactLatticeIsomorphismTheorem_of_citedResults (h : CitedResults) :
    CompactLatticeIsomorphismTheorem
```

([`Main.lean`](SingleExponentialLIP/Main.lean); its axioms are `propext`, `Classical.choice` and
`Quot.sound`). [`CitedResults`](SingleExponentialLIP/Final.lean) bundles exactly the results the
paper cites rather than proves, each stated as close to its source as possible:

- six structural theorems: [HM16] (strong bases of size at most 3 for `p`-solvable completely
  reducible linear groups), [GK00] (finite nonabelian simple groups are 2-generated), [Rob24]
  (abelian normal subgroups of index at most `60^{n-1}` in finite linear groups without large
  alternating composition factors), [KP89] (abelian quotients of permutation groups of degree `n`
  have order at most `3^{n/3}`), and [Col07] Theorem A and Corollary 3 (Jordan's theorem). [GK00],
  [Rob24] and [Col07] depend on the classification of finite simple groups, as do [Bab16], [KL90]
  and [LST26] below;
- for each of twelve cited algorithms, an executable oracle with its specification together with a
  word-RAM code meeting a contract with the cited running time: [MV13] (Voronoi cells), [KB79]
  (Hermite normal form), [FSG23] (shrunk subspaces), [Bab16] (graph isomorphism), constructive
  membership in permutation groups, [SW19] (canonical labeling), [LLL82] (factoring over ℚ), four
  quotient-group algorithms of [KL90] (P16, P15, P11, P6) and [LST26].

`compactLatticeIsomorphismTheorem_of_cited_unbundled` states them as separate hypotheses
(`nonempty_citedResults_iff`). Everything else is proved:

| Layer | Content |
| --- | --- |
| Mathematics of the paper (§§2–6) | Lemmas 1–20, Theorems 2 and 3, Corollaries 1 and 2, Propositions 1 and 2, in a real inner product space and over ℚ |
| Executable algorithm (Level F) | Algorithm 1.1 and `Shell_D` as computable functions, with Theorem 1's output specification (`isCompactIso_lipF`) and an explicit-stack machine computing them |
| Word RAM (Level W) | One fixed program over cslib-frontier's standard basis: multi-word arithmetic, linear algebra, permutation and matrix groups, the transitions of every step, Lemma 18's assembly and Lemma 16 with their own stacks, the driver, input parsing and answer printing, each refining Level F exactly |
| Cost | The executed recursion has at most `2^{2^199 n}` calls (Theorem 3), heights `2^{O(n)} (b + 1)` (Lemma 20), every executed transition costs `2^{O(n)} poly(b)`, hence the instruction bound `2^{c n} (b + 1)^c` at every word size `w ≥ k (n + ⌊log₂ b⌋ + 1)` |

No flaw in the paper's mathematics was found. Lemma 16's height claim for its output basis (its
last sentence) is not part of the balanced-split interface and is proved separately
(`CitedResults.bsBounded_BS`).

## Requirements

- `elan` and Lake
- the Lean version in `lean-toolchain` (`v4.36.0-rc2`), the toolchain of cslib-frontier

Mathlib and cslib are pinned transitively through cslib-frontier; all revisions are recorded in
`lake-manifest.json`.

## Build

From the repository root:

```sh
lake exe cache get
lake build
```

The default target checks every proof module, followed by
[`Audit.lean`](SingleExponentialLIP/Audit.lean). Mathlib's cache supplies precompiled Mathlib;
the needed cslib and cslib-frontier modules are compiled locally.

## Docker Support

Docker provides the pinned toolchain and a Linux build environment:

```sh
docker compose build
docker compose run --rm certificate
```

The named volume `lake-cache` keeps dependencies and build products between runs;
`docker compose down --volumes` discards it.

## The headline statement

[`Statement.lean`](SingleExponentialLIP/Statement.lean) defines
`SingleExponentialLIP.CompactLatticeIsomorphismTheorem`. It asserts one fixed word-RAM program
over the standard basis, with constants `c` and `k > 0`, that does the following for every pair
of positive definite rational Gram matrices. At every word size `w ≥ k (n + ⌊log₂ b⌋ + 1)` it
halts within `2^{c n} (b + 1)^c` instructions. Its output is `none` exactly when
`Iso(G, G') = ∅`, and otherwise a representative `U ∈ Iso(G, G')` with generators of `Aut(G)`.
Here `n` is the source rank and `b` the length of the binary input.

The conventions are explicit in the module:

- the input and output are the standard binary encodings of cslib-frontier (`encRat`,
  `encList`, `encPair`, `encOption`, `encIntBin`), one bit per word;
- every correct output is accepted, since representatives and generators are not unique;
- words of `Θ(n + log b)` bits are required because the algorithm stores `2^{Θ(n)}` words; at this
  width an instruction bound of `2^{O(n)} poly(b)` is equivalent to the paper's bound on bit
  operations.

## Kernel Audit

[`Audit.lean`](SingleExponentialLIP/Audit.lean) recursively checks every declaration in the
`SingleExponentialLIP` namespace and rejects any axiom other than `propext`, `Classical.choice`
and `Quot.sound`.

## Module Organization

| Module | Contents |
| --- | --- |
| [Foundations.lean](SingleExponentialLIP/Foundations.lean) | `Iso(G, G')`, `Aut(G)`, isometry sets as cosets, rank test |
| [Statement.lean](SingleExponentialLIP/Statement.lean) | Encodings and the word-RAM statement of Theorem 1 |
| [Geometry/PointIso.lean](SingleExponentialLIP/Geometry/PointIso.lean) | Transporters of finite sets; Gram-preserving bijections extend to isometries of spans |
| [Geometry/Centering.lean](SingleExponentialLIP/Geometry/Centering.lean) | Centers `o_F`, centered sets, Lemma 4 |
| [Geometry/Packing.lean](SingleExponentialLIP/Geometry/Packing.lean) | `#P ≤ 3^{dim}` for separated points; at most `2D` obtuse unit vectors |
| [Geometry/SphericalCodes.lean](SingleExponentialLIP/Geometry/SphericalCodes.lean) | Tensor-power bound and the spherical-code estimate of Lemma 6 (constant 96) |
| [Lattice/ShortestShell.lean](SingleExponentialLIP/Lattice/ShortestShell.lean) | `λ₁(K)`, `X(K)`, properties (5), Voronoi relevance of shortest vectors |
| [Shell/Quantile.lean](SingleExponentialLIP/Shell/Quantile.lean) | Windows, quota `B`, quantile `s_h` of Eq. (6), Eqs. (8)–(9) |
| [Shell/SubspaceDichotomy.lean](SingleExponentialLIP/Shell/SubspaceDichotomy.lean) | Lemma 7: the objective (10), its least maximizer and the dichotomy |
| [Shell/Threshold.lean](SingleExponentialLIP/Shell/Threshold.lean) | Lemma 6 for configurations (5): star dimension, positivity, recentering, Eqs. (8)–(9) |
| [Geometry/SubspaceIso.lean](SingleExponentialLIP/Geometry/SubspaceIso.lean) | Isometries between subspaces: composition, inverse, restriction, orthogonal sums |
| [Lattice/Restriction.lean](SingleExponentialLIP/Lattice/Restriction.lean) | Lattice and point transporters; Lemma 3; rank identity of Proposition 1 |
| [Groups/CyclotomicBounds.lean](SingleExponentialLIP/Groups/CyclotomicBounds.lean) | Totient bounds and finite unit groups of number fields (Lemmas 10, 12) |
| [Groups/IntegralGroups.lean](SingleExponentialLIP/Groups/IntegralGroups.lean) | Lemma 8: Minkowski-type faithfulness, entry bound (20), finiteness of isometry groups |
| [Groups/ScalarCommutators.lean](SingleExponentialLIP/Groups/ScalarCommutators.lean) | Lemma 13 and its necessary nontriviality hypothesis |
| [Shell/ThresholdBound.lean](SingleExponentialLIP/Shell/ThresholdBound.lean) | Lemma 6, Eq. (7), and the reciprocal bound `1/s ≤ M_h` |
| [Groups/Cosets.lean](SingleExponentialLIP/Groups/Cosets.lean) | Lemma 17 and subgroup-chain length bounds |
| [Lattice/Projection.lean](SingleExponentialLIP/Lattice/Projection.lean) | Local finiteness of projected lattices |
| [Shell/Cut.lean](SingleExponentialLIP/Shell/Cut.lean) | Step 3 of `Shell_D`, Eq. (13) |
| [Shell/Stars.lean](SingleExponentialLIP/Shell/Stars.lean) | Step 5 of `Shell_D`, Eq. (19), and the level decomposition |
| [Cost/WindowCharges.lean](SingleExponentialLIP/Cost/WindowCharges.lean) | Lemma 19: the window-charge sum |
| [Shell/Fibers.lean](SingleExponentialLIP/Shell/Fibers.lean) | Step 4 of `Shell_D`: labels, fibers, Corollary 2's inclusion |
| [Shell/Base.lean](SingleExponentialLIP/Shell/Base.lean) | Step 1 of `Shell_D` and the centered recursion `R_D` |
| [Shell/Assembly.lean](SingleExponentialLIP/Shell/Assembly.lean) | §5.2: `A_g(I)`, `A(I)` (Eq. (28)), Lemma 18's invariant (30), Corollary 2 |
| [Lattice/RationalStructure.lean](SingleExponentialLIP/Lattice/RationalStructure.lean) | Discreteness, independent generators, ℚ- versus ℝ-dimension |
| [Lattice/Relevant.lean](SingleExponentialLIP/Lattice/Relevant.lean) | Voronoi-relevant vectors and Theorem 2's reduction to points |
| [Geometry/Gluing.lean](SingleExponentialLIP/Geometry/Gluing.lean) | Lemma 5: extension of Gram-preserving families and gluing of piece isometries |
| [Shell/Branch.lean](SingleExponentialLIP/Shell/Branch.lean) | Step 2 of `Shell_D`: eligible pivots, rational stars, the intrinsic cut |
| [Cost/CallTree.lean](SingleExponentialLIP/Cost/CallTree.lean) | Theorem 3: the potential argument bounding leaves and nodes of valid call trees |
| [Cost/AssemblyCount.lean](SingleExponentialLIP/Cost/AssemblyCount.lean) | Lemma 18: Eq. (31) and the call count `2^{cw} M²` |
| [Cost/PivotCount.lean](SingleExponentialLIP/Cost/PivotCount.lean) | Eq. (34): `k ⌊log₂ A⌋ ≤ 16 d` |
| [Shell/Children.lean](SingleExponentialLIP/Shell/Children.lean) | Centered fibers and levels have smaller dimension (Proposition 2) |
| [Shell/Greedy.lean](SingleExponentialLIP/Shell/Greedy.lean) | Step 5: the greedy chain of star spans, its stopping index and distinct pivots |
| [Lattice/RationalForm.lean](SingleExponentialLIP/Lattice/RationalForm.lean) | Rational forms: projections, centers, discreteness, ranks |
| [Cost/PotentialTree.lean](SingleExponentialLIP/Cost/PotentialTree.lean) | The potential call tree of Algorithm 1.1 and `Shell_D` |
| [Cost/PotentialTreeFacts.lean](SingleExponentialLIP/Cost/PotentialTreeFacts.lean), [Cost/PotentialTreeValid.lean](SingleExponentialLIP/Cost/PotentialTreeValid.lean) | Validity of the potential call tree and its `2^{2^199 n}` node bound |
| [Lattice/GramRealization.lean](SingleExponentialLIP/Lattice/GramRealization.lean) | Realizing rational Gram matrices in Euclidean space; the bridge to lattice transporters |
| [Groups/AbelianSections.lean](SingleExponentialLIP/Groups/AbelianSections.lean) | Lemma 12, first part, with the Kovács–Praeger bound as a hypothesis |
| [WordRAM/Bignum/Basic.lean](SingleExponentialLIP/WordRAM/Bignum/Basic.lean) | Canonical multi-word blocks (`Nat.digits` in base `2^{⌊w/2⌋}`), frame lemmas, conventions |
| [WordRAM/Numbers.lean](SingleExponentialLIP/WordRAM/Numbers.lean) | Memory representation of integers, rationals, vectors and matrices |
| [WordRAM/Bignum/](SingleExponentialLIP/WordRAM/Bignum/) `Compare`, `Add`, `Sub`, `Shift`, `Mul`, `DivMod`, `Gcd`, `Int`, `IntDiv` | Word-RAM routines with `ExecWithin` contracts and explicit instruction bounds |
| [WordRAM/Bignum/Bits.lean](SingleExponentialLIP/WordRAM/Bignum/Bits.lean) | Reading and writing the binary encodings of numbers (input parsing, output printing) |
| [Cost/PotentialTreeFuel.lean](SingleExponentialLIP/Cost/PotentialTreeFuel.lean) | Fuel sufficiency (depth `O(n)`) of the potential call tree |
| [Algorithm/Ambient.lean](SingleExponentialLIP/Algorithm/Ambient.lean) | Rational coordinates, their realization, and exact orthogonal projections |
| [Algorithm/](SingleExponentialLIP/Algorithm/) `Oracles`, `CitedOracles`, `Interfaces` | Cited algorithms as oracle structures (function and specification); interfaces for Corollary 1 and Lemma 16 |
| [Algorithm/](SingleExponentialLIP/Algorithm/) `Lattices`, `Hermite`, `HNFFromSquare`, `GramRealize`, `ShortestShellF`, `ShellChainF`, `LatticeFilter`, `LatticeStepF` | Lattice side of the executable algorithm (Lemmas 1–3, Theorem 2, Algorithm 1.1's lattice level) |
| [Algorithm/](SingleExponentialLIP/Algorithm/) `ShellData`, `Dichotomy`, `BranchF`, `GramGraph`, `BaseCosets`, `Step3F`, `GlueF` | Finite side (`Shell_D` Steps 1–3, Lemmas 4, 5, 7) |
| [Algorithm/](SingleExponentialLIP/Algorithm/) `SLP`, `PermGroups`, `MatrixGroups`, `Cosets`, `TupleTransporter`, `Isotypic` | Group layer (straight-line programs, permutation groups, Lemma 8, compact cosets, Lemmas 11, 15, 17) |
| [Groups/CentralSimpleIndex.lean](SingleExponentialLIP/Groups/CentralSimpleIndex.lean), [Groups/RadicalBase.lean](SingleExponentialLIP/Groups/RadicalBase.lean) | Lemma 12 (second part) and Lemma 9's existence argument |
| [Cited/Structural.lean](SingleExponentialLIP/Cited/Structural.lean) | Structural cited results as hypotheses ([HM16], [GK00], [Col07], [Rob24]) |
| [Cost/Heights.lean](SingleExponentialLIP/Cost/Heights.lean) | Heights and Lemma 1's bounds |
| [WordRAM/LinAlg/](SingleExponentialLIP/WordRAM/LinAlg/) `Bareiss`, `RatSolve`, `RatVec`, `Proj`; [WordRAM/Bignum/Rat.lean](SingleExponentialLIP/WordRAM/Bignum/Rat.lean); [WordRAM/IO.lean](SingleExponentialLIP/WordRAM/IO.lean) | Word-RAM rationals, linear algebra and input/output |
| [Final.lean](SingleExponentialLIP/Final.lean), [FinalCompose.lean](SingleExponentialLIP/FinalCompose.lean), [FinalCompose2.lean](SingleExponentialLIP/FinalCompose2.lean) | `CitedResults`, the guarded oracles, the reduction of Theorem 1 to the remaining codes and their costs |
| [Main.lean](SingleExponentialLIP/Main.lean) | **Theorem 1 on the word RAM from the cited results** |
| [Audit.lean](SingleExponentialLIP/Audit.lean) | Recursive axiom audit |

## Dependencies and Licensing

cslib-frontier is pinned to commit `8d2c13693386a60dd7ea085d3fb64f1fde9bd17f`; it supplies the
word-RAM model and the standard encodings, and pins cslib and Mathlib.

This repository is licensed under Apache License 2.0; see [`LICENSE`](LICENSE).
