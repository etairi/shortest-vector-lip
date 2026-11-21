# Lean Certificate for Single-Exponential Lattice Isomorphism

This repository is a Lean 4 formalization, in progress, of the manuscript
*Lattice Isomorphism in Single-Exponential Time via the Geometry of Shortest Vectors*.
The target is the paper's Theorem 1 together with its running time, stated on the word RAM of
[cslib-frontier](https://github.com/cslib-community/cslib-frontier).

## Status

The headline statement is fixed and is **not yet proved**. Modules join the default build only
when they compile with no `sorry` and no axioms beyond Lean's standard foundations.

| Component | Status |
| --- | --- |
| Problem objects `Iso(G, G')`, `Aut(G)` (Eq. (1)) and the coset identity | Proved |
| Word-RAM statement of Theorem 1 (`CompactLatticeIsomorphismTheorem`) | Stated |
| Point-set transporters and the extension of Gram-preserving bijections (§2, §3.3 Step 1) | Proved |
| Lemma 4 (centering) | Proved |
| Shortest shells: `λ₁`, symmetry, separation, `#X ≤ 3^r`, first step of Lemma 2 | Proved |
| Lemma 6 (correlation quantile), including the bound (7) with `c = 1/64`, `D₀ = 2^192` | Proved |
| Lemma 7: supermodularity, least maximizer, both alternatives, invariance | Proved (the computation via [FSG23] is not yet formalized) |
| Lemma 3 (lifting through a shortest span) and the rank identity of Proposition 1 | Proved |
| Lemmas 10 and 12: `k ≤ 2φ(k)²`, `k ≤ 4^{φ(k)}`, finite unit groups of number fields | Proved |
| Lemma 8 (faithful reductions modulo 3 and 2, Eq. (20)); finiteness of `GL_d(ℤ) ∩ O(Q)` | Proved |
| Lemma 13 (scalar commutator characters), for nonzero central algebras | Proved |
| Lemma 17 (merging cosets) and the generator-count bound `2^k ≤ #G` | Proved |
| Projections of lattices away from lattice subspaces are lattices | Proved |
| Step 3 of `Shell_D`, Eq. (13): two lattice calls at an intrinsic cut | Proved |
| Step 5 of `Shell_D`, Eqs. (16), (17), (19): spanning stars; invariance of the threshold, neighbors and pivots; level decomposition | Proved |
| Lemma 19, summation of the level-edge charges over windows (`≤ 5000 D`) | Proved |
| Step 4 of `Shell_D` and Corollary 2: label maps, fibers carried to fibers, `D(I) = Iso(X, X')` | Proved |
| Step 1 of `Shell_D` and `R_D`: Gram-graph transporter, rejections, centering | Proved |
| Lemma 18, invariant (30): `A(I) ⊆ D(I) ⊆ Iso(X, X')` through any balanced split | Proved (the split of Lemma 16 and the call count (32) are not yet formalized) |
| Rational structure of lattices: ℚ- and ℝ-independence agree; clearing denominators | Proved |
| Theorem 2, reduction to points: relevant vectors generate `K`; `uK = K'` iff `uV(K) = V(K')` | Proved (relevance is defined by Voronoi's coset criterion) |
| Lemma 5 (gluing): compatible piece isometries glue uniquely, and only compatible ones do | Proved (the computation is not yet formalized) |
| Step 2 of `Shell_D`: Lemma 7 over ℚ on the stars; the cut is intrinsic; ℚ- and ℝ-ranks agree | Proved |
| Theorem 3, counting: valid call trees of rank `n` have at most `2^{2^198 n}` leaves and `2^{2^199 n}` nodes | Proved |
| Depth of the potential call tree: fuel `6 rank + 2` suffices, after which the tree no longer changes | Proved |
| The potential call tree of Algorithm 1.1 (all five steps of `Shell_D`) is valid, so it has at most `2^{2^199 n}` nodes, for lattices in a rational form | Proved (the per-node bit cost and the matching of the potential tree to an executable algorithm are not yet formalized) |
| Lemma 18, call count `N(w, M) ≤ 2^{3(a+2)w} M²` and Eq. (31) | Proved for abstract trees |
| Step 5 greedy pivots: distinct, `k ≤ ⌈dm/R⌉`, and `k ⌊log₂ A⌋ ≤ 16 d` (Eq. (34)) | Proved |
| Rational forms: rational projections and centers, discreteness of integer spans, ℚ- and ℝ-ranks | Proved |
| Bridge from rational Gram matrices to real lattices: `isoMatrices G G' ≃ latticeTransporter K K'`, `aut G ≃* Aut(K)` | Proved |
| Lemma 12, first part: abelian sections `≤ 2w² · 3^{m/3}` | Proved, assuming [KP89] (a stated hypothesis) |
| Word-RAM multi-word arithmetic: compare, copy, add, subtract, multiply, shifts, bit tests, division with remainder, binary gcd; signed integers with Euclidean division; bit-string input and output | Proved (exact instruction bounds, at every word size `w ≥ 2`) |
| Exact rational coordinates: realization in Euclidean space and orthogonal projections computed by cslib-frontier's verified Bareiss solver | Proved |
| Executable algorithm (Level F), proved against the mathematics for every oracle meeting its specification: Lemma 1 (spans, kernels, sections, projections), the Gram realization of Theorem 2's proof, Lemma 2 (relevant vectors, shortest shells), the projection chain and the lattice level of Algorithm 1.1 (Proposition 1, Lemma 3, Theorem 2), Step 1 (Gram-graph transporter), Step 2 (thresholds, Lemma 7 via shrunk subspaces, branch selection matching the potential call tree), Step 3 (Eq. (13)), Lemma 4 (`R_D`), Lemma 5 (gluing), Lemma 11 (2-adic lifting), Lemma 15 (isotypic summands), compact cosets and Lemma 17 | Proved |
| Permutation-group layer (orbits, Schreier generators, pruning, pointwise stabilizers, orders) and integral matrix groups on `M/3M` (Lemma 8, computational side) | Proved, on a constructive-membership oracle |
| Lemma 12, second part (central simple algebras: base change, Skolem–Noether for matrix algebras, Jordan's theorem) | Proved, assuming [Col07] |
| Lemma 9, existence of a base tuple with trivial stabilizer | Proved, assuming [HM16] |
| Lemma 1 height bounds (`m^{O(1)}(H+1)` with explicit constants) and LDL entries as ratios of minors | Proved |
| Cited results stated as explicit hypotheses with verbatim source quotes: [KB79] (square Hermite normal form; the row-style form is derived), [MV13], [KL90] (P6, P11, P15, P16 and constructive membership), [LST26], [SW19], [Bab16], [FSG23], [LLL82], [HM16], [GK00], [Col07], [Rob24], [KP89] | Stated |
| Word-RAM realization: multi-word integers and rationals, Bareiss elimination, the rational solver, vectors, matrices, orthogonal projections, input parsing and answer printing | Proved (exact instruction bounds) |
| Remaining: Corollary 1, Lemmas 10, 14, 16, 18 and Steps 4–5 at Level F; the mutual recursion and Proposition 2 at Level F; Level W for the group layer and the recursion; Lemma 20 and Theorem 3's cost assembly; the final theorem | In progress |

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
| [Audit.lean](SingleExponentialLIP/Audit.lean) | Recursive axiom audit |

## Dependencies and Licensing

cslib-frontier is pinned to commit `8d2c13693386a60dd7ea085d3fb64f1fde9bd17f`; it supplies the
word-RAM model and the standard encodings, and pins cslib and Mathlib.

This repository is licensed under Apache License 2.0; see [`LICENSE`](LICENSE).
