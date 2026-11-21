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
| Sections 2–7 | In progress |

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
| [Audit.lean](SingleExponentialLIP/Audit.lean) | Recursive axiom audit |

## Dependencies and Licensing

cslib-frontier is pinned to commit `8d2c13693386a60dd7ea085d3fb64f1fde9bd17f`; it supplies the
word-RAM model and the standard encodings, and pins cslib and Mathlib.

This repository is licensed under Apache License 2.0; see [`LICENSE`](LICENSE).
