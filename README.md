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

([`Main.lean`](ShortestVectorLIP/Main.lean); its axioms are `propext`, `Classical.choice` and
`Quot.sound`). [`CitedResults`](ShortestVectorLIP/Final.lean) bundles the results that the
paper cites rather than proves and that this repository does not prove either, each stated as
close to its source as possible. They are all structural theorems on finite groups: every
algorithm the paper cites is implemented (see below), so `CitedResults` is a proposition.

- two structural theorems: [Rob24] (Theorem 1.2(i), the bound on the Fitting subgroup: a
  nilpotent normal subgroup of index at most `60^{n-1}` in finite linear groups with no
  alternating composition factor of degree greater than six, the paper's hypothesis; its abelian
  form, Corollary 1.7, is not proved in full in [Rob24] and is not used), and [Col07] Theorem A
  (Jordan's theorem, kept in the weaker form "index at most `(2n)^{42n}` for `n ≥ 71`" instead of
  `(n + 1)!`). Both depend on the classification of finite simple groups;
- three results on finite groups tied to the classification, bundled as `CFSGConsequences`
  ([`Cited/CFSGConsequences.lean`](ShortestVectorLIP/Cited/CFSGConsequences.lean)): [GK00]
  (finite nonabelian simple groups are 2-generated) and Schreier's conjecture (the outer
  automorphism group of a finite simple group is solvable), both consequences of the
  classification, and the Feit–Thompson theorem (finite groups of odd order are solvable), the odd
  order theorem on which the proof of the classification builds. All three follow from AxiomMath's
  Lean libraries: Feit–Thompson is proved in AxiomMath/CFSG, Schreier's conjecture follows from its
  theorem for the groups of the catalog together with the classification it proves (as in
  AxiomMath/LeanEval-solutions), and [GK00] is proved in AxiomMath/CFSGCorollary. The optional
  CFSG build mode (see [Build](#build)) discharges all three: Schreier's conjecture and the
  Feit–Thompson theorem from AxiomMath/CFSG, and [GK00] from AxiomMath/CFSGCorollary.

`compactLatticeIsomorphismTheorem_of_cited_unbundled` states them as separate hypotheses,
`CFSGConsequences ∧ RobinsonBound ∧ CollinsTheoremA` (`nonempty_citedResults_iff`). So the
hypotheses left are [Rob24], [Col07] Theorem A and `CFSGConsequences` ([GK00], Schreier's
conjecture, the Feit–Thompson theorem) in the default build, and only [Rob24] and [Col07] Theorem
A in the CFSG mode.

[HM16] Theorem 1.1, which Lemma 9 uses, is proved for solvable groups:
[`Groups/HM16/`](ShortestVectorLIP/Groups/HM16/) proves `HM16.halasiMaroti_holds : HalasiMaroti`
with no hypothesis, and `CitedResults.halasiMaroti` supplies it. `HalasiMaroti` states the theorem
as the paper uses it: a solvable completely reducible subgroup of `GL(n, 𝔽_p)` has a strong base
of size 3, and of size 2 when `p ≥ 5`. [HM16] (Z. Halasi and A. Maróti, *The minimal base size for
a p-solvable linear group*, Proc. Amer. Math. Soc. 144 (2016)) states it for `p`-solvable groups;
its proof of the general case uses the classification of finite simple groups in the case of
almost quasisimple groups (§10), which does not arise for solvable groups. The proof follows
[HM16] and the works it rests on:

- for `p ∈ {2, 3}`, Á. Seress, *The minimal base size of primitive solvable permutation groups*
  (J. London Math. Soc. (2) 53 (1996)): bases of size 3 for primitive solvable linear groups over
  `𝔽₂` and `𝔽₃` (his Theorem 2.1), from the structure of maximal primitive solvable linear groups
  after D. A. Suprunenko, *Matrix Groups* (§§19–20), and D. Gluck and O. Manz (Bull. London Math.
  Soc. 19 (1987), Proposition 4), the Pálfy–Wolf bound as proved in O. Manz and T. R. Wolf,
  *Representations of Solvable Groups* (Theorem 3.5), and bounds on solvable subgroups of small
  symplectic groups; Seress's distinguishing colourings of solvable permutation groups (his
  Theorem 1.2) for imprimitive groups; and [HM16] §§3–4 for strong bases and completely
  reducible groups;
- for `p ≥ 5`, [HM16] §§3–8, with §5 of Z. Halasi and K. Podoski, *Every coprime linear group
  admits a base of size two* (Trans. Amer. Math. Soc. 368 (2016); arXiv:1212.0199v2) for the
  groups of symplectic type, and with the two lemmas that [HM16] §7 cites from M. W. Liebeck and
  A. Shalev (J. Algebra 252 (2002), Lemma 3.3(ii)) and from P. Kleidman and M. Liebeck's book on
  the finite classical groups (Lemma 4.4.3(ii)) reproved.

The cases that Seress and Halasi–Podoski settle with GAP (Seress's in `GL(4, 3)`, `GL(6, 2)` and
`GL(8, 3)`, and Halasi–Podoski's Theorem 5.9(3) in `GL(4, 5)`) are proved by orbit-product
certificates checked by the kernel (`decide +kernel`, no `native_decide`). A close reading of the
sources found the following points. Each is repaired or avoided in the formalization; none changes
the statement of [HM16] Theorem 1.1 for solvable groups.

- Seress 1996:
  - the proof of Lemma 2.4 for `e ≥ 5` treats `p^a ≥ 9`, `7` and `5` and skips `p^a ∈ {3, 4, 8}`;
    at `(p^a, e) = (3, 8)` its inequality (3) is false (`10080 > 6560`). That pair is one of the
    computer cases. The formalization replaces (3) by a count over the cosets of `A` in `B`,
    which covers every other case;
  - Theorem 3.1 needs the second clause of Theorem 2.1 (at least five non-equivalent bases of
    size 3 when no base of size 2 exists). Among the computer cases, the text checks it only for
    `e = 8`; the certificates also prove it in `GL(4, 3)` and `GL(6, 2)`;
  - in the proof of Lemma 2.10, the reason "`D∘D` contains elements of determinant −1" is false:
    in its 4-dimensional representation over `𝔽₃` every element of `D∘D` has determinant 1. The
    formalization proves and uses the weaker bound 2304 instead of 1152, which avoids that step;
  - in the printed inequality (5) of Lemma 2.5, the exponent can be read as `⌊e/4⌋` or as
    `⌈e/4⌉`. The proof gives the ceiling, which the formalization uses; with the floor, (5) fails
    at `(p^a, e) = (4, 9)`;
  - the fact that `Sp(4, 2) ≅ S₆` has no element of order 15, which bounds
    `|ΓL(1, 16) ∩ Sp(4, 2)|` by 20, is replaced by the weaker bound 50, proved directly from the
    symplectic form; it suffices.
- Halasi–Podoski §5:
  - Theorem 5.13 (the non-monomial case `r = 2`, `q ≡ 3 mod 4`) has no proof ("Omitted."), and
    Theorem 5.14, which rests on it, is only sketched. Both are proved here; two sub-claims of
    Theorem 5.13 are inaccurate as stated (2(c) depends on the choice of basis, 3(c) fails in
    dimension 4) and are not needed;
  - §5 asserts, without proof, that `N = R ∘ Z` with `R` extraspecial. This does not follow from
    the assumptions of §5 (a counterexample has `q = 19`, `r = 3`). It holds when `N/Z` is a
    minimal normal subgroup of `G/Z`, which [HM16] §8 supplies, and the formalization proves it
    from that;
  - [HM16] relies on Remark 5.15 (§5 uses coprimality only for `q = 4`, `n = 3` and for `q = 3`,
    `n = 2^k`), which the source leaves to the reader to check. The formalization proves what
    [HM16] uses of §5 for every finite field of characteristic at least 5, without coprimality.
- [HM16]:
  - Theorem 3.1(1) uses Hering's theorem; for solvable groups in characteristic at least 5 an
    elementary argument replaces it (a primitive solvable subgroup of `GL(2, q)` has order prime
    to `p`). §5 uses Theorem 2.3 of Halasi–Podoski, which rests on lists of primitive groups
    obtained with the classification and GAP; Seress's Theorem 1.2 replaces it;
  - in §6, Theorem 6.1 applies Corollary 3.2 to a subgroup `H` without showing that `H` contains
    the scalars `T^×`, which Corollary 3.2 assumes, or that `H` is completely reducible over `T`,
    and writes `p^d` for `q^d` in its count. The formalization proves Corollary 3.2(1) without
    the scalars, proves the complete reducibility by Clifford's argument over `T`, and replaces
    the count by a union bound;
  - §7 writes `G/Z ≅ (G₁/Z) × (G₂/Z)`, but `G` is only a subdirect product; the argument needs
    only that `G₁` and `G₂` are solvable and irreducible, which holds.

Jordan's theorem in its original form, [Col07] Corollary 3, which Lemma 12 uses for the degrees
`n ≤ 70` that Theorem A does not cover, is proved:
[`Groups/Jordan.lean`](ShortestVectorLIP/Groups/Jordan.lean) follows Müller's note [Mul26] (P.
Müller, *A note about Jordan's bound on the size of finite linear groups*,
[arXiv:2603.15813](https://arxiv.org/abs/2603.15813)), a variant of Frobenius's argument that uses
neither the classification nor the spectral theorem, and gives every finite subgroup of `GL(n, ℂ)`
an abelian normal subgroup of index at most `25^{n²}`. The paper also cites [KP89] (abelian
quotients of permutation groups of degree `n` have order at most `3^{n/3}`) for Lemma 12. Lemma 14
uses that bound only through `3^{m/3} ≤ 2^m`, and
[`AbelianQuotientBound.lean`](ShortestVectorLIP/Groups/AbelianQuotientBound.lean)
proves the weaker `2^n` without [KP89] and without the classification of finite simple groups.
So [KP89] is not a hypothesis. [KP89] itself is also formalized faithfully in
[`Groups/KovacsPraeger/`](ShortestVectorLIP/Groups/KovacsPraeger/):
- its theorem for p-groups, (14), with its equality case, including its (10), (12) and (11) (the
  degree-8 case the authors leave to the reader);
- the first sentence of its Theorem;
- all three sentences of its Corollary.

`kovacsPraeger` proves the bound, so Lemma 12 holds exactly as stated, with no hypothesis. The
written proof of the Corollary's first sentence skips a step: a quotient of a group with the
prime-divisor property need not have it. The formalization repairs it by inducting on a bound
that quotients preserve. Likewise, constructive membership in permutation groups, which the paper cites
from [KL90], is implemented: [`SchreierSims.lean`](ShortestVectorLIP/Algorithm/SchreierSims.lean)
runs an iterative form of Sims's algorithm after Knuth, with a proof of correctness and a bound of
`N^3 + N^2` steps, and `WordRAM/Groups/SchreierSimsW*.lean` runs it on the word RAM within
`2000 (N + |S| + 1)^9` instructions. The Hermite normal form, which the paper cites from [KB79], is
implemented too: [`HNFMod.lean`](ShortestVectorLIP/Algorithm/HNFMod.lean) computes it modulo
`|det A|`, with the determinant from Bareiss elimination, so that every stored number is at most
`|det A|`, and `WordRAM/Lattice/HNFModW*.lean` runs it on the word RAM in time polynomial in the
bit size of the input. Factoring over ℚ, which the paper cites from [LLL82], is implemented by
LLL82's own algorithm: [`LLL/`](ShortestVectorLIP/LLL/) formalizes their §1 (reduced bases and the
basis reduction algorithm), [`Factoring/`](ShortestVectorLIP/Factoring/) their §§2–3 (the
resultant and the least prime not dividing it, Berlekamp's algorithm, Hensel lifting, the lattice
of (2.6), Propositions (2.5)–(2.16), the algorithms (3.1), (3.3), (3.5) and Theorem (3.6)), with
gcds by fraction-free elimination instead of the subresultant algorithm, and
`WordRAM/FactorLLL82/` runs it on the word RAM within `(33 (s + 1))^33` instructions for an input
of size `s`. The Voronoi-relevant vectors, which the paper cites from [MV13], are computed by the
deterministic Voronoi cell algorithm of Micciancio and Voulgaris: [`MV13/`](ShortestVectorLIP/MV13/)
formalizes §§2–4 of their full version (with the call on `2B_n` that their printed Algorithm 2
needs), and `WordRAM/MV13/` runs it on the word RAM within `2^{32 k} (32 (s + 1))^32` instructions
for rank `k` and input size `s`. The smallest shrunk subspace of Lemma 7, which the paper cites
from [FSG23], is computed by the deterministic algorithm of Ivanyos, Qiao and Subrahmanyam [IQS18]:
[`ShrunkSubspace/`](ShortestVectorLIP/ShrunkSubspace/) formalizes second Wong sequences, blow-ups
and [FSG23] Theorem 3.14 (the denominator bound of the projector),
[`ShrunkSubspace/IQS/`](ShortestVectorLIP/ShrunkSubspace/IQS/) the algorithm of [IQS18] (the rank
increment, the constructive regularity lemma and the main loop of their Theorem 1.5),
[`Algorithm/ShrunkIQS.lean`](ShortestVectorLIP/Algorithm/ShrunkIQS.lean) the oracle, and
`WordRAM/IQS/` runs it on the word RAM within `(2883 (s + 1))^2883` instructions for an input of
size `s`. The canonical labeling of hereditarily finite objects, which the paper cites from [SW19]
for Corollary 1, is computed by the algorithm of Schweitzer and Wiebking:
[`Algorithm/SW19/`](ShortestVectorLIP/Algorithm/SW19/) formalizes CL_Point, CL_Diag, CL_Int,
CL_Hyper, CL_Set and CL_Object (Lemmas 3, 5, 8, 12, 15 and Theorem 17 of their full version, with
the coset toolkit, canonical keys and the bounds on call trees and sizes), over the Schreier–Sims
oracle, [`Algorithm/CanonSW19.lean`](ShortestVectorLIP/Algorithm/CanonSW19.lean) the oracle, and
`WordRAM/SW19/` runs the six procedures as one coroutine on the generic driver, one fixed program,
within `2^{c N} (c (s + 1))^c` instructions for an object over `Fin N` of size `s` (the constant `c`
is a computable term read off the existence proof of the bound, see *Computability* below). The quotient-group algorithms of [KL90] that Lemmas 9 and 10 cite
(P16(i), P15(i), P11(iii), P6(i)) and [LST26] Theorem 2.11 are implemented as well
([`Algorithm/KL90/`](ShortestVectorLIP/Algorithm/KL90/)), on the inputs on which the paper's
proofs apply them: the specifications in
[`CitedOracles.lean`](ShortestVectorLIP/Algorithm/CitedOracles.lean) restrict the inputs of P15(i),
P11(iii), P6(i) and of [LST26]'s minimality and keep the cited conclusions; P16(i) holds for
every normal `K`. They follow E. M. Luks, *Computing the composition factors of a permutation
group in polynomial time* (Combinatorica 7, 1987) and *Permutation groups and polynomial-time
computation* (DIMACS Ser. 11, 1993). The radical chain of Luks 1993 §9 maps `G` onto `G/Rad G`,
acting on the same points: each round finds a nontrivial solvable normal subgroup of the current
image and divides out an abelian normal subgroup by Luks's action of his Lemma 9.5. The solvable
normal subgroup is found by SOL-NORM, which targets the solvable radical directly, because Luks's
`p`-NORM (Lemma 9.4) need not terminate (for `G = C_6`, `p = 2`, its second recursive call is on
`G` again). Centralizers, P6(i), are computed in the image of the radical chain (Luks 1993,
Proposition 7.3). The socle, P15(i), is generated by the simple factors found with Luks's
simplicity test (Luks 1987 §5) and their conjugates; the solvable radical of a quotient, P16(i),
recurses through these factors and the action on them. A chief series of a
quotient `G/K` that is a direct product of nonabelian simple groups, P11(iii), is computed by
Luks's chain of maximal normal subgroups (Luks 1987 §6). The simplicity test uses Schreier's
conjecture and the Feit–Thompson theorem, so P16(i), P15(i) and P11(iii) rest on them; P6(i)
uses no cited result. A faithful permutation representation of a nonabelian simple quotient,
[LST26] Theorem 2.11, is computed by Luks's coset trick and the primitive action on the cosets of
a maximal subgroup; for alternating quotients `Alt(t)`, `t ≥ 5` (the paper uses minimality only
for `Alt(t)`, `t ≥ 7`), a search after Kantor's Lemma 6.1 (J. Algorithms 6, 1985) finds the
natural action, whose degree is minimal. Kantor's own overgroup argument in his §7 is not
followed: its Case 1 claim is false for `k ≥ 2`, and
[`Groups/AltRecognition/`](ShortestVectorLIP/Groups/AltRecognition/) proves the completeness of
the search instead. This algorithm uses no cited result. All five run on the word RAM
([`WordRAM/KL90/`](ShortestVectorLIP/WordRAM/KL90/)), each as one fixed program over the
Schreier–Sims code, within `(c (s + 1))^c` instructions (the constants are computable terms read
off the proofs in the same way).

Graph isomorphism, which the paper cites from [Bab16] for Step 1 of `Shell_D` (isomorphism of
vertex-colored graphs, within `2^{c ⌊log₂ (n + 2)⌋^c}` instructions for `n` vertices in all), is
implemented with the vendored graph-iso-lean (see [Vendored code](#vendored-code)), a Lean
formalization of Babai's quasipolynomial algorithm in an explicit cost language. graph-iso-lean
does not use the classification of finite simple groups: it uses Pyber's CFSG-free form of the
lemma on alternating quotients (Babai's Lemma 8.2.4) and a logarithmic-squared transitivity
bound proved without Wielandt's theory in place of Cameron's theorem, and its bound has exponent
8, `2^{c (⌊log₂ n⌋ + 1)^8}`; the contract only asks for some constant `c`. The implementation has
three steps:

- [`Bab16/`](ShortestVectorLIP/Bab16/) reduces colored graphs to graph-iso-lean's string
  isomorphism. It encodes the two graphs as strings on the points that graph-iso-lean's graph
  entry uses (one per vertex and one per ordered pair), and writes at each vertex point a color
  key, the index of the color's first occurrence. The lift of `Sym(n)` never maps a vertex point
  to a pair point, so string isomorphism becomes exactly colored-graph isomorphism. With
  graph-iso-lean's unconditional headline `mainSolve_final`, this gives a closed program
  `babEntry` of its cost language computing the oracle `babOracle` within cost
  `2^{c (⌊log₂ n⌋ + 1)^8}`, `n = Γ.n + Δ.n` (`babEntry_runs`).
- A verified compiler translates the closed program into an abstract machine with an explicit
  environment and return stack (`amCode`, `WordRAM/Bab16/AM*.lean`). Every run of the
  cost-language semantics is simulated by a run of the machine whose weight is linear in the cost
  (`amCode_sim`), and a run of weight `W` keeps numbers below `2^B` below `2^{B + W}`
  (`Steps.bnd`).
- A word-RAM interpreter loop (`WordRAM/Bab16/W*.lean`) dispatches on the machine's label through
  a balanced tree over the compiled instructions and runs each instruction, the 27 primitives
  included, on multi-word data (`step_sim`, `amLoop_sim`). With the conversion of the two input
  graphs (`glueC_spec`), this gives `babCode : GraphIsoCode babOracle` (`WordRAM/Bab16/WCode.lean`),
  which `CitedResults.CG` supplies.

Every lemma about the machine is proved for an arbitrary compiled program and only instantiated at
the compiled program `babAM`, which is never evaluated, not even by the kernel (it is far too
large: merely counting the nodes of the closed solver in the kernel took minutes and tens of GB).
The time constant `babC` of `babCode` is a computable term, built from the constant of
`babAM_runs` (read off its proof by `extract_witness`, see *Computability* below) and from static
quantities of `babAM`.
`CitedResults.GO` and `CitedResults.CG` are irreducible definitions with value lemmas `GO_eq`,
`CG_eq`, so that no proof downstream unfolds them. This uses no cited result.

Everything else is proved:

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
- the Lean version in `lean-toolchain` (`v4.36.0`), the toolchain of Mathlib's `v4.36.0` tag

Mathlib is pinned in `lakefile.lean` to its `v4.36.0` tag; cslib is pinned transitively through
cslib-frontier; all revisions are recorded in `lake-manifest.json`.

## Build

From the repository root:

```sh
lake exe cache get
lake build
```

The default target checks every proof module, the root module
[`ShortestVectorLIP.lean`](ShortestVectorLIP.lean), which imports all of them, and
[`Audit.lean`](ShortestVectorLIP/Audit.lean). It also builds the vendored graph-iso-lean library
and its audit (see [Vendored code](#vendored-code)). Mathlib's cache supplies precompiled Mathlib;
the needed cslib and cslib-frontier modules are compiled locally.

This default build does not depend on the classification of finite simple groups (CFSG): the
headline theorem takes the three results tied to it, bundled as `CFSGConsequences` ([GK00],
Schreier's conjecture, the Feit–Thompson theorem), as hypotheses, together with the other cited
results.

### Optional CFSG mode

```sh
lake exe cache get
sudo sysctl -w vm.max_map_count=4194304   # Linux: see the requirements below
ulimit -n 1048576                         # not needed in our tests, harmless
lake build -R -Kcfsg=on
```

With `-Kcfsg=on`, Lake also requires [AxiomMath/CFSG](https://github.com/AxiomMath/CFSG) (commit
`b74053fde8c09f763d5537cedc5270ef8a8676b0`) and
[AxiomMath/CFSGCorollary](https://github.com/AxiomMath/CFSGCorollary) (commit
`22c642fc61d6a010107d71559357365cfc4459cf`), both on Lean v4.36.0 and Mathlib `fc4f59e`: the same
toolchain and Mathlib as this repository. AxiomMath/CFSG proves TauCeti's
`ClassificationStatement`; AxiomMath/CFSGCorollary proves from it that every finite simple group
is generated by two elements. The build also checks the library
[`ShortestVectorLIPWithCFSG`](ShortestVectorLIPWithCFSG/), which proves the three consequences of
the classification that the default build assumes, from AxiomMath's results: Schreier's
conjecture ([`Schreier.lean`](ShortestVectorLIPWithCFSG/Schreier.lean)), the Feit–Thompson
theorem ([`FeitThompson.lean`](ShortestVectorLIPWithCFSG/FeitThompson.lean)) and [GK00]
([`GuralnickKantor.lean`](ShortestVectorLIPWithCFSG/GuralnickKantor.lean),
`guralnickKantor_holds : GuralnickKantor.{0}`). It then states Theorem 1 without them
([`Main.lean`](ShortestVectorLIPWithCFSG/Main.lean)):

```lean
theorem compactLatticeIsomorphismTheorem_of_citedCore (h : CitedResultsCore) :
    CompactLatticeIsomorphismTheorem
```

What remains a hypothesis is `CitedResultsCore`: [Rob24] and [Col07] Theorem A. These are not
consequences of the classification that AxiomMath proves.
`compactLatticeIsomorphismTheorem_of_cfsg_unbundled` takes them as
`RobinsonBound ∧ CollinsTheoremA`. ([HM16] is a hypothesis of neither build: it is proved for
solvable groups, see [Status](#status). Neither is any cited algorithm: all are implemented,
[Bab16] without the classification.)

[`Audit.lean`](ShortestVectorLIPWithCFSG/Audit.lean) checks that the declarations of this library,
including everything they use from AxiomMath's proofs of the classification and of two-generation,
depend only on `propext`, `Classical.choice` and `Quot.sound`.

- **Pass `-R` whenever you switch modes.** Lake caches the configuration together with the `-K`
  options of its last reconfiguration.
  - Without `-R`, `lake build -Kcfsg=on` silently keeps the previous mode.
  - After a CFSG-mode command, every later `lake` command stays in that mode until `lake build -R`.
- **Requirements of the import.** Lean maps every imported `.olean` file into memory, and a
  module that imports the classification maps the files of about 240,000 modules.
  - On Linux, `vm.max_map_count` must be well above one million. The default is 65,530; even
    1,048,576 failed with "failed to read file '….olean.private'", every `mmap` returning `ENOMEM`.
    Our runs peaked at about 1.2 million mappings per process, with
    `sudo sysctl -w vm.max_map_count=4194304`.
  - The open-file limit does not matter: the import also succeeded with the usual soft limit of
    1024 (Lean closes each file after mapping it). Our builds raise it anyway
    (`ulimit -n 1048576`).
  - Importing the classification took 117–201 s, with a maximum resident set of 129 GB. Plan on
    about 130 GB of memory for each process that imports it.
- **Cost.** AxiomMath/CFSG has about 230,000 modules.
  - AxiomMath reports a full build in under 24 hours, using changes to Lake that are not public.
  - With stock Lake, 100 parallel jobs on a 128-core machine took about 39 hours.
  - AxiomMath gives about 230 GB for the build products, and publishes prebuilt files for
    Linux x86_64 (see AxiomMath/CFSGCorollary's README).
  - AxiomMath/CFSGCorollary is small: 91 modules, about 18,800 lines. The CFSG mode compiles the
    88 that its module `Solution` imports; in our build they took 481 s of compile time in all,
    with no process above 20 GB of memory.
- **The manifest.** `lake-manifest.json` also records the three CFSG-mode dependencies, `cfsg`,
  `CFSGCorollary` and TauCeti. The default build ignores these entries and never downloads them.
  - Update dependencies only with `lake update -R -Kcfsg=on …`.
  - A `lake update` in the default mode removes the CFSG entries.

## Docker Support

Docker provides the pinned toolchain and a Linux build environment:

```sh
docker compose build
docker compose run --rm certificate
```

The named volume `lake-cache` keeps dependencies and build products between runs;
`docker compose down --volumes` discards it.

## The headline statement

[`Statement.lean`](ShortestVectorLIP/Statement.lean) defines
`ShortestVectorLIP.CompactLatticeIsomorphismTheorem`. It asserts one fixed word-RAM program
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

**Computability.** Every definition that carries word-RAM code, up to the final program
`RemainingCodes.program`, is computable for Lean's code generator (the cited results `h` it takes
are only proofs of propositions, so no code depends on them). The time constants of the [SW19],
[KL90], [LST26] and [Bab16] codes are read off the existence proofs of their bounds by the command
`extract_witness` ([`Tools/ExtractWitness.lean`](ShortestVectorLIP/Tools/ExtractWitness.lean)),
which emits an ordinary definition and its specification theorem, both checked by the kernel. These
constants are machine-generated terms, not readable numerals. Those of the four [KL90] codes are too
large for Lean's runtime to evaluate; at the Schreier–Sims code, `⌊log₂ c⌋` is 20645 for [SW19]
and 2192 for [LST26]. The [Bab16] constant also reads static quantities of the compiled program,
which no proof evaluates. They say nothing about the constants hidden in the paper's `O(·)`. The
Jordan constant is the explicit `Σ_{i<71} 25^{i²} + 2`. Generic code builders whose cost facts
were given only as propositions would need a choice of the constant, so the codes are built from
the instantiated facts instead. The constants `c` and `k` of the headline statement are still
obtained inside proofs.

## Kernel Audit

[`Audit.lean`](ShortestVectorLIP/Audit.lean) recursively checks every declaration in the
`ShortestVectorLIP` namespace and rejects any axiom other than `propext`, `Classical.choice`
and `Quot.sound`. [`GraphIsoLeanAudit.lean`](GraphIsoLean/GraphIsoLeanAudit.lean) does the same for
every declaration of the vendored graph-iso-lean modules, and first for its headline theorems
`GraphIso.Wielandt.giSolve_final`, `gi_simpleGraph_final` and `mainSolve_final`.

## Module Organization

| Module | Contents |
| --- | --- |
| [Foundations.lean](ShortestVectorLIP/Foundations.lean) | `Iso(G, G')`, `Aut(G)`, isometry sets as cosets, rank test |
| [Statement.lean](ShortestVectorLIP/Statement.lean) | Encodings and the word-RAM statement of Theorem 1 |
| [Geometry/PointIso.lean](ShortestVectorLIP/Geometry/PointIso.lean) | Transporters of finite sets; Gram-preserving bijections extend to isometries of spans |
| [Geometry/Centering.lean](ShortestVectorLIP/Geometry/Centering.lean) | Centers `o_F`, centered sets, Lemma 4 |
| [Geometry/Packing.lean](ShortestVectorLIP/Geometry/Packing.lean) | `#P ≤ 3^{dim}` for separated points; at most `2D` obtuse unit vectors |
| [Geometry/SphericalCodes.lean](ShortestVectorLIP/Geometry/SphericalCodes.lean) | Tensor-power bound and the spherical-code estimate of Lemma 6 (constant 96) |
| [Lattice/ShortestShell.lean](ShortestVectorLIP/Lattice/ShortestShell.lean) | `λ₁(K)`, `X(K)`, properties (5), Voronoi relevance of shortest vectors |
| [Shell/Quantile.lean](ShortestVectorLIP/Shell/Quantile.lean) | Windows, quota `B`, quantile `s_h` of Eq. (6), Eqs. (8)–(9) |
| [Shell/SubspaceDichotomy.lean](ShortestVectorLIP/Shell/SubspaceDichotomy.lean) | Lemma 7: the objective (10), its least maximizer and the dichotomy |
| [Shell/Threshold.lean](ShortestVectorLIP/Shell/Threshold.lean) | Lemma 6 for configurations (5): star dimension, positivity, recentering, Eqs. (8)–(9) |
| [Geometry/SubspaceIso.lean](ShortestVectorLIP/Geometry/SubspaceIso.lean) | Isometries between subspaces: composition, inverse, restriction, orthogonal sums |
| [Lattice/Restriction.lean](ShortestVectorLIP/Lattice/Restriction.lean) | Lattice and point transporters; Lemma 3; rank identity of Proposition 1 |
| [Groups/CyclotomicBounds.lean](ShortestVectorLIP/Groups/CyclotomicBounds.lean) | Totient bounds and finite unit groups of number fields (Lemma 12) |
| [Groups/IntegralGroups.lean](ShortestVectorLIP/Groups/IntegralGroups.lean) | Lemma 8: Minkowski-type faithfulness, entry bound (20), finiteness of isometry groups |
| [Groups/ScalarCommutators.lean](ShortestVectorLIP/Groups/ScalarCommutators.lean) | Lemma 13 and its necessary nontriviality hypothesis |
| [Shell/ThresholdBound.lean](ShortestVectorLIP/Shell/ThresholdBound.lean) | Lemma 6, Eq. (7), and the reciprocal bound `1/s ≤ M_h` |
| [Groups/Cosets.lean](ShortestVectorLIP/Groups/Cosets.lean) | Lemma 17 and subgroup-chain length bounds |
| [Lattice/Projection.lean](ShortestVectorLIP/Lattice/Projection.lean) | Local finiteness of projected lattices |
| [Shell/Cut.lean](ShortestVectorLIP/Shell/Cut.lean) | Step 3 of `Shell_D`, Eq. (13) |
| [Shell/Stars.lean](ShortestVectorLIP/Shell/Stars.lean) | Step 5 of `Shell_D`, Eq. (19), and the level decomposition |
| [Cost/WindowCharges.lean](ShortestVectorLIP/Cost/WindowCharges.lean) | Lemma 19: the window-charge sum |
| [Shell/Fibers.lean](ShortestVectorLIP/Shell/Fibers.lean) | Step 4 of `Shell_D`: labels, fibers, Corollary 2's inclusion |
| [Shell/Base.lean](ShortestVectorLIP/Shell/Base.lean) | Step 1 of `Shell_D` and the centered recursion `R_D` |
| [Shell/Assembly.lean](ShortestVectorLIP/Shell/Assembly.lean) | §5.2: `A_g(I)`, `A(I)` (Eq. (28)), Lemma 18's invariant (30), Corollary 2 |
| [Lattice/RationalStructure.lean](ShortestVectorLIP/Lattice/RationalStructure.lean) | Discreteness, independent generators, ℚ- versus ℝ-dimension |
| [Lattice/Relevant.lean](ShortestVectorLIP/Lattice/Relevant.lean) | Voronoi-relevant vectors and Theorem 2's reduction to points |
| [Geometry/Gluing.lean](ShortestVectorLIP/Geometry/Gluing.lean) | Lemma 5: extension of Gram-preserving families and gluing of piece isometries |
| [Shell/Branch.lean](ShortestVectorLIP/Shell/Branch.lean) | Step 2 of `Shell_D`: eligible pivots, rational stars, the intrinsic cut |
| [Cost/CallTree.lean](ShortestVectorLIP/Cost/CallTree.lean) | Theorem 3: the potential argument bounding leaves and nodes of valid call trees |
| [Cost/AssemblyCount.lean](ShortestVectorLIP/Cost/AssemblyCount.lean) | Lemma 18: Eq. (31) and the call count `2^{cw} M²` |
| [Cost/PivotCount.lean](ShortestVectorLIP/Cost/PivotCount.lean) | Eq. (34): `k ⌊log₂ A⌋ ≤ 16 d` |
| [Shell/Children.lean](ShortestVectorLIP/Shell/Children.lean) | Centered fibers and levels have smaller dimension (Proposition 2) |
| [Shell/Greedy.lean](ShortestVectorLIP/Shell/Greedy.lean) | Step 5: the greedy chain of star spans, its stopping index and distinct pivots |
| [Lattice/RationalForm.lean](ShortestVectorLIP/Lattice/RationalForm.lean) | Rational forms: projections, centers, discreteness, ranks |
| [Cost/PotentialTree.lean](ShortestVectorLIP/Cost/PotentialTree.lean) | The potential call tree of Algorithm 1.1 and `Shell_D` |
| [Cost/PotentialTreeFacts.lean](ShortestVectorLIP/Cost/PotentialTreeFacts.lean), [Cost/PotentialTreeValid.lean](ShortestVectorLIP/Cost/PotentialTreeValid.lean) | Validity of the potential call tree and its `2^{2^199 n}` node bound |
| [Lattice/GramRealization.lean](ShortestVectorLIP/Lattice/GramRealization.lean) | Realizing rational Gram matrices in Euclidean space; the bridge to lattice transporters |
| [Groups/AbelianSections.lean](ShortestVectorLIP/Groups/AbelianSections.lean) | Lemma 12, first part, in the paper's form, from the Kovács–Praeger bound (`kovacsPraeger`) |
| [Groups/KovacsPraeger/](ShortestVectorLIP/Groups/KovacsPraeger/) `Basic`, `Constituents`, `WreathP`, `Listed`, `Degree8`, `PGroup`, `Theorem`, `Corollary` | [KP89] in full: §2's subdirect products, (10)–(12), the degree-8 case (11), the theorem for p-groups (14) with its equality case, the first sentence of the Theorem, and the Corollary |
| [Groups/Jordan.lean](ShortestVectorLIP/Groups/Jordan.lean) | Jordan's theorem after Müller [Mul26]: an abelian normal subgroup of index at most `25^{n²}` in every finite subgroup of `GL(n, ℂ)`, which proves [Col07] Corollary 3 |
| [Groups/AbelianQuotientBound.lean](ShortestVectorLIP/Groups/AbelianQuotientBound.lean) | Abelian quotients of permutation groups of degree `n` have order at most `2^n`; Lemma 12's abelian section bound in the form Lemma 14 uses |
| [Algorithm/SchreierSims.lean](ShortestVectorLIP/Algorithm/SchreierSims.lean), [WordRAM/Groups/](ShortestVectorLIP/WordRAM/Groups/) `SchreierSimsW1`–`SchreierSimsW6` | Constructive membership in permutation groups (Schreier–Sims after Knuth): correctness, the `N^3 + N^2` step bound, and the word-RAM code within `2000 (N + s + 1)^9` instructions for `s` generators |
| [Algorithm/HNFMod.lean](ShortestVectorLIP/Algorithm/HNFMod.lean), [WordRAM/Lattice/](ShortestVectorLIP/WordRAM/Lattice/) `HNFModW1`–`HNFModW6` | The Hermite normal form of a nonsingular integer matrix modulo its determinant: correctness (the [KB79] normal form, `A K` with `K` unimodular), entry and step bounds, and the word-RAM code within `(12 (s + 1))^12` instructions |
| [LLL/](ShortestVectorLIP/LLL/) `GramSchmidt`, `Reduced`, `Steps`, `Algorithm`, `Integral`, `Bounds` | §1 of [LLL82], as a library importing only Mathlib: Gram–Schmidt and the determinants `d_i`, reduced bases and (1.6)–(1.13), the basis reduction algorithm (1.15)–(1.22) with its integral implementation `lllInt` (proved to compute LLL82's sequence of bases), termination within `n + 3n(n−1)(⌊log₂ B⌋ + 1)` passes, and the bounds (1.26) on every stored integer |
| [WordRAM/LLL/](ShortestVectorLIP/WordRAM/LLL/) `LLLW1`–`LLLW12` | The integral LLL algorithm `lllInt` on the word RAM (`LLLIntW.exec`): exactly LLL82's sequence of bases, within `2^20 (n + m + L + 1)^9` instructions and `2^14 (n + m + L + 1)^8` cells for an `n × m` basis with `L = ⌊log₂ max ‖b_i‖²⌋ + 1` |
| [Factoring/](ShortestVectorLIP/Factoring/) `PolyList`, `SmallPrime`, `Resultant`, `Berlekamp`, `Hensel` | Polynomial tools for the factoring algorithm (3.5) of [LLL82], importing only Mathlib and cslib-frontier's Bareiss elimination: polynomial arithmetic on coefficient lists, Mignotte's bound, the resultant `R(f, f′)` and the squarefree decomposition, the least prime not dividing `R(f, f′)` with a bound polynomial in `n` and `log ‖f‖`, Berlekamp's algorithm over `𝔽_p`, and Hensel lifting with uniqueness |
| [Factoring/](ShortestVectorLIP/Factoring/) `Lattice`, `Prop27`, `ShortVectors`, `Algorithm`, `Correct`, `Calls`, `Sizes` | §§2–3 of [LLL82] with LLL82's proofs: (2.5), the lattice `L` of (2.6) with `d(L) = p^{kl}`, (2.7), Mignotte's bound `‖g‖² ≤ C(2m, m)·‖f‖²`, (2.13) and (2.16) for reduced bases, each real condition with an equivalent integer test; the algorithms (3.1), (3.3) and (3.5), Theorem (3.6) (`factor35_spec`: irreducible factors with product `±f`), and explicit bounds, polynomial in `n` and `log ‖f‖₁`, on every subroutine call |
| [MV13/](ShortestVectorLIP/MV13/) `Basic`, `Relevant`, `CellGeometry`, `Covering`, `GSBridge`, `IntLattice`, `Algorithms`, `CVPP`, `RankReduce`, `VoronoiCell`, `Bounds` | §§2–4 of [MV13], the deterministic Voronoi cell algorithm: Voronoi's characterization of relevant vectors (Theorem 3.2), Lemmas 3.4–3.7, CVPP (Lemma 4.1, Theorem 4.2), RankReduce on an LLL-reduced basis (Lemmas 4.6–4.7), VRelevant with the repaired call on `2B_n` (Lemma 4.8), VFilter (Lemma 4.9) and Theorem 4.10, as computable functions over `ℤ` and `ℚ` with explicit bounds on iterations and sizes |
| [Algorithm/VoronoiMV13.lean](ShortestVectorLIP/Algorithm/VoronoiMV13.lean) | The Voronoi oracle `mv13VoronoiOracle` implemented by the algorithm of [MV13], with the output-size bound of its word-RAM contract; `CitedResults.VO` |
| [WordRAM/MV13/](ShortestVectorLIP/WordRAM/MV13/) (25 files, `Code`) | The Voronoi cell algorithm on the word RAM: the independence test, LLL preprocessing, RankReduce, CVPP, VRelevant and VFilter, `mv13VoronoiCode : VoronoiCode mv13VoronoiOracle` within `2^{32 k} (32 (s + 1))^32` instructions; `CitedResults.CV` |
| [ShrunkSubspace/](ShortestVectorLIP/ShrunkSubspace/) `Defs`, `Wong`, `BlowUp`, `Transfer`, `SmallCertificate`, `WongBounds`, `Projector`, `DenominatorBound`, `FromCertificate` | The smallest shrunk subspace of Lemma 7, which the paper cites from [FSG23]: second Wong sequences and blow-ups ([IKQS15], [IQS17], [FSG23] §6), the certificate theorem and its transfer from `ℚ` to `ℂ`, and [FSG23] Theorem 3.14 (the denominator bound of the orthogonal projector) |
| [ShrunkSubspace/IQS/](ShortestVectorLIP/ShrunkSubspace/IQS/) (33 files) | The deterministic algorithm of [IQS18], with [IQS17] and [IKQS15]: rank increment through second Wong sequences and a pencil lemma, data reduction with rank tests on a grid, `ℚ(ζ_d)` and the Kummer extension, the explicit cyclic algebra (a division ring with centre `K(Z)` and dimension `d²`, proved directly instead of through Lam's book), rank divisibility, the constructive regularity lemma ([IQS18] Lemma 4.1), the main loop ([IQS18] Theorem 1.5), a Bareiss-based rank routine, and explicit bit bounds on every number formed, including those that only the word-RAM code forms |
| [Algorithm/ShrunkIQS.lean](ShortestVectorLIP/Algorithm/ShrunkIQS.lean) | The smallest-shrunk-subspace oracle `iqsShrunkSubspaceOracle`: a blow-up certificate from [IQS18]'s algorithm, the second Wong sequence ([FSG23] Lemmas 6.3 and 6.6) and the orthogonal projector with [FSG23] Theorem 3.14's denominator bound; `CitedResults.SO` |
| [WordRAM/IQS/](ShortestVectorLIP/WordRAM/IQS/) (105 files, `IqsAssembly`) | The algorithm of [IQS18] and the oracle on the word RAM: the Bareiss finder and the linear algebra derived from it, blow-up matrices, the rank increment, `ℚ(ζ_d)` and the evaluations at grid points, data reduction with the grid tests, the window loop of the regularity lemma, the main loop and the projector, `iqsShrunkSubspaceCode : ShrunkSubspaceCode iqsShrunkSubspaceOracle` within `(2883 (s + 1))^2883` instructions; `CitedResults.CS` |
| [Algorithm/FactorLLL82.lean](ShortestVectorLIP/Algorithm/FactorLLL82.lean) | The factoring oracle `lll82FactorOracle` implemented by algorithm (3.5) of [LLL82], with the output-size bound of its word-RAM contract; `CitedResults.FO` |
| [WordRAM/Factoring/](ShortestVectorLIP/WordRAM/Factoring/) `PolyW1`–`PolyW6`, `IntPolyW1`–`IntPolyW6`, `SmallPrimeW`, `BerlekampW1`–`BerlekampW13`, `HenselW1`–`HenselW7`, `FactorGlueW1`–`FactorGlueW2` | The polynomial tools on the word RAM: arithmetic over `ℤ` and over `𝔽_p`, the least prime not dividing a given integer, Berlekamp's algorithm and Hensel lifting, each with an explicit polynomial time bound |
| [WordRAM/FactorLA/](ShortestVectorLIP/WordRAM/FactorLA/) `DerivW`, `PickW`, `SylTableW`, `SylvesterW`, `GcdTableW`, `GcdRowW` | The derivative, the absolute value of the resultant `R(f, f′)` and the gcd row on the word RAM, by Bareiss elimination |
| [WordRAM/FactorLLL82/](ShortestVectorLIP/WordRAM/FactorLLL82/) (30 files, `Top`) | The algorithms (3.1), (3.3), (3.5) and the oracle on the word RAM: `lll82FactorCode : FactorCode lll82FactorOracle`, within `(33 (s + 1))^33` instructions; `CitedResults.CF` |
| [WordRAM/Bignum/Basic.lean](ShortestVectorLIP/WordRAM/Bignum/Basic.lean) | Canonical multi-word blocks (`Nat.digits` in base `2^{⌊w/2⌋}`), frame lemmas, conventions |
| [WordRAM/Numbers.lean](ShortestVectorLIP/WordRAM/Numbers.lean) | Memory representation of integers, rationals, vectors and matrices |
| [WordRAM/Bignum/](ShortestVectorLIP/WordRAM/Bignum/) `Compare`, `Add`, `Sub`, `Shift`, `Mul`, `DivMod`, `Gcd`, `Int`, `IntDiv` | Word-RAM routines with `ExecWithin` contracts and explicit instruction bounds |
| [WordRAM/Bignum/Bits.lean](ShortestVectorLIP/WordRAM/Bignum/Bits.lean) | Reading and writing the binary encodings of numbers (input parsing, output printing) |
| [Cost/PotentialTreeFuel.lean](ShortestVectorLIP/Cost/PotentialTreeFuel.lean) | Fuel sufficiency (depth `O(n)`) of the potential call tree |
| [Algorithm/Ambient.lean](ShortestVectorLIP/Algorithm/Ambient.lean) | Rational coordinates, their realization, and exact orthogonal projections |
| [Algorithm/](ShortestVectorLIP/Algorithm/) `Oracles`, `CitedOracles`, `Interfaces` | Cited algorithms as oracle structures (function and specification); interfaces for Corollary 1 and Lemma 16 |
| [Algorithm/](ShortestVectorLIP/Algorithm/) `Lattices`, `Hermite`, `HNFFromSquare`, `GramRealize`, `ShortestShellF`, `ShellChainF`, `LatticeFilter`, `LatticeStepF` | Lattice side of the executable algorithm (Lemmas 1–3, Theorem 2, Algorithm 1.1's lattice level) |
| [Algorithm/](ShortestVectorLIP/Algorithm/) `ShellData`, `Dichotomy`, `BranchF`, `GramGraph`, `BaseCosets`, `Step3F`, `GlueF` | Finite side (`Shell_D` Steps 1–3, Lemmas 4, 5, 7) |
| [Algorithm/](ShortestVectorLIP/Algorithm/) `SLP`, `PermGroups`, `MatrixGroups`, `Cosets`, `TupleTransporter`, `Isotypic` | Group layer (straight-line programs, permutation groups, Lemma 8, compact cosets, Lemmas 11, 15, 17) |
| [Groups/CentralSimpleIndex.lean](ShortestVectorLIP/Groups/CentralSimpleIndex.lean), [Groups/RadicalBase.lean](ShortestVectorLIP/Groups/RadicalBase.lean) | Lemma 12 (second part) and Lemma 9's existence argument |
| [Cited/Structural.lean](ShortestVectorLIP/Cited/Structural.lean) | Structural cited results as hypotheses ([GK00], [Col07] Theorem A, [Rob24]); the statements of [HM16] Theorem 1.1 for solvable groups, proved in `Groups/HM16/`, and of [Col07] Corollary 3, proved in `Groups/Jordan.lean` |
| [Groups/HM16/](ShortestVectorLIP/Groups/HM16/) `Defs`, `Interfaces`, `Assembly`, `SpecialBases`, `Theorem` | [HM16] Theorem 1.1 for solvable groups (`HM16.halasiMaroti_holds : HalasiMaroti`): the interfaces between the parts below, [HM16] §4 (completely reducible groups) and §3 for `q = 3` (special and strong bases), and the final assembly |
| [Groups/HM16/Structure/](ShortestVectorLIP/Groups/HM16/Structure/) (14 files) | Maximal primitive solvable linear groups: the subgroups `A ≤ B ≤ C` after Suprunenko §§19–20 and Seress's Lemmas 2.2–2.3, `|B : A| = e²`, the commutator form on `B/A`, the order of `C/B`, Skolem–Noether for finite simple rings |
| [Groups/HM16/Bounds/](ShortestVectorLIP/Groups/HM16/Bounds/) (19 files) | The Pálfy–Wolf bound (Manz–Wolf Theorem 3.5), bounds on solvable completely reducible subgroups of `Sp(4, 2)`, `Sp(4, 3)`, `Sp(6, 2)`, `Sp(8, 2)` and of small linear groups, and counts of elements of prime order, as Seress's counting uses them |
| [Groups/HM16/Seress/](ShortestVectorLIP/Groups/HM16/Seress/) (17 files), [Groups/HM16/Cert/](ShortestVectorLIP/Groups/HM16/Cert/) (6 files) | Seress 1996: Theorem 2.1 for primitive solvable groups over `𝔽₂` and `𝔽₃` (Lemmas 2.3–2.9, the cases `e ≤ 2`), its computer cases in `GL(4, 3)`, `GL(6, 2)` and `GL(8, 3)` (identification of the groups, order bounds by stabilizer chains, and kernel-checked orbit-product certificates), and Theorem 3.1 (imprimitive groups) |
| [Groups/HM16/Perm/](ShortestVectorLIP/Groups/HM16/Perm/) (4 files) | Seress 1996, Theorem 1.2: distinguishing 5-colourings of solvable permutation groups (4-colourings of primitive ones by Gluck's counting method, small cases by explicit colourings) |
| [Groups/HM16/LargeP/](ShortestVectorLIP/Groups/HM16/LargeP/) (11 files) | [HM16] for `p ≥ 5`: Theorem 3.1(1) without Hering's theorem, Corollaries 3.2(1) and 3.3, the reducible (§4), imprimitive (§5), semilinear (§6) and tensor (§7) cases, and the induction over all finite fields of characteristic at least 5 |
| [Groups/HM16/LargeP/Symplectic/](ShortestVectorLIP/Groups/HM16/LargeP/Symplectic/) (24 files) | [HM16] §8 with Halasi–Podoski §5: groups of symplectic type, the extraspecial decomposition from minimality, the monomial basis and Theorems 5.4–5.12, the non-monomial case (Theorems 5.13–5.14, with proofs), and a kernel certificate for Theorem 5.9(3) in `GL(4, 5)` |
| [Cited/GroupFacts.lean](ShortestVectorLIP/Cited/GroupFacts.lean), [Cited/CFSGConsequences.lean](ShortestVectorLIP/Cited/CFSGConsequences.lean) | Schreier's conjecture and the Feit–Thompson theorem, stated as in AxiomMath's libraries; `CFSGConsequences`, the three hypotheses tied to the classification ([GK00], Schreier, Feit–Thompson) |
| [Algorithm/KL90/](ShortestVectorLIP/Algorithm/KL90/) (37 files) | The [KL90] quotient-group algorithms after Luks (1987, 1993): the permutation-group toolkit, the radical chain and SOL-NORM, centralizers (`kl90CentralizerOracle`, `CitedResults.O6`), Luks's simplicity test, the simple factors of the socle and the socle (`kl90SocleOracle`, `CitedResults.O15`), the solvable radical of a quotient (`kl90SolvableRadicalOracleCited`, `CitedResults.P16`), the chief series of a semisimple quotient (`kl90ChiefSeriesOracle`, `CitedResults.O11`), and the representation of a simple quotient for [LST26] Theorem 2.11 (`kl90SimpleQuotientRepOracle`, `CitedResults.OL`) |
| [Groups/AltRecognition/](ShortestVectorLIP/Groups/AltRecognition/) `Bochert`, `TwoGen`, `ThreeCycles`, `Lemma61`, `KSet`, `Partition`, `PartitionBound`, `Search` | Recognition of the natural action of an alternating group: Bochert's bound, 2-generation of `Alt(t)`, Kantor's Lemma 6.1 (alternating case), and the completeness of the search that replaces Kantor's §7 |
| [WordRAM/KL90/](ShortestVectorLIP/WordRAM/KL90/) (96 files) | The [KL90] and [LST26] algorithms on the word RAM: `radQuotCodeCited` (P16(i), `CitedResults.CP`), `SocleW.kl90SocleCodeC` (P15(i), `CitedResults.C15`), `ChiefW.kl90ChiefSeriesCodeC` (P11(iii), `CitedResults.C11`), `p6CodeOf` (P6(i), `CitedResults.C6`) and `kl90RepCode` ([LST26], `CitedResults.CQ`), each one fixed program within `(c (s + 1))^c` instructions |
| [Cost/Heights.lean](ShortestVectorLIP/Cost/Heights.lean) | Heights and Lemma 1's bounds |
| [WordRAM/LinAlg/](ShortestVectorLIP/WordRAM/LinAlg/) `Bareiss`, `RatSolve`, `RatVec`, `Proj`; [WordRAM/Bignum/Rat.lean](ShortestVectorLIP/WordRAM/Bignum/Rat.lean); [WordRAM/IO.lean](ShortestVectorLIP/WordRAM/IO.lean) | Word-RAM rationals, linear algebra and input/output |
| [Bab16/](ShortestVectorLIP/Bab16/) `ColoredEntry`, `Oracle` | [Bab16] at Level F through graph-iso-lean: the colored entry `babEntry` in graph-iso-lean's cost language (color keys at the vertex points of the string encoding, `iso_cStr`), the input `babInput`, the oracle `babOracle : GraphIsoOracle` (correct on all colored graphs) and `babEntry_runs` (cost `2^{c (⌊log₂ n⌋ + 1)^8}`, from `GraphIso.Wielandt.mainSolve_final`); `CitedResults.GO` |
| [WordRAM/Bab16/](ShortestVectorLIP/WordRAM/Bab16/) (20 files, `WCode`) | [Bab16] on the word RAM: the abstract machine (`AM`), the verified compiler from the cost language (`AMCompile`, `amCode_sim` in `AMSim`, size bounds in `AMSize`), the compiled program `babAM` (`AMBab`, never evaluated), the word-RAM interpreter (representations, the 27 primitives, `step_sim`, the dispatch tree and `amLoop_sim`), the input conversion (`glueC_spec`), and `babCode : GraphIsoCode babOracle` with the computable constant `babC`; `CitedResults.CG` |
| [Tools/ExtractWitness.lean](ShortestVectorLIP/Tools/ExtractWitness.lean) | `extract_witness`: the witness of an existence proof as a computable definition with its specification theorem (both kernel-checked); used for the time constants of the cited codes |
| [Final.lean](ShortestVectorLIP/Final.lean), [FinalCompose.lean](ShortestVectorLIP/FinalCompose.lean), [FinalCompose2.lean](ShortestVectorLIP/FinalCompose2.lean) | `CitedResults`, the guarded oracles, the reduction of Theorem 1 to the remaining codes and their costs |
| [Main.lean](ShortestVectorLIP/Main.lean) | **Theorem 1 on the word RAM from the cited results** |
| [ShortestVectorLIP.lean](ShortestVectorLIP.lean) | Root module: imports every module of the library |
| [Audit.lean](ShortestVectorLIP/Audit.lean) | Recursive axiom audit (imports the root module) |

## Vendored code

[`GraphIsoLean/`](GraphIsoLean/) vendors part of
[graph-iso-lean](https://github.com/troyjlee/graph-iso-lean) at commit
`70d55e26b7fbf8a8725b5faf65c3372a2aa5c26a` (Apache-2.0): a Lean formalization of Babai's
quasipolynomial-time graph isomorphism algorithm in an explicit cost language. It is CFSG-free: its
headline theorems (`GraphIso.Wielandt.giSolve_final`, `gi_simpleGraph_final`, `mainSolve_final`)
have no hypotheses beyond valid input, and their only axioms are `propext`, `Classical.choice` and
`Quot.sound`.

- **What:** the 281 modules of the import closure of `GraphIso.Wielandt.Final`, under upstream's
  module names (`GraphIso.*`) and with upstream's module system, built as the separate library
  `GraphIsoLean` (`srcDir := "GraphIsoLean"`).
- **Modifications:** 22 files were ported to Lean v4.36.0 and Mathlib `fc4f59e` (three imports
  that Mathlib no longer provides transitively, a changed lemma signature, a name made ambiguous by
  core Lean, a rewrite that needs its predicate, two deprecated lemmas, and tactics that the
  unused-tactic linter reports); no statement, definition or program changed. Each modified file
  starts with a one-line comment saying so, and [`GraphIsoLean/NOTICE`](GraphIsoLean/NOTICE) lists
  them. All other files are unchanged.
- **Use:** only for [Bab16]: it replaces the cited graph-isomorphism oracle and its word-RAM code
  (see [Status](#status)), so [Bab16] is not a hypothesis. Only `ShortestVectorLIP/Bab16/` and
  `ShortestVectorLIP/WordRAM/Bab16/` may import `GraphIso.*` (`docs/tools/build-check.sh` checks
  this); the rest of `ShortestVectorLIP` reaches it through `WordRAM/Bab16/WCode.lean`.

## Dependencies and Licensing

cslib-frontier is pinned to commit `8d2c13693386a60dd7ea085d3fb64f1fde9bd17f`; it supplies the
word-RAM model and the standard encodings, and pins cslib. Mathlib is pinned separately to its
`v4.36.0` tag, commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, overriding the Mathlib pinned by
cslib-frontier.

In the CFSG mode only, AxiomMath/CFSG is pinned to commit
`b74053fde8c09f763d5537cedc5270ef8a8676b0`, and its manifest pins TauCeti to
`d91980bdc255e6e50506be147ad9bcb88eb9fcc0`. AxiomMath/CFSGCorollary (Apache-2.0) is pinned to
commit `22c642fc61d6a010107d71559357365cfc4459cf`; it pins the same Mathlib and TauCeti, and
AxiomMath/CFSG at `b78a4e2`, which has the same Lean sources as `b74053f` (only `README.md`
differs); this repository's pin of `b74053f` takes precedence. All of their other dependencies are
at the same revisions as this repository's. The proof of Schreier's conjecture in
[`ShortestVectorLIPWithCFSG/Schreier.lean`](ShortestVectorLIPWithCFSG/Schreier.lean) follows
`outer_solvable` of AxiomMath/LeanEval-solutions (Apache-2.0).

This repository is licensed under Apache License 2.0; see [`LICENSE`](LICENSE). The vendored
graph-iso-lean files in [`GraphIsoLean/GraphIso/`](GraphIsoLean/GraphIso/) are Copyright the
graph-iso-lean authors and licensed under Apache License 2.0; see
[`GraphIsoLean/LICENSE`](GraphIsoLean/LICENSE) and [`GraphIsoLean/NOTICE`](GraphIsoLean/NOTICE).
