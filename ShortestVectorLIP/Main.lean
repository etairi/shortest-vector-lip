import ShortestVectorLIP.Cost.AsmPhaseTimes
import ShortestVectorLIP.Cost.Lemma16TimeStep2

/-!
# Theorem 1 on the word RAM, from the cited results

This is the end point of the formalization of *Lattice Isomorphism in Single-Exponential Time via
the Geometry of Shortest Vectors*. `CompactLatticeIsomorphismTheorem` (`Statement.lean`) states
Theorem 1 on the word RAM of cslib-frontier: one fixed program over the standard basis, with
constants `c` and `k > 0`, computes on every instance with positive definite Gram matrices, at
every word size `w ≥ k (n + ⌊log₂ b⌋ + 1)`, a correct compact answer for the isometry problem,
within `2^{c n} (b + 1)^c` instructions.

The only hypotheses are the cited results of the paper, bundled in `CitedResults` (`Final.lean`),
and they are all structural theorems on finite groups: [Rob24] and [Col07] Theorem A, and the
three results tied to the classification of finite simple groups, bundled in `CFSGConsequences`
(`Cited/CFSGConsequences.lean`: [GK00], Schreier's conjecture and the Feit–Thompson theorem, all
proved in AxiomMath's CFSG libraries; the CFSG build mode, `ShortestVectorLIPWithCFSG`, discharges
the last two). `nonempty_citedResults_iff` unbundles them. No cited algorithm is among them.
[HM16] Theorem 1.1, which Lemma 9 uses for solvable groups, is proved for them
(`HM16.halasiMaroti_holds`, `Groups/HM16/`, after Halasi–Maróti, Seress 1996, Suprunenko,
Manz–Wolf, Gluck–Manz, Pálfy and Halasi–Podoski), so it is not among them. Jordan's theorem
[Col07, Corollary 3], which Lemma 12 uses with [Col07, Theorem A], is proved with Müller's bound
`25^{n²}` (`collinsCorollary3_holds`, `Groups/Jordan.lean`), so it is not among them. All twelve
algorithms the paper cites are implemented instead, so they are not among them either:
constructive membership in permutation groups (`Algorithm/SchreierSims.lean`, Schreier–Sims after
Knuth, with its word-RAM code `WordRAM/Groups/SchreierSimsW*.lean`), the Hermite normal form of
[KB79] (`Algorithm/HNFMod.lean`, computed modulo the determinant, with its word-RAM code
`WordRAM/Lattice/HNFModW*.lean`), factoring over `ℚ` by the algorithm of [LLL82]
(`Algorithm/FactorLLL82.lean`, with `LLL/`, `Factoring/` and the word-RAM code
`WordRAM/FactorLLL82/`), the Voronoi-relevant vectors by the algorithm of [MV13]
(`Algorithm/VoronoiMV13.lean`, with `MV13/` and the word-RAM code `WordRAM/MV13/`), the
smallest shrunk subspace of [FSG23] by the deterministic algorithm of [IQS18]
(`Algorithm/ShrunkIQS.lean`, with `ShrunkSubspace/` and the word-RAM code `WordRAM/IQS/`),
the canonical labeling of hereditarily finite objects by the algorithm of [SW19]
(`Algorithm/CanonSW19.lean`, with `Algorithm/SW19/` and the word-RAM code `WordRAM/SW19/`), the
four quotient-group algorithms of [KL90] that Lemmas 9 and 10 use, P16(i) (the solvable radical),
P15(i) (the socle), P11(iii) (a chief series) and P6(i) (centralizers), after Luks 1987 and 1993
(`Algorithm/KL90/`, with the word-RAM codes `WordRAM/KL90/`; P16(i), P15(i) and P11(iii) use
Schreier's conjecture and the Feit–Thompson theorem), the minimal-degree representation of a
simple quotient, [LST26, Thm. 2.11] (`Algorithm/KL90/RepOracle.lean`, with the word-RAM code
`WordRAM/KL90/RepW10.lean`), and isomorphism of vertex-colored graphs, [Bab16]
(`Bab16/Oracle.lean`: the quasipolynomial algorithm of the vendored graph-iso-lean, which does
not use the classification, as a closed program of its cost language; compiled by a verified
compiler to an abstract machine and run on the word RAM by `WordRAM/Bab16/`).
The Kovács–Praeger bound [KP89] is not among them: the abelian-section bound of Lemma 12 is
proved, in the weaker form `|U/V| ≤ |ker σ| · 2^m` that Lemma 14 uses (`card_quotient_le_two_pow`,
`Groups/AbelianQuotientBound.lean`). [KP89] itself is also proved (`kovacsPraeger`,
`Groups/KovacsPraeger/`), so Lemma 12 holds exactly as stated.

## Main results

* **`compactLatticeIsomorphismTheorem_of_citedResults`**:
  `CitedResults → CompactLatticeIsomorphismTheorem`.
* `compactLatticeIsomorphismTheorem_of_nonempty_citedResults`: the same from
  `Nonempty CitedResults`.
* `compactLatticeIsomorphismTheorem_of_cited_unbundled`: the same with the cited results as
  separate hypotheses.

## How the pieces fit

`compactLatticeIsomorphismTheorem_of_bsTime` (`Cost/AsmPhaseTimes.lean`) proves the theorem from
the cited results and a time bound for the word-RAM code of Lemma 16 (`CitedResults.bsCodeW`),
which `CitedResults.bsCodeW_time_le` (`Cost/Lemma16TimeStep2.lean`) supplies. Behind these: the
correctness of the executable algorithm (`isCompactIso_lipF`), the word-RAM program and its
refinement of the explicit-stack machine (`TopLevelW`, `MachineDriver`, the transition codes of the
lattice step and of Steps 3, 4 and 5, Lemma 18's assembly with its own stack, Lemma 16,
Corollary 1), and the cost analysis (`Cost/*`: the node bound `2^{2^199 n}` of the executed
recursion, Lemma 20 heights, uniform bounds on every executed transition, and their closed forms
`2^{O(n)} poly(b)`).
-/

namespace ShortestVectorLIP

open Algorithm WordRAM

/-- **Theorem 1 of the paper on the word RAM, from the cited results**: the cited results of the
paper imply `CompactLatticeIsomorphismTheorem` (one fixed word-RAM program computing a correct
compact answer within `2^{c n} (b + 1)^c` instructions at every word size
`w ≥ k (n + ⌊log₂ b⌋ + 1)`). -/
theorem compactLatticeIsomorphismTheorem_of_citedResults (h : CitedResults) :
    CompactLatticeIsomorphismTheorem :=
  compactLatticeIsomorphismTheorem_of_bsTime h h.bsCodeW_time_le

/-- **Theorem 1 of the paper on the word RAM**, from the existence of the cited results. -/
theorem compactLatticeIsomorphismTheorem_of_nonempty_citedResults (h : Nonempty CitedResults) :
    CompactLatticeIsomorphismTheorem :=
  h.elim compactLatticeIsomorphismTheorem_of_citedResults

/-- **Theorem 1 of the paper on the word RAM, with the cited results as separate hypotheses**: the
structural theorems [Rob24], [Col07] Theorem A, and `CFSGConsequences` ([GK00], Schreier's
conjecture, the Feit–Thompson theorem). Every algorithm the paper cites is implemented, not
assumed: constructive membership, the Hermite normal form, factoring over `ℚ`, the
Voronoi-relevant vectors, the smallest shrunk subspace, the canonical labeling of hereditarily
finite objects, the four [KL90] quotient-group algorithms (P16(i), P15(i), P11(iii), P6(i)), the
minimal-degree representation of a simple quotient ([LST26]) and graph isomorphism ([Bab16])
(`CitedResults.MO`, `CitedResults.MC`, `CitedResults.O`, `CitedResults.CH`, `CitedResults.FO`,
`CitedResults.CF`, `CitedResults.VO`, `CitedResults.CV`, `CitedResults.SO`, `CitedResults.CS`,
`CitedResults.CL`, `CitedResults.CLC`, `CitedResults.P16`, `CitedResults.CP`,
`CitedResults.O15`, `CitedResults.C15`, `CitedResults.O11`, `CitedResults.C11`,
`CitedResults.O6`, `CitedResults.C6`, `CitedResults.OL`, `CitedResults.CQ`, `CitedResults.GO`,
`CitedResults.CG`). [HM16] Theorem 1.1 for solvable groups is proved
(`HM16.halasiMaroti_holds`), and Jordan's theorem [Col07, Corollary 3] is proved
(`collinsCorollary3_holds`, with Müller's bound `25^{n²}`). -/
theorem compactLatticeIsomorphismTheorem_of_cited_unbundled
    (hS : CFSGConsequences ∧ RobinsonBound ∧ CollinsTheoremA) :
    CompactLatticeIsomorphismTheorem :=
  compactLatticeIsomorphismTheorem_of_nonempty_citedResults (nonempty_citedResults_iff.2 hS)

end ShortestVectorLIP
