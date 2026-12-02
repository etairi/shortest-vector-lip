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

The only hypotheses are the cited results of the paper, bundled in `CitedResults` (`Final.lean`):
three structural theorems ([HM16], [GK00], [Rob24] Corollary 1.7) and, for each of the seven
cited algorithms, an oracle with its specification and a word-RAM code meeting its contract
([Bab16], [SW19], the four [KL90] quotient algorithms and [LST26]).
`nonempty_citedResults_iff` unbundles them. [Rob24, Corollary 1.7] gives both Robinson's bound of
Lemma 10 and, as in the paper, Jordan's theorem for Lemma 12
(`exists_jordanSectionBound_of_robinson`, `Cited/RobinsonJordan.lean`), so [Col07] is no longer
cited. Its Corollary 3, Jordan's theorem in its original form, stays proved with Müller's bound
`25^{n²}` (`collinsCorollary3_holds`, `Groups/Jordan.lean`), but Lemma 12 no longer uses it. Five
algorithms the paper cites are implemented instead, so they are not among the hypotheses either:
constructive membership in permutation groups (`Algorithm/SchreierSims.lean`, Schreier–Sims after
Knuth, with its word-RAM code `WordRAM/Groups/SchreierSimsW*.lean`), the Hermite normal form of
[KB79] (`Algorithm/HNFMod.lean`, computed modulo the determinant, with its word-RAM code
`WordRAM/Lattice/HNFModW*.lean`), factoring over `ℚ` by the algorithm of [LLL82]
(`Algorithm/FactorLLL82.lean`, with `LLL/`, `Factoring/` and the word-RAM code
`WordRAM/FactorLLL82/`), the Voronoi-relevant vectors by the algorithm of [MV13]
(`Algorithm/VoronoiMV13.lean`, with `MV13/` and the word-RAM code `WordRAM/MV13/`), and the
smallest shrunk subspace of [FSG23] by the deterministic algorithm of [IQS18]
(`Algorithm/ShrunkIQS.lean`, with `ShrunkSubspace/` and the word-RAM code `WordRAM/IQS/`).
The Kovács–Praeger bound [KP89] is not among them: the abelian-section bound of Lemma 12 is
proved, in the weaker form `|U/V| ≤ |ker σ| · 2^m` that Lemma 14 uses (`card_quotient_le_two_pow`,
`Groups/AbelianQuotientBound.lean`). [KP89] itself is also proved (`kovacsPraeger`,
`Groups/KovacsPraeger/`), so Lemma 12 holds exactly as stated.

## Main results

* **`compactLatticeIsomorphismTheorem_of_citedResults`**: `CitedResults → CompactLatticeIsomorphismTheorem`.
* `compactLatticeIsomorphismTheorem_of_nonempty_citedResults`: the same from `Nonempty CitedResults`.
* `compactLatticeIsomorphismTheorem_of_cited_unbundled`: the same with the cited results as
  separate hypotheses.

## How the pieces fit

`compactLatticeIsomorphismTheorem_of_bsTime` (`Cost/AsmPhaseTimes.lean`) proves the theorem from
the cited results and a time bound for the word-RAM code of Lemma 16 (`CitedResults.bsCodeW`),
which `CitedResults.bsCodeW_time_le` (`Cost/Lemma16TimeStep2.lean`) supplies. Behind these: the
correctness of the executable algorithm (`isCompactIso_lipF`), the word-RAM program and its
refinement of the explicit-stack machine (`TopLevelW`, `MachineDriver`, the transition codes of the
lattice step and of Steps 3, 4 and 5, Lemma 18's assembly with its own stack, Lemma 16, Corollary 1),
and the cost analysis (`Cost/*`: the node bound `2^{2^199 n}` of the executed recursion, Lemma 20
heights, uniform bounds on every executed transition, and their closed forms `2^{O(n)} poly(b)`).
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
three structural theorems ([HM16], [GK00], [Rob24] Corollary 1.7) and, for each of the seven
cited algorithms, an oracle together with a word-RAM code meeting its contract. Constructive
membership, the Hermite normal form, factoring over `ℚ`, the Voronoi-relevant vectors and the
smallest shrunk subspace are implemented, not assumed (`CitedResults.MO`, `CitedResults.MC`,
`CitedResults.O`, `CitedResults.CH`, `CitedResults.FO`, `CitedResults.CF`, `CitedResults.VO`,
`CitedResults.CV`, `CitedResults.SO`, `CitedResults.CS`). Jordan's theorem for Lemma 12 comes from
[Rob24, Corollary 1.7] (`exists_jordanSectionBound_of_robinson`), so [Col07] is not assumed. -/
theorem compactLatticeIsomorphismTheorem_of_cited_unbundled
    (hS : HalasiMaroti ∧ GuralnickKantor.{0} ∧ RobinsonCorollary17)
    (hB : ∃ O : GraphIsoOracle, Nonempty (GraphIsoCode O))
    (hC : ∃ O : CanonLabelingOracle, Nonempty (CanonLabelingCode O))
    (hP16 : ∃ O : QuotientSolvableRadicalOracle, Nonempty (QuotientSolvableRadicalCode O))
    (hP15 : ∃ O : QuotientSocleOracle, Nonempty (QuotientSocleCode O))
    (hP11 : ∃ O : QuotientChiefSeriesOracle, Nonempty (QuotientChiefSeriesCode O))
    (hP6 : ∃ O : QuotientCentralizerOracle, Nonempty (QuotientCentralizerCode O))
    (hQ : ∃ O : SimpleQuotientRepOracle, Nonempty (SimpleQuotientRepCode O)) :
    CompactLatticeIsomorphismTheorem :=
  compactLatticeIsomorphismTheorem_of_nonempty_citedResults
    (nonempty_citedResults_iff.2
      ⟨hS, hB, hC, hP16, hP15, hP11, hP6, hQ⟩)

end ShortestVectorLIP
