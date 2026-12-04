import ShortestVectorLIP.Main
import ShortestVectorLIPWithCFSG.FeitThompson
import ShortestVectorLIPWithCFSG.Schreier

/-!
# Theorem 1 without Schreier's conjecture and the Feit–Thompson theorem

In the default build, the headline theorem `compactLatticeIsomorphismTheorem_of_citedResults`
(`ShortestVectorLIP/Main.lean`) takes the cited results `CitedResults` as its hypothesis. Their
field `cfsg : CFSGConsequences` bundles the three results tied to the classification of finite
simple groups: [GK00, Theorem 8.1] (two-generation), Schreier's conjecture and the Feit–Thompson
theorem. This module is built only in the CFSG mode (`lake build -R -Kcfsg=on`). It proves the last
two from AxiomMath/CFSG (`schreierConjecture_holds`, `feitThompson_holds`) and states Theorem 1
without them.

[GK00] stays a hypothesis. AxiomMath proves it in AxiomMath/CFSGCorollary
(`CFSGCorollary.exists_closure_pair_eq_top`), which is not yet on Lean v4.36.0. Once it is, a
single theorem `guralnickKantor_holds : GuralnickKantor.{0}` turns
`cfsgConsequences_of_guralnickKantor guralnickKantor_holds` into a proof of `CFSGConsequences`,
and the argument `hGK` below goes away.

The other cited results are not consequences of the classification that AxiomMath proves. They
remain hypotheses in both builds (`CitedResultsCore`):

* [Rob24, Theorem 1.2(i)];
* [Col07, Theorem A].

[HM16, Theorem 1.1], for solvable groups as the paper uses it, is a hypothesis of neither build: it
is proved in `ShortestVectorLIP/Groups/HM16/` (`HM16.halasiMaroti_holds`), and
`CitedResults.halasiMaroti` supplies it. No cited algorithm is a hypothesis of either build: all
are implemented, graph isomorphism ([Bab16]) included (`CitedResults.GO`, `CitedResults.CG`, by
the quasipolynomial algorithm of the vendored graph-iso-lean, which does not use the
classification). So the CFSG build has three hypotheses: [GK00], [Rob24] and [Col07] Theorem A.

## Main definitions

* `CitedResultsCore`: the fields of `CitedResults` other than `cfsg`.

## Main results

* `CitedResultsCore.toCitedResults`: `CitedResults` from these and `CFSGConsequences`.
* `cfsgConsequences_of_guralnickKantor`: [GK00] alone gives `CFSGConsequences`.
* `nonempty_citedResults_iff_core`: the cited results hold exactly when the core results and [GK00]
  hold.
* **`compactLatticeIsomorphismTheorem_of_citedCore`**:
  `CitedResultsCore → GuralnickKantor.{0} → CompactLatticeIsomorphismTheorem`.
* `compactLatticeIsomorphismTheorem_of_cfsg_unbundled`: the same with the hypotheses separate.
-/

namespace ShortestVectorLIP

open Algorithm WordRAM

/-- **The consequences of the classification, given [GK00]**: Schreier's conjecture and the
Feit–Thompson theorem are proved from AxiomMath/CFSG (`schreierConjecture_holds`,
`feitThompson_holds`), so `CFSGConsequences` needs only [GK00, Theorem 8.1]. -/
theorem cfsgConsequences_of_guralnickKantor (hGK : GuralnickKantor.{0}) : CFSGConsequences :=
  ⟨hGK, schreierConjecture_holds, feitThompson_holds⟩

/-- **The cited results other than the consequences of the classification**: the fields of
`CitedResults` except `cfsg`. These are [Rob24, Theorem 1.2(i)] and [Col07, Theorem A]. Like
`CitedResults`, it is a proposition. -/
structure CitedResultsCore : Prop where
  /-- **[Rob24, Theorem 1.2(i)], the bound on `α`** (`RobinsonBound`), as in
  `CitedResults.robinson`. -/
  robinson : RobinsonBound
  /-- **[Col07, Theorem A]** (`CollinsTheoremA`), as in `CitedResults.collinsA`. -/
  collinsA : CollinsTheoremA

namespace CitedResultsCore

/-- **The cited results from the core results and the consequences of the classification.** -/
theorem toCitedResults (h : CitedResultsCore) (hC : CFSGConsequences) : CitedResults :=
  ⟨hC, h.robinson, h.collinsA⟩

end CitedResultsCore

/-- **The core results exist exactly when each of them holds**: [Rob24] and [Col07] Theorem A. -/
theorem nonempty_citedResultsCore_iff : Nonempty CitedResultsCore ↔
    RobinsonBound ∧ CollinsTheoremA := by
  constructor
  · rintro ⟨h⟩
    exact ⟨h.robinson, h.collinsA⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨h1, h2⟩⟩

/-- **The hypotheses left in the CFSG build**: the cited results hold exactly when the core
results and [GK00, Theorem 8.1] hold. Schreier's conjecture and the Feit–Thompson theorem are no
longer needed. -/
theorem nonempty_citedResults_iff_core :
    Nonempty CitedResults ↔ Nonempty CitedResultsCore ∧ GuralnickKantor.{0} := by
  constructor
  · rintro ⟨h⟩
    exact ⟨⟨⟨h.robinson, h.collinsA⟩⟩, h.cfsg.guralnickKantor⟩
  · rintro ⟨⟨h⟩, hGK⟩
    exact ⟨h.toCitedResults (cfsgConsequences_of_guralnickKantor hGK)⟩

/-- **Theorem 1 of the paper on the word RAM, without Schreier's conjecture and the Feit–Thompson
theorem.** The hypotheses are the core cited results `h` ([Rob24] and [Col07] Theorem A) and
[GK00, Theorem 8.1] (`hGK`). The conclusion is `CompactLatticeIsomorphismTheorem`: one fixed
word-RAM program computes a correct compact answer within `2^{c n} (b + 1)^c` instructions at every
word size `w ≥ k (n + ⌊log₂ b⌋ + 1)`. Schreier's conjecture and the Feit–Thompson theorem come
from AxiomMath/CFSG
(`cfsgConsequences_of_guralnickKantor`), [HM16, Theorem 1.1] for solvable groups is proved
(`HM16.halasiMaroti_holds`), and every cited algorithm, [Bab16] included, is implemented. -/
theorem compactLatticeIsomorphismTheorem_of_citedCore (h : CitedResultsCore)
    (hGK : GuralnickKantor.{0}) : CompactLatticeIsomorphismTheorem :=
  compactLatticeIsomorphismTheorem_of_citedResults
    (h.toCitedResults (cfsgConsequences_of_guralnickKantor hGK))

/-- **Theorem 1 of the paper on the word RAM, without Schreier's conjecture and the Feit–Thompson
theorem, with the remaining cited results as separate hypotheses.** These are the structural
theorems [GK00], [Rob24] and [Col07] Theorem A; every cited algorithm, [Bab16] included, is
implemented. -/
theorem compactLatticeIsomorphismTheorem_of_cfsg_unbundled
    (hS : GuralnickKantor.{0} ∧ RobinsonBound ∧ CollinsTheoremA) :
    CompactLatticeIsomorphismTheorem :=
  compactLatticeIsomorphismTheorem_of_nonempty_citedResults
    (nonempty_citedResults_iff_core.2 ⟨nonempty_citedResultsCore_iff.2 hS.2, hS.1⟩)

end ShortestVectorLIP
