import ShortestVectorLIP.Main
import ShortestVectorLIP.Groups.TheoremE.Inputs
import ShortestVectorLIPWithCFSG.FeitThompson
import ShortestVectorLIPWithCFSG.GuralnickKantor
import ShortestVectorLIPWithCFSG.Schreier
import ShortestVectorLIPWithCFSG.Degree.Assembly.Final

/-!
# Theorem 1 with no hypothesis (CFSG build)

In the default build, the headline theorem `compactLatticeIsomorphismTheorem_of_citedResults`
(`ShortestVectorLIP/Main.lean`) takes the cited results `CitedResults` as its hypothesis: the
three results tied to the classification of finite simple groups (the field
`cfsg : CFSGConsequences`: [GK00, Theorem 8.1] (two-generation), Schreier's conjecture and the
Feit–Thompson theorem), [Rob24, Theorem 1.2(i)] and [Col07, Theorem A]. This module is built only
in the CFSG mode (`lake build -R -Kcfsg=on`). There every cited result is proved, so Theorem 1
holds with no hypothesis (`compactLatticeIsomorphismTheorem_holds`):

* **The consequences of the classification** come from AxiomMath's libraries: two-generation from
  AxiomMath/CFSGCorollary (`guralnickKantor_holds`), Schreier's conjecture and the Feit–Thompson
  theorem from AxiomMath/CFSG (`schreierConjecture_holds`, `feitThompson_holds`); so
  `CFSGConsequences` holds (`cfsgConsequences_holds`).
* **[Rob24] and [Col07] Theorem A**, in the forms the final theorem cites (`RobinsonBound` and
  `CollinsTheoremA`, `Cited/Structural.lean`), follow from Theorem E
  (`ShortestVectorLIP/Groups/TheoremE/`, classification-free: `TheoremE.robinsonBound_of_cfQ6`,
  `TheoremE.collinsTheoremA_of_cfQ6`). Its one input `TheoremE.CFQ6` bounds the automorphisms of a
  finite quasisimple group that fix a faithful irreducible complex representation of degree `d` up
  to conjugation by `60^(d−1)`, when the central quotient is not an alternating group of degree
  greater than six. The CFSG build proves it through the classification from degree bounds for
  the faithful representations of the covers of every finite simple group
  (`Degree.cfQ6_holds`, `ShortestVectorLIPWithCFSG/Degree/`). So the core results hold
  (`citedResultsCore_holds`), and with them all cited results (`citedResults_holds`).

[HM16, Theorem 1.1], for solvable groups as the paper uses it, is a hypothesis of neither build: it
is proved in `ShortestVectorLIP/Groups/HM16/` (`HM16.halasiMaroti_holds`), and
`CitedResults.halasiMaroti` supplies it. No cited algorithm is a hypothesis of either build: all
are implemented, graph isomorphism ([Bab16]) included (`CitedResults.GO`, `CitedResults.CG`, by
the quasipolynomial algorithm of the vendored graph-iso-lean, which does not use the
classification).

## Main definitions

* `CitedResultsCore`: the fields of `CitedResults` other than `cfsg`.

## Main results

* `cfsgConsequences_holds`: the three consequences of the classification.
* `citedResultsCore_holds`, `citedResults_holds`: the core results, and all cited results.
* **`compactLatticeIsomorphismTheorem_holds : CompactLatticeIsomorphismTheorem`**: Theorem 1 of the
  paper on the word RAM, with no hypothesis.
* The intermediate forms: `compactLatticeIsomorphismTheorem_of_citedCore`
  (`CitedResultsCore → …`), `compactLatticeIsomorphismTheorem_of_cfsg_unbundled`,
  `citedResultsCore_of_cfQ6Inputs` and `compactLatticeIsomorphismTheorem_of_cfQ6Inputs`.
-/

namespace ShortestVectorLIP

/-- **The consequences of the classification of finite simple groups**: [GK00, Theorem 8.1]
(two-generation) from AxiomMath/CFSGCorollary (`guralnickKantor_holds`), Schreier's conjecture and
the Feit–Thompson theorem from AxiomMath/CFSG (`schreierConjecture_holds`,
`feitThompson_holds`). -/
theorem cfsgConsequences_holds : CFSGConsequences :=
  ⟨guralnickKantor_holds, schreierConjecture_holds, feitThompson_holds⟩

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
results ([Rob24] and [Col07] Theorem A) hold. [GK00], Schreier's conjecture and the Feit–Thompson
theorem are no longer needed (`cfsgConsequences_holds`). -/
theorem nonempty_citedResults_iff_core : Nonempty CitedResults ↔ Nonempty CitedResultsCore := by
  constructor
  · rintro ⟨h⟩
    exact ⟨⟨h.robinson, h.collinsA⟩⟩
  · rintro ⟨h⟩
    exact ⟨h.toCitedResults cfsgConsequences_holds⟩

/-- **Theorem 1 of the paper on the word RAM, without the consequences of the classification.**
The hypothesis is the core cited results `h`: [Rob24] and [Col07] Theorem A. The conclusion is
`CompactLatticeIsomorphismTheorem`: one fixed word-RAM program computes a correct compact answer
within `2^{c n} (b + 1)^c` instructions at every word size `w ≥ k (n + ⌊log₂ b⌋ + 1)`. [GK00],
Schreier's conjecture and the Feit–Thompson theorem come from AxiomMath/CFSGCorollary and
AxiomMath/CFSG (`cfsgConsequences_holds`), [HM16, Theorem 1.1] for solvable groups is proved
(`HM16.halasiMaroti_holds`), and every cited algorithm, [Bab16] included, is implemented. -/
theorem compactLatticeIsomorphismTheorem_of_citedCore (h : CitedResultsCore) :
    CompactLatticeIsomorphismTheorem :=
  compactLatticeIsomorphismTheorem_of_citedResults (h.toCitedResults cfsgConsequences_holds)

/-- **Theorem 1 of the paper on the word RAM, without the consequences of the classification,
with the remaining cited results as separate hypotheses.** These are the structural theorems
[Rob24] and [Col07] Theorem A; every cited algorithm, [Bab16] included, is implemented. -/
theorem compactLatticeIsomorphismTheorem_of_cfsg_unbundled
    (hS : RobinsonBound ∧ CollinsTheoremA) : CompactLatticeIsomorphismTheorem :=
  compactLatticeIsomorphismTheorem_of_nonempty_citedResults
    (nonempty_citedResults_iff_core.2 (nonempty_citedResultsCore_iff.2 hS))

/-- **The core results from the degree data of the finite simple groups**: [Rob24, Theorem 1.2(i)]
in the form `RobinsonBound` and [Col07, Theorem A] in the form `CollinsTheoremA`, from Theorem E
(`TheoremE.robinsonBound_of_cfQ6`, `TheoremE.collinsTheoremA_of_cfQ6`) and the reduction of its
input `TheoremE.CFQ6` to per-group inputs through the classification (`Degree.cfQ6_of_inputs`). -/
theorem citedResultsCore_of_cfQ6Inputs (h : Degree.CFQ6Inputs) : CitedResultsCore :=
  ⟨TheoremE.robinsonBound_of_cfQ6 (Degree.cfQ6_of_inputs h),
    TheoremE.collinsTheoremA_of_cfQ6 (Degree.cfQ6_of_inputs h)⟩

/-- **Theorem 1 of the paper on the word RAM, from the degree data of the finite simple groups.**
The only hypothesis is `Degree.CFQ6Inputs`: degree bounds for the faithful representations of the
covers of the finite simple groups (`ShortestVectorLIPWithCFSG/Degree/Assembly/Inputs.lean`). The
consequences of the classification come from AxiomMath's libraries (`cfsgConsequences_holds`), and
[Rob24] and [Col07] Theorem A from Theorem E (`citedResultsCore_of_cfQ6Inputs`). -/
theorem compactLatticeIsomorphismTheorem_of_cfQ6Inputs (h : Degree.CFQ6Inputs) :
    CompactLatticeIsomorphismTheorem :=
  compactLatticeIsomorphismTheorem_of_citedCore (citedResultsCore_of_cfQ6Inputs h)

/-- **[Rob24, Theorem 1.2(i)] and [Col07, Theorem A] hold**, in the forms the final theorem cites
(`RobinsonBound`, `CollinsTheoremA`): from Theorem E and its input `TheoremE.CFQ6`, which the CFSG
build proves through the classification (`Degree.cfQ6_holds`). -/
theorem citedResultsCore_holds : CitedResultsCore :=
  ⟨TheoremE.robinsonBound_of_cfQ6 Degree.cfQ6_holds,
    TheoremE.collinsTheoremA_of_cfQ6 Degree.cfQ6_holds⟩

/-- **Every cited result holds** (in the CFSG build): the consequences of the classification
(`cfsgConsequences_holds`) and the core results (`citedResultsCore_holds`). -/
theorem citedResults_holds : CitedResults :=
  citedResultsCore_holds.toCitedResults cfsgConsequences_holds

/-- **Theorem 1 of the paper on the word RAM, with no hypothesis.** One fixed word-RAM program
computes a correct compact answer within `2^{c n} (b + 1)^c` instructions at every word size
`w ≥ k (n + ⌊log₂ b⌋ + 1)` (`CompactLatticeIsomorphismTheorem`). Every result the paper cites is
proved: the consequences of the classification from AxiomMath's libraries, [Rob24] and [Col07]
Theorem A from Theorem E and the degree bounds for the finite simple groups, [HM16] for solvable
groups in `Groups/HM16/`, and every cited algorithm, [Bab16] included, is implemented. -/
theorem compactLatticeIsomorphismTheorem_holds : CompactLatticeIsomorphismTheorem :=
  compactLatticeIsomorphismTheorem_of_citedCore citedResultsCore_holds

end ShortestVectorLIP
