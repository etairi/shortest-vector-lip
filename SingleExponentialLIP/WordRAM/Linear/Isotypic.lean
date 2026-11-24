import SingleExponentialLIP.WordRAM.Linear.IsotypicMinpoly

/-!
# Lemma 15 (isotypic summands) on the word RAM

The word-RAM refinement of the Level-F module `Algorithm/Isotypic.lean` (same outputs, same
orders), split by stage:

* `Linear/IsotypicKer.lean`: kernel bases `kerOfFn` (`IsoKerW`) and ranks `ratRank` (`IsoRankW`)
  by cslib-frontier's Bareiss–Jordan elimination.
* `Linear/IsotypicMat.lean`: flattened matrices (`IsoMat.MatListAt`), products (`IsoMatMulW`),
  the identity (`IsoIdW`), row tables (`IsoRowTabW`), appending (`IsoAppendW`).
* `Linear/IsotypicAlg.lean`: the algebra basis `algBasis` (`IsoAlgBasisW`), with the freeness and
  word-height bounds (`IsoAlg`).
* `Linear/IsotypicCenter.lean`: the basis of the center `centerBasis` (`IsoCenterW`).
* `Linear/IsotypicMinpoly.lean`: the minimal polynomial `minpolyDeg`, `minpolyCoeffs`
  (`IsoMinpolyW`).

Not refined yet: `minpolyZ`, the factoring call (`FactorCode`), `evalZ`, `kerBasis`, the summand
bases, the generator search (`sepElem`, `centerGenIdx`, `centerGen`), `isotypicBases` and
`isotypicSumBasis`.
-/
