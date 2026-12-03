import ShortestVectorLIP.Cited.GroupFacts
import ShortestVectorLIPWithCFSG.Classification
import CFSG.RankThree.PartOne.TCB.SchreierFinal
import CFSG.LocalAnalysis.ComponentClassification.OuterAutomorphisms

/-!
# Schreier's conjecture from the classification (AxiomMath/CFSG)

`SchreierConjecture` (`Cited/GroupFacts.lean`), a hypothesis of the default build through
`CFSGConsequences`, says that `Out(S) = Aut(S)/Inn(S)` is solvable for every finite simple group
`S`. It is proved here from AxiomMath/CFSG (commit `b74053f`):

* the nonabelian case is the corpus theorem
  `CFSG.RankThree.PartOne.TCB.schreierFor_inCatalog_holds : SchreierFor CFSG.Assembly.InCatalog`
  (Schreier's conjecture for every nonabelian simple group on the classification list), applied
  with the classification `classificationStatement_holds`;
* the abelian case is elementary: an abelian simple group is cyclic, its automorphisms are power
  maps and commute, so `Aut(S)` and its quotient `Out(S)` are solvable.

The proof follows `CFSG.Applications.LeanEval.Schreier.outer_solvable` of
AxiomMath/LeanEval-solutions (`cfsg/LeanEval/Schreier/Main.lean`, Apache-2.0), which targets an
older CFSG release (Lean v4.35.0), so it is reproduced here rather than imported. AxiomMath's
quotient `Outer S = MulAut S ⧸ inner S`, with `inner S` the range of `MulAut.conj`, is the
quotient of `SchreierConjecture`; the two `Normal` instances are proofs, so the quotient groups
agree definitionally.

## Main results

* `mulAut_mul_comm_of_isCyclic`: the automorphisms of a cyclic group commute.
* `schreierConjecture_holds`: Schreier's conjecture.
-/

namespace ShortestVectorLIP

/-- The automorphisms of a cyclic group commute: each one is a power map. -/
theorem mulAut_mul_comm_of_isCyclic (S : Type) [Group S] [IsCyclic S] (f g : MulAut S) :
    f * g = g * f := by
  obtain ⟨m, hm⟩ := (f : S →* S).map_cyclic
  obtain ⟨k, hk⟩ := (g : S →* S).map_cyclic
  ext x
  change f (g x) = g (f x)
  have hf : ∀ y, f y = y ^ m := hm
  have hg : ∀ y, g y = y ^ k := hk
  rw [hf, hg, hg, hf, ← zpow_mul, ← zpow_mul, mul_comm]

/-- **Schreier's conjecture** (a theorem, by the classification of finite simple groups): for
every finite simple group `S`, `Out(S) = Aut(S)/Inn(S)` is solvable. The nonabelian case is
AxiomMath's `schreierFor_inCatalog_holds` with the classification; the abelian case is
`mulAut_mul_comm_of_isCyclic`. -/
theorem schreierConjecture_holds : SchreierConjecture := by
  intro S _ _ _
  by_cases hnc : ∃ a b : S, a * b ≠ b * a
  · exact CFSG.RankThree.PartOne.TCB.schreierFor_inCatalog_holds S hnc
      (TauCeti.classificationStatement_iff.1 classificationStatement_holds S)
  · push Not at hnc
    let : CommGroup S := { (inferInstance : Group S) with mul_comm := hnc }
    have : IsCyclic S := IsSimpleGroup.isCyclic
    have : Group.IsSolvable (MulAut S) :=
      Group.isSolvable_of_comm (mulAut_mul_comm_of_isCyclic S)
    exact Group.isSolvable_of_surjective (QuotientGroup.mk'_surjective _)

end ShortestVectorLIP
