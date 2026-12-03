import Comparator.Solution

/-!
# The classification of finite simple groups (AxiomMath/CFSG)

The CFSG build mode (`lake build -R -Kcfsg=on`) requires AxiomMath/CFSG
(<https://github.com/AxiomMath/CFSG>, commit `b74053f`), a Lean proof of the classification of
finite simple groups. The classification is stated there as TauCeti's
`TauCeti.ClassificationStatement`: every finite simple group is isomorphic to one of the
explicitly constructed groups on the classification list (cyclic of prime order, alternating, of
Lie type, or sporadic). Its theorem `CFSGComparator.classification`, in the module
`Comparator.Solution`, is the statement that AxiomMath's `comparator.json` lists, with the
permitted axioms `propext`, `Quot.sound` and `Classical.choice`.

The other modules of `ShortestVectorLIPWithCFSG` use the classification through this module only.

## Main results

* `classificationStatement_holds`: the classification, for groups in `Type`.
-/

namespace ShortestVectorLIP

/-- **The classification of finite simple groups** (AxiomMath/CFSG,
`CFSGComparator.classification`), for groups in `Type`: every finite simple group is isomorphic
to one of the groups on TauCeti's classification list. -/
theorem classificationStatement_holds : TauCeti.ClassificationStatement.{0} :=
  CFSGComparator.classification.{0}

end ShortestVectorLIP
