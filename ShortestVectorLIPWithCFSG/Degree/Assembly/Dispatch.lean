import ShortestVectorLIPWithCFSG.Classification
import ShortestVectorLIPWithCFSG.Degree.Assembly.Catalog

/-!
# (CF_{Q₆,60}) from its per-family and per-group inputs (M10 data plan §7, work package D7)

The only module of the assembly that imports the classification of finite simple groups
(`classificationStatement_holds`, `ShortestVectorLIPWithCFSG/Classification.lean`). It applies
`cfQ6_of_classification` (`Degree/Assembly/Catalog.lean`) to it: `TheoremE.CFQ6` holds as soon
as the inputs `CFQ6Inputs` (`Degree/Assembly/Inputs.lean`) do.

## Main results

* `cfQ6_of_inputs`: `CFQ6Inputs → TheoremE.CFQ6`.

## References

* `docs/notes/M10-data-plan.md`, §7 (assembly), §8 (D7).
-/

namespace ShortestVectorLIP.Degree

/-- **(CF_{Q₆,60}) from its inputs** (with the classification of finite simple groups,
`classificationStatement_holds`): the degree bounds of the families of Lie type outside the
special groups, and `CFBound` for the special and the sporadic groups (`CFQ6Inputs`), give
`TheoremE.CFQ6`. -/
theorem cfQ6_of_inputs (h : CFQ6Inputs) : TheoremE.CFQ6 :=
  cfQ6_of_classification classificationStatement_holds h

end ShortestVectorLIP.Degree
