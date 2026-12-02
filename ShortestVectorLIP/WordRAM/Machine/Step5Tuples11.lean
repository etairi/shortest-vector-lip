import ShortestVectorLIP.Final
import ShortestVectorLIP.WordRAM.Machine.Step5Tuples10

/-!
# Step 5 of `Shell_D` for the final theorem: the tuple phase from the cited results

The final theorem (`ShortestVectorLIP/Final.lean`) takes the codes of Steps 4 and 5 still to
be built as `StepCodes h` for the cited results `h : CitedResults`; for Step 5 these are the code
parts `tupX`, `tupM`, `tupC` of the three routines of the tuple phase of *Lattice Isomorphism in
Single-Exponential Time via the Geometry of Shortest Vectors* (§3.3: the data of a frame, the table
of the cosets `M_{z,z'}` of Eq. (16), the coset `C_w` of Eq. (17)) and their contracts on every
instance (`StepCodes.tupSpec`). All three are now implemented
(`WordRAM/Machine/Step5Tuples5.lean`, `Step5Tuples6.lean`, `Step5Tuples10.lean`), with code parts
that are functions of the codes of the gluing `h.glueCodes` only. This file supplies them:

* `CitedResults.tupSpecFull h`: the field `tupSpec` of `StepCodes h` for the code parts
  `ctxData h.glueCodes`, `mtabData h.glueCodes`, `cosetData h.glueCodes`
  (`Step5TuplesW.tupSpecFull` on each instance);
* `StepCodes.ofStep4 h D4 step4 step4_codeData`: `StepCodes h` from the codes of Step 4 alone, with
  these Step 5 fields; `StepCodes.ofStep4_subCodes_T5` (its Step 5 code on the instance `a` is
  `Step5TuplesW.step5CodeFull h.glueCodes a.G a.G'`) and `StepCodes.D5_ofStep4` (its Step 5 code
  part is a function of `h.glueCodes` only), both by `rfl`.

So the only part of `StepCodes h` left is Step 4. No numbered statement of the paper is proved here.
-/

namespace ShortestVectorLIP

open WordRAM

namespace CitedResults

variable (h : CitedResults)

/-- **The contracts of the three routines of Step 5's tuple phase on every instance** (the field
`StepCodes.tupSpec`), for the code parts `ctxData h.glueCodes` (the data of a frame),
`mtabData h.glueCodes` (the table of the cosets `M_{z,z'}`) and `cosetData h.glueCodes` (the coset
`C_w`): `Step5TuplesW.tupSpecFull h.glueCodes a.G a.G'`. -/
noncomputable def tupSpecFull (a : Instance) :
    Step5TuplesW.TupSpec h.PF h.MO h.O a.G a.G'
      (h.tupData (Step5TuplesW.ctxData h.glueCodes) (Step5TuplesW.mtabData h.glueCodes)
        (Step5TuplesW.cosetData h.glueCodes)) :=
  Step5TuplesW.tupSpecFull h.glueCodes a.G a.G'

end CitedResults

namespace StepCodes

/-- **The codes of Steps 4 and 5 from the codes of Step 4**: the Step 4 fields as given, and for
Step 5 the implemented routines of the tuple phase (`ctxData`, `mtabData`, `cosetData` of
`h.glueCodes`, with the contracts `h.tupSpecFull`). -/
noncomputable def ofStep4 (h : CitedResults) (D4 : TopLevelW.CodeData) (step4 : ∀ a : Instance, Step4Code h a)
    (step4_codeData : ∀ a : Instance, TopLevelW.codeData (step4 a).T4 = D4) : StepCodes h where
  D4 := D4
  step4 := step4
  step4_codeData := step4_codeData
  tupX := Step5TuplesW.ctxData h.glueCodes
  tupM := Step5TuplesW.mtabData h.glueCodes
  tupC := Step5TuplesW.cosetData h.glueCodes
  tupSpec := h.tupSpecFull

/-- The Step 5 code of `ofStep4` on the instance `a` is `Step5TuplesW.step5CodeFull`. -/
theorem ofStep4_subCodes_T5 (h : CitedResults) (D4 : TopLevelW.CodeData)
    (step4 : ∀ a : Instance, Step4Code h a)
    (step4_codeData : ∀ a : Instance, TopLevelW.codeData (step4 a).T4 = D4) (a : Instance) :
    ((ofStep4 h D4 step4 step4_codeData).subCodes a).T5 =
      Step5TuplesW.step5CodeFull h.glueCodes a.G a.G' :=
  rfl

/-- **The Step 5 code part of `ofStep4` depends only on the codes of the gluing**: it is the code
part of the reference Step 5 code with `tupleDataOf (tupDataOf h.glueCodes (mtabData
h.glueCodes))`. -/
theorem D5_ofStep4 (h : CitedResults) (D4 : TopLevelW.CodeData)
    (step4 : ∀ a : Instance, Step4Code h a)
    (step4_codeData : ∀ a : Instance, TopLevelW.codeData (step4 a).T4 = D4) :
    (ofStep4 h D4 step4 step4_codeData).D5 =
      TopLevelW.codeData (Step5TriplesW.transitionCode TopLevelW.refRep_compat5
        (TopLevelW.refTuple h.PF h.MO (LatticeCoW.hermiteOf h.O)
          (Step5TuplesW.tupleDataOf
            (Step5TuplesW.tupDataOf h.glueCodes (Step5TuplesW.mtabData h.glueCodes))))) :=
  rfl

end StepCodes

end ShortestVectorLIP
