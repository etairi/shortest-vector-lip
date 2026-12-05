import CFSG.Adapters.CatalogueFieldBridges.Exceptional
import CFSG.Adapters.TauCetiExceptional.EvenAll

/-!
# Bridges from TauCeti's catalog to CFSG's root-data models (M10 data plan §3, D1)

The degree bounds for the groups of Lie type (plan §4) are proved on the groups that carry root
data (CFSGCorollary's Steinberg data, CFSG's root groups) and transported to TauCeti's catalog
groups `(CFSGIndex.lie ⟨d, hv⟩).Group` (along `DegreeBound.of_mulEquiv`). CFSGCorollary's
two-generation proofs build these bridges inline. For the untwisted classical families they are
public CFSG declarations (listed below); for the untwisted exceptional families the wrapper in
CFSGCorollary is private (`CFSGCorollary.exists_adjointGroup_mulEquiv`,
`CFSGCorollary/LieType/Chevalley/Exceptional.lean`), so it is restated here, with the field
fixed to `GaloisField p e` (`q = p ^ e`):

* `nonempty_adjointGroup_mulEquiv_of_bridge` (general form) and
  `nonempty_adjointGroup_mulEquiv_E6`, `…_E7`, `…_E8`, `…_F4`, `…_G2`: the catalog group is
  isomorphic to CFSG's adjoint Chevalley group `CFSG.Blueprint.Chevalley.adjointGroup τ K`, which
  carries the Steinberg system of `CFSGCorollary.exists_steinbergSystem_adjointGroup`
  (`…_G2`).

The public bridges used by CFSGCorollary for the classical families (to be used directly):

* `A r q`: `CFSG.ClassicalModels.linearCatalogCandidateEquivPSL r q hv` (to Mathlib's
  `PSL(r + 1, GaloisField p e)`; the cover by `SL` is `typeACover`, `Degree/TypeA.lean`);
* `B r q`: odd `p`, `r ≥ 3`: `CFSG.LieType.Universal.Spin.spinQuotientCenterEquivQuadOdd` and
  `CFSG.RankThree.PartTwo.Census.Carrier.SpinB.typeBGroupEquivStatedProj_odd`; otherwise
  `CFSGCorollary.Symplectic.centerQuotientEquiv` with
  `CFSG.QuasithinUnique.SQTK.typeB2GroupEquivStatedProj` (`r = 2`) or
  `CFSG.RankThree.PartTwo.Census.Carrier.SpinB.typeBGroupEquivStatedProj` (`p = 2`);
* `C r q`: `CFSGCorollary.Symplectic.centerQuotientEquiv` and
  `CFSG.QuasithinUnique.SQTK.typeCGroupEquivStatedProj`;
* `D r q`: `CFSG.LieType.Universal.Spin.spinQuotientCenterEquivQuadPlus` and
  `CFSG.RankThree.PartTwo.Census.Carrier.SpinD.typeDGroupEquivStatedProj_of_valid`;

all over the field `ValidLieTypeIndex.fixedField ⟨d, hv⟩` (finite by
`CFSG.QuasithinUnique.SQTK.finite_validIndex_fixedField`, of order `q` by
`ValidLieTypeIndex.card_fixedField`), as in `CFSGCorollary/LieType/Chevalley/Classical.lean`.
-/

namespace ShortestVectorLIP.Degree

open TauCeti CFSG.Blueprint.Chevalley

/-- **The untwisted exceptional bridge** (restating the private
`CFSGCorollary.exists_adjointGroup_mulEquiv`): from one of CFSG's catalogue bridges
`UntwistedBridgeAll τ c`, the catalog group `c q` is isomorphic to the adjoint Chevalley group of
type `τ` over `GaloisField p e`, `q = p ^ e`. -/
theorem nonempty_adjointGroup_mulEquiv_of_bridge {τ : Tag} {c : PrimePower → LieTypeIndex}
    (hB : CFSG.TauCetiBridge.Even.UntwistedBridgeAll τ c) (q : PrimePower) [Fact q.p.Prime]
    (hv : (c q).Valid) :
    Nonempty (↥(adjointGroup τ (GaloisField q.p q.exponent)) ≃*
      ValidLieTypeIndex.Group ⟨c q, hv⟩) :=
  CFSG.Adapters.CatalogueFieldBridges.nonempty_adjointGroup_catEquiv hB hv
    (by rw [GaloisField.card _ _ q.exponent_pos.ne', PrimePower.card_def])

/-- The bridge for `E₆(q)`. -/
theorem nonempty_adjointGroup_mulEquiv_E6 (q : PrimePower) [Fact q.p.Prime]
    (hv : (LieTypeIndex.E6 q).Valid) :
    Nonempty (↥(adjointGroup .E6 (GaloisField q.p q.exponent)) ≃*
      ValidLieTypeIndex.Group ⟨LieTypeIndex.E6 q, hv⟩) :=
  nonempty_adjointGroup_mulEquiv_of_bridge CFSG.TauCetiBridge.Even.chevalleyBridgesAll.e6 q hv

/-- The bridge for `E₇(q)`. -/
theorem nonempty_adjointGroup_mulEquiv_E7 (q : PrimePower) [Fact q.p.Prime]
    (hv : (LieTypeIndex.E7 q).Valid) :
    Nonempty (↥(adjointGroup .E7 (GaloisField q.p q.exponent)) ≃*
      ValidLieTypeIndex.Group ⟨LieTypeIndex.E7 q, hv⟩) :=
  nonempty_adjointGroup_mulEquiv_of_bridge CFSG.TauCetiBridge.Even.chevalleyBridgesAll.e7 q hv

/-- The bridge for `E₈(q)`. -/
theorem nonempty_adjointGroup_mulEquiv_E8 (q : PrimePower) [Fact q.p.Prime]
    (hv : (LieTypeIndex.E8 q).Valid) :
    Nonempty (↥(adjointGroup .E8 (GaloisField q.p q.exponent)) ≃*
      ValidLieTypeIndex.Group ⟨LieTypeIndex.E8 q, hv⟩) :=
  nonempty_adjointGroup_mulEquiv_of_bridge CFSG.TauCetiBridge.Even.chevalleyBridgesAll.e8 q hv

/-- The bridge for `F₄(q)`. -/
theorem nonempty_adjointGroup_mulEquiv_F4 (q : PrimePower) [Fact q.p.Prime]
    (hv : (LieTypeIndex.F4 q).Valid) :
    Nonempty (↥(adjointGroup .F4 (GaloisField q.p q.exponent)) ≃*
      ValidLieTypeIndex.Group ⟨LieTypeIndex.F4 q, hv⟩) :=
  nonempty_adjointGroup_mulEquiv_of_bridge CFSG.TauCetiBridge.Even.chevalleyBridgesAll.f4 q hv

/-- The bridge for `G₂(q)`. -/
theorem nonempty_adjointGroup_mulEquiv_G2 (q : PrimePower) [Fact q.p.Prime]
    (hv : (LieTypeIndex.G2 q).Valid) :
    Nonempty (↥(adjointGroup .G2 (GaloisField q.p q.exponent)) ≃*
      ValidLieTypeIndex.Group ⟨LieTypeIndex.G2 q, hv⟩) :=
  nonempty_adjointGroup_mulEquiv_of_bridge CFSG.TauCetiBridge.Even.chevalleyBridgesAll.g2 q hv

end ShortestVectorLIP.Degree
