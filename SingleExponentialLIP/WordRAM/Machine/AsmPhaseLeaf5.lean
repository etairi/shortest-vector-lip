import SingleExponentialLIP.WordRAM.Machine.AsmPhaseLeaf3
import SingleExponentialLIP.WordRAM.Machine.AsmPhaseLeaf4
import SingleExponentialLIP.WordRAM.Machine.AsmPhaseGet7
import SingleExponentialLIP.WordRAM.Machine.AsmPhaseNode3

/-!
# Lemma 18 on the word RAM: the leaf phase

Part of the phases of the assembly (Lemma 18 of *Lattice Isomorphism in Single-Exponential Time
via the Geometry of Shortest Vectors*, §5.2); no numbered statement of the paper is proved here.

**`leafCodeOf CH MC K : AsmCoW.LeafCode PF MO (LatticeCoW.hermiteOf O)`**: the leaf `LeafW` with the
candidates `candCode K (getCCode n n' n)` (`CandW`, the pair cosets by `getCCode`), for the codes
`CH` of the square Hermite normal form, `MC` of the membership test and `K` of the gluing.
`leafCodeOf_code`: its program is `LeafW.program (candData K getCData) CH MC` (`rfl`), which depends
only on the codes.
-/

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword Algorithm

namespace AsmPhaseW

/-- **The leaf phase of the assembly** (`AsmCoW.LeafCode`): `LeafW` with the candidates of
`CandW`. -/
def leafCodeOf {PF : PointFilter} {MO : MembershipOracle} {O : SquareHNFOracle}
    (CH : SquareHNFCode O) (MC : MembershipCode MO) (K : GlueW.GlueCodes PF MO O) :
    AsmCoW.LeafCode PF MO (LatticeCoW.hermiteOf O) where
  r := LeafW.zone (candData K getCData) CH MC + 30
  code := LeafW.program (candData K getCData) CH MC
  pg := LeafW.pg
  pg' := LeafW.pg2
  pt := LeafW.pt
  pp := LeafW.pp
  beta := LeafW.beta
  half := LeafW.half
  frontier := LeafW.frontier
  res := LeafW.res
  roles_nodup := by simp [Fin.ext_iff]
  time := fun w {n n'} G G' T =>
    LeafW.time CH MC PF w G G' T fun g => CandW.time K (getCCode n n' n) w G G' T g
  exec := fun {w} x {n n' _} {G G' T} hw hbeta hhalf hf hGp hGp' hG hG' hT hP hfit =>
    citedRun_keep_mono
      (LeafW.exec (candData K getCData) CH MC hw x
        (ct := fun g => CandW.time K (getCCode n n' n) w G G' T g)
        (candCode K (getCCode n n' n) hGp hGp') (fun _ => rfl) hbeta hhalf hf hG hG' hT hP hfit)
      fun i hi => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hi ⊢
        rcases hi with rfl | rfl <;> simp

/-- The program of the leaf phase depends only on the codes. -/
theorem leafCodeOf_code {PF : PointFilter} {MO : MembershipOracle} {O : SquareHNFOracle}
    (CH : SquareHNFCode O) (MC : MembershipCode MO) (K : GlueW.GlueCodes PF MO O) :
    (leafCodeOf CH MC K).code = LeafW.program (candData K getCData) CH MC :=
  rfl

end AsmPhaseW

end SingleExponentialLIP.WordRAM
