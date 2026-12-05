import ShortestVectorLIPWithCFSG.Degree.Assembly.Dispatch
import ShortestVectorLIPWithCFSG.Degree.Classical.Symplectic
import ShortestVectorLIPWithCFSG.Degree.Classical.Orthogonal
import ShortestVectorLIPWithCFSG.Degree.Exceptional.Catalog
import ShortestVectorLIPWithCFSG.Degree.Twisted.TwistedA
import ShortestVectorLIPWithCFSG.Degree.Twisted.TwistedE6
import ShortestVectorLIPWithCFSG.Degree.Twisted.TrialityD4
import ShortestVectorLIPWithCFSG.Degree.Twisted.Suzuki
import ShortestVectorLIPWithCFSG.Degree.Twisted.Ree
import ShortestVectorLIPWithCFSG.Degree.Twisted.TwistedD
import ShortestVectorLIPWithCFSG.Degree.Special.Alternating
import ShortestVectorLIPWithCFSG.Degree.Special.Sp6Two
import ShortestVectorLIPWithCFSG.Degree.Special.Unitary
import ShortestVectorLIPWithCFSG.Degree.Special.Tits
import ShortestVectorLIPWithCFSG.Degree.Special.G2
import ShortestVectorLIPWithCFSG.Degree.Special.Suzuki
import ShortestVectorLIPWithCFSG.Degree.Special.L34
import ShortestVectorLIPWithCFSG.Degree.Special.O8Plus2
import ShortestVectorLIPWithCFSG.Degree.Special.O8Minus2
import ShortestVectorLIPWithCFSG.Degree.Special.O73
import ShortestVectorLIPWithCFSG.Degree.Special.U62
import ShortestVectorLIPWithCFSG.Degree.Special.F4Two
import ShortestVectorLIPWithCFSG.Degree.Special.E6Twisted2
import ShortestVectorLIPWithCFSG.Degree.Special.F4Ree8
import ShortestVectorLIPWithCFSG.Degree.Sporadic.Mathieu
import ShortestVectorLIPWithCFSG.Degree.Sporadic.Janko
import ShortestVectorLIPWithCFSG.Degree.Sporadic.Conway
import ShortestVectorLIPWithCFSG.Degree.Sporadic.HigmanSims
import ShortestVectorLIPWithCFSG.Degree.Sporadic.Held
import ShortestVectorLIPWithCFSG.Degree.Sporadic.Rudvalis
import ShortestVectorLIPWithCFSG.Degree.Sporadic.Suzuki
import ShortestVectorLIPWithCFSG.Degree.Sporadic.ONan
import ShortestVectorLIPWithCFSG.Degree.Sporadic.HaradaNorton
import ShortestVectorLIPWithCFSG.Degree.Sporadic.Monster
import ShortestVectorLIPWithCFSG.Degree.Sporadic.Baby
import ShortestVectorLIPWithCFSG.Degree.Sporadic.J4
import ShortestVectorLIPWithCFSG.Degree.Sporadic.Fi24
import ShortestVectorLIPWithCFSG.Degree.Sporadic.McL
import ShortestVectorLIPWithCFSG.Degree.Sporadic.Th
import ShortestVectorLIPWithCFSG.Degree.Sporadic.Ly
import ShortestVectorLIPWithCFSG.Degree.Sporadic.Fi23
import ShortestVectorLIPWithCFSG.Degree.Sporadic.Co1
import ShortestVectorLIPWithCFSG.Degree.Sporadic.Fi22

/-!
# The inputs of `cfQ6_of_inputs`, filled in

`Degree/Assembly/Inputs.lean` lists, as the fields of `CFQ6Inputs`, one statement per family or
group of the classification: a degree bound `DegreeBound X B` for the covers of the groups of each
family of Lie type, and the bound `CFBound X` itself for the alternating groups `A₅`, `A₆`, the
special small groups of Lie type and the 26 sporadic groups. `cfQ6_of_inputs` derives
`TheoremE.CFQ6` from them through the classification (`Degree/Assembly/Dispatch.lean`). This file
fills the fields from the work packages of `docs/notes/M10-data-plan.md`:

* the families of Lie type (`Degree/TypeA.lean`, `Degree/Classical/`, `Degree/Exceptional/`,
  `Degree/Twisted/`): Heisenberg groups of unipotent radicals and root groups with tori, lifted to
  the covers whose kernel has order prime to the characteristic, and the Schur multipliers;
* the special groups (`Degree/Special/`): certificates in explicit models;
* the sporadic groups (`Degree/Sporadic/`): prime-order, extraspecial and semiregular
  certificates in the library's models, checked by the kernel.

So every input holds (`cfQ6Inputs_holds`), and with it `TheoremE.CFQ6` (`cfQ6_holds`): for every
finite quasisimple group whose central quotient is not an alternating group of degree greater than
six, and every faithful irreducible complex representation of degree `d`, at most `60^(d−1)`
automorphisms fix it up to conjugation.
-/

namespace ShortestVectorLIP.Degree

/-- **Every input of `cfQ6_of_inputs` except the family `²D_r`**, which is supplied separately
(`cfQ6Inputs_holds`). -/
theorem cfQ6Inputs_of_twistedD (hD : TwistedDInput) : CFQ6Inputs :=
  { A5 := cfBound_A5
    A6 := cfBound_A6
    typeA := typeAInput_holds
    twistedA := degreeBound_twistedA_all
    typeB := degreeBound_typeB_all
    typeC := degreeBound_typeC_all
    typeD := degreeBound_typeD_all
    twistedD := hD
    typeE6 := degreeBound_E6
    typeE7 := degreeBound_E7
    typeE8 := degreeBound_E8
    typeF4 := degreeBound_F4
    typeG2 := degreeBound_G2
    twistedE6 := degreeBound_twistedE6_all
    trialityD4 := degreeBound_trialityD4_all
    suzuki := degreeBound_suzuki_all
    reeG2 := degreeBound_reeG2_all
    reeF4 := degreeBound_reeF4_all
    L3_4 := cfBound_L3_4
    U4_2 := cfBound_U4_2
    U4_3 := cfBound_U4_3
    U6_2 := cfBound_U6_2
    Sp6_2 := cfBound_Sp6_2
    O7_3 := cfBound_O7_3
    O8plus_2 := cfBound_O8plus_2
    O8minus_2 := cfBound_O8minus_2
    F4_2 := cfBound_F4_two
    G2_3 := cfBound_G2_3
    G2_4 := cfBound_G2_4
    twistedE6_2 := cfBound_twistedE6_two
    Sz8 := cfBound_Sz8
    twistedF4_8 := cfBound_reeF4_one
    tits := cfBound_tits
    M11 := cfBound_M11
    M12 := cfBound_M12
    M22 := cfBound_M22
    M23 := cfBound_M23
    M24 := cfBound_M24
    J1 := cfBound_J1
    J2 := cfBound_J2
    J3 := cfBound_J3
    J4 := cfBound_J4
    HS := cfBound_HS
    McL := cfBound_McL
    He := cfBound_He
    Ru := cfBound_Ru
    Suz := cfBound_Suz
    ONan := cfBound_ONan
    Co1 := cfBound_Co1
    Co2 := cfBound_Co2
    Co3 := cfBound_Co3
    Fi22 := cfBound_Fi22
    Fi23 := cfBound_Fi23
    Fi24Prime := cfBound_Fi24Prime
    HN := cfBound_HN
    Ly := cfBound_Ly
    Th := cfBound_Th
    B := cfBound_B
    M := cfBound_M }

/-- **Every input of `cfQ6_of_inputs` holds.** -/
theorem cfQ6Inputs_holds : CFQ6Inputs :=
  cfQ6Inputs_of_twistedD degreeBound_twistedD_all

/-- **The input (CF_{Q₆,60}) of Theorem E holds** (in the CFSG build): for every finite quasisimple
group `L` whose central quotient is not an alternating group of degree greater than six, and every
faithful irreducible `ρ : L →* GL (Fin d) ℂ`, at most `60^(d−1)` automorphisms of `L` fix `ρ` up
to conjugation. -/
theorem cfQ6_holds : TheoremE.CFQ6 :=
  cfQ6_of_inputs cfQ6Inputs_holds

end ShortestVectorLIP.Degree
