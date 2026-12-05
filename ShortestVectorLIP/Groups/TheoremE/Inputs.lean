import ShortestVectorLIP.Groups.TheoremE.Assembly
import ShortestVectorLIP.Groups.TheoremE.Perm.Intransitive
import ShortestVectorLIP.Groups.TheoremE.Perm.Imprimitive
import ShortestVectorLIP.Groups.TheoremE.Perm.Affine
import ShortestVectorLIP.Groups.TheoremE.Perm.NonAffine
import ShortestVectorLIP.Groups.TheoremE.Linear.Reducible
import ShortestVectorLIP.Groups.TheoremE.Linear.Imprimitive
import ShortestVectorLIP.Groups.TheoremE.Linear.NilpotentCase
import ShortestVectorLIP.Groups.TheoremE.Linear.ComponentCase
import ShortestVectorLIP.Groups.TheoremE.Linear.Arith
import ShortestVectorLIP.Groups.TheoremE.Collins.ChermakDelgado
import ShortestVectorLIP.Groups.TheoremE.Collins.Monomial
import ShortestVectorLIP.Groups.TheoremE.Collins.AlternatingStep

/-!
# Theorem E: the classification-free inputs, assembled

`Assembly.lean` proves Theorem E and the two target bounds from the interfaces of
`Interfaces.lean`. Every interface except `CFQ6` is now proved:

* the permutation cases (`Perm/`): intransitive, imprimitive, primitive affine, primitive
  non-affine (deleted permutation module);
* the linear cases (`Linear/`): reducible, irreducible imprimitive, primitive with
  `F(G) > Z(G)`, primitive with `F(G) = Z(G) < G` (components), and the arithmetic facts
  (A1), (A2);
* the steps for the uniform Jordan bound (`Collins/`): Chermak–Delgado, monomiality of nilpotent
  linear groups, and the stabilizer bound for covers of alternating groups.

What remains is `CFQ6`, the statement about quasisimple groups that needs the classification of
finite simple groups: for every finite quasisimple `L` whose central quotient is not an
alternating group of degree above 6, and every faithful irreducible complex representation of `L`
of dimension `d`, at most `60^(d−1)` automorphisms of `L` fix it up to conjugation. From it, the
narrowed form of [Rob24, Thm 1.2(i)] (`robinsonBoundDeg6_of_cfQ6`) and the uniform Jordan bound
with exponent constant 42 (`collinsUniformBound_of_cfQ6`) follow.
-/

namespace ShortestVectorLIP.TheoremE

/-- **The classification-free inputs of Theorem E**, all proved. -/
theorem theoremEInputs_holds : TheoremEInputs :=
  { permIntransitive := permIntransitiveCase_holds
    permImprimitive := permImprimitiveCase_holds
    permAffine := permAffineCase_holds
    permNonAffine := permNonAffineCase_holds
    linearReducible := linearReducibleCase_holds
    linearImprimitive := linearImprimitiveCase_holds
    linearPrimitiveNilpotent := linearPrimitiveNilpotentCase_holds
    linearPrimitiveComponent := linearPrimitiveComponentCase
    arithA1 := arithA1_holds
    arithA2 := arithA2_holds }

/-- **[Rob24, Theorem 1.2(i)] for groups without alternating composition factors of degree above
6**, from `CFQ6` alone: a finite subgroup of `GL(n, ℂ)`, `n > 0`, has a nilpotent normal subgroup
of index at most `60^(n−1)`. -/
theorem robinsonBoundDeg6_of_cfQ6 (hCF : CFQ6) : RobinsonBoundDeg6 :=
  robinsonBoundDeg6_of theoremEInputs_holds hCF

/-- **Jordan's theorem with a uniform bound**, from `CFQ6` alone: every finite subgroup of
`GL(n, ℂ)` has an abelian normal subgroup of index at most `(2n)^(42 n)`. -/
theorem collinsUniformBound_of_cfQ6 (hCF : CFQ6) : CollinsUniformBound 42 :=
  collinsUniformBound_of theoremEInputs_holds hCF alternatingStep monomialStep chermakDelgadoStep

/-- **The cited statement `RobinsonBound` from `CFQ6`**: [Rob24, Theorem 1.2(i)], the bound on
`α`, in the form the final theorem cites (no alternating composition factor of degree greater
than six; `Cited/Structural.lean`). -/
theorem robinsonBound_of_cfQ6 (hCF : CFQ6) : RobinsonBound :=
  robinsonBoundDeg6_of_cfQ6 hCF

/-- **The cited statement `CollinsTheoremA` from `CFQ6`**: [Col07, Theorem A] in the form the
final theorem cites (an abelian normal subgroup of index at most `(2n)^{42 n}` for `n ≥ 71`;
`Cited/Structural.lean`), from the uniform bound for every `n`. -/
theorem collinsTheoremA_of_cfQ6 (hCF : CFQ6) : CollinsTheoremA :=
  fun n _ G hG => collinsUniformBound_of_cfQ6 hCF n G hG

end ShortestVectorLIP.TheoremE
