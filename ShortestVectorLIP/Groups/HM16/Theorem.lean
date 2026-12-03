import ShortestVectorLIP.Groups.HM16.Assembly
import ShortestVectorLIP.Groups.HM16.SpecialBases
import ShortestVectorLIP.Groups.HM16.Structure.Seress
import ShortestVectorLIP.Groups.HM16.Bounds.Sp82
import ShortestVectorLIP.Groups.HM16.Perm.Distinguishing
import ShortestVectorLIP.Groups.HM16.Perm.Primitive
import ShortestVectorLIP.Groups.HM16.Seress.Imprimitive
import ShortestVectorLIP.Groups.HM16.Seress.Certificates
import ShortestVectorLIP.Groups.HM16.Seress.Primitive
import ShortestVectorLIP.Groups.HM16.LargeP.Main
import ShortestVectorLIP.Groups.HM16.LargeP.Symplectic.Assembly
import ShortestVectorLIP.Groups.HM16.LargeP.Symplectic.NonMonomial
import ShortestVectorLIP.Groups.HM16.LargeP.Symplectic.MonoTwo

/-!
# [HM16] Theorem 1.1 for solvable groups: assembly

The workstreams of the proof meet here. Each interface of `Interfaces.lean` is discharged by the
theorem that proves it:

* the structure of maximal primitive solvable linear groups (`maxPrimitiveStructure_holds`,
  `primeOrdTransferAll_holds`; Suprunenko §§19–20, Seress 1996 Lemmas 2.2–2.3);
* the Pálfy–Wolf bound and the bounds on solvable subgroups of small symplectic groups
  (`palfyWolf_holds`, `smallSpBounds_holds`);
* the five cases Seress checked with GAP (`seressCertificates_holds`);
* Seress 1996 for primitive and then irreducible solvable groups over `𝔽₂` and `𝔽₃`
  (`seressPrimitive_holds`, `seressIrreducible_holds`), with his distinguishing colourings
  (`seressDistinguishing5_holds`);
* [HM16] Theorem 3.1(2) and Corollary 3.3 for `q = 3` (`hm16StrongBaseQ3_holds`);
* [HM16] §§3–8 with Halasi–Podoski §5 for `p ≥ 5` (`hm16LargeP_holds`), whose symplectic case
  with `r = 2` rests on `monoBaseTwoTwo_holds` (the monomial case, with a kernel certificate in
  `GL(4, 5)` for `q = 5`) and `sympCaseTwoNonsquare_holds` (the case where `-1` is a non-square).

The result is `halasiMaroti_holds : HalasiMaroti`, [HM16] Theorem 1.1 as the formalization states
it (solvable completely reducible subgroups of `GL(n, 𝔽_p)`, a strong base of size 3, and of
size 2 for `p ≥ 5`), with no hypothesis. `HalasiMarotiSmallP`, the statement for `p ∈ {2, 3}` that
the paper uses, is proved on its own as `halasiMarotiSmallP_holds`.
-/

namespace ShortestVectorLIP.HM16

/-- The Pálfy–Wolf bound, from the structure of maximal primitive solvable groups. -/
theorem palfyWolf_holds : PalfyWolf := palfyWolf_of maxPrimitiveStructure_holds

/-- The bounds on solvable completely reducible subgroups of small symplectic groups that
Seress's counting uses. -/
theorem smallSpBounds_holds : SmallSpBounds :=
  smallSpBounds_of maxPrimitiveStructure_holds palfyWolf_holds

/-- Seress 1996 for primitive solvable linear groups over `𝔽₂` and `𝔽₃`. -/
theorem seressPrimitive_holds : SeressPrimitive (· ≤ 3) :=
  seressPrimitive_of maxPrimitiveStructure_holds primeOrdTransferAll_holds smallSpBounds_holds
    palfyWolf_holds seressCertificates_holds

/-- Seress 1996, Theorem 1.2: distinguishing colourings of solvable permutation groups. -/
theorem seressDistinguishing5_holds : SeressDistinguishing5 :=
  seressDistinguishing5_of (primitiveDistinguishing4_of palfyWolf_holds)

/-- Seress 1996 for irreducible solvable linear groups over `𝔽₂` and `𝔽₃`. -/
theorem seressIrreducible_holds : SeressIrreducible (· ≤ 3) :=
  seressIrreducible_of seressPrimitive_holds seressDistinguishing5_holds

/-- [HM16] Corollary 3.3 for `q = 3`. -/
theorem hm16StrongBaseQ3_holds : HM16StrongBaseQ3 :=
  hm16StrongBaseQ3_of (hm16Thm31Q3_of maxPrimitiveStructure_holds)

/-- **[HM16] Theorem 1.1 for solvable groups over `𝔽₂` and `𝔽₃`**: a strong base of size 3. -/
theorem halasiMarotiSmallP_holds : HalasiMarotiSmallP :=
  halasiMarotiSmallP_of seressIrreducible_holds hm16StrongBaseQ3_holds

/-- [HM16] Theorem 1.1 for solvable groups and `p ≥ 5`, from the two inputs of the symplectic
case with `r = 2`. -/
theorem hm16LargeP_of_symplectic (h2 : MonoBaseTwoTwo) (hns : SympCaseTwoNonsquare) :
    HM16LargeP :=
  hm16LargeP_of seressDistinguishing5_holds (symplecticBaseTwo_of h2 hns)

/-- `HalasiMaroti`, from the two inputs of the symplectic case with `r = 2`. -/
theorem halasiMaroti_of_symplectic (h2 : MonoBaseTwoTwo) (hns : SympCaseTwoNonsquare) :
    HalasiMaroti :=
  halasiMaroti_of seressIrreducible_holds hm16StrongBaseQ3_holds (hm16LargeP_of_symplectic h2 hns)

/-- [HM16] Theorem 1.1 for solvable groups and `p ≥ 5`. -/
theorem hm16LargeP_holds : HM16LargeP :=
  hm16LargeP_of_symplectic monoBaseTwoTwo_holds sympCaseTwoNonsquare_holds

/-- **[HM16] Theorem 1.1 for solvable groups**, as `HalasiMaroti` states it: a solvable completely
reducible subgroup of `GL(n, 𝔽_p)` has a strong base of size 3, and of size 2 when `p ≥ 5`. -/
theorem halasiMaroti_holds : HalasiMaroti :=
  halasiMaroti_of_symplectic monoBaseTwoTwo_holds sympCaseTwoNonsquare_holds

end ShortestVectorLIP.HM16
