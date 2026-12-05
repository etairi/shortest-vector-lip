import Mathlib.Algebra.Group.End
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.GroupTheory.Solvable
import Mathlib.GroupTheory.Subgroup.Simple
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Two cited facts on finite groups: Schreier's conjecture and the Feit–Thompson theorem

The implementations of the cited permutation-group algorithms of [KL90] (milestone 2: the solvable
radical of a quotient, P16(i); Luks's simplicity test and socle factors, P15(i) and P11(iii);
E. M. Luks, *Computing the composition factors of a permutation group in polynomial time*,
Combinatorica 7 (1987) 87–99) use two results on finite groups that are not proved in this
repository. Each one is stated here as a proposition with Mathlib notions only and taken as an
explicit hypothesis in the default build; the optional CFSG build mode proves both from the
AxiomMath corpus (`schreierConjecture_holds`, `feitThompson_holds` in
`ShortestVectorLIPWithCFSG/`).

* `SchreierConjecture`: for every finite simple group `S`, `Out(S) = Aut(S)/Inn(S)` is solvable.
  Luks uses it in Step 7 of his simplicity test (Luk87, p. 97), and the radical of a quotient
  (`Algorithm/KL90/RadQuot*.lean`) uses it for the kernel of the action on the simple factors of
  a socle. No CFSG-free proof is known; it follows from the classification. The abelian case is
  elementary (a simple abelian group is cyclic, and its automorphisms commute), so the statement
  is made for every simple group, as in LeanEval.
* `FeitThompson`: every finite group of odd order is solvable (Luk87, p. 97, Claim 2: "Let
  `σ ∈ T₁` have order 2 (such `σ` exists by the Feit–Thompson Theorem)").

## Alignment with the AxiomMath statements (checked 2026-12-02 through the GitHub API)

* AxiomMath/LeanEval-solutions, `cfsg/LeanEval/Schreier/Main.lean`:
  `CFSG.Applications.LeanEval.Schreier.outer_solvable (hCFSG : TauCeti.ClassificationStatement.{0})
  (S : Type) [Group S] [Finite S] [IsSimpleGroup S] : Group.IsSolvable (Outer S)`, where
  AxiomMath/CFSG (`b74053f`, `CFSG/LocalAnalysis/ComponentClassification/OuterAutomorphisms.lean`)
  defines `inner G := (MulAut.conj : G →* MulAut G).range` and `Outer G := MulAut G ⧸ inner G`.
  The challenge statement (`cfsg/Challenge/Schreier/Clean.lean`, `schreier_conjecture`) reads
  `(S : Type) [Group S] [Fintype S] [IsSimpleGroup S] :
  Group.IsSolvable (MulAut S ⧸ (MulAut.conj : S →* MulAut S).range)`. Its nonabelian case is the
  corpus theorem `CFSG.RankThree.PartOne.TCB.schreierFor_inCatalog_holds :
  SchreierFor CFSG.Assembly.InCatalog`. `SchreierConjecture` below is `outer_solvable`'s
  conclusion with the classification discharged: the same binders (`Type`, `Finite`) and the same
  quotient (`inner S` unfolds to the range of `MulAut.conj`; the group structures on the quotient
  agree since the normality instances are proofs). The bridge is
  `fun S _ _ _ => outer_solvable hCFSG S`.
* AxiomMath/CFSG (`b74053f`), `CFSG/FeitThompson/OddOrderTheorem.lean`:
  `CFSG.FeitThompson.isSolvable_of_odd_natCard (G : Type*) [Group G] [Finite G]
  (hG : Odd (Nat.card G)) : Group.IsSolvable G`. `FeitThompson` below is its instance at universe
  `0`; the bridge is `fun G _ _ h => CFSG.FeitThompson.isSolvable_of_odd_natCard G h`.

## Main definitions

* `innerAutRange_normal`: `Inn(S)`, the range of `MulAut.conj`, is normal in `Aut(S)`, so that the
  quotient `MulAut S ⧸ (MulAut.conj : S →* MulAut S).range` is a group.
* `SchreierConjecture`, `FeitThompson`: the two propositions.

## Main results

* `schreierConjecture_of_fintype`: the `Fintype` form of the LeanEval challenge statement implies
  `SchreierConjecture`.
-/

namespace ShortestVectorLIP

/-- `Inn(S)` is normal in `Aut(S)`: conjugating `conj s` by an automorphism `α` gives
`conj (α s)`. With this instance the quotient `Out(S)` is a group. -/
instance innerAutRange_normal (S : Type*) [Group S] :
    ((MulAut.conj : S →* MulAut S).range).Normal where
  conj_mem := by
    rintro _ ⟨s, rfl⟩ α
    refine ⟨α s, ?_⟩
    ext x
    simp [MulAut.conj_apply, map_mul, map_inv, MulEquiv.apply_symm_apply]

/-- **Schreier's conjecture** (a theorem, by the classification of finite simple groups): for every
finite simple group `S`, the outer automorphism group `Out(S) = Aut(S)/Inn(S)` is solvable. Stated
for every simple group, abelian or not, exactly as AxiomMath's LeanEval `outer_solvable` (see the
module docstring). -/
def SchreierConjecture : Prop :=
  ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S],
    Group.IsSolvable (MulAut S ⧸ (MulAut.conj : S →* MulAut S).range)

/-- **The Feit–Thompson theorem**: every finite group of odd order is solvable. Stated exactly as
AxiomMath's `CFSG.FeitThompson.isSolvable_of_odd_natCard`, at universe `0` (see the module
docstring). -/
def FeitThompson : Prop :=
  ∀ (G : Type) [Group G] [Finite G], Odd (Nat.card G) → Group.IsSolvable G

/-- The `Fintype` form of Schreier's conjecture (the statement of the LeanEval challenge
`schreier_conjecture`) implies `SchreierConjecture`. -/
theorem schreierConjecture_of_fintype
    (h : ∀ (S : Type) [Group S] [Fintype S] [IsSimpleGroup S],
      Group.IsSolvable (MulAut S ⧸ (MulAut.conj : S →* MulAut S).range)) :
    SchreierConjecture := fun S _ _ _ => by
  have := Fintype.ofFinite S
  exact h S

end ShortestVectorLIP
