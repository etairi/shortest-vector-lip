import ShortestVectorLIPWithCFSG.Degree.Assembly.Inputs
import ShortestVectorLIPWithCFSG.Degree.Assembly.LieAut

/-!
# (CF_{Q₆,60}) from the inputs, over TauCeti's classification list (M10 data plan §7, D7)

The dispatch of the assembly: for every index `i` of TauCeti's classification list
`TauCeti.CFSGIndex` whose group `i.Group` is finite and not an alternating group of degree
greater than six, `CFBound i.Group` follows from the inputs `CFQ6Inputs`
(`CFQ6Inputs.cfBound_index`):

* **cyclic** groups: `cfBound_of_commute` (the central quotient of a quasisimple group is not
  abelian);
* **alternating** groups: degree `5` and `6` are the fields `A5`, `A6` (the catalog group is
  `alternatingGroup (Fin n)` by definition); degree `≥ 7` contradicts `NotAlternatingAbove 6`;
* **Lie type**: the special groups are fields; for every other valid index, the family's
  `DegreeBound` field, the library's `|Aut X|` and cf-arith's inequality give `CFBound`
  (`Degree/Assembly/LieAut.lean`);
* **sporadic** groups: one field each.

With the classification as a hypothesis (`TauCeti.ClassificationStatement`, the statement only,
not its proof) this gives `TheoremE.CFQ6` (`cfQ6_of_classification`): a finite simple group `X`
is isomorphic to some `i.Group`, which is then finite, and `CFBound` transports along the
isomorphism. The proof of the classification enters only in `Degree/Assembly/Dispatch.lean`.

## Main results

* `CFQ6Inputs.cfBound_index`: `CFBound i.Group` for every catalog index, from the inputs.
* `cfQ6_of_classification`: `TauCeti.ClassificationStatement.{0} → CFQ6Inputs → CFQ6`.

## References

* `docs/notes/M10-data-plan.md`, §7 (assembly), §8 (D7).
-/

namespace ShortestVectorLIP.Degree

open TauCeti

/-- **`CFBound` for every group of TauCeti's classification list**, from the inputs: for every
index `i` whose group is finite and not an alternating group of degree greater than six. -/
theorem CFQ6Inputs.cfBound_index (h : CFQ6Inputs) (i : CFSGIndex) [Finite i.Group]
    (hX : NotAlternatingAbove 6 i.Group) : CFBound i.Group := by
  rcases i with ⟨p, hp⟩ | ⟨n, hn⟩ | ⟨⟨d, hv⟩⟩ | s
  · exact cfBound_of_commute fun a b => mul_comm a b
  · rcases (show n = 5 ∨ n = 6 ∨ 7 ≤ n by omega) with rfl | rfl | h7
    · exact h.A5.of_mulEquiv (MulEquiv.refl _)
    · exact h.A6.of_mulEquiv (MulEquiv.refl _)
    · exact ((hX n (by omega)).false (MulEquiv.refl _)).elim
  · cases d with
    | A r q =>
      by_cases h34 : r = 2 ∧ q.card = 4
      · obtain ⟨rfl, h4⟩ := h34
        exact h.L3_4 q hv h4
      · exact cfBound_typeA_of_degreeBound r q hv (h.typeA r q hv h34)
    | twistedA r q =>
      by_cases h32 : r = 3 ∧ q.card = 2
      · obtain ⟨rfl, h2⟩ := h32
        exact h.U4_2 q hv h2
      by_cases h33 : r = 3 ∧ q.card = 3
      · obtain ⟨rfl, h3⟩ := h33
        exact h.U4_3 q hv h3
      by_cases h52 : r = 5 ∧ q.card = 2
      · obtain ⟨rfl, h2⟩ := h52
        exact h.U6_2 q hv h2
      exact cfBound_twistedA_of_degreeBound r q hv (h.twistedA r q hv h32 h33 h52)
    | B r q =>
      by_cases h32 : r = 3 ∧ q.card = 2
      · obtain ⟨rfl, h2⟩ := h32
        exact h.Sp6_2 q hv h2
      by_cases h33 : r = 3 ∧ q.card = 3
      · obtain ⟨rfl, h3⟩ := h33
        exact h.O7_3 q hv h3
      exact cfBound_typeB_of_degreeBound r q hv h32 (h.typeB r q hv h32 h33)
    | C r q => exact cfBound_typeC_of_degreeBound r q hv (h.typeC r q hv)
    | D r q =>
      by_cases h42 : r = 4 ∧ q.card = 2
      · obtain ⟨rfl, h2⟩ := h42
        exact h.O8plus_2 q hv h2
      exact cfBound_typeD_of_degreeBound r q hv (h.typeD r q hv h42)
    | twistedD r q =>
      by_cases h42 : r = 4 ∧ q.card = 2
      · obtain ⟨rfl, h2⟩ := h42
        exact h.O8minus_2 q hv h2
      exact cfBound_twistedD_of_degreeBound r q hv h42 (h.twistedD r q hv)
    | E6 q => exact cfBound_E6_of_degreeBound q hv (h.typeE6 q hv)
    | E7 q => exact cfBound_E7_of_degreeBound q hv (h.typeE7 q hv)
    | E8 q => exact cfBound_E8_of_degreeBound q hv (h.typeE8 q hv)
    | F4 q =>
      by_cases h2 : q.card = 2
      · exact h.F4_2 q hv h2
      exact cfBound_F4_of_degreeBound q hv (h.typeF4 q hv h2)
    | G2 q =>
      by_cases h3 : q.card = 3
      · exact h.G2_3 q hv h3
      by_cases h4 : q.card = 4
      · exact h.G2_4 q hv h4
      exact cfBound_G2_of_degreeBound q hv (h.typeG2 q hv h3 h4)
    | twistedE6 q =>
      by_cases h2 : q.card = 2
      · exact h.twistedE6_2 q hv h2
      exact cfBound_twistedE6_of_degreeBound q hv (h.twistedE6 q hv h2)
    | trialityD4 q => exact cfBound_trialityD4_of_degreeBound q hv (h.trialityD4 q hv)
    | suzuki m =>
      by_cases h1 : m = 1
      · subst h1
        exact h.Sz8 hv
      exact cfBound_suzuki_of_degreeBound m hv (h.suzuki m hv h1)
    | reeG2 m => exact cfBound_reeG2_of_degreeBound m hv (h.reeG2 m hv)
    | reeF4 m =>
      by_cases h1 : m = 1
      · subst h1
        exact h.twistedF4_8 hv
      exact cfBound_reeF4_of_degreeBound m hv h1 (h.reeF4 m hv)
    | tits => exact h.tits hv
  · match s with
    | .M11 => exact h.M11
    | .M12 => exact h.M12
    | .M22 => exact h.M22
    | .M23 => exact h.M23
    | .M24 => exact h.M24
    | .J1 => exact h.J1
    | .J2 => exact h.J2
    | .J3 => exact h.J3
    | .J4 => exact h.J4
    | .HS => exact h.HS
    | .McL => exact h.McL
    | .He => exact h.He
    | .Ru => exact h.Ru
    | .Suz => exact h.Suz
    | .ONan => exact h.ONan
    | .Co1 => exact h.Co1
    | .Co2 => exact h.Co2
    | .Co3 => exact h.Co3
    | .Fi22 => exact h.Fi22
    | .Fi23 => exact h.Fi23
    | .Fi24Prime => exact h.Fi24Prime
    | .HN => exact h.HN
    | .Ly => exact h.Ly
    | .Th => exact h.Th
    | .B => exact h.B
    | .M => exact h.M

/-- **(CF_{Q₆,60}) from the classification statement and the inputs**: every finite simple group
is isomorphic to a group of TauCeti's list (the hypothesis `hC`), so `CFQ6Inputs.cfBound_index`
and `cfQ6_of_cfBound` give `TheoremE.CFQ6`. -/
theorem cfQ6_of_classification (hC : ClassificationStatement.{0}) (h : CFQ6Inputs) :
    TheoremE.CFQ6 := by
  refine cfQ6_of_cfBound fun X _ _ hS hX => ?_
  obtain ⟨i, ⟨e⟩⟩ := @hC X _ _ hS
  have : Finite i.Group := Finite.of_equiv X e.toEquiv
  exact (h.cfBound_index i (hX.of_mulEquiv e)).of_mulEquiv e.symm

end ShortestVectorLIP.Degree
