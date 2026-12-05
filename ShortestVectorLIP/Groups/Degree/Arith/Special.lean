import ShortestVectorLIP.Groups.Degree.Arith.Formulas

/-!
# Exact needed degrees `R₆₀(X)` for the small groups of Lie type (M10 data plan, §1.2)

For each group of Lie type in the table of `docs/notes/M10-data-plan.md`, §1.2, with the library's
order formula and `|Out|` bound (`Arith/Formulas.lean`; `q`, `p`, `e` evaluated), we prove

  `ordX * outX ≤ 60 ^ (R - 1)` and `60 ^ (R - 2) < ordX * outX`,

that is, `R = R₆₀(X) = min {d : |X| · tmLieOut ≤ 60 ^ (d - 1)}`. These are the values that the
degree bounds of the special-group package (data plan §5) must reach. They include the three
arithmetic exceptions of the families: `Sp₆(2)` (5), `Ω⁻₈(2)` (6), `²F₄(8)` (15), and the Tits
group (6, with `|Out| ≤ 2` from `tmLieOut .tits`). All by `decide`.

| `X` | index | `R₆₀` | | `X` | index | `R₆₀` |
|---|---|---|---|---|---|---|
| `L₂(7)` | `A 1 7` | 3 | | `O⁺₈(2)` | `D 4 2` | 7 |
| `L₃(3)` | `A 2 3` | 4 | | `O⁻₈(2)` | `twistedD 4 2` | 6 |
| `L₃(4)` | `A 2 4` | 5 | | `G₂(3)`, `G₂(4)` | `G2 3`, `G2 4` | 5, 6 |
| `U₃(3)`, `U₃(4)` | `twistedA 2 3`, `2 4` | 4, 5 | | `F₄(2)` | `F4 2` | 10 |
| `U₄(2)`, `U₄(3)` | `twistedA 3 2`, `3 3` | 4, 6 | | `²E₆(2)` | `twistedE6 2` | 15 |
| `U₆(2)` | `twistedA 5 2` | 8 | | `Sz(8)` | `suzuki 1` | 4 |
| `Sp₆(2)` | `B 3 2` | 5 | | `²F₄(8)` | `reeF4 1` | 15 |
| `O₇(3)` | `B 3 3` | 7 | | `²F₄(2)′` | `tits` | 6 |
| `Sp₄(4)` | `B 2 4` | 5 | | `³D₄(2)` | `trialityD4 2` | 6 |
| `E₆(2)`, `E₇(2)`, `E₈(2)` | | 15, 24, 43 | | | | |

## References

* `docs/notes/M10-data-plan.md`, §1.2 (needed values), §5 (special groups).
-/

namespace ShortestVectorLIP.Degree

/-- `L₂(7)`: `R₆₀ = 3`. -/
theorem need_L2_7 :
    ordA 1 7 * outA 1 7 1 ≤ 60 ^ (3 - 1) ∧ 60 ^ (3 - 2) < ordA 1 7 * outA 1 7 1 := by
  decide

/-- `L₃(3)`: `R₆₀ = 4`. -/
theorem need_L3_3 :
    ordA 2 3 * outA 2 3 1 ≤ 60 ^ (4 - 1) ∧ 60 ^ (4 - 2) < ordA 2 3 * outA 2 3 1 := by
  decide

/-- `L₃(4)`: `R₆₀ = 5`. -/
theorem need_L3_4 :
    ordA 2 4 * outA 2 4 2 ≤ 60 ^ (5 - 1) ∧ 60 ^ (5 - 2) < ordA 2 4 * outA 2 4 2 := by
  decide

/-- `U₃(3)`: `R₆₀ = 4`. -/
theorem need_U3_3 :
    ordTwistedA 2 3 * outTwistedA 2 3 1 ≤ 60 ^ (4 - 1) ∧
      60 ^ (4 - 2) < ordTwistedA 2 3 * outTwistedA 2 3 1 := by
  decide

/-- `U₃(4)`: `R₆₀ = 5`. -/
theorem need_U3_4 :
    ordTwistedA 2 4 * outTwistedA 2 4 2 ≤ 60 ^ (5 - 1) ∧
      60 ^ (5 - 2) < ordTwistedA 2 4 * outTwistedA 2 4 2 := by
  decide

/-- `U₄(2) = PSp₄(3)`: `R₆₀ = 4`. -/
theorem need_U4_2 :
    ordTwistedA 3 2 * outTwistedA 3 2 1 ≤ 60 ^ (4 - 1) ∧
      60 ^ (4 - 2) < ordTwistedA 3 2 * outTwistedA 3 2 1 := by
  decide

/-- `U₄(3)`: `R₆₀ = 6`. -/
theorem need_U4_3 :
    ordTwistedA 3 3 * outTwistedA 3 3 1 ≤ 60 ^ (6 - 1) ∧
      60 ^ (6 - 2) < ordTwistedA 3 3 * outTwistedA 3 3 1 := by
  decide

/-- `U₆(2)`: `R₆₀ = 8`. -/
theorem need_U6_2 :
    ordTwistedA 5 2 * outTwistedA 5 2 1 ≤ 60 ^ (8 - 1) ∧
      60 ^ (8 - 2) < ordTwistedA 5 2 * outTwistedA 5 2 1 := by
  decide

/-- `Sp₆(2)`: `R₆₀ = 5` (the family bound `B = 4` is too small). -/
theorem need_Sp6_2 :
    ordBC 3 2 * outB 3 2 2 1 ≤ 60 ^ (5 - 1) ∧ 60 ^ (5 - 2) < ordBC 3 2 * outB 3 2 2 1 := by
  decide

/-- `O₇(3)`: `R₆₀ = 7`. -/
theorem need_O7_3 :
    ordBC 3 3 * outB 3 3 3 1 ≤ 60 ^ (7 - 1) ∧ 60 ^ (7 - 2) < ordBC 3 3 * outB 3 3 3 1 := by
  decide

/-- `Sp₄(4)`: `R₆₀ = 5`. -/
theorem need_Sp4_4 :
    ordBC 2 4 * outB 2 4 2 2 ≤ 60 ^ (5 - 1) ∧ 60 ^ (5 - 2) < ordBC 2 4 * outB 2 4 2 2 := by
  decide

/-- `O⁺₈(2)`: `R₆₀ = 7`. -/
theorem need_O8plus_2 :
    ordD 4 2 * outD 4 2 1 ≤ 60 ^ (7 - 1) ∧ 60 ^ (7 - 2) < ordD 4 2 * outD 4 2 1 := by
  decide

/-- `O⁻₈(2)`: `R₆₀ = 6` (the family bound `B = 4` is too small). -/
theorem need_O8minus_2 :
    ordTwistedD 4 2 * outTwistedD 4 2 1 ≤ 60 ^ (6 - 1) ∧
      60 ^ (6 - 2) < ordTwistedD 4 2 * outTwistedD 4 2 1 := by
  decide

/-- `G₂(3)`: `R₆₀ = 5`. -/
theorem need_G2_3 : ordG2 3 * outG2 3 1 ≤ 60 ^ (5 - 1) ∧ 60 ^ (5 - 2) < ordG2 3 * outG2 3 1 := by
  decide

/-- `G₂(4)`: `R₆₀ = 6`. -/
theorem need_G2_4 : ordG2 4 * outG2 2 2 ≤ 60 ^ (6 - 1) ∧ 60 ^ (6 - 2) < ordG2 4 * outG2 2 2 := by
  decide

/-- `F₄(2)`: `R₆₀ = 10`. -/
theorem need_F4_2 :
    ordF4 2 * outF4 2 1 ≤ 60 ^ (10 - 1) ∧ 60 ^ (10 - 2) < ordF4 2 * outF4 2 1 := by
  decide

/-- `²E₆(2)`: `R₆₀ = 15`. -/
theorem need_twistedE6_2 :
    ordTwistedE6 2 * outTwistedE6 2 1 ≤ 60 ^ (15 - 1) ∧
      60 ^ (15 - 2) < ordTwistedE6 2 * outTwistedE6 2 1 := by
  decide

/-- `Sz(8)`: `R₆₀ = 4`. -/
theorem need_Sz_8 :
    ordSuzuki (2 ^ (2 * 1 + 1)) * (2 * 1 + 1) ≤ 60 ^ (4 - 1) ∧
      60 ^ (4 - 2) < ordSuzuki (2 ^ (2 * 1 + 1)) * (2 * 1 + 1) := by
  decide

/-- `²F₄(8)`: `R₆₀ = 15` (the family bound `B = 7` is too small). -/
theorem need_twistedF4_8 :
    ordTwistedF4 (2 ^ (2 * 1 + 1)) * (2 * 1 + 1) ≤ 60 ^ (15 - 1) ∧
      60 ^ (15 - 2) < ordTwistedF4 (2 ^ (2 * 1 + 1)) * (2 * 1 + 1) := by
  decide

/-- The Tits group `²F₄(2)′` (`tmLieOut .tits = 2`): `R₆₀ = 6`. -/
theorem need_tits : ordTits * 2 ≤ 60 ^ (6 - 1) ∧ 60 ^ (6 - 2) < ordTits * 2 := by
  decide

/-- `³D₄(2)`: `R₆₀ = 6`. -/
theorem need_trialityD4_2 :
    ordTrialityD4 2 * outTrialityD4 1 ≤ 60 ^ (6 - 1) ∧
      60 ^ (6 - 2) < ordTrialityD4 2 * outTrialityD4 1 := by
  decide

/-- `E₆(2)`: `R₆₀ = 15`. -/
theorem need_E6_2 :
    ordE6 2 * outE6 2 1 ≤ 60 ^ (15 - 1) ∧ 60 ^ (15 - 2) < ordE6 2 * outE6 2 1 := by
  decide

/-- `E₇(2)`: `R₆₀ = 24`. -/
theorem need_E7_2 :
    ordE7 2 * outE7 2 1 ≤ 60 ^ (24 - 1) ∧ 60 ^ (24 - 2) < ordE7 2 * outE7 2 1 := by
  decide

/-- `E₈(2)`: `R₆₀ = 43`. -/
theorem need_E8_2 :
    ordE8 2 * outE8 1 ≤ 60 ^ (43 - 1) ∧ 60 ^ (43 - 2) < ordE8 2 * outE8 1 := by
  decide

end ShortestVectorLIP.Degree
