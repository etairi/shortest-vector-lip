import ShortestVectorLIPWithCFSG.Degree.Sporadic.Common
import ShortestVectorLIP.Groups.Degree.Sporadic.ExtraspecialCover
import CFSG.Sporadic.Schreier.J4SElevenBase1
import CFSG.Sporadic.J4

/-!
# The degree bound for `J₄` (M10 data plan §6, row `J₄`; work package D6)

`DegreeBound` for TauCeti's catalog group of the Janko group `J₄`, from the extraspecial subgroup
`11^{1+2}` of AxiomMath/CFSG's matrix model `CFSG.Sporadic.J4.J ≤ GL₁₁₂(2)`
(`docs/notes/M10-data-plan.md`, §6; `docs/notes/M10-phase0b.md`, Table A, row `J₄`):

* `qx`, `qy` of order `11` with commutator `qz = ⁅qx, qy⁆` of order `11` commuting with both
  (`qx_pow_eleven`, `qy_pow_eleven`, `qz_mul_qx`, `qz_mul_qy`, `orderOf_qz`; the group
  `Q11 = ⟨qx, qy⟩` is extraspecial of order `11^3`, `isExtraspecial_Q11`);
* `nrm₂_qz : nrm₂ * qz * nrm₂⁻¹ = qz ^ 2`, and `2` has order `10` modulo `11`;
* the Schur multiplier of `J₄` is trivial, so the `r^{1+2}` bound with a normalizing element
  (toolkit T6, `degreeBound_of_commutator_pair`) gives `10 · 11 = 110` for every cover.

## Main results

* `degreeBound_J4 : DegreeBound (CFSGIndex.sporadic .J4).Group 110`.
* `sporadicCF60_J4 : SporadicCF60 .J4 13` (`R₆₀(J₄) = 13`, plan §1.2) and `cfBound_J4`.

## References

* `docs/notes/M10-data-plan.md`, §1.2, §6; `docs/notes/M10-phase0b.md`, Table A.
-/

namespace ShortestVectorLIP.Degree

open Module TauCeti CFSG.Blueprint.NativeSporadic CFSG.Sporadic.J4Schreier
open scoped commutatorElement

/-- `2` has order `10` modulo `11`. -/
theorem j4_orderOf_two : orderOf ((2 : ℕ) : ZMod 11) = 10 := by
  rw [orderOf_eq_iff (by norm_num)]
  exact ⟨by decide, by decide⟩

/-- The matrix model `J ≤ GL₁₁₂(2)` is isomorphic to the catalog group of `J₄`
(`CFSG.Sporadic.J4.seedEquiv` and the library's bridge `nonempty_carrier_mulEquiv_group`). -/
theorem j4_nonempty_mulEquiv :
    Nonempty (CFSG.Sporadic.J4.J ≃* (CFSGIndex.sporadic .J4).Group) := by
  obtain ⟨e⟩ := CFSG.Sporadic.Bridge.nonempty_carrier_mulEquiv_group .J4
  exact ⟨(CFSG.Sporadic.J4.seedEquiv CFSG.Sporadic.J4.j4Facts.mat).symm.trans e⟩

/-- **The degree bound for the matrix model of `J₄`**, from `11^{1+2}` and `nrm₂`:
`DegreeBound J 110`. -/
theorem degreeBound_j4Model : DegreeBound CFSG.Sporadic.J4.J 110 := by
  have : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  obtain ⟨e⟩ := j4_nonempty_mulEquiv
  refine (degreeBound_of_commutator_pair (X := CFSG.Sporadic.J4.J) (r := 11) ?_ qx_pow_eleven
    qy_pow_eleven qz_mul_qx qz_mul_qy orderOf_qz nrm₂_qz).mono (le_of_eq ?_)
  · intro L _ _ _ π hπ hker
    have h1 := natCard_ker_dvd_hopfMultiplier_of_mulEquiv π hπ hker e
    rw [natCard_hopfMultiplier_sporadic .J4] at h1
    exact Nat.Coprime.coprime_dvd_right h1 (by decide)
  · rw [j4_orderOf_two]

/-- **The degree bound for `J₄`**: every faithful irreducible complex representation of every
perfect central extension of `J₄` has dimension at least `110`. -/
theorem degreeBound_J4 : DegreeBound (CFSGIndex.sporadic .J4).Group 110 := by
  obtain ⟨e⟩ := j4_nonempty_mulEquiv
  exact degreeBound_j4Model.of_mulEquiv e

/-- **The sporadic input of (CF_{Q₆,60}) for `J₄`**, with `R₆₀(J₄) = 13`: `DegreeBound J₄ 13` and
`|Aut J₄| ≤ 2 |J₄| ≤ 60^12`. -/
theorem sporadicCF60_J4 : SporadicCF60 .J4 13 :=
  sporadicCF60_of_ne_M (by decide) (degreeBound_J4.mono (by norm_num)) (by decide)

/-- **`CFBound` for `J₄`.** -/
theorem cfBound_J4 : CFBound (CFSGIndex.sporadic .J4).Group := sporadicCF60_J4.cfBound

end ShortestVectorLIP.Degree
