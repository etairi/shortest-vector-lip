import ShortestVectorLIPWithCFSG.Degree.Sporadic.Common
import ShortestVectorLIP.Groups.Degree.Sporadic.ExtraspecialCover
import CFSG.Monster.B.Pinned.Primes.ThreeTwelve

/-!
# The degree bound for the Baby Monster (M10 data plan §6, row `B`; work package D6)

`DegreeBound` for TauCeti's catalog group of the Baby Monster `B`, from the extraspecial subgroup
`3^{1+8}` of AxiomMath/CFSG's native model `NativeSporadic.B` (`docs/notes/M10-data-plan.md`, §6;
`docs/notes/M10-phase0b.md`, Table A, row `B`):

* `CFSG.Monster.B.Pinned.commData_three : CommData 3 qThree zThree MThree`: eight elements
  `qThree i` of order `3`, `zThree` of order `3` commuting with them, `bcomm (qThree i) (qThree j)
  = zThree ^ (MThree i j).val` with `MThree` invertible over `ZMod 3` (`bcomm_qThree`,
  `isUnit_det_MThree`);
* `zThree_conj_x : xThree⁻¹ * zThree * xThree = zThree ^ 2`, and `2` has order `2` modulo `3`;
* the Schur multiplier of `B` has order `2`, prime to `3` (`natCard_hopfMultiplier_carrier`), so
  the `3`-elements lift to every cover (toolkit T0) and the extraspecial bound with a normalizing
  element (toolkit T6, `degreeBound_of_commMatrix`) gives `2 · 3^4 = 162`.

## Main results

* `degreeBound_B : DegreeBound (CFSGIndex.sporadic .B).Group 162`.
* `sporadicCF60_B : SporadicCF60 .B 21` and `cfBound_B`. (Plan §1.2 lists `R₆₀(B) = 20`, computed
  with `|Out B| = 1`; with the library's bound `|Out| ≤ 2`, `2 |B| ≤ 60^20` needs `R = 21`.)

## References

* `docs/notes/M10-data-plan.md`, §1.2, §6; `docs/notes/M10-phase0b.md`, Table A.
-/

namespace ShortestVectorLIP.Degree

open Module TauCeti CFSG.Blueprint.NativeSporadic CFSG.Monster.B.Pinned

/-- `2` has order `2` modulo `3`. -/
theorem baby_orderOf_two : orderOf ((2 : ℕ) : ZMod 3) = 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact orderOf_eq_prime (by decide) (by decide)

/-- **The degree bound for the native model of `B`**, from `3^{1+8}` and an element inverting its
center: `DegreeBound (Carrier .B) 162`. -/
theorem degreeBound_babyCarrier : DegreeBound (Carrier .B) 162 := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have hk : xThree⁻¹ * zThree * xThree⁻¹⁻¹ = zThree ^ 2 := by
    rw [inv_inv]
    exact zThree_conj_x
  have h := degreeBound_of_commMatrix (X := Carrier .B) (r := 3) (m := 4) ?_ (q := qThree)
    (z := zThree) orderOf_zThree (fun i => by rw [← orderOf_qThree i]; exact pow_orderOf_eq_one _)
    comm_qThree_zThree (M := MThree) bcomm_qThree isUnit_det_MThree hk
  · refine h.mono (le_of_eq ?_)
    rw [baby_orderOf_two]
    norm_num
  · intro L _ _ _ π hπ hker
    have h1 := natCard_ker_dvd_hopfMultiplier π hπ hker
    rw [natCard_hopfMultiplier_carrier .B] at h1
    exact Nat.Coprime.coprime_dvd_right h1 (by decide)

/-- **The degree bound for the Baby Monster**: every faithful irreducible complex representation of
every perfect central extension of `B` has dimension at least `162`. -/
theorem degreeBound_B : DegreeBound (CFSGIndex.sporadic .B).Group 162 :=
  degreeBound_sporadic_of_carrier .B degreeBound_babyCarrier

/-- **The sporadic input of (CF_{Q₆,60}) for `B`**, with `R = 21`: `DegreeBound B 21` and
`|Aut B| ≤ 2 |B| ≤ 60^20`. -/
theorem sporadicCF60_B : SporadicCF60 .B 21 :=
  sporadicCF60_of_ne_M (by decide) (degreeBound_B.mono (by norm_num)) (by decide)

/-- **`CFBound` for the Baby Monster.** -/
theorem cfBound_B : CFBound (CFSGIndex.sporadic .B).Group := sporadicCF60_B.cfBound

end ShortestVectorLIP.Degree
