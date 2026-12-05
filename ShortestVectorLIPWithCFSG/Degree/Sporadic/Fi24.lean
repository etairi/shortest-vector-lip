import ShortestVectorLIPWithCFSG.Degree.Sporadic.Common
import ShortestVectorLIP.Groups.Degree.Sporadic.ExtraspecialCover
import CFSG.LocalAnalysis.RankThreeTheoremC.Fi24K.Facts

/-!
# The degree bound for `Fi₂₄′` (M10 data plan §6, row `Fi₂₄′`; work package D6)

`DegreeBound` for TauCeti's catalog group of the Fischer group `Fi₂₄′`, from the extraspecial
subgroup `7^{1+2}` of AxiomMath/CFSG's matrix model `CFSG.Sporadic.Fi24.J ≤ GL₇₈₁(3)`
(`docs/notes/M10-data-plan.md`, §6; `docs/notes/M10-phase0b.md`, Table A, row `Fi₂₄′`):

* `X7`, `Y7` of order `7` whose commutator `C7 = ⁅X7, Y7⁆` has order `7` and commutes with both
  (`CFSG.HardMathSupport.Dickson.I271.Fi7.fi7_cube`, `fi7_comm_xy`, `orderOf_C7`);
* `sK 1087 * C7 ^ 3 = C7 * sK 1087`
  (`CFSG.LocalAnalysis.RankThreeTheoremC.Fi24K.sK_1087_conj`, the library's element `M7 3` of
  `fi7_conj_rel`), so `(sK 1087)⁻¹` maps `C7` to `C7 ^ 3`, and `3` has order `6` modulo `7`;
* the Schur multiplier of `Fi₂₄′` has order `3`, prime to `7`, so the `7`-elements lift to every
  cover (toolkit T0) and the `r^{1+2}` bound with a normalizing element (toolkit T6,
  `degreeBound_of_commutator_pair`) gives `6 · 7 = 42`.

## Main results

* `degreeBound_Fi24Prime : DegreeBound (CFSGIndex.sporadic .Fi24Prime).Group 42`.
* `sporadicCF60_Fi24Prime : SporadicCF60 .Fi24Prime 15` (`R₆₀(Fi₂₄′) = 15`, plan §1.2) and
  `cfBound_Fi24Prime`.

## References

* `docs/notes/M10-data-plan.md`, §1.2, §6; `docs/notes/M10-phase0b.md`, Table A.
-/

namespace ShortestVectorLIP.Degree

open Module TauCeti CFSG.Blueprint.NativeSporadic
open CFSG.HardMathSupport.Dickson.I271.Fi7 CFSG.LocalAnalysis.RankThreeTheoremC.Fi24K
open scoped commutatorElement

/-- `3` has order `6` modulo `7`. -/
theorem fi24_orderOf_three : orderOf ((3 : ℕ) : ZMod 7) = 6 := by
  rw [orderOf_eq_iff (by norm_num)]
  exact ⟨by decide, by decide⟩

/-- The matrix model `J ≤ GL₇₈₁(3)` is isomorphic to the catalog group of `Fi₂₄′`
(`CFSG.Sporadic.Fi24.fi24EquivJ` and the library's bridge `nonempty_carrier_mulEquiv_group`). -/
theorem fi24_nonempty_mulEquiv :
    Nonempty (CFSG.Sporadic.Fi24.J ≃* (CFSGIndex.sporadic .Fi24Prime).Group) := by
  obtain ⟨e⟩ := CFSG.Sporadic.Bridge.nonempty_carrier_mulEquiv_group .Fi24Prime
  exact ⟨CFSG.Sporadic.Fi24.fi24EquivJ.symm.trans e⟩

/-- **The degree bound for the matrix model of `Fi₂₄′`**, from `7^{1+2}` and `(sK 1087)⁻¹`:
`DegreeBound J 42`. -/
theorem degreeBound_fi24Model : DegreeBound CFSG.Sporadic.Fi24.J 42 := by
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  obtain ⟨e⟩ := fi24_nonempty_mulEquiv
  obtain ⟨hx7, hy7, -, hcx, hcy, -⟩ := fi7_cube
  have hcx' : ⁅X7, Y7⁆ * X7 = X7 * ⁅X7, Y7⁆ := by rw [fi7_comm_xy]; exact hcx
  have hcy' : ⁅X7, Y7⁆ * Y7 = Y7 * ⁅X7, Y7⁆ := by rw [fi7_comm_xy]; exact hcy
  have hc : orderOf ⁅X7, Y7⁆ = 7 := by rw [fi7_comm_xy]; exact orderOf_C7
  have hk : (sK 1087)⁻¹ * ⁅X7, Y7⁆ * (sK 1087)⁻¹⁻¹ = ⁅X7, Y7⁆ ^ 3 := by
    rw [fi7_comm_xy, inv_inv, mul_assoc, ← sK_1087_conj, inv_mul_cancel_left]
  refine (degreeBound_of_commutator_pair (X := CFSG.Sporadic.Fi24.J) (r := 7) ?_ hx7 hy7 hcx'
    hcy' hc hk).mono (le_of_eq ?_)
  · intro L _ _ _ π hπ hker
    have h1 := natCard_ker_dvd_hopfMultiplier_of_mulEquiv π hπ hker e
    rw [natCard_hopfMultiplier_sporadic .Fi24Prime] at h1
    exact Nat.Coprime.coprime_dvd_right h1 (by decide)
  · rw [fi24_orderOf_three]

/-- **The degree bound for `Fi₂₄′`**: every faithful irreducible complex representation of every
perfect central extension of `Fi₂₄′` has dimension at least `42`. -/
theorem degreeBound_Fi24Prime : DegreeBound (CFSGIndex.sporadic .Fi24Prime).Group 42 := by
  obtain ⟨e⟩ := fi24_nonempty_mulEquiv
  exact degreeBound_fi24Model.of_mulEquiv e

/-- **The sporadic input of (CF_{Q₆,60}) for `Fi₂₄′`**, with `R₆₀(Fi₂₄′) = 15`:
`DegreeBound Fi₂₄′ 15` and `|Aut Fi₂₄′| ≤ 2 |Fi₂₄′| ≤ 60^14`. -/
theorem sporadicCF60_Fi24Prime : SporadicCF60 .Fi24Prime 15 :=
  sporadicCF60_of_ne_M (by decide) (degreeBound_Fi24Prime.mono (by norm_num)) (by decide)

/-- **`CFBound` for `Fi₂₄′`.** -/
theorem cfBound_Fi24Prime : CFBound (CFSGIndex.sporadic .Fi24Prime).Group :=
  sporadicCF60_Fi24Prime.cfBound

end ShortestVectorLIP.Degree
