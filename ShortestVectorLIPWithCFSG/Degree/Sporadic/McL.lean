import ShortestVectorLIPWithCFSG.Degree.Sporadic.Common
import ShortestVectorLIP.Groups.Degree.Sporadic.ExtraspecialCover
import CFSG.LocalAnalysis.AGLEmbedding.KFactProofs.McLFiveLocal
import CFSG.RankThree.Native.HSMcLSmall

/-!
# The degree bound for `McL` (M10 data plan §6, row `McL`; work package D6)

`DegreeBound` for TauCeti's catalog group of the McLaughlin group, from the library's description
of its Sylow `5`-subgroup `5^{1+2}` (`docs/notes/M10-data-plan.md`, §6; `docs/notes/M10-phase0b.md`,
Table A, row `McL`), with no new computation:

* `CFSG.AGLEmbeddingD2.heisLocal_mclP`: for any group `X ≃* mcl275P` (the library's permutation
  model on `275` points, `CFSG.RankThree.Native.mcl275Equiv`) and any Sylow `5`-subgroup `R` of
  `X`, `HeisLocal 5 R`: `R` has exponent `5`, `⁅R, R⁆ = Z(R)` has order `5`, and some `t` and
  `m`, `λ` with `λ` of order `4` modulo `5` satisfy `t^m x t^{−m} ∈ x^λ Z(R)` for all `x ∈ R`;
* so `t^m` acts on `R / Z(R)` as the scalar `λ` and on `Z(R)` as `λ²`, of order `2`
  (`exists_commutator_pair_of_conj_eq_pow_mul`, classification-free);
* the Schur multiplier of `McL` has order `3`, prime to `5`, so the `r^{1+2}` bound with a
  normalizing element on covers (toolkits T0 + T6, `degreeBound_of_commutator_pair`) gives
  `2 · 5 = 10 ≥ 7`.

## Main results

* `degreeBound_McL : DegreeBound (CFSGIndex.sporadic .McL).Group 10`.
* `sporadicCF60_McL : SporadicCF60 .McL 7` (`R₆₀(McL) = 7`, plan §1.2) and `cfBound_McL`.

## References

* `docs/notes/M10-data-plan.md`, §1.2, §6; `docs/notes/M10-phase0b.md`, Table A.
-/

namespace ShortestVectorLIP.Degree

open Module TauCeti
open scoped commutatorElement

/-- If `λ` has order `4` modulo `5`, then `λ²` has order `2`. -/
theorem mcl_orderOf_sq {lam : ℕ} (h : orderOf (lam : ZMod 5) = 5 - 1) :
    orderOf ((lam * lam : ℕ) : ZMod 5) = 2 := by
  rw [Nat.cast_mul, ← sq, orderOf_pow' _ two_ne_zero, h]
  rfl

/-- **The degree bound for `McL`**: every faithful irreducible complex representation of every
perfect central extension of `McL` has dimension at least `10`. -/
theorem degreeBound_McL : DegreeBound (CFSGIndex.sporadic .McL).Group 10 := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  obtain ⟨e⟩ := CFSG.Sporadic.Bridge.McL.nonempty_mulEquiv
  let f : (CFSGIndex.sporadic .McL).Group ≃* CFSG.RankThree.Native.mcl275P :=
    e.symm.trans CFSG.RankThree.Native.mcl275Equiv
  have : Finite (CFSGIndex.sporadic .McL).Group := Finite.of_equiv _ f.symm.toEquiv
  obtain ⟨R⟩ : Nonempty (Sylow 5 (CFSGIndex.sporadic .McL).Group) := inferInstance
  obtain ⟨-, -, -, hZ, hcomm, hexp, -, t, -, m, lam, -, -, hlam, -, hpow, -, -⟩ :=
    CFSG.AGLEmbeddingD2.heisLocal_mclP f R
  have hne : ⁅R.toSubgroup, R.toSubgroup⁆ ≠ ⊥ := by
    intro h
    rw [← hcomm, h, Subgroup.card_bot] at hZ
    norm_num at hZ
  obtain ⟨x, y, hx, hy, hcx, hcy, hc, hk⟩ :=
    exists_commutator_pair_of_conj_eq_pow_mul hcomm.le hexp hne hpow
  refine (degreeBound_of_commutator_pair (r := 5) ?_ hx hy hcx hcy hc hk).mono (le_of_eq ?_)
  · intro L _ _ _ π hπ hker
    have h1 := natCard_ker_dvd_hopfMultiplier π hπ hker
    rw [natCard_hopfMultiplier_sporadic .McL] at h1
    exact Nat.Coprime.coprime_dvd_right h1 (by decide)
  · rw [mcl_orderOf_sq hlam]

/-- **The sporadic input of (CF_{Q₆,60}) for `McL`**, with `R₆₀(McL) = 7`: `DegreeBound McL 7`
and `|Aut McL| ≤ 2 |McL| ≤ 60^6`. -/
theorem sporadicCF60_McL : SporadicCF60 .McL 7 :=
  sporadicCF60_of_ne_M (by decide) (degreeBound_McL.mono (by norm_num)) (by decide)

/-- **`CFBound` for `McL`.** -/
theorem cfBound_McL : CFBound (CFSGIndex.sporadic .McL).Group := sporadicCF60_McL.cfBound

end ShortestVectorLIP.Degree
