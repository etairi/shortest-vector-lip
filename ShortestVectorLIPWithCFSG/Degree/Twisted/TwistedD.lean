import ShortestVectorLIPWithCFSG.Degree.Twisted.Multiplier
import ShortestVectorLIPWithCFSG.Degree.Classical.Symplectic
import ShortestVectorLIP.Groups.Degree.Twisted.TwistedDFrame
import ShortestVectorLIP.Groups.Degree.Arith.Formulas

/-!
# Degree bounds for `²D_r(q) = PΩ⁻_{2r}(q)` (M10 data plan §4, row `²D_r`)

Work package D3, the family `²D_r`. TauCeti's catalog group `twistedD r q` (`r ≥ 4`) is
isomorphic to CFSG's projective minus-type orthogonal group
`StatedProj (StatedOmega (StatedQuadMinus r K b c))` over the fixed field `K` with `q` elements,
for some `b, c ∈ K` such that `s ² + b s + c` has no root in `K`
(`CFSG.RankThree.PartTwo.Census.Carrier.SpinD.exists_typeTwistedDGroupEquivStatedProj_of_valid`,
the bridge used by `CFSGCorollary.twoGenerated_twistedD`). `StatedOmega Q` is the commutator
subgroup of the isometry group of `Q`, and CFSG's minus-type form of rank `m + 1` is
definitionally the form `quadFormMinus m K b c` of `Groups/Degree/Twisted/TwistedDFrame.lean`
(`statedOmega_quadMinus_eq`, `rfl`): `m` hyperbolic planes plus the anisotropic plane, Witt index
`m = r − 1`. The Siegel transformations of the hyperbolic frame of rank `r − 1` lie in `Ω`, so the
type-`D` Heisenberg bound of the long-root subsystem `D_{r−1}` applies
(`le_finrank_statedProj_omegaMinus_of_cover`, through `minus_siegel_pow_le_finrank_of_cover` and
cf-bcd's `siegel_pow_le_finrank_of_cover`): `q ^ (2 (r − 1) − 4) = q ^ (2 r − 6)` for every
central extension of order prime to `p`, and no condition on `b, c` or `q` is needed. The quotient
map to `StatedProj` kills only scalars (`statedProj_mk_eq_one`). The Schur multiplier of `²D_r(q)`
is `gcd(4, q ^ r + 1)`, prime to `p`, with no exceptional part
(`coprime_natCard_hopfMultiplier_twistedD`, Griess's table in AxiomMath/CFSG), so every perfect
central extension is covered (`degreeBound_of_coprime_hopfMultiplier_of_mulEquiv`).

## Main results

* `le_finrank_statedProj_omegaMinus_of_cover`: the bound `q ^ (2 (m + 1))` on
  `PΩ⁻_{2(m+4)}(q)` for central extensions of order prime to `p` (any `b, c`).
* `degreeBound_twistedD`, **`degreeBound_twistedD_all`**: `DegreeBound (twistedD r q)
  (degTwistedD r q) = q ^ (2 r − 6)` for **every** valid index, including `²D₄(2) = O⁻₈(2)` (bound
  `4`; there only the arithmetic of `(CF_{Q₆,60})` fails, `4 < 6 = R₆₀` (plan §5), and the
  dispatch uses the special field `CFQ6Inputs.O8minus_2`). `degreeBound_twistedD_all` has the
  type of the field `TwistedDInput` of `CFQ6Inputs` (`Degree/Assembly/Inputs.lean`).

## References

* `docs/notes/M10-data-plan.md`, §3, §4 (row `²D_r`), §5 (row `O⁻₈(2)`).
* `docs/notes/CF-bcd-handoff.md` (the Siegel bound), `docs/notes/CF-tw-handoff.md` (the
  multiplier).
-/

namespace ShortestVectorLIP.Degree

open Module TauCeti CFSG.Open

section Model

variable {K : Type} [Field K]

/-- CFSG's `Ω` of the minus-type form of rank `m + 1` is the commutator subgroup of the isometry
group of `quadFormMinus m K b c`. -/
theorem statedOmega_quadMinus_eq (m : ℕ) (b c : K) :
    StatedOmega (StatedQuadMinus (m + 1) K b c) =
      ⁅isometrySubgroup (quadFormMinus m K b c), isometrySubgroup (quadFormMinus m K b c)⁆ :=
  rfl

variable [Finite K]

/-- **The type-`D_{m+3}` bound on `PΩ⁻_{2(m+4)}(q)`** for central extensions of order prime to
`p` (`q = |K|`, any `b, c ∈ K`): `q ^ (2 (m + 1)) ≤ dim W`. (`StatedOmega (StatedQuadMinus (m + 4)
K b c)` is definitionally the group `Ω` of `minus_siegel_pow_le_finrank_of_cover`,
`statedOmega_quadMinus_eq`, and the projection to `StatedProj` kills only scalars.) -/
theorem le_finrank_statedProj_omegaMinus_of_cover {p : ℕ} [CharP K p] (m : ℕ) (b c : K)
    {L : Type} [Group L] [Finite L]
    {π : L →* StatedProj (StatedOmega (StatedQuadMinus (m + 4) K b c))}
    (hπ : IsCoprimeCentralExt π p) {W : Type} [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] (ρ : L →* (W ≃ₗ[ℂ] W)) (hρ : Function.Injective ρ) :
    Nat.card K ^ (2 * (m + 1)) ≤ finrank ℂ W :=
  minus_siegel_pow_le_finrank_of_cover m b c (QuotientGroup.mk' _) (statedProj_mk_eq_one _) hπ ρ
    hρ

end Model

section Catalog

/-- **The degree bound for `²D_r(q) = PΩ⁻_{2r}(q)`** (plan §4 row `²D_r`): for every valid index
(`r ≥ 4`), `DegreeBound (twistedD r q) (degTwistedD r q) = q ^ (2 r − 6)`. -/
theorem degreeBound_twistedD (r : ℕ) (q : PrimePower) (hv : (LieTypeIndex.twistedD r q).Valid) :
    DegreeBound (ValidLieTypeIndex.Group ⟨LieTypeIndex.twistedD r q, hv⟩)
      (degTwistedD r q.card) := by
  have hr : 4 ≤ r := by
    simpa using (LieTypeIndex.inStandardRange_iff _).1 ((LieTypeIndex.valid_iff _).1 hv).1
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 4 := ⟨r - 4, by omega⟩
  have : Finite ↥(ValidLieTypeIndex.fixedField ⟨LieTypeIndex.twistedD (m + 4) q, hv⟩) :=
    CFSG.QuasithinUnique.SQTK.finite_validIndex_fixedField _
  have hcard : Nat.card ↥(ValidLieTypeIndex.fixedField ⟨LieTypeIndex.twistedD (m + 4) q, hv⟩) =
      q.p ^ q.exponent := by
    rw [ValidLieTypeIndex.card_fixedField]
    change (LieTypeIndex.twistedD (m + 4) q).fieldOrder = _
    rw [LieTypeIndex.fieldOrder_twistedD, PrimePower.card_def]
  have : CharP ↥(ValidLieTypeIndex.fixedField ⟨LieTypeIndex.twistedD (m + 4) q, hv⟩) q.p :=
    CFSG.LocalAnalysis.ComponentInitial.finite_field_prime_power_characteristic q.prime_p
      q.exponent_pos hcard
  obtain ⟨b, c, -, ⟨e⟩⟩ :=
    CFSG.RankThree.PartTwo.Census.Carrier.SpinD.exists_typeTwistedDGroupEquivStatedProj_of_valid
      (m + 4) q hv
  refine degreeBound_of_coprime_hopfMultiplier_of_mulEquiv
    (coprime_natCard_hopfMultiplier_twistedD (m + 4) q hv) e ?_
  intro L _ _ π hπ W _ _ _ ρ hρ
  have h := le_finrank_statedProj_omegaMinus_of_cover m b c hπ ρ hρ
  rw [hcard, ← PrimePower.card_def] at h
  rwa [degTwistedD, show 2 * (m + 4) - 6 = 2 * (m + 1) by omega]

/-- **The degree bound for every `²D` catalog entry**, on TauCeti's index group (the type of the
field `TwistedDInput` of `CFQ6Inputs`). -/
theorem degreeBound_twistedD_all (r : ℕ) (q : PrimePower)
    (hv : (LieTypeIndex.twistedD r q).Valid) :
    DegreeBound (CFSGIndex.lie ⟨LieTypeIndex.twistedD r q, hv⟩).Group (degTwistedD r q.card) :=
  degreeBound_twistedD r q hv

end Catalog

end ShortestVectorLIP.Degree
