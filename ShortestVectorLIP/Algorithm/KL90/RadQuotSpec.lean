import ShortestVectorLIP.Algorithm.KL90.RadQuot

/-!
# [KL90] stage S4: P16(i) against the oracle specification, for every `K`

`radQuot O sf` (`Algorithm/KL90/RadQuot.lean`) meets the specification of
`QuotientSolvableRadicalOracle` (`Algorithm/CitedOracles.lean`) **verbatim**, for every normal
subgroup `K`, given two hypotheses:

* `SchreierConjecture` (`Cited/GroupFacts.lean`), a consequence of the classification of finite
  simple groups, to be discharged by AxiomMath's corpus;
* a socle-factor procedure `sf` with `SocleFactorsSpec sf` (`Algorithm/KL90/RadQuotFactors.lean`),
  to be provided by stage S3 (Luks's simplicity test and socle factors).

The procedure `run` does not depend on either hypothesis; only the specification does.

## Main results

* `radQuot_oracle_spec`: the specification of `QuotientSolvableRadicalOracle`.
* `kl90SolvableRadicalOracle hS sf hsf : QuotientSolvableRadicalOracle`.
-/

namespace ShortestVectorLIP.Algorithm.KL90

open Equiv

variable (O : MembershipOracle) {n : ℕ}

/-- **The specification of `QuotientSolvableRadicalOracle`** (P16(i) of [KL90], every `K`), met by
`radQuot O sf`. -/
theorem radQuot_oracle_spec (hS : SchreierConjecture) (sf : SocleFactorsFn)
    (hsf : SocleFactorsSpec sf) (gG gK : List (Perm (Fin n)))
    (hK : NormalIn (closureList gK) (closureList gG)) :
    IsSolvableRadicalMod (closureList gK) (closureList gG)
      (preimageClosure (radQuot O sf gG gK) gK) := by
  have h := radQuot_spec (O := O) hS hsf gG gK hK
  rw [preimageClosure, sup_eq_left.2 h.1]
  exact h

/-- **A `QuotientSolvableRadicalOracle` for every `K`**, from any membership oracle `O`, given
Schreier's conjecture and a socle-factor procedure meeting `SocleFactorsSpec`. -/
def kl90SolvableRadicalOracle (hS : SchreierConjecture) (sf : SocleFactorsFn)
    (hsf : SocleFactorsSpec sf) : QuotientSolvableRadicalOracle where
  run := fun gG gK => radQuot O sf gG gK
  spec := fun gG gK hK => radQuot_oracle_spec O hS sf hsf gG gK hK

/-- The procedure of `kl90SolvableRadicalOracle` is `radQuot`. -/
theorem kl90SolvableRadicalOracle_run (hS : SchreierConjecture) (sf : SocleFactorsFn)
    (hsf : SocleFactorsSpec sf) (gG gK : List (Perm (Fin n))) :
    (kl90SolvableRadicalOracle O hS sf hsf).run gG gK = radQuot O sf gG gK :=
  rfl

end ShortestVectorLIP.Algorithm.KL90
