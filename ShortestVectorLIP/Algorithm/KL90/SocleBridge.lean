import ShortestVectorLIP.Algorithm.KL90.SocleSpec
import ShortestVectorLIP.Algorithm.KL90.ChiefSeries
import ShortestVectorLIP.Algorithm.KL90.PNSSpec
import ShortestVectorLIP.Algorithm.KL90.RadQuotSpec

/-!
# [KL90] stage F5: the procedures with Luks's simplicity test

The socle-factor procedure, P15(i) and P11(iii) (`Socle.lean`, `SocleSpec.lean`,
`ChiefSeries.lean`) are parametric in a simplicity test `p : PNSFn` meeting `PNSSpec`. Here `p` is
Luks's test `pns` (E. M. Luks, *Computing the composition factors of a permutation group in
polynomial time*, Combinatorica 7 (1987), Problem 5.1; `Algorithm/KL90/PNS.lean`), whose report of
simplicity is correct given Feit–Thompson and Schreier's conjecture (`pns_none_of_cited`).

## Main definitions and results

* `pnsFn O`, `pnsFn_spec_of_core`, `pnsFn_spec`: `pns` as a `PNSFn` meeting `PNSSpec`.
* `kl90SocleFactors O : SocleFactorsFn` with `kl90SocleFactors_spec` (the procedure `sf` of stage
  S4, `Algorithm/KL90/RadQuotFactors.lean`).
* `kl90SocleOracle O hFT hS : QuotientSocleOracle` ([KL90, P15(i)], R′: `K = Rad G`).
* `kl90ChiefSeriesOracle O hFT hS : QuotientChiefSeriesOracle` ([KL90, P11(iii)], R′: `G/K` a direct
  product of nonabelian simple groups).
* `kl90SolvableRadicalOracleCited O hFT hS : QuotientSolvableRadicalOracle` ([KL90, P16(i)] for
  every `K`, stage S4 with `sf = kl90SocleFactors O`).
-/

namespace ShortestVectorLIP.Algorithm.KL90

open Equiv

variable (O : MembershipOracle)

/-- **Luks's simplicity test** as a `PNSFn`. -/
def pnsFn : PNSFn := fun _ T => pns O T

/-- `pns` meets `PNSSpec`, given the group-theoretic core of Luk87 §5. -/
theorem pnsFn_spec_of_core (hcore : PnsCoreHyp) : PNSSpec (pnsFn O) :=
  ⟨fun _ _ _ h => pns_some h, fun _ _ hT h => pns_none hcore hT h⟩

/-- **`pns` meets `PNSSpec`**, given Feit–Thompson and Schreier's conjecture. -/
theorem pnsFn_spec (hFT : FeitThompson) (hS : SchreierConjecture) : PNSSpec (pnsFn O) :=
  pnsFn_spec_of_core O (pnsCoreHyp_of_cited hFT hS)

/-- **The socle-factor procedure** with Luks's simplicity test. -/
def kl90SocleFactors : SocleFactorsFn :=
  socleFactors O (pnsFn O)

/-- **Specification of `kl90SocleFactors`** (the interface of stage S4). -/
theorem kl90SocleFactors_spec (hFT : FeitThompson) (hS : SchreierConjecture) :
    SocleFactorsSpec (kl90SocleFactors O) :=
  socleFactors_spec (pnsFn_spec O hFT hS)

/-- **A `QuotientSocleOracle`** ([KL90, P15(i)] for `K = Rad G`). -/
def kl90SocleOracle (hFT : FeitThompson) (hS : SchreierConjecture) : QuotientSocleOracle :=
  kl90SocleOracleOf O (pnsFn O) (pnsFn_spec O hFT hS)

/-- **A `QuotientChiefSeriesOracle`** ([KL90, P11(iii)] for `G/K` a direct product of nonabelian
simple groups). -/
def kl90ChiefSeriesOracle (hFT : FeitThompson) (hS : SchreierConjecture) :
    QuotientChiefSeriesOracle :=
  kl90ChiefSeriesOracleOf O (pnsFn O) (pnsFn_spec O hFT hS)

/-- **A `QuotientSolvableRadicalOracle`** ([KL90, P16(i)] for every `K`): stage S4's RadQ with the
socle factors of this stage. -/
def kl90SolvableRadicalOracleCited (hFT : FeitThompson) (hS : SchreierConjecture) :
    QuotientSolvableRadicalOracle :=
  kl90SolvableRadicalOracle O hS (kl90SocleFactors O) (kl90SocleFactors_spec O hFT hS)

/-- The run function of `kl90SocleOracle`. -/
theorem kl90SocleOracle_run (hFT : FeitThompson) (hS : SchreierConjecture) {n : ℕ}
    (gG gK : List (Perm (Fin n))) :
    (kl90SocleOracle O hFT hS).run gG gK = socleOut O (pnsFn O) gG :=
  rfl

/-- The run function of `kl90ChiefSeriesOracle`. -/
theorem kl90ChiefSeriesOracle_run (hFT : FeitThompson) (hS : SchreierConjecture) {n : ℕ}
    (gG gK : List (Perm (Fin n))) :
    (kl90ChiefSeriesOracle O hFT hS).run gG gK = chiefRun O (pnsFn O) gG gK :=
  rfl

end ShortestVectorLIP.Algorithm.KL90
