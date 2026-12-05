import ShortestVectorLIPWithCFSG.Degree.Sporadic.Common
import ShortestVectorLIPWithCFSG.Degree.Sporadic.Packed
import Certificates.Kernel.Sporadic.HS.Rels
import CFSG.Certificates.Kernel.Orders.HS.Checks.K

/-!
# Degree bounds for the Higman–Sims group HS (M10 data plan §6, work package D6)

`DegreeBound X e` (`Groups/Degree/Transport.lean`) for TauCeti's catalog groups
`X = (CFSGIndex.sporadic s).Group` from a prime-normalizer certificate in AxiomMath/CFSG's native
model `CFSG.Blueprint.NativeSporadic.Carrier s`, transported along the library's bridge
(`Degree/Sporadic/Common.lean`): an element `g` of prime order `q` and `h` with
`h * g * h⁻¹ = g ^ k`, `k` of order `e` modulo `q`. Since `q ≥ 5` is prime to every sporadic
Schur multiplier, the bound holds for every cover (`degreeBound_sporadic_of_pn`).

| group | `q : e` | `k` | ATLAS program for the normalizer | `R₆₀` |
|---|---|---|---|---|
| `HS` | `7:6` | `5` | `HSG1-max5W1` (S₈) | 6 |


The certificates are register programs (`Groups/Degree/Sporadic/Register.lean`): register `0` is
the identity, `1, 2` are the two seeds (the ATLAS standard generators of the native model
`(seedMonoid p d mode s₁ s₂)ˣ`), and each pair `(i, j)` appends the product of registers `i` and
`j`. They were compiled from the ATLAS v3 straight-line program for the named maximal subgroup
and the words of `docs/notes/M10-phase0b.md` §5 (inverses as powers), and checked in GAP and
independently (numpy) on the library's generator files before the kernel check. The kernel
multiplies AxiomMath/CFSG's packed matrices (`mulR`, `ordMat`, through `exists_pn_of_matCheck`,
`Degree/Sporadic/Packed.lean`); the seeds are identified with packed matrices by the library's
seed lemmas (`seed_sound`).

`R₆₀ = min {d : 2 |X| ≤ 60^(d−1)}` uses the library's bound `|Out X| ≤ 2`
(`tmSporadicOutInput_proved`).

## Main results

For each group `X` above: `degreeBound_X : DegreeBound (CFSGIndex.sporadic .X).Group e`,
`sporadicCF60_X : SporadicCF60 .X R₆₀`, and `cfBound_X`, the input (CF_{Q₆,60}) for the
quasisimple groups with central quotient `X`.
-/

namespace ShortestVectorLIP.Degree

open TauCeti CFSG.KC.Ord CFSG.KS.Ord CFSG.Blueprint.NativeSporadic

/-! ## `HS` -/

/-- The packed multiplication for the native `HS` (AxiomMath/CFSG's constants). -/
private noncomputable abbrev hsMul : ℕ → ℕ → ℕ :=
  mulR 2 6 120 20 4 CFSG.KD.OrdHS.L CFSG.KD.OrdHS.H CFSG.KD.OrdHS.CM CFSG.KD.OrdHS.RM

/-- The packed identity matrix for the native `HS`. -/
private noncomputable abbrev hsOne : ℕ := CFSG.KD.OrdHS.ONE

/-- Validity of a packed `20 × 20` matrix over `ZMod 2`. -/
private noncomputable abbrev hsValid : ℕ → Bool :=
  validM 2 (20 * 120) CFSG.KD.OrdHS.L CFSG.KD.OrdHS.H

/-- The packed seeds of the native `HS` (AxiomMath/CFSG's registers). -/
private noncomputable abbrev hsA : ℕ := CFSG.KD.OrdHS.RH 1

private noncomputable abbrev hsB : ℕ := CFSG.KD.OrdHS.RH 2

private theorem hs_seedA : decode 2 20 1 HSSeed1 = ordMat 2 20 6 120 hsA :=
  CertificateChecks.KernelSpor.HSRels.mA_eq

private theorem hs_seedB : decode 2 20 1 HSSeed2 = ordMat 2 20 6 120 hsB :=
  CertificateChecks.KernelSpor.HSRels.mB_eq

private theorem hs_valid : hsValid hsA = true ∧ hsValid hsB = true := by
  decide +kernel

private theorem hs_orders :
    Nat.beq (regPow hsMul hsOne hsA 2) hsOne = true ∧
      Nat.beq (regPow hsMul hsOne hsB 5) hsOne = true := by
  decide +kernel

private theorem hs_check : regPNCheck hsMul hsOne (fun X => !Nat.beq X hsOne)
    [(1, 2), (3, 2), (3, 4), (3, 5), (6, 3), (7, 4), (3, 8), (9, 4), (10, 10), (10, 11), (3, 3),
    (3, 13), (14, 14), (15, 15), (16, 16), (17, 15), (18, 18), (19, 12), (20, 15), (4, 4),
    (4, 22), (23, 23), (24, 24), (25, 25), (26, 23), (23, 6), (28, 27), (21, 29), (30, 21),
    (29, 29), (32, 29), (33, 33), (31, 34), (35, 21), (29, 29), (37, 29), (38, 38), (36, 39),
    (40, 21), (41, 29), (42, 21), (43, 29), (44, 21), (29, 29), (46, 29), (47, 47), (48, 48),
    (45, 49), (50, 21)]
    [hsOne, hsA, hsB] 29 51 7 5 = true := by
  decide +kernel

private theorem hs_order : orderOf ((5 : ℕ) : ZMod 7) = 6 :=
  (orderOf_eq_iff (by norm_num)).2 (by decide)

/-- **`HS`: PN certificate `7:6`** (ATLAS program `HSG1-max5W1 (S₈)`): every faithful
irreducible complex representation of every perfect central extension of `HS` has
dimension at least `6`. -/
theorem degreeBound_HS : DegreeBound (CFSGIndex.sporadic .HS).Group 6 := by
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  obtain ⟨g, h, hg, hk⟩ := exists_pn_of_matCheck
    CFSG.KD.OrdHS.consts hs_seedA hs_seedB
    hs_valid.1 hs_valid.2 (by norm_num) (by norm_num) hs_orders.1 hs_orders.2 hs_check
  have hD := degreeBound_sporadic_of_pn .HS (g := g) (h := h) (by norm_num) hg hk
  rwa [hs_order] at hD

/-- **`HS`**: `DegreeBound` with `R = 6` and `|Aut HS| ≤ 60^5`. -/
theorem sporadicCF60_HS : SporadicCF60 .HS 6 :=
  sporadicCF60_of_ne_M (by decide) (degreeBound_HS.mono (by norm_num)) (by decide +kernel)

/-- **The input (CF_{Q₆,60}) for `HS`.** -/
theorem cfBound_HS : CFBound (CFSGIndex.sporadic .HS).Group :=
  sporadicCF60_HS.cfBound

end ShortestVectorLIP.Degree
