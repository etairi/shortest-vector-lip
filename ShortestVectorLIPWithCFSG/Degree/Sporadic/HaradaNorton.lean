import ShortestVectorLIPWithCFSG.Degree.Sporadic.Common
import ShortestVectorLIPWithCFSG.Degree.Sporadic.Packed
import Certificates.Kernel.Sporadic.HNBr.Rels
import Certificates.Kernel.Sporadic.HNBr.Checks

/-!
# Degree bounds for the Harada–Norton group HN (M10 data plan §6, work package D6)

`DegreeBound X e` (`Groups/Degree/Transport.lean`) for TauCeti's catalog groups
`X = (CFSGIndex.sporadic s).Group` from a prime-normalizer certificate in AxiomMath/CFSG's native
model `CFSG.Blueprint.NativeSporadic.Carrier s`, transported along the library's bridge
(`Degree/Sporadic/Common.lean`): an element `g` of prime order `q` and `h` with
`h * g * h⁻¹ = g ^ k`, `k` of order `e` modulo `q`. Since `q ≥ 5` is prime to every sporadic
Schur multiplier, the bound holds for every cover (`degreeBound_sporadic_of_pn`).

| group | `q : e` | `k` | ATLAS program for the normalizer | `R₆₀` |
|---|---|---|---|---|
| `HN` | `11:10` | `6` | `HNG1-max11W1` (M₁₂:2) | 10 |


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

/-! ## `HN` -/

/-- The packed multiplication for the native `HN` (AxiomMath/CFSG's constants). -/
private noncomputable abbrev hnMul : ℕ → ℕ → ℕ :=
  mulR 5 13 1729 133 9 CFSG.KD.BrHN.L CFSG.KD.BrHN.H CFSG.KD.BrHN.CM CFSG.KD.BrHN.RM

/-- The packed identity matrix for the native `HN`. -/
private noncomputable abbrev hnOne : ℕ := CFSG.KD.BrHN.ONE

/-- Validity of a packed `133 × 133` matrix over `ZMod 5`. -/
private noncomputable abbrev hnValid : ℕ → Bool :=
  validM 5 (133 * 1729) CFSG.KD.BrHN.L CFSG.KD.BrHN.H

/-- The packed seeds of the native `HN` (AxiomMath/CFSG's registers). -/
private noncomputable abbrev hnA : ℕ := CFSG.KD.BrHN.RH 16

private noncomputable abbrev hnB : ℕ := CFSG.KD.BrHN.RH 24

private theorem hn_seedA : decode 5 133 1 HNSeed1 = ordMat 5 133 13 1729 hnA :=
  CertificateChecks.KernelSpor.HNRels.mA_eq

private theorem hn_seedB : decode 5 133 1 HNSeed2 = ordMat 5 133 13 1729 hnB :=
  CertificateChecks.KernelSpor.HNRels.mB_eq

private theorem hn_valid : hnValid hnA = true ∧ hnValid hnB = true := by
  decide +kernel

private theorem hn_orders :
    Nat.beq (regPow hnMul hnOne hnA 2) hnOne = true ∧
      Nat.beq (regPow hnMul hnOne hnB 3) hnOne = true := by
  decide +kernel

private theorem hn_check : regPNCheck hnMul hnOne (fun X => !Nat.beq X hnOne)
    [(1, 2), (3, 2), (3, 4), (3, 5), (6, 5), (3, 7), (8, 4), (9, 4), (3, 10), (11, 5), (12, 4),
    (5, 13), (14, 5), (6, 6), (16, 16), (17, 6), (18, 18), (7, 15), (20, 20), (21, 21), (22, 22),
    (23, 23), (24, 24), (25, 22), (22, 19), (27, 26), (15, 7), (29, 29), (30, 29), (31, 31),
    (32, 29), (33, 33), (34, 34), (35, 35), (36, 36), (37, 34), (38, 38), (39, 34), (34, 2),
    (41, 40), (28, 42), (43, 28), (42, 42), (44, 45), (42, 42), (47, 28), (48, 42), (49, 28),
    (42, 42), (50, 51), (52, 28), (42, 42), (53, 54), (55, 28), (42, 42), (56, 57), (58, 28),
    (59, 42), (60, 28), (42, 42), (61, 62), (63, 28), (64, 42), (65, 28), (66, 42), (67, 28),
    (42, 42), (68, 69), (70, 28), (71, 42), (72, 28), (73, 42), (74, 28), (42, 42), (75, 76),
    (77, 28), (42, 42), (78, 79), (80, 28), (81, 42), (82, 28)]
    [hnOne, hnA, hnB] 46 83 11 6 = true := by
  decide +kernel

private theorem hn_order : orderOf ((6 : ℕ) : ZMod 11) = 10 :=
  (orderOf_eq_iff (by norm_num)).2 (by decide)

/-- **`HN`: PN certificate `11:10`** (ATLAS program `HNG1-max11W1 (M₁₂:2)`): every faithful
irreducible complex representation of every perfect central extension of `HN` has
dimension at least `10`. -/
theorem degreeBound_HN : DegreeBound (CFSGIndex.sporadic .HN).Group 10 := by
  have : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  obtain ⟨g, h, hg, hk⟩ := exists_pn_of_matCheck
    CFSG.KD.BrHN.consts hn_seedA hn_seedB
    hn_valid.1 hn_valid.2 (by norm_num) (by norm_num) hn_orders.1 hn_orders.2 hn_check
  have hD := degreeBound_sporadic_of_pn .HN (g := g) (h := h) (by norm_num) hg hk
  rwa [hn_order] at hD

/-- **`HN`**: `DegreeBound` with `R = 10` and `|Aut HN| ≤ 60^9`. -/
theorem sporadicCF60_HN : SporadicCF60 .HN 10 :=
  sporadicCF60_of_ne_M (by decide) (degreeBound_HN.mono (by norm_num)) (by decide +kernel)

/-- **The input (CF_{Q₆,60}) for `HN`.** -/
theorem cfBound_HN : CFBound (CFSGIndex.sporadic .HN).Group :=
  sporadicCF60_HN.cfBound

end ShortestVectorLIP.Degree
