import ShortestVectorLIPWithCFSG.Degree.Sporadic.Common
import ShortestVectorLIPWithCFSG.Degree.Sporadic.Packed
import Certificates.Kernel.VecCert.Co3Bound
import CFSG.Certificates.Kernel.Orders.Co3.Checks.K
import Certificates.Kernel.Sporadic.Co2.Rels
import CFSG.Certificates.Kernel.Orders.Co2.Checks.K

/-!
# Degree bounds for the Conway groups Co₂, Co₃ (M10 data plan §6, work package D6)

`DegreeBound X e` (`Groups/Degree/Transport.lean`) for TauCeti's catalog groups
`X = (CFSGIndex.sporadic s).Group` from a prime-normalizer certificate in AxiomMath/CFSG's native
model `CFSG.Blueprint.NativeSporadic.Carrier s`, transported along the library's bridge
(`Degree/Sporadic/Common.lean`): an element `g` of prime order `q` and `h` with
`h * g * h⁻¹ = g ^ k`, `k` of order `e` modulo `q`. Since `q ≥ 5` is prime to every sporadic
Schur multiplier, the bound holds for every cover (`degreeBound_sporadic_of_pn`).

| group | `q : e` | `k` | ATLAS program for the normalizer | `R₆₀` |
|---|---|---|---|---|
| `Co₃` | `23:11` | `12` | `Co3G1-max4W1` (M₂₃) | 8 |
| `Co₂` | `23:11` | `16` | `Co2G1-max9W1` (M₂₃) | 9 |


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

/-! ## `Co₃` -/

/-- The packed multiplication for the native `Co₃` (AxiomMath/CFSG's constants). -/
private noncomputable abbrev co3Mul : ℕ → ℕ → ℕ :=
  mulR 2 6 132 22 4 CFSG.KD.OrdCo3.L CFSG.KD.OrdCo3.H CFSG.KD.OrdCo3.CM CFSG.KD.OrdCo3.RM

/-- The packed identity matrix for the native `Co₃`. -/
private noncomputable abbrev co3One : ℕ := CFSG.KD.OrdCo3.ONE

/-- Validity of a packed `22 × 22` matrix over `ZMod 2`. -/
private noncomputable abbrev co3Valid : ℕ → Bool :=
  validM 2 (22 * 132) CFSG.KD.OrdCo3.L CFSG.KD.OrdCo3.H

/-- The packed seeds of the native `Co₃` (AxiomMath/CFSG's registers). -/
private noncomputable abbrev co3A : ℕ := CFSG.KD.OrdCo3.RW 1

private noncomputable abbrev co3B : ℕ := CFSG.KD.OrdCo3.RW 2

private theorem co3_seedA : decode 2 22 1 Co3Seed1 = ordMat 2 22 6 132 co3A :=
  CertificateChecks.KernelVec.Co3Bound.mA_eq

private theorem co3_seedB : decode 2 22 1 Co3Seed2 = ordMat 2 22 6 132 co3B :=
  CertificateChecks.KernelVec.Co3Bound.mB_eq

private theorem co3_valid : co3Valid co3A = true ∧ co3Valid co3B = true := by
  decide +kernel

private theorem co3_orders :
    Nat.beq (regPow co3Mul co3One co3A 3) co3One = true ∧
      Nat.beq (regPow co3Mul co3One co3B 4) co3One = true := by
  decide +kernel

private theorem co3_check : regPNCheck co3Mul co3One (fun X => !Nat.beq X co3One)
    [(1, 2), (3, 2), (3, 4), (2, 2), (5, 5), (7, 5), (8, 8), (3, 5), (10, 10), (11, 10), (12, 12),
    (13, 10), (14, 14), (15, 9), (16, 10), (6, 17), (18, 6), (19, 17), (20, 6), (17, 17),
    (21, 22), (17, 17), (24, 17), (6, 25), (26, 6), (27, 17), (28, 6), (17, 17), (30, 17),
    (31, 31), (32, 32), (33, 32), (29, 34), (35, 6), (17, 17), (37, 17), (38, 38), (39, 39),
    (36, 40), (41, 6), (17, 17), (43, 17), (44, 44), (42, 45)]
    [co3One, co3A, co3B] 23 46 23 12 = true := by
  decide +kernel

private theorem co3_order : orderOf ((12 : ℕ) : ZMod 23) = 11 :=
  (orderOf_eq_iff (by norm_num)).2 (by decide)

/-- **`Co₃`: PN certificate `23:11`** (ATLAS program `Co3G1-max4W1 (M₂₃)`): every faithful
irreducible complex representation of every perfect central extension of `Co₃` has
dimension at least `11`. -/
theorem degreeBound_Co3 : DegreeBound (CFSGIndex.sporadic .Co3).Group 11 := by
  have : Fact (Nat.Prime 23) := ⟨by norm_num⟩
  obtain ⟨g, h, hg, hk⟩ := exists_pn_of_matCheck
    CFSG.KD.OrdCo3.consts co3_seedA co3_seedB
    co3_valid.1 co3_valid.2 (by norm_num) (by norm_num) co3_orders.1 co3_orders.2 co3_check
  have hD := degreeBound_sporadic_of_pn .Co3 (g := g) (h := h) (by norm_num) hg hk
  rwa [co3_order] at hD

/-- **`Co₃`**: `DegreeBound` with `R = 8` and `|Aut Co₃| ≤ 60^7`. -/
theorem sporadicCF60_Co3 : SporadicCF60 .Co3 8 :=
  sporadicCF60_of_ne_M (by decide) (degreeBound_Co3.mono (by norm_num)) (by decide +kernel)

/-- **The input (CF_{Q₆,60}) for `Co₃`.** -/
theorem cfBound_Co3 : CFBound (CFSGIndex.sporadic .Co3).Group :=
  sporadicCF60_Co3.cfBound

/-! ## `Co₂` -/

/-- The packed multiplication for the native `Co₂` (AxiomMath/CFSG's constants). -/
private noncomputable abbrev co2Mul : ℕ → ℕ → ℕ :=
  mulR 2 6 132 22 4 CFSG.KD.OrdCo2.L CFSG.KD.OrdCo2.H CFSG.KD.OrdCo2.CM CFSG.KD.OrdCo2.RM

/-- The packed identity matrix for the native `Co₂`. -/
private noncomputable abbrev co2One : ℕ := CFSG.KD.OrdCo2.ONE

/-- Validity of a packed `22 × 22` matrix over `ZMod 2`. -/
private noncomputable abbrev co2Valid : ℕ → Bool :=
  validM 2 (22 * 132) CFSG.KD.OrdCo2.L CFSG.KD.OrdCo2.H

/-- The packed seeds of the native `Co₂` (AxiomMath/CFSG's registers). -/
private noncomputable abbrev co2A : ℕ := CFSG.KD.OrdCo2.RH 1

private noncomputable abbrev co2B : ℕ := CFSG.KD.OrdCo2.RH 2

private theorem co2_seedA : decode 2 22 1 Co2Seed1 = ordMat 2 22 6 132 co2A :=
  CertificateChecks.KernelSpor.Co2Rels.mA_eq

private theorem co2_seedB : decode 2 22 1 Co2Seed2 = ordMat 2 22 6 132 co2B :=
  CertificateChecks.KernelSpor.Co2Rels.mB_eq

private theorem co2_valid : co2Valid co2A = true ∧ co2Valid co2B = true := by
  decide +kernel

private theorem co2_orders :
    Nat.beq (regPow co2Mul co2One co2A 2) co2One = true ∧
      Nat.beq (regPow co2Mul co2One co2B 5) co2One = true := by
  decide +kernel

private theorem co2_check : regPNCheck co2Mul co2One (fun X => !Nat.beq X co2One)
    [(1, 2), (3, 2), (3, 4), (3, 5), (6, 3), (7, 4), (3, 8), (9, 4), (7, 10), (4, 5), (11, 12),
    (13, 13), (14, 14), (3, 3), (4, 4), (16, 17), (18, 18), (19, 19), (20, 18), (21, 21),
    (22, 18), (23, 14), (24, 18), (15, 25), (26, 26), (27, 27), (28, 26), (29, 29), (30, 26),
    (31, 31), (32, 15), (33, 26), (26, 25), (35, 35), (36, 36), (36, 25), (38, 37), (34, 39),
    (39, 39), (41, 39), (42, 34), (43, 39), (44, 34), (39, 39), (46, 39), (45, 47), (48, 34),
    (49, 39), (50, 34), (39, 39), (52, 39), (53, 53), (51, 54), (55, 34), (56, 39), (57, 34),
    (58, 39), (59, 34), (60, 39), (61, 34), (39, 39), (63, 39), (62, 64), (65, 34), (66, 39),
    (34, 34), (67, 68), (69, 39), (70, 34), (71, 39), (72, 34), (73, 39), (74, 34), (39, 39),
    (76, 39), (75, 77), (78, 34), (79, 39), (80, 34), (39, 39), (81, 82), (83, 34), (39, 39),
    (85, 39), (84, 86), (87, 34), (39, 39), (89, 39), (88, 90)]
    [co2One, co2A, co2B] 40 91 23 16 = true := by
  decide +kernel

private theorem co2_order : orderOf ((16 : ℕ) : ZMod 23) = 11 :=
  (orderOf_eq_iff (by norm_num)).2 (by decide)

/-- **`Co₂`: PN certificate `23:11`** (ATLAS program `Co2G1-max9W1 (M₂₃)`): every faithful
irreducible complex representation of every perfect central extension of `Co₂` has
dimension at least `11`. -/
theorem degreeBound_Co2 : DegreeBound (CFSGIndex.sporadic .Co2).Group 11 := by
  have : Fact (Nat.Prime 23) := ⟨by norm_num⟩
  obtain ⟨g, h, hg, hk⟩ := exists_pn_of_matCheck
    CFSG.KD.OrdCo2.consts co2_seedA co2_seedB
    co2_valid.1 co2_valid.2 (by norm_num) (by norm_num) co2_orders.1 co2_orders.2 co2_check
  have hD := degreeBound_sporadic_of_pn .Co2 (g := g) (h := h) (by norm_num) hg hk
  rwa [co2_order] at hD

/-- **`Co₂`**: `DegreeBound` with `R = 9` and `|Aut Co₂| ≤ 60^8`. -/
theorem sporadicCF60_Co2 : SporadicCF60 .Co2 9 :=
  sporadicCF60_of_ne_M (by decide) (degreeBound_Co2.mono (by norm_num)) (by decide +kernel)

/-- **The input (CF_{Q₆,60}) for `Co₂`.** -/
theorem cfBound_Co2 : CFBound (CFSGIndex.sporadic .Co2).Group :=
  sporadicCF60_Co2.cfBound

end ShortestVectorLIP.Degree
