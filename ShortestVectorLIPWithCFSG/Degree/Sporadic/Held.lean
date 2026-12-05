import ShortestVectorLIPWithCFSG.Degree.Sporadic.Common
import ShortestVectorLIPWithCFSG.Degree.Sporadic.Packed
import Certificates.Kernel.Sporadic.He.Rels
import CFSG.Certificates.Kernel.Orders.He.Checks.K

/-!
# Degree bounds for the Held group He (M10 data plan §6, work package D6)

`DegreeBound X e` (`Groups/Degree/Transport.lean`) for TauCeti's catalog groups
`X = (CFSGIndex.sporadic s).Group` from a prime-normalizer certificate in AxiomMath/CFSG's native
model `CFSG.Blueprint.NativeSporadic.Carrier s`, transported along the library's bridge
(`Degree/Sporadic/Common.lean`): an element `g` of prime order `q` and `h` with
`h * g * h⁻¹ = g ^ k`, `k` of order `e` modulo `q`. Since `q ≥ 5` is prime to every sporadic
Schur multiplier, the bound holds for every cover (`degreeBound_sporadic_of_pn`).

| group | `q : e` | `k` | ATLAS program for the normalizer | `R₆₀` |
|---|---|---|---|---|
| `He` | `17:8` | `8` | `HeG1-max1W1` (S₄(4):2) | 7 |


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

/-! ## `He` -/

/-- The packed multiplication for the native `He` (AxiomMath/CFSG's constants). -/
private noncomputable abbrev heMul : ℕ → ℕ → ℕ :=
  mulR 7 12 600 50 8 CFSG.KD.OrdHe.L CFSG.KD.OrdHe.H CFSG.KD.OrdHe.CM CFSG.KD.OrdHe.RM

/-- The packed identity matrix for the native `He`. -/
private noncomputable abbrev heOne : ℕ := CFSG.KD.OrdHe.ONE

/-- Validity of a packed `50 × 50` matrix over `ZMod 7`. -/
private noncomputable abbrev heValid : ℕ → Bool :=
  validM 7 (50 * 600) CFSG.KD.OrdHe.L CFSG.KD.OrdHe.H

/-- The packed seeds of the native `He` (AxiomMath/CFSG's registers). -/
private noncomputable abbrev heA : ℕ := CFSG.KD.OrdHe.RH 1

private noncomputable abbrev heB : ℕ := CFSG.KD.OrdHe.RH 2

private theorem he_seedA : decode 7 50 1 HeSeed1 = ordMat 7 50 12 600 heA :=
  CertificateChecks.KernelSpor.HeRels.mA_eq

private theorem he_seedB : decode 7 50 1 HeSeed2 = ordMat 7 50 12 600 heB :=
  CertificateChecks.KernelSpor.HeRels.mB_eq

private theorem he_valid : heValid heA = true ∧ heValid heB = true := by
  decide +kernel

private theorem he_orders :
    Nat.beq (regPow heMul heOne heA 2) heOne = true ∧
      Nat.beq (regPow heMul heOne heB 7) heOne = true := by
  decide +kernel

private theorem he_check : regPNCheck heMul heOne (fun X => !Nat.beq X heOne)
    [(1, 2), (3, 2), (3, 4), (3, 5), (6, 3), (7, 4), (3, 8), (2, 9), (10, 10), (11, 10), (12, 12),
    (13, 10), (4, 4), (15, 4), (16, 16), (17, 4), (18, 18), (19, 19), (20, 18), (21, 21),
    (22, 18), (23, 14), (24, 18), (1, 25), (1, 25), (27, 1), (28, 25), (29, 1), (25, 25),
    (30, 31), (32, 1), (25, 25), (34, 25), (33, 35), (36, 1), (37, 25), (38, 1), (39, 25),
    (40, 1), (41, 25), (42, 1), (43, 25), (44, 1), (45, 25), (46, 1), (47, 25), (48, 1),
    (25, 25), (49, 50), (51, 1), (25, 25), (53, 25), (52, 54), (55, 1), (56, 25), (57, 1),
    (25, 25), (59, 25), (58, 60), (61, 1), (25, 25), (63, 25), (62, 64), (65, 1), (25, 25),
    (67, 25), (68, 68), (66, 69), (70, 1), (25, 25), (72, 25), (71, 73)]
    [heOne, heA, heB] 26 74 17 8 = true := by
  decide +kernel

private theorem he_order : orderOf ((8 : ℕ) : ZMod 17) = 8 :=
  (orderOf_eq_iff (by norm_num)).2 (by decide)

/-- **`He`: PN certificate `17:8`** (ATLAS program `HeG1-max1W1 (S₄(4):2)`): every faithful
irreducible complex representation of every perfect central extension of `He` has
dimension at least `8`. -/
theorem degreeBound_He : DegreeBound (CFSGIndex.sporadic .He).Group 8 := by
  have : Fact (Nat.Prime 17) := ⟨by norm_num⟩
  obtain ⟨g, h, hg, hk⟩ := exists_pn_of_matCheck
    CFSG.KD.OrdHe.consts he_seedA he_seedB
    he_valid.1 he_valid.2 (by norm_num) (by norm_num) he_orders.1 he_orders.2 he_check
  have hD := degreeBound_sporadic_of_pn .He (g := g) (h := h) (by norm_num) hg hk
  rwa [he_order] at hD

/-- **`He`**: `DegreeBound` with `R = 7` and `|Aut He| ≤ 60^6`. -/
theorem sporadicCF60_He : SporadicCF60 .He 7 :=
  sporadicCF60_of_ne_M (by decide) (degreeBound_He.mono (by norm_num)) (by decide +kernel)

/-- **The input (CF_{Q₆,60}) for `He`.** -/
theorem cfBound_He : CFBound (CFSGIndex.sporadic .He).Group :=
  sporadicCF60_He.cfBound

end ShortestVectorLIP.Degree
