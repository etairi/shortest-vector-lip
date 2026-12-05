import ShortestVectorLIPWithCFSG.Degree.Sporadic.Common
import ShortestVectorLIPWithCFSG.Degree.Sporadic.Packed
import Certificates.Kernel.VecCert.RuBound
import CFSG.Certificates.Kernel.Orders.Ru.Checks.K

/-!
# Degree bounds for the Rudvalis group Ru (M10 data plan §6, work package D6)

`DegreeBound X e` (`Groups/Degree/Transport.lean`) for TauCeti's catalog groups
`X = (CFSGIndex.sporadic s).Group` from a prime-normalizer certificate in AxiomMath/CFSG's native
model `CFSG.Blueprint.NativeSporadic.Carrier s`, transported along the library's bridge
(`Degree/Sporadic/Common.lean`): an element `g` of prime order `q` and `h` with
`h * g * h⁻¹ = g ^ k`, `k` of order `e` modulo `q`. Since `q ≥ 5` is prime to every sporadic
Schur multiplier, the bound holds for every cover (`degreeBound_sporadic_of_pn`).

| group | `q : e` | `k` | ATLAS program for the normalizer | `R₆₀` |
|---|---|---|---|---|
| `Ru` | `29:14` | `13` | `RuG1-max9W1` (L₂(29)) | 8 |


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

/-! ## `Ru` -/

/-- The packed multiplication for the native `Ru` (AxiomMath/CFSG's constants). -/
private noncomputable abbrev ruMul : ℕ → ℕ → ℕ :=
  mulR 2 6 168 28 4 CFSG.KD.OrdRu.L CFSG.KD.OrdRu.H CFSG.KD.OrdRu.CM CFSG.KD.OrdRu.RM

/-- The packed identity matrix for the native `Ru`. -/
private noncomputable abbrev ruOne : ℕ := CFSG.KD.OrdRu.ONE

/-- Validity of a packed `28 × 28` matrix over `ZMod 2`. -/
private noncomputable abbrev ruValid : ℕ → Bool :=
  validM 2 (28 * 168) CFSG.KD.OrdRu.L CFSG.KD.OrdRu.H

/-- The packed seeds of the native `Ru` (AxiomMath/CFSG's registers). -/
private noncomputable abbrev ruA : ℕ := CFSG.KD.OrdRu.RW 1

private noncomputable abbrev ruB : ℕ := CFSG.KD.OrdRu.RW 2

private theorem ru_seedA : decode 2 28 1 RuSeed1 = ordMat 2 28 6 168 ruA :=
  CertificateChecks.KernelVec.RuBound.mA_eq

private theorem ru_seedB : decode 2 28 1 RuSeed2 = ordMat 2 28 6 168 ruB :=
  CertificateChecks.KernelVec.RuBound.mB_eq

private theorem ru_valid : ruValid ruA = true ∧ ruValid ruB = true := by
  decide +kernel

private theorem ru_orders :
    Nat.beq (regPow ruMul ruOne ruA 2) ruOne = true ∧
      Nat.beq (regPow ruMul ruOne ruB 4) ruOne = true := by
  decide +kernel

private theorem ru_check : regPNCheck ruMul ruOne (fun X => !Nat.beq X ruOne)
    [(1, 2), (3, 2), (3, 4), (3, 5), (6, 5), (7, 7), (8, 8), (9, 7), (5, 5), (11, 11), (12, 12),
    (13, 13), (14, 14), (15, 14), (16, 16), (17, 14), (18, 18), (19, 19), (20, 1), (21, 14),
    (3, 3), (23, 3), (24, 24), (25, 24), (26, 26), (27, 27), (28, 10), (29, 24), (22, 30),
    (31, 22), (32, 30), (33, 22), (34, 30), (35, 22), (36, 30), (37, 22), (30, 30), (38, 39),
    (40, 22), (41, 30), (42, 22), (30, 30), (43, 44), (45, 22), (30, 30), (46, 47), (48, 22),
    (30, 30), (49, 50), (30, 22), (52, 30)]
    [ruOne, ruA, ruB] 51 53 29 13 = true := by
  decide +kernel

private theorem ru_order : orderOf ((13 : ℕ) : ZMod 29) = 14 :=
  (orderOf_eq_iff (by norm_num)).2 (by decide)

/-- **`Ru`: PN certificate `29:14`** (ATLAS program `RuG1-max9W1 (L₂(29))`): every faithful
irreducible complex representation of every perfect central extension of `Ru` has
dimension at least `14`. -/
theorem degreeBound_Ru : DegreeBound (CFSGIndex.sporadic .Ru).Group 14 := by
  have : Fact (Nat.Prime 29) := ⟨by norm_num⟩
  obtain ⟨g, h, hg, hk⟩ := exists_pn_of_matCheck
    CFSG.KD.OrdRu.consts ru_seedA ru_seedB
    ru_valid.1 ru_valid.2 (by norm_num) (by norm_num) ru_orders.1 ru_orders.2 ru_check
  have hD := degreeBound_sporadic_of_pn .Ru (g := g) (h := h) (by norm_num) hg hk
  rwa [ru_order] at hD

/-- **`Ru`**: `DegreeBound` with `R = 8` and `|Aut Ru| ≤ 60^7`. -/
theorem sporadicCF60_Ru : SporadicCF60 .Ru 8 :=
  sporadicCF60_of_ne_M (by decide) (degreeBound_Ru.mono (by norm_num)) (by decide +kernel)

/-- **The input (CF_{Q₆,60}) for `Ru`.** -/
theorem cfBound_Ru : CFBound (CFSGIndex.sporadic .Ru).Group :=
  sporadicCF60_Ru.cfBound

end ShortestVectorLIP.Degree
