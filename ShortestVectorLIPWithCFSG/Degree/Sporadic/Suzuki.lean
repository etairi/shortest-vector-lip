import ShortestVectorLIPWithCFSG.Degree.Sporadic.Common
import ShortestVectorLIPWithCFSG.Degree.Sporadic.Packed
import Certificates.Kernel.Sporadic.SuzBridge.Checks

/-!
# Degree bounds for the Suzuki sporadic group Suz (M10 data plan §6, work package D6)

`DegreeBound X e` (`Groups/Degree/Transport.lean`) for TauCeti's catalog groups
`X = (CFSGIndex.sporadic s).Group` from a prime-normalizer certificate in AxiomMath/CFSG's native
model `CFSG.Blueprint.NativeSporadic.Carrier s`, transported along the library's bridge
(`Degree/Sporadic/Common.lean`): an element `g` of prime order `q` and `h` with
`h * g * h⁻¹ = g ^ k`, `k` of order `e` modulo `q`. Since `q ≥ 5` is prime to every sporadic
Schur multiplier, the bound holds for every cover (`degreeBound_sporadic_of_pn`).

| group | `q : e` | `k` | ATLAS program for the normalizer | `R₆₀` |
|---|---|---|---|---|
| `Suz` | `11:10` | `2` | `SuzG1-max10W1` (M₁₂:2) | 8 |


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

/-! ## `Suz` -/

/-- The packed multiplication for the native `Suz` (AxiomMath/CFSG's constants). -/
private noncomputable abbrev suzMul : ℕ → ℕ → ℕ :=
  mulR 3 10 640 64 7 CFSG.KD.SuzB.L CFSG.KD.SuzB.H CFSG.KD.SuzB.CM CFSG.KD.SuzB.RM

/-- The packed identity matrix for the native `Suz`. -/
private noncomputable abbrev suzOne : ℕ := CFSG.KD.SuzB.ONE

/-- Validity of a packed `64 × 64` matrix over `ZMod 3`. -/
private noncomputable abbrev suzValid : ℕ → Bool :=
  validM 3 (64 * 640) CFSG.KD.SuzB.L CFSG.KD.SuzB.H

/-- The packed seeds of the native `Suz` (AxiomMath/CFSG's registers). -/
private noncomputable abbrev suzA : ℕ := CFSG.KD.SuzB.RB 1

private noncomputable abbrev suzB : ℕ := CFSG.KD.SuzB.RB 2

private theorem suz_seedA : decode 3 64 1 SuzSeed1 = ordMat 3 64 10 640 suzA :=
  CertificateChecks.KernelSpor.SuzBridge.seedA

private theorem suz_seedB : decode 3 64 1 SuzSeed2 = ordMat 3 64 10 640 suzB :=
  CertificateChecks.KernelSpor.SuzBridge.seedB

private theorem suz_valid : suzValid suzA = true ∧ suzValid suzB = true := by
  decide +kernel

private theorem suz_orders :
    Nat.beq (regPow suzMul suzOne suzA 2) suzOne = true ∧
      Nat.beq (regPow suzMul suzOne suzB 3) suzOne = true := by
  decide +kernel

private theorem suz_check : regPNCheck suzMul suzOne (fun X => !Nat.beq X suzOne)
    [(1, 2), (3, 2), (4, 4), (5, 4), (6, 6), (7, 7), (8, 7), (9, 9), (10, 10), (11, 2), (12, 7),
    (3, 3), (14, 14), (15, 14), (16, 16), (17, 17), (18, 1), (19, 14), (20, 13), (21, 20),
    (13, 13), (22, 23), (13, 13), (20, 25), (26, 20), (13, 13), (27, 28), (29, 20), (30, 13),
    (31, 20), (32, 13), (33, 20), (34, 13), (35, 20), (36, 13), (37, 20), (38, 13), (39, 20),
    (13, 13), (40, 41), (42, 20), (43, 13), (44, 20), (45, 13), (46, 20), (13, 13), (47, 48),
    (49, 20), (13, 13), (50, 51), (52, 20), (13, 13), (53, 54), (55, 20), (56, 13), (57, 20),
    (13, 13), (58, 59), (60, 20), (13, 13), (61, 62), (63, 20), (64, 13), (65, 20), (13, 13),
    (66, 67), (68, 20), (69, 13)]
    [suzOne, suzA, suzB] 24 70 11 2 = true := by
  decide +kernel

private theorem suz_order : orderOf ((2 : ℕ) : ZMod 11) = 10 :=
  (orderOf_eq_iff (by norm_num)).2 (by decide)

/-- **`Suz`: PN certificate `11:10`** (ATLAS program `SuzG1-max10W1 (M₁₂:2)`): every faithful
irreducible complex representation of every perfect central extension of `Suz` has
dimension at least `10`. -/
theorem degreeBound_Suz : DegreeBound (CFSGIndex.sporadic .Suz).Group 10 := by
  have : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  obtain ⟨g, h, hg, hk⟩ := exists_pn_of_matCheck
    CertificateChecks.KernelSpor.SuzBridge.consts suz_seedA suz_seedB
    suz_valid.1 suz_valid.2 (by norm_num) (by norm_num) suz_orders.1 suz_orders.2 suz_check
  have hD := degreeBound_sporadic_of_pn .Suz (g := g) (h := h) (by norm_num) hg hk
  rwa [suz_order] at hD

/-- **`Suz`**: `DegreeBound` with `R = 8` and `|Aut Suz| ≤ 60^7`. -/
theorem sporadicCF60_Suz : SporadicCF60 .Suz 8 :=
  sporadicCF60_of_ne_M (by decide) (degreeBound_Suz.mono (by norm_num)) (by decide +kernel)

/-- **The input (CF_{Q₆,60}) for `Suz`.** -/
theorem cfBound_Suz : CFBound (CFSGIndex.sporadic .Suz).Group :=
  sporadicCF60_Suz.cfBound

end ShortestVectorLIP.Degree
