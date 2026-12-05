import ShortestVectorLIPWithCFSG.Degree.Sporadic.Common
import ShortestVectorLIPWithCFSG.Degree.Sporadic.Packed
import Certificates.Kernel.Sporadic.LyBr.Rels
import Certificates.Kernel.Sporadic.LyBr.Checks

/-!
# The degree bound for `Ly` (M10 data plan §6, row `Ly`; work package D6)

`DegreeBound` for TauCeti's catalog group of `Ly` from a prime-normalizer certificate `67:22` in
AxiomMath/CFSG's native model `CFSG.Blueprint.NativeSporadic.Carrier .Ly`
(`docs/notes/M10-data-plan.md`, §6; `docs/notes/M10-phase0b.md`, §5): an element `g` of order `67`
and `h` with `h * g * h⁻¹ = g ^ 27`, `27` of order `22` modulo `67`. The elements are the phase-0b
words `g = x1*x2*x1*x2^-1`, `h = x1*x2` in the outputs `x1`, `x2` of the ATLAS v3 straight-line
program `LyG1-max8W1` (maximal subgroup `67:22`), compiled to a register program
(`Groups/Degree/Sporadic/Register.lean`) and checked by the kernel on AxiomMath/CFSG's packed `111 ×
111` matrices over `ZMod 5` (`Degree/Sporadic/Packed.lean`, `exists_pn_of_matCheck`; seeds and
constants from `CertificateChecks.KernelSpor.LyRels` and `CFSG.KD.BrLy`). Since `67 ≥ 5` is prime to
every sporadic Schur multiplier, the bound holds for every cover (`degreeBound_sporadic_of_pn`).
Derivation scripts: `docs/notes/certificates/sporadic-pn-b/`.

## Main results

* `degreeBound_Ly : DegreeBound (CFSGIndex.sporadic .Ly).Group 22`.
* `sporadicCF60_Ly : SporadicCF60 .Ly 11` (`R₆₀ = 11`, plan §1.2) and `cfBound_Ly`.
-/

namespace ShortestVectorLIP.Degree

open TauCeti CFSG.KC.Ord CFSG.KS.Ord CFSG.Blueprint.NativeSporadic

/-- The packed multiplication for the native `Ly` (AxiomMath/CFSG's constants). -/
private noncomputable abbrev lyMul : ℕ → ℕ → ℕ :=
  mulR 5 12 1332 111 8 CFSG.KD.BrLy.L CFSG.KD.BrLy.H CFSG.KD.BrLy.CM CFSG.KD.BrLy.RM

/-- The packed identity matrix for the native `Ly`. -/
private noncomputable abbrev lyOne : ℕ := CFSG.KD.BrLy.ONE

/-- Validity of a packed `111 × 111` matrix over `ZMod 5`. -/
private noncomputable abbrev lyValid : ℕ → Bool :=
  validM 5 (111 * 1332) CFSG.KD.BrLy.L CFSG.KD.BrLy.H

/-- The packed seeds of the native `Ly` (AxiomMath/CFSG's registers). -/
private noncomputable abbrev lyA : ℕ := CFSG.KD.BrLy.RH 314

private noncomputable abbrev lyB : ℕ := CFSG.KD.BrLy.RH 3890

private theorem ly_seedA : decode 5 111 1 LySeed1 = ordMat 5 111 12 1332 lyA :=
  CertificateChecks.KernelSpor.LyRels.mA_eq

private theorem ly_seedB : decode 5 111 1 LySeed2 = ordMat 5 111 12 1332 lyB :=
  CertificateChecks.KernelSpor.LyRels.mB_eq

private theorem ly_valid : lyValid lyA = true ∧ lyValid lyB = true := by
  decide +kernel

private theorem ly_orders :
    Nat.beq (regPow lyMul lyOne lyA 2) lyOne = true ∧
      Nat.beq (regPow lyMul lyOne lyB 5) lyOne = true := by
  decide +kernel

private theorem ly_check : regPNCheck lyMul lyOne (fun X => !Nat.beq X lyOne)
    [(1, 2), (3, 2), (3, 4), (3, 5), (4, 2), (5, 7), (8, 7), (6, 6), (10, 10), (11, 11), (12, 12),
    (13, 6), (4, 4), (15, 15), (16, 4), (17, 17), (18, 18), (19, 4), (14, 20), (21, 21),
    (22, 22), (23, 21), (24, 24), (25, 25), (26, 26), (27, 21), (28, 1), (29, 21), (4, 4),
    (31, 31), (32, 32), (33, 33), (6, 6), (35, 6), (36, 36), (37, 6), (38, 38), (39, 6),
    (40, 40), (34, 41), (42, 42), (43, 43), (44, 9), (45, 42), (30, 46), (47, 30), (46, 46),
    (49, 49), (50, 46), (51, 51), (48, 52), (30, 46)]
    [lyOne, lyA, lyB] 53 54 67 27 = true := by
  decide +kernel

private theorem ly_order : orderOf ((27 : ℕ) : ZMod 67) = 22 :=
  (orderOf_eq_iff (by norm_num)).2 (by decide)

/-- **`Ly`: PN certificate `67:22`** (ATLAS program `LyG1-max8W1`): every faithful
irreducible complex representation of every perfect central extension of `Ly` has dimension
at least `22`. -/
theorem degreeBound_Ly : DegreeBound (CFSGIndex.sporadic .Ly).Group 22 := by
  have : Fact (Nat.Prime 67) := ⟨by norm_num⟩
  obtain ⟨g, h, hg, hk⟩ := exists_pn_of_matCheck
    CFSG.KD.BrLy.consts ly_seedA ly_seedB
    ly_valid.1 ly_valid.2 (by norm_num) (by norm_num) ly_orders.1 ly_orders.2
    ly_check
  have hD := degreeBound_sporadic_of_pn .Ly (g := g) (h := h) (by norm_num) hg hk
  rwa [ly_order] at hD

/-- **The sporadic input of (CF_{Q₆,60}) for `Ly`**, with `R₆₀ = 11`: `DegreeBound` with
`R = 11` and `|Aut| ≤ 2 |Ly| ≤ 60^10`. -/
theorem sporadicCF60_Ly : SporadicCF60 .Ly 11 :=
  sporadicCF60_of_ne_M (by decide) (degreeBound_Ly.mono (by norm_num)) (by decide +kernel)

/-- **`CFBound` for `Ly`.** -/
theorem cfBound_Ly : CFBound (CFSGIndex.sporadic .Ly).Group :=
  sporadicCF60_Ly.cfBound

end ShortestVectorLIP.Degree
