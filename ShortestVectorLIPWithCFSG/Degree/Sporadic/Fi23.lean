import ShortestVectorLIPWithCFSG.Degree.Sporadic.Common
import ShortestVectorLIPWithCFSG.Degree.Sporadic.Packed
import Certificates.Kernel.Sporadic.Fi23Br.Rels
import Certificates.Kernel.Sporadic.Fi23Br.Checks

/-!
# The degree bound for `Fi₂₃` (M10 data plan §6, row `Fi₂₃`; work package D6)

`DegreeBound` for TauCeti's catalog group of `Fi₂₃` from a prime-normalizer certificate `17:16` in
AxiomMath/CFSG's native model `CFSG.Blueprint.NativeSporadic.Carrier .Fi23`
(`docs/notes/M10-data-plan.md`, §6; `docs/notes/M10-phase0b.md`, §5): an element `g` of order `17`
and `h` with `h * g * h⁻¹ = g ^ 12`, `12` of order `16` modulo `17`. The elements are the phase-0b
words `g = x1*x2^6`, `h = x2*x1*x2^-5*x1*x2*x1*x2^-4*x1*x2^2` in the outputs `x1`, `x2` of the ATLAS
v3 straight-line program `F23G1-max13W1` (maximal subgroup `S₄(4):4`), compiled to a register
program (`Groups/Degree/Sporadic/Register.lean`) and checked by the kernel on AxiomMath/CFSG's
packed `253 × 253` matrices over `ZMod 3` (`Degree/Sporadic/Packed.lean`, `exists_pn_of_matCheck`;
seeds and constants from `CertificateChecks.KernelSpor.Fi23Rels` and `CFSG.KD.BrFi23`). Since `17 ≥
5` is prime to every sporadic Schur multiplier, the bound holds for every cover
(`degreeBound_sporadic_of_pn`). Derivation scripts: `docs/notes/certificates/sporadic-pn-b/`.

## Main results

* `degreeBound_Fi23 : DegreeBound (CFSGIndex.sporadic .Fi23).Group 16`.
* `sporadicCF60_Fi23 : SporadicCF60 .Fi23 12` (`R₆₀ = 12`, plan §1.2) and `cfBound_Fi23`.
-/

namespace ShortestVectorLIP.Degree

open TauCeti CFSG.KC.Ord CFSG.KS.Ord CFSG.Blueprint.NativeSporadic

/-- The packed multiplication for the native `Fi₂₃` (AxiomMath/CFSG's constants). -/
private noncomputable abbrev fi23Mul : ℕ → ℕ → ℕ :=
  mulR 3 11 2783 253 8 CFSG.KD.BrFi23.L CFSG.KD.BrFi23.H CFSG.KD.BrFi23.CM CFSG.KD.BrFi23.RM

/-- The packed identity matrix for the native `Fi₂₃`. -/
private noncomputable abbrev fi23One : ℕ := CFSG.KD.BrFi23.ONE

/-- Validity of a packed `253 × 253` matrix over `ZMod 3`. -/
private noncomputable abbrev fi23Valid : ℕ → Bool :=
  validM 3 (253 * 2783) CFSG.KD.BrFi23.L CFSG.KD.BrFi23.H

/-- The packed seeds of the native `Fi₂₃` (AxiomMath/CFSG's registers). -/
private noncomputable abbrev fi23A : ℕ := CFSG.KD.BrFi23.RB 11

private noncomputable abbrev fi23B : ℕ := CFSG.KD.BrFi23.RB 12

private theorem fi23_seedA : decode 3 253 1 Fi23Seed1 = ordMat 3 253 11 2783 fi23A :=
  CertificateChecks.KernelSpor.Fi23Rels.mA_eq

private theorem fi23_seedB : decode 3 253 1 Fi23Seed2 = ordMat 3 253 11 2783 fi23B :=
  CertificateChecks.KernelSpor.Fi23Rels.mB_eq

private theorem fi23_valid : fi23Valid fi23A = true ∧ fi23Valid fi23B = true := by
  decide +kernel

private theorem fi23_orders :
    Nat.beq (regPow fi23Mul fi23One fi23A 2) fi23One = true ∧
      Nat.beq (regPow fi23Mul fi23One fi23B 3) fi23One = true := by
  decide +kernel

private theorem fi23_check : regPNCheck fi23Mul fi23One (fun X => !Nat.beq X fi23One)
    [(1, 2), (2, 1), (4, 4), (5, 4), (6, 6), (7, 7), (3, 3), (9, 9), (10, 10), (11, 11), (3, 8),
    (13, 12), (14, 8), (15, 4), (16, 16), (17, 16), (18, 18), (1, 19), (16, 1), (16, 16),
    (22, 22), (23, 23), (24, 16), (25, 25), (26, 16), (27, 27), (28, 28), (29, 27), (21, 30),
    (31, 1), (32, 16), (33, 1), (16, 16), (35, 35), (36, 36), (37, 16), (38, 38), (39, 16),
    (40, 40), (41, 41), (34, 42), (43, 1), (16, 16), (44, 45)]
    [fi23One, fi23A, fi23B] 20 46 17 12 = true := by
  decide +kernel

private theorem fi23_order : orderOf ((12 : ℕ) : ZMod 17) = 16 :=
  (orderOf_eq_iff (by norm_num)).2 (by decide)

/-- **`Fi₂₃`: PN certificate `17:16`** (ATLAS program `F23G1-max13W1`): every faithful
irreducible complex representation of every perfect central extension of `Fi₂₃` has dimension
at least `16`. -/
theorem degreeBound_Fi23 : DegreeBound (CFSGIndex.sporadic .Fi23).Group 16 := by
  have : Fact (Nat.Prime 17) := ⟨by norm_num⟩
  obtain ⟨g, h, hg, hk⟩ := exists_pn_of_matCheck
    CFSG.KD.BrFi23.consts fi23_seedA fi23_seedB
    fi23_valid.1 fi23_valid.2 (by norm_num) (by norm_num) fi23_orders.1 fi23_orders.2
    fi23_check
  have hD := degreeBound_sporadic_of_pn .Fi23 (g := g) (h := h) (by norm_num) hg hk
  rwa [fi23_order] at hD

/-- **The sporadic input of (CF_{Q₆,60}) for `Fi₂₃`**, with `R₆₀ = 12`: `DegreeBound` with
`R = 12` and `|Aut| ≤ 2 |Fi23| ≤ 60^11`. -/
theorem sporadicCF60_Fi23 : SporadicCF60 .Fi23 12 :=
  sporadicCF60_of_ne_M (by decide) (degreeBound_Fi23.mono (by norm_num)) (by decide +kernel)

/-- **`CFBound` for `Fi₂₃`.** -/
theorem cfBound_Fi23 : CFBound (CFSGIndex.sporadic .Fi23).Group :=
  sporadicCF60_Fi23.cfBound

end ShortestVectorLIP.Degree
