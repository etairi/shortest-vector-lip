import ShortestVectorLIPWithCFSG.Degree.Sporadic.Common
import ShortestVectorLIPWithCFSG.Degree.Sporadic.Packed
import CFSG.LocalAnalysis.ProperTwoGeneratedCore.J1ModelTransport
import CFSG.Sporadic.Bridge.J2Native
import Certificates.Kernel.Sporadic.J3.Rels
import CFSG.Certificates.Kernel.Orders.J3.Checks.K

/-!
# Degree bounds for the Janko groups J₁, J₂, J₃ (M10 data plan §6, work package D6)

`DegreeBound X e` (`Groups/Degree/Transport.lean`) for TauCeti's catalog groups
`X = (CFSGIndex.sporadic s).Group` from a prime-normalizer certificate in AxiomMath/CFSG's native
model `CFSG.Blueprint.NativeSporadic.Carrier s`, transported along the library's bridge
(`Degree/Sporadic/Common.lean`): an element `g` of prime order `q` and `h` with
`h * g * h⁻¹ = g ^ k`, `k` of order `e` modulo `q`. Since `q ≥ 5` is prime to every sporadic
Schur multiplier, the bound holds for every cover (`degreeBound_sporadic_of_pn`).

| group | `q : e` | `k` | ATLAS program for the normalizer | `R₆₀` |
|---|---|---|---|---|
| `J₁` | `11:10` | `2` | `J1G1-max5W1` (11:10) | 5 |
| `J₂` | `7:6` | `3` | `J2G1-max7W1` (L₃(2):2) | 5 |
| `J₃` | `19:9` | `17` | `J3G1-max2W1` (L₂(19)) | 6 |


The certificates are register programs (`Groups/Degree/Sporadic/Register.lean`): register `0` is
the identity, `1, 2` are the two seeds (the ATLAS standard generators of the native model
`(seedMonoid p d mode s₁ s₂)ˣ`), and each pair `(i, j)` appends the product of registers `i` and
`j`. They were compiled from the ATLAS v3 straight-line program for the named maximal subgroup
and the words of `docs/notes/M10-phase0b.md` §5 (inverses as powers), and checked in GAP and
independently (numpy) on the library's generator files before the kernel check. The kernel
multiplies AxiomMath/CFSG's packed matrices (`mulR`, `ordMat`, through `exists_pn_of_matCheck`,
`Degree/Sporadic/Packed.lean`); the seeds are identified with packed matrices by the library's
seed lemmas (`seed_sound`); for `J₁` and `J₂`, whose library seeds are explicit matrices
(`j1_first_decode_eq`, `J2.decode_seed₁`), the packing constants and the packed seeds are
given here and compared with those matrices entrywise by the kernel.

`R₆₀ = min {d : 2 |X| ≤ 60^(d−1)}` uses the library's bound `|Out X| ≤ 2`
(`tmSporadicOutInput_proved`); for `J₁` this is `5` (the data plan's `4` uses
`|Out J₁| = 1`).

## Main results

For each group `X` above: `degreeBound_X : DegreeBound (CFSGIndex.sporadic .X).Group e`,
`sporadicCF60_X : SporadicCF60 .X R₆₀`, and `cfBound_X`, the input (CF_{Q₆,60}) for the
quasisimple groups with central quotient `X`.
-/

namespace ShortestVectorLIP.Degree

open TauCeti CFSG.KC.Ord CFSG.KS.Ord CFSG.Blueprint.NativeSporadic

/-! ## `J₁` -/

private noncomputable def j1L : ℕ := rep1 11 49
private noncomputable def j1H : ℕ := Nat.shiftLeft j1L 10
private noncomputable def j1CM : ℕ := (2 ^ 11 - 1) * rep1 77 7
private noncomputable def j1RM : ℕ := 2 ^ 77 - 1
private noncomputable def j1ONE : ℕ := rep1 88 7
private noncomputable def j1LV : ℕ := rep1 11 7
private noncomputable def j1HV : ℕ := Nat.shiftLeft j1LV 10

private theorem j1_consts :
    constsOK 11 11 77 7 6 j1L j1H j1CM j1RM j1ONE j1LV j1HV = true := by
  decide +kernel

/-- The packed multiplication for the native `J₁`. -/
private noncomputable abbrev j1Mul : ℕ → ℕ → ℕ :=
  mulR 11 11 77 7 6 j1L j1H j1CM j1RM

/-- The packed identity matrix for the native `J₁`. -/
private noncomputable abbrev j1One : ℕ := j1ONE

/-- Validity of a packed `7 × 7` matrix over `ZMod 11`. -/
private noncomputable abbrev j1Valid : ℕ → Bool :=
  validM 11 (7 * 77) j1L j1H

/-- The first seed of the native `J₁`, packed. -/
private noncomputable def j1A : ℕ :=
  List.foldl (fun acc x => acc * 10 ^ 64 + x) 0
    [12873590583733882900852742809,
    4074811384780878283421586753774296601878479652007451621791641308,
    1529237105356695667800950070647902792607447165450802951677294592]

/-- The second seed of the native `J₁`, packed. -/
private noncomputable def j1B : ℕ :=
  List.foldl (fun acc x => acc * 10 ^ 64 + x) 0
    [79099649896655155032766876477003,
    6696059521674209975841153249916012604899671352490758558041949969,
    5364024888567069111906610593377234331880002493248113633545697285]

private theorem j1_seedA : decode 11 7 3 J1Seed1 = ordMat 11 7 11 77 j1A := by
  rw [CFSG.ProperTwoGeneratedCore.j1_first_decode_eq]
  decide +kernel

private theorem j1_seedB : decode 11 7 3 J1Seed2 = ordMat 11 7 11 77 j1B := by
  rw [CFSG.ProperTwoGeneratedCore.j1_second_decode_eq]
  decide +kernel

private theorem j1_valid : j1Valid j1A = true ∧ j1Valid j1B = true := by
  decide +kernel

private theorem j1_orders :
    Nat.beq (regPow j1Mul j1One j1A 2) j1One = true ∧
      Nat.beq (regPow j1Mul j1One j1B 3) j1One = true := by
  decide +kernel

private theorem j1_check : regPNCheck j1Mul j1One (fun X => !Nat.beq X j1One)
    [(1, 2), (3, 2), (3, 4), (3, 5), (6, 5), (7, 7), (7, 8), (4, 4), (10, 10), (11, 10), (12, 12),
    (13, 9), (14, 10), (3, 3), (16, 16), (17, 16), (18, 18), (19, 1), (20, 16), (21, 15),
    (22, 21), (15, 15), (24, 24), (23, 25), (21, 15)]
    [j1One, j1A, j1B] 26 27 11 2 = true := by
  decide +kernel

private theorem j1_order : orderOf ((2 : ℕ) : ZMod 11) = 10 :=
  (orderOf_eq_iff (by norm_num)).2 (by decide)

/-- **`J₁`: PN certificate `11:10`** (ATLAS program `J1G1-max5W1 (11:10)`): every faithful
irreducible complex representation of every perfect central extension of `J₁` has
dimension at least `10`. -/
theorem degreeBound_J1 : DegreeBound (CFSGIndex.sporadic .J1).Group 10 := by
  have : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  obtain ⟨g, h, hg, hk⟩ := exists_pn_of_matCheck
    j1_consts j1_seedA j1_seedB
    j1_valid.1 j1_valid.2 (by norm_num) (by norm_num) j1_orders.1 j1_orders.2 j1_check
  have hD := degreeBound_sporadic_of_pn .J1 (g := g) (h := h) (by norm_num) hg hk
  rwa [j1_order] at hD

/-- **`J₁`**: `DegreeBound` with `R = 5` and `|Aut J₁| ≤ 60^4`. -/
theorem sporadicCF60_J1 : SporadicCF60 .J1 5 :=
  sporadicCF60_of_ne_M (by decide) (degreeBound_J1.mono (by norm_num)) (by decide +kernel)

/-- **The input (CF_{Q₆,60}) for `J₁`.** -/
theorem cfBound_J1 : CFBound (CFSGIndex.sporadic .J1).Group :=
  sporadicCF60_J1.cfBound

/-! ## `J₂` -/

private noncomputable def j2L : ℕ := rep1 9 196
private noncomputable def j2H : ℕ := Nat.shiftLeft j2L 8
private noncomputable def j2CM : ℕ := (2 ^ 9 - 1) * rep1 126 14
private noncomputable def j2RM : ℕ := 2 ^ 126 - 1
private noncomputable def j2ONE : ℕ := rep1 135 14
private noncomputable def j2LV : ℕ := rep1 9 14
private noncomputable def j2HV : ℕ := Nat.shiftLeft j2LV 8

private theorem j2_consts :
    constsOK 5 9 126 14 5 j2L j2H j2CM j2RM j2ONE j2LV j2HV = true := by
  decide +kernel

/-- The packed multiplication for the native `J₂`. -/
private noncomputable abbrev j2Mul : ℕ → ℕ → ℕ :=
  mulR 5 9 126 14 5 j2L j2H j2CM j2RM

/-- The packed identity matrix for the native `J₂`. -/
private noncomputable abbrev j2One : ℕ := j2ONE

/-- Validity of a packed `14 × 14` matrix over `ZMod 5`. -/
private noncomputable abbrev j2Valid : ℕ → Bool :=
  validM 5 (14 * 126) j2L j2H

/-- The first seed of the native `J₂`, packed. -/
private noncomputable def j2A : ℕ :=
  List.foldl (fun acc x => acc * 10 ^ 64 + x) 0
    [20307152035009371,
    17661192560486343497217235241242372294590218578496701586578841,
    4977007661483825504796151976551210333112905922160627251660322858,
    565801375387569990571111778263371563391958515544984957580109728,
    8769647181360106254678807373518273855373927185955966291887220256,
    6442738310354167053655251946937916469961872403749451031738744745,
    4822529650698569860436399362927061550293823964482678923339626004,
    8342950923181824218254280489593728597020903473653628618862815772,
    581326901375542134296138181833337642501616861099879241913205248]

/-- The second seed of the native `J₂`, packed. -/
private noncomputable def j2B : ℕ :=
  List.foldl (fun acc x => acc * 10 ^ 64 + x) 0
    [77464454747,
    3924905988736583134684856960795577097244849416671381392141741519,
    9336307589309418046907371949770306124443034032667731370437669406,
    5315268413904054388578440265366817109086466856971219237936979436,
    2182905394870147373940345812564842814561895381496014837638624675,
    237201203988071173974405936237218727315826329430227006053103388,
    6866921797151787949555112917911325158039242420852289020520538320,
    8817548890081597305223252975352185195670731587598323900446171507,
    2650484093360471918206448844436742541795150831727071289980223488]

private theorem j2_seedA : decode 5 14 1 J2Seed1 = ordMat 5 14 9 126 j2A := by
  rw [CFSG.Sporadic.Bridge.J2.decode_seed₁]
  decide +kernel

private theorem j2_seedB : decode 5 14 1 J2Seed2 = ordMat 5 14 9 126 j2B := by
  rw [CFSG.Sporadic.Bridge.J2.decode_seed₂]
  decide +kernel

private theorem j2_valid : j2Valid j2A = true ∧ j2Valid j2B = true := by
  decide +kernel

private theorem j2_orders :
    Nat.beq (regPow j2Mul j2One j2A 2) j2One = true ∧
      Nat.beq (regPow j2Mul j2One j2B 3) j2One = true := by
  decide +kernel

private theorem j2_check : regPNCheck j2Mul j2One (fun X => !Nat.beq X j2One)
    [(1, 2), (3, 2), (3, 4), (3, 5), (6, 6), (7, 6), (3, 3), (9, 3), (10, 10), (11, 8), (12, 3),
    (1, 13), (14, 1), (15, 13), (16, 1), (13, 13), (18, 13), (17, 19), (20, 1), (13, 13),
    (22, 13), (21, 23), (13, 13), (25, 1), (26, 13)]
    [j2One, j2A, j2B] 24 27 7 3 = true := by
  decide +kernel

private theorem j2_order : orderOf ((3 : ℕ) : ZMod 7) = 6 :=
  (orderOf_eq_iff (by norm_num)).2 (by decide)

/-- **`J₂`: PN certificate `7:6`** (ATLAS program `J2G1-max7W1 (L₃(2):2)`): every faithful
irreducible complex representation of every perfect central extension of `J₂` has
dimension at least `6`. -/
theorem degreeBound_J2 : DegreeBound (CFSGIndex.sporadic .J2).Group 6 := by
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  obtain ⟨g, h, hg, hk⟩ := exists_pn_of_matCheck
    j2_consts j2_seedA j2_seedB
    j2_valid.1 j2_valid.2 (by norm_num) (by norm_num) j2_orders.1 j2_orders.2 j2_check
  have hD := degreeBound_sporadic_of_pn .J2 (g := g) (h := h) (by norm_num) hg hk
  rwa [j2_order] at hD

/-- **`J₂`**: `DegreeBound` with `R = 5` and `|Aut J₂| ≤ 60^4`. -/
theorem sporadicCF60_J2 : SporadicCF60 .J2 5 :=
  sporadicCF60_of_ne_M (by decide) (degreeBound_J2.mono (by norm_num)) (by decide +kernel)

/-- **The input (CF_{Q₆,60}) for `J₂`.** -/
theorem cfBound_J2 : CFBound (CFSGIndex.sporadic .J2).Group :=
  sporadicCF60_J2.cfBound

/-! ## `J₃` -/

/-- The packed multiplication for the native `J₃` (AxiomMath/CFSG's constants). -/
private noncomputable abbrev j3Mul : ℕ → ℕ → ℕ :=
  mulR 2 8 640 80 6 CFSG.KD.OrdJ3.L CFSG.KD.OrdJ3.H CFSG.KD.OrdJ3.CM CFSG.KD.OrdJ3.RM

/-- The packed identity matrix for the native `J₃`. -/
private noncomputable abbrev j3One : ℕ := CFSG.KD.OrdJ3.ONE

/-- Validity of a packed `80 × 80` matrix over `ZMod 2`. -/
private noncomputable abbrev j3Valid : ℕ → Bool :=
  validM 2 (80 * 640) CFSG.KD.OrdJ3.L CFSG.KD.OrdJ3.H

/-- The packed seeds of the native `J₃` (AxiomMath/CFSG's registers). -/
private noncomputable abbrev j3A : ℕ := CFSG.KD.OrdJ3.RH 1

private noncomputable abbrev j3B : ℕ := CFSG.KD.OrdJ3.RH 2

private theorem j3_seedA : decode 2 80 1 J3Seed1 = ordMat 2 80 8 640 j3A :=
  CertificateChecks.KernelSpor.J3Rels.mA_eq

private theorem j3_seedB : decode 2 80 1 J3Seed2 = ordMat 2 80 8 640 j3B :=
  CertificateChecks.KernelSpor.J3Rels.mB_eq

private theorem j3_valid : j3Valid j3A = true ∧ j3Valid j3B = true := by
  decide +kernel

private theorem j3_orders :
    Nat.beq (regPow j3Mul j3One j3A 2) j3One = true ∧
      Nat.beq (regPow j3Mul j3One j3B 3) j3One = true := by
  decide +kernel

private theorem j3_check : regPNCheck j3Mul j3One (fun X => !Nat.beq X j3One)
    [(1, 2), (3, 2), (3, 4), (5, 5), (5, 6), (4, 4), (8, 8), (9, 9), (10, 10), (11, 11), (12, 9),
    (13, 13), (14, 7), (15, 9), (3, 3), (17, 17), (18, 18), (19, 3), (20, 20), (21, 1), (22, 3),
    (23, 16), (24, 23), (25, 16), (26, 23), (16, 16), (27, 28), (16, 16), (23, 30), (31, 23),
    (32, 16), (33, 23), (34, 16), (35, 23), (36, 16), (37, 23)]
    [j3One, j3A, j3B] 29 38 19 17 = true := by
  decide +kernel

private theorem j3_order : orderOf ((17 : ℕ) : ZMod 19) = 9 :=
  (orderOf_eq_iff (by norm_num)).2 (by decide)

/-- **`J₃`: PN certificate `19:9`** (ATLAS program `J3G1-max2W1 (L₂(19))`): every faithful
irreducible complex representation of every perfect central extension of `J₃` has
dimension at least `9`. -/
theorem degreeBound_J3 : DegreeBound (CFSGIndex.sporadic .J3).Group 9 := by
  have : Fact (Nat.Prime 19) := ⟨by norm_num⟩
  obtain ⟨g, h, hg, hk⟩ := exists_pn_of_matCheck
    CFSG.KD.OrdJ3.consts j3_seedA j3_seedB
    j3_valid.1 j3_valid.2 (by norm_num) (by norm_num) j3_orders.1 j3_orders.2 j3_check
  have hD := degreeBound_sporadic_of_pn .J3 (g := g) (h := h) (by norm_num) hg hk
  rwa [j3_order] at hD

/-- **`J₃`**: `DegreeBound` with `R = 6` and `|Aut J₃| ≤ 60^5`. -/
theorem sporadicCF60_J3 : SporadicCF60 .J3 6 :=
  sporadicCF60_of_ne_M (by decide) (degreeBound_J3.mono (by norm_num)) (by decide +kernel)

/-- **The input (CF_{Q₆,60}) for `J₃`.** -/
theorem cfBound_J3 : CFBound (CFSGIndex.sporadic .J3).Group :=
  sporadicCF60_J3.cfBound

end ShortestVectorLIP.Degree
