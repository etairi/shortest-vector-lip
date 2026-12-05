import ShortestVectorLIPWithCFSG.Degree.Sporadic.Common
import ShortestVectorLIPWithCFSG.Degree.Sporadic.Packed
import ShortestVectorLIP.Groups.Degree.Sporadic.SemiregularCover
import Certificates.Kernel.Sporadic.Fi22.Rels

/-!
# The degree bound for `Fi₂₂` (M10 data plan §6, row `Fi₂₂`; work package D6)

`DegreeBound` for TauCeti's catalog group of the Fischer group `Fi₂₂` from a semiregular
certificate `5²:12` (plan §6, "SR"; `docs/notes/M10-phase0b.md`, Table A and §5): no
prime-normalizer certificate suffices (`e ≤ 6` for every prime of `Fi₂₂`, while `R₆₀(Fi₂₂) = 9`).

* In AxiomMath/CFSG's native model `Carrier .Fi22 = (seedMonoid 3 77 1 Fi22Seed1 Fi22Seed2)ˣ`
  there are commuting `u₁, u₂` of order `5` generating `5²` (`u₁ ^ a * u₂ ^ b ≠ 1` for
  `a, b < 5` not both `0`) and `x` with `x u₁ x⁻¹ = u₁ u₂²`, `x u₂ x⁻¹ = u₁ u₂`; the matrix
  `!![1, 1; 2, 1]` over `ZMod 5` has no power `A ^ j`, `0 < j < 12`, with a nonzero fixed vector
  (`fi22_semiregular`), so `x` acts semiregularly of order `12` on `5²`.
* The elements are words in the outputs `x1`, `x2` of the ATLAS v3 straight-line program
  `F22G1-max9W1` (maximal subgroup `²F₄(2)′`), found with GAP (Sylow `5`-normalizer `5²:4A₄` of the
  Tits group), compiled to a register program (`Groups/Degree/Sporadic/Register.lean`) and
  checked by the kernel on AxiomMath/CFSG's packed `77 × 77` matrices over `ZMod 3`
  (`regSRCheck`, `exists_sr_of_matCheck`; seeds and constants from
  `CertificateChecks.KernelSpor.Fi22Rels` and `CFSG.KD.OrdFi22`).
* The Schur multiplier of `Fi₂₂` has order `6`, prime to `5`, so the `5`-elements lift to every
  cover and the semiregular bound (`degreeBound_of_semiregular_pair`, toolkits T0 + T5) gives `12`.

Derivation scripts: `docs/notes/certificates/sporadic-pn-b/`.

## Main results

* `exists_sr_of_matCheck`: the packed-matrix form of `regSRCheck_sound` for the native models.
* `degreeBound_Fi22 : DegreeBound (CFSGIndex.sporadic .Fi22).Group 12`.
* `sporadicCF60_Fi22 : SporadicCF60 .Fi22 9` (`R₆₀(Fi₂₂) = 9`, plan §1.2) and `cfBound_Fi22`.
-/

namespace ShortestVectorLIP.Degree

open TauCeti CFSG.KC.Ord CFSG.KS.Ord CFSG.Blueprint.NativeSporadic
open scoped Matrix

/-- **A semiregular-pair certificate in a native matrix model from a register program**: if `A`,
`B` are valid packed encodings of the two seeds of `seedMonoid p d mode s₁ s₂` with the orders
`oa`, `ob`, and `regSRCheck` succeeds on the registers `[1, A, B]`, then the units of the seed
monoid contain `u₁, u₂, x` with the relations of `regSRCheck_sound`. -/
theorem exists_sr_of_matCheck {p d w S T L H CM RM ONE LV HV mode : ℕ}
    (hc : constsOK p w S d T L H CM RM ONE LV HV = true)
    {s₁ s₂ : String} {A B : ℕ} (hA : decode p d mode s₁ = ordMat p d w S A)
    (hB : decode p d mode s₂ = ordMat p d w S B) (hvA : validM p (d * S) L H A = true)
    (hvB : validM p (d * S) L H B = true) {oa ob : ℕ} (hoa : oa ≠ 0) (hob : ob ≠ 0)
    (hpa : Nat.beq (regPow (mulR p w S d T L H CM RM) ONE A oa) ONE = true)
    (hpb : Nat.beq (regPow (mulR p w S d T L H CM RM) ONE B ob) ONE = true)
    {prog : List (ℕ × ℕ)} {i₁ i₂ ih r α β γ δ : ℕ}
    (h : regSRCheck (mulR p w S d T L H CM RM) ONE (fun X => !Nat.beq X ONE) prog [ONE, A, B]
      i₁ i₂ ih r α β γ δ = true) :
    ∃ u₁ u₂ x : (seedMonoid p d mode s₁ s₂)ˣ, u₁ ^ r = 1 ∧ u₂ ^ r = 1 ∧ u₁ * u₂ = u₂ * u₁ ∧
      x * u₁ = u₁ ^ α * u₂ ^ β * x ∧ x * u₂ = u₁ ^ γ * u₂ ^ δ * x ∧
      ∀ a < r, ∀ b < r, ¬ (a = 0 ∧ b = 0) → u₁ ^ a * u₂ ^ b ≠ 1 := by
  set M := seedMonoid p d mode s₁ s₂
  let φ : Mˣ →* Matrix (Fin d) (Fin d) (ZMod p) := M.subtype.comp (Units.coeHom M)
  have hφ : Function.Injective φ := fun a b hab => Units.ext (Subtype.ext hab)
  have hone := CFSG.KS.J4Hub.one_sound hc (nb := d * S) rfl
  have hmem₁ : decode p d mode s₁ ∈ M := Submonoid.subset_closure (Set.mem_insert _ _)
  have hmem₂ : decode p d mode s₂ ∈ M :=
    Submonoid.subset_closure (Set.mem_insert_of_mem _ rfl)
  have hpow₁ : (⟨_, hmem₁⟩ : M) ^ oa = 1 := Subtype.ext (by
    rw [SubmonoidClass.coe_pow, OneMemClass.coe_one]
    change decode p d mode s₁ ^ _ = 1
    rw [hA]
    exact matPow_eq_one hc hvA hpa)
  have hpow₂ : (⟨_, hmem₂⟩ : M) ^ ob = 1 := Subtype.ext (by
    rw [SubmonoidClass.coe_pow, OneMemClass.coe_one]
    change decode p d mode s₂ ^ _ = 1
    rw [hB]
    exact matPow_eq_one hc hvB hpb)
  refine regSRCheck_sound (G := Mˣ)
    (R := fun X a => validM p (d * S) L H X = true ∧ ordMat p d w S X = φ a)
    ⟨hone.1, by rw [hone.2, map_one]⟩
    (fun X Y a b hX hY => by
      rw [map_mul]
      exact matRel_mul hc hX hY)
    (fun X a b ha hb => hφ (ha.2.symm.trans hb.2))
    (fun X a ha hne h1 => by
      rw [h1, map_one] at ha
      have hX : X = ONE := CFSG.KS.J4Hub.ordMat_inj hc rfl ha.1 hone.1 (ha.2.trans hone.2.symm)
      rw [hX, Nat.beq_refl] at hne
      exact Bool.false_ne_true hne)
    (Gs := [1, Units.ofPowEqOne _ oa hpow₁ hoa, Units.ofPowEqOne _ ob hpow₂ hob]) ?_ h
  refine List.Forall₂.cons ⟨hone.1, by rw [hone.2, map_one]⟩ (List.Forall₂.cons ⟨hvA, ?_⟩
    (List.Forall₂.cons ⟨hvB, ?_⟩ List.Forall₂.nil))
  · change ordMat p d w S A = ((Units.ofPowEqOne _ oa hpow₁ hoa : M) : Matrix _ _ _)
    rw [Units.val_ofPowEqOne, ← hA]
  · change ordMat p d w S B = ((Units.ofPowEqOne _ ob hpow₂ hob : M) : Matrix _ _ _)
    rw [Units.val_ofPowEqOne, ← hB]

/-! ## `Fi₂₂` -/

/-- The packed multiplication for the native `Fi₂₂` (AxiomMath/CFSG's constants). -/
private noncomputable abbrev fi22Mul : ℕ → ℕ → ℕ :=
  mulR 3 10 770 77 7 CFSG.KD.OrdFi22.L CFSG.KD.OrdFi22.H CFSG.KD.OrdFi22.CM CFSG.KD.OrdFi22.RM

/-- The packed identity matrix for the native `Fi₂₂`. -/
private noncomputable abbrev fi22One : ℕ := CFSG.KD.OrdFi22.ONE

/-- Validity of a packed `77 × 77` matrix over `ZMod 3`. -/
private noncomputable abbrev fi22Valid : ℕ → Bool :=
  validM 3 (77 * 770) CFSG.KD.OrdFi22.L CFSG.KD.OrdFi22.H

/-- The packed seeds of the native `Fi₂₂` (AxiomMath/CFSG's registers). -/
private noncomputable abbrev fi22A : ℕ := CFSG.KD.OrdFi22.RH 1

private noncomputable abbrev fi22B : ℕ := CFSG.KD.OrdFi22.RH 2

private theorem fi22_seedA : decode 3 77 1 Fi22Seed1 = ordMat 3 77 10 770 fi22A :=
  CertificateChecks.KernelSpor.Fi22Rels.mA_eq

private theorem fi22_seedB : decode 3 77 1 Fi22Seed2 = ordMat 3 77 10 770 fi22B :=
  CertificateChecks.KernelSpor.Fi22Rels.mB_eq

private theorem fi22_valid : fi22Valid fi22A = true ∧ fi22Valid fi22B = true := by
  decide +kernel

private theorem fi22_orders :
    Nat.beq (regPow fi22Mul fi22One fi22A 2) fi22One = true ∧
      Nat.beq (regPow fi22Mul fi22One fi22B 13) fi22One = true := by
  decide +kernel

private theorem fi22_check : regSRCheck fi22Mul fi22One (fun X => !Nat.beq X fi22One)
    [(1, 2), (3, 2), (3, 4), (3, 5), (6, 6), (7, 7), (8, 8), (4, 4), (4, 10), (11, 11), (12, 11),
    (13, 11), (14, 11), (15, 11), (16, 2), (17, 11), (18, 4), (19, 19), (19, 20), (5, 5),
    (22, 5), (23, 5), (24, 5), (25, 5), (26, 5), (27, 5), (28, 5), (29, 5), (30, 5), (31, 5),
    (32, 5), (33, 5), (34, 9), (35, 5), (21, 21), (36, 37), (38, 36), (39, 37), (40, 36),
    (41, 21), (42, 36), (43, 37), (44, 36), (45, 37), (46, 36), (47, 37), (48, 36), (49, 21),
    (50, 36), (51, 37), (52, 36), (53, 37), (54, 36), (55, 37), (56, 36), (57, 21), (58, 21),
    (59, 21), (60, 21), (61, 21), (62, 36), (63, 36), (64, 21), (65, 36), (66, 36), (67, 36),
    (68, 21), (69, 21), (70, 36), (71, 36), (72, 21), (73, 21), (74, 36), (75, 36), (76, 21),
    (77, 36), (78, 36), (79, 21), (80, 36), (81, 21), (82, 21), (83, 21), (84, 21), (85, 21),
    (86, 21), (87, 21), (88, 36), (89, 21), (90, 21), (91, 21), (92, 36), (93, 21), (94, 36),
    (95, 36), (96, 36), (97, 36), (98, 21), (99, 36), (100, 21), (101, 36), (102, 36), (103, 36),
    (104, 21), (105, 21), (106, 36), (107, 21), (108, 36), (109, 36), (110, 21), (111, 21),
    (112, 21), (113, 21), (114, 36), (115, 36), (116, 21), (117, 21), (118, 21), (119, 21),
    (120, 36), (121, 36), (122, 36), (123, 36), (124, 36), (125, 36), (126, 21), (127, 36),
    (128, 21), (129, 21), (130, 36), (131, 36), (132, 21), (133, 36), (134, 21), (135, 36),
    (136, 21), (137, 36), (138, 36), (139, 21), (140, 36), (141, 36), (142, 36), (143, 21),
    (144, 21), (145, 21), (146, 21), (147, 36), (148, 21), (149, 21), (150, 21), (151, 21),
    (152, 21), (153, 36), (154, 21), (155, 21), (156, 36), (157, 21), (158, 36), (159, 36),
    (160, 21), (161, 21), (162, 21), (163, 36), (164, 21), (165, 36), (166, 36), (167, 21),
    (168, 36), (169, 21), (170, 36), (171, 21), (172, 36), (173, 21), (174, 36), (175, 36),
    (176, 36), (177, 36), (178, 36), (179, 21), (180, 21), (181, 21), (182, 36), (183, 36),
    (184, 36), (185, 36), (186, 21), (187, 36), (188, 21), (189, 36), (190, 21), (191, 21),
    (192, 36), (193, 21), (194, 36), (195, 21), (196, 36), (197, 21), (198, 36), (199, 37),
    (200, 36), (201, 37), (202, 36), (203, 21), (204, 36), (205, 21), (206, 36), (207, 21),
    (208, 36), (209, 37), (210, 36), (211, 37), (212, 36), (213, 37), (214, 36), (215, 21),
    (216, 36), (217, 21), (218, 21), (219, 36), (220, 21), (221, 36), (222, 21), (223, 36),
    (224, 21), (225, 36), (226, 37), (227, 36), (228, 21), (229, 36), (230, 21), (231, 36),
    (232, 21), (233, 36), (234, 21), (235, 36), (236, 21), (237, 36), (238, 37), (239, 36),
    (240, 21), (241, 36), (242, 21), (243, 36), (244, 21), (245, 36), (246, 37), (247, 36),
    (248, 21), (249, 36), (250, 21), (251, 21), (252, 36), (253, 37), (254, 36), (255, 21),
    (256, 36), (257, 37), (36, 21), (259, 36), (260, 37), (261, 36), (262, 21), (263, 36),
    (264, 37), (265, 37), (266, 36), (267, 37), (268, 36), (269, 37), (270, 36), (271, 21),
    (272, 36), (273, 21), (274, 36), (275, 21), (276, 36), (277, 21), (278, 36), (279, 21),
    (280, 36), (281, 37), (282, 36), (283, 21), (284, 36), (285, 37), (286, 36), (287, 37),
    (288, 36), (289, 37), (290, 36), (291, 21), (292, 36), (293, 21), (294, 36), (295, 21),
    (296, 36), (297, 21), (298, 36), (299, 21), (300, 36), (301, 37), (302, 37), (303, 36),
    (304, 21), (305, 36), (306, 37), (307, 36), (308, 21), (309, 36), (310, 21), (311, 36),
    (312, 21), (313, 36), (314, 37), (315, 36), (316, 21), (317, 36), (318, 21), (319, 36),
    (320, 21), (321, 36), (322, 37), (323, 36), (324, 21), (325, 36), (326, 21), (327, 36),
    (328, 37), (329, 36), (330, 37), (331, 36), (332, 21), (333, 36), (334, 21), (335, 36),
    (336, 21), (337, 36), (338, 37), (339, 36), (340, 37), (341, 36), (342, 37), (343, 36),
    (344, 21), (345, 36), (346, 37), (347, 36), (348, 37), (349, 36), (350, 37), (351, 36),
    (352, 37), (353, 37), (36, 21), (355, 36), (356, 21), (357, 36), (358, 21), (359, 36),
    (360, 37), (361, 36), (362, 21), (363, 36), (364, 21), (365, 36), (366, 21), (367, 36),
    (368, 37), (369, 36), (370, 21), (371, 36), (372, 37), (373, 36), (374, 37), (375, 36),
    (376, 21), (377, 36), (378, 21), (379, 21), (380, 36), (381, 21), (382, 36), (383, 37),
    (384, 36), (385, 37), (386, 36), (387, 37), (388, 36), (389, 21), (390, 36), (391, 21),
    (392, 36), (393, 21), (394, 36), (395, 37), (396, 36), (397, 21), (398, 36), (399, 37),
    (400, 36), (401, 37), (402, 36), (403, 37), (404, 36), (405, 37), (406, 36), (407, 37),
    (408, 36), (409, 21), (410, 36), (411, 21), (412, 36), (413, 21), (414, 21), (415, 36),
    (416, 37), (417, 36)]
    [fi22One, fi22A, fi22B] 258 354 418 5 1 2 1 1 = true := by
  decide +kernel

/-- The matrix `!![1, 1; 2, 1]` over `ZMod 5` acts semiregularly with order `12`: no power
`A ^ j`, `0 < j < 12`, fixes a nonzero vector. -/
theorem fi22_semiregular : ∀ j, 0 < j → j < 12 → ∀ v : Fin 2 → ZMod 5,
    (!![((1 : ℕ) : ZMod 5), ((1 : ℕ) : ZMod 5); ((2 : ℕ) : ZMod 5), ((1 : ℕ) : ZMod 5)] ^ j) *ᵥ v =
      v → v = 0 := by
  intro j hj0 hj
  interval_cases j <;> decide

/-- **`Fi₂₂`: semiregular certificate `5²:12`**: every faithful irreducible complex
representation of every perfect central extension of `Fi₂₂` has dimension at least `12`. -/
theorem degreeBound_Fi22 : DegreeBound (CFSGIndex.sporadic .Fi22).Group 12 := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  obtain ⟨u₁, u₂, x, h₁, h₂, hc, hx₁, hx₂, hind⟩ := exists_sr_of_matCheck
    CFSG.KD.OrdFi22.consts fi22_seedA fi22_seedB fi22_valid.1 fi22_valid.2 (by norm_num)
    (by norm_num) fi22_orders.1 fi22_orders.2 fi22_check
  refine degreeBound_sporadic_of_carrier .Fi22
    (degreeBound_of_semiregular_pair (X := Carrier .Fi22) (r := 5) ?_ h₁ h₂ hc hind hx₁ hx₂
      fi22_semiregular)
  intro L _ _ _ π hπ hker
  have h1 := natCard_ker_dvd_hopfMultiplier π hπ hker
  rw [natCard_hopfMultiplier_carrier .Fi22] at h1
  exact Nat.Coprime.coprime_dvd_right h1 (by decide)

/-- **The sporadic input of (CF_{Q₆,60}) for `Fi₂₂`**, with `R₆₀(Fi₂₂) = 9`: `DegreeBound Fi₂₂ 9`
and `|Aut Fi₂₂| ≤ 2 |Fi₂₂| ≤ 60^8`. -/
theorem sporadicCF60_Fi22 : SporadicCF60 .Fi22 9 :=
  sporadicCF60_of_ne_M (by decide) (degreeBound_Fi22.mono (by norm_num)) (by decide +kernel)

/-- **`CFBound` for `Fi₂₂`.** -/
theorem cfBound_Fi22 : CFBound (CFSGIndex.sporadic .Fi22).Group := sporadicCF60_Fi22.cfBound

end ShortestVectorLIP.Degree
