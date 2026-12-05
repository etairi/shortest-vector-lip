import ShortestVectorLIPWithCFSG.Degree.Special.E6Twisted2Cert

/-!
# The `3`-local certificate in `F₄(2) ≤ ²E₆(2)`: group-theoretic consequences (D5)

The kernel check `certCheck_jVals` (`Degree/Special/E6Twisted2Cert.lean`) is a statement about
packed matrices. Through the library's soundness lemmas (`rep_letterB`, `rep_lineB`,
`rep_mulB`, `rep_powB`, `beq_iff_of_rep`; `glMat` is injective) it becomes relations between the
seven elements `gZ, gA, gB, gH, gU, gU2, gT` of the library's model of `²E₆(2)`, and the
vanishing `ω`-bits place them in its subgroup `F₄(2) = groupJ` (an `𝔽₂`-rational matrix is fixed
by the entrywise Frobenius `betaGL`, `glMat_betaGL`).

## Main results

* `gZ_mem_groupJ`, …, `gT_mem_groupJ`;
* `gZ_pow_three`, `gA_pow_three`, `gB_pow_three`, `gU_pow_three`, `gU2_pow_three`,
  `gH_pow_thirteen`;
* `commute_gZ_gA`, `commute_gZ_gB`, `commute_gA_gB`, `commute_gU_gZ`, `commute_gU2_gZ`;
* `cube_ne_one`: `gZ^i gA^j gB^k ≠ 1` for `0 < i + j + k`, `i, j, k < 3`;
* `conj_gH_gZ : gH * gZ * gH⁻¹ = gA ^ 2`, `conj_gH_gA : … = gZ ^ 2 * gA * gB`,
  `conj_gH_gB : … = gZ * gB`;
* `commutator_q`: `(qE i)⁻¹ (qE j)⁻¹ qE i qE j = gZ ^ (mMat i j).val`, `qE = (gA, gB, gU, gU2)`;
* `conj_gT_gZ : gT * gZ * gT⁻¹ = gZ ^ 2`, `gZ_ne_one`.
-/

set_option maxRecDepth 100000

namespace ShortestVectorLIP.Degree.E6TwistedCert

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Chevalley.C2E6Overlap
  CFSG.LieType.Chevalley.C2E6Std CFSG.LieType.Chevalley.C2E6Std.MatrixModel
  CFSG.KC.Misc CFSG.KC.Misc.E6Std CFSG.Monster.B.Classical.E6Adjoint

attribute [local irreducible] gZ gA gB gH gU gU2 gT jElt letterB lineB mulB powB oneB

/-! ### Packed values of the words -/

theorem rep_letter (j : ℕ) (hj : j < 12) :
    Rep (letterB bracketCodes formBits j) (glMat (letters.getD j 1)) := by
  rw [glMat_getD letters_map_glMat j]
  exact rep_letterB CFSG.KD.Misc.E6Std.codes formBits hj

/-- Eight packed letters, as a list, represent eight group elements, as an array (a lemma with
variables, so that no packed matrix is evaluated during elaboration). -/
theorem rep_nthV_eight {a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ : ℕ} {g₀ g₁ g₂ g₃ g₄ g₅ g₆ g₇ : ModGL Tag.E6 K}
    (h₀ : Rep a₀ (glMat g₀)) (h₁ : Rep a₁ (glMat g₁)) (h₂ : Rep a₂ (glMat g₂))
    (h₃ : Rep a₃ (glMat g₃)) (h₄ : Rep a₄ (glMat g₄)) (h₅ : Rep a₅ (glMat g₅))
    (h₆ : Rep a₆ (glMat g₆)) (h₇ : Rep a₇ (glMat g₇)) :
    ∀ i < 8, Rep (nthV [a₀, a₁, a₂, a₃, a₄, a₅, a₆, a₇] i)
      ((#[g₀, g₁, g₂, g₃, g₄, g₅, g₆, g₇].map glMat).getD i 1) := by
  intro i hi
  rw [← map_one glMat, MatrixModel.getD_map]
  interval_cases i
  exacts [h₀, h₁, h₂, h₃, h₄, h₅, h₆, h₇]

theorem rep_jVals : ∀ i < 8, Rep (nthV jVals i) ((jLetters.map glMat).getD i 1) :=
  rep_nthV_eight (rep_letter 0 (by norm_num)) (rep_letter 3 (by norm_num))
    (rep_letter 6 (by norm_num)) (rep_letter 7 (by norm_num)) (rep_letter 8 (by norm_num))
    (rep_letter 9 (by norm_num)) (rep_letter 10 (by norm_num)) (rep_letter 11 (by norm_num))

theorem rep_jElt {w : List ℕ} (hw : ∀ i ∈ w, i < 8) : Rep (lineB jVals w) (glMat (jElt w)) := by
  rw [jElt, map_lineProdG]
  exact rep_lineB jVals (jLetters.map glMat) rep_jVals w hw

theorem wordZ_lt : ∀ i ∈ wordZ, i < 8 := by decide
theorem wordA_lt : ∀ i ∈ wordA, i < 8 := by decide
theorem wordB_lt : ∀ i ∈ wordB, i < 8 := by decide
theorem wordH_lt : ∀ i ∈ wordH, i < 8 := by decide
theorem wordU_lt : ∀ i ∈ wordU, i < 8 := by decide
theorem wordU2_lt : ∀ i ∈ wordU2, i < 8 := by decide
theorem wordT_lt : ∀ i ∈ wordT, i < 8 := by decide

theorem rZ : Rep (lineB jVals wordZ) (glMat gZ) := by
  unfold gZ
  exact rep_jElt wordZ_lt
theorem rA : Rep (lineB jVals wordA) (glMat gA) := by
  unfold gA
  exact rep_jElt wordA_lt
theorem rB : Rep (lineB jVals wordB) (glMat gB) := by
  unfold gB
  exact rep_jElt wordB_lt
theorem rH : Rep (lineB jVals wordH) (glMat gH) := by
  unfold gH
  exact rep_jElt wordH_lt
theorem rU : Rep (lineB jVals wordU) (glMat gU) := by
  unfold gU
  exact rep_jElt wordU_lt
theorem rU2 : Rep (lineB jVals wordU2) (glMat gU2) := by
  unfold gU2
  exact rep_jElt wordU2_lt
theorem rT : Rep (lineB jVals wordT) (glMat gT) := by
  unfold gT
  exact rep_jElt wordT_lt

/-! ### From packed equalities to group equalities -/

theorem repG_mul {N N' : ℕ} {g g' : ModGL Tag.E6 K} (h : Rep N (glMat g))
    (h' : Rep N' (glMat g')) : Rep (mulB N N') (glMat (g * g')) := by
  rw [map_mul]
  exact rep_mulB h h'

theorem repG_pow {N : ℕ} {g : ModGL Tag.E6 K} (h : Rep N (glMat g)) (n : ℕ) :
    Rep (powB N n) (glMat (g ^ n)) := by
  rw [map_pow]
  exact rep_powB h n

theorem repG_one : Rep oneB (glMat (1 : ModGL Tag.E6 K)) := by
  rw [map_one]
  exact rep_oneB

theorem eq_of_repG {N N' : ℕ} {g g' : ModGL Tag.E6 K} (h : Rep N (glMat g))
    (h' : Rep N' (glMat g')) (hb : Nat.beq N N' = true) : g = g' :=
  glMat_injective ((beq_iff_of_rep h h').1 hb)

theorem ne_of_repG {N N' : ℕ} {g g' : ModGL Tag.E6 K} (h : Rep N (glMat g))
    (h' : Rep N' (glMat g')) (hb : Nat.beq N N' = false) : g ≠ g' := by
  intro e
  subst e
  have := (beq_iff_of_rep h h').2 rfl
  rw [hb] at this
  exact Bool.false_ne_true this

theorem repG_commN {N N' : ℕ} {g g' : ModGL Tag.E6 K} (h : Rep N (glMat g))
    (h' : Rep N' (glMat g')) : Rep (commN N N') (glMat (g * g * (g' * g') * g * g')) :=
  repG_mul (repG_mul (repG_mul (repG_mul h h) (repG_mul h' h')) h) h'

/-! ### The checks, unpacked -/

theorem cert_parts :
    checkCube (lineB jVals wordZ) (lineB jVals wordA) (lineB jVals wordB) (lineB jVals wordH)
      = true ∧
    checkExtra (lineB jVals wordZ) (lineB jVals wordA) (lineB jVals wordB) (lineB jVals wordU)
      (lineB jVals wordU2) (lineB jVals wordT) = true ∧
    ratK (lineB jVals wordZ) = true ∧ ratK (lineB jVals wordA) = true ∧
    ratK (lineB jVals wordB) = true ∧ ratK (lineB jVals wordH) = true ∧
    ratK (lineB jVals wordU) = true ∧ ratK (lineB jVals wordU2) = true ∧
    ratK (lineB jVals wordT) = true := by
  have h := certCheck_jVals
  simp only [certCheck, letK_eq, andK_eq, Bool.and_eq_true] at h
  exact h

theorem cube_parts :
    Nat.beq (powB (lineB jVals wordZ) 3) oneB = true ∧
    Nat.beq (powB (lineB jVals wordA) 3) oneB = true ∧
    Nat.beq (powB (lineB jVals wordB) 3) oneB = true ∧
    Nat.beq (mulB (lineB jVals wordZ) (lineB jVals wordA))
      (mulB (lineB jVals wordA) (lineB jVals wordZ)) = true ∧
    Nat.beq (mulB (lineB jVals wordZ) (lineB jVals wordB))
      (mulB (lineB jVals wordB) (lineB jVals wordZ)) = true ∧
    Nat.beq (mulB (lineB jVals wordA) (lineB jVals wordB))
      (mulB (lineB jVals wordB) (lineB jVals wordA)) = true ∧
    allK 3 (fun i => allK 3 fun j => allK 3 fun k =>
      Bool.rec (motive := fun _ => Bool)
        (notK (Nat.beq (cubeN (lineB jVals wordZ) (lineB jVals wordA) (lineB jVals wordB)
          i j k) oneB)) true (Nat.beq (i + j + k) 0)) = true ∧
    Nat.beq (mulB (lineB jVals wordH) (lineB jVals wordZ))
      (mulB (cubeN (lineB jVals wordZ) (lineB jVals wordA) (lineB jVals wordB) 0 2 0)
        (lineB jVals wordH)) = true ∧
    Nat.beq (mulB (lineB jVals wordH) (lineB jVals wordA))
      (mulB (cubeN (lineB jVals wordZ) (lineB jVals wordA) (lineB jVals wordB) 2 1 1)
        (lineB jVals wordH)) = true ∧
    Nat.beq (mulB (lineB jVals wordH) (lineB jVals wordB))
      (mulB (cubeN (lineB jVals wordZ) (lineB jVals wordA) (lineB jVals wordB) 1 0 1)
        (lineB jVals wordH)) = true ∧
    Nat.beq (powB (lineB jVals wordH) 13) oneB = true := by
  have h := cert_parts.1
  simp only [checkCube, andK_eq, Bool.and_eq_true] at h
  exact h

theorem extra_parts :
    Nat.beq (powB (lineB jVals wordU) 3) oneB = true ∧
    Nat.beq (powB (lineB jVals wordU2) 3) oneB = true ∧
    Nat.beq (lineB jVals wordZ) oneB = false ∧
    Nat.beq (mulB (lineB jVals wordU) (lineB jVals wordZ))
      (mulB (lineB jVals wordZ) (lineB jVals wordU)) = true ∧
    Nat.beq (mulB (lineB jVals wordU2) (lineB jVals wordZ))
      (mulB (lineB jVals wordZ) (lineB jVals wordU2)) = true ∧
    allK 4 (fun i => allK 4 fun j =>
      Nat.beq (commN (nthV [lineB jVals wordA, lineB jVals wordB, lineB jVals wordU,
          lineB jVals wordU2] i) (nthV [lineB jVals wordA, lineB jVals wordB, lineB jVals wordU,
          lineB jVals wordU2] j))
        (powB (lineB jVals wordZ) (nthV (nthLL mTab i) j))) = true ∧
    Nat.beq (mulB (lineB jVals wordT) (lineB jVals wordZ))
      (mulB (mulB (lineB jVals wordZ) (lineB jVals wordZ)) (lineB jVals wordT)) = true := by
  have h := cert_parts.2.1
  simp only [checkExtra, andK_eq, notK_eq, Bool.and_eq_true, Bool.not_eq_true'] at h
  exact h

/-! ### The relations -/

theorem gZ_pow_three : gZ ^ 3 = 1 := eq_of_repG (repG_pow rZ 3) repG_one cube_parts.1
theorem gA_pow_three : gA ^ 3 = 1 := eq_of_repG (repG_pow rA 3) repG_one cube_parts.2.1
theorem gB_pow_three : gB ^ 3 = 1 := eq_of_repG (repG_pow rB 3) repG_one cube_parts.2.2.1

theorem commute_gZ_gA : gZ * gA = gA * gZ :=
  eq_of_repG (repG_mul rZ rA) (repG_mul rA rZ) cube_parts.2.2.2.1
theorem commute_gZ_gB : gZ * gB = gB * gZ :=
  eq_of_repG (repG_mul rZ rB) (repG_mul rB rZ) cube_parts.2.2.2.2.1
theorem commute_gA_gB : gA * gB = gB * gA :=
  eq_of_repG (repG_mul rA rB) (repG_mul rB rA) cube_parts.2.2.2.2.2.1

/-- `gZ^i gA^j gB^k ≠ 1` unless `i = j = k = 0` (`i, j, k < 3`): `⟨gZ, gA, gB⟩` has order `27`. -/
theorem cube_ne_one {i j k : ℕ} (hi : i < 3) (hj : j < 3) (hk : k < 3) (h0 : i + j + k ≠ 0) :
    gZ ^ i * gA ^ j * gB ^ k ≠ 1 := by
  have h1 := allK_true (allK_true (allK_true cube_parts.2.2.2.2.2.2.1 i hi) j hj) k hk
  have h2 : Nat.beq (i + j + k) 0 = false :=
    Bool.eq_false_iff.mpr fun h => h0 (Nat.eq_of_beq_eq_true h)
  rw [h2] at h1
  change notK (Nat.beq (cubeN (lineB jVals wordZ) (lineB jVals wordA) (lineB jVals wordB)
    i j k) oneB) = true at h1
  rw [notK_eq, Bool.not_eq_true'] at h1
  exact ne_of_repG (repG_mul (repG_mul (repG_pow rZ i) (repG_pow rA j)) (repG_pow rB k))
    repG_one h1

theorem conj_gH_gZ : gH * gZ * gH⁻¹ = gA ^ 2 := by
  have e := eq_of_repG (repG_mul rH rZ)
    (repG_mul (repG_mul (repG_mul (repG_pow rZ 0) (repG_pow rA 2)) (repG_pow rB 0)) rH)
    cube_parts.2.2.2.2.2.2.2.1
  rw [pow_zero, pow_zero, one_mul, mul_one] at e
  rw [e, mul_inv_cancel_right]

theorem conj_gH_gA : gH * gA * gH⁻¹ = gZ ^ 2 * gA * gB := by
  have e := eq_of_repG (repG_mul rH rA)
    (repG_mul (repG_mul (repG_mul (repG_pow rZ 2) (repG_pow rA 1)) (repG_pow rB 1)) rH)
    cube_parts.2.2.2.2.2.2.2.2.1
  rw [pow_one, pow_one] at e
  rw [e, mul_inv_cancel_right]

theorem conj_gH_gB : gH * gB * gH⁻¹ = gZ * gB := by
  have e := eq_of_repG (repG_mul rH rB)
    (repG_mul (repG_mul (repG_mul (repG_pow rZ 1) (repG_pow rA 0)) (repG_pow rB 1)) rH)
    cube_parts.2.2.2.2.2.2.2.2.2.1
  rw [pow_one, pow_zero, mul_one, pow_one] at e
  rw [e, mul_inv_cancel_right]

theorem gH_pow_thirteen : gH ^ 13 = 1 :=
  eq_of_repG (repG_pow rH 13) repG_one cube_parts.2.2.2.2.2.2.2.2.2.2

theorem gU_pow_three : gU ^ 3 = 1 := eq_of_repG (repG_pow rU 3) repG_one extra_parts.1
theorem gU2_pow_three : gU2 ^ 3 = 1 := eq_of_repG (repG_pow rU2 3) repG_one extra_parts.2.1

theorem gZ_ne_one : gZ ≠ 1 := ne_of_repG rZ repG_one extra_parts.2.2.1

theorem commute_gU_gZ : gU * gZ = gZ * gU :=
  eq_of_repG (repG_mul rU rZ) (repG_mul rZ rU) extra_parts.2.2.2.1
theorem commute_gU2_gZ : gU2 * gZ = gZ * gU2 :=
  eq_of_repG (repG_mul rU2 rZ) (repG_mul rZ rU2) extra_parts.2.2.2.2.1

theorem conj_gT_gZ : gT * gZ * gT⁻¹ = gZ ^ 2 := by
  have e := eq_of_repG (repG_mul rT rZ) (repG_mul (repG_mul rZ rZ) rT) extra_parts.2.2.2.2.2.2
  rw [e, mul_inv_cancel_right, sq]

/-- The generators `q = (e₁, e₂, u, u′)` of the `3^{1+4}`. -/
noncomputable def qE : Fin 4 → ModGL Tag.E6 K := ![gA, gB, gU, gU2]

/-- The commutator matrix of `qE`: `(qE i)⁻¹ (qE j)⁻¹ qE i qE j = gZ ^ (mMat i j).val`. -/
def mMat : Matrix (Fin 4) (Fin 4) (ZMod 3) :=
  !![0, 0, 2, 0; 0, 0, 0, 1; 1, 0, 0, 0; 0, 2, 0, 0]

/-- Four packed values, as a list, represent four group elements (with variables). -/
theorem rep_nthV_four {a₀ a₁ a₂ a₃ : ℕ} {g : Fin 4 → ModGL Tag.E6 K} (h₀ : Rep a₀ (glMat (g 0)))
    (h₁ : Rep a₁ (glMat (g 1))) (h₂ : Rep a₂ (glMat (g 2))) (h₃ : Rep a₃ (glMat (g 3))) :
    ∀ i : Fin 4, Rep (nthV [a₀, a₁, a₂, a₃] i) (glMat (g i)) := by
  intro i
  fin_cases i
  exacts [h₀, h₁, h₂, h₃]

theorem rep_qE (i : Fin 4) :
    Rep (nthV [lineB jVals wordA, lineB jVals wordB, lineB jVals wordU, lineB jVals wordU2] i)
      (glMat (qE i)) :=
  rep_nthV_four (g := qE) rA rB rU rU2 i

theorem qE_pow_three (i : Fin 4) : qE i ^ 3 = 1 := by
  fin_cases i
  · exact gA_pow_three
  · exact gB_pow_three
  · exact gU_pow_three
  · exact gU2_pow_three

theorem mMat_val (i j : Fin 4) : (mMat i j).val = nthV (nthLL mTab i) j := by
  fin_cases i <;> fin_cases j <;> rfl

theorem inv_eq_mul_self_of_pow_three {g : ModGL Tag.E6 K} (h : g ^ 3 = 1) : g⁻¹ = g * g := by
  rw [inv_eq_iff_mul_eq_one, ← pow_two, ← pow_succ', h]

theorem commutator_q (i j : Fin 4) :
    (qE i)⁻¹ * (qE j)⁻¹ * qE i * qE j = gZ ^ (mMat i j).val := by
  have h1 := allK_true (allK_true extra_parts.2.2.2.2.2.1 i i.2) j j.2
  have e := eq_of_repG (repG_commN (rep_qE i) (rep_qE j)) (repG_pow rZ _) h1
  rw [inv_eq_mul_self_of_pow_three (qE_pow_three i), inv_eq_mul_self_of_pow_three (qE_pow_three j),
    mMat_val, e]

/-! ### Membership in `F₄(2) = groupJ` -/

theorem glMat_betaGL (g : ModGL Tag.E6 K) (k l : Fin 78) :
    glMat (betaGL g) k l = barHom (glMat g k l) := by
  rw [glMat_apply, glMat_apply, matOf_apply, matOf_apply]
  change (entrywise barHom (g : Module.End K (RootModule Tag.E6 K)))
    (Finsupp.single (lab l) 1) (lab k) = _
  rw [entrywise_single, Finsupp.mapRange_apply]

theorem bar_of_blkF : ∀ c : K, blkF c 0 1 = 0 → barHom c = c := by
  intro c
  rw [barHom_apply]
  revert c
  decide

theorem bar_eq_of_rep {N : ℕ} {M : Matrix (Fin 78) (Fin 78) K} (hN : Rep N M)
    (hr : ratK N = true) (k l : Fin 78) : barHom (M k l) = M k l := by
  apply bar_of_blkF
  have h1 := congrFun (congrFun hN.2 (eqv (k, 0))) (eqv (l, 1))
  rw [decB_eqv, blowM_apply] at h1
  rw [← h1]
  have h2 := allK_true (allK_true hr k k.2) l l.2
  rw [notK_eq, Bool.not_eq_true'] at h2
  have e : 312 * (k : ℕ) + 156 * ((0 : Fin 2) : ℕ) + 2 * (l : ℕ) + ((1 : Fin 2) : ℕ) =
      312 * k + 2 * l + 1 := by simp
  rw [e, h2]
  rfl

theorem jLetters_mem : ∀ x ∈ jLetters, x ∈ stdGroup := by
  intro x hx
  simp only [jLetters, List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact getD_mem _ letters_mem _

theorem jElt_mem_groupJ {w : List ℕ} (hw : ∀ i ∈ w, i < 8) (hr : ratK (lineB jVals w) = true) :
    jElt w ∈ CFSG.Monster.B.E6.StdF4Radical.groupJ := by
  rw [CFSG.Monster.B.E6.StdF4Radical.mem_groupJ]
  refine ⟨by unfold jElt; exact lineProdG_mem _ jLetters_mem w, glMat_injective ?_⟩
  ext k l
  rw [glMat_betaGL]
  exact bar_eq_of_rep (rep_jElt hw) hr k l

theorem gZ_mem_groupJ : gZ ∈ CFSG.Monster.B.E6.StdF4Radical.groupJ := by
  unfold gZ
  exact jElt_mem_groupJ wordZ_lt cert_parts.2.2.1
theorem gA_mem_groupJ : gA ∈ CFSG.Monster.B.E6.StdF4Radical.groupJ := by
  unfold gA
  exact jElt_mem_groupJ wordA_lt cert_parts.2.2.2.1
theorem gB_mem_groupJ : gB ∈ CFSG.Monster.B.E6.StdF4Radical.groupJ := by
  unfold gB
  exact jElt_mem_groupJ wordB_lt cert_parts.2.2.2.2.1
theorem gH_mem_groupJ : gH ∈ CFSG.Monster.B.E6.StdF4Radical.groupJ := by
  unfold gH
  exact jElt_mem_groupJ wordH_lt cert_parts.2.2.2.2.2.1
theorem gU_mem_groupJ : gU ∈ CFSG.Monster.B.E6.StdF4Radical.groupJ := by
  unfold gU
  exact jElt_mem_groupJ wordU_lt cert_parts.2.2.2.2.2.2.1
theorem gU2_mem_groupJ : gU2 ∈ CFSG.Monster.B.E6.StdF4Radical.groupJ := by
  unfold gU2
  exact jElt_mem_groupJ wordU2_lt cert_parts.2.2.2.2.2.2.2.1
theorem gT_mem_groupJ : gT ∈ CFSG.Monster.B.E6.StdF4Radical.groupJ := by
  unfold gT
  exact jElt_mem_groupJ wordT_lt cert_parts.2.2.2.2.2.2.2.2

end ShortestVectorLIP.Degree.E6TwistedCert
