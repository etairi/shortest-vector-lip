import ShortestVectorLIP.WordRAM.IQS.EvMain

/-!
# [IQS18] on the word RAM: the contract of the evaluation at a grid point

Stage S5.3 of milestone M8, the word-RAM implementation of the oracle `Algorithm.iqsShrunkSubspaceOracle`, which
replaces the cited result [FSG23] behind Lemma 7 of the paper. This module proves the contract of `EvW.program mode`
(`IQS/EvMain.lean`): it computes `iqsEvMat mode B d Y c a b` (`FMatAt`) and `φ(d)` in the registers of `EvSpec`, within
`EvW.time mode p m n d h l` instructions and cells, under the hypotheses of `EvSpec.exec` (among them
`Fits w (2 ^ l + 1)`). It proves no numbered lemma of the paper.
-/

namespace ShortestVectorLIP.WordRAM.IqsW

open Cslib.WordRAM Cslib.WordRAM.Multiword ShortestVectorLIP.WordRAM ShortestVectorLIP.ShrunkSubspace RatVec

namespace EvW

set_option maxHeartbeats 16000000 in
/-- **The evaluation at a grid point.** The contract of `EvSpec mode` (`IQS/Specs.lean`). -/
theorem exec (mode : Bool) {w : ℕ} (hw : 2 ≤ w) (x : Data 256) {p m n d h l F PB PY PC a b : ℕ}
    {B : Fin p → Matrix (Fin m) (Fin n) ℚ} {Y : Fin p → Matrix (Fin d) (Fin d) ℚ}
    {c : Fin (p * (d * d)) → IqsCode (p * (d * d))} (hd : 0 < d)
    (hbeta : x.regs evBeta = radix w) (hhalf : x.regs evHalf = w / 2) (hF : x.regs evFrontier = F)
    (hpb : x.regs evPb = PB) (hdr : x.regs evD = d) (hpy : x.regs evPy = PY) (hpc : x.regs evPc = PC)
    (ha : x.regs evA = a) (hb : x.regs evB = b)
    (hB : RatFamAt w x.mem PB B F) (hY : RatFamAt w x.mem PY Y F) (hc : CodeVecAt x.mem PC c F)
    (hBs : IqsFracBound B h) (hYs : IqsCoeffBound mode Y h l) (hcs : IqsCodesOK (2 ^ l + 1) c)
    (hal : a ≤ 2 ^ l) (hbl : b ≤ 2 ^ l) (hL : Fits w (2 ^ l + 1))
    (hfit : Fits w (F + time mode p m n d h l)) :
    ∃ y, ExecWithin w (program mode) x y (time mode p m n d h l) ∧
      FMatAt w y.mem (y.regs evRes) (iqsEvMat mode B d Y c a b) (y.regs evFrontier) ∧
      y.regs evPhi = d.totient ∧ F ≤ y.regs evFrontier ∧ y.regs evFrontier ≤ F + time mode p m n d h l ∧
      (∀ a' < F, y.mem a' = x.mem a') ∧ y.regs evBeta = radix w ∧ y.regs evHalf = w / 2 ∧
      y.regs evPb = PB ∧ y.regs evD = d ∧ y.regs evPy = PY ∧ y.regs evPc = PC ∧ y.regs evA = a ∧
      y.regs evB = b := by
  have : NeZero d := ⟨hd.ne'⟩
  have hTT := tabTime_le (R := m * d) (C := n * d) (N := numTerms mode p d) (d := d) (βf := facBits d h l)
    (βz := zetaBits d) (Td := decTime mode) (by cases mode <;> decide)
  have hTA := tabAlloc_le (R := m * d) (C := n * d) (N := numTerms mode p d) (d := d) (βf := facBits d h l)
    (βz := zetaBits d)
  have htime : time mode p m n d h l = 2 * CycFieldW.time d + 5 * (RatOfWordW.time (l + d) +
      RatOfWordW.alloc (l + d)) + (PowW.time d l + PowW.alloc d l) + (RatMul.time (dbpBits d l) (dbpBits d l) +
      RatMul.alloc (dbpBits d l) (dbpBits d l)) + (KTabW.time (p * (d * d)) l + KTabW.alloc (p * (d * d)) l) +
      (tabTimeD (m * d) (n * d) (numTerms mode p d) d (facBits d h l) (zetaBits d) 80 +
        tabAllocD (m * d) (n * d) (numTerms mode p d) d (facBits d h l) (zetaBits d)) +
      (RegRepW.time (m * d) (n * d) d (bitsE (numTerms mode p d) d h l) +
        RegRepW.alloc (m * d) (n * d) d (bitsE (numTerms mode p d) d h l)) +
      m * d * (n * d) + p * d * d + d * (d * d) + m * d + n * d + d + 200 := rfl
  have hfit' : ∀ v, v ≤ F + time mode p m n d h l → Fits w v := fun v hv => hfit.of_le hv
  have h2l : 2 ^ l ≤ 2 ^ (l + d) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hd2 : d ≤ 2 ^ (l + d) := ((Nat.lt_two_pow_self).le).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hdd : d ≤ d * (d * d) := Nat.le_mul_of_pos_right _ (Nat.mul_pos hd hd)
  have hd1 : d * d ≤ d * (d * d) := Nat.le_mul_of_pos_left _ hd
  have hpd : p * d ≤ p * d * d := Nat.le_mul_of_pos_right _ hd
  unfold program
  wram_exec [hdr]
  refine WP.name fun x₀ hx₀ => ?_
  have x0_one : x₀.regs kone = 1 := by subst hx₀; wram_simp
  have x0_zero : x₀.regs kzero = 0 := by subst hx₀; wram_simp
  have x0_keep : ∀ q : Fin 256, q ≠ kone → q ≠ kzero → x₀.regs q = x.regs q := fun q h₁ h₂ => by
    subst hx₀; wram_simp
  have x0_mem : x₀.mem = x.mem := by subst hx₀; rfl
  have x0_beta : x₀.regs evBeta = radix w := by rw [x0_keep evBeta (by decide) (by decide), hbeta]
  have x0_half : x₀.regs evHalf = w / 2 := by rw [x0_keep evHalf (by decide) (by decide), hhalf]
  have x0_F : x₀.regs evFrontier = F := by rw [x0_keep evFrontier (by decide) (by decide), hF]
  have x0_d : x₀.regs evD = d := by rw [x0_keep evD (by decide) (by decide), hdr]
  -- the field
  wram_call (stepField_exec hw x₀ hd x0_d x0_beta x0_half x0_F (hfit.of_le (by rw [htime]; omega)))
    with x₁ ⟨hT₁lo, hZT₁, hphi₁, hF₁lo, hF₁hi, hm₁, hk₁⟩
  obtain ⟨T, hT⟩ : ∃ T, x₁.regs sT = T := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁⟩ : ∃ F', x₁.regs evFrontier = F' := ⟨_, rfl⟩
  rw [hT, hF₁] at hZT₁; rw [hT] at hT₁lo; rw [hF₁] at hF₁lo hF₁hi
  have k₁ : ∀ q : Fin 256, 200 ≤ q.val → q ≠ sT → q ≠ sPhi → q ≠ evFrontier → x₁.regs q = x₀.regs q := hk₁
  -- zero
  refine WP.seq ?_
  wram_call (stepRat_exec hw kzero sZero (by decide) (by decide) (by decide) x₁ (v := 0) (l := l + d)
      (by rw [k₁ kzero (by decide) (by decide) (by decide) (by decide), x0_zero]) (fits_zero w) (Nat.zero_le _)
      (by rw [k₁ evBeta (by decide) (by decide) (by decide) (by decide), x0_beta]) hF₁
      (hfit.of_le (by rw [htime]; omega)))
    with x₂ ⟨hz₂, hR₂, -, -, hF₂lo, hF₂hi, hm₂, hk₂⟩
  obtain ⟨F₂, hF₂⟩ : ∃ F', x₂.regs evFrontier = F' := ⟨_, rfl⟩
  rw [hF₂] at hR₂ hF₂lo hF₂hi
  have k₂ : ∀ q : Fin 256, 200 ≤ q.val → q ≠ sZero → q ≠ evFrontier → x₂.regs q = x₁.regs q := hk₂
  -- one
  refine WP.seq ?_
  wram_call (stepRat_exec hw kone sOne (by decide) (by decide) (by decide) x₂ (v := 1) (l := l + d)
      (by rw [k₂ kone (by decide) (by decide) (by decide), k₁ kone (by decide) (by decide) (by decide) (by decide),
        x0_one]) (fits_one (by omega)) (Nat.one_le_two_pow)
      (by rw [k₂ evBeta (by decide) (by decide) (by decide), k₁ evBeta (by decide) (by decide) (by decide)
        (by decide), x0_beta]) hF₂ (hfit.of_le (by rw [htime]; omega)))
    with x₃ ⟨hz₃, hR₃, -, -, hF₃lo, hF₃hi, hm₃, hk₃⟩
  obtain ⟨F₃, hF₃⟩ : ∃ F', x₃.regs evFrontier = F' := ⟨_, rfl⟩
  rw [hF₃] at hR₃ hF₃lo hF₃hi
  have k₃ : ∀ q : Fin 256, 200 ≤ q.val → q ≠ sOne → q ≠ evFrontier → x₃.regs q = x₂.regs q := hk₃
  have r₃ : ∀ q : Fin 256, 200 ≤ q.val → q ≠ sT → q ≠ sPhi → q ≠ sZero → q ≠ sOne → q ≠ evFrontier →
      x₃.regs q = x₀.regs q := fun q h₀ h₁ h₂ h₃ h₄ h₅ => by
    rw [k₃ q h₀ h₄ h₅, k₂ q h₀ h₃ h₅, k₁ q h₀ h₁ h₂ h₅]
  -- a
  refine WP.seq ?_
  wram_call (stepRat_exec hw evA sA (by decide) (by decide) (by decide) x₃ (v := a) (l := l + d)
      (by rw [r₃ evA (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        x0_keep evA (by decide) (by decide), ha]) (hL.of_le (by omega)) (by omega)
      (by rw [r₃ evBeta (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), x0_beta]) hF₃
      (hfit.of_le (by rw [htime]; omega)))
    with x₄ ⟨hz₄, hR₄, -, -, hF₄lo, hF₄hi, hm₄, hk₄⟩
  obtain ⟨F₄, hF₄⟩ : ∃ F', x₄.regs evFrontier = F' := ⟨_, rfl⟩
  rw [hF₄] at hR₄ hF₄lo hF₄hi
  have k₄ : ∀ q : Fin 256, 200 ≤ q.val → q ≠ sA → q ≠ evFrontier → x₄.regs q = x₃.regs q := hk₄
  -- b
  refine WP.seq ?_
  wram_call (stepRat_exec hw evB sB (by decide) (by decide) (by decide) x₄ (v := b) (l := l + d)
      (by rw [k₄ evB (by decide) (by decide) (by decide), r₃ evB (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide), x0_keep evB (by decide) (by decide), hb]) (hL.of_le (by omega)) (by omega)
      (by rw [k₄ evBeta (by decide) (by decide) (by decide), r₃ evBeta (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide), x0_beta]) hF₄ (hfit.of_le (by rw [htime]; omega)))
    with x₅ ⟨hz₅, hR₅, -, -, hF₅lo, hF₅hi, hm₅, hk₅⟩
  obtain ⟨F₅, hF₅⟩ : ∃ F', x₅.regs evFrontier = F' := ⟨_, rfl⟩
  rw [hF₅] at hR₅ hF₅lo hF₅hi
  have k₅ : ∀ q : Fin 256, 200 ≤ q.val → q ≠ sB → q ≠ evFrontier → x₅.regs q = x₄.regs q := hk₅
  -- d
  refine WP.seq ?_
  wram_call (stepRat_exec hw evD sD (by decide) (by decide) (by decide) x₅ (v := d) (l := l + d)
      (by rw [k₅ evD (by decide) (by decide) (by decide), k₄ evD (by decide) (by decide) (by decide),
        r₃ evD (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), x0_d])
      (hfit.of_le (by rw [htime]; omega)) hd2
      (by rw [k₅ evBeta (by decide) (by decide) (by decide), k₄ evBeta (by decide) (by decide) (by decide),
        r₃ evBeta (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), x0_beta]) hF₅
      (hfit.of_le (by rw [htime]; omega)))
    with x₆ ⟨hz₆, hR₆, -, -, hF₆lo, hF₆hi, hm₆, hk₆⟩
  obtain ⟨F₆, hF₆⟩ : ∃ F', x₆.regs evFrontier = F' := ⟨_, rfl⟩
  rw [hF₆] at hR₆ hF₆lo hF₆hi
  have k₆ : ∀ q : Fin 256, 200 ≤ q.val → q ≠ sD → q ≠ evFrontier → x₆.regs q = x₅.regs q := hk₆
  have r₆ : ∀ q : Fin 256, 200 ≤ q.val → q ≠ sT → q ≠ sPhi → q ≠ sZero → q ≠ sOne → q ≠ sA → q ≠ sB → q ≠ sD →
      q ≠ evFrontier → x₆.regs q = x₀.regs q := fun q h₀ h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ => by
    rw [k₆ q h₀ h₇ h₈, k₅ q h₀ h₆ h₈, k₄ q h₀ h₅ h₈, r₃ q h₀ h₁ h₂ h₃ h₄ h₈]
  -- the rationals in the memory of `x₆`
  have hA₆ : RatAt w x₆.mem F₃ (a : ℚ) F₆ :=
    ((hR₄.mono_mem fun a' ha' => by rw [hm₆ a' (by omega), hm₅ a' (by omega)]).mono (by omega))
  have hB₆ : RatAt w x₆.mem F₄ (b : ℚ) F₆ := (hR₅.mono_mem fun a' ha' => by rw [hm₆ a' (by omega)]).mono (by omega)
  have x6_sA : x₆.regs sA = F₃ := by rw [k₆ sA (by decide) (by decide) (by decide), k₅ sA (by decide) (by decide)
    (by decide), hz₄]
  have x6_sB : x₆.regs sB = F₄ := by rw [k₆ sB (by decide) (by decide) (by decide), hz₅]
  -- the powers
  refine WP.seq ?_
  wram_call (stepPow_exec hw x₆ (a := a) (b := b) (l := l) (d := d) (F := F₆) x6_sA x6_sB hA₆ hB₆ hal hbl
      (by rw [r₆ evD (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide), x0_d])
      (by rw [r₆ evBeta (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide), x0_beta])
      (by rw [r₆ evHalf (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide), x0_half]) hF₆ (hfit.of_le (by rw [htime]; omega)))
    with x₇ ⟨hpw₇, hVP₇, hVB₇, hF₇lo, hF₇hi, hm₇, hk₇⟩
  obtain ⟨F₇, hF₇⟩ : ∃ F', x₇.regs evFrontier = F' := ⟨_, rfl⟩
  rw [hF₇] at hVP₇ hVB₇ hF₇lo hF₇hi
  have k₇ : ∀ q : Fin 256, 200 ≤ q.val → q ≠ sPW → q ≠ evFrontier → x₇.regs q = x₆.regs q := hk₇
  have r₇ : ∀ q : Fin 256, 200 ≤ q.val → q ≠ sT → q ≠ sPhi → q ≠ sZero → q ≠ sOne → q ≠ sA → q ≠ sB → q ≠ sD →
      q ≠ sPW → q ≠ evFrontier → x₇.regs q = x₀.regs q := fun q h₀ h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ => by
    rw [k₇ q h₀ h₈ h₉, r₆ q h₀ h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₉]
  -- `d a^{d−1} b`
  have hD₇ : RatAt w x₇.mem F₅ (d : ℚ) F₇ := (hR₆.mono_mem fun a' ha' => by rw [hm₇ a' (by omega)]).mono (by omega)
  have x7_sD : x₇.regs sD = F₅ := by rw [k₇ sD (by decide) (by decide) (by decide), hz₆]
  refine WP.seq ?_
  wram_call (stepDBP_exec hw x₇ (a := a) (b := b) (l := l) (d := d) (F := F₇) hd hpw₇ x7_sD hD₇ hVB₇ hal hbl
      (by rw [r₇ evD (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide), x0_d])
      (by rw [r₇ kone (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide), x0_one])
      (by rw [r₇ evBeta (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide), x0_beta])
      (by rw [r₇ evHalf (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide), x0_half]) hF₇ (hfit.of_le (by rw [htime]; omega)))
    with x₈ ⟨hz₈, hR₈, hF₈lo, hF₈hi, hm₈, hk₈⟩
  obtain ⟨F₈, hF₈⟩ : ∃ F', x₈.regs evFrontier = F' := ⟨_, rfl⟩
  rw [hF₈] at hR₈ hF₈lo hF₈hi
  have k₈ : ∀ q : Fin 256, 200 ≤ q.val → q ≠ sDBP → q ≠ ta → q ≠ evFrontier → x₈.regs q = x₇.regs q := hk₈
  have x8_one : x₈.regs kone = 1 := by
    rw [k₈ kone (by decide) (by decide) (by decide) (by decide), r₇ kone (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), x0_one]
  have x8_zero : x₈.regs sZero = F₁ := by
    rw [k₈ sZero (by decide) (by decide) (by decide) (by decide), k₇ sZero (by decide) (by decide) (by decide),
      k₆ sZero (by decide) (by decide) (by decide), k₅ sZero (by decide) (by decide) (by decide),
      k₄ sZero (by decide) (by decide) (by decide), k₃ sZero (by decide) (by decide) (by decide), hz₂]
  have x8_sOne : x₈.regs sOne = F₂ := by
    rw [k₈ sOne (by decide) (by decide) (by decide) (by decide), k₇ sOne (by decide) (by decide) (by decide),
      k₆ sOne (by decide) (by decide) (by decide), k₅ sOne (by decide) (by decide) (by decide),
      k₄ sOne (by decide) (by decide) (by decide), hz₃]
  -- the two cells
  refine WP.seq ?_
  wram_call (stepDZ_exec (w := w) (if mode then sOne else sDBP) (by cases mode <;> decide)
      (by cases mode <;> decide) (by cases mode <;> decide) (by cases mode <;> decide) x₈ hF₈ x8_one
      (hfit.of_le (by rw [htime]; omega)))
    with x₉ ⟨hz₉, hc₉, hc₉', hF₉, hm₉, hk₉⟩
  have k₉ : ∀ q : Fin 256, 200 ≤ q.val → q ≠ sDZ → q ≠ ta → q ≠ evFrontier → x₉.regs q = x₈.regs q := hk₉
  have hsrc : x₈.regs (if mode then sOne else sDBP) = if mode then F₂ else F₇ := by
    cases mode
    · exact hz₈
    · exact x8_sOne
  rw [hsrc] at hc₉
  rw [x8_zero] at hc₉'
  -- the input structures in the memory of `x₉`
  have mem₉ : ∀ a' < F, x₉.mem a' = x.mem a' := fun a' ha' => by
    rw [hm₉ a' (by omega), hm₈ a' (by omega), hm₇ a' (by omega), hm₆ a' (by omega), hm₅ a' (by omega),
      hm₄ a' (by omega), hm₃ a' (by omega), hm₂ a' (by omega), hm₁ a' ha', x0_mem]
  have r₉ : ∀ q : Fin 256, 200 ≤ q.val → q ≠ sT → q ≠ sPhi → q ≠ sZero → q ≠ sOne → q ≠ sA → q ≠ sB → q ≠ sD →
      q ≠ sPW → q ≠ sDBP → q ≠ ta → q ≠ sDZ → q ≠ evFrontier → x₉.regs q = x₀.regs q :=
    fun q h₀ h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ => by
      rw [k₉ q h₀ h₁₁ h₁₀ h₁₂, k₈ q h₀ h₉ h₁₀ h₁₂, r₇ q h₀ h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₁₂]
  have x9_in : ∀ q : Fin 256, 240 ≤ q.val → q ≠ evFrontier → x₉.regs q = x₀.regs q := fun q h₀ h₁ =>
    r₉ q (by omega) (fin_ne_of_lt h₀ (by decide)) (fin_ne_of_lt h₀ (by decide)) (fin_ne_of_lt h₀ (by decide))
      (fin_ne_of_lt h₀ (by decide)) (fin_ne_of_lt h₀ (by decide)) (fin_ne_of_lt h₀ (by decide))
      (fin_ne_of_lt h₀ (by decide)) (fin_ne_of_lt h₀ (by decide)) (fin_ne_of_lt h₀ (by decide))
      (fin_ne_of_lt h₀ (by decide)) (fin_ne_of_lt h₀ (by decide)) h₁
  -- the values of the codes
  refine WP.seq ?_
  wram_call (stepK_exec hw x₉ (p := p) (m := m) (n := n) (d := d) (l := l) (F := F₈ + 2) (B := B) (c := c)
      (by rw [x9_in evPb (by decide) (by decide), x0_keep evPb (by decide) (by decide), hpb])
      (by rw [x9_in evPc (by decide) (by decide), x0_keep evPc (by decide) (by decide), hpc])
      ((hB.mono_mem fun a' ha' => mem₉ a' ha').mono (by omega))
      ((hc.mono_mem fun a' ha' => mem₉ a' ha').mono (by omega)) hcs hL
      (by rw [x9_in evD (by decide) (by decide), x0_d])
      (by rw [k₉ kone (by decide) (by decide) (by decide) (by decide), x8_one])
      (by rw [x9_in evBeta (by decide) (by decide), x0_beta]) hF₉ (hfit.of_le (by rw [htime]; omega))
      (hfit.of_le (by rw [htime]; omega)))
    with x₁₀ ⟨hz₁₀, hVK₁₀, hP₁₀, hM₁₀, hN₁₀, hF₁₀lo, hF₁₀hi, hm₁₀, hk₁₀⟩
  obtain ⟨F₁₀, hF₁₀⟩ : ∃ F', x₁₀.regs evFrontier = F' := ⟨_, rfl⟩
  rw [hF₁₀] at hVK₁₀ hF₁₀lo hF₁₀hi
  have k₁₀ : ∀ q : Fin 256, 200 ≤ q.val → q ≠ sK → q ≠ sP → q ≠ sM → q ≠ sN → q ≠ ta → q ≠ evFrontier →
      x₁₀.regs q = x₉.regs q := hk₁₀
  -- the structures in the memory of `x₁₀`
  have f₁ : ∀ a' < F₁, x₁₀.mem a' = x₁.mem a' := fun a' ha' => by
    rw [hm₁₀ a' (by omega), hm₉ a' (by omega), hm₈ a' (by omega), hm₇ a' (by omega), hm₆ a' (by omega),
      hm₅ a' (by omega), hm₄ a' (by omega), hm₃ a' (by omega), hm₂ a' ha']
  have f₂ : ∀ a' < F₂, x₁₀.mem a' = x₂.mem a' := fun a' ha' => by
    rw [hm₁₀ a' (by omega), hm₉ a' (by omega), hm₈ a' (by omega), hm₇ a' (by omega), hm₆ a' (by omega),
      hm₅ a' (by omega), hm₄ a' (by omega), hm₃ a' ha']
  have f₃ : ∀ a' < F₃, x₁₀.mem a' = x₃.mem a' := fun a' ha' => by
    rw [hm₁₀ a' (by omega), hm₉ a' (by omega), hm₈ a' (by omega), hm₇ a' (by omega), hm₆ a' (by omega),
      hm₅ a' (by omega), hm₄ a' ha']
  have f₇ : ∀ a' < F₇, x₁₀.mem a' = x₇.mem a' := fun a' ha' => by
    rw [hm₁₀ a' (by omega), hm₉ a' (by omega), hm₈ a' ha']
  have f₈ : ∀ a' < F₈, x₁₀.mem a' = x₈.mem a' := fun a' ha' => by
    rw [hm₁₀ a' (by omega), hm₉ a' ha']
  have mem₁₀ : ∀ a' < F, x₁₀.mem a' = x.mem a' := fun a' ha' => by rw [hm₁₀ a' (by omega), mem₉ a' ha']
  have hZ₁₀ : ZTabAt w x₁₀.mem T d F₁₀ := (hZT₁.mono_mem f₁).mono (by omega)
  have hR0₁₀ : RatAt w x₁₀.mem F₁ 0 F₁₀ := (hR₂.mono_mem f₂).mono (by omega)
  have hR1₁₀ : RatAt w x₁₀.mem F₂ 1 F₁₀ := (hR₃.mono_mem f₃).mono (by omega)
  have hDBP₁₀ : RatAt w x₁₀.mem F₇ ((d : ℚ) * ((a : ℚ) ^ (d - 1) * b)) F₁₀ := (hR₈.mono_mem f₈).mono (by omega)
  have hVP₁₀ : VecAt w x₁₀.mem F₆ (fun k : Fin d => (a : ℚ) ^ (k : ℕ)) F₁₀ :=
    vecAt_mono (hVP₇.mono_mem f₇) (by omega)
  have hVB₁₀ : VecAt w x₁₀.mem (F₆ + d + 1) (fun k : Fin d => (a : ℚ) ^ (k : ℕ) * b) F₁₀ :=
    vecAt_mono (hVB₇.mono_mem f₇) (by omega)
  have hVK : VecAt w x₁₀.mem (F₈ + 2) (fun j : Fin (p * (d * d)) => ((x₁₀.mem (PC + j) - 1 : ℕ) : ℚ)) F₁₀ := by
    have e : (fun j : Fin (p * (d * d)) => ((x₉.mem (PC + j) - 1 : ℕ) : ℚ)) =
        (fun j : Fin (p * (d * d)) => ((x₁₀.mem (PC + j) - 1 : ℕ) : ℚ)) := by
      funext j
      have hj : PC + (j : ℕ) < F := by have := hc.1; have := j.2; omega
      rw [mem₉ _ hj, mem₁₀ _ hj]
    rw [← e]; exact hVK₁₀
  have hDZ0 : RatAt w x₁₀.mem (x₁₀.mem F₈) (if mode then 1 else (d : ℚ) * ((a : ℚ) ^ (d - 1) * b)) F₁₀ := by
    rw [hm₁₀ F₈ (by omega), hc₉]
    cases mode
    · exact hDBP₁₀
    · exact hR1₁₀
  have hDZ1 : RatAt w x₁₀.mem (x₁₀.mem (F₈ + 1)) 0 F₁₀ := by rw [hm₁₀ (F₈ + 1) (by omega), hc₉']; exact hR0₁₀
  have x10_in : ∀ q : Fin 256, 240 ≤ q.val → q ≠ evFrontier → x₁₀.regs q = x₀.regs q := fun q h₀ h₁ => by
    rw [k₁₀ q (by omega) (fin_ne_of_lt h₀ (by decide)) (fin_ne_of_lt h₀ (by decide)) (fin_ne_of_lt h₀ (by decide))
      (fin_ne_of_lt h₀ (by decide)) (fin_ne_of_lt h₀ (by decide)) h₁, x9_in q h₀ h₁]
  have c29 : ∀ q : Fin 256, 200 ≤ q.val → q ≠ sZero → q ≠ sOne → q ≠ sA → q ≠ sB → q ≠ sD → q ≠ sPW →
      q ≠ sDBP → q ≠ ta → q ≠ sDZ → q ≠ sK → q ≠ sP → q ≠ sM → q ≠ sN → q ≠ evFrontier →
      x₁₀.regs q = x₁.regs q := fun q h₀ h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ h₁₃ h₁₄ => by
    rw [k₁₀ q h₀ h₁₀ h₁₁ h₁₂ h₁₃ h₈ h₁₄, k₉ q h₀ h₉ h₈ h₁₄, k₈ q h₀ h₇ h₈ h₁₄, k₇ q h₀ h₆ h₁₄, k₆ q h₀ h₅ h₁₄,
      k₅ q h₀ h₄ h₁₄, k₄ q h₀ h₃ h₁₄, k₃ q h₀ h₂ h₁₄, k₂ q h₀ h₁ h₁₄]
  have x10_phi : x₁₀.regs sPhi = d.totient := by
    rw [c29 sPhi (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hphi₁]
  have x10_T : x₁₀.regs sT = T := by
    rw [c29 sT (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hT]
  have x10_PW : x₁₀.regs sPW = F₆ := by
    rw [k₁₀ sPW (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      k₉ sPW (by decide) (by decide) (by decide) (by decide), k₈ sPW (by decide) (by decide) (by decide)
      (by decide), hpw₇]
  have x10_DZ : x₁₀.regs sDZ = F₈ := by
    rw [k₁₀ sDZ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hz₉]
  have x10_sOne : x₁₀.regs sOne = F₂ := by
    rw [k₁₀ sOne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      k₉ sOne (by decide) (by decide) (by decide) (by decide), x8_sOne]
  have x10_one : x₁₀.regs kone = 1 := by
    rw [k₁₀ kone (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      k₉ kone (by decide) (by decide) (by decide) (by decide), x8_one]
  -- the flat matrix
  refine WP.seq ?_
  wram_call (tabStage_exec mode hw x₁₀ (p := p) (m := m) (n := n) (d := d) (h := h) (l := l) (F := F₁₀) (a := a)
      (b := b) (PB := PB) (PY := PY) (PC := PC) (PW := F₆) (K := F₈ + 2) (DZ := F₈) (ONE := F₂) (T := T) hd
      (by rw [x10_in evD (by decide) (by decide), x0_d]) hP₁₀ hM₁₀ hN₁₀ x10_phi
      (by rw [x10_in evPb (by decide) (by decide), x0_keep evPb (by decide) (by decide), hpb])
      (by rw [x10_in evPy (by decide) (by decide), x0_keep evPy (by decide) (by decide), hpy])
      (by rw [x10_in evPc (by decide) (by decide), x0_keep evPc (by decide) (by decide), hpc])
      x10_PW hz₁₀ x10_DZ x10_sOne x10_T x10_one (by rw [x10_in evBeta (by decide) (by decide), x0_beta])
      (by rw [x10_in evHalf (by decide) (by decide), x0_half]) hF₁₀
      ((hB.mono_mem mem₁₀).mono (by omega)) ((hY.mono_mem mem₁₀).mono (by omega))
      ((hc.mono_mem mem₁₀).mono (by omega)) hcs hVP₁₀ hVB₁₀ hVK hDZ0 hDZ1 (by omega) hR1₁₀ hZ₁₀ hBs hYs hal hbl
      (hfit.of_le (by unfold EvDec.decBound; rw [htime]; omega)) (hfit.of_le (by rw [htime]; omega))
      (hfit.of_le (by rw [htime]; omega)) (hfit.of_le (by rw [htime]; omega)) (hfit.of_le (by rw [htime]; omega))
      (hfit.of_le (by rw [htime]; omega)) (hfit.of_le (by rw [htime]; omega)) (hfit.of_le (by rw [htime]; omega))
      (hfit.of_le (by rw [htime]; omega)))
    with x₁₁ ⟨hE₁₁, hEm₁₁, hEb₁₁, hF₁₁lo, hF₁₁hi, hm₁₁, hk₁₁⟩
  obtain ⟨F₁₁, hF₁₁⟩ : ∃ F', x₁₁.regs evFrontier = F' := ⟨_, rfl⟩
  rw [hF₁₁] at hEm₁₁ hF₁₁lo hF₁₁hi
  have k₁₁ : ∀ q : Fin 256, 200 ≤ q.val → q ≠ sE → q ≠ ta → q ≠ sNum → q ≠ evFrontier →
      x₁₁.regs q = x₁₀.regs q := hk₁₁
  -- the block regular representation
  wram_call (stepReg_exec hw x₁₁ (d := d) (F := F₁₁) hd
      (by rw [k₁₁ sT (by decide) (by decide) (by decide) (by decide) (by decide), x10_T]) hE₁₁
      ((hZ₁₀.mono_mem hm₁₁).mono (by omega)) hEm₁₁ hEb₁₁
      (by rw [k₁₁ evBeta (by decide) (by decide) (by decide) (by decide) (by decide),
        x10_in evBeta (by decide) (by decide), x0_beta])
      (by rw [k₁₁ evHalf (by decide) (by decide) (by decide) (by decide) (by decide),
        x10_in evHalf (by decide) (by decide), x0_half]) hF₁₁ (hfit.of_le (by rw [htime]; omega)))
    with x₁₂ ⟨hres₁₂, hM₁₂, hphi₁₂, hF₁₂lo, hF₁₂hi, hm₁₂, hk₁₂⟩
  have k₁₂ : ∀ q : Fin 256, 200 ≤ q.val → q ≠ evRes → q ≠ evFrontier → q ≠ evPhi → x₁₂.regs q = x₁₁.regs q := hk₁₂
  have fin_in : ∀ q : Fin 256, 240 ≤ q.val → q ≠ evRes → q ≠ evFrontier → q ≠ evPhi → x₁₂.regs q = x.regs q :=
    fun q h₀ h₁ h₂ h₃ => by
      rw [k₁₂ q (by omega) h₁ h₂ h₃, k₁₁ q (by omega) (fin_ne_of_lt h₀ (by decide)) (fin_ne_of_lt h₀ (by decide))
        (fin_ne_of_lt h₀ (by decide)) h₂, x10_in q h₀ h₂, x0_keep q (fin_ne_of_lt h₀ (by decide))
        (fin_ne_of_lt h₀ (by decide))]
  refine ⟨by rw [htime]; omega, ?_, ?_, by omega, by rw [htime]; omega, fun a' ha' => ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · rw [hres₁₂]
    exact (fmatAt_blockRegRep_iff _).mpr hM₁₂
  · rw [hphi₁₂, k₁₁ sPhi (by decide) (by decide) (by decide) (by decide) (by decide), x10_phi]
  · rw [hm₁₂ a' (by omega), hm₁₁ a' (by omega), mem₁₀ a' ha']
  · rw [fin_in evBeta (by decide) (by decide) (by decide) (by decide), hbeta]
  · rw [fin_in evHalf (by decide) (by decide) (by decide) (by decide), hhalf]
  · rw [fin_in evPb (by decide) (by decide) (by decide) (by decide), hpb]
  · rw [fin_in evD (by decide) (by decide) (by decide) (by decide), hdr]
  · rw [fin_in evPy (by decide) (by decide) (by decide) (by decide), hpy]
  · rw [fin_in evPc (by decide) (by decide) (by decide) (by decide), hpc]
  · rw [fin_in evA (by decide) (by decide) (by decide) (by decide), ha]
  · rw [fin_in evB (by decide) (by decide) (by decide) (by decide), hb]

/-! ### Monotonicity -/

/-- `numTerms` is monotone. -/
theorem numTerms_mono (mode : Bool) {p p' d d' : ℕ} (hp : p ≤ p') (hd : d ≤ d') :
    numTerms mode p d ≤ numTerms mode p' d' := by
  cases mode
  · exact Nat.mul_le_mul (Nat.mul_le_mul hp hd) hd
  · exact Nat.mul_le_mul hp hd

/-- `facBits` is monotone. -/
theorem facBits_mono {d d' h h' l l' : ℕ} (hd : d ≤ d') (hh : h ≤ h') (hl : l ≤ l') :
    facBits d h l ≤ facBits d' h' l' := by
  unfold facBits powBits
  have := Nat.mul_le_mul (show d + 1 ≤ d' + 1 by omega) hl
  omega

/-- `zetaBits` is monotone. -/
theorem zetaBits_mono {d d' : ℕ} (hd : d ≤ d') : zetaBits d ≤ zetaBits d' := by
  unfold zetaBits; gcongr

/-- `bitsE` is monotone. -/
theorem bitsE_mono {N N' d d' h h' l l' : ℕ} (hN : N ≤ N') (hd : d ≤ d') (hh : h ≤ h') (hl : l ≤ l') :
    bitsE N d h l ≤ bitsE N' d' h' l' := by
  have h₁ := facBits_mono hd hh hl
  have h₂ := zetaBits_mono hd
  unfold bitsE; gcongr

/-- **`EvW.time` is monotone.** -/
theorem time_mono (mode : Bool) {p m n d h l p' m' n' d' h' l' : ℕ} (hp : p ≤ p') (hm : m ≤ m') (hn : n ≤ n')
    (hd : d ≤ d') (hh : h ≤ h') (hl : l ≤ l') : time mode p m n d h l ≤ time mode p' m' n' d' h' l' := by
  have hN := numTerms_mono mode hp hd
  have hF := facBits_mono hd hh hl
  have hZ := zetaBits_mono hd
  have hE := bitsE_mono hN hd hh hl
  have hdb : dbpBits d l ≤ dbpBits d' l' := by
    unfold dbpBits powBits; have := Nat.mul_le_mul (show d + 1 ≤ d' + 1 by omega) hl; omega
  have hmd : m * d ≤ m' * d' := Nat.mul_le_mul hm hd
  have hnd : n * d ≤ n' * d' := Nat.mul_le_mul hn hd
  have c₁ := CycFieldW.time_mono hd
  have c₂ : RatOfWordW.time (l + d) + RatOfWordW.alloc (l + d) ≤ RatOfWordW.time (l' + d') +
      RatOfWordW.alloc (l' + d') := by unfold RatOfWordW.time RatOfWordW.alloc; omega
  have c₃ := PowW.time_mono hd hl
  have c₄ := PowW.alloc_mono hd hl
  have c₅ := PowW.ratMul_time_mono' hdb hdb
  have c₆ := PowW.ratMul_alloc_mono' hdb hdb
  have hq : p * (d * d) ≤ p' * (d' * d') := Nat.mul_le_mul hp (Nat.mul_le_mul hd hd)
  have c₇ := KTabW.time_mono hq hl
  have c₈ := KTabW.alloc_mono hq hl
  have c₉ : tabTimeD (m * d) (n * d) (numTerms mode p d) d (facBits d h l) (zetaBits d) 80 ≤
      tabTimeD (m' * d') (n' * d') (numTerms mode p' d') d' (facBits d' h' l') (zetaBits d') 80 := by
    have := TabW.sumProd_time_mono (Td := 80) hN hd hF hZ le_rfl
    unfold tabTimeD; gcongr
  have c₁₀ : tabAllocD (m * d) (n * d) (numTerms mode p d) d (facBits d h l) (zetaBits d) ≤
      tabAllocD (m' * d') (n' * d') (numTerms mode p' d') d' (facBits d' h' l') (zetaBits d') := by
    have := TabW.sumProd_alloc_mono hN hd hF hZ
    unfold tabAllocD; gcongr
  have c₁₁ := RegRepW.time_mono hmd hnd hd hE
  have c₁₂ := RegRepW.alloc_mono hmd hnd hd hE
  have c₁₃ : m * d * (n * d) ≤ m' * d' * (n' * d') := Nat.mul_le_mul hmd hnd
  have c₁₄ : p * d * d ≤ p' * d' * d' := Nat.mul_le_mul (Nat.mul_le_mul hp hd) hd
  have c₁₅ : d * (d * d) ≤ d' * (d' * d') := Nat.mul_le_mul hd (Nat.mul_le_mul hd hd)
  unfold time
  omega

end EvW

end ShortestVectorLIP.WordRAM.IqsW
