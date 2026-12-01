import ShortestVectorLIP.WordRAM.IQS.IqsTop

/-!
# [IQS18] on the word RAM: the cost of the shrunk-subspace oracle and its contract

This module puts the costs of `IqsTopW.program S I P` (`IqsTop.lean`) in closed form and packages the program as a
`ShrunkSubspaceCode` of `Algorithm.iqsShrunkSubspaceOracle`, for codes `S : MainLoopSpec` of the main loop of
[IQS18] Thm. 1.5, `I : IncRankSpec` of the rank increment and `P : ProjOutSpec` of the projector. It proves no numbered
lemma of the paper.

## The closed form

With `u = s + 1`, `s = intMatFamilySize A`, and `iqsRoundBits s + 1 ≤ 257 u¹³`, the parts of `time + alloc` are bounded
by monomials in `u`: `42 u³` (the padded families), `40072 · 4 · 257³ u⁴⁶` (the blow-up matrix of the last step),
`I.C · 2^(eMN + eD + eD') · 257^eB · u^(eP + eMN + eD + 13 eB)` (the rank increment, `IncRankSpec.time_le` at
`p, m, n ≤ s`, `d ≤ s + 1`, `d' = 1`, `k = 0`), `44 u³` (the slices), `P.C · 257^eB · u^(eN + 2 eL + 13 eB)` (the
projector, `|L| ≤ s (s + 1)`) and `S.C u^e` (the main loop). So

`time S I P s + alloc S I P s ≤ topK S I P · u^(topE S I P)` (`time_add_alloc_le`),

`topE = max (max 46 S.e) (max (eP + eMN + eD + 13 eB) (eN + 2 eL + 13 eB))` and
`topK = 3 · 10¹² + 2 S.C + 2 I.C 2^(eMN + eD + eD') 257^eB + 2 P.C 257^eB`. For
`c = topC S I P = max topE (⌊log₂ topK⌋ + 2)`, `topK < 2^c ≤ c^c` and `topE ≤ c`, so the bound is at most
`citedPolyBound c s = (c u)^c` (`time_add_alloc_le_cited`).

## Main results

* `IqsTopW.time_add_alloc_le`, `IqsTopW.time_add_alloc_le_cited`, `IqsTopW.citedRun`;
* `iqsShrunkSubspaceCode S I P : ShrunkSubspaceCode Algorithm.iqsShrunkSubspaceOracle`, with `c = topC S I P`; its
  `run_size` is `Algorithm.iqsShrunkSubspaceOracle_run_size` (constant `8 ≤ c`).
-/

namespace ShortestVectorLIP.WordRAM.IqsW

open Cslib.WordRAM Cslib.WordRAM.Multiword ShortestVectorLIP.WordRAM ShortestVectorLIP.ShrunkSubspace

namespace IqsTopW

/-! ### The parts -/

/-- `iqsRoundBits s + 1 ≤ 257 (s + 1)^13`. -/
theorem roundBits_succ_le (s : ℕ) : iqsRoundBits s + 1 ≤ 257 * (s + 1) ^ 13 := by
  unfold iqsRoundBits
  have : 1 ≤ (s + 1) ^ 13 := Nat.one_le_pow _ _ (Nat.succ_pos s)
  omega

/-- `s (s + 1) + 1 ≤ (s + 1)^2`. -/
theorem mul_succ_add_one_le (s : ℕ) : s * (s + 1) + 1 ≤ (s + 1) ^ 2 := by nlinarith

/-- The padded family. -/
theorem pad_time_le (s : ℕ) : PadFamW.time s s s ≤ 42 * (s + 1) ^ 3 := by
  have h := PadFamW.time_le s s s
  have h2 : (s + 1) * (s * s + 1) ≤ (s + 1) ^ 3 := by
    have : s * s + 1 ≤ (s + 1) ^ 2 := by nlinarith
    calc (s + 1) * (s * s + 1) ≤ (s + 1) * (s + 1) ^ 2 := Nat.mul_le_mul_left _ this
      _ = (s + 1) ^ 3 := by ring
  omega

/-- The cells of the padded family. -/
theorem pad_alloc_le (s : ℕ) : PadFamW.alloc s s s ≤ 11 * (s + 1) ^ 3 := by
  have h := PadFamW.alloc_le s s s
  have h2 : (s + 1) * (s * s + 1) ≤ (s + 1) ^ 3 := by
    have : s * s + 1 ≤ (s + 1) ^ 2 := by nlinarith
    calc (s + 1) * (s * s + 1) ≤ (s + 1) * (s + 1) ^ 2 := Nat.mul_le_mul_left _ this
      _ = (s + 1) ^ 3 := by ring
  omega

/-- The blow-up matrix of the last step. -/
theorem blowup_time_le (s : ℕ) :
    BlowupMatW.time s s s (s + 1) (iqsRoundBits s) (iqsRoundBits s) ≤ 40072 * 4 * 257 ^ 3 * (s + 1) ^ 46 := by
  have h := BlowupMatW.time_le s s s (s + 1) (iqsRoundBits s) (iqsRoundBits s)
  have hβ := roundBits_succ_le s
  have h2 : s + 1 + 1 ≤ 2 * (s + 1) := by omega
  calc _ ≤ _ := h
    _ ≤ 40072 * ((s + 1) ^ 3 * (s + 1) * (s + 1) * (2 * (s + 1)) ^ 2) * (257 * (s + 1) ^ 13) *
        (257 * (s + 1) ^ 13) ^ 2 := by gcongr
    _ = 40072 * 4 * 257 ^ 3 * (s + 1) ^ 46 := by ring

/-- The cells of the blow-up matrix of the last step. -/
theorem blowup_alloc_le (s : ℕ) :
    BlowupMatW.alloc s s s (s + 1) (iqsRoundBits s) (iqsRoundBits s) ≤ 908 * 4 * 257 ^ 2 * (s + 1) ^ 33 := by
  have h := BlowupMatW.alloc_le s s s (s + 1) (iqsRoundBits s) (iqsRoundBits s)
  have hβ := roundBits_succ_le s
  have h2 : s + 1 + 1 ≤ 2 * (s + 1) := by omega
  calc _ ≤ _ := h
    _ ≤ 908 * ((s + 1) ^ 3 * (s + 1) * (s + 1) * (2 * (s + 1)) ^ 2) * (257 * (s + 1) ^ 13) *
        (257 * (s + 1) ^ 13) := by gcongr
    _ = 908 * 4 * 257 ^ 2 * (s + 1) ^ 33 := by ring

/-- The constant of the rank increment in the closed form. -/
def incK (I : IncRankSpec) : ℕ := I.C * 2 ^ (I.eMN + I.eD + I.eDp) * 257 ^ I.eB

/-- The exponent of the rank increment in the closed form. -/
def incE (I : IncRankSpec) : ℕ := I.eP + I.eMN + I.eD + 13 * I.eB

/-- The rank increment of the last step. -/
theorem incRank_le (I : IncRankSpec) (s : ℕ) :
    I.time s s s (s + 1) 1 0 (iqsRoundBits s) ≤ incK I * (s + 1) ^ incE I := by
  have h := I.time_le s s s (s + 1) 1 0 (iqsRoundBits s)
  have hβ := roundBits_succ_le s
  have h1 : s + s + 1 ≤ 2 * (s + 1) := by omega
  have h2 : s + 1 + 1 ≤ 2 * (s + 1) := by omega
  calc _ ≤ _ := h
    _ ≤ I.C * (s + 1) ^ I.eP * (2 * (s + 1)) ^ I.eMN * (2 * (s + 1)) ^ I.eD * 2 ^ I.eDp * 1 ^ I.eK *
        (257 * (s + 1) ^ 13) ^ I.eB := by gcongr
    _ = incK I * (s + 1) ^ incE I := by unfold incK incE; simp only [mul_pow, one_pow, ← pow_mul, pow_add]; ring

/-- The slices. -/
theorem slice_time_le (s : ℕ) : SliceW.time (s * (s + 1)) s ≤ 44 * (s + 1) ^ 3 := by
  have h := SliceW.time_le (s * (s + 1)) s
  have h2 : (s * (s + 1) + 1) * (s + 1) ≤ (s + 1) ^ 3 := by
    calc (s * (s + 1) + 1) * (s + 1) ≤ (s + 1) ^ 2 * (s + 1) := Nat.mul_le_mul_right _ (mul_succ_add_one_le s)
      _ = (s + 1) ^ 3 := by ring
  omega

/-- The cells of the slices. -/
theorem slice_alloc_le (s : ℕ) : SliceW.alloc (s * (s + 1)) s ≤ 4 * (s + 1) ^ 3 := by
  have h := SliceW.alloc_le (s * (s + 1)) s
  have h2 : (s * (s + 1) + 1) * (s + 1) ≤ (s + 1) ^ 3 := by
    calc (s * (s + 1) + 1) * (s + 1) ≤ (s + 1) ^ 2 * (s + 1) := Nat.mul_le_mul_right _ (mul_succ_add_one_le s)
      _ = (s + 1) ^ 3 := by ring
  omega

/-- The constant of the projector in the closed form. -/
def projK (P : ProjOutSpec) : ℕ := P.C * 257 ^ P.eB

/-- The exponent of the projector in the closed form. -/
def projE (P : ProjOutSpec) : ℕ := P.eN + 2 * P.eL + 13 * P.eB

/-- The projector. -/
theorem proj_time_le (P : ProjOutSpec) (s : ℕ) :
    P.time s (s * (s + 1)) (iqsRoundBits s) ≤ projK P * (s + 1) ^ projE P := by
  have h := P.time_le s (s * (s + 1)) (iqsRoundBits s)
  have hβ := roundBits_succ_le s
  have h2 := mul_succ_add_one_le s
  calc _ ≤ _ := h
    _ ≤ P.C * (s + 1) ^ P.eN * ((s + 1) ^ 2) ^ P.eL * (257 * (s + 1) ^ 13) ^ P.eB := by gcongr
    _ = projK P * (s + 1) ^ projE P := by unfold projK projE; simp only [mul_pow, ← pow_mul, pow_add]; ring

/-- The cells of the projector. -/
theorem proj_alloc_le (P : ProjOutSpec) (s : ℕ) :
    P.alloc s (s * (s + 1)) (iqsRoundBits s) ≤ projK P * (s + 1) ^ projE P := by
  have h := P.alloc_le s (s * (s + 1)) (iqsRoundBits s)
  have hβ := roundBits_succ_le s
  have h2 := mul_succ_add_one_le s
  calc _ ≤ _ := h
    _ ≤ P.C * (s + 1) ^ P.eN * ((s + 1) ^ 2) ^ P.eL * (257 * (s + 1) ^ 13) ^ P.eB := by gcongr
    _ = projK P * (s + 1) ^ projE P := by unfold projK projE; simp only [mul_pow, ← pow_mul, pow_add]; ring

/-! ### The closed form -/

/-- **The exponent of the closed form.** -/
def topE (S : MainLoopSpec) (I : IncRankSpec) (P : ProjOutSpec) : ℕ := max (max 46 S.e) (max (incE I) (projE P))

/-- **The constant of the closed form.** -/
def topK (S : MainLoopSpec) (I : IncRankSpec) (P : ProjOutSpec) : ℕ :=
  3000000000000 + 2 * S.C + 2 * incK I + 2 * projK P

/-- **The closed form of the oracle**: `time + alloc ≤ topK · (s + 1)^topE`. -/
theorem time_add_alloc_le (S : MainLoopSpec) (I : IncRankSpec) (P : ProjOutSpec) (s : ℕ) :
    time S I P s + alloc S I P s ≤ topK S I P * (s + 1) ^ topE S I P := by
  have hu : 1 ≤ s + 1 := Nat.succ_pos s
  have hE : 46 ≤ topE S I P ∧ S.e ≤ topE S I P ∧ incE I ≤ topE S I P ∧ projE P ≤ topE S I P := by
    unfold topE; omega
  obtain ⟨X, hX⟩ : ∃ X, (s + 1) ^ topE S I P = X := ⟨_, rfl⟩
  have pw : ∀ {a : ℕ}, a ≤ topE S I P → (s + 1) ^ a ≤ X := fun h => hX ▸ Nat.pow_le_pow_right hu h
  have d1 : PadFamW.time s s s ≤ 42 * X := (pad_time_le s).trans (Nat.mul_le_mul_left _ (pw (by omega)))
  have d2 : PadFamW.alloc s s s ≤ 11 * X := (pad_alloc_le s).trans (Nat.mul_le_mul_left _ (pw (by omega)))
  have d3 : BlowupMatW.time s s s (s + 1) (iqsRoundBits s) (iqsRoundBits s) ≤ 40072 * 4 * 257 ^ 3 * X :=
    (blowup_time_le s).trans (Nat.mul_le_mul_left _ (pw hE.1))
  have d4 : BlowupMatW.alloc s s s (s + 1) (iqsRoundBits s) (iqsRoundBits s) ≤ 908 * 4 * 257 ^ 2 * X :=
    (blowup_alloc_le s).trans (Nat.mul_le_mul_left _ (pw (by omega)))
  have d5 : I.time s s s (s + 1) 1 0 (iqsRoundBits s) ≤ incK I * X :=
    (incRank_le I s).trans (Nat.mul_le_mul_left _ (pw hE.2.2.1))
  have d6 : SliceW.time (s * (s + 1)) s ≤ 44 * X := (slice_time_le s).trans (Nat.mul_le_mul_left _ (pw (by omega)))
  have d7 : SliceW.alloc (s * (s + 1)) s ≤ 4 * X := (slice_alloc_le s).trans (Nat.mul_le_mul_left _ (pw (by omega)))
  have d8 : P.time s (s * (s + 1)) (iqsRoundBits s) ≤ projK P * X :=
    (proj_time_le P s).trans (Nat.mul_le_mul_left _ (pw hE.2.2.2))
  have d9 : P.alloc s (s * (s + 1)) (iqsRoundBits s) ≤ projK P * X :=
    (proj_alloc_le P s).trans (Nat.mul_le_mul_left _ (pw hE.2.2.2))
  have d10 : S.time s ≤ S.C * X := (S.time_le s).trans (Nat.mul_le_mul_left _ (pw hE.2.1))
  have d11 : s * (s + 1) + 2 ≤ 3 * X := by
    have := mul_succ_add_one_le s
    have := pw (a := 2) (by omega)
    omega
  have d0 : 1 ≤ X := hX ▸ Nat.one_le_pow _ _ hu
  have hK : topK S I P * X = 3000000000000 * X + 2 * (S.C * X) + 2 * (incK I * X) + 2 * (projK P * X) := by
    unfold topK; ring
  rw [hX, hK]
  unfold time alloc FinalStepW.time FinalStepW.alloc FinalStepW.frontTime FinalStepW.frontAlloc FinalStepW.backTime
    FinalStepW.backAlloc
  omega

/-- **The constant of the contract**: `c = max topE (⌊log₂ topK⌋ + 2)`. -/
def topC (S : MainLoopSpec) (I : IncRankSpec) (P : ProjOutSpec) : ℕ :=
  max (topE S I P) (Nat.log 2 (topK S I P) + 2)

/-- A monomial `K (s + 1)^E` is at most `citedPolyBound c s` for `E ≤ c`, `K < 2^c` and `2 ≤ c`. -/
theorem monomial_le_cited {K E c s : ℕ} (hE : E ≤ c) (hK : K < 2 ^ c) (hc : 2 ≤ c) :
    K * (s + 1) ^ E ≤ citedPolyBound c s := by
  unfold citedPolyBound
  rw [mul_pow]
  exact Nat.mul_le_mul (hK.le.trans (Nat.pow_le_pow_left hc c)) (Nat.pow_le_pow_right (Nat.succ_pos s) hE)

/-- **The cited form**: `time + alloc ≤ citedPolyBound (topC S I P) s`. -/
theorem time_add_alloc_le_cited (S : MainLoopSpec) (I : IncRankSpec) (P : ProjOutSpec) (s : ℕ) :
    time S I P s + alloc S I P s ≤ citedPolyBound (topC S I P) s := by
  refine (time_add_alloc_le S I P s).trans (monomial_le_cited (le_max_left _ _) ?_ ?_)
  · calc topK S I P < 2 ^ (Nat.log 2 (topK S I P) + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
      _ ≤ 2 ^ topC S I P := Nat.pow_le_pow_right (by norm_num) (by unfold topC; omega)
  · unfold topC; omega

/-- `8 ≤ topC S I P`, the constant of the output size. -/
theorem eight_le_topC (S : MainLoopSpec) (I : IncRankSpec) (P : ProjOutSpec) : 8 ≤ topC S I P := by
  unfold topC topE; omega

/-- **The contract** `ShrunkSubspaceCode.exec`: `CitedRun` within `citedPolyBound (topC S I P) s` instructions,
`s = intMatFamilySize A`. -/
theorem citedRun (S : MainLoopSpec) (I : IncRankSpec) (P : ProjOutSpec) {w : ℕ} (x : Data 768) {p m n f : ℕ}
    {A : Fin p → Matrix (Fin m) (Fin n) ℤ} (hw : 2 ≤ w) (hbeta : x.regs beta = radix w)
    (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f) (hA : IntMatFamilyAt w x.mem (x.regs pa) A f)
    (hfit : Fits w (f + citedPolyBound (topC S I P) (intMatFamilySize A))) :
    CitedRun w (program S I P) x frontier [pa, beta, half] f (citedPolyBound (topC S I P) (intMatFamilySize A))
      fun y => MatAt w y.mem (y.regs res) (Algorithm.iqsShrunkSubspaceOracle.run A) (y.regs frontier) := by
  have hc := time_add_alloc_le_cited S I P (intMatFamilySize A)
  obtain ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := exec S I P hw x hbeta hhalf hf hA (hfit.of_le (by omega))
  refine ⟨y, hy.mono (by omega), h₁, h₂, by omega, h₄, fun i hi => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl
  · exact h₅
  · rw [h₆, hbeta]
  · rw [h₇, hhalf]

end IqsTopW

/-! ### The code of the oracle -/

/-- **The shrunk-subspace oracle of [IQS18] on the word RAM**, for codes `S` of the main loop, `I` of the rank increment
and `P` of the projector: `IqsTopW.program S I P` computes `Algorithm.iqsShrunkSubspaceOracle.run` within
`citedPolyBound (topC S I P) (intMatFamilySize A)` instructions. -/
def iqsShrunkSubspaceCode (S : MainLoopSpec) (I : IncRankSpec) (P : ProjOutSpec) :
    ShrunkSubspaceCode Algorithm.iqsShrunkSubspaceOracle where
  r := 768
  code := IqsTopW.program S I P
  pa := IqsTopW.pa
  beta := IqsTopW.beta
  half := IqsTopW.half
  frontier := IqsTopW.frontier
  res := IqsTopW.res
  roles_nodup := by decide
  c := IqsTopW.topC S I P
  run_size A :=
    (Algorithm.iqsShrunkSubspaceOracle_run_size A).trans (citedPolyBound_mono (IqsTopW.eight_le_topC S I P) le_rfl)
  exec := fun x _ _ _ _ _ hw hbeta hhalf hf hA hfit => IqsTopW.citedRun S I P x hw hbeta hhalf hf hA hfit

end ShortestVectorLIP.WordRAM.IqsW
