import ShortestVectorLIP.WordRAM.KL90.RadQuotWStart2

/-!
# [KL90] stage W9 on the word RAM: the transition code of RadQ

The start transition `radStart O sf (S, K)` of the coroutine `radCo O sf`
(`Algorithm/KL90/RadQuot.lean`) assembled from the prefix and the two branches
(`RadQuotWStart.lean`, `RadQuotWStart2.lean`), and the transition code of RadQ for the generic
driver (`WordRAM/Machine/GDriver.lean`) with the resume transition of `RadQuotWResume.lean`. No
result of the paper is proved here.

## Main definitions and results

* `RadW.startCode C R Z F`: the prefix, then `trivCode` if `ψ(K) = 1` and `zzfCode; factCode`
  otherwise; `RadW.start_exec`: the contract `exec_start` with the bound `startTime C R Z F S K`.
* `RadW.radTrans C R Z F D : GTransitionCode (radRep D) (radCo O sf)` and
  `RadW.codeData_radTrans` (proof `rfl`): **the code part does not depend on the degree `D`**.
-/

namespace ShortestVectorLIP.WordRAM.KL90W

open Cslib.WordRAM Cslib.WordRAM.Multiword
open ShortestVectorLIP.WordRAM
open Algorithm Algorithm.KL90

namespace RadW

variable {O : MembershipOracle} {sf : SocleFactorsFn}

section Start

variable (C : MembershipCode O) (R : RadImagesCodeW O) (Z : CentralizerCodeW O)
  (F : SocleFactorsCodeW O sf)

/-- **The start transition** `radStart O sf (S, K)`. -/
def startCode : Code .standard (32 + radK C R Z F) := ram[
  ⟪prefixCode C R Z F⟫;
  if fl = one then [ ⟪trivCode C R Z F⟫ ] else [ ⟪zzfCode C R Z F⟫; ⟪factCode C R Z F⟫ ] ]

/-- **The instruction bound of the start transition** from the request `(S, K)` (it also bounds
the allocation): the prefix, both branches, and the scratch of the factor search. -/
def startTime {D : ℕ} (S K : List (Equiv.Perm (Fin D))) : ℕ :=
  preTime C R D S.length K.length + preAlloc C R D S.length K.length + TrivBW.time D K.length +
    trivTime C D S.length + trivAlloc C D S.length + zzfTime Z F S K +
    factTime C D (factLen (sf D (radC O S K))) (radC O S K).length (radPsiK O S K).length +
    factAlloc D (radC O S K).length (radPsiK O S K).length +
    FactFunW.scratch C D (factLen (sf D (radC O S K))) + 10

set_option maxHeartbeats 8000000 in
/-- **The start transition** (the contract `exec_start` of a `GTransitionCode`): from the request
`(S, K)` at `pa` and the environment cell `D` at `env`, the code writes the outcome
`radStart O sf (S, K)` (`GYieldAt`) at `res` within `startTime C R Z F S K` instructions. -/
theorem start_exec {w : ℕ} (x : Data (32 + radK C R Z F)) {D f : ℕ}
    {S K : List (Equiv.Perm (Fin D))} (hw : 2 ≤ w) (hbeta : x.regs beta = radix w)
    (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (henv : (solEnvRep D).At w x.mem (x.regs env) () f)
    (hreq : (radReqRep D).At w x.mem (x.regs pa) (S, K) f)
    (hfit : Fits w (f + startTime C R Z F S K)) :
    CitedRun w (startCode C R Z F) x frontier [env, beta, half] f (startTime C R Z F S K)
      fun y => GYieldAt (radRep D) (radStateRep D) w y.mem (y.regs res)
        ((radCo O sf).start (S, K)) (y.regs frontier) := by
  have hT : startTime C R Z F S K =
      preTime C R D S.length K.length + preAlloc C R D S.length K.length +
        TrivBW.time D K.length + trivTime C D S.length + trivAlloc C D S.length + zzfTime Z F S K +
        factTime C D (factLen (sf D (radC O S K))) (radC O S K).length (radPsiK O S K).length +
        factAlloc D (radC O S K).length (radPsiK O S K).length +
        FactFunW.scratch C D (factLen (sf D (radC O S K))) + 10 := rfl
  have hzz : zzfTime Z F S K = zzfAlloc Z F S K + 30 := rfl
  obtain ⟨y₁, hy₁, hfl, hone, hzero, hnn, henv₁, hbeta₁, hhalf₁, hlo₁, hhi₁, hm₁, hS₁, hK₁, hT₁,
    hY₁⟩ := prefix_exec C R Z F hw x hbeta hhalf hf henv hreq (hfit.of_le (by omega))
  obtain ⟨F₁, hF₁⟩ : ∃ v, y₁.regs frontier = v := ⟨_, rfl⟩
  rw [hF₁] at hlo₁ hhi₁ hS₁ hK₁ hT₁ hY₁
  have hst : (radCo O sf).start (S, K) = radStart O sf (S, K) := rfl
  unfold CitedRun startCode
  refine WP.exists_execWithin ?_
  refine WP.seq (WP.of_execWithin hy₁ ?_)
  by_cases htr : trivB (radPsiK O S K) = true
  · -- `ψ(K) = 1`
    rw [ite_eq_left htr] at hfl
    wram_exec [hfl, hone]
    obtain ⟨y₂, hy₂, hout₂, hlo₂, hhi₂, hm₂, hk₂⟩ :=
      triv_exec C R Z F hw y₁ hbeta₁ hhalf₁ hF₁ hone hnn hS₁ hT₁ (hfit.of_le (by omega))
    refine WP.of_execWithin hy₂ ?_
    refine ⟨by omega, ?_, by omega, by omega, fun a ha => ?_, fun q hq => ?_⟩
    · rw [hst]
      unfold radStart
      rw [ite_eq_left htr]
      exact hout₂
    · rw [hm₂ a (by omega), hm₁ a ha]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · rw [hk₂ _ (by simp) (by simp) (by simp) (by simp) (by simp)]; exact henv₁
      · rw [hk₂ _ (by simp) (by simp) (by simp) (by simp) (by simp), hbeta₁, hbeta]
      · rw [hk₂ _ (by simp) (by simp) (by simp) (by simp) (by simp), hhalf₁, hhalf]
  · -- the main branch
    rw [ite_eq_right htr] at hfl
    wram_exec [hfl, hone]
    obtain ⟨y₂, hy₂, hC₂, hF₂, hlo₂, hhi₂, hm₂, hk₂⟩ :=
      zzf_exec C R Z F hw y₁ hbeta₁ hhalf₁ hF₁ hnn hT₁ hY₁ (hfit.of_le (by omega))
    refine WP.of_execWithin hy₂ ?_
    obtain ⟨F₂, hF₂'⟩ : ∃ v, y₂.regs frontier = v := ⟨_, rfl⟩
    rw [hF₂'] at hC₂ hF₂ hlo₂ hhi₂
    have m₂ : ∀ a < F₁, y₂.mem a = y₁.mem a := hm₂
    have k₂ : ∀ q : Fin (32 + radK C R Z F), q.val < 32 → q ≠ pCY → q ≠ pC → q ≠ pF →
        q ≠ frontier → y₂.regs q = y₁.regs q := hk₂
    obtain ⟨y₃, hy₃, hout₃, hlo₃, hhi₃, hm₃, hk₃⟩ :=
      fact_exec C R Z F hw y₂ (D := D) (S := S) (K := K)
        (by rw [k₂ beta (by simp) (by simp) (by simp) (by simp) (by simp)]; exact hbeta₁)
        (by rw [k₂ half (by simp) (by simp) (by simp) (by simp) (by simp)]; exact hhalf₁)
        hF₂'
        (by rw [k₂ nn (by simp) (by simp) (by simp) (by simp) (by simp)]; exact hnn)
        (by rw [k₂ one (by simp) (by simp) (by simp) (by simp) (by simp)]; exact hone)
        (by rw [k₂ zero (by simp) (by simp) (by simp) (by simp) (by simp)]; exact hzero)
        (by rw [k₂ pS (by simp) (by simp) (by simp) (by simp) (by simp)]
            exact (hS₁.mono_mem m₂).mono hlo₂)
        (by rw [k₂ pT (by simp) (by simp) (by simp) (by simp) (by simp)]
            exact (hT₁.mono_mem m₂).mono hlo₂)
        hC₂
        (by rw [k₂ pY (by simp) (by simp) (by simp) (by simp) (by simp)]
            exact (hY₁.mono_mem m₂).mono hlo₂)
        hF₂ (hfit.of_le (by omega))
    refine WP.of_execWithin hy₃ ?_
    refine ⟨by omega, ?_, by omega, by omega, fun a ha => ?_, fun q hq => ?_⟩
    · rw [hst]
      unfold radStart
      rw [ite_eq_right htr]
      exact hout₃
    · rw [hm₃ a (by omega), m₂ a (by omega), hm₁ a ha]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · rw [hk₃ _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp),
          k₂ _ (by simp) (by simp) (by simp) (by simp) (by simp)]
        exact henv₁
      · rw [hk₃ _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp),
          k₂ _ (by simp) (by simp) (by simp) (by simp) (by simp), hbeta₁, hbeta]
      · rw [hk₃ _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp),
          k₂ _ (by simp) (by simp) (by simp) (by simp) (by simp), hhalf₁, hhalf]

end Start

/-! ### The transition code -/

section Trans

variable (C : MembershipCode O) (R : RadImagesCodeW O) (Z : CentralizerCodeW O)
  (F : SocleFactorsCodeW O sf)

/-- **The code part of the transitions of RadQ** (independent of the degree). -/
def radCodeData : GCodeData :=
  ⟨32 + radK C R Z F, startCode C R Z F, resumeCode C R Z F, pa, pb, env, beta, half, frontier,
    res, roles_nodup⟩

/-- **The transition code of RadQ** in degree `D`. -/
def radTrans (D : ℕ) : GTransitionCode (radRep D) (radCo O sf (n := D)) where
  ArgAt := radReqRep D
  StateAt := radStateRep D
  r := 32 + radK C R Z F
  startCode := startCode C R Z F
  resumeCode := resumeCode C R Z F
  pa := pa
  pb := pb
  env := env
  beta := beta
  half := half
  frontier := frontier
  res := res
  roles_nodup := roles_nodup
  startTime := fun _ r => startTime C R Z F r.1 r.2
  resumeTime := fun _ st a => resumeTime C st a
  exec_start := by
    rintro w x f ⟨S, K⟩ hw hbeta hhalf hf henv harg hfit
    exact start_exec C R Z F x hw hbeta hhalf hf henv harg hfit
  exec_resume := by
    intro w x f st a hw hbeta hhalf hf henv hst hans hfit
    exact resume_exec C R Z F x hw hbeta hhalf hf henv hst hans hfit

/-- **One fixed program**: the code part of `radTrans C R Z F D` does not depend on `D`. -/
theorem codeData_radTrans (D : ℕ) : (radTrans C R Z F D).codeData = radCodeData C R Z F :=
  rfl

end Trans

end RadW

end ShortestVectorLIP.WordRAM.KL90W
