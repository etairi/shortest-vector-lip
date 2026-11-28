import SingleExponentialLIP.WordRAM.Machine.AsmCoW5

/-!
# Lemma 18 on the word RAM: the start, the resumptions and the transition code

Continuation of `AsmCoW5.lean`. This file completes the transitions of the coroutine
`asmCo BS PF MO HO G G'` of `Algorithm/AssemblyCo.lean` (one node of the first-order assembly of
indexed point sets, Lemma 18 of *Lattice Isomorphism in Single-Exponential Time via the Geometry of
Shortest Vectors*) on the word RAM, relative to the phases `Φ : Phases BS PF MO HO`; no numbered
statement of the paper is proved here.

* **`start`** (`start_exec`, in the form of `GTransitionCode.exec_start`): the prologue, the points
  of the instance and their counts (`pts1`); `done none` for unequal counts, `done (zero coset)` for
  no point (`zero1`), the leaf for `w ≤ 1` (`leaf1`), and otherwise the frame (`frame1`) and the
  transversal loop from its first element (`next`): exactly `asmCoStart BS PF MO HO G G' T`, within
  `startTime`.
* **`resume`** (`resume_exec`, in the form of `GTransitionCode.exec_resume`): after a first call,
  the row of its answer (`rowStep`) and the table loop from the next pair (`adv`); after a second
  call, the answer pushed onto the chain of answers and the transversal loop (`next`): exactly
  `asmCoResume MO HO G st a`, within `resumeTime`.
* **`transitionCode Φ G G' : GTransitionCode (coRep G G') (asmCo BS PF MO HO G G')`** with
  arguments `Step4CoW.asmTabRep` (the requests themselves) and states `stateRep HO G`;
  **`codeData_transitionCode`** (proof `rfl`): its code part is `transitionData Φ`, which mentions
  only the codes of the phases (the rule "one fixed program").
-/

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword Algorithm

namespace AsmCoW

variable {n n' : ℕ}

variable {BS : BalancedSplit} {PF : PointFilter} {MO : MembershipOracle} {HO : HermiteOracle}

/-! ### The start -/

section Start

variable (Φ : Phases BS PF MO HO)

/-- **The first transition** (`asmCoStart`): the prologue, the points of the instance at `pa` and
their counts; `done none` for unequal counts, `done (zero coset)` for no point, the leaf for
`w ≤ 1`, and otherwise the frame and the transversal loop from its first element. -/
def start : Code .standard (zone Φ + 48) := ram[
  ⟪prologue Φ⟫;
  pti ← pa; ⟪pts1 Φ⟫; ppts ← ao;
  if d1 = d2 then [
    if d1 = cZero then [ ⟪zero1 Φ⟫; ⟪doneRec Φ⟫ ]
    else [
      ta ← *pti;
      if ta < cTwo then [ ⟪leaf1 Φ⟫; ⟪doneRec Φ⟫ ]
      else [ ⟪frame1 Φ⟫; pfr ← ao; kk ← cZero; pcn ← cZero; ncn ← cZero; ⟪next Φ⟫ ] ] ]
  else [ ao ← pnone; ⟪doneRec Φ⟫ ] ]

set_option maxHeartbeats 16000000 in
/-- **The first transition on the word RAM**: from the environment of `G`, `G'` at `env` and the
instance `T` at `pa`, `start` writes the outcome `asmCoStart BS PF MO HO G G' T` and puts its
address in `res`, within `startTime Φ w G G' T` instructions (the contract
`GTransitionCode.exec_start`). -/
theorem start_exec {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ} {w : ℕ}
    (hw : 2 ≤ w) (x : Data (zone Φ + 48)) {f : ℕ} {T : AsmTab n n'}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (henv : LatticeCoW.EnvAt G G' w x.mem (x.regs env) f)
    (hT : Step4CoW.AsmTabAt w x.mem (x.regs pa) T f)
    (hfit : Fits w (f + startTime Φ w G G' T)) :
    CitedRun w (start Φ) x frontier [env, beta, half] f (startTime Φ w G G' T) fun y =>
      GYieldAt (coRep G G') (stateRep HO G) w y.mem (y.regs res)
        (asmCoStart BS PF MO HO G G' T) (y.regs frontier) := by
  set ST := startTime Φ w G G' T with hST
  have hST₀ : Φ.pts.time w T + 100 ≤ ST := by rw [hST, startTime]; omega
  obtain ⟨PA, hPA⟩ : ∃ p, x.regs pa = p := ⟨_, rfl⟩
  rw [hPA] at hT
  unfold CitedRun start
  wram_exec
  -- 1. the prologue
  wram_call (prologue_exec Φ hw x hbeta hhalf hf henv (hfit.of_le (by omega)))
    with x₁ ⟨hctx₁, hF₁, hm₁, hk₁⟩
  have k₁ : ∀ k : Fin (zone Φ + 48), k ≠ cZero → k ≠ cOne → k ≠ cTwo → k ≠ pg1 → k ≠ ta →
      k ≠ pg2 → k ≠ nn1 → k ≠ nn2 → k ≠ pnone → k ≠ frontier → x₁.regs k = x.regs k := hk₁
  have z₁ : x₁.regs pa = PA := by
    rw [k₁ pa (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp)]; exact hPA
  -- 2. the points and their counts
  wram_exec [z₁]
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : x₂.mem = x₁.mem := by subst hx₂; rfl
  have e₂ : ∀ k : Fin (zone Φ + 48), k ≠ pti → x₂.regs k = x₁.regs k := by
    intro k a; subst hx₂; wram_simp
  have a₁ : x₂.regs pti = PA := by subst hx₂; wram_simp [z₁]
  have hctx₂ : CtxAt Φ G G' w x₂ := hctx₁.transfer (fun k hk => e₂ k (by
      simp only [ctxRegs, List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp))
    (fun c _ => by rw [em₂]) (by rw [e₂ frontier (by simp)])
  have hF₂ : x₂.regs frontier = f + 2 := by rw [e₂ frontier (by simp)]; exact hF₁
  have hT₂ : Step4CoW.AsmTabAt w x₂.mem (x₂.regs pti) T (f + 2) := by
    rw [a₁, em₂]
    exact (hT.mono_mem fun c hc => hm₁ c hc).mono (by omega)
  wram_call (pts1_exec Φ hw x₂ hctx₂.hbeta hctx₂.hhalf hF₂ hT₂ (hfit.of_le (by omega)))
    with x₃ ⟨hP₃, hd₁, hd₂, hlo₃, hhi₃, hm₃, hk₃⟩
  obtain ⟨F₃, hF₃⟩ : ∃ F, x₃.regs frontier = F := ⟨_, rfl⟩
  rw [hF₃] at hP₃ hlo₃ hhi₃
  obtain ⟨PP, hPP⟩ : ∃ p, x₃.regs ao = p := ⟨_, rfl⟩
  rw [hPP] at hP₃
  have k₃ : ∀ k : Fin (zone Φ + 48), zone Φ ≤ (k : ℕ) → k ≠ ao → k ≠ d1 → k ≠ d2 →
      k ≠ frontier → x₃.regs k = x₂.regs k := hk₃
  have m₃ : ∀ c < f, x₃.mem c = x.mem c := fun c hc => by
    rw [hm₃ c (by omega), em₂, hm₁ c hc]
  have hctx₃ : CtxAt Φ G G' w x₃ := hctx₂.transfer (fun k hk => by
      simp only [ctxRegs, List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact k₃ _ (by simp) (by simp) (by simp) (by simp) (by simp))
    (fun c hc => hm₃ c (by rw [hF₂] at hc; exact hc)) (by rw [hF₂, hF₃]; exact hlo₃)
  have hkeep₃ : ∀ k ∈ [env, beta, half], x₃.regs k = x.regs k := by
    intro k hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl <;>
    · rw [k₃ _ (by simp) (by simp) (by simp) (by simp) (by simp), e₂ _ (by simp),
        k₁ _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
          (by simp) (by simp)]
  have hpti₃ : x₃.regs pti = PA := by
    rw [k₃ pti (by simp) (by simp) (by simp) (by simp) (by simp)]; exact a₁
  have hT₃ : Step4CoW.AsmTabAt w x₃.mem PA T F₃ := (hT.mono_mem m₃).mono (by omega)
  have hpg₃ := hctx₃.hpg1
  have hpg₃' := hctx₃.hpg2
  rw [hF₃] at hpg₃ hpg₃'
  have hnone₃ := hctx₃.hnone
  rw [hF₃] at hnone₃
  have hw₃ : x₃.mem PA = T.w := hT₃.2.1
  obtain ⟨D1, hD1⟩ : ∃ d, T.pts.dedup.length = d := ⟨_, rfl⟩
  obtain ⟨D2, hD2⟩ : ∃ d, T.pts'.dedup.length = d := ⟨_, rfl⟩
  rw [hD1] at hd₁
  rw [hD2] at hd₂
  by_cases hA : T.pts.dedup.length = T.pts'.dedup.length
  · have hd₂' : x₃.regs d2 = D1 := by rw [hd₂, ← hD2, ← hA, hD1]
    by_cases hB : T.pts.dedup.length = 0
    · -- no point: the zero coset
      have hst : asmCoStart BS PF MO HO G G' T = .done (some (zeroCosetF n n')) := by
        unfold asmCoStart; rw [ite_eq_right (by omega), ite_eq_left hB]
      have hT0 : ST = Φ.pts.time w T + 100 + 60 := by
        rw [hST, startTime, ite_eq_right (by omega), ite_eq_left hB]
      rw [hst]
      have hz₀ : x₃.regs cZero = 0 := hctx₃.h0
      have hB' : D1 = 0 := by rw [← hD1]; exact hB
      rw [hB'] at hd₁ hd₂'
      wram_exec [hd₁, hd₂', hz₀]
      refine WP.name fun x₄ hx₄ => ?_
      have em₄ : x₄.mem = x₃.mem := by subst hx₄; rfl
      have e₄ : ∀ k : Fin (zone Φ + 48), k ≠ ppts → x₄.regs k = x₃.regs k := by
        intro k a; subst hx₄; wram_simp
      have hF₄ : x₄.regs frontier = F₃ := by rw [e₄ frontier (by simp)]; exact hF₃
      wram_call (zero1_exec Φ (n := n) (n' := n') (w := w) x₄ hF₄
        (by rw [e₄ nn1 (by simp)]; exact hctx₃.hnn1)
        (by rw [e₄ nn2 (by simp)]; exact hctx₃.hnn2) (by rw [e₄ cOne (by simp)]; exact hctx₃.h1)
        (hfit.of_le (by omega))) with x₅ ⟨hO₅, hF₅, hm₅, hk₅⟩
      have z₅ : x₅.regs cOne = 1 := by
        rw [hk₅ cOne (by simp) (by simp) (by simp) (by simp) (by simp), e₄ cOne (by simp)]
        exact hctx₃.h1
      rw [hF₅] at hO₅
      wram_call (doneRec_exec Φ (G := G) (G' := G') x₅ hF₅ z₅ hO₅ (hfit.of_le (by omega)))
        with y ⟨hY, hFy, hmy, hky⟩
      refine ⟨by omega, hY, by rw [hFy]; omega, by rw [hFy]; omega,
        fun c hc => by rw [hmy c (by omega), hm₅ c (by omega), em₄, m₃ c hc], fun k hk => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl | rfl <;>
      · rw [hky _ (by simp) (by simp) (by simp), hk₅ _ (by simp) (by simp) (by simp) (by simp)
          (by simp), e₄ _ (by simp)]
        exact hkeep₃ _ (by simp)
    · by_cases hC : T.w ≤ 1
      · -- the leaf
        have hst : asmCoStart BS PF MO HO G G' T = .done (asmTabLeaf PF MO HO G G' T) := by
          unfold asmCoStart; rw [ite_eq_right (by omega), ite_eq_right hB, ite_eq_left hC]
        have hT0 : ST = Φ.pts.time w T + 100 + (Φ.leaf.time w G G' T + 40) := by
          rw [hST, startTime, ite_eq_right (by omega), ite_eq_right hB, ite_eq_left hC]
        rw [hst]
        have hz₀ : x₃.regs cZero = 0 := hctx₃.h0
        have hz₂ : x₃.regs cTwo = 2 := hctx₃.h2
        have hC' : T.w < 2 := by omega
        have hB' : ¬ D1 = 0 := by rw [← hD1]; exact hB
        wram_exec [hd₁, hd₂', hB', hz₀, hz₂, hpti₃, hw₃, hC']
        refine WP.name fun x₄ hx₄ => ?_
        have em₄ : x₄.mem = x₃.mem := by subst hx₄; rfl
        have e₄ : ∀ k : Fin (zone Φ + 48), k ≠ ppts → k ≠ ta → x₄.regs k = x₃.regs k := by
          intro k a b; subst hx₄; wram_simp
        have v₄ : x₄.regs ppts = PP := by subst hx₄; wram_simp [hPP]
        have hF₄ : x₄.regs frontier = F₃ := by rw [e₄ frontier (by simp) (by simp)]; exact hF₃
        wram_call (leaf1_exec Φ hw x₄ (T := T) hctx₃.hG hctx₃.hG'
          (by rw [e₄ beta (by simp) (by simp)]; exact hctx₃.hbeta)
          (by rw [e₄ half (by simp) (by simp)]; exact hctx₃.hhalf) hF₄
          (by rw [e₄ pg1 (by simp) (by simp), em₄]; exact hpg₃)
          (by rw [e₄ pg2 (by simp) (by simp), em₄]; exact hpg₃')
          (by rw [e₄ pti (by simp) (by simp), hpti₃, em₄]; exact hT₃)
          (by rw [v₄, em₄]; exact hP₃) (hfit.of_le (by omega)))
          with x₅ ⟨hO₅, hlo₅, hhi₅, hm₅, hk₅⟩
        obtain ⟨F₅, hF₅⟩ : ∃ F, x₅.regs frontier = F := ⟨_, rfl⟩
        rw [hF₅] at hO₅ hlo₅ hhi₅
        have z₅ : x₅.regs cOne = 1 := by
          rw [hk₅ cOne (by simp) (by simp) (by simp), e₄ cOne (by simp) (by simp)]
          exact hctx₃.h1
        wram_call (doneRec_exec Φ (G := G) (G' := G') x₅ hF₅ z₅ hO₅ (hfit.of_le (by omega)))
          with y ⟨hY, hFy, hmy, hky⟩
        refine ⟨by omega, hY, by rw [hFy]; omega, by rw [hFy]; omega,
          fun c hc => by rw [hmy c (by omega), hm₅ c (by omega), em₄, m₃ c hc],
          fun k hk => ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
        rcases hk with rfl | rfl | rfl <;>
        · rw [hky _ (by simp) (by simp) (by simp), hk₅ _ (by simp) (by simp) (by simp),
            e₄ _ (by simp) (by simp)]
          exact hkeep₃ _ (by simp)
      · -- a split node: the frame and the transversal loop
        set fr := asmCoFrameOf BS HO G T with hfrdef
        have hst : asmCoStart BS PF MO HO G G' T = asmCoNext MO HO G fr fr.R [] := by
          unfold asmCoStart; rw [ite_eq_right (by omega), ite_eq_right hB, ite_eq_right hC]
        have hT0 : ST = Φ.pts.time w T + 100 + (Φ.frame.time w G T + 40 +
            nextTime Φ w G fr fr.R []) := by
          rw [hST, startTime, ite_eq_right (by omega), ite_eq_right hB, ite_eq_right hC]
        rw [hst]
        have hz₀ : x₃.regs cZero = 0 := hctx₃.h0
        have hz₂ : x₃.regs cTwo = 2 := hctx₃.h2
        have hC' : ¬ T.w < 2 := by omega
        have hB' : ¬ D1 = 0 := by rw [← hD1]; exact hB
        wram_exec [hd₁, hd₂', hB', hz₀, hz₂, hpti₃, hw₃, hC']
        refine WP.name fun x₄ hx₄ => ?_
        have em₄ : x₄.mem = x₃.mem := by subst hx₄; rfl
        have e₄ : ∀ k : Fin (zone Φ + 48), k ≠ ppts → k ≠ ta → x₄.regs k = x₃.regs k := by
          intro k a b; subst hx₄; wram_simp
        have v₄ : x₄.regs ppts = PP := by subst hx₄; wram_simp [hPP]
        have hF₄ : x₄.regs frontier = F₃ := by rw [e₄ frontier (by simp) (by simp)]; exact hF₃
        wram_call (frame1_exec Φ hw x₄ (T := T) hctx₃.hG
          (by rw [e₄ beta (by simp) (by simp)]; exact hctx₃.hbeta)
          (by rw [e₄ half (by simp) (by simp)]; exact hctx₃.hhalf) hF₄
          (by rw [e₄ pg1 (by simp) (by simp), em₄]; exact hpg₃)
          (by rw [e₄ pti (by simp) (by simp), hpti₃, em₄]; exact hT₃)
          (by rw [v₄, em₄]; exact hP₃) (hfit.of_le (by omega)))
          with x₅ ⟨hO₅, hlo₅, hhi₅, hm₅, hk₅⟩
        obtain ⟨F₅, hF₅⟩ : ∃ F, x₅.regs frontier = F := ⟨_, rfl⟩
        rw [hF₅] at hO₅ hlo₅ hhi₅
        obtain ⟨PFR, hPFR⟩ : ∃ p, x₅.regs ao = p := ⟨_, rfl⟩
        rw [hPFR] at hO₅
        have k₅ : ∀ k : Fin (zone Φ + 48), zone Φ ≤ (k : ℕ) → k ≠ ao → k ≠ frontier →
            x₅.regs k = x₄.regs k := hk₅
        have z₀ : x₅.regs cZero = 0 := by
          rw [k₅ cZero (by simp) (by simp) (by simp), e₄ cZero (by simp) (by simp)]
          exact hctx₃.h0
        wram_exec [hPFR, z₀]
        refine WP.name fun x₆ hx₆ => ?_
        have em₆ : x₆.mem = x₅.mem := by subst hx₆; rfl
        have e₆ : ∀ k : Fin (zone Φ + 48), k ≠ pfr → k ≠ kk → k ≠ pcn → k ≠ ncn →
            x₆.regs k = x₅.regs k := by
          intro k a b c d; subst hx₆; wram_simp
        have v₆ : x₆.regs pfr = PFR ∧ x₆.regs kk = 0 ∧ x₆.regs ncn = 0 := by
          subst hx₆; refine ⟨?_, ?_, ?_⟩ <;> wram_simp
        obtain ⟨v₆₁, v₆₂, v₆₃⟩ := v₆
        have r₆ : ∀ k : Fin (zone Φ + 48), zone Φ ≤ (k : ℕ) → k ≠ pfr → k ≠ kk → k ≠ pcn →
            k ≠ ncn → k ≠ ao → k ≠ frontier → k ≠ ppts → k ≠ ta → x₆.regs k = x₃.regs k :=
          fun k hz a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ => by
            rw [e₆ k a₁ a₂ a₃ a₄, k₅ k hz a₅ a₆, e₄ k a₇ a₈]
        have hF₆ : x₆.regs frontier = F₅ := by
          rw [e₆ frontier (by simp) (by simp) (by simp) (by simp)]; exact hF₅
        have m₆ : ∀ c < F₃, x₆.mem c = x₃.mem c := fun c hc => by
          rw [em₆, hm₅ c hc, em₄]
        have hctx₆ : CtxAt Φ G G' w x₆ := hctx₃.transfer (fun k hk => by
            simp only [ctxRegs, List.mem_cons, List.not_mem_nil, or_false] at hk
            rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
              exact r₆ _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
                (by simp) (by simp))
          (by rw [hF₃]; exact m₆) (by rw [hF₃, hF₆]; exact hlo₅)
        have hfr₆ : FrameAt HO w x₆.mem (x₆.regs pfr) fr (x₆.regs frontier) := by
          rw [v₆₁, em₆, hF₆]; exact hO₅
        wram_call (next_exec Φ hw x₆ (f := f) (Fend := f + ST) (ts := fr.R) (cands := [])
          hctx₆ hfr₆ (by rw [v₆₂, List.drop_zero]) trivial (by rw [v₆₃]; rfl)
          (by rw [hF₆]; omega) (by rw [hF₆]; omega) hfit) with y ⟨hY, hlo', hhi', hm', hk'⟩
        refine ⟨by omega, hY, hlo', by omega,
          fun c hc => by rw [hm' c hc, m₆ c (by omega), m₃ c hc], fun k hk => ?_⟩
        rw [hk' k hk]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
        rcases hk with rfl | rfl | rfl <;>
        · rw [r₆ _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
            (by simp) (by simp)]
          exact hkeep₃ _ (by simp)
  · -- unequal counts: `none`
    have hst : asmCoStart BS PF MO HO G G' T = .done none := by
      unfold asmCoStart; rw [ite_eq_left hA]
    have hT0 : ST = Φ.pts.time w T + 100 + 0 := by rw [hST, startTime, ite_eq_left hA]
    rw [hst]
    have hA' : ¬ D1 = D2 := by rw [← hD1, ← hD2]; exact hA
    wram_exec [hd₁, hd₂, hA']
    refine WP.name fun x₄ hx₄ => ?_
    have em₄ : x₄.mem = x₃.mem := by subst hx₄; rfl
    have e₄ : ∀ k : Fin (zone Φ + 48), k ≠ ppts → k ≠ ao → x₄.regs k = x₃.regs k := by
      intro k a b; subst hx₄; wram_simp
    have v₄ : x₄.regs ao = x₃.regs pnone := by subst hx₄; wram_simp
    have hF₄ : x₄.regs frontier = F₃ := by rw [e₄ frontier (by simp) (by simp)]; exact hF₃
    wram_call (doneRec_exec Φ (G := G) (G' := G') (a := none) x₄ hF₄
      (by rw [e₄ cOne (by simp) (by simp)]; exact hctx₃.h1)
      (by rw [v₄, em₄]; exact hnone₃) (hfit.of_le (by omega))) with y ⟨hY, hFy, hmy, hky⟩
    refine ⟨by omega, hY, by rw [hFy]; omega, by rw [hFy]; omega,
      fun c hc => by rw [hmy c (by omega), em₄, m₃ c hc], fun k hk => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl <;>
    · rw [hky _ (by simp) (by simp) (by simp), e₄ _ (by simp) (by simp)]
      exact hkeep₃ _ (by simp)

end Start

/-! ### The resumptions -/

section Resume

variable (Φ : Phases BS PF MO HO)

/-- **Resuming** (`asmCoResume`) the state at `pa` with the answer at `pb`: after a first call
(tag `0`), the fields of the state, the row of the answer (`rowStep`) and the table loop from the
next pair (`adv`); after a second call (tag `1`), the answer pushed onto the chain of answers and
the transversal loop (`next`). -/
def resume : Code .standard (zone Φ + 48) := ram[
  ⟪prologue Φ⟫;
  ta ← *pa; tb ← pa + cOne; pfr ← *tb; tb ← tb + cOne; kk ← *tb;
  if ta = cZero then [
    tb ← tb + cOne; pT ← *tb; tb ← tb + cOne; ppd ← *tb; tb ← tb + cOne; pcn ← *tb;
    tb ← tb + cOne; ncn ← *tb; tb ← tb + cOne; ptb ← *tb; tb ← tb + cOne; ntb ← *tb;
    tb ← tb + cOne; ii ← *tb; tb ← tb + cOne; jj ← *tb;
    pyl ← *ppd; ta ← ppd + cOne; pzl ← *ta; lenA ← *pyl; lenB ← *pzl;
    pans ← pb; ⟪rowStep Φ⟫; ⟪adv Φ⟫ ]
  else [
    tb ← tb + cOne; pcn ← *tb; tb ← tb + cOne; ncn ← *tb;
    td ← frontier; *td ← pb; ta ← td + cOne; *ta ← pcn; pcn ← td; frontier ← ta + cOne;
    ncn ← ncn + cOne;
    ⟪next Φ⟫ ] ]

set_option maxHeartbeats 16000000 in
/-- **Resuming on the word RAM**: from the environment of `G`, `G'` at `env`, a suspended state
`st` at `pa` (`StateAt HO G`) and the answer `a` at `pb` (`OptCosetAt`), `resume` writes the
outcome `asmCoResume MO HO G st a` and puts its address in `res`, within `resumeTime Φ w G st a`
instructions (the contract `GTransitionCode.exec_resume`). -/
theorem resume_exec {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ} {w : ℕ}
    (hw : 2 ≤ w) (x : Data (zone Φ + 48)) {f : ℕ} {st : AsmCoState n n'}
    {a : Option (CosetF n n')} (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hf : x.regs frontier = f) (henv : LatticeCoW.EnvAt G G' w x.mem (x.regs env) f)
    (hst : StateAt HO G w x.mem (x.regs pa) st f) (hans : OptCosetAt w x.mem (x.regs pb) a f)
    (hfit : Fits w (f + resumeTime Φ w G st a)) :
    CitedRun w (resume Φ) x frontier [env, beta, half] f (resumeTime Φ w G st a) fun y =>
      GYieldAt (coRep G G') (stateRep HO G) w y.mem (y.regs res) (asmCoResume MO HO G st a)
        (y.regs frontier) := by
  set RT := resumeTime Φ w G st a with hRT
  obtain ⟨PA, hPA⟩ : ∃ p, x.regs pa = p := ⟨_, rfl⟩
  obtain ⟨PB, hPB⟩ : ∃ p, x.regs pb = p := ⟨_, rfl⟩
  rw [hPA] at hst
  rw [hPB] at hans
  unfold CitedRun resume
  wram_exec
  -- 1. the prologue
  wram_call (prologue_exec Φ hw x hbeta hhalf hf henv (hfit.of_le (by
      rw [hRT]; cases st <;> simp only [resumeTime] <;> omega)))
    with x₁ ⟨hctx₁, hF₁, hm₁, hk₁⟩
  have k₁ : ∀ k : Fin (zone Φ + 48), k ≠ cZero → k ≠ cOne → k ≠ cTwo → k ≠ pg1 → k ≠ ta →
      k ≠ pg2 → k ≠ nn1 → k ≠ nn2 → k ≠ pnone → k ≠ frontier → x₁.regs k = x.regs k := hk₁
  have z₁ : x₁.regs pa = PA := by
    rw [k₁ pa (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp)]; exact hPA
  have z₂ : x₁.regs pb = PB := by
    rw [k₁ pb (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp)]; exact hPB
  have hkeep₁ : ∀ k ∈ [env, beta, half], x₁.regs k = x.regs k := by
    intro k hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl <;>
    · rw [k₁ _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
          (by simp) (by simp)]
  have c₀ : x₁.regs cZero = 0 := hctx₁.h0
  have c₁ : x₁.regs cOne = 1 := hctx₁.h1
  cases st with
  | first fr ts T' cands tbl q rest =>
    have hRT₁ : RT = 100 + advTime Φ w G fr T' ((q, a) :: tbl) rest := rfl
    obtain ⟨hp, h0, hfr, hts, hT', hpd, hc, hnc, htb, hnb, hI, hJ, hrest⟩ := hst
    obtain ⟨PFR, ePFR⟩ : ∃ v, x.mem (PA + 1) = v := ⟨_, rfl⟩
    obtain ⟨K, eK⟩ : ∃ v, x.mem (PA + 2) = v := ⟨_, rfl⟩
    obtain ⟨PT, ePT⟩ : ∃ v, x.mem (PA + 3) = v := ⟨_, rfl⟩
    obtain ⟨PD, ePD⟩ : ∃ v, x.mem (PA + 4) = v := ⟨_, rfl⟩
    obtain ⟨PC, ePC⟩ : ∃ v, x.mem (PA + 5) = v := ⟨_, rfl⟩
    obtain ⟨NC, eNC⟩ : ∃ v, x.mem (PA + 6) = v := ⟨_, rfl⟩
    obtain ⟨PTB, ePTB⟩ : ∃ v, x.mem (PA + 7) = v := ⟨_, rfl⟩
    obtain ⟨NB, eNB⟩ : ∃ v, x.mem (PA + 8) = v := ⟨_, rfl⟩
    obtain ⟨I, eI⟩ : ∃ v, x.mem (PA + 9) = v := ⟨_, rfl⟩
    obtain ⟨J, eJ⟩ : ∃ v, x.mem (PA + 10) = v := ⟨_, rfl⟩
    rw [ePFR] at hfr
    rw [eK] at hts
    rw [ePT] at hT'
    rw [ePD] at hpd
    rw [ePC] at hc
    rw [eNC] at hnc
    rw [ePTB] at htb
    rw [eNB] at hnb
    rw [eI] at hI
    rw [eJ] at hJ
    rw [eI, eJ] at hrest
    have hpd₀ := hpd
    obtain ⟨hpd5, hY₀, hZ₀, -, -, -, -⟩ := hpd₀
    obtain ⟨PYL, ePYL⟩ : ∃ v, x.mem PD = v := ⟨_, rfl⟩
    obtain ⟨PZL, ePZL⟩ : ∃ v, x.mem (PD + 1) = v := ⟨_, rfl⟩
    rw [ePYL] at hY₀
    rw [ePZL] at hZ₀
    have hlA : x.mem PYL = (labsY G fr T').length := hY₀.2.1
    have hlB : x.mem PZL = (labsZ G fr T').length := hZ₀.2.1
    have mm : ∀ c < f, x₁.mem c = x.mem c := hm₁
    have q₀ : x₁.mem PA = 0 := by rw [mm PA (by omega)]; exact h0
    have q₁ : x₁.mem (PA + 1) = PFR := by rw [mm _ (by omega)]; exact ePFR
    have q₂ : x₁.mem (PA + 1 + 1) = K := by rw [mm _ (by omega)]; exact eK
    have q₃ : x₁.mem (PA + 1 + 1 + 1) = PT := by rw [mm _ (by omega)]; exact ePT
    have q₄ : x₁.mem (PA + 1 + 1 + 1 + 1) = PD := by rw [mm _ (by omega)]; exact ePD
    have q₅ : x₁.mem (PA + 1 + 1 + 1 + 1 + 1) = PC := by rw [mm _ (by omega)]; exact ePC
    have q₆ : x₁.mem (PA + 1 + 1 + 1 + 1 + 1 + 1) = NC := by rw [mm _ (by omega)]; exact eNC
    have q₇ : x₁.mem (PA + 1 + 1 + 1 + 1 + 1 + 1 + 1) = PTB := by
      rw [mm _ (by omega)]; exact ePTB
    have q₈ : x₁.mem (PA + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) = NB := by
      rw [mm _ (by omega)]; exact eNB
    have q₉ : x₁.mem (PA + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) = I := by
      rw [mm _ (by omega)]; exact eI
    have q₁₀ : x₁.mem (PA + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) = J := by
      rw [mm _ (by omega)]; exact eJ
    have q₁₁ : x₁.mem PD = PYL := by rw [mm _ (by omega)]; exact ePYL
    have q₁₂ : x₁.mem (PD + 1) = PZL := by rw [mm _ (by omega)]; exact ePZL
    have q₁₃ : x₁.mem PYL = (labsY G fr T').length := by
      rw [mm _ (by have := hY₀.1; omega)]; exact hlA
    have q₁₄ : x₁.mem PZL = (labsZ G fr T').length := by
      rw [mm _ (by have := hZ₀.1; omega)]; exact hlB
    have fz : ∀ c, c ≤ 10 → Fits w (PA + c) := fun c hc => hfit.of_le (by omega)
    have g1 : Fits w (PA + 1) := fz 1 (by omega)
    have g2 : Fits w (PA + 1 + 1) := fz 2 (by omega)
    have g3 : Fits w (PA + 1 + 1 + 1) := fz 3 (by omega)
    have g4 : Fits w (PA + 1 + 1 + 1 + 1) := fz 4 (by omega)
    have g5 : Fits w (PA + 1 + 1 + 1 + 1 + 1) := fz 5 (by omega)
    have g6 : Fits w (PA + 1 + 1 + 1 + 1 + 1 + 1) := fz 6 (by omega)
    have g7 : Fits w (PA + 1 + 1 + 1 + 1 + 1 + 1 + 1) := fz 7 (by omega)
    have g8 : Fits w (PA + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) := fz 8 (by omega)
    have g9 : Fits w (PA + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) := fz 9 (by omega)
    have g10 : Fits w (PA + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) := fz 10 (by omega)
    have gD : Fits w (PD + 1) := hfit.of_le (by omega)
    wram_exec [z₁, z₂, c₀, c₁, q₀, q₁, q₂, q₃, q₄, q₅, q₆, q₇, q₈, q₉, q₁₀, q₁₁, q₁₂, q₁₃, q₁₄]
    refine WP.name fun x₂ hx₂ => ?_
    have em₂ : x₂.mem = x₁.mem := by subst hx₂; rfl
    have v : x₂.regs pfr = PFR ∧ x₂.regs kk = K ∧ x₂.regs pT = PT ∧ x₂.regs ppd = PD ∧
        x₂.regs pcn = PC ∧ x₂.regs ncn = NC ∧ x₂.regs ptb = PTB ∧ x₂.regs ntb = NB ∧
        x₂.regs ii = I ∧ x₂.regs jj = J ∧ x₂.regs pyl = PYL ∧ x₂.regs pzl = PZL ∧
        x₂.regs lenA = (labsY G fr T').length ∧ x₂.regs lenB = (labsZ G fr T').length ∧
        x₂.regs pans = PB := by
      subst hx₂
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> wram_simp
    obtain ⟨v₁, v₂, v₃, v₄, v₅, v₆, v₇, v₈, v₉, v₁₀, v₁₁, v₁₂, v₁₃, v₁₄, v₁₅⟩ := v
    have e₂ : ∀ k : Fin (zone Φ + 48), k ≠ ta → k ≠ tb → k ≠ pfr → k ≠ kk → k ≠ pT →
        k ≠ ppd → k ≠ pcn → k ≠ ncn → k ≠ ptb → k ≠ ntb → k ≠ ii → k ≠ jj → k ≠ pyl →
        k ≠ pzl → k ≠ lenA → k ≠ lenB → k ≠ pans → x₂.regs k = x₁.regs k := by
      intro k a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃ a₁₄ a₁₅ a₁₆ a₁₇; subst hx₂; wram_simp
    have hF₂ : x₂.regs frontier = f + 2 := by
      rw [e₂ frontier (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
        (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
        (by simp) (by simp)]; exact hF₁
    have hctx₂ : CtxAt Φ G G' w x₂ := hctx₁.transfer (by
        intro k hk
        simp only [ctxRegs, List.mem_cons, List.not_mem_nil, or_false] at hk
        rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          exact e₂ _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
            (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
            (by simp) (by simp))
      (fun c _ => by rw [em₂]) (by rw [hF₂, hF₁])
    have mx : ∀ c < f, x₂.mem c = x.mem c := fun c hc => by rw [em₂, mm c hc]
    have hL : LoopAt Φ G G' w fr ts T' cands tbl x₂ :=
      { ctx := hctx₂
        hpfr := by rw [v₁, hF₂]; exact (hfr.mono_mem mx).mono (by omega)
        hkk := by rw [v₂]; exact hts
        hpT := by rw [v₃, hF₂]; exact (hT'.mono_mem mx).mono (by omega)
        hppd := by rw [v₄, hF₂]; exact (hpd.mono_mem mx).mono (by omega)
        hpcn := by rw [v₅, hF₂]; exact CandsAt.mono (by omega) (CandsAt.mono_mem mx hc)
        hncn := by rw [v₆]; exact hnc
        hptb := by rw [v₇, hF₂]; exact TblAt.mono (by omega) (TblAt.mono_mem mx htb)
        hntb := by rw [v₈]; exact hnb
        hlenA := v₁₃
        hlenB := v₁₄
        hpyl := by rw [v₁₁, hF₂]; exact Proj.vecListAt_mono (hY₀.mono_mem mx) (by omega)
        hpzl := by rw [v₁₂, hF₂]; exact Proj.vecListAt_mono (hZ₀.mono_mem mx) (by omega) }
    have he : OptCosetAt w x₂.mem (x₂.regs pans) a (x₂.regs frontier) := by
      rw [v₁₅, hF₂]; exact (hans.mono_mem mx).mono (by omega)
    have hlen := length_le_advTime Φ w G fr T' rest ((q, a) :: tbl)
    rw [List.length_cons] at hlen
    wram_call (rowStep_exec Φ x₂ hL v₉ v₁₀ hI hJ he (by rw [hF₂]; exact hfit.of_le (by omega))
      (hfit.of_le (by omega))) with x₃ ⟨hL₃, hI₃, hF₃, hm₃, hk₃⟩
    have hdrop := Step4CoW.drop_pairsOf (labsY G fr T') (labsZ G fr T') hI hJ
    rw [← asmCoPairs_eq, ← hrest] at hdrop
    obtain ⟨hq, hrest'⟩ := List.cons.inj hdrop
    rw [← hq] at hL₃
    rw [← hrest'] at hI₃
    wram_call (adv_exec Φ hw x₃ (f := f) (Fend := f + RT) hL₃ hI₃ (by rw [hF₃, hF₂]; omega)
      (by rw [hF₃, hF₂, hRT₁]; omega) hfit) with y ⟨hY, hlo', hhi', hm', hk'⟩
    refine ⟨by omega, hY, hlo', hhi',
      fun c hc => by rw [hm' c hc, hm₃ c (by omega), mx c hc], fun k hk => ?_⟩
    rw [hk' k hk]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl <;>
    · rw [hk₃ _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
          (by simp), e₂ _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
          (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
          (by simp) (by simp)]
      exact hkeep₁ _ (by simp)
  | second fr ts cands =>
    have hRT₁ : RT = 100 + cands.length + nextTime Φ w G fr ts (a :: cands) := rfl
    obtain ⟨hp, h0, hfr, hts, hc, hnc⟩ := hst
    obtain ⟨PFR, ePFR⟩ : ∃ v, x.mem (PA + 1) = v := ⟨_, rfl⟩
    obtain ⟨K, eK⟩ : ∃ v, x.mem (PA + 2) = v := ⟨_, rfl⟩
    obtain ⟨PC, ePC⟩ : ∃ v, x.mem (PA + 3) = v := ⟨_, rfl⟩
    obtain ⟨NC, eNC⟩ : ∃ v, x.mem (PA + 4) = v := ⟨_, rfl⟩
    rw [ePFR] at hfr
    rw [eK] at hts
    rw [ePC] at hc
    rw [eNC] at hnc
    have mm : ∀ c < f, x₁.mem c = x.mem c := hm₁
    have q₀ : x₁.mem PA = 1 := by rw [mm PA (by omega)]; exact h0
    have q₁ : x₁.mem (PA + 1) = PFR := by rw [mm _ (by omega)]; exact ePFR
    have q₂ : x₁.mem (PA + 1 + 1) = K := by rw [mm _ (by omega)]; exact eK
    have q₃ : x₁.mem (PA + 1 + 1 + 1) = PC := by rw [mm _ (by omega)]; exact ePC
    have q₄ : x₁.mem (PA + 1 + 1 + 1 + 1) = NC := by rw [mm _ (by omega)]; exact eNC
    have fz : ∀ c, c ≤ 4 → Fits w (PA + c) := fun c hc => hfit.of_le (by omega)
    have g1 : Fits w (PA + 1) := fz 1 (by omega)
    have g2 : Fits w (PA + 1 + 1) := fz 2 (by omega)
    have g3 : Fits w (PA + 1 + 1 + 1) := fz 3 (by omega)
    have g4 : Fits w (PA + 1 + 1 + 1 + 1) := fz 4 (by omega)
    have gF1 : Fits w (f + 2 + 1) := hfit.of_le (by omega)
    have gF2 : Fits w (f + 2 + 1 + 1) := hfit.of_le (by omega)
    have gN : Fits w (NC + 1) := hfit.of_le (by omega)
    have hne : ¬ (1 : ℕ) = 0 := by norm_num
    wram_exec [z₁, z₂, c₀, c₁, q₀, q₁, q₂, q₃, q₄, hF₁, hne]
    refine WP.name fun x₂ hx₂ => ?_
    have v : x₂.regs pfr = PFR ∧ x₂.regs kk = K ∧ x₂.regs pcn = f + 2 ∧
        x₂.regs ncn = NC + 1 ∧ x₂.regs frontier = f + 2 + 1 + 1 ∧ x₂.mem (f + 2) = PB ∧
        x₂.mem (f + 2 + 1) = PC := by
      subst hx₂
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> wram_simp
    obtain ⟨v₁, v₂, v₃, v₄, v₅, v₆, v₇⟩ := v
    have e₂ : ∀ k : Fin (zone Φ + 48), k ≠ ta → k ≠ tb → k ≠ pfr → k ≠ kk → k ≠ pcn →
        k ≠ ncn → k ≠ td → k ≠ frontier → x₂.regs k = x₁.regs k := by
      intro k a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈; subst hx₂; wram_simp
    have m₂ : ∀ c < f + 2, x₂.mem c = x₁.mem c := fun c hc => by
      subst hx₂; wram_simp
    have mx : ∀ c < f, x₂.mem c = x.mem c := fun c hc => by rw [m₂ c (by omega), mm c hc]
    have hctx₂ : CtxAt Φ G G' w x₂ := hctx₁.transfer (fun k hk => by
        simp only [ctxRegs, List.mem_cons, List.not_mem_nil, or_false] at hk
        rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          exact e₂ _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
            (by simp)) (by rw [hF₁]; exact m₂) (by rw [hF₁, v₅]; omega)
    have hfr₂ : FrameAt HO w x₂.mem (x₂.regs pfr) fr (x₂.regs frontier) := by
      rw [v₁, v₅]; exact (hfr.mono_mem mx).mono (by omega)
    have hc₂ : CandsAt w x₂.mem (x₂.regs pcn) (a :: cands) (x₂.regs frontier) := by
      rw [v₃, v₅]
      refine ⟨by omega, ?_, ?_⟩
      · rw [v₆]; exact (hans.mono_mem mx).mono (by omega)
      · rw [v₇]; exact CandsAt.mono (by omega) (CandsAt.mono_mem mx hc)
    wram_call (next_exec Φ hw x₂ (f := f) (Fend := f + RT) (ts := ts) (cands := a :: cands)
      hctx₂ hfr₂ (by rw [v₂]; exact hts) hc₂ (by rw [v₄, hnc]; rfl) (by rw [v₅]; omega)
      (by rw [v₅, hRT₁]; omega) hfit) with y ⟨hY, hlo', hhi', hm', hk'⟩
    refine ⟨by omega, hY, hlo', hhi', fun c hc => by rw [hm' c hc, mx c hc], fun k hk => ?_⟩
    rw [hk' k hk]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl <;>
    · rw [e₂ _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)]
      exact hkeep₁ _ (by simp)

end Resume

/-! ### The transition code -/

section Code

variable (Φ : Phases BS PF MO HO)

/-- The register roles of the transitions are distinct. -/
theorem roles_nodup_transitions :
    ([pa, pb, env, beta, half, frontier, res] : List (Fin (zone Φ + 48))).Nodup := by
  simp [Fin.ext_iff]

/-- **The code part of the transitions**: the register count, the programs `start` and `resume`,
and the register roles. It mentions only the codes of the phases. -/
def transitionData : GCodeData :=
  ⟨zone Φ + 48, start Φ, resume Φ, pa, pb, env, beta, half, frontier, res,
    roles_nodup_transitions Φ⟩

/-- **The transitions of the assembly on the word RAM** (Lemma 18): a `GTransitionCode` for the
coroutine `asmCo BS PF MO HO G G'` with the shared representations `coRep G G'`, arguments
`Step4CoW.asmTabRep` (the requests themselves) and states `stateRep HO G`; the start code refines
`asmCoStart` (`start_exec`) and the resume code `asmCoResume` (`resume_exec`) exactly, relative to
the phases `Φ`. -/
def transitionCode (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ) :
    GTransitionCode (coRep G G') (asmCo BS PF MO HO G G') where
  ArgAt := Step4CoW.asmTabRep
  StateAt := stateRep HO G
  r := zone Φ + 48
  startCode := start Φ
  resumeCode := resume Φ
  pa := pa
  pb := pb
  env := env
  beta := beta
  half := half
  frontier := frontier
  res := res
  roles_nodup := roles_nodup_transitions Φ
  startTime := fun w T => startTime Φ w G G' T
  resumeTime := fun w st a => resumeTime Φ w G st a
  exec_start := fun {_} x {_} {_} hw hbeta hhalf hf henv harg hfit =>
    start_exec Φ hw x hbeta hhalf hf henv harg hfit
  exec_resume := fun {_} x {_} {_} {_} hw hbeta hhalf hf henv hst hans hfit =>
    resume_exec Φ hw x hbeta hhalf hf henv hst hans hfit

/-- **One fixed program**: on every instance, the code part of the transitions is
`transitionData Φ` (proof `rfl`). -/
theorem codeData_transitionCode (G : Matrix (Fin n) (Fin n) ℚ)
    (G' : Matrix (Fin n') (Fin n') ℚ) : (transitionCode Φ G G').codeData = transitionData Φ :=
  rfl

/-- The requests of the assembly machine are arguments of its transitions. -/
theorem transitionCode_argAt (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ)
    {w : ℕ} {m : ℕ → ℕ} {p : ℕ} {rq : AsmTab n n'} {f : ℕ}
    (h : Step4CoW.AsmTabAt w m p rq f) : (transitionCode Φ G G').ArgAt.At w m p rq f :=
  h

end Code

end AsmCoW

end SingleExponentialLIP.WordRAM
