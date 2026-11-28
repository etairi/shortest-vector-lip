import SingleExponentialLIP.WordRAM.Machine.Step4Co4
import SingleExponentialLIP.WordRAM.Machine.TopLevel

/-!
# Step 4 of `Shell_D` on the word RAM: the resumptions and the transition code

Continuation of `Step4Co4.lean`. This file completes the transitions of the coroutine
`step4Co BS PF MO (hermiteOf O) G G'` of `Algorithm/Step4Co.lean` (Step 4 of `Shell_D` in §3.3 of
*Lattice Isomorphism in Single-Exponential Time via the Geometry of Shortest Vectors*: one lattice
call and its fibers, with Lemma 18 and Corollary 2) on the word RAM; no numbered statement of the
paper is proved here.

* `labelP` (`labelP_exec`): the resumption after the label lattice request. The answer `none`
  gives `done none`; otherwise the point filter on the one-color singleton records of the labels
  (`sing1`, `pf1`): `none` gives `done none`, and `some (r, gs)` the label coset `C.withRep r gs`
  (`with1`) and the table loop from the first label pair (`adv`); within `labelTime`.
* `postP` (`postP_exec`): the resumption after a shell request: the answer extended by the centers
  of the two fibers (`rdpost1`) is stored as the row of the pair (`rowStep`), then the table loop
  runs from the next pair; within `postTime`.
* `resume` (`resume_exec`, in the form of `TransitionCode.exec_resume`), `resumeTime`, and
  **`transitionCode hR K : TransitionCode R (step4Co BS PF MO (hermiteOf O) G G')`** for shared
  representations meeting `Compat` (`coRepTransitionCode` for `LatticeCoW.coRep G G'`); its
  arguments are `ShellCoW.Step4ArgAt` (`transitionCode_argAt`, for the field `arg4` of
  `ShellCoW.SubCodes`).
* **One fixed program**: `codeData_transitionCode` (proof `rfl`): on every instance the code part
  of `transitionCode hR K` is `step4Data K`, which mentions only the codes `K`
  (`codeData_transitionCode_eq` for two instances).
-/

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword Cslib.LinearAlgebra

namespace Step4CoW

open Algorithm

variable {n n' : ℕ}

variable {BS : BalancedSplit} {PF : PointFilter} {MO : MembershipOracle} {O : SquareHNFOracle}

/-! ### Resuming Step 4 -/

/-- **The registers at the start of a resumption** (after the constants and the Gram matrices
are loaded): `radix w`, `w / 2`, the frontier `f`, the constants `0`, `1`, `2` and pointers to the
positive definite Gram matrices `G`, `G'` below `f`. -/
structure EntryAt (K : Codes BS PF MO O) (G : Matrix (Fin n) (Fin n) ℚ)
    (G' : Matrix (Fin n') (Fin n') ℚ) (w f : ℕ) (x : Data (zone K + 64)) : Prop where
  hbeta : x.regs beta = radix w
  hhalf : x.regs half = w / 2
  hf : x.regs frontier = f
  h0 : x.regs cZero = 0
  h1 : x.regs cOne = 1
  h2 : x.regs cTwo = 2
  hG : G.PosDef
  hG' : G'.PosDef
  hpg1 : MatAt w x.mem (x.regs pg1) G f
  hpg2 : MatAt w x.mem (x.regs pg2) G' f

/-- **The bound of the resumption after the label lattice request** with the answer `a`: for
`some C`, the singleton records of the labels, the point filter (`K.P.time`) and, when it
succeeds, the table loop from the first label pair (`advTime`). -/
def labelTime (K : Codes BS PF MO O) (w : ℕ) (G : Matrix (Fin n) (Fin n) ℚ)
    (G' : Matrix (Fin n') (Fin n') ℚ) (fr : Step4CoFrame n n') : Ans n n' → ℕ
  | none => 10
  | some C => ShellCoW.singCost (labelsF G fr.Eb fr.X).length +
      ShellCoW.singCost (labelsF G' fr.Eb' fr.X').length +
      K.P.time w G G' C (singletonRecords (labelsF G fr.Eb fr.X))
        (singletonRecords (labelsF G' fr.Eb' fr.X')) + 100 +
      match PF.run G G' C (singletonRecords (labelsF G fr.Eb fr.X))
          (singletonRecords (labelsF G' fr.Eb' fr.X')) with
      | none => 0
      | some p => advTime K w G G' fr (C.withRep p.1 p.2) [] (step4CoPairs G G' fr)

section Label

variable (K : Codes BS PF MO O)

/-- **The resumption after the label lattice request** (state `[0, →fr]` at `pa`, answer at
`pb`): the answer `none` gives `done none` (the record `[1, →pb]`); otherwise the point filter on
the singleton records of the labels; `none` gives `done none`, and `some (r, gs)` the label coset
`C.withRep r gs` (`with1`) and the table loop from the first label pair. -/
def labelP : Code .standard (zone K + 64) := ram[
  ta ← pa + cOne; pfr ← *ta; ta ← *pb;
  if ta = cZero then [
    res ← frontier; *res ← cOne; ta ← res + cOne; *ta ← pb; frontier ← ta + cOne ]
  else [
    ta ← pb + cOne; pc ← *ta;
    ⟪loadFr K⟫;
    ab ← py1; ⟪sing1 K⟫; tc ← ao;
    ab ← py2; ⟪sing1 K⟫; aw ← ao; ab ← tc;
    ⟪pf1 K⟫;
    ta ← *pfo;
    if ta = cZero then [
      pfin ← frontier; *pfin ← cZero; res ← pfin + cTwo; *res ← cOne; ta ← res + cOne;
      *ta ← pfin; frontier ← ta + cOne ]
    else [
      ⟪with1 K⟫; pc ← ao; hd ← cZero; cnt ← cZero; ii ← cZero; jj ← cZero; ⟪adv K⟫ ] ] ]

set_option maxHeartbeats 16000000 in
/-- **The resumption after the label lattice request on the word RAM**: it writes the outcome
`(step4Co …).resume (label fr) a`, within `labelTime` instructions and cells. -/
theorem labelP_exec {R : CoRep n n'} {G : Matrix (Fin n) (Fin n) ℚ}
    {G' : Matrix (Fin n') (Fin n') ℚ} (hR : Compat R G G') {w : ℕ} (hw : 2 ≤ w)
    (x : Data (zone K + 64)) {f : ℕ} {fr : Step4CoFrame n n'} {a : Ans n n'}
    (hx : EntryAt K G G' w f x)
    (hst : StateAt (LatticeCoW.hermiteOf O) G G' w x.mem (x.regs pa) (.label fr) f)
    (ha : R.AnsAt.At w x.mem (x.regs pb) a f) (hfit : Fits w (f + labelTime K w G G' fr a)) :
    ∃ y, ExecWithin w (labelP K) x y (labelTime K w G G' fr a) ∧
      YieldAt R (stateRep (LatticeCoW.hermiteOf O) G G') w y.mem (y.regs res)
        (step4CoResume BS PF MO (LatticeCoW.hermiteOf O) G G' (.label fr) a) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + labelTime K w G G' fr a ∧
      (∀ c < f, y.mem c = x.mem c) ∧ ∀ j ∈ keepF K, y.regs j = x.regs j := by
  obtain ⟨PA, hPA⟩ : ∃ p, x.regs pa = p := ⟨_, rfl⟩
  obtain ⟨PB, hPB⟩ : ∃ p, x.regs pb = p := ⟨_, rfl⟩
  rw [hPA] at hst
  rw [hPB] at ha
  obtain ⟨hpa1, -, hfrA⟩ := hst
  have hoa := hR.ans ha
  have c₀ := hx.h0
  have c₁ := hx.h1
  have hf := hx.hf
  have p1 : Fits w (PA + 1) := hfit.of_le (by omega)
  cases a with
  | none =>
    obtain ⟨hpb, hpb0⟩ := hoa
    have hT : labelTime K w G G' fr none = 10 := rfl
    have hres : step4CoResume BS PF MO (LatticeCoW.hermiteOf O) G G' (.label fr) none =
        .done none := rfl
    rw [hT, hres]
    rw [hT] at hfit
    have g1 : Fits w (f + 1) := hfit.of_le (by omega)
    have g2 : Fits w (f + 1 + 1) := hfit.of_le (by omega)
    unfold labelP
    wram_exec [hPA, hPB, c₁, hpb0, c₀, hf]
    refine ⟨?_, by wram_simp; omega, by wram_simp; omega, fun c hc => by wram_simp, fun j hj => ?_⟩
    · wram_simp
      refine ⟨by omega, by cell_tac, ?_⟩
      rw [Function.update_self]
      exact R.AnsAt.mono (R.AnsAt.mono_mem ha fun c hc => by
        simp (disch := omega) only [Function.update_of_ne]) (by omega)
    · have a := keepF_ne' K j hj
      have n₁ := a ta (by simp)
      have n₂ := a pfr (by simp)
      have n₃ := a res (by simp)
      have n₄ := a frontier (by simp)
      wram_simp
  | some C =>
    obtain ⟨hpb, hpb1, hC⟩ := hoa
    set HO := LatticeCoW.hermiteOf O with hHO
    set Y := labelsF G fr.Eb fr.X with hYdef
    set Y' := labelsF G' fr.Eb' fr.X' with hY'def
    set SY := singletonRecords Y with hSY
    set SY' := singletonRecords Y' with hSY'
    obtain ⟨RT, hRT⟩ : ∃ t, (match PF.run G G' C SY SY' with
        | none => 0
        | some p => advTime K w G G' fr (C.withRep p.1 p.2) [] (step4CoPairs G G' fr)) = t :=
      ⟨_, rfl⟩
    have hT : labelTime K w G G' fr (some C) = ShellCoW.singCost Y.length +
        ShellCoW.singCost Y'.length + K.P.time w G G' C SY SY' + 100 + RT := by
      rw [← hRT]; rfl
    have hlab : step4CoLabel PF G G' fr (some C) =
        (PF.run G G' C SY SY').map fun p => C.withRep p.1 p.2 := rfl
    have hres₀ : step4CoResume BS PF MO HO G G' (.label fr) (some C) =
        match step4CoLabel PF G G' fr (some C) with
        | none => .done none
        | some C' => step4CoAdvance BS PF MO HO G G' fr C' [] (step4CoPairs G G' fr) := rfl
    rw [hT]
    rw [hT] at hfit
    have p2 : Fits w (PB + 1) := hfit.of_le (by omega)
    have hff : Fits w f := hfit.of_le (by omega)
    have c₂ := hx.h2
    unfold labelP
    wram_exec [hPA, hPB, c₁, hpb1, c₀]
    refine WP.name fun x₁ hx₁ => ?_
    have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
    have e₁ : ∀ k : Fin (zone K + 64), k ≠ ta → k ≠ pfr → k ≠ pc → x₁.regs k = x.regs k := by
      intro k a₁ a₂ a₃; subst hx₁; wram_simp
    have x₁pfr : x₁.regs pfr = x.mem (PA + 1) := by subst hx₁; wram_simp [hPA, c₁]
    have x₁pc : x₁.regs pc = x.mem (PB + 1) := by subst hx₁; wram_simp [hPB, c₁]
    have x₁f : x₁.regs frontier = f := by rw [e₁ frontier (by simp) (by simp) (by simp), hf]
    have x₁c1 : x₁.regs cOne = 1 := by rw [e₁ cOne (by simp) (by simp) (by simp), c₁]
    have hfr₁ : FrameAt HO G G' w x₁.mem (x₁.regs pfr) fr f := by rw [x₁pfr, em₁]; exact hfrA
    -- 1. the frame fields
    wram_call (loadFr_exec K x₁ hfr₁ x₁c1 hff)
      with y₂ ⟨hm₂, hdd₂, hpy1₂, hpy2₂, hpt1₂, hpt2₂, hlen1₂, hlen2₂, hk₂⟩
    have E₂ : ∀ k : Fin (zone K + 64), k ≠ ta → k ≠ pfr → k ≠ pc → k ≠ dd → k ≠ py1 → k ≠ py2 →
        k ≠ pt1 → k ≠ pt2 → k ≠ len1 → k ≠ len2 → y₂.regs k = x.regs k :=
      fun k d₁ d₂ d₃ d₄ d₅ d₆ d₇ d₈ d₉ d₁₀ => by
        rw [hk₂ k d₁ d₄ d₅ d₆ d₇ d₈ d₉ d₁₀, e₁ k d₁ d₂ d₃]
    have y₂f : y₂.regs frontier = f := by
      rw [E₂ frontier (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
        (by simp) (by simp) (by simp), hf]
    have y₂pfr : y₂.regs pfr = x.mem (PA + 1) := by
      rw [hk₂ pfr (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
        (by simp), x₁pfr]
    have y₂pc : y₂.regs pc = x.mem (PB + 1) := by
      rw [hk₂ pc (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
        (by simp), x₁pc]
    have my₂ : y₂.mem = x.mem := by rw [hm₂, em₁]
    -- 2. the singleton records of `Y`
    wram_exec
    refine WP.name fun x₃ hx₃ => ?_
    have em₃ : x₃.mem = y₂.mem := by subst hx₃; rfl
    have e₃ : ∀ k : Fin (zone K + 64), k ≠ ab → x₃.regs k = y₂.regs k := by
      intro k a₁; subst hx₃; wram_simp
    have x₃ab : x₃.regs ab = y₂.regs py1 := by subst hx₃; wram_simp
    have x₃f : x₃.regs frontier = f := by rw [e₃ frontier (by simp), y₂f]
    have q₃ : VecListAt w x₃.mem (x₃.regs ab) Y.get f := by rw [x₃ab, em₃]; exact hpy1₂
    have fit₃ : Fits w (f + ShellCoW.singCost Y.length) := hfit.of_le (by omega)
    wram_call (sing1_exec K hw x₃ x₃f q₃ fit₃) with y₄ ⟨hS₄, hlo₄, hhi₄, hm₄, hk₄⟩
    obtain ⟨F₄, hF₄⟩ : ∃ F, y₄.regs frontier = F := ⟨_, rfl⟩
    rw [hF₄] at hS₄ hlo₄ hhi₄
    obtain ⟨PS, hPS⟩ : ∃ p, y₄.regs ao = p := ⟨_, rfl⟩
    rw [hPS] at hS₄
    have m₄ : ∀ c < f, y₄.mem c = x.mem c := fun c hc => by rw [hm₄ c hc, em₃, my₂]
    have E₄ : ∀ k : Fin (zone K + 64), zone K ≤ (k : ℕ) → k ≠ ao → k ≠ frontier → k ≠ ab →
        y₄.regs k = y₂.regs k := fun k hk d₁ d₂ d₃ => by rw [hk₄ k hk d₁ d₂, e₃ k d₃]
    -- 3. the singleton records of `Y'`
    wram_exec [hPS]
    refine WP.name fun x₅ hx₅ => ?_
    have em₅ : x₅.mem = y₄.mem := by subst hx₅; rfl
    have e₅ : ∀ k : Fin (zone K + 64), k ≠ tc → k ≠ ab → x₅.regs k = y₄.regs k := by
      intro k a₁ a₂; subst hx₅; wram_simp
    have x₅tc : x₅.regs tc = PS := by subst hx₅; wram_simp [hPS]
    have x₅ab : x₅.regs ab = y₄.regs py2 := by subst hx₅; wram_simp
    have x₅f : x₅.regs frontier = F₄ := by rw [e₅ frontier (by simp) (by simp), hF₄]
    have q₅ : VecListAt w x₅.mem (x₅.regs ab) Y'.get F₄ := by
      rw [x₅ab, em₅, E₄ py2 (by simp) (by simp) (by simp) (by simp)]
      exact Proj.vecListAt_mono (hpy2₂.mono_mem fun c hc => by rw [m₄ c hc, my₂]) hlo₄
    have fit₅ : Fits w (F₄ + ShellCoW.singCost Y'.length) := hfit.of_le (by omega)
    wram_call (sing1_exec K hw x₅ x₅f q₅ fit₅) with y₅ ⟨hS₅, hlo₅, hhi₅, hm₅, hk₅⟩
    obtain ⟨F₅, hF₅⟩ : ∃ F, y₅.regs frontier = F := ⟨_, rfl⟩
    rw [hF₅] at hS₅ hlo₅ hhi₅
    obtain ⟨PS', hPS'⟩ : ∃ p, y₅.regs ao = p := ⟨_, rfl⟩
    rw [hPS'] at hS₅
    have m₅ : ∀ c < F₄, y₅.mem c = y₄.mem c := fun c hc => by rw [hm₅ c hc, em₅]
    have E₅ : ∀ k : Fin (zone K + 64), zone K ≤ (k : ℕ) → k ≠ ao → k ≠ frontier → k ≠ tc →
        k ≠ ab → y₅.regs k = y₄.regs k := fun k hk d₁ d₂ d₃ d₄ => by
      rw [hk₅ k hk d₁ d₂, e₅ k d₃ d₄]
    -- 4. the point filter
    wram_exec [hPS']
    refine WP.name fun x₆ hx₆ => ?_
    have em₆ : x₆.mem = y₅.mem := by subst hx₆; rfl
    have e₆ : ∀ k : Fin (zone K + 64), k ≠ aw → k ≠ ab → x₆.regs k = y₅.regs k := by
      intro k a₁ a₂; subst hx₆; wram_simp
    have x₆aw : x₆.regs aw = PS' := by subst hx₆; wram_simp [hPS']
    have x₆ab : x₆.regs ab = y₅.regs tc := by subst hx₆; wram_simp
    have P₆ : ∀ k : Fin (zone K + 64), zone K ≤ (k : ℕ) → k ≠ aw → k ≠ ab → k ≠ ao →
        k ≠ frontier → k ≠ tc → x₆.regs k = y₂.regs k := fun k hk d₁ d₂ d₃ d₄ d₅ => by
      rw [e₆ k d₁ d₂, E₅ k hk d₃ d₄ d₅ d₂, E₄ k hk d₃ d₄ d₂]
    have m₆ : ∀ c < f, x₆.mem c = x.mem c := fun c hc => by
      rw [em₆, m₅ c (by omega), m₄ c hc]
    have v₁ : x₆.regs beta = radix w := by
      rw [P₆ beta (by simp) (by simp) (by simp) (by simp) (by simp) (by simp),
        E₂ beta (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
          (by simp) (by simp)]
      exact hx.hbeta
    have v₂ : x₆.regs half = w / 2 := by
      rw [P₆ half (by simp) (by simp) (by simp) (by simp) (by simp) (by simp),
        E₂ half (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
          (by simp) (by simp)]
      exact hx.hhalf
    have v₃ : x₆.regs frontier = F₅ := by rw [e₆ frontier (by simp) (by simp), hF₅]
    have v₄ : MatAt w x₆.mem (x₆.regs pg1) G F₅ := by
      rw [P₆ pg1 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp),
        E₂ pg1 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
          (by simp) (by simp)]
      exact RatVec.matAt_mono (hx.hpg1.mono_mem m₆) (by omega)
    have v₅ : MatAt w x₆.mem (x₆.regs pg2) G' F₅ := by
      rw [P₆ pg2 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp),
        E₂ pg2 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
          (by simp) (by simp)]
      exact RatVec.matAt_mono (hx.hpg2.mono_mem m₆) (by omega)
    have v₆ : CosetAt w x₆.mem (x₆.regs pc) C F₅ := by
      rw [P₆ pc (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), y₂pc]
      exact (hC.mono_mem m₆).mono (by omega)
    have v₇ : ShellCoW.RecordListAt w x₆.mem (x₆.regs ab) SY F₅ := by
      rw [x₆ab, hk₅ tc (by simp) (by simp) (by simp), x₅tc, em₆]
      exact (hS₄.mono_mem m₅).mono hlo₅
    have v₈ : ShellCoW.RecordListAt w x₆.mem (x₆.regs aw) SY' F₅ := by
      rw [x₆aw, em₆]; exact hS₅
    have fit₆ : Fits w (F₅ + K.P.time w G G' C SY SY' + 20) := hfit.of_le (by omega)
    wram_call (pf1_exec K hw x₆ hx.hG hx.hG' v₁ v₂ v₃ v₄ v₅ v₆ v₇ v₈ fit₆)
      with y₆ ⟨hO₆, hlo₆, hhi₆, hm₆, hk₆⟩
    obtain ⟨F₆, hF₆⟩ : ∃ F, y₆.regs frontier = F := ⟨_, rfl⟩
    rw [hF₆] at hO₆ hlo₆ hhi₆
    obtain ⟨PFO, hPFO⟩ : ∃ p, y₆.regs pfo = p := ⟨_, rfl⟩
    rw [hPFO] at hO₆
    have P₇ : ∀ k : Fin (zone K + 64), zone K ≤ (k : ℕ) → k ≠ aw → k ≠ ab → k ≠ ao →
        k ≠ frontier → k ≠ tc → k ≠ pfo → y₆.regs k = y₂.regs k :=
      fun k hk d₁ d₂ d₃ d₄ d₅ d₆ => by rw [hk₆ k hk d₆ d₄, P₆ k hk d₁ d₂ d₃ d₄ d₅]
    have m₇ : ∀ c < f, y₆.mem c = x.mem c := fun c hc => by rw [hm₆ c (by omega), m₆ c hc]
    have w₀ : y₆.regs cZero = 0 := by
      rw [P₇ cZero (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp),
        E₂ cZero (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
          (by simp) (by simp)]
      exact c₀
    have w₁ : y₆.regs cOne = 1 := by
      rw [P₇ cOne (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp),
        E₂ cOne (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
          (by simp) (by simp)]
      exact c₁
    have w₂ : y₆.regs cTwo = 2 := by
      rw [P₇ cTwo (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp),
        E₂ cTwo (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
          (by simp) (by simp)]
      exact c₂
    have keep₇ : ∀ j ∈ keepF K, y₆.regs j = x.regs j := by
      intro j hj
      have a := keepF_ne' K j hj
      have hz : zone K ≤ (j : ℕ) := zone_le_of_loopRegs K j (mem_loopRegs_of_keepF K j hj)
      rw [P₇ j hz (a aw (by simp)) (a ab (by simp)) (a ao (by simp)) (a frontier (by simp))
        (a tc (by simp)) (a pfo (by simp)), E₂ j (a ta (by simp)) (a pfr (by simp))
        (a pc (by simp)) (a dd (by simp)) (a py1 (by simp)) (a py2 (by simp)) (a pt1 (by simp))
        (a pt2 (by simp)) (a len1 (by simp)) (a len2 (by simp))]
    cases hrun : PF.run G G' C SY SY' with
    | none =>
      rw [hrun] at hO₆ hlab hRT
      obtain ⟨hpfo, hpfo0⟩ := hO₆
      have hres : step4CoResume BS PF MO HO G G' (.label fr) (some C) = .done none := by
        rw [hres₀, hlab]; rfl
      rw [hres]
      have g1 : Fits w (F₆ + 1 + 1) := hfit.of_le (by omega)
      have g2 : Fits w (F₆ + 1 + 1 + 1) := hfit.of_le (by omega)
      have g3 : Fits w (F₆ + 1 + 1 + 1 + 1) := hfit.of_le (by omega)
      wram_exec [hPFO, hpfo0, w₀, w₁, w₂, hF₆]
      refine ⟨?_, by wram_simp; omega, by wram_simp; omega,
        fun c hc => by wram_simp; exact m₇ c hc, fun j hj => ?_⟩
      · wram_simp
        refine ⟨by omega, by cell_tac, ?_⟩
        rw [Function.update_self]
        exact hR.ans_mk ⟨by omega, by cell_tac⟩
      · have a := keepF_ne' K j hj
        have n₁ := a pfin (by simp)
        have n₂ := a res (by simp)
        have n₃ := a ta (by simp)
        have n₄ := a frontier (by simp)
        wram_simp
        exact keep₇ j hj
    | some p =>
      obtain ⟨r, gs⟩ := p
      rw [hrun] at hO₆ hlab
      have hRT' : advTime K w G G' fr (C.withRep r gs) [] (step4CoPairs G G' fr) = RT := by
        rw [← hRT, hrun]
      have hO₆' := hO₆
      obtain ⟨hpfo, hpfo1, -, -⟩ := hO₆'
      have hres : step4CoResume BS PF MO HO G G' (.label fr) (some C) =
          step4CoAdvance BS PF MO HO G G' fr (C.withRep r gs) [] (step4CoPairs G G' fr) := by
        rw [hres₀, hlab]; rfl
      rw [hres]
      wram_exec [hPFO, hpfo1, w₀]
      refine WP.name fun x₇ hx₇ => ?_
      have em₇ : x₇.mem = y₆.mem := by subst hx₇; rfl
      have e₇ : ∀ k : Fin (zone K + 64), k ≠ ta → x₇.regs k = y₆.regs k := by
        intro k a₁; subst hx₇; wram_simp
      have u₁ : x₇.regs frontier = F₆ := by rw [e₇ frontier (by simp), hF₆]
      have u₂ : x₇.regs cOne = 1 := by rw [e₇ cOne (by simp), w₁]
      have u₃ : x₇.regs cTwo = 2 := by rw [e₇ cTwo (by simp), w₂]
      have u₄ : CosetAt w x₇.mem (x₇.regs pc) C F₆ := by
        rw [e₇ pc (by simp), P₇ pc (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
          (by simp), y₂pc, em₇]
        exact (hC.mono_mem m₇).mono (by omega)
      have u₅ : ShellCoW.OptRepGensAt w x₇.mem (x₇.regs pfo) (some (r, gs)) F₆ := by
        rw [e₇ pfo (by simp), hPFO, em₇]; exact hO₆
      have u₆ : Fits w (F₆ + 4) := hfit.of_le (by omega)
      wram_call (with1_exec K x₇ u₁ u₂ u₃ u₄ u₅ u₆) with y₈ ⟨hW₈, hlo₈, hhi₈, hm₈, hk₈⟩
      obtain ⟨F₈, hF₈⟩ : ∃ F, y₈.regs frontier = F := ⟨_, rfl⟩
      rw [hF₈] at hW₈ hlo₈ hhi₈
      obtain ⟨PW, hPW⟩ : ∃ p, y₈.regs ao = p := ⟨_, rfl⟩
      rw [hPW] at hW₈
      have z₀ : y₈.regs cZero = 0 := by
        rw [hk₈ cZero (by simp) (by simp) (by simp) (by simp) (by simp), e₇ cZero (by simp), w₀]
      wram_exec [hPW, z₀]
      refine WP.name fun x₉ hx₉ => ?_
      have em₉ : x₉.mem = y₈.mem := by subst hx₉; rfl
      have e₉ : ∀ k : Fin (zone K + 64), k ≠ pc → k ≠ hd → k ≠ cnt → k ≠ ii → k ≠ jj →
          x₉.regs k = y₈.regs k := by
        intro k a₁ a₂ a₃ a₄ a₅; subst hx₉; wram_simp
      have x₉pc : x₉.regs pc = PW := by subst hx₉; wram_simp [hPW]
      have x₉hd : x₉.regs hd = 0 := by subst hx₉; wram_simp [z₀]
      have x₉cnt : x₉.regs cnt = 0 := by subst hx₉; wram_simp [z₀]
      have x₉ii : x₉.regs ii = 0 := by subst hx₉; wram_simp [z₀]
      have x₉jj : x₉.regs jj = 0 := by subst hx₉; wram_simp [z₀]
      have P₉ : ∀ k : Fin (zone K + 64), zone K ≤ (k : ℕ) → k ≠ pc → k ≠ hd → k ≠ cnt →
          k ≠ ii → k ≠ jj → k ≠ ta → k ≠ tb → k ≠ ao → k ≠ frontier → k ≠ aw → k ≠ ab →
          k ≠ tc → k ≠ pfo → x₉.regs k = y₂.regs k :=
        fun k hk d₁ d₂ d₃ d₄ d₅ d₆ d₇ d₈ d₉ d₁₀ d₁₁ d₁₂ d₁₃ => by
          rw [e₉ k d₁ d₂ d₃ d₄ d₅, hk₈ k hk d₆ d₇ d₈ d₉, e₇ k d₆,
            P₇ k hk d₁₀ d₁₁ d₈ d₉ d₁₂ d₁₃]
      have m₉ : ∀ c < f, x₉.mem c = x.mem c := fun c hc => by
        rw [em₉, hm₈ c (by omega), em₇, m₇ c hc]
      have hF₉ : x₉.regs frontier = F₈ := by
        rw [e₉ frontier (by simp) (by simp) (by simp) (by simp) (by simp), hF₈]
      have hfF : f ≤ F₈ := by omega
      have Q : ∀ k : Fin (zone K + 64), k ∈ loopRegs K → k ≠ pfr → k ≠ pc → k ≠ dd →
          k ≠ py1 → k ≠ py2 → k ≠ pt1 → k ≠ pt2 → k ≠ len1 → k ≠ len2 →
          x₉.regs k = x.regs k := fun k hk d₁ d₂ d₃ d₄ d₅ d₆ d₇ d₈ d₉ => by
        have b := loopRegs_ne' K k hk
        rw [P₉ k (zone_le_of_loopRegs K k hk) d₂ (b hd (by simp)) (b cnt (by simp))
          (b ii (by simp)) (b jj (by simp)) (b ta (by simp)) (b tb (by simp)) (b ao (by simp))
          (b frontier (by simp)) (b aw (by simp)) (b ab (by simp)) (b tc (by simp))
          (b pfo (by simp)), E₂ k (b ta (by simp)) d₁ d₂ d₃ d₄ d₅ d₆ d₇ d₈ d₉]
      have R₉ : ∀ k : Fin (zone K + 64), k ∈ [pfr, dd, py1, py2, pt1, pt2, len1, len2] →
          x₉.regs k = y₂.regs k := by
        intro k hk
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
        rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          exact P₉ _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
            (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      have my₂' : ∀ c < f, x₉.mem c = y₂.mem c := fun c hc => by rw [m₉ c hc, my₂]
      have hL : LoopAt K G G' w fr (C.withRep r gs) [] x₉ :=
        { hbeta := by rw [Q beta (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
            (by simp) (by simp) (by simp) (by simp)]; exact hx.hbeta
          hhalf := by rw [Q half (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
            (by simp) (by simp) (by simp) (by simp)]; exact hx.hhalf
          h0 := by rw [Q cZero (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
            (by simp) (by simp) (by simp) (by simp)]; exact c₀
          h1 := by rw [Q cOne (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
            (by simp) (by simp) (by simp) (by simp)]; exact c₁
          h2 := by rw [Q cTwo (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
            (by simp) (by simp) (by simp) (by simp)]; exact c₂
          hG := hx.hG
          hG' := hx.hG'
          hpg1 := by
            rw [Q pg1 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
              (by simp) (by simp) (by simp), hF₉]
            exact RatVec.matAt_mono (hx.hpg1.mono_mem m₉) hfF
          hpg2 := by
            rw [Q pg2 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
              (by simp) (by simp) (by simp), hF₉]
            exact RatVec.matAt_mono (hx.hpg2.mono_mem m₉) hfF
          hpfr := by
            rw [R₉ pfr (by simp), y₂pfr, hF₉]
            exact (hfrA.mono_mem m₉).mono hfF
          hdd := by rw [R₉ dd (by simp)]; exact hdd₂
          hpy1 := by
            rw [R₉ py1 (by simp), hF₉]; exact Proj.vecListAt_mono (hpy1₂.mono_mem my₂') hfF
          hpy2 := by
            rw [R₉ py2 (by simp), hF₉]; exact Proj.vecListAt_mono (hpy2₂.mono_mem my₂') hfF
          hpt1 := by rw [R₉ pt1 (by simp), hF₉]; exact (hpt1₂.mono_mem my₂').mono hfF
          hpt2 := by rw [R₉ pt2 (by simp), hF₉]; exact (hpt2₂.mono_mem my₂').mono hfF
          hlen1 := by rw [R₉ len1 (by simp)]; exact hlen1₂
          hlen2 := by rw [R₉ len2 (by simp)]; exact hlen2₂
          hpc := by rw [x₉pc, em₉, hF₉]; exact hW₈
          hhd := trivial
          hcnt := x₉cnt }
      have hI : IdxAt G G' fr (step4CoPairs G G' fr) (x₉.regs ii) (x₉.regs jj) := by
        rw [x₉ii, x₉jj]
        exact ⟨Nat.zero_le _, Or.inr rfl, fun _ => rfl, by simp⟩
      have hlo₉ : f ≤ x₉.regs frontier := by rw [hF₉]; exact hfF
      have hhi₉ : x₉.regs frontier +
          advTime K w G G' fr (C.withRep r gs) [] (step4CoPairs G G' fr) ≤
          f + (ShellCoW.singCost Y.length + ShellCoW.singCost Y'.length +
            K.P.time w G G' C SY SY' + 100 + RT) := by rw [hF₉, hRT']; omega
      wram_call (adv_exec K hR hw x₉ hL hI hlo₉ hhi₉ hfit) with y ⟨hY, hlo', hhi', hm', hk'⟩
      refine ⟨by omega, hY, hlo', hhi', fun c hc => by rw [hm' c hc, m₉ c hc], fun j hj => ?_⟩
      rw [hk' j hj, Q j (mem_loopRegs_of_keepF K j hj) (keepF_ne' K j hj pfr (by simp))
        (keepF_ne' K j hj pc (by simp)) (keepF_ne' K j hj dd (by simp))
        (keepF_ne' K j hj py1 (by simp)) (keepF_ne' K j hj py2 (by simp))
        (keepF_ne' K j hj pt1 (by simp)) (keepF_ne' K j hj pt2 (by simp))
        (keepF_ne' K j hj len1 (by simp)) (keepF_ne' K j hj len2 (by simp))]

end Label

/-- **The bound of the resumption after a shell request** with the answer `a`: the extension by
the centers (`postCost a`), the new row and the table loop from the next label pair. -/
def postTime (K : Codes BS PF MO O) (w : ℕ) (G : Matrix (Fin n) (Fin n) ℚ)
    (G' : Matrix (Fin n') (Fin n') ℚ) (fr : Step4CoFrame n n') (C : CosetF n n')
    (tbl : Step4CoTable n n') (q : Vec n × Vec n') (rest : List (Vec n × Vec n'))
    (a : Ans n n') : ℕ :=
  postCost a + advTime K w G G' fr C (step4CoEntry G G' fr q a :: tbl) rest + 80

section Post

variable (K : Codes BS PF MO O)

/-- **The resumption after a shell request** (state `[1, →fr, →C, →tbl, |tbl|, i, j, →o, →o']`
at `pa`, answer at `pb`): the answer extended by the centers (`rdpost1`) as the row of the pair
`(Y[i], Y'[j])`, then the table loop from the next pair. -/
def postP : Code .standard (zone K + 64) := ram[
  ta ← pa + cOne; pfr ← *ta; ta ← ta + cOne; pc ← *ta; ta ← ta + cOne; hd ← *ta;
  ta ← ta + cOne; cnt ← *ta; ta ← ta + cOne; ii ← *ta; ta ← ta + cOne; jj ← *ta;
  ta ← ta + cOne; po1 ← *ta; ta ← ta + cOne; po2 ← *ta;
  ⟪loadFr K⟫;
  pans ← pb; ⟪rdpost1 K⟫; pfin ← ao;
  ⟪rowStep K⟫;
  ⟪adv K⟫ ]

set_option maxHeartbeats 16000000 in
/-- **The resumption after a shell request on the word RAM**: it writes the outcome
`(step4Co …).resume (fiber fr C tbl q rest) a`, within `postTime` instructions and cells. -/
theorem postP_exec {R : CoRep n n'} {G : Matrix (Fin n) (Fin n) ℚ}
    {G' : Matrix (Fin n') (Fin n') ℚ} (hR : Compat R G G') {w : ℕ} (hw : 2 ≤ w)
    (x : Data (zone K + 64)) {f : ℕ} {fr : Step4CoFrame n n'} {C : CosetF n n'}
    {tbl : Step4CoTable n n'} {q : Vec n × Vec n'} {rest : List (Vec n × Vec n')}
    {a : Ans n n'} (hx : EntryAt K G G' w f x)
    (hst : StateAt (LatticeCoW.hermiteOf O) G G' w x.mem (x.regs pa) (.fiber fr C tbl q rest) f)
    (ha : R.AnsAt.At w x.mem (x.regs pb) a f)
    (hfit : Fits w (f + postTime K w G G' fr C tbl q rest a)) :
    ∃ y, ExecWithin w (postP K) x y (postTime K w G G' fr C tbl q rest a) ∧
      YieldAt R (stateRep (LatticeCoW.hermiteOf O) G G') w y.mem (y.regs res)
        (step4CoResume BS PF MO (LatticeCoW.hermiteOf O) G G' (.fiber fr C tbl q rest) a)
        (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + postTime K w G G' fr C tbl q rest a ∧
      (∀ c < f, y.mem c = x.mem c) ∧ ∀ j ∈ keepF K, y.regs j = x.regs j := by
  set HO := LatticeCoW.hermiteOf O with hHO
  set Y := labelsF G fr.Eb fr.X with hYdef
  set Y' := labelsF G' fr.Eb' fr.X' with hY'def
  obtain ⟨PA, hPA⟩ : ∃ p, x.regs pa = p := ⟨_, rfl⟩
  obtain ⟨PB, hPB⟩ : ∃ p, x.regs pb = p := ⟨_, rfl⟩
  rw [hPA] at hst
  rw [hPB] at ha
  obtain ⟨hp8, -, hfrS, hCS, htbS, hcntS, hiS, hjS, hqS, hoS, ho'S⟩ := hst
  obtain ⟨i, hi⟩ : ∃ i, x.mem (PA + 5) = i := ⟨_, rfl⟩
  obtain ⟨j, hj⟩ : ∃ j, x.mem (PA + 6) = j := ⟨_, rfl⟩
  rw [hi] at hiS hqS
  rw [hj] at hjS hqS
  have hdrop := drop_pairsOf Y Y' hiS hjS
  rw [← step4CoPairs_eq] at hdrop
  rw [hdrop] at hqS
  obtain ⟨hq, hrest⟩ := List.cons.inj hqS
  subst hq hrest
  set o := centerF G (fiberF G fr.Eb fr.X Y[i]) with ho
  set o' := centerF G' (fiberF G' fr.Eb' fr.X' Y'[j]) with ho'
  set e := a.map fun C => centerExtend C o o' with he
  have hres : step4CoResume BS PF MO HO G G' (.fiber fr C tbl (Y[i], Y'[j])
      ((step4CoPairs G G' fr).drop (i * Y'.length + j + 1))) a =
      step4CoAdvance BS PF MO HO G G' fr C (((Y[i], Y'[j]), e) :: tbl)
        ((step4CoPairs G G' fr).drop (i * Y'.length + j + 1)) := rfl
  have hT : postTime K w G G' fr C tbl (Y[i], Y'[j])
      ((step4CoPairs G G' fr).drop (i * Y'.length + j + 1)) a = postCost a +
      advTime K w G G' fr C (((Y[i], Y'[j]), e) :: tbl)
        ((step4CoPairs G G' fr).drop (i * Y'.length + j + 1)) + 80 := rfl
  rw [hres, hT]
  rw [hT] at hfit
  set rest := (step4CoPairs G G' fr).drop (i * Y'.length + j + 1) with hrestdef
  have hlen := length_le_advTime K w G G' fr C rest (((Y[i], Y'[j]), e) :: tbl)
  rw [List.length_cons] at hlen
  have c₀ := hx.h0
  have c₁ := hx.h1
  have hf := hx.hf
  have hfr₀ : FrameAt HO G G' w x.mem (x.mem (PA + 1)) fr f := hfrS
  have hC₀ : CosetAt w x.mem (x.mem (PA + 1 + 1)) C f := hCS
  have htb₀ : TblAt w x.mem (x.mem (PA + 1 + 1 + 1)) tbl f := htbS
  have hcnt₀ : x.mem (PA + 1 + 1 + 1 + 1) = tbl.length := hcntS
  have hi₀ : x.mem (PA + 1 + 1 + 1 + 1 + 1) = i := hi
  have hj₀ : x.mem (PA + 1 + 1 + 1 + 1 + 1 + 1) = j := hj
  have hoS₀ : VecAt w x.mem (x.mem (PA + 1 + 1 + 1 + 1 + 1 + 1 + 1)) o f := hoS
  have ho'S₀ : VecAt w x.mem (x.mem (PA + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1)) o' f := ho'S
  have fp : ∀ c, c ≤ 8 → Fits w (PA + c) := fun c hc => hfit.of_le (by omega)
  have p1 : Fits w (PA + 1) := fp 1 (by omega)
  have p2 : Fits w (PA + 1 + 1) := fp 2 (by omega)
  have p3 : Fits w (PA + 1 + 1 + 1) := fp 3 (by omega)
  have p4 : Fits w (PA + 1 + 1 + 1 + 1) := fp 4 (by omega)
  have p5 : Fits w (PA + 1 + 1 + 1 + 1 + 1) := fp 5 (by omega)
  have p6 : Fits w (PA + 1 + 1 + 1 + 1 + 1 + 1) := fp 6 (by omega)
  have p7 : Fits w (PA + 1 + 1 + 1 + 1 + 1 + 1 + 1) := fp 7 (by omega)
  have p8 : Fits w (PA + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) := fp 8 (by omega)
  have hff : Fits w f := hfit.of_le (by omega)
  unfold postP
  wram_exec [hPA, c₁, hcnt₀, hi₀, hj₀]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have e₁ : ∀ k : Fin (zone K + 64), k ≠ ta → k ≠ pfr → k ≠ pc → k ≠ hd → k ≠ cnt → k ≠ ii →
      k ≠ jj → k ≠ po1 → k ≠ po2 → x₁.regs k = x.regs k := by
    intro k a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉; subst hx₁; wram_simp
  have x₁pfr : x₁.regs pfr = x.mem (PA + 1) := by subst hx₁; wram_simp [hPA, c₁]
  have x₁pc : x₁.regs pc = x.mem (PA + 1 + 1) := by subst hx₁; wram_simp [hPA, c₁]
  have x₁hd : x₁.regs hd = x.mem (PA + 1 + 1 + 1) := by subst hx₁; wram_simp [hPA, c₁]
  have x₁cnt : x₁.regs cnt = tbl.length := by subst hx₁; wram_simp [hPA, c₁, hcnt₀]
  have x₁ii : x₁.regs ii = i := by subst hx₁; wram_simp [hPA, c₁, hi₀]
  have x₁jj : x₁.regs jj = j := by subst hx₁; wram_simp [hPA, c₁, hj₀]
  have x₁po1 : x₁.regs po1 = x.mem (PA + 1 + 1 + 1 + 1 + 1 + 1 + 1) := by
    subst hx₁; wram_simp [hPA, c₁]
  have x₁po2 : x₁.regs po2 = x.mem (PA + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) := by
    subst hx₁; wram_simp [hPA, c₁]
  have x₁c1 : x₁.regs cOne = 1 := by
    rw [e₁ cOne (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp), c₁]
  have hfr₁ : FrameAt HO G G' w x₁.mem (x₁.regs pfr) fr f := by rw [x₁pfr, em₁]; exact hfr₀
  -- 1. the frame fields
  wram_call (loadFr_exec K x₁ hfr₁ x₁c1 hff)
    with y₂ ⟨hm₂, hdd₂, hpy1₂, hpy2₂, hpt1₂, hpt2₂, hlen1₂, hlen2₂, hk₂⟩
  have E₂ : ∀ k : Fin (zone K + 64), k ≠ ta → k ≠ dd → k ≠ py1 → k ≠ py2 → k ≠ pt1 → k ≠ pt2 →
      k ≠ len1 → k ≠ len2 → k ≠ pfr → k ≠ pc → k ≠ hd → k ≠ cnt → k ≠ ii → k ≠ jj → k ≠ po1 →
      k ≠ po2 → y₂.regs k = x.regs k :=
    fun k d₁ d₂ d₃ d₄ d₅ d₆ d₇ d₈ d₉ d₁₀ d₁₁ d₁₂ d₁₃ d₁₄ d₁₅ d₁₆ => by
      rw [hk₂ k d₁ d₂ d₃ d₄ d₅ d₆ d₇ d₈, e₁ k d₁ d₉ d₁₀ d₁₁ d₁₂ d₁₃ d₁₄ d₁₅ d₁₆]
  have F₂ : ∀ k : Fin (zone K + 64), k ∈ [pfr, pc, hd, cnt, ii, jj, po1, po2] →
      y₂.regs k = x₁.regs k := by
    intro k hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact hk₂ _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  have my₂ : y₂.mem = x.mem := by rw [hm₂, em₁]
  have y₂f : y₂.regs frontier = f := by
    rw [E₂ frontier (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)]
    exact hf
  -- 2. the answer extended by the centers
  wram_exec
  refine WP.name fun x₃ hx₃ => ?_
  have em₃ : x₃.mem = y₂.mem := by subst hx₃; rfl
  have e₃ : ∀ k : Fin (zone K + 64), k ≠ pans → x₃.regs k = y₂.regs k := by
    intro k a₁; subst hx₃; wram_simp
  have x₃pans : x₃.regs pans = PB := by
    subst hx₃; wram_simp
    rw [E₂ pb (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), hPB]
  have b₁ : x₃.regs frontier = f := by rw [e₃ frontier (by simp), y₂f]
  have b₂ : OptCosetAt w x₃.mem (x₃.regs pans) a f := by
    rw [x₃pans, em₃, my₂]; exact hR.ans ha
  have b₃ : VecAt w x₃.mem (x₃.regs po1) o f := by
    rw [e₃ po1 (by simp), F₂ po1 (by simp), x₁po1, em₃, my₂]; exact hoS₀
  have b₄ : VecAt w x₃.mem (x₃.regs po2) o' f := by
    rw [e₃ po2 (by simp), F₂ po2 (by simp), x₁po2, em₃, my₂]; exact ho'S₀
  have b₅ : Fits w (f + postCost a) := hfit.of_le (by omega)
  wram_call (rdpost1_exec K hw x₃ b₁ b₂ b₃ b₄ b₅) with y₄ ⟨hA₄, hlo₄, hhi₄, hm₄, hk₄⟩
  obtain ⟨F₄, hF₄⟩ : ∃ F, y₄.regs frontier = F := ⟨_, rfl⟩
  rw [hF₄] at hA₄ hlo₄ hhi₄
  obtain ⟨PE, hPE⟩ : ∃ p, y₄.regs ao = p := ⟨_, rfl⟩
  rw [hPE] at hA₄
  -- 3. the row
  wram_exec [hPE]
  refine WP.name fun x₅ hx₅ => ?_
  have em₅ : x₅.mem = y₄.mem := by subst hx₅; rfl
  have e₅ : ∀ k : Fin (zone K + 64), k ≠ pfin → x₅.regs k = y₄.regs k := by
    intro k a₁; subst hx₅; wram_simp
  have x₅pfin : x₅.regs pfin = PE := by subst hx₅; wram_simp [hPE]
  have P₅ : ∀ k : Fin (zone K + 64), zone K ≤ (k : ℕ) → k ≠ pfin → k ≠ ao → k ≠ frontier →
      k ≠ pans → x₅.regs k = y₂.regs k := fun k hk d₁ d₂ d₃ d₄ => by
    rw [e₅ k d₁, hk₄ k hk d₂ d₃, e₃ k d₄]
  have m₅ : ∀ c < f, x₅.mem c = x.mem c := fun c hc => by rw [em₅, hm₄ c hc, em₃, my₂]
  have hF₅ : x₅.regs frontier = F₄ := by rw [e₅ frontier (by simp), hF₄]
  have hfF : f ≤ F₄ := hlo₄
  have Q : ∀ k : Fin (zone K + 64), k ∈ loopRegs K → k ≠ pfr → k ≠ pc → k ≠ dd → k ≠ py1 →
      k ≠ py2 → k ≠ pt1 → k ≠ pt2 → k ≠ len1 → k ≠ len2 → x₅.regs k = x.regs k :=
    fun k hk d₁ d₂ d₃ d₄ d₅ d₆ d₇ d₈ d₉ => by
      have b := loopRegs_ne' K k hk
      rw [P₅ k (zone_le_of_loopRegs K k hk) (b pfin (by simp)) (b ao (by simp))
        (b frontier (by simp)) (b pans (by simp)), E₂ k (b ta (by simp)) d₃ d₄ d₅ d₆ d₇ d₈ d₉
        d₁ d₂ (b hd (by simp)) (b cnt (by simp)) (b ii (by simp)) (b jj (by simp))
        (b po1 (by simp)) (b po2 (by simp))]
  have R₅ : ∀ k : Fin (zone K + 64), k ∈ [pfr, pc, hd, cnt, ii, jj, dd, py1, py2, pt1, pt2,
      len1, len2] → x₅.regs k = y₂.regs k := by
    intro k hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact P₅ _ (by simp) (by simp) (by simp) (by simp) (by simp)
  have my₅ : ∀ c < f, x₅.mem c = y₂.mem c := fun c hc => by rw [m₅ c hc, my₂]
  have hL₅ : LoopAt K G G' w fr C tbl x₅ :=
    { hbeta := by rw [Q beta (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
        (by simp) (by simp) (by simp) (by simp)]; exact hx.hbeta
      hhalf := by rw [Q half (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
        (by simp) (by simp) (by simp) (by simp)]; exact hx.hhalf
      h0 := by rw [Q cZero (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
        (by simp) (by simp) (by simp) (by simp)]; exact c₀
      h1 := by rw [Q cOne (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
        (by simp) (by simp) (by simp) (by simp)]; exact c₁
      h2 := by rw [Q cTwo (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
        (by simp) (by simp) (by simp) (by simp)]; exact hx.h2
      hG := hx.hG
      hG' := hx.hG'
      hpg1 := by
        rw [Q pg1 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
          (by simp) (by simp) (by simp), hF₅]
        exact RatVec.matAt_mono (hx.hpg1.mono_mem m₅) hfF
      hpg2 := by
        rw [Q pg2 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
          (by simp) (by simp) (by simp), hF₅]
        exact RatVec.matAt_mono (hx.hpg2.mono_mem m₅) hfF
      hpfr := by
        rw [R₅ pfr (by simp), F₂ pfr (by simp), x₁pfr, hF₅]
        exact (hfr₀.mono_mem m₅).mono hfF
      hdd := by rw [R₅ dd (by simp)]; exact hdd₂
      hpy1 := by
        rw [R₅ py1 (by simp), hF₅]; exact Proj.vecListAt_mono (hpy1₂.mono_mem my₅) hfF
      hpy2 := by
        rw [R₅ py2 (by simp), hF₅]; exact Proj.vecListAt_mono (hpy2₂.mono_mem my₅) hfF
      hpt1 := by rw [R₅ pt1 (by simp), hF₅]; exact (hpt1₂.mono_mem my₅).mono hfF
      hpt2 := by rw [R₅ pt2 (by simp), hF₅]; exact (hpt2₂.mono_mem my₅).mono hfF
      hlen1 := by rw [R₅ len1 (by simp)]; exact hlen1₂
      hlen2 := by rw [R₅ len2 (by simp)]; exact hlen2₂
      hpc := by
        rw [R₅ pc (by simp), F₂ pc (by simp), x₁pc, hF₅]; exact (hC₀.mono_mem m₅).mono hfF
      hhd := by
        rw [R₅ hd (by simp), F₂ hd (by simp), x₁hd, hF₅]
        exact TblAt.mono hfF (TblAt.mono_mem m₅ htb₀)
      hcnt := by rw [R₅ cnt (by simp), F₂ cnt (by simp)]; exact x₁cnt }
  have c₅i : x₅.regs ii = i := by rw [R₅ ii (by simp), F₂ ii (by simp)]; exact x₁ii
  have c₅j : x₅.regs jj = j := by rw [R₅ jj (by simp), F₂ jj (by simp)]; exact x₁jj
  have c₅e : OptCosetAt w x₅.mem (x₅.regs pfin) e (x₅.regs frontier) := by
    rw [x₅pfin, em₅, hF₅]; exact hA₄
  have c₅f : Fits w (x₅.regs frontier + 5) := by rw [hF₅]; exact hfit.of_le (by omega)
  have c₅l : Fits w (tbl.length + 1) := hfit.of_le (by omega)
  wram_call (rowStep_exec K x₅ hL₅ c₅i c₅j hiS hjS c₅e c₅f c₅l)
    with y₆ ⟨hL₆, hI₆, hF₆, hm₆, hk₆⟩
  rw [hF₅] at hF₆ hm₆
  -- 4. the table loop
  have hlo₆ : f ≤ y₆.regs frontier := by rw [hF₆]; omega
  have hhi₆ : y₆.regs frontier + advTime K w G G' fr C (((Y[i], Y'[j]), e) :: tbl) rest ≤
      f + (postCost a + advTime K w G G' fr C (((Y[i], Y'[j]), e) :: tbl) rest + 80) := by
    rw [hF₆]; omega
  have hL₆' : LoopAt K G G' w fr C (((Y[i], Y'[j]), e) :: tbl) y₆ := hL₆
  have hI₆' : IdxAt G G' fr rest (y₆.regs ii) (y₆.regs jj) := hI₆
  wram_call (adv_exec K hR hw y₆ hL₆' hI₆' hlo₆ hhi₆ hfit) with y ⟨hY, hlo', hhi', hm', hk'⟩
  refine ⟨by omega, hY, hlo', hhi', fun c hc => by rw [hm' c hc, hm₆ c (by omega), m₅ c hc],
    fun k hk => ?_⟩
  have b := keepF_ne' K k hk
  rw [hk' k hk, hk₆ k (b ta (by simp)) (b tb (by simp)) (b tc (by simp)) (b pent (by simp))
    (b hd (by simp)) (b frontier (by simp)) (b cnt (by simp)) (b jj (by simp)) (b ii (by simp)),
    Q k (mem_loopRegs_of_keepF K k hk) (b pfr (by simp)) (b pc (by simp)) (b dd (by simp))
    (b py1 (by simp)) (b py2 (by simp)) (b pt1 (by simp)) (b pt2 (by simp)) (b len1 (by simp))
    (b len2 (by simp))]

end Post

/-- **The bound of a resumption of Step 4** (`TransitionCode.resumeTime`): after the label
lattice request `labelTime`, after a shell request `postTime`, each with `20` instructions for the
constants and the dispatch. -/
def resumeTime (K : Codes BS PF MO O) (w : ℕ) (G : Matrix (Fin n) (Fin n) ℚ)
    (G' : Matrix (Fin n') (Fin n') ℚ) : Step4CoState n n' → Ans n n' → ℕ
  | .label fr, a => labelTime K w G G' fr a + 20
  | .fiber fr C tbl q rest, a => postTime K w G G' fr C tbl q rest a + 20

section Resume

variable (K : Codes BS PF MO O)

/-- **The resume code of Step 4**: the constants, the Gram matrices from the environment, then
`labelP` or `postP` on the tag of the state. -/
def resume : Code .standard (zone K + 64) := ram[
  cZero ← #0; cOne ← #1; cTwo ← #2; cThree ← #3; cFour ← #4;
  pg1 ← *env; ta ← env + cOne; pg2 ← *ta; ta ← *pa;
  if ta = cZero then [ ⟪labelP K⟫ ] else [ ⟪postP K⟫ ] ]

set_option maxHeartbeats 8000000 in
/-- **The resume code on the word RAM**, in the form of `TransitionCode.exec_resume`: from a
suspended state `st` at `pa` (`stateRep`), the answer `a` at `pb` and the environment at `env`, it
writes the outcome `(step4Co BS PF MO (hermiteOf O) G G').resume st a` and puts its address in
`res`, within `resumeTime K w G G' st a` instructions and cells, preserving `env`, `beta` and
`half`. -/
theorem resume_exec {R : CoRep n n'} {G : Matrix (Fin n) (Fin n) ℚ}
    {G' : Matrix (Fin n') (Fin n') ℚ} (hR : Compat R G G') {w : ℕ} (x : Data (zone K + 64))
    {f : ℕ} {st : Step4CoState n n'} {a : Ans n n'} (hw : 2 ≤ w)
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (henv : R.EnvAt.At w x.mem (x.regs env) () f)
    (hst : (stateRep (LatticeCoW.hermiteOf O) G G').At w x.mem (x.regs pa) st f)
    (ha : R.AnsAt.At w x.mem (x.regs pb) a f) (hfit : Fits w (f + resumeTime K w G G' st a)) :
    CitedRun w (resume K) x frontier [env, beta, half] f (resumeTime K w G G' st a)
      fun y => YieldAt R (stateRep (LatticeCoW.hermiteOf O) G G') w y.mem (y.regs res)
        ((step4Co BS PF MO (LatticeCoW.hermiteOf O) G G').resume st a) (y.regs frontier) := by
  have henv' := hR.env henv
  obtain ⟨ENV, hENV⟩ : ∃ p, x.regs env = p := ⟨_, rfl⟩
  obtain ⟨PA, hPA⟩ : ∃ p, x.regs pa = p := ⟨_, rfl⟩
  rw [hENV] at henv'
  obtain ⟨he1, hM1, hM2, hG, hG'⟩ := henv'
  have hM2' : MatAt w x.mem (x.mem (ENV + 1)) G' f := hM2
  have hres : (step4Co BS PF MO (LatticeCoW.hermiteOf O) G G').resume st a =
      step4CoResume BS PF MO (LatticeCoW.hermiteOf O) G G' st a := rfl
  rw [hres]
  have hst₀ : StateAt (LatticeCoW.hermiteOf O) G G' w x.mem PA st f := by rw [← hPA]; exact hst
  have hpos : 20 ≤ resumeTime K w G G' st a := by cases st <;> simp only [resumeTime] <;> omega
  have f1 : Fits w 1 := hfit.of_le (by omega)
  have f2 : Fits w 2 := hfit.of_le (by omega)
  have f3 : Fits w 3 := hfit.of_le (by omega)
  have f4 : Fits w 4 := hfit.of_le (by omega)
  have pe : Fits w (ENV + 1) := hfit.of_le (by omega)
  show ∃ y, _
  unfold resume
  cases st with
  | label fr =>
    obtain ⟨hp1, hp0, -⟩ := hst₀
    have hT : resumeTime K w G G' (.label fr) a = labelTime K w G G' fr a + 20 := rfl
    rw [hT] at hfit ⊢
    wram_exec [hENV, hPA, hp0]
    refine WP.name fun x₁ hx₁ => ?_
    have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
    have e₁ : ∀ k : Fin (zone K + 64), k ≠ cZero → k ≠ cOne → k ≠ cTwo → k ≠ cThree →
        k ≠ cFour → k ≠ pg1 → k ≠ pg2 → k ≠ ta → x₁.regs k = x.regs k := by
      intro k a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈; subst hx₁; wram_simp
    have E : EntryAt K G G' w f x₁ :=
      { hbeta := by
          rw [e₁ beta (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
            (by simp)]; exact hbeta
        hhalf := by
          rw [e₁ half (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
            (by simp)]; exact hhalf
        hf := by
          rw [e₁ frontier (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
            (by simp) (by simp)]; exact hf
        h0 := by subst hx₁; wram_simp
        h1 := by subst hx₁; wram_simp
        h2 := by subst hx₁; wram_simp
        hG := hG
        hG' := hG'
        hpg1 := by subst hx₁; wram_simp [hENV]; exact hM1
        hpg2 := by subst hx₁; wram_simp [hENV]; exact hM2' }
    have hst₁ : StateAt (LatticeCoW.hermiteOf O) G G' w x₁.mem (x₁.regs pa) (.label fr) f := by
      rw [e₁ pa (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp),
        em₁]; exact hst
    have ha₁ : R.AnsAt.At w x₁.mem (x₁.regs pb) a f := by
      rw [e₁ pb (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp),
        em₁]; exact ha
    have hfit₁ : Fits w (f + labelTime K w G G' fr a) := hfit.of_le (by omega)
    wram_call (labelP_exec K hR hw x₁ E hst₁ ha₁ hfit₁) with y ⟨hY, hlo, hhi, hm, hk⟩
    refine ⟨by omega, hY, hlo, by omega, fun c hc => by rw [hm c hc, em₁], fun i hi => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl <;>
      rw [hk _ (by simp), e₁ _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
        (by simp) (by simp)]
  | fiber fr C tbl q rest =>
    obtain ⟨hp8, hp1, -⟩ := hst₀
    have hp1' : x.mem PA ≠ 0 := by rw [hp1]; omega
    have hT : resumeTime K w G G' (.fiber fr C tbl q rest) a =
        postTime K w G G' fr C tbl q rest a + 20 := rfl
    rw [hT] at hfit ⊢
    wram_exec [hENV, hPA, hp1]
    refine WP.name fun x₁ hx₁ => ?_
    have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
    have e₁ : ∀ k : Fin (zone K + 64), k ≠ cZero → k ≠ cOne → k ≠ cTwo → k ≠ cThree →
        k ≠ cFour → k ≠ pg1 → k ≠ pg2 → k ≠ ta → x₁.regs k = x.regs k := by
      intro k a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈; subst hx₁; wram_simp
    have E : EntryAt K G G' w f x₁ :=
      { hbeta := by
          rw [e₁ beta (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
            (by simp)]; exact hbeta
        hhalf := by
          rw [e₁ half (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
            (by simp)]; exact hhalf
        hf := by
          rw [e₁ frontier (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
            (by simp) (by simp)]; exact hf
        h0 := by subst hx₁; wram_simp
        h1 := by subst hx₁; wram_simp
        h2 := by subst hx₁; wram_simp
        hG := hG
        hG' := hG'
        hpg1 := by subst hx₁; wram_simp [hENV]; exact hM1
        hpg2 := by subst hx₁; wram_simp [hENV]; exact hM2' }
    have hst₁ : StateAt (LatticeCoW.hermiteOf O) G G' w x₁.mem (x₁.regs pa)
        (.fiber fr C tbl q rest) f := by
      rw [e₁ pa (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp),
        em₁]; exact hst
    have ha₁ : R.AnsAt.At w x₁.mem (x₁.regs pb) a f := by
      rw [e₁ pb (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp),
        em₁]; exact ha
    have hfit₁ : Fits w (f + postTime K w G G' fr C tbl q rest a) := hfit.of_le (by omega)
    wram_call (postP_exec K hR hw x₁ E hst₁ ha₁ hfit₁) with y ⟨hY, hlo, hhi, hm, hk⟩
    refine ⟨by omega, hY, hlo, by omega, fun c hc => by rw [hm c hc, em₁], fun i hi => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl <;>
      rw [hk _ (by simp), e₁ _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
        (by simp) (by simp)]

end Resume

/-! ### The transition code of Step 4 -/

/-- **The transition code of Step 4** (`TransitionCode`, the `T4` of `ShellCoW.SubCodes`) for
shared representations `R` meeting `Compat`, from the codes `K` (the cited `SquareHNFCode`, the
point filter and the assembly of Lemma 18): arguments `ShellCoW.Step4ArgAt` (`argRep`), states
`stateRep`, programs `start K` and `resume K`, bounds `startTime` and `resumeTime`. -/
def transitionCode {R : CoRep n n'} {G : Matrix (Fin n) (Fin n) ℚ}
    {G' : Matrix (Fin n') (Fin n') ℚ} (hR : Compat R G G') (K : Codes BS PF MO O) :
    TransitionCode R (step4Co BS PF MO (LatticeCoW.hermiteOf O) G G') where
  ArgAt := argRep
  StateAt := stateRep (LatticeCoW.hermiteOf O) G G'
  r := zone K + 64
  startCode := start K
  resumeCode := resume K
  pa := pa
  pb := pb
  env := env
  beta := beta
  half := half
  frontier := frontier
  res := res
  roles_nodup := by simp
  startTime := fun _ a => startTime K G G' a
  resumeTime := fun w st a => resumeTime K w G G' st a
  exec_start := @fun _ x _ _ hw hbeta hhalf hf henv harg hfit =>
    start_exec K hR x hw hbeta hhalf hf henv harg hfit
  exec_resume := @fun _ x _ _ _ hw hbeta hhalf hf henv hst ha hfit =>
    resume_exec K hR x hw hbeta hhalf hf henv hst ha hfit

/-- **Step 4 for the shared representations of the recursion** `LatticeCoW.coRep G G'`. -/
def coRepTransitionCode (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ)
    (K : Codes BS PF MO O) :
    TransitionCode (LatticeCoW.coRep G G') (step4Co BS PF MO (LatticeCoW.hermiteOf O) G G') :=
  transitionCode (compat_coRep G G') K

/-- **The argument records of Step 4** written by the shell step (`ShellCoW.Step4ArgAt`) are the
arguments of `transitionCode`; so `arg4 := fun _ h => h` in `ShellCoW.SubCodes`. -/
theorem transitionCode_argAt {R : CoRep n n'} {G : Matrix (Fin n) (Fin n) ℚ}
    {G' : Matrix (Fin n') (Fin n') ℚ} (hR : Compat R G G') (K : Codes BS PF MO O) {w : ℕ}
    {m : ℕ → ℕ} {p f : ℕ} {a : Machine.Step4Args n n'} :
    (transitionCode hR K).ArgAt.At w m p a f ↔ ShellCoW.Step4ArgAt w m p a f :=
  Iff.rfl

/-- The code part of the transition code of Step 4: it depends only on the codes `K`. -/
def step4Data (K : Codes BS PF MO O) : TopLevelW.CodeData :=
  ⟨zone K + 64, start K, resume K, pa, pb, env, beta, half, frontier, res, by simp⟩

/-- **The program of Step 4 does not depend on the instance** (the rule "one fixed program"): on
every instance (ranks `n`, `n'`, Gram matrices `G`, `G'`, shared representations `R`), the code
part `codeData` of `transitionCode hR K` is `step4Data K`, which mentions only the codes `K`
(proof `rfl`). -/
theorem codeData_transitionCode {R : CoRep n n'} {G : Matrix (Fin n) (Fin n) ℚ}
    {G' : Matrix (Fin n') (Fin n') ℚ} (hR : Compat R G G') (K : Codes BS PF MO O) :
    TopLevelW.codeData (transitionCode hR K) = step4Data K :=
  rfl

/-- **The code part of Step 4 is the same term on any two instances** (ranks, Gram matrices,
shared representations), for the same codes `K` (proof `rfl`). -/
theorem codeData_transitionCode_eq {m m' : ℕ} {R : CoRep n n'} {G : Matrix (Fin n) (Fin n) ℚ}
    {G' : Matrix (Fin n') (Fin n') ℚ} (hR : Compat R G G') {R₂ : CoRep m m'}
    {H : Matrix (Fin m) (Fin m) ℚ} {H' : Matrix (Fin m') (Fin m') ℚ} (hR₂ : Compat R₂ H H')
    (K : Codes BS PF MO O) :
    TopLevelW.codeData (transitionCode hR K) = TopLevelW.codeData (transitionCode hR₂ K) :=
  rfl

end Step4CoW

end SingleExponentialLIP.WordRAM
