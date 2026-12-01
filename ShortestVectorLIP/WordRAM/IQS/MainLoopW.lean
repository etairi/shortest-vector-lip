import ShortestVectorLIP.WordRAM.IQS.MainRound
import ShortestVectorLIP.WordRAM.IQS.TopSpecs
import ShortestVectorLIP.WordRAM.IQS.DataConst

/-!
# [IQS18] on the word RAM, XX: the main loop

The main loop `ncCertificate MaxMinorFinder.bareiss (iqsRoundUpOpt MaxMinorFinder.bareiss) B = mainLoop … (n + 1) 1 0`
of [IQS18] Thm. 1.5 (`ShrunkSubspace/IQS/MainLoop.lean`) on the word RAM, for codes `IR`, `RG`, `SP` of the rank
increment, the regularity lemma and the preimage, in the register layout of `MainLoopSpec` (`TopSpecs.lean`: `704`
registers, roles `mlPb`, `mlBeta`, `mlHalf`, `mlFrontier`, `mlRes`). It proves no numbered lemma of the paper.

* **Program form**: the states of the loop are those of `mainLoopState` (`BoundsBaseLoop.lean`); a round that returns
  `next` extends a reached state (`mainLoopState_snoc`), and the loop from a reached state is the rest of the loop
  (`mainLoop_of_state`).
* **`MainLoopW`**: the start state `⟨1, 0⟩` (the zero family of `ConstMatW`, `DataConst.lean`), then at most `n + 1`
  rounds (`MainRoundW`): tag `1` (`next`) continues with the new state; tag `0` (`done`) marks the state found and
  tag `2` (`fail`) stops (the counter jumps to the fuel); the output is the optional state (`OptStateAt`).

The sizes enter as one hypothesis `MainLoopHyp B dB β b K h`: every reached state (at most `n` rounds) has blow-up size
at most `dB` and satisfies the size hypothesis of a round (`MainRoundHyp`). For `B = squarePad A` it follows from the
round invariant (`mainLoopInv_of_mainLoopState`) and the Level-F bounds of the main loop.

## Cost

`time IR RG SP p n dB β b K h = (n + 1)(roundTime + 2) + (n + 1) · MainRoundW.time … + famTime p 1 + famAlloc p 1 +
n + 60`, `roundTime = MainRoundW.time IR RG SP p n dB β b K h + 20`.
-/

namespace ShortestVectorLIP.WordRAM.IqsW

open Cslib.WordRAM Cslib.WordRAM.Multiword ShortestVectorLIP.WordRAM ShortestVectorLIP.ShrunkSubspace

/-! ### The program form of the main loop -/

section Forms

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] (F : MaxMinorFinder K) (RU : RoundUpOpt K) {p n : ℕ}
  (B : Fin p → Matrix (Fin n) (Fin n) K)

omit [CharZero K] in
/-- **A round that returns `next` extends a reached state.** -/
theorem mainLoopState_snoc :
    ∀ (k d₀ : ℕ) (X₀ : Fin p → Matrix (Fin d₀) (Fin d₀) K) (s : Σ d, (Fin p → Matrix (Fin d) (Fin d) K))
      {d' : ℕ} {X' : Fin p → Matrix (Fin d') (Fin d') K},
      mainLoopState F RU B k d₀ X₀ = some s → mainRound F RU B s.1 s.2 = .next d' X' →
      mainLoopState F RU B (k + 1) d₀ X₀ = some ⟨d', X'⟩
  | 0, d₀, X₀, s, d', X', h, hr => by
    rw [mainLoopState, Option.some.injEq] at h
    subst h
    simp only [mainLoopState, hr]
  | k + 1, d₀, X₀, s, d', X', h, hr => by
    cases h₀ : mainRound F RU B d₀ X₀ with
    | done => simp only [mainLoopState, h₀] at h; exact absurd h (by simp)
    | fail => simp only [mainLoopState, h₀] at h; exact absurd h (by simp)
    | next d₁ X₁ =>
      simp only [mainLoopState, h₀] at h
      have := mainLoopState_snoc k d₁ X₁ s h hr
      simp only [mainLoopState, h₀]
      exact this

omit [CharZero K] in
/-- **The loop from a reached state is the rest of the loop.** -/
theorem mainLoop_of_state :
    ∀ (k f d₀ : ℕ) (X₀ : Fin p → Matrix (Fin d₀) (Fin d₀) K) (s : Σ d, (Fin p → Matrix (Fin d) (Fin d) K)),
      mainLoopState F RU B k d₀ X₀ = some s → mainLoop F RU B (f + k) d₀ X₀ = mainLoop F RU B f s.1 s.2
  | 0, f, d₀, X₀, s, h => by
    rw [mainLoopState, Option.some.injEq] at h
    subst h
    rfl
  | k + 1, f, d₀, X₀, s, h => by
    cases h₀ : mainRound F RU B d₀ X₀ with
    | done => simp only [mainLoopState, h₀] at h; exact absurd h (by simp)
    | fail => simp only [mainLoopState, h₀] at h; exact absurd h (by simp)
    | next d₁ X₁ =>
      simp only [mainLoopState, h₀] at h
      rw [show f + (k + 1) = f + k + 1 by omega]
      simp only [mainLoop, h₀]
      exact mainLoop_of_state k f d₁ X₁ s h

end Forms

/-- **The size hypothesis of the main loop**: every state reached in at most `n` rounds from `⟨1, 0⟩` has blow-up size
at most `dB` and satisfies the size hypothesis of a round. -/
def MainLoopHyp {p n : ℕ} (B : Fin p → Matrix (Fin n) (Fin n) ℚ) (dB β b K h : ℕ) : Prop :=
  ∀ (k : ℕ) (s : Σ d, (Fin p → Matrix (Fin d) (Fin d) ℚ)), k ≤ n →
    mainLoopState MaxMinorFinder.bareiss (iqsRoundUpOpt MaxMinorFinder.bareiss) B k 1 0 = some s →
    s.1 ≤ dB ∧ MainRoundHyp B s.2 β b K h

namespace MainLoopW

/-- `MainRoundW` bank: the family. -/
abbrev bmPb : Fin 704 := 624
/-- `MainRoundW` bank: `d`. -/
abbrev bmD : Fin 704 := 625
/-- `MainRoundW` bank: the coefficients. -/
abbrev bmPx : Fin 704 := 626
/-- `MainRoundW` bank: the radix. -/
abbrev bmBeta : Fin 704 := 627
/-- `MainRoundW` bank: `w / 2`. -/
abbrev bmHalf : Fin 704 := 628
/-- `MainRoundW` bank: the frontier. -/
abbrev bmFr : Fin 704 := 629
/-- `MainRoundW` bank: the result. -/
abbrev bmRes : Fin 704 := 630
/-- `ConstMatW` bank: the size `d` of the zero matrices. -/
abbrev cfK : Fin 704 := 0
/-- `ConstMatW` bank: the frontier. -/
abbrev cfFr : Fin 704 := 2
/-- `ConstMatW` bank: the family. -/
abbrev cfRes : Fin 704 := 3
/-- `ConstMatW` bank: `p`. -/
abbrev cfNp : Fin 704 := 16
/-- Constant one. -/
abbrev uOne : Fin 704 := 640
/-- Constant zero. -/
abbrev uZero : Fin 704 := 641
/-- `p`. -/
abbrev uP : Fin 704 := 642
/-- `n`. -/
abbrev uN : Fin 704 := 643
/-- The fuel `n + 1`. -/
abbrev uFuel : Fin 704 := 644
/-- The counter. -/
abbrev uI : Fin 704 := 645
/-- The current state. -/
abbrev uSt : Fin 704 := 646
/-- Whether a round returned `done`. -/
abbrev uFound : Fin 704 := 647
/-- Scratch. -/
abbrev uS : Fin 704 := 648
/-- The size of the current state. -/
abbrev uD : Fin 704 := 649
/-- The coefficients of the current state. -/
abbrev uX : Fin 704 := 650
/-- The result of a round. -/
abbrev uQ : Fin 704 := 651
/-- Its tag. -/
abbrev uTag : Fin 704 := 652
/-- Scratch frontier. -/
abbrev uF : Fin 704 := 653
/-- Scratch. -/
abbrev uT : Fin 704 := 654

/-- The bank of `ConstMatW`. -/
theorem h24 : 24 ≤ 704 := by norm_num
/-- The bank of `MainRoundW`. -/
theorem h640 : 640 ≤ 704 := by norm_num

/-- **One round**: `MainRoundW` on the current state; `next` continues with the new state, `done` marks the state found,
`fail` stops. -/
def body (IR : IncRankSpec) (RG : RegularizeSpec) (SP : PreSpec) : Code .standard 704 := ram[
  uD ← *uSt; uS ← uSt + uOne; uX ← *uS;
  bmPb ← mlPb; bmD ← uD; bmPx ← uX; bmBeta ← mlBeta; bmHalf ← mlHalf; bmFr ← mlFrontier;
  ⟪(MainRoundW.program IR RG SP).rename (natBank h640)⟫;
  uQ ← bmRes; mlFrontier ← bmFr; uTag ← *uQ;
  if uTag = uOne then [ uS ← uQ + uOne; uSt ← *uS; uI ← uI + uOne ]
  else [ if uTag = uZero then [ uFound ← uOne; uI ← uFuel ] else [ uI ← uFuel ] ] ]

/-- **The main loop on the word RAM**, for the codes `IR`, `RG`, `SP`. -/
def program (IR : IncRankSpec) (RG : RegularizeSpec) (SP : PreSpec) : Code .standard 704 := ram[
  uOne ← #1; uZero ← #0; uP ← *mlPb; uS ← mlPb + uOne; uN ← *uS; uFuel ← uN + uOne;
  cfK ← uOne; cfNp ← uP; cfFr ← mlFrontier;
  ⟪ConstMatW.famProgram.rename (natBank h24)⟫;
  uX ← cfRes; uF ← cfFr;
  *uF ← uOne; uS ← uF + uOne; *uS ← uX; uSt ← uF; uF ← uS + uOne; mlFrontier ← uF; uI ← #0; uFound ← #0;
  while uI < uFuel do [ ⟪body IR RG SP⟫ ];
  if uFound = uOne then [ uS ← mlFrontier; *uS ← uOne; uT ← uS + uOne; *uT ← uSt; mlRes ← uS;
    mlFrontier ← uT + uOne ]
  else [ uS ← mlFrontier; *uS ← uZero; mlRes ← uS; uT ← uS + uOne; mlFrontier ← uT + uOne ] ]

/-- The instruction bound of one round. -/
def roundTime (IR : IncRankSpec) (RG : RegularizeSpec) (SP : PreSpec) (p n dB β b K h : ℕ) : ℕ :=
  MainRoundW.time IR RG SP p n dB β b K h + 20

/-- **The instruction bound of `MainLoopW`** (also the cell bound). -/
def time (IR : IncRankSpec) (RG : RegularizeSpec) (SP : PreSpec) (p n dB β b K h : ℕ) : ℕ :=
  (n + 1) * (roundTime IR RG SP p n dB β b K h + 2) + (n + 1) * MainRoundW.time IR RG SP p n dB β b K h +
    ConstMatW.famTime p 1 + ConstMatW.famAlloc p 1 + n + 60

/-- **`time` is monotone** in all its arguments. -/
theorem time_mono (IR : IncRankSpec) (RG : RegularizeSpec) (SP : PreSpec)
    {p n dB β b K h p' n' dB' β' b' K' h' : ℕ} (hp : p ≤ p') (hn : n ≤ n') (hd : dB ≤ dB') (hβ : β ≤ β')
    (hb : b ≤ b') (hK : K ≤ K') (hh : h ≤ h') :
    time IR RG SP p n dB β b K h ≤ time IR RG SP p' n' dB' β' b' K' h' := by
  have h1 := MainRoundW.time_mono IR RG SP hp hn hd hβ hb hK hh
  unfold time roundTime ConstMatW.famTime ConstMatW.famAlloc
  have h2 := Nat.mul_le_mul (show n + 1 ≤ n' + 1 by omega) (show MainRoundW.time IR RG SP p n dB β b K h + 20 + 2 ≤
    MainRoundW.time IR RG SP p' n' dB' β' b' K' h' + 20 + 2 by omega)
  have h3 := Nat.mul_le_mul (show n + 1 ≤ n' + 1 by omega) h1
  omega

/-! ### The loop -/

/-- The registers written by the loop (besides the bank below `640`). -/
def loopRegs : List (Fin 704) := [uD, uS, uX, uQ, mlFrontier, uTag, uSt, uI, uFound]

/-- **The invariant of the loop**, from the data `x₀` at its start (counter `0`, fuel `n + 1`): the registers from `640`
on outside `loopRegs` are those of `x₀`, memory below `F` is unchanged, the frontier has advanced by at most `T` per
round, and the current state `(d, X)` (`StateAt` at `uSt`) is reached in `k ≤ i` rounds; either `i = k` and no round
returned `done`, or the counter jumped to the fuel at a state whose round returned `done` (flag `1`) or `fail`. -/
def Inv (w : ℕ) (x₀ : Data 704) {p n : ℕ} (B : Fin p → Matrix (Fin n) (Fin n) ℚ) (F T : ℕ) (y : Data 704) : Prop :=
  (∀ j : Fin 704, 640 ≤ j.val → j ∉ loopRegs → y.regs j = x₀.regs j) ∧ (∀ a < F, y.mem a = x₀.mem a) ∧
    y.regs uI ≤ n + 1 ∧ F ≤ y.regs mlFrontier ∧ y.regs mlFrontier ≤ F + y.regs uI * T ∧
    ∃ (k : ℕ) (s : Σ d, (Fin p → Matrix (Fin d) (Fin d) ℚ)),
      mainLoopState MaxMinorFinder.bareiss (iqsRoundUpOpt MaxMinorFinder.bareiss) B k 1 0 = some s ∧
      StateAt w y.mem (y.regs uSt) s (y.regs mlFrontier) ∧
      ((y.regs uI = k ∧ y.regs uFound = 0) ∨
        (y.regs uI = n + 1 ∧ k < n + 1 ∧
          ((y.regs uFound = 1 ∧ mainRound MaxMinorFinder.bareiss (iqsRoundUpOpt MaxMinorFinder.bareiss) B s.1 s.2 = .done) ∨
            (y.regs uFound = 0 ∧
              mainRound MaxMinorFinder.bareiss (iqsRoundUpOpt MaxMinorFinder.bareiss) B s.1 s.2 = .fail))))

set_option maxHeartbeats 16000000 in
/-- **One round.** -/
theorem body_exec (IR : IncRankSpec) (RG : RegularizeSpec) (SP : PreSpec) {w : ℕ} (hw : 2 ≤ w) (x₀ : Data 704)
    {p n dB β b K h F PB : ℕ} {B : Fin p → Matrix (Fin n) (Fin n) ℚ}
    (hpb : x₀.regs mlPb = PB) (hbeta : x₀.regs mlBeta = radix w) (hhalf : x₀.regs mlHalf = w / 2)
    (hone : x₀.regs uOne = 1) (hzero : x₀.regs uZero = 0) (hfu : x₀.regs uFuel = n + 1)
    (hB : RatFamAt w x₀.mem PB B F) (hyp : MainLoopHyp B dB β b K h)
    (hfit : Fits w (F + (n + 1) * MainRoundW.time IR RG SP p n dB β b K h)) (y : Data 704)
    (hy : Inv w x₀ B F (MainRoundW.time IR RG SP p n dB β b K h) y) (hlt : (Cond.lt uI uFuel).Holds y) :
    ∃ z, ExecWithin w (body IR RG SP) y z (roundTime IR RG SP p n dB β b K h) ∧
      Inv w x₀ B F (MainRoundW.time IR RG SP p n dB β b K h) z ∧ n + 1 - z.regs uI < n + 1 - y.regs uI := by
  obtain ⟨hregs, hmem, hIle, hFlo, hFhi, k, s, hreach, hS, hrel⟩ := hy
  have ky : ∀ j : Fin 704, 640 ≤ j.val → j ∉ loopRegs → y.regs j = x₀.regs j := hregs
  have yfu : y.regs uFuel = n + 1 := by rw [ky uFuel (by decide) (by decide), hfu]
  rw [Cond.holds_lt, yfu] at hlt
  obtain ⟨i, hi⟩ : ∃ i, y.regs uI = i := ⟨_, rfl⟩
  rw [hi] at hlt hIle hFhi hrel
  obtain ⟨hik, hfound⟩ : i = k ∧ y.regs uFound = 0 := by
    rcases hrel with e | ⟨e, -⟩
    · exact e
    · omega
  subst hik
  obtain ⟨Fy, hFy⟩ : ∃ v, y.regs mlFrontier = v := ⟨_, rfl⟩
  rw [hFy] at hFlo hFhi hS
  obtain ⟨PS, hPS⟩ : ∃ v, y.regs uSt = v := ⟨_, rfl⟩
  rw [hPS] at hS
  obtain ⟨hS1, hSd, hSx⟩ := hS
  obtain ⟨PX, hPX⟩ : ∃ v, y.mem (PS + 1) = v := ⟨_, rfl⟩
  rw [hPX] at hSx
  obtain ⟨hdB, hround⟩ := hyp i s (by omega) hreach
  set T := MainRoundW.time IR RG SP p n dB β b K h with hTdef
  have hRT : MainRoundW.time IR RG SP p n s.1 β b K h ≤ T :=
    MainRoundW.time_mono IR RG SP le_rfl le_rfl hdB le_rfl le_rfl le_rfl le_rfl
  have hA : (i + 1) * T ≤ (n + 1) * T := Nat.mul_le_mul_right _ (by omega)
  have hA' : (i + 1) * T = i * T + T := Nat.succ_mul _ _
  have yone : y.regs uOne = 1 := by rw [ky uOne (by decide) (by decide), hone]
  have yzero : y.regs uZero = 0 := by rw [ky uZero (by decide) (by decide), hzero]
  have ypb : y.regs mlPb = PB := by rw [ky mlPb (by decide) (by decide), hpb]
  have yβ : y.regs mlBeta = radix w := by rw [ky mlBeta (by decide) (by decide), hbeta]
  have yh : y.regs mlHalf = w / 2 := by rw [ky mlHalf (by decide) (by decide), hhalf]
  have hf₁ : Fits w (PS + 1) := hfit.of_le (by omega)
  have hRTdef : roundTime IR RG SP p n dB β b K h = T + 20 := rfl
  unfold body
  wram_exec [hPS, hSd, yone, hPX, ypb, yβ, yh, hFy]
  refine WP.name fun y₁ hy₁ => ?_
  have hm₁ : y₁.mem = y.mem := by subst hy₁; rfl
  have k₁ : ∀ j : Fin 704, 640 ≤ j.val → j ≠ uD → j ≠ uS → j ≠ uX → y₁.regs j = y.regs j := fun j hj n₁ n₂ n₃ => by
    have n₄ : j ≠ bmPb := fun e => by rw [e] at hj; exact absurd hj (by decide)
    have n₅ : j ≠ bmD := fun e => by rw [e] at hj; exact absurd hj (by decide)
    have n₆ : j ≠ bmPx := fun e => by rw [e] at hj; exact absurd hj (by decide)
    have n₇ : j ≠ bmBeta := fun e => by rw [e] at hj; exact absurd hj (by decide)
    have n₈ : j ≠ bmHalf := fun e => by rw [e] at hj; exact absurd hj (by decide)
    have n₉ : j ≠ bmFr := fun e => by rw [e] at hj; exact absurd hj (by decide)
    subst hy₁; wram_simp
  have hB₁ : RatFamAt w y₁.mem PB B Fy := by rw [hm₁]; exact (hB.mono_mem fun a ha => hmem a ha).mono hFlo
  have hX₁ : RatFamAt w y₁.mem PX s.2 Fy := by rw [hm₁]; exact hSx
  wram_call (MainRoundW.exec_rename IR RG SP (natBank h640) (natBank_injective _) hw y₁ (p := p) (n := n) (d := s.1)
    (β := β) (b := b) (K := K) (h := h) (F := Fy) (PB := PB) (PX := PX) (B := B) (X := s.2)
    (by subst hy₁; wram_simp [yβ]) (by subst hy₁; wram_simp [yh]) (by subst hy₁; wram_simp [hFy])
    (by subst hy₁; wram_simp [ypb]) (by subst hy₁; wram_simp [hPS, hSd]) (by subst hy₁; wram_simp [hPS, yone, hPX])
    hB₁ hX₁ hround (hfit.of_le (by omega)))
    with y₂ ⟨hR₂, hlo₂, hhi₂, hmem₂, -, -, -, -, -, hout₂⟩
  obtain ⟨Q, hQ⟩ : ∃ v, y₂.regs (natBank h640 MainRoundW.mrRes) = v := ⟨_, rfl⟩
  obtain ⟨F₂, hF₂⟩ : ∃ v, y₂.regs (natBank h640 MainRoundW.mrFrontier) = v := ⟨_, rfl⟩
  have hR : RoundResAt w y₂.mem Q (mainRound MaxMinorFinder.bareiss (iqsRoundUpOpt MaxMinorFinder.bareiss) B s.1 s.2)
      F₂ := by rw [← hQ, ← hF₂]; exact hR₂
  have hlo₂' : Fy ≤ F₂ := by rw [← hF₂]; exact hlo₂
  have hhi₂' : F₂ ≤ Fy + MainRoundW.time IR RG SP p n s.1 β b K h := by rw [← hF₂]; exact hhi₂
  have hm₂ : ∀ a < Fy, y₂.mem a = y.mem a := fun a ha => by rw [hmem₂ a ha, hm₁]
  have k₂ : ∀ j : Fin 704, 640 ≤ j.val → j ≠ uD → j ≠ uS → j ≠ uX → y₂.regs j = y.regs j := fun j hj n₁ n₂ n₃ => by
    rw [hout₂ j fun i => natBank_ne _ hj i, k₁ j hj n₁ n₂ n₃]
  have hQ' : y₂.regs bmRes = Q := hQ
  have hF₂' : y₂.regs bmFr = F₂ := hF₂
  have y₂one : y₂.regs uOne = 1 := by rw [k₂ uOne (by decide) (by decide) (by decide) (by decide), yone]
  have y₂zero : y₂.regs uZero = 0 := by rw [k₂ uZero (by decide) (by decide) (by decide) (by decide), yzero]
  have y₂fu : y₂.regs uFuel = n + 1 := by rw [k₂ uFuel (by decide) (by decide) (by decide) (by decide), yfu]
  have y₂I : y₂.regs uI = i := by rw [k₂ uI (by decide) (by decide) (by decide) (by decide), hi]
  have y₂St : y₂.regs uSt = PS := by rw [k₂ uSt (by decide) (by decide) (by decide) (by decide), hPS]
  have kz : ∀ j : Fin 704, 640 ≤ j.val → j ∉ loopRegs → y₂.regs j = x₀.regs j := fun j hj hn => by
    have hn' := hn
    simp only [loopRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn'
    obtain ⟨n₁, n₂, n₃, -, -, -, -, -, -⟩ := hn'
    rw [k₂ j hj n₁ n₂ n₃]
    exact ky j hj hn
  have hmemz : ∀ a < F, y₂.mem a = x₀.mem a := fun a ha => by rw [hm₂ a (by omega), hmem a ha]
  cases hres : mainRound MaxMinorFinder.bareiss (iqsRoundUpOpt MaxMinorFinder.bareiss) B s.1 s.2 with
  | done =>
    rw [hres] at hR
    obtain ⟨hQ1, hQ0⟩ := hR
    have hSz : StateAt w y₂.mem PS s F₂ :=
      ⟨by omega, by rw [hm₂ PS (by omega)]; exact hSd,
        by rw [hm₂ (PS + 1) (by omega), hPX]; exact (hSx.mono_mem fun a ha => hm₂ a (by omega)).mono (by omega)⟩
    wram_exec [hQ', hF₂', hQ0, y₂one, y₂zero, y₂fu]
    refine ⟨⟨fun j hj hn => ?_, fun a ha => by wram_simp; exact hmemz a ha, by wram_simp; omega,
      by wram_simp; omega, by wram_simp; nlinarith, i, s, hreach, by wram_simp [y₂St]; exact hSz,
      Or.inr ⟨by wram_simp, by omega, Or.inl ⟨by wram_simp, hres⟩⟩⟩, by wram_simp; omega⟩
    have hn' := hn
    simp only [loopRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn'
    obtain ⟨-, -, -, n₄, n₅, n₆, -, n₈, n₉⟩ := hn'
    wram_simp
    exact kz j hj hn
  | fail =>
    rw [hres] at hR
    obtain ⟨hQ1, hQ2⟩ := hR
    have hSz : StateAt w y₂.mem PS s F₂ :=
      ⟨by omega, by rw [hm₂ PS (by omega)]; exact hSd,
        by rw [hm₂ (PS + 1) (by omega), hPX]; exact (hSx.mono_mem fun a ha => hm₂ a (by omega)).mono (by omega)⟩
    have y₂found : y₂.regs uFound = 0 := by
      rw [k₂ uFound (by decide) (by decide) (by decide) (by decide), hfound]
    wram_exec [hQ', hF₂', hQ2, y₂one, y₂zero, y₂fu]
    refine ⟨⟨fun j hj hn => ?_, fun a ha => by wram_simp; exact hmemz a ha, by wram_simp; omega,
      by wram_simp; omega, by wram_simp; nlinarith, i, s, hreach, by wram_simp [y₂St]; exact hSz,
      Or.inr ⟨by wram_simp, by omega, Or.inr ⟨by wram_simp [y₂found], hres⟩⟩⟩, by wram_simp; omega⟩
    have hn' := hn
    simp only [loopRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn'
    obtain ⟨-, -, -, n₄, n₅, n₆, -, n₈, -⟩ := hn'
    wram_simp
    exact kz j hj hn
  | next d' X' =>
    rw [hres] at hR
    obtain ⟨hQ1, hQ1', hS'⟩ := hR
    obtain ⟨PS', hPS'⟩ : ∃ v, y₂.mem (Q + 1) = v := ⟨_, rfl⟩
    rw [hPS'] at hS'
    have hf₂ : Fits w (Q + 1) := hfit.of_le (by omega)
    have hf₃ : Fits w (i + 1) := hfit.of_le (by
      have hT1 : 1 ≤ T := by
        rw [hTdef]; unfold MainRoundW.time MainRoundW.frontTime; omega
      have : i + 1 ≤ (i + 1) * T := Nat.le_mul_of_pos_right _ hT1
      omega)
    have y₂found : y₂.regs uFound = 0 := by
      rw [k₂ uFound (by decide) (by decide) (by decide) (by decide), hfound]
    wram_exec [hQ', hF₂', hQ1', y₂one, hPS', y₂I]
    refine ⟨⟨fun j hj hn => ?_, fun a ha => by wram_simp; exact hmemz a ha, by wram_simp; omega, by wram_simp; omega,
      by wram_simp; rw [hA']; omega, i + 1, ⟨d', X'⟩,
      mainLoopState_snoc MaxMinorFinder.bareiss (iqsRoundUpOpt MaxMinorFinder.bareiss) B i 1 0 s hreach hres,
      by wram_simp; exact hS', Or.inl ⟨by wram_simp, by wram_simp [y₂found]⟩⟩, by wram_simp; omega⟩
    have hn' := hn
    simp only [loopRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn'
    obtain ⟨-, n₂, -, n₄, n₅, n₆, n₇, n₈, -⟩ := hn'
    wram_simp
    exact kz j hj hn

/-! ### The program -/

set_option maxHeartbeats 16000000 in
/-- **The main loop on the word RAM.** For a square family `B` of `p` rational `n × n` matrices (`RatFamAt`) below the
frontier `F` and the size hypothesis `MainLoopHyp B dB β b K h`, the program writes the optional state
`ncCertificate MaxMinorFinder.bareiss (iqsRoundUpOpt MaxMinorFinder.bareiss) B` (`OptStateAt`) within
`time IR RG SP p n dB β b K h` instructions and cells; memory below `F`, the radix, `w / 2` and `mlPb` are unchanged. -/
theorem exec (IR : IncRankSpec) (RG : RegularizeSpec) (SP : PreSpec) {w : ℕ} (hw : 2 ≤ w) (x : Data 704)
    {p n dB β b K h F PB : ℕ} {B : Fin p → Matrix (Fin n) (Fin n) ℚ}
    (hbeta : x.regs mlBeta = radix w) (hhalf : x.regs mlHalf = w / 2) (hf : x.regs mlFrontier = F)
    (hpb : x.regs mlPb = PB) (hB : RatFamAt w x.mem PB B F) (hyp : MainLoopHyp B dB β b K h)
    (hfit : Fits w (F + time IR RG SP p n dB β b K h)) :
    ∃ y, ExecWithin w (program IR RG SP) x y (time IR RG SP p n dB β b K h) ∧
      OptStateAt w y.mem (y.regs mlRes)
        (ncCertificate MaxMinorFinder.bareiss (iqsRoundUpOpt MaxMinorFinder.bareiss) B) (y.regs mlFrontier) ∧
      F ≤ y.regs mlFrontier ∧ y.regs mlFrontier ≤ F + time IR RG SP p n dB β b K h ∧ (∀ a < F, y.mem a = x.mem a) ∧
      y.regs mlBeta = radix w ∧ y.regs mlHalf = w / 2 ∧ y.regs mlPb = PB := by
  set T := MainRoundW.time IR RG SP p n dB β b K h with hTdef
  have hTt : time IR RG SP p n dB β b K h = (n + 1) * (roundTime IR RG SP p n dB β b K h + 2) + (n + 1) * T +
      ConstMatW.famTime p 1 + ConstMatW.famAlloc p 1 + n + 60 := rfl
  have hCA : ConstMatW.famAlloc p 1 = 1 * 1 + p + 16 := rfl
  have h1 : Fits w 1 := fits_one (by omega)
  have hpPB : x.mem PB = p := hB.2.1
  have hnPB : x.mem (PB + 1) = n := hB.2.2.1
  have hPBF : PB + 2 + p < F := hB.1
  have hfP : Fits w (PB + 1) := hfit.of_le (by omega)
  have hfn : Fits w (n + 1) := hfit.of_le (by rw [hTt]; omega)
  unfold program
  wram_exec [hpb, hpPB, hnPB, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have hm₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have k₁ : ∀ j : Fin 704, 640 ≤ j.val → j ≠ uOne → j ≠ uZero → j ≠ uP → j ≠ uS → j ≠ uN → j ≠ uFuel →
      x₁.regs j = x.regs j := fun j hj n₁ n₂ n₃ n₄ n₅ n₆ => by
    have n₇ : j ≠ cfK := fun e => by rw [e] at hj; exact absurd hj (by decide)
    have n₈ : j ≠ cfNp := fun e => by rw [e] at hj; exact absurd hj (by decide)
    have n₉ : j ≠ cfFr := fun e => by rw [e] at hj; exact absurd hj (by decide)
    subst hx₁; wram_simp
  wram_call (ConstMatW.famExec_rename (natBank h24) (natBank_injective _) hw x₁ (p := p) (d := 1) (f := F)
    (by subst hx₁; wram_simp [hf]) (by subst hx₁; wram_simp) (by subst hx₁; wram_simp [hpb, hpPB])
    (hfit.of_le (by rw [hTt]; omega)))
    with y₁ ⟨hZ₁, hlo₁, hhi₁, hmem₁, -, -, hout₁⟩
  obtain ⟨PZ, hPZ⟩ : ∃ v, y₁.regs (natBank h24 ConstMatW.res) = v := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁⟩ : ∃ v, y₁.regs (natBank h24 ConstMatW.frontier) = v := ⟨_, rfl⟩
  have hZ : RatFamAt w y₁.mem PZ (fun _ : Fin p => (0 : Matrix (Fin 1) (Fin 1) ℚ)) F₁ := by
    rw [← hPZ, ← hF₁]; exact hZ₁
  have hlo₁' : F ≤ F₁ := by rw [← hF₁]; exact hlo₁
  have hhi₁' : F₁ ≤ F + ConstMatW.famAlloc p 1 := by rw [← hF₁]; exact hhi₁
  have hm₁' : ∀ a < F, y₁.mem a = x.mem a := fun a ha => by rw [hmem₁ a ha, hm₁]
  have k₁' : ∀ j : Fin 704, 640 ≤ j.val → j ≠ uOne → j ≠ uZero → j ≠ uP → j ≠ uS → j ≠ uN → j ≠ uFuel →
      y₁.regs j = x.regs j := fun j hj n₁ n₂ n₃ n₄ n₅ n₆ => by
    rw [hout₁ j fun i => natBank_ne _ (by omega) i, k₁ j hj n₁ n₂ n₃ n₄ n₅ n₆]
  have hPZ' : y₁.regs cfRes = PZ := hPZ
  have hF₁' : y₁.regs cfFr = F₁ := hF₁
  have y₁one : y₁.regs uOne = 1 := by rw [hout₁ uOne fun i => natBank_ne _ (by decide) i]; subst hx₁; wram_simp
  have y₁zero : y₁.regs uZero = 0 := by rw [hout₁ uZero fun i => natBank_ne _ (by decide) i]; subst hx₁; wram_simp
  have y₁fu : y₁.regs uFuel = n + 1 := by
    rw [hout₁ uFuel fun i => natBank_ne _ (by decide) i]; subst hx₁; wram_simp [hpb, hnPB]
  have hf₂ : Fits w (F₁ + 1) := hfit.of_le (by rw [hTt]; omega)
  have hf₃ : Fits w (F₁ + 1 + 1) := hfit.of_le (by rw [hTt]; omega)
  have hRTdef : roundTime IR RG SP p n dB β b K h = T + 20 := rfl
  wram_exec [hPZ', hF₁', y₁one]
  refine WP.name fun x₀ hx₀ => ?_
  have hm₀ : ∀ a, a ≠ F₁ → a ≠ F₁ + 1 → x₀.mem a = y₁.mem a := fun a n₁ n₂ => by subst hx₀; wram_simp
  have x₀m0 : x₀.mem F₁ = 1 := by subst hx₀; wram_simp
  have x₀m1 : x₀.mem (F₁ + 1) = PZ := by subst hx₀; wram_simp
  have x₀I : x₀.regs uI = 0 := by subst hx₀; wram_simp
  have x₀found : x₀.regs uFound = 0 := by subst hx₀; wram_simp
  have x₀St : x₀.regs uSt = F₁ := by subst hx₀; wram_simp [hF₁']
  have x₀F : x₀.regs mlFrontier = F₁ + 1 + 1 := by subst hx₀; wram_simp [hF₁', y₁one]
  have x₀one : x₀.regs uOne = 1 := by subst hx₀; wram_simp [y₁one]
  have x₀zero : x₀.regs uZero = 0 := by subst hx₀; wram_simp [y₁zero]
  have x₀fu : x₀.regs uFuel = n + 1 := by subst hx₀; wram_simp [y₁fu]
  have x₀pb : x₀.regs mlPb = PB := by
    have : y₁.regs mlPb = PB := by
      rw [k₁' mlPb (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hpb]
    subst hx₀; wram_simp [this]
  have x₀β : x₀.regs mlBeta = radix w := by
    have : y₁.regs mlBeta = radix w := by
      rw [k₁' mlBeta (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hbeta]
    subst hx₀; wram_simp [this]
  have x₀h : x₀.regs mlHalf = w / 2 := by
    have : y₁.regs mlHalf = w / 2 := by
      rw [k₁' mlHalf (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hhalf]
    subst hx₀; wram_simp [this]
  have hB₀ : RatFamAt w x₀.mem PB B (F₁ + 1 + 1) := by
    refine (hB.mono_mem fun a ha => ?_).mono (by omega)
    rw [hm₀ a (by omega) (by omega), hm₁' a ha]
  have hS₀ : StateAt w x₀.mem F₁ ⟨1, (fun _ : Fin p => (0 : Matrix (Fin 1) (Fin 1) ℚ))⟩ (F₁ + 1 + 1) :=
    ⟨by omega, x₀m0, by rw [x₀m1]; exact (hZ.mono_mem fun a ha => hm₀ a (by omega) (by omega)).mono (by omega)⟩
  have hI₀ : Inv w x₀ B (F₁ + 1 + 1) T x₀ :=
    ⟨fun _ _ _ => rfl, fun _ _ => rfl, by rw [x₀I]; omega, by rw [x₀F], by rw [x₀F, x₀I]; omega,
      0, ⟨1, fun _ => 0⟩, rfl, by rw [x₀St, x₀F]; exact hS₀, Or.inl ⟨by rw [x₀I], x₀found⟩⟩
  have hfitB : Fits w (F₁ + 1 + 1 + (n + 1) * T) := hfit.of_le (by rw [hTt]; omega)
  obtain ⟨y, hrun, hIy, hstop⟩ := ExecWithin.loop_invariant (cond := .lt uI uFuel) (body := body IR RG SP)
    (Inv w x₀ B (F₁ + 1 + 1) T) (fun y' => n + 1 - y'.regs uI)
    (fun y' hy' hc => body_exec IR RG SP hw x₀ x₀pb x₀β x₀h x₀one x₀zero x₀fu hB₀ hyp hfitB y' hy' hc) hI₀
  rw [x₀I, Nat.sub_zero] at hrun
  refine WP.of_execWithin hrun ?_
  obtain ⟨hregs, hmem, hIle, hFlo, hFhi, k, s, hreach, hS, hrel⟩ := hIy
  have ky : ∀ j : Fin 704, 640 ≤ j.val → j ∉ loopRegs → y.regs j = x₀.regs j := hregs
  have yfu : y.regs uFuel = n + 1 := by rw [ky uFuel (by decide) (by decide), x₀fu]
  rw [Cond.holds_lt, yfu] at hstop
  have hIf : y.regs uI = n + 1 := by omega
  rw [hIf] at hFhi
  obtain ⟨Fy, hFy⟩ : ∃ v, y.regs mlFrontier = v := ⟨_, rfl⟩
  rw [hFy] at hFlo hFhi hS
  have yone : y.regs uOne = 1 := by rw [ky uOne (by decide) (by decide), x₀one]
  have yzero : y.regs uZero = 0 := by rw [ky uZero (by decide) (by decide), x₀zero]
  have hf₄ : Fits w (Fy + 1) := hfit.of_le (by rw [hTt]; omega)
  have hf₅ : Fits w (Fy + 1 + 1) := hfit.of_le (by rw [hTt]; omega)
  have hmemy : ∀ a < F, y.mem a = x.mem a := fun a ha => by
    rw [hmem a (by omega), hm₀ a (by omega) (by omega), hm₁' a ha]
  have hcert : ncCertificate MaxMinorFinder.bareiss (iqsRoundUpOpt MaxMinorFinder.bareiss) B =
      mainLoop MaxMinorFinder.bareiss (iqsRoundUpOpt MaxMinorFinder.bareiss) B (n + 1 - k) s.1 s.2 := by
    have hk : k ≤ n + 1 := by rcases hrel with ⟨e, -⟩ | ⟨-, e, -⟩ <;> omega
    have e := mainLoop_of_state MaxMinorFinder.bareiss (iqsRoundUpOpt MaxMinorFinder.bareiss) B k (n + 1 - k) 1 0 s
      hreach
    rw [show n + 1 - k + k = n + 1 by omega] at e
    unfold ncCertificate
    exact e
  have kr : ∀ j : Fin 704, 688 ≤ j.val → j ≠ mlFrontier → j ≠ mlRes → y.regs j = x.regs j := fun j hj n₁ n₂ => by
    have hn : j ∉ loopRegs := by
      simp only [loopRegs, List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨fun e => by rw [e] at hj; exact absurd hj (by decide), fun e => by rw [e] at hj; exact absurd hj (by decide),
        fun e => by rw [e] at hj; exact absurd hj (by decide), fun e => by rw [e] at hj; exact absurd hj (by decide), n₁,
        fun e => by rw [e] at hj; exact absurd hj (by decide), fun e => by rw [e] at hj; exact absurd hj (by decide),
        fun e => by rw [e] at hj; exact absurd hj (by decide), fun e => by rw [e] at hj; exact absurd hj (by decide)⟩
    rw [ky j (by omega) hn]
    have m₁ : j ≠ uX := fun e => by rw [e] at hj; exact absurd hj (by decide)
    have m₂ : j ≠ uF := fun e => by rw [e] at hj; exact absurd hj (by decide)
    have m₃ : j ≠ uS := fun e => by rw [e] at hj; exact absurd hj (by decide)
    have m₄ : j ≠ uSt := fun e => by rw [e] at hj; exact absurd hj (by decide)
    have m₅ : j ≠ uI := fun e => by rw [e] at hj; exact absurd hj (by decide)
    have m₆ : j ≠ uFound := fun e => by rw [e] at hj; exact absurd hj (by decide)
    have : x₀.regs j = y₁.regs j := by subst hx₀; wram_simp
    rw [this, k₁' j (by omega) (fun e => by rw [e] at hj; exact absurd hj (by decide))
      (fun e => by rw [e] at hj; exact absurd hj (by decide)) (fun e => by rw [e] at hj; exact absurd hj (by decide))
      (fun e => by rw [e] at hj; exact absurd hj (by decide)) (fun e => by rw [e] at hj; exact absurd hj (by decide))
      (fun e => by rw [e] at hj; exact absurd hj (by decide))]
  rcases hrel with ⟨hik, hfound⟩ | ⟨-, hkl, ⟨hfound, hdone⟩ | ⟨hfound, hfail⟩⟩
  · -- the fuel ran out: `none`
    have hk : k = n + 1 := by omega
    have hres : ncCertificate MaxMinorFinder.bareiss (iqsRoundUpOpt MaxMinorFinder.bareiss) B = none := by
      rw [hcert, hk, Nat.sub_self]; rfl
    rw [hres]
    wram_exec [hfound, yone, hFy, yzero]
    refine ⟨⟨by wram_simp; omega, by wram_simp⟩, by wram_simp; omega, by wram_simp; rw [hTt]; omega,
      fun a ha => by wram_simp; exact hmemy a ha, ?_, ?_, ?_⟩
    · wram_simp; rw [kr mlBeta (by decide) (by decide) (by decide), hbeta]
    · wram_simp; rw [kr mlHalf (by decide) (by decide) (by decide), hhalf]
    · wram_simp; rw [kr mlPb (by decide) (by decide) (by decide), hpb]
  · -- a round returned `done`: the current state
    have hres : ncCertificate MaxMinorFinder.bareiss (iqsRoundUpOpt MaxMinorFinder.bareiss) B = some s := by
      rw [hcert, show n + 1 - k = (n - k) + 1 by omega]
      simp only [mainLoop, hdone]
    rw [hres]
    obtain ⟨PS, hPS⟩ : ∃ v, y.regs uSt = v := ⟨_, rfl⟩
    rw [hPS] at hS
    wram_exec [hfound, yone, hFy, hPS]
    refine ⟨⟨by wram_simp; omega, by wram_simp, ?_⟩, by wram_simp; omega, by wram_simp; rw [hTt]; omega,
      fun a ha => by wram_simp; exact hmemy a ha, ?_, ?_, ?_⟩
    · wram_simp
      exact (hS.mono_mem fun a ha => by simp only [Function.update_apply]; split_ifs <;> omega).mono (by omega)
    · wram_simp; rw [kr mlBeta (by decide) (by decide) (by decide), hbeta]
    · wram_simp; rw [kr mlHalf (by decide) (by decide) (by decide), hhalf]
    · wram_simp; rw [kr mlPb (by decide) (by decide) (by decide), hpb]
  · -- a round failed: `none`
    have hres : ncCertificate MaxMinorFinder.bareiss (iqsRoundUpOpt MaxMinorFinder.bareiss) B = none := by
      rw [hcert, show n + 1 - k = (n - k) + 1 by omega]
      simp only [mainLoop, hfail]
    rw [hres]
    wram_exec [hfound, yone, hFy, yzero]
    refine ⟨⟨by wram_simp; omega, by wram_simp⟩, by wram_simp; omega, by wram_simp; rw [hTt]; omega,
      fun a ha => by wram_simp; exact hmemy a ha, ?_, ?_, ?_⟩
    · wram_simp; rw [kr mlBeta (by decide) (by decide) (by decide), hbeta]
    · wram_simp; rw [kr mlHalf (by decide) (by decide) (by decide), hhalf]
    · wram_simp; rw [kr mlPb (by decide) (by decide) (by decide), hpb]

end MainLoopW

end ShortestVectorLIP.WordRAM.IqsW
