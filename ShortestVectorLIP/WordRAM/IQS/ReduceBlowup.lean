import ShortestVectorLIP.WordRAM.IQS.Specs
import ShortestVectorLIP.WordRAM.IQS.BlowupView

/-!
# [IQS18] on the word RAM, XVII: the blow-up reduction

The blow-up reduction `reduceBlowup (iqsRoundUpOpt MaxMinorFinder.bareiss) W fuel D X` of a round of the main loop
([IQS18] Lemma 5.2, iterated; `ShrunkSubspace/IQS/MainLoop.lean`) on the word RAM, for any code of the regularity lemma
(`RegularizeSpec`, [IQS18] Lemma 4.1: `(iqsRoundUpOpt F).run = iqsRegularize F`). It proves no numbered lemma of the
paper.

* **Program form** (PF14): `RBReach W fuel D X f D' X'` lists the states `(f, D', X')` that the reduction visits from
  `(fuel, D, X)`; along them `reduceBlowup` is unchanged (`rbReach_tail`), the fuel and the size decrease together
  (`rbReach_le`), and a state stops the reduction when the window does not fit (`reduceBlowup_stop`).
* **`ReduceBlowupW`** (`512` registers): while the counter `i < fuel` and `k + 1 < D'`, the top left corner of the
  current family (`CornerW`) and the regularity lemma on it (`RegularizeSpec`, bank `0, …, 447`, with `d = D' − 1`,
  `r = k`); when the window does not fit, the counter jumps to `fuel`. The output is the state `⟨D', X'⟩` (`StateAt`).

The size hypothesis of the regularity lemma enters for every visited state (`RBReach`); with `reduceBlowup_isNat_le` and
`iqsNatReg_fracBound` (`BoundsBaseLoop`, `BoundsGapRegularize`) it holds for the window families of the main loop.

## Cost

One iteration costs `iterTime S p k D h = CornerW.time p D + S.time p k k D k h + 20` instructions and at most
`iterAlloc S p k D h = famAlloc p D D + S.time p k k D k h` cells (`D' ≤ D`), and
`time S p k D fuel h = fuel (iterTime + 2) + fuel · iterAlloc + k + 30`.
-/

namespace ShortestVectorLIP.WordRAM.IqsW

open Cslib.WordRAM Cslib.WordRAM.Multiword ShortestVectorLIP.WordRAM ShortestVectorLIP.ShrunkSubspace
open SelMatW (famAlloc famTime famAlloc_mono famTime_mono)

/-! ### The program form of the blow-up reduction -/

section Reach

variable {p k : ℕ} (W : Fin p → Matrix (Fin k) (Fin k) ℚ)

/-- **The states visited by the blow-up reduction** from `(fuel, D, X)` (PF14): every step restricts the current family
to its top left corner and runs the regularity lemma with `d = D' − 1`, `r = k`, while `k + 1 < D'`. -/
inductive RBReach (fuel D : ℕ) (X : Fin p → Matrix (Fin D) (Fin D) ℚ) :
    (f D' : ℕ) → (Fin p → Matrix (Fin D') (Fin D') ℚ) → Prop
  | refl : RBReach fuel D X fuel D X
  | step {f D₀ : ℕ} {X' : Fin p → Matrix (Fin (D₀ + 1)) (Fin (D₀ + 1)) ℚ} :
      RBReach fuel D X (f + 1) (D₀ + 1) X' → k + 1 < D₀ + 1 →
      RBReach fuel D X f D₀
        (iqsRegularize MaxMinorFinder.bareiss W D₀ k fun i => (X' i).submatrix Fin.castSucc Fin.castSucc).1

/-- Along the visited states the fuel and the size decrease together. -/
theorem rbReach_le {fuel D : ℕ} {X : Fin p → Matrix (Fin D) (Fin D) ℚ} {f D' : ℕ}
    {X' : Fin p → Matrix (Fin D') (Fin D') ℚ} (h : RBReach W fuel D X f D' X') :
    f + D = fuel + D' ∧ D' ≤ D ∧ f ≤ fuel := by
  induction h with
  | refl => omega
  | step _ _ ih => omega

/-- **The blow-up reduction does not change along the visited states.** -/
theorem rbReach_tail {fuel D : ℕ} {X : Fin p → Matrix (Fin D) (Fin D) ℚ} {f D' : ℕ}
    {X' : Fin p → Matrix (Fin D') (Fin D') ℚ} (h : RBReach W fuel D X f D' X') :
    reduceBlowup (iqsRoundUpOpt MaxMinorFinder.bareiss) W f D' X' =
      reduceBlowup (iqsRoundUpOpt MaxMinorFinder.bareiss) W fuel D X := by
  induction h with
  | refl => rfl
  | step _ hlt ih =>
    rw [← ih, reduceBlowup, ite_eq_left hlt]
    rfl

/-- **A state where the window does not fit stops the reduction.** -/
theorem reduceBlowup_stop (RU : RoundUpOpt ℚ) {f D : ℕ} (X : Fin p → Matrix (Fin D) (Fin D) ℚ) (hf : 0 < f)
    (h : ¬k + 1 < D) : reduceBlowup RU W f D X = ⟨D, X⟩ := by
  obtain ⟨f₀, rfl⟩ : ∃ f₀, f = f₀ + 1 := ⟨f - 1, by omega⟩
  rcases D with _ | D₀
  · rfl
  · rw [reduceBlowup, ite_eq_right h]

end Reach

/-- A common-denominator bound passes to submatrices. -/
theorem IqsFracBound.submatrix {p a b a' b' : ℕ} {X : Fin p → Matrix (Fin a) (Fin b) ℚ} {h : ℕ}
    (hX : IqsFracBound X h) (r : Fin a' → Fin a) (c : Fin b' → Fin b) :
    IqsFracBound (fun i => (X i).submatrix r c) h := by
  obtain ⟨e, N, he, heh, hN, hXe⟩ := hX
  exact ⟨e, N, he, heh, hN, fun i x y => hXe i (r x) (c y)⟩

/-! ### The program -/

namespace ReduceBlowupW

/-- Role: the window family `W` (`RatFamAt`, `p` matrices `k × k`). -/
abbrev rbPw : Fin 512 := 496
/-- Role: the window size `k`. -/
abbrev rbK : Fin 512 := 497
/-- Role: the fuel. -/
abbrev rbFuel : Fin 512 := 498
/-- Role: the blow-up size `D`. -/
abbrev rbD : Fin 512 := 499
/-- Role: the coefficients `X` (`RatFamAt`, `p` matrices `D × D`). -/
abbrev rbPx : Fin 512 := 500
/-- Role: the radix. -/
abbrev rbBeta : Fin 512 := 501
/-- Role: `w / 2`. -/
abbrev rbHalf : Fin 512 := 502
/-- Role: the frontier. -/
abbrev rbFrontier : Fin 512 := 503
/-- Role (output): the state `reduceBlowup … W fuel D X` (`StateAt`). -/
abbrev rbRes : Fin 512 := 504
/-- `CornerW` bank: the frontier. -/
abbrev cwFr : Fin 512 := 0
/-- `CornerW` bank: the corner. -/
abbrev cwRes : Fin 512 := 1
/-- `CornerW` bank: the family. -/
abbrev cwPb : Fin 512 := 23
/-- `Regularize` bank: the family. -/
abbrev bgPb : Fin 512 := 432
/-- `Regularize` bank: `d`. -/
abbrev bgD : Fin 512 := 433
/-- `Regularize` bank: `r`. -/
abbrev bgR : Fin 512 := 434
/-- `Regularize` bank: the coefficients. -/
abbrev bgPx : Fin 512 := 435
/-- `Regularize` bank: the radix. -/
abbrev bgBeta : Fin 512 := 436
/-- `Regularize` bank: `w / 2`. -/
abbrev bgHalf : Fin 512 := 437
/-- `Regularize` bank: the frontier. -/
abbrev bgFr : Fin 512 := 438
/-- `Regularize` bank: the coefficients computed. -/
abbrev bgRes : Fin 512 := 439
/-- Constant one. -/
abbrev uOne : Fin 512 := 448
/-- The counter. -/
abbrev uI : Fin 512 := 449
/-- The current size `D'`. -/
abbrev uD : Fin 512 := 450
/-- The current coefficients `X'`. -/
abbrev uX : Fin 512 := 451
/-- `k + 1`. -/
abbrev uKp : Fin 512 := 452
/-- The corner. -/
abbrev uY : Fin 512 := 453
/-- The frontier after the corner. -/
abbrev uF : Fin 512 := 454
/-- The output state. -/
abbrev uS : Fin 512 := 455
/-- Scratch. -/
abbrev uT : Fin 512 := 456

/-- The bank of `CornerW`. -/
theorem h40 : 40 ≤ 512 := by norm_num
/-- The bank of `RegularizeSpec`. -/
theorem h448 : 448 ≤ 512 := by norm_num

/-- **One iteration**: if `k + 1 < D'`, the corner of `X'`, then the regularity lemma on it with `d = D' − 1`; otherwise
the counter jumps to the fuel. -/
def body (S : RegularizeSpec) : Code .standard 512 := ram[
  if uKp < uD then [
    cwFr ← rbFrontier; cwPb ← uX;
    ⟪CornerW.program.rename (natBank h40)⟫;
    uY ← cwRes; uF ← cwFr; uD ← uD - uOne;
    bgPb ← rbPw; bgD ← uD; bgR ← rbK; bgPx ← uY; bgBeta ← rbBeta; bgHalf ← rbHalf; bgFr ← uF;
    ⟪S.program.rename (natBank h448)⟫;
    uX ← bgRes; rbFrontier ← bgFr; uI ← uI + uOne ]
  else [ uI ← rbFuel ] ]

/-- **The blow-up reduction on the word RAM**, for the code `S` of the regularity lemma. -/
def program (S : RegularizeSpec) : Code .standard 512 := ram[
  uOne ← #1; uI ← #0; uD ← rbD; uX ← rbPx; uKp ← rbK + uOne;
  while uI < rbFuel do [ ⟪body S⟫ ];
  uS ← rbFrontier; *uS ← uD; uT ← uS + uOne; *uT ← uX; uT ← uT + uOne; rbFrontier ← uT; rbRes ← uS ]

/-- The instruction bound of one iteration. -/
def iterTime (S : RegularizeSpec) (p k D h : ℕ) : ℕ := CornerW.time p D + S.time p k k D k h + 20

/-- The cells allocated by one iteration (an upper bound). -/
def iterAlloc (S : RegularizeSpec) (p k D h : ℕ) : ℕ := famAlloc p D D + S.time p k k D k h

/-- **The instruction bound of `ReduceBlowupW`** (also the cell bound). -/
def time (S : RegularizeSpec) (p k D fuel h : ℕ) : ℕ :=
  fuel * (iterTime S p k D h + 2) + fuel * iterAlloc S p k D h + k + 30

/-- `iterTime` is monotone. -/
theorem iterTime_mono (S : RegularizeSpec) {p k D h p' k' D' h' : ℕ} (hp : p ≤ p') (hk : k ≤ k') (hD : D ≤ D')
    (hh : h ≤ h') : iterTime S p k D h ≤ iterTime S p' k' D' h' := by
  unfold iterTime
  have := CornerW.time_mono hp hD
  have := S.time_mono hp hk hk hD hk hh
  omega

/-- `iterAlloc` is monotone. -/
theorem iterAlloc_mono (S : RegularizeSpec) {p k D h p' k' D' h' : ℕ} (hp : p ≤ p') (hk : k ≤ k') (hD : D ≤ D')
    (hh : h ≤ h') : iterAlloc S p k D h ≤ iterAlloc S p' k' D' h' := by
  unfold iterAlloc
  have := famAlloc_mono hp hD hD
  have := S.time_mono hp hk hk hD hk hh
  omega

/-- **`time` is monotone** in all its arguments. -/
theorem time_mono (S : RegularizeSpec) {p k D fuel h p' k' D' fuel' h' : ℕ} (hp : p ≤ p') (hk : k ≤ k')
    (hD : D ≤ D') (hfu : fuel ≤ fuel') (hh : h ≤ h') : time S p k D fuel h ≤ time S p' k' D' fuel' h' := by
  unfold time
  have h1 := Nat.mul_le_mul hfu (Nat.add_le_add_right (iterTime_mono S hp hk hD hh) 2)
  have h2 := Nat.mul_le_mul hfu (iterAlloc_mono S hp hk hD hh)
  omega

/-! ### The loop -/

/-- The registers written by the loop (besides the banks below `448`). -/
def loopRegs : List (Fin 512) := [uI, uD, uX, uY, uF, rbFrontier]

/-- **The invariant of the loop**, from the data `x₀` at its start: the registers from `448` on outside `loopRegs` are
those of `x₀`, memory below `F` is unchanged, the counter is at most the fuel, the frontier has advanced by at most
`iterAlloc` per step, and the current state `(f, D', X')` is visited by the reduction, with `i + f = fuel`, or the
counter jumped to the fuel at a state that stops the reduction. -/
def Inv (S : RegularizeSpec) (w : ℕ) (x₀ : Data 512) {p k D : ℕ} (W : Fin p → Matrix (Fin k) (Fin k) ℚ)
    (fuel : ℕ) (X : Fin p → Matrix (Fin D) (Fin D) ℚ) (F h : ℕ) (y : Data 512) : Prop :=
  (∀ j : Fin 512, 448 ≤ j.val → j ∉ loopRegs → y.regs j = x₀.regs j) ∧ (∀ a < F, y.mem a = x₀.mem a) ∧
    y.regs uI ≤ fuel ∧ F ≤ y.regs rbFrontier ∧ y.regs rbFrontier ≤ F + y.regs uI * iterAlloc S p k D h ∧
    ∃ (f D' : ℕ) (X' : Fin p → Matrix (Fin D') (Fin D') ℚ), RBReach W fuel D X f D' X' ∧ y.regs uD = D' ∧
      RatFamAt w y.mem (y.regs uX) X' (y.regs rbFrontier) ∧
      (y.regs uI + f = fuel ∨
        (y.regs uI = fuel ∧ reduceBlowup (iqsRoundUpOpt MaxMinorFinder.bareiss) W f D' X' = ⟨D', X'⟩))

set_option maxHeartbeats 16000000 in
/-- **One iteration.** -/
theorem body_exec (S : RegularizeSpec) {w : ℕ} (hw : 2 ≤ w) (x₀ : Data 512) {p k D fuel h F PW : ℕ}
    {W : Fin p → Matrix (Fin k) (Fin k) ℚ} {X : Fin p → Matrix (Fin D) (Fin D) ℚ}
    (hpw : x₀.regs rbPw = PW) (hk : x₀.regs rbK = k) (hfu : x₀.regs rbFuel = fuel)
    (hbeta : x₀.regs rbBeta = radix w) (hhalf : x₀.regs rbHalf = w / 2) (hone : x₀.regs uOne = 1)
    (hkp : x₀.regs uKp = k + 1) (hW : RatFamAt w x₀.mem PW W F) (hWs : IqsFracBound W h)
    (hXs : ∀ f D' (X' : Fin p → Matrix (Fin D') (Fin D') ℚ), RBReach W fuel D X f D' X' → IqsFracBound X' h)
    (hfit : Fits w (F + fuel * iterAlloc S p k D h)) (y : Data 512) (hy : Inv S w x₀ W fuel X F h y)
    (hlt : (Cond.lt uI rbFuel).Holds y) :
    ∃ z, ExecWithin w (body S) y z (iterTime S p k D h) ∧ Inv S w x₀ W fuel X F h z ∧
      fuel - z.regs uI < fuel - y.regs uI := by
  obtain ⟨hregs, hmem, hIle, hFlo, hFhi, f, D', X', hreach, hD', hX', hrel⟩ := hy
  have ky : ∀ j : Fin 512, 448 ≤ j.val → j ∉ loopRegs → y.regs j = x₀.regs j := hregs
  have yfu : y.regs rbFuel = fuel := by rw [ky rbFuel (by decide) (by decide), hfu]
  rw [Cond.holds_lt, yfu] at hlt
  obtain ⟨i, hi⟩ : ∃ i, y.regs uI = i := ⟨_, rfl⟩
  rw [hi] at hlt hIle hFhi hrel
  have hif : i + f = fuel := by
    rcases hrel with e | ⟨e, -⟩
    · exact e
    · omega
  obtain ⟨Fy, hFy⟩ : ∃ v, y.regs rbFrontier = v := ⟨_, rfl⟩
  rw [hFy] at hFlo hFhi hX'
  obtain ⟨PX', hPX'⟩ : ∃ v, y.regs uX = v := ⟨_, rfl⟩
  rw [hPX'] at hX'
  have ykp : y.regs uKp = k + 1 := by rw [ky uKp (by decide) (by decide), hkp]
  have yone : y.regs uOne = 1 := by rw [ky uOne (by decide) (by decide), hone]
  have ypw : y.regs rbPw = PW := by rw [ky rbPw (by decide) (by decide), hpw]
  have yk : y.regs rbK = k := by rw [ky rbK (by decide) (by decide), hk]
  have yβ : y.regs rbBeta = radix w := by rw [ky rbBeta (by decide) (by decide), hbeta]
  have yh : y.regs rbHalf = w / 2 := by rw [ky rbHalf (by decide) (by decide), hhalf]
  obtain ⟨hfD, hD'D, hffu⟩ := rbReach_le W hreach
  have hA : (i + 1) * iterAlloc S p k D h ≤ fuel * iterAlloc S p k D h := Nat.mul_le_mul_right _ (by omega)
  have hA' : (i + 1) * iterAlloc S p k D h = i * iterAlloc S p k D h + iterAlloc S p k D h := Nat.succ_mul _ _
  have hIT : iterTime S p k D h = CornerW.time p D + S.time p k k D k h + 20 := rfl
  have hIA : iterAlloc S p k D h = famAlloc p D D + S.time p k k D k h := rfl
  have hWF : RatFamAt w y.mem PW W Fy := (hW.mono_mem fun a ha => hmem a ha).mono hFlo
  by_cases hstep : k + 1 < D'
  · obtain ⟨D₀, rfl⟩ : ∃ D₀, D' = D₀ + 1 := ⟨D' - 1, by omega⟩
    obtain ⟨f₀, rfl⟩ : ∃ f₀, f = f₀ + 1 := ⟨f - 1, by omega⟩
    have hct : CornerW.time p D₀ ≤ CornerW.time p D := CornerW.time_mono le_rfl (by omega)
    have hca : famAlloc p D₀ D₀ ≤ famAlloc p D D := famAlloc_mono le_rfl (by omega) (by omega)
    have hst : S.time p k k D₀ k h ≤ S.time p k k D k h := S.time_mono le_rfl le_rfl le_rfl (by omega) le_rfl le_rfl
    have hfD₀ : Fits w D₀ := hfit.of_le (by
      have : D₀ ≤ famAlloc p D D := by unfold famAlloc; nlinarith
      omega)
    have hfi : Fits w (i + 1) := hfit.of_le (by
      have : i + 1 ≤ (i + 1) * iterAlloc S p k D h ∨ iterAlloc S p k D h = 0 := by
        rcases Nat.eq_zero_or_pos (iterAlloc S p k D h) with h0 | h0
        · exact Or.inr h0
        · exact Or.inl (Nat.le_mul_of_pos_right _ h0)
      have hA0 : 0 < iterAlloc S p k D h := by rw [hIA]; unfold famAlloc; omega
      omega)
    unfold body
    wram_exec [ykp, hD', hstep, hFy, hPX']
    refine WP.name fun y₁ hy₁ => ?_
    have hm₁ : y₁.mem = y.mem := by subst hy₁; rfl
    have k₁ : ∀ j : Fin 512, 40 ≤ j.val → y₁.regs j = y.regs j := fun j hj => by
      have n₁ : j ≠ cwFr := fun e => by rw [e] at hj; exact absurd hj (by decide)
      have n₂ : j ≠ cwPb := fun e => by rw [e] at hj; exact absurd hj (by decide)
      subst hy₁; wram_simp
    have e₁ : y₁.regs cwFr = Fy := by subst hy₁; wram_simp [hFy]
    have e₂ : y₁.regs cwPb = PX' := by subst hy₁; wram_simp [hPX']
    have hX₁ : RatFamAt w y₁.mem PX' X' Fy := by rw [hm₁]; exact hX'
    wram_call (CornerW.exec_rename (natBank h40) (natBank_injective _) hw y₁ (PB := PX') (f := Fy) (p := p) (D := D₀)
      (X := X') e₁ e₂ hX₁ (hfit.of_le (by omega)))
      with y₂ ⟨hC₂, hlo₂, hhi₂, hmem₂, -, hout₂⟩
    obtain ⟨PC, hPC⟩ : ∃ v, y₂.regs (natBank h40 SelMatW.res) = v := ⟨_, rfl⟩
    obtain ⟨F₂, hF₂⟩ : ∃ v, y₂.regs (natBank h40 SelMatW.frontier) = v := ⟨_, rfl⟩
    have hC : RatFamAt w y₂.mem PC (fun i => (X' i).submatrix Fin.castSucc Fin.castSucc) F₂ := by
      rw [← hPC, ← hF₂]; exact hC₂
    have hlo₂' : Fy ≤ F₂ := by rw [← hF₂]; exact hlo₂
    have hhi₂' : F₂ ≤ Fy + famAlloc p D₀ D₀ := by rw [← hF₂]; exact hhi₂
    have hm₂ : ∀ a < Fy, y₂.mem a = y.mem a := fun a ha => by rw [hmem₂ a ha, hm₁]
    have k₂ : ∀ j : Fin 512, 40 ≤ j.val → y₂.regs j = y.regs j := fun j hj => by
      rw [hout₂ j fun i => natBank_ne _ hj i, k₁ j hj]
    have hPC' : y₂.regs cwRes = PC := hPC
    have hF₂' : y₂.regs cwFr = F₂ := hF₂
    have y₂D : y₂.regs uD = D₀ + 1 := by rw [k₂ uD (by decide), hD']
    have y₂one : y₂.regs uOne = 1 := by rw [k₂ uOne (by decide), yone]
    have y₂pw : y₂.regs rbPw = PW := by rw [k₂ rbPw (by decide), ypw]
    have y₂k : y₂.regs rbK = k := by rw [k₂ rbK (by decide), yk]
    have y₂β : y₂.regs rbBeta = radix w := by rw [k₂ rbBeta (by decide), yβ]
    have y₂h : y₂.regs rbHalf = w / 2 := by rw [k₂ rbHalf (by decide), yh]
    wram_exec [hPC', hF₂', y₂D, y₂one, y₂pw, y₂k, y₂β, y₂h]
    refine WP.name fun y₃ hy₃ => ?_
    have hm₃ : y₃.mem = y₂.mem := by subst hy₃; rfl
    have k₃ : ∀ j : Fin 512, 448 ≤ j.val → j ≠ uY → j ≠ uF → j ≠ uD → y₃.regs j = y₂.regs j :=
      fun j hj n₁ n₂ n₃ => by
        have n₄ : j ≠ bgPb := fun e => by rw [e] at hj; exact absurd hj (by decide)
        have n₅ : j ≠ bgD := fun e => by rw [e] at hj; exact absurd hj (by decide)
        have n₆ : j ≠ bgR := fun e => by rw [e] at hj; exact absurd hj (by decide)
        have n₇ : j ≠ bgPx := fun e => by rw [e] at hj; exact absurd hj (by decide)
        have n₈ : j ≠ bgBeta := fun e => by rw [e] at hj; exact absurd hj (by decide)
        have n₉ : j ≠ bgHalf := fun e => by rw [e] at hj; exact absurd hj (by decide)
        have n₁₀ : j ≠ bgFr := fun e => by rw [e] at hj; exact absurd hj (by decide)
        subst hy₃; wram_simp
    have y₃D : y₃.regs uD = D₀ := by subst hy₃; wram_simp [y₂D, y₂one]
    have hW₃ : RatFamAt w y₃.mem PW W F₂ := by
      rw [hm₃]; exact (hWF.mono_mem fun a ha => hm₂ a ha).mono hlo₂'
    have hC₃ : RatFamAt w y₃.mem PC (fun i => (X' i).submatrix Fin.castSucc Fin.castSucc) F₂ := by
      rw [hm₃]; exact hC
    wram_call (S.exec_rename (natBank h448) (natBank_injective _) hw y₃ (p := p) (m := k) (n := k) (d := D₀) (r := k)
      (h := h) (F := F₂) (PB := PW) (PX := PC) (B := W) (X := fun i => (X' i).submatrix Fin.castSucc Fin.castSucc)
      (by subst hy₃; wram_simp [y₂β]) (by subst hy₃; wram_simp [y₂h]) (by subst hy₃; wram_simp [hF₂'])
      (by subst hy₃; wram_simp [y₂pw]) (by subst hy₃; wram_simp [y₂D, y₂one]) (by subst hy₃; wram_simp [y₂k])
      (by subst hy₃; wram_simp [hPC']) hW₃ hC₃ hWs
      ((hXs _ _ _ hreach).submatrix Fin.castSucc Fin.castSucc) (hfit.of_le (by omega)))
      with y₄ ⟨hR₄, -, hlo₄, hhi₄, hmem₄, -, -, -, -, -, -, hout₄⟩
    obtain ⟨PR, hPR⟩ : ∃ v, y₄.regs (natBank h448 rgRes) = v := ⟨_, rfl⟩
    obtain ⟨F₄, hF₄⟩ : ∃ v, y₄.regs (natBank h448 rgFrontier) = v := ⟨_, rfl⟩
    have hR : RatFamAt w y₄.mem PR (iqsRegularize MaxMinorFinder.bareiss W D₀ k
        fun i => (X' i).submatrix Fin.castSucc Fin.castSucc).1 F₄ := by
      rw [← hPR, ← hF₄]; exact hR₄
    have hlo₄' : F₂ ≤ F₄ := by rw [← hF₄]; exact hlo₄
    have hhi₄' : F₄ ≤ F₂ + S.time p k k D₀ k h := by rw [← hF₄]; exact hhi₄
    have k₄ : ∀ j : Fin 512, 448 ≤ j.val → y₄.regs j = y₃.regs j := fun j hj => hout₄ j fun i => natBank_ne _ hj i
    have hPR' : y₄.regs bgRes = PR := hPR
    have hF₄' : y₄.regs bgFr = F₄ := hF₄
    have y₄I : y₄.regs uI = i := by
      rw [k₄ uI (by decide), k₃ uI (by decide) (by decide) (by decide) (by decide), k₂ uI (by decide), hi]
    have y₄one : y₄.regs uOne = 1 := by
      rw [k₄ uOne (by decide), k₃ uOne (by decide) (by decide) (by decide) (by decide), y₂one]
    have y₄D : y₄.regs uD = D₀ := by rw [k₄ uD (by decide), y₃D]
    have hm₄ : ∀ a < Fy, y₄.mem a = y.mem a := fun a ha => by rw [hmem₄ a (by omega), hm₃, hm₂ a ha]
    wram_exec [hPR', hF₄', y₄I, y₄one]
    refine ⟨⟨fun j hj hn => ?_, fun a ha => ?_, by wram_simp; omega, by wram_simp; omega, ?_,
      f₀, D₀, _, RBReach.step hreach hstep, by wram_simp [y₄D], by wram_simp; exact hR, Or.inl (by wram_simp; omega)⟩,
      by wram_simp; omega⟩
    · have hn' := hn
      simp only [loopRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn'
      obtain ⟨n₁, n₂, n₃, n₄, n₅, n₆⟩ := hn'
      wram_simp
      rw [k₄ j hj, k₃ j hj n₄ n₅ n₂, k₂ j (by omega)]
      exact ky j hj hn
    · wram_simp
      rw [hm₄ a (by omega)]
      exact hmem a ha
    · wram_simp
      rw [hA']
      omega
  · have hpos : 0 < f := by omega
    unfold body
    wram_exec [ykp, hD', hstep, yfu]
    refine ⟨⟨fun j hj hn => ?_, fun a ha => by wram_simp; exact hmem a ha, by wram_simp; omega,
      by wram_simp; omega, by wram_simp; nlinarith, f, D', X', hreach, by wram_simp [hD'], by wram_simp [hPX', hFy]; exact hX',
      Or.inr ⟨by wram_simp, reduceBlowup_stop W _ X' hpos hstep⟩⟩, by wram_simp; omega⟩
    have hn' := hn
    simp only [loopRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn'
    obtain ⟨n₁, -, -, -, -, -⟩ := hn'
    wram_simp
    exact ky j hj hn

/-! ### The program -/

set_option maxHeartbeats 8000000 in
/-- **The blow-up reduction on the word RAM.** For the window family `W` (`p` rational `k × k` matrices) and the
coefficients `X` (`p` matrices `D × D`) below the frontier `F`, `k`, `fuel` and `D` in `rbK`, `rbFuel`, `rbD`, a family `W`
of fractions of size `h` and every visited state of size `h` (`RBReach`, `IqsFracBound`), the program writes the state
`reduceBlowup (iqsRoundUpOpt MaxMinorFinder.bareiss) W fuel D X` (`StateAt`) within `time S p k D fuel h` instructions
and cells; memory below `F` and the input registers are unchanged. -/
theorem exec (S : RegularizeSpec) {w : ℕ} (hw : 2 ≤ w) (x : Data 512) {p k D fuel h F PW PX : ℕ}
    {W : Fin p → Matrix (Fin k) (Fin k) ℚ} {X : Fin p → Matrix (Fin D) (Fin D) ℚ}
    (hbeta : x.regs rbBeta = radix w) (hhalf : x.regs rbHalf = w / 2) (hf : x.regs rbFrontier = F)
    (hpw : x.regs rbPw = PW) (hk : x.regs rbK = k) (hfu : x.regs rbFuel = fuel) (hd : x.regs rbD = D)
    (hpx : x.regs rbPx = PX) (hW : RatFamAt w x.mem PW W F) (hX : RatFamAt w x.mem PX X F)
    (hWs : IqsFracBound W h)
    (hXs : ∀ f D' (X' : Fin p → Matrix (Fin D') (Fin D') ℚ), RBReach W fuel D X f D' X' → IqsFracBound X' h)
    (hfit : Fits w (F + time S p k D fuel h)) :
    ∃ y, ExecWithin w (program S) x y (time S p k D fuel h) ∧
      StateAt w y.mem (y.regs rbRes) (reduceBlowup (iqsRoundUpOpt MaxMinorFinder.bareiss) W fuel D X)
        (y.regs rbFrontier) ∧
      F ≤ y.regs rbFrontier ∧ y.regs rbFrontier ≤ F + time S p k D fuel h ∧ (∀ a < F, y.mem a = x.mem a) ∧
      y.regs rbBeta = radix w ∧ y.regs rbHalf = w / 2 ∧ y.regs rbPw = PW ∧ y.regs rbK = k ∧
      y.regs rbFuel = fuel ∧ y.regs rbD = D ∧ y.regs rbPx = PX := by
  have h1 : Fits w 1 := fits_one (by omega)
  have hTt : time S p k D fuel h = fuel * (iterTime S p k D h + 2) + fuel * iterAlloc S p k D h + k + 30 := rfl
  have hfk : Fits w (k + 1) := hfit.of_le (by rw [hTt]; omega)
  unfold program
  wram_exec [hd, hpx, hk]
  refine WP.name fun x₀ hx₀ => ?_
  have hm₀ : x₀.mem = x.mem := by subst hx₀; rfl
  have k₀ : ∀ j : Fin 512, j ≠ uOne → j ≠ uI → j ≠ uD → j ≠ uX → j ≠ uKp → x₀.regs j = x.regs j :=
    fun j n₁ n₂ n₃ n₄ n₅ => by subst hx₀; wram_simp
  have x₀I : x₀.regs uI = 0 := by subst hx₀; wram_simp
  have x₀one : x₀.regs uOne = 1 := by subst hx₀; wram_simp
  have x₀kp : x₀.regs uKp = k + 1 := by subst hx₀; wram_simp [hk]
  have x₀D : x₀.regs uD = D := by subst hx₀; wram_simp [hd]
  have x₀X : x₀.regs uX = PX := by subst hx₀; wram_simp [hpx]
  have x₀F : x₀.regs rbFrontier = F := by
    rw [k₀ rbFrontier (by decide) (by decide) (by decide) (by decide) (by decide), hf]
  have x₀pw : x₀.regs rbPw = PW := by rw [k₀ rbPw (by decide) (by decide) (by decide) (by decide) (by decide), hpw]
  have x₀k : x₀.regs rbK = k := by rw [k₀ rbK (by decide) (by decide) (by decide) (by decide) (by decide), hk]
  have x₀fu : x₀.regs rbFuel = fuel := by
    rw [k₀ rbFuel (by decide) (by decide) (by decide) (by decide) (by decide), hfu]
  have x₀β : x₀.regs rbBeta = radix w := by
    rw [k₀ rbBeta (by decide) (by decide) (by decide) (by decide) (by decide), hbeta]
  have x₀h : x₀.regs rbHalf = w / 2 := by
    rw [k₀ rbHalf (by decide) (by decide) (by decide) (by decide) (by decide), hhalf]
  have hW₀ : RatFamAt w x₀.mem PW W F := by rw [hm₀]; exact hW
  have hI₀ : Inv S w x₀ W fuel X F h x₀ :=
    ⟨fun _ _ _ => rfl, fun _ _ => rfl, by rw [x₀I]; omega, by rw [x₀F], by rw [x₀F, x₀I]; omega,
      fuel, D, X, RBReach.refl, x₀D, by rw [x₀X, x₀F, hm₀]; exact hX, Or.inl (by rw [x₀I]; omega)⟩
  obtain ⟨y, hrun, hIy, hstop⟩ := ExecWithin.loop_invariant (cond := .lt uI rbFuel) (body := body S)
    (Inv S w x₀ W fuel X F h) (fun y' => fuel - y'.regs uI)
    (fun y' hy' hc => body_exec S hw x₀ x₀pw x₀k x₀fu x₀β x₀h x₀one x₀kp hW₀ hWs hXs
      (hfit.of_le (by rw [hTt]; omega)) y' hy' hc) hI₀
  rw [x₀I, Nat.sub_zero] at hrun
  refine WP.of_execWithin hrun ?_
  obtain ⟨hregs, hmem, hIle, hFlo, hFhi, f, D', X', hreach, hD', hX', hrel⟩ := hIy
  have ky : ∀ j : Fin 512, 448 ≤ j.val → j ∉ loopRegs → y.regs j = x₀.regs j := hregs
  have yfu : y.regs rbFuel = fuel := by rw [ky rbFuel (by decide) (by decide), x₀fu]
  rw [Cond.holds_lt, yfu] at hstop
  have hIf : y.regs uI = fuel := by omega
  have hres : reduceBlowup (iqsRoundUpOpt MaxMinorFinder.bareiss) W fuel D X = ⟨D', X'⟩ := by
    rw [← rbReach_tail W hreach]
    rcases hrel with e | ⟨-, e⟩
    · have hf0 : f = 0 := by omega
      subst hf0
      rfl
    · exact e
  obtain ⟨Fy, hFy⟩ : ∃ v, y.regs rbFrontier = v := ⟨_, rfl⟩
  rw [hFy] at hFlo hFhi hX'
  obtain ⟨PX', hPX'⟩ : ∃ v, y.regs uX = v := ⟨_, rfl⟩
  rw [hPX'] at hX'
  rw [hIf] at hFhi
  have yone : y.regs uOne = 1 := by rw [ky uOne (by decide) (by decide), x₀one]
  have hf₁ : Fits w (Fy + 1) := hfit.of_le (by rw [hTt]; omega)
  have hf₂ : Fits w (Fy + 1 + 1) := hfit.of_le (by rw [hTt]; omega)
  wram_exec [hFy, hD', hPX', yone]
  rw [hres]
  refine ⟨⟨by wram_simp; omega, by wram_simp, ?_⟩, by wram_simp; omega, by wram_simp; omega,
    fun a ha => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · wram_simp
    exact (hX'.mono_mem fun a ha => by simp only [Function.update_apply]; split_ifs <;> omega).mono (by omega)
  · have n₁ : a ≠ Fy := by omega
    have n₂ : a ≠ Fy + 1 := by omega
    wram_simp
    rw [hmem a ha, hm₀]
  · wram_simp; rw [ky rbBeta (by decide) (by decide), x₀β]
  · wram_simp; rw [ky rbHalf (by decide) (by decide), x₀h]
  · wram_simp; rw [ky rbPw (by decide) (by decide), x₀pw]
  · wram_simp; rw [ky rbK (by decide) (by decide), x₀k]
  · wram_simp; exact yfu
  · wram_simp; rw [ky rbD (by decide) (by decide), k₀ rbD (by decide) (by decide) (by decide) (by decide) (by decide), hd]
  · wram_simp; rw [ky rbPx (by decide) (by decide), k₀ rbPx (by decide) (by decide) (by decide) (by decide) (by decide),
      hpx]

/-- `ReduceBlowupW.exec` on renamed registers. -/
theorem exec_rename (S : RegularizeSpec) {r w : ℕ} (g : Fin 512 → Fin r) (hg : g.Injective) (hw : 2 ≤ w)
    (x : Data r) {p k D fuel h F PW PX : ℕ} {W : Fin p → Matrix (Fin k) (Fin k) ℚ}
    {X : Fin p → Matrix (Fin D) (Fin D) ℚ}
    (hbeta : x.regs (g rbBeta) = radix w) (hhalf : x.regs (g rbHalf) = w / 2) (hf : x.regs (g rbFrontier) = F)
    (hpw : x.regs (g rbPw) = PW) (hk : x.regs (g rbK) = k) (hfu : x.regs (g rbFuel) = fuel)
    (hd : x.regs (g rbD) = D) (hpx : x.regs (g rbPx) = PX) (hW : RatFamAt w x.mem PW W F)
    (hX : RatFamAt w x.mem PX X F) (hWs : IqsFracBound W h)
    (hXs : ∀ f D' (X' : Fin p → Matrix (Fin D') (Fin D') ℚ), RBReach W fuel D X f D' X' → IqsFracBound X' h)
    (hfit : Fits w (F + time S p k D fuel h)) :
    ∃ y, ExecWithin w ((program S).rename g) x y (time S p k D fuel h) ∧
      StateAt w y.mem (y.regs (g rbRes)) (reduceBlowup (iqsRoundUpOpt MaxMinorFinder.bareiss) W fuel D X)
        (y.regs (g rbFrontier)) ∧
      F ≤ y.regs (g rbFrontier) ∧ y.regs (g rbFrontier) ≤ F + time S p k D fuel h ∧ (∀ a < F, y.mem a = x.mem a) ∧
      y.regs (g rbBeta) = radix w ∧ y.regs (g rbHalf) = w / 2 ∧ y.regs (g rbPw) = PW ∧ y.regs (g rbK) = k ∧
      y.regs (g rbFuel) = fuel ∧ y.regs (g rbD) = D ∧ y.regs (g rbPx) = PX ∧
      ∀ j, (∀ i, g i ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec S hw (x.comap g) hbeta hhalf hf hpw hk hfu hd hpx hW hX hWs hXs hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, hframe⟩

end ReduceBlowupW

end ShortestVectorLIP.WordRAM.IqsW
