import ShortestVectorLIP.WordRAM.IQS.ReduceBlowup
import ShortestVectorLIP.WordRAM.IQS.ReduceCoeffs

/-!
# [IQS18] on the word RAM, XVIII: steps 3–5 of a round

Steps 3–5 of a round of the main loop ([IQS18] proof of Thm. 1.5, `roundFinish` in `ShrunkSubspace/IQS/MainLoop.lean`)
on the word RAM, for any code `RG` of the regularity lemma, following `roundFinish_eq_let` (`FormsFInc.lean`): the
regularity lemma ([IQS18] Lemma 4.1) on `(B, D, r + 1, X₁)` once; if it returns no window, the state `⟨D, X₁⟩`;
otherwise, for the window `(I, J)`, the window family `fun i => (B i).submatrix I J` (`WindowW`), the blow-up reduction
on it with fuel `D` (`ReduceBlowupW`, [IQS18] Lemma 5.2 iterated) and the coefficient reduction ([IQS18] Lemma 2.1,
`ReduceCoeffsW`) with `N = (r + 1) D'`. It proves no numbered lemma of the paper.

The sizes enter as one hypothesis `RoundFinishHyp B r X₁ h β b`: the regularity lemma on fractions of size `h`, every
state visited by the blow-up reduction of size `h`, and the size hypothesis of the coefficient reduction.

## Cost

`time RG p n D r h β b = RG.time p n n D (r + 1) h + someTime RG p n D r h β b + r + 40`, with
`someTime = WindowW.time p (r + 1) (r + 1) + famAlloc p (r + 1) (r + 1) + ReduceBlowupW.time RG p (r + 1) D D h +
ReduceCoeffsW.time p n n D ((r + 1) D) β b + 40` (the blow-up reduction does not increase the size,
`reduceBlowup_fst_le`).
-/

namespace ShortestVectorLIP.WordRAM.IqsW

open Cslib.WordRAM Cslib.WordRAM.Multiword ShortestVectorLIP.WordRAM ShortestVectorLIP.ShrunkSubspace
open SelMatW (famAlloc famTime famAlloc_mono famTime_mono)

/-- **The blow-up reduction does not increase the size.** -/
theorem reduceBlowup_fst_le (RU : RoundUpOpt ℚ) {p k : ℕ} (W : Fin p → Matrix (Fin k) (Fin k) ℚ) :
    ∀ (fuel D : ℕ) (X : Fin p → Matrix (Fin D) (Fin D) ℚ), (reduceBlowup RU W fuel D X).1 ≤ D
  | 0, _, _ => le_rfl
  | _ + 1, 0, _ => le_rfl
  | fuel + 1, D₀ + 1, X => by
    by_cases hlt : k + 1 < D₀ + 1
    · rw [reduceBlowup, ite_eq_left hlt]
      exact (reduceBlowup_fst_le RU W fuel D₀ _).trans (Nat.le_succ D₀)
    · rw [reduceBlowup, ite_eq_right hlt]

/-- `roundFinish` once the regularity step has returned no window. -/
theorem roundFinish_eq_of_none {K : Type} [Field K] [DecidableEq K] [CharZero K] (F : MaxMinorFinder K)
    (RU : RoundUpOpt K) {p n : ℕ} (B : Fin p → Matrix (Fin n) (Fin n) K) {D : ℕ} (r : ℕ)
    (X₁ : Fin p → Matrix (Fin D) (Fin D) K) (h : (RU.run B D (r + 1) X₁).2 = none) :
    roundFinish F RU B r X₁ = ⟨D, X₁⟩ := by
  unfold roundFinish
  rw [h]

/-- **The size hypothesis of steps 3–5**: the family `B` and the coefficients `X₁` are fractions of size `h`; for the
window `(I, J)`, if any, every state visited by the blow-up reduction is of size `h`, and the coefficient reduction
satisfies `ReduceCoeffsHyp` with `β`, `b`. -/
def RoundFinishHyp {p n D : ℕ} (B : Fin p → Matrix (Fin n) (Fin n) ℚ) (r : ℕ) (X₁ : Fin p → Matrix (Fin D) (Fin D) ℚ)
    (h β b : ℕ) : Prop :=
  IqsFracBound B h ∧ IqsFracBound X₁ h ∧
    ∀ I J, (iqsRegularize MaxMinorFinder.bareiss B D (r + 1) X₁).2 = some (I, J) →
      (∀ f D' (X' : Fin p → Matrix (Fin D') (Fin D') ℚ),
        RBReach (fun i => (B i).submatrix I J) D D (iqsRegularize MaxMinorFinder.bareiss B D (r + 1) X₁).1 f D' X' →
          IqsFracBound X' h) ∧
      ReduceCoeffsHyp B ((r + 1) * (reduceBlowup (iqsRoundUpOpt MaxMinorFinder.bareiss) (fun i => (B i).submatrix I J)
          D D (iqsRegularize MaxMinorFinder.bareiss B D (r + 1) X₁).1).1)
        (reduceBlowup (iqsRoundUpOpt MaxMinorFinder.bareiss) (fun i => (B i).submatrix I J) D D
          (iqsRegularize MaxMinorFinder.bareiss B D (r + 1) X₁).1).2 β b

namespace RoundFinishW

/-- Role: the family `B` (`RatFamAt`, `p` matrices `n × n`). -/
abbrev rfPb : Fin 576 := 560
/-- Role: the blow-up size `D`. -/
abbrev rfD : Fin 576 := 561
/-- Role: `r` (the window has size `r + 1`). -/
abbrev rfR : Fin 576 := 562
/-- Role: the coefficients `X₁` (`RatFamAt`, `p` matrices `D × D`). -/
abbrev rfPx : Fin 576 := 563
/-- Role: the radix. -/
abbrev rfBeta : Fin 576 := 564
/-- Role: `w / 2`. -/
abbrev rfHalf : Fin 576 := 565
/-- Role: the frontier. -/
abbrev rfFrontier : Fin 576 := 566
/-- Role (output): the state `roundFinish … B r X₁` (`StateAt`). -/
abbrev rfRes : Fin 576 := 567
/-- `Regularize` bank: the family. -/
abbrev bgPb : Fin 576 := 432
/-- `Regularize` bank: `d`. -/
abbrev bgD : Fin 576 := 433
/-- `Regularize` bank: `r`. -/
abbrev bgR : Fin 576 := 434
/-- `Regularize` bank: the coefficients. -/
abbrev bgPx : Fin 576 := 435
/-- `Regularize` bank: the radix. -/
abbrev bgBeta : Fin 576 := 436
/-- `Regularize` bank: `w / 2`. -/
abbrev bgHalf : Fin 576 := 437
/-- `Regularize` bank: the frontier. -/
abbrev bgFr : Fin 576 := 438
/-- `Regularize` bank: the coefficients computed. -/
abbrev bgRes : Fin 576 := 439
/-- `Regularize` bank: the window. -/
abbrev bgWin : Fin 576 := 440
/-- `WindowW` bank: the frontier. -/
abbrev wwFr : Fin 576 := 0
/-- `WindowW` bank: the window family. -/
abbrev wwRes : Fin 576 := 1
/-- `WindowW` bank: the rows. -/
abbrev wwNr : Fin 576 := 4
/-- `WindowW` bank: the columns. -/
abbrev wwNc : Fin 576 := 5
/-- `WindowW` bank: the family. -/
abbrev wwPb : Fin 576 := 23
/-- `WindowW` bank: the rows of the window. -/
abbrev wwPi : Fin 576 := 24
/-- `WindowW` bank: the columns of the window. -/
abbrev wwPj : Fin 576 := 25
/-- `ReduceBlowupW` bank: the window family. -/
abbrev brPw : Fin 576 := 496
/-- `ReduceBlowupW` bank: `k`. -/
abbrev brK : Fin 576 := 497
/-- `ReduceBlowupW` bank: the fuel. -/
abbrev brFuel : Fin 576 := 498
/-- `ReduceBlowupW` bank: `D`. -/
abbrev brD : Fin 576 := 499
/-- `ReduceBlowupW` bank: the coefficients. -/
abbrev brPx : Fin 576 := 500
/-- `ReduceBlowupW` bank: the radix. -/
abbrev brBeta : Fin 576 := 501
/-- `ReduceBlowupW` bank: `w / 2`. -/
abbrev brHalf : Fin 576 := 502
/-- `ReduceBlowupW` bank: the frontier. -/
abbrev brFr : Fin 576 := 503
/-- `ReduceBlowupW` bank: the state. -/
abbrev brRes : Fin 576 := 504
/-- `ReduceCoeffsW` bank: the family. -/
abbrev bcPb : Fin 576 := 368
/-- `ReduceCoeffsW` bank: `N`. -/
abbrev bcN : Fin 576 := 369
/-- `ReduceCoeffsW` bank: the coefficients. -/
abbrev bcPx : Fin 576 := 370
/-- `ReduceCoeffsW` bank: the radix. -/
abbrev bcBeta : Fin 576 := 371
/-- `ReduceCoeffsW` bank: `w / 2`. -/
abbrev bcHalf : Fin 576 := 372
/-- `ReduceCoeffsW` bank: the frontier. -/
abbrev bcFr : Fin 576 := 373
/-- `ReduceCoeffsW` bank: the reduced coefficients. -/
abbrev bcRes : Fin 576 := 374
/-- Constant one. -/
abbrev uOne : Fin 576 := 512
/-- `r + 1`. -/
abbrev uR1 : Fin 576 := 513
/-- The coefficients of the regularity lemma. -/
abbrev uX1 : Fin 576 := 514
/-- The window record. -/
abbrev uWin : Fin 576 := 515
/-- The frontier after the regularity lemma. -/
abbrev uF1 : Fin 576 := 516
/-- The flag of the window. -/
abbrev uFlag : Fin 576 := 517
/-- Scratch. -/
abbrev uS : Fin 576 := 518
/-- The rows of the window. -/
abbrev uI : Fin 576 := 519
/-- The columns of the window. -/
abbrev uJ : Fin 576 := 520
/-- The window family. -/
abbrev uW : Fin 576 := 521
/-- The frontier after the window family. -/
abbrev uF2 : Fin 576 := 522
/-- The state of the blow-up reduction. -/
abbrev uSt : Fin 576 := 523
/-- The frontier after the blow-up reduction. -/
abbrev uF3 : Fin 576 := 524
/-- The size `D'` of the state. -/
abbrev uD2 : Fin 576 := 525
/-- The coefficients of the state. -/
abbrev uX2 : Fin 576 := 526
/-- `N = (r + 1) D'`. -/
abbrev uN : Fin 576 := 527
/-- The reduced coefficients. -/
abbrev uX3 : Fin 576 := 528
/-- The frontier after the coefficient reduction. -/
abbrev uF4 : Fin 576 := 529

/-- The bank of `WindowW`. -/
theorem h40 : 40 ≤ 576 := by norm_num
/-- The bank of `ReduceCoeffsW`. -/
theorem h384 : 384 ≤ 576 := by norm_num
/-- The bank of `RegularizeSpec`. -/
theorem h448 : 448 ≤ 576 := by norm_num
/-- The bank of `ReduceBlowupW`. -/
theorem h512 : 512 ≤ 576 := by norm_num

/-- **The branch with a window**: the window family, the blow-up reduction, the coefficient reduction and the output
state. -/
def someCode (RG : RegularizeSpec) : Code .standard 576 := ram[
  uS ← uWin + uOne; uI ← *uS; uS ← uS + uOne; uJ ← *uS;
  wwFr ← uF1; wwPb ← rfPb; wwPi ← uI; wwPj ← uJ; wwNr ← uR1; wwNc ← uR1;
  ⟪WindowW.program.rename (natBank h40)⟫;
  uW ← wwRes; uF2 ← wwFr;
  brPw ← uW; brK ← uR1; brFuel ← rfD; brD ← rfD; brPx ← uX1; brBeta ← rfBeta; brHalf ← rfHalf; brFr ← uF2;
  ⟪(ReduceBlowupW.program RG).rename (natBank h512)⟫;
  uSt ← brRes; uF3 ← brFr; uD2 ← *uSt; uS ← uSt + uOne; uX2 ← *uS; uN ← uR1 * uD2;
  bcPb ← rfPb; bcN ← uN; bcPx ← uX2; bcBeta ← rfBeta; bcHalf ← rfHalf; bcFr ← uF3;
  ⟪ReduceCoeffsW.program.rename (natBank h384)⟫;
  uX3 ← bcRes; uF4 ← bcFr;
  *uF4 ← uD2; uS ← uF4 + uOne; *uS ← uX3; uS ← uS + uOne; rfRes ← uF4; rfFrontier ← uS ]

/-- **Steps 3–5 of a round on the word RAM**, for the code `RG` of the regularity lemma. -/
def program (RG : RegularizeSpec) : Code .standard 576 := ram[
  uOne ← #1; uR1 ← rfR + uOne;
  bgPb ← rfPb; bgD ← rfD; bgR ← uR1; bgPx ← rfPx; bgBeta ← rfBeta; bgHalf ← rfHalf; bgFr ← rfFrontier;
  ⟪RG.program.rename (natBank h448)⟫;
  uX1 ← bgRes; uWin ← bgWin; uF1 ← bgFr; uFlag ← *uWin;
  if uFlag = uOne then [ ⟪someCode RG⟫ ]
  else [ *uF1 ← rfD; uS ← uF1 + uOne; *uS ← rfPx; uS ← uS + uOne; rfRes ← uF1; rfFrontier ← uS ] ]

/-- The instruction bound of the branch with a window (also the cell bound). -/
def someTime (RG : RegularizeSpec) (p n D r h β b : ℕ) : ℕ :=
  WindowW.time p (r + 1) (r + 1) + famAlloc p (r + 1) (r + 1) + ReduceBlowupW.time RG p (r + 1) D D h +
    ReduceCoeffsW.time p n n D ((r + 1) * D) β b + 40

/-- **The instruction bound of `RoundFinishW`** (also the cell bound). -/
def time (RG : RegularizeSpec) (p n D r h β b : ℕ) : ℕ :=
  RG.time p n n D (r + 1) h + someTime RG p n D r h β b + r + 40

/-- **`time` is monotone** in all its arguments. -/
theorem time_mono (RG : RegularizeSpec) {p n D r h β b p' n' D' r' h' β' b' : ℕ} (hp : p ≤ p') (hn : n ≤ n')
    (hD : D ≤ D') (hr : r ≤ r') (hh : h ≤ h') (hβ : β ≤ β') (hb : b ≤ b') :
    time RG p n D r h β b ≤ time RG p' n' D' r' h' β' b' := by
  unfold time someTime
  have h1 := RG.time_mono hp hn hn hD (show r + 1 ≤ r' + 1 by omega) hh
  have h2 := WindowW.time_mono hp (show r + 1 ≤ r' + 1 by omega) (show r + 1 ≤ r' + 1 by omega)
  have h3 := famAlloc_mono hp (show r + 1 ≤ r' + 1 by omega) (show r + 1 ≤ r' + 1 by omega)
  have h4 := ReduceBlowupW.time_mono RG hp (show r + 1 ≤ r' + 1 by omega) hD hD hh
  have h5 := ReduceCoeffsW.time_mono hp hn hn hD (Nat.mul_le_mul (show r + 1 ≤ r' + 1 by omega) hD) hβ hb
  omega

/-! ### The branch with a window -/

set_option maxHeartbeats 32000000 in
/-- **The branch with a window.** From the window record `Q` (`OptWindowAt` of `some (I, J)`), the coefficients `X'` of
the regularity lemma, the family `B`, all below `F₁`, the program writes the state
`⟨st.1, reduceCoeffs MaxMinorFinder.bareiss B ((r + 1) st.1) st.2⟩` for the output `st` of the blow-up reduction on the
window family, within `someTime RG p n D r h β b` instructions and cells. -/
theorem some_exec (RG : RegularizeSpec) {w : ℕ} (hw : 2 ≤ w) (x : Data 576) {p n D r h β b F₁ PB PX Q : ℕ}
    {B : Fin p → Matrix (Fin n) (Fin n) ℚ} {X' : Fin p → Matrix (Fin D) (Fin D) ℚ} {I J : Fin (r + 1) → Fin n}
    (hbeta : x.regs rfBeta = radix w) (hhalf : x.regs rfHalf = w / 2) (hpb : x.regs rfPb = PB) (hd : x.regs rfD = D)
    (hone : x.regs uOne = 1) (hr1 : x.regs uR1 = r + 1) (hx1 : x.regs uX1 = PX) (hwin : x.regs uWin = Q)
    (hf1 : x.regs uF1 = F₁) (hB : RatFamAt w x.mem PB B F₁) (hX : RatFamAt w x.mem PX X' F₁)
    (hQ : OptWindowAt x.mem Q (some (I, J)) F₁) (hBs : IqsFracBound B h)
    (hXs : ∀ f D' (X'' : Fin p → Matrix (Fin D') (Fin D') ℚ),
      RBReach (fun i => (B i).submatrix I J) D D X' f D' X'' → IqsFracBound X'' h)
    (hyp : ReduceCoeffsHyp B ((r + 1) * (reduceBlowup (iqsRoundUpOpt MaxMinorFinder.bareiss)
      (fun i => (B i).submatrix I J) D D X').1)
      (reduceBlowup (iqsRoundUpOpt MaxMinorFinder.bareiss) (fun i => (B i).submatrix I J) D D X').2 β b)
    (hfit : Fits w (F₁ + someTime RG p n D r h β b)) :
    ∃ y, ExecWithin w (someCode RG) x y (someTime RG p n D r h β b) ∧
      StateAt w y.mem (y.regs rfRes)
        ⟨(reduceBlowup (iqsRoundUpOpt MaxMinorFinder.bareiss) (fun i => (B i).submatrix I J) D D X').1,
          reduceCoeffs MaxMinorFinder.bareiss B ((r + 1) * (reduceBlowup (iqsRoundUpOpt MaxMinorFinder.bareiss)
            (fun i => (B i).submatrix I J) D D X').1)
            (reduceBlowup (iqsRoundUpOpt MaxMinorFinder.bareiss) (fun i => (B i).submatrix I J) D D X').2⟩
        (y.regs rfFrontier) ∧
      F₁ ≤ y.regs rfFrontier ∧ y.regs rfFrontier ≤ F₁ + someTime RG p n D r h β b ∧
      (∀ a < F₁, y.mem a = x.mem a) ∧ ∀ j : Fin 576, 560 ≤ j.val → j ≠ rfRes → j ≠ rfFrontier → y.regs j = x.regs j := by
  obtain ⟨hQ2, hQ1, hI, hJ⟩ := hQ
  obtain ⟨PI, hPI⟩ : ∃ v, x.mem (Q + 1) = v := ⟨_, rfl⟩
  obtain ⟨PJ, hPJ⟩ : ∃ v, x.mem (Q + 2) = v := ⟨_, rfl⟩
  rw [hPI] at hI
  rw [hPJ] at hJ
  generalize hst : reduceBlowup (iqsRoundUpOpt MaxMinorFinder.bareiss) (fun i => (B i).submatrix I J) D D X' = st
    at hyp ⊢
  have hstD : st.1 ≤ D := hst ▸ reduceBlowup_fst_le _ _ D D X'
  have hST : someTime RG p n D r h β b = WindowW.time p (r + 1) (r + 1) + famAlloc p (r + 1) (r + 1) +
      ReduceBlowupW.time RG p (r + 1) D D h + ReduceCoeffsW.time p n n D ((r + 1) * D) β b + 40 := rfl
  have hRC : ReduceCoeffsW.time p n n st.1 ((r + 1) * st.1) β b ≤ ReduceCoeffsW.time p n n D ((r + 1) * D) β b :=
    ReduceCoeffsW.time_mono le_rfl le_rfl le_rfl hstD (Nat.mul_le_mul_left _ hstD) le_rfl le_rfl
  have hNle : (r + 1) * st.1 ≤ ReduceCoeffsW.time p n n st.1 ((r + 1) * st.1) β b := by
    unfold ReduceCoeffsW.time ReduceCoeffsW.cells; omega
  have hf₁ : Fits w (Q + 1) := hfit.of_le (by omega)
  have hf₂ : Fits w (Q + 1 + 1) := hfit.of_le (by omega)
  unfold someCode
  wram_exec [hwin, hone, hPI, hPJ, hf1, hpb, hr1]
  refine WP.name fun x₁ hx₁ => ?_
  have hm₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have k₁ : ∀ j : Fin 576, 512 ≤ j.val → j ≠ uS → j ≠ uI → j ≠ uJ → x₁.regs j = x.regs j := fun j hj n₁ n₂ n₃ => by
    have n₄ : j ≠ wwFr := fun e => by rw [e] at hj; exact absurd hj (by decide)
    have n₅ : j ≠ wwPb := fun e => by rw [e] at hj; exact absurd hj (by decide)
    have n₆ : j ≠ wwPi := fun e => by rw [e] at hj; exact absurd hj (by decide)
    have n₇ : j ≠ wwPj := fun e => by rw [e] at hj; exact absurd hj (by decide)
    have n₈ : j ≠ wwNr := fun e => by rw [e] at hj; exact absurd hj (by decide)
    have n₉ : j ≠ wwNc := fun e => by rw [e] at hj; exact absurd hj (by decide)
    subst hx₁; wram_simp
  have hB₁ : RatFamAt w x₁.mem PB B F₁ := by rw [hm₁]; exact hB
  have hI₁ : IdxAt x₁.mem PI I F₁ := by rw [hm₁]; exact hI
  have hJ₁ : IdxAt x₁.mem PJ J F₁ := by rw [hm₁]; exact hJ
  wram_call (WindowW.exec_rename (natBank h40) (natBank_injective _) hw x₁ (PB := PB) (PI := PI) (PJ := PJ) (f := F₁)
    (p := p) (m := n) (n := n) (k := r + 1) (l := r + 1) (B := B) (I := I) (J := J)
    (by subst hx₁; wram_simp [hf1]) (by subst hx₁; wram_simp [hpb]) (by subst hx₁; wram_simp [hwin, hone, hPI])
    (by subst hx₁; wram_simp [hwin, hone, hPJ]) (by subst hx₁; wram_simp [hr1]) (by subst hx₁; wram_simp [hr1])
    hB₁ hI₁ hJ₁ (hfit.of_le (by omega)))
    with y₁ ⟨hW₁, hlo₁, hhi₁, hmem₁, -, -, -, -, -, hout₁⟩
  obtain ⟨PW, hPW⟩ : ∃ v, y₁.regs (natBank h40 SelMatW.res) = v := ⟨_, rfl⟩
  obtain ⟨F₂, hF₂⟩ : ∃ v, y₁.regs (natBank h40 SelMatW.frontier) = v := ⟨_, rfl⟩
  have hW : RatFamAt w y₁.mem PW (fun i => (B i).submatrix I J) F₂ := by rw [← hPW, ← hF₂]; exact hW₁
  have hlo₁' : F₁ ≤ F₂ := by rw [← hF₂]; exact hlo₁
  have hhi₁' : F₂ ≤ F₁ + famAlloc p (r + 1) (r + 1) := by rw [← hF₂]; exact hhi₁
  have hm₁' : ∀ a < F₁, y₁.mem a = x.mem a := fun a ha => by rw [hmem₁ a ha, hm₁]
  have k₁' : ∀ j : Fin 576, 512 ≤ j.val → j ≠ uS → j ≠ uI → j ≠ uJ → y₁.regs j = x.regs j :=
    fun j hj n₁ n₂ n₃ => by rw [hout₁ j fun i => natBank_ne _ (by omega) i, k₁ j hj n₁ n₂ n₃]
  have hPW' : y₁.regs wwRes = PW := hPW
  have hF₂' : y₁.regs wwFr = F₂ := hF₂
  have y₁r1 : y₁.regs uR1 = r + 1 := by rw [k₁' uR1 (by decide) (by decide) (by decide) (by decide), hr1]
  have y₁d : y₁.regs rfD = D := by rw [k₁' rfD (by decide) (by decide) (by decide) (by decide), hd]
  have y₁x1 : y₁.regs uX1 = PX := by rw [k₁' uX1 (by decide) (by decide) (by decide) (by decide), hx1]
  have y₁β : y₁.regs rfBeta = radix w := by rw [k₁' rfBeta (by decide) (by decide) (by decide) (by decide), hbeta]
  have y₁h : y₁.regs rfHalf = w / 2 := by rw [k₁' rfHalf (by decide) (by decide) (by decide) (by decide), hhalf]
  wram_exec [hPW', hF₂', y₁r1, y₁d, y₁x1, y₁β, y₁h]
  refine WP.name fun x₂ hx₂ => ?_
  have hm₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
  have k₂ : ∀ j : Fin 576, 512 ≤ j.val → j ≠ uW → j ≠ uF2 → x₂.regs j = y₁.regs j := fun j hj n₁ n₂ => by
    have n₃ : j ≠ brPw := fun e => by rw [e] at hj; exact absurd hj (by decide)
    have n₄ : j ≠ brK := fun e => by rw [e] at hj; exact absurd hj (by decide)
    have n₅ : j ≠ brFuel := fun e => by rw [e] at hj; exact absurd hj (by decide)
    have n₆ : j ≠ brD := fun e => by rw [e] at hj; exact absurd hj (by decide)
    have n₇ : j ≠ brPx := fun e => by rw [e] at hj; exact absurd hj (by decide)
    have n₈ : j ≠ brBeta := fun e => by rw [e] at hj; exact absurd hj (by decide)
    have n₉ : j ≠ brHalf := fun e => by rw [e] at hj; exact absurd hj (by decide)
    have n₁₀ : j ≠ brFr := fun e => by rw [e] at hj; exact absurd hj (by decide)
    subst hx₂; wram_simp
  have hW₂ : RatFamAt w x₂.mem PW (fun i => (B i).submatrix I J) F₂ := by rw [hm₂]; exact hW
  have hX₂ : RatFamAt w x₂.mem PX X' F₂ := by
    rw [hm₂]; exact (hX.mono_mem fun a ha => hm₁' a ha).mono hlo₁'
  wram_call (ReduceBlowupW.exec_rename RG (natBank h512) (natBank_injective _) hw x₂ (p := p) (k := r + 1) (D := D)
    (fuel := D) (h := h) (F := F₂) (PW := PW) (PX := PX) (W := fun i => (B i).submatrix I J) (X := X')
    (by subst hx₂; wram_simp [y₁β]) (by subst hx₂; wram_simp [y₁h]) (by subst hx₂; wram_simp [hF₂'])
    (by subst hx₂; wram_simp [hPW']) (by subst hx₂; wram_simp [y₁r1]) (by subst hx₂; wram_simp [y₁d])
    (by subst hx₂; wram_simp [y₁d]) (by subst hx₂; wram_simp [y₁x1]) hW₂ hX₂ (hBs.submatrix I J) hXs
    (hfit.of_le (by omega)))
    with y₂ ⟨hS₂, hlo₂, hhi₂, hmem₂, -, -, -, -, -, -, -, hout₂⟩
  rw [hst] at hS₂
  obtain ⟨PS, hPS⟩ : ∃ v, y₂.regs (natBank h512 ReduceBlowupW.rbRes) = v := ⟨_, rfl⟩
  obtain ⟨F₃, hF₃⟩ : ∃ v, y₂.regs (natBank h512 ReduceBlowupW.rbFrontier) = v := ⟨_, rfl⟩
  have hS : StateAt w y₂.mem PS st F₃ := by rw [← hPS, ← hF₃]; exact hS₂
  have hlo₂' : F₂ ≤ F₃ := by rw [← hF₃]; exact hlo₂
  have hhi₂' : F₃ ≤ F₂ + ReduceBlowupW.time RG p (r + 1) D D h := by rw [← hF₃]; exact hhi₂
  have hm₂' : ∀ a < F₂, y₂.mem a = y₁.mem a := fun a ha => by rw [hmem₂ a ha, hm₂]
  have k₂' : ∀ j : Fin 576, 512 ≤ j.val → j ≠ uW → j ≠ uF2 → y₂.regs j = y₁.regs j := fun j hj n₁ n₂ => by
    rw [hout₂ j fun i => natBank_ne _ hj i, k₂ j hj n₁ n₂]
  obtain ⟨hPS1, hPSd, hPSx⟩ := hS
  obtain ⟨PX2, hPX2⟩ : ∃ v, y₂.mem (PS + 1) = v := ⟨_, rfl⟩
  rw [hPX2] at hPSx
  have hPS' : y₂.regs brRes = PS := hPS
  have hF₃' : y₂.regs brFr = F₃ := hF₃
  have y₂one : y₂.regs uOne = 1 := by
    rw [k₂' uOne (by decide) (by decide) (by decide), k₁' uOne (by decide) (by decide) (by decide) (by decide), hone]
  have y₂r1 : y₂.regs uR1 = r + 1 := by rw [k₂' uR1 (by decide) (by decide) (by decide), y₁r1]
  have y₂pb : y₂.regs rfPb = PB := by
    rw [k₂' rfPb (by decide) (by decide) (by decide), k₁' rfPb (by decide) (by decide) (by decide) (by decide), hpb]
  have y₂β : y₂.regs rfBeta = radix w := by rw [k₂' rfBeta (by decide) (by decide) (by decide), y₁β]
  have y₂h : y₂.regs rfHalf = w / 2 := by rw [k₂' rfHalf (by decide) (by decide) (by decide), y₁h]
  have hf₃ : Fits w (PS + 1) := hfit.of_le (by omega)
  have hf₄ : Fits w ((r + 1) * st.1) := hfit.of_le (by omega)
  wram_exec [hPS', hF₃', hPSd, y₂one, hPX2, y₂r1, y₂pb, y₂β, y₂h]
  refine WP.name fun x₃ hx₃ => ?_
  have hm₃ : x₃.mem = y₂.mem := by subst hx₃; rfl
  have k₃ : ∀ j : Fin 576, 512 ≤ j.val → j ≠ uSt → j ≠ uF3 → j ≠ uD2 → j ≠ uS → j ≠ uX2 → j ≠ uN →
      x₃.regs j = y₂.regs j := fun j hj n₁ n₂ n₃ n₄ n₅ n₆ => by
    have n₇ : j ≠ bcPb := fun e => by rw [e] at hj; exact absurd hj (by decide)
    have n₈ : j ≠ bcN := fun e => by rw [e] at hj; exact absurd hj (by decide)
    have n₉ : j ≠ bcPx := fun e => by rw [e] at hj; exact absurd hj (by decide)
    have n₁₀ : j ≠ bcBeta := fun e => by rw [e] at hj; exact absurd hj (by decide)
    have n₁₁ : j ≠ bcHalf := fun e => by rw [e] at hj; exact absurd hj (by decide)
    have n₁₂ : j ≠ bcFr := fun e => by rw [e] at hj; exact absurd hj (by decide)
    subst hx₃; wram_simp
  have x₃D2 : x₃.regs uD2 = st.1 := by subst hx₃; wram_simp [hPS', hPSd]
  have hB₃ : RatFamAt w x₃.mem PB B F₃ := by
    rw [hm₃]; exact ((hB.mono_mem fun a ha => by rw [hm₂' a (by omega), hm₁' a ha]).mono (by omega))
  have hX₃ : RatFamAt w x₃.mem PX2 st.2 F₃ := by rw [hm₃]; exact hPSx
  wram_call (ReduceCoeffsW.exec_rename (natBank h384) (natBank_injective _) hw x₃ (p := p) (m := n) (n := n)
    (D := st.1) (N := (r + 1) * st.1) (β := β) (b := b) (F := F₃) (PB := PB) (PX := PX2) (B := B) (X := st.2)
    (by subst hx₃; wram_simp [y₂β]) (by subst hx₃; wram_simp [y₂h]) (by subst hx₃; wram_simp [hF₃'])
    (by subst hx₃; wram_simp [y₂pb]) (by subst hx₃; wram_simp [hPS', hPSd, y₂r1])
    (by subst hx₃; wram_simp [hPS', y₂one, hPX2]) hB₃ hX₃ hyp (hfit.of_le (by omega)))
    with y₃ ⟨hR₃, hlo₃, hhi₃, hmem₃, -, -, -, -, -, hout₃⟩
  obtain ⟨PR, hPR⟩ : ∃ v, y₃.regs (natBank h384 ReduceCoeffsW.rcRes) = v := ⟨_, rfl⟩
  obtain ⟨F₄, hF₄⟩ : ∃ v, y₃.regs (natBank h384 ReduceCoeffsW.rcFrontier) = v := ⟨_, rfl⟩
  have hR : RatFamAt w y₃.mem PR (reduceCoeffs MaxMinorFinder.bareiss B ((r + 1) * st.1) st.2) F₄ := by
    rw [← hPR, ← hF₄]; exact hR₃
  have hlo₃' : F₃ ≤ F₄ := by rw [← hF₄]; exact hlo₃
  have hhi₃' : F₄ ≤ F₃ + ReduceCoeffsW.time p n n st.1 ((r + 1) * st.1) β b := by rw [← hF₄]; exact hhi₃
  have k₃' : ∀ j : Fin 576, 512 ≤ j.val → j ≠ uSt → j ≠ uF3 → j ≠ uD2 → j ≠ uS → j ≠ uX2 → j ≠ uN →
      y₃.regs j = y₂.regs j := fun j hj n₁ n₂ n₃ n₄ n₅ n₆ => by
    rw [hout₃ j fun i => natBank_ne _ (by omega) i, k₃ j hj n₁ n₂ n₃ n₄ n₅ n₆]
  have hPR' : y₃.regs bcRes = PR := hPR
  have hF₄' : y₃.regs bcFr = F₄ := hF₄
  have y₃D2 : y₃.regs uD2 = st.1 := by
    rw [hout₃ uD2 fun i => natBank_ne _ (by decide) i, x₃D2]
  have y₃one : y₃.regs uOne = 1 := by
    rw [k₃' uOne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), y₂one]
  have hf₅ : Fits w (F₄ + 1) := hfit.of_le (by omega)
  have hf₆ : Fits w (F₄ + 1 + 1) := hfit.of_le (by omega)
  have hmem : ∀ a < F₁, y₃.mem a = x.mem a := fun a ha => by
    rw [hmem₃ a (by omega), hm₃, hm₂' a (by omega), hm₁' a ha]
  wram_exec [hPR', hF₄', y₃D2, y₃one]
  refine ⟨⟨by wram_simp; omega, by wram_simp, ?_⟩, by wram_simp; omega, by wram_simp; omega,
    fun a ha => by wram_simp; exact hmem a ha, fun j hj n₁ n₂ => ?_⟩
  · wram_simp
    exact (hR.mono_mem fun a ha => by simp only [Function.update_apply]; split_ifs <;> omega).mono (by omega)
  · have hj' : j ≠ uS := fun e => by rw [e] at hj; exact absurd hj (by decide)
    have hj₃ : j ≠ uX3 := fun e => by rw [e] at hj; exact absurd hj (by decide)
    have hj₄ : j ≠ uF4 := fun e => by rw [e] at hj; exact absurd hj (by decide)
    wram_simp
    rw [k₃' j (by omega) (fun e => by rw [e] at hj; exact absurd hj (by decide))
        (fun e => by rw [e] at hj; exact absurd hj (by decide)) (fun e => by rw [e] at hj; exact absurd hj (by decide))
        hj' (fun e => by rw [e] at hj; exact absurd hj (by decide)) (fun e => by rw [e] at hj; exact absurd hj (by decide)),
      k₂' j (by omega) (fun e => by rw [e] at hj; exact absurd hj (by decide))
        (fun e => by rw [e] at hj; exact absurd hj (by decide)),
      k₁' j (by omega) hj' (fun e => by rw [e] at hj; exact absurd hj (by decide))
        (fun e => by rw [e] at hj; exact absurd hj (by decide))]

/-! ### The program -/

set_option maxHeartbeats 16000000 in
/-- **Steps 3–5 of a round on the word RAM** (`roundFinish_eq_let`). For the family `B` (`p` rational `n × n`
matrices) and the coefficients `X₁` (`p` matrices `D × D`) below the frontier `F`, `D` and `r` in `rfD`, `rfR`, and the
size hypothesis `RoundFinishHyp B r X₁ h β b`, the program writes the state
`roundFinish MaxMinorFinder.bareiss (iqsRoundUpOpt MaxMinorFinder.bareiss) B r X₁` (`StateAt`) within
`time RG p n D r h β b` instructions and cells; memory below `F` and the input registers are unchanged. -/
theorem exec (RG : RegularizeSpec) {w : ℕ} (hw : 2 ≤ w) (x : Data 576) {p n D r h β b F PB PX : ℕ}
    {B : Fin p → Matrix (Fin n) (Fin n) ℚ} {X₁ : Fin p → Matrix (Fin D) (Fin D) ℚ}
    (hbeta : x.regs rfBeta = radix w) (hhalf : x.regs rfHalf = w / 2) (hf : x.regs rfFrontier = F)
    (hpb : x.regs rfPb = PB) (hd : x.regs rfD = D) (hr : x.regs rfR = r) (hpx : x.regs rfPx = PX)
    (hB : RatFamAt w x.mem PB B F) (hX : RatFamAt w x.mem PX X₁ F) (hyp : RoundFinishHyp B r X₁ h β b)
    (hfit : Fits w (F + time RG p n D r h β b)) :
    ∃ y, ExecWithin w (program RG) x y (time RG p n D r h β b) ∧
      StateAt w y.mem (y.regs rfRes)
        (roundFinish MaxMinorFinder.bareiss (iqsRoundUpOpt MaxMinorFinder.bareiss) B r X₁) (y.regs rfFrontier) ∧
      F ≤ y.regs rfFrontier ∧ y.regs rfFrontier ≤ F + time RG p n D r h β b ∧ (∀ a < F, y.mem a = x.mem a) ∧
      y.regs rfBeta = radix w ∧ y.regs rfHalf = w / 2 ∧ y.regs rfPb = PB ∧ y.regs rfD = D ∧ y.regs rfR = r ∧
      y.regs rfPx = PX := by
  obtain ⟨hBs, hXs, hwin⟩ := hyp
  have h1 : Fits w 1 := fits_one (by omega)
  have hTt : time RG p n D r h β b = RG.time p n n D (r + 1) h + someTime RG p n D r h β b + r + 40 := rfl
  have hfr : Fits w (r + 1) := hfit.of_le (by rw [hTt]; omega)
  unfold program
  wram_exec [hr, hpb, hd, hpx, hbeta, hhalf, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have hm₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have k₁ : ∀ j : Fin 576, 512 ≤ j.val → j ≠ uOne → j ≠ uR1 → x₁.regs j = x.regs j := fun j hj n₁ n₂ => by
    have n₃ : j ≠ bgPb := fun e => by rw [e] at hj; exact absurd hj (by decide)
    have n₄ : j ≠ bgD := fun e => by rw [e] at hj; exact absurd hj (by decide)
    have n₅ : j ≠ bgR := fun e => by rw [e] at hj; exact absurd hj (by decide)
    have n₆ : j ≠ bgPx := fun e => by rw [e] at hj; exact absurd hj (by decide)
    have n₇ : j ≠ bgBeta := fun e => by rw [e] at hj; exact absurd hj (by decide)
    have n₈ : j ≠ bgHalf := fun e => by rw [e] at hj; exact absurd hj (by decide)
    have n₉ : j ≠ bgFr := fun e => by rw [e] at hj; exact absurd hj (by decide)
    subst hx₁; wram_simp
  have x₁one : x₁.regs uOne = 1 := by subst hx₁; wram_simp
  have x₁r1 : x₁.regs uR1 = r + 1 := by subst hx₁; wram_simp [hr]
  have hB₁ : RatFamAt w x₁.mem PB B F := by rw [hm₁]; exact hB
  have hX₁ : RatFamAt w x₁.mem PX X₁ F := by rw [hm₁]; exact hX
  wram_call (RG.exec_rename (natBank h448) (natBank_injective _) hw x₁ (p := p) (m := n) (n := n) (d := D)
    (r := r + 1) (h := h) (F := F) (PB := PB) (PX := PX) (B := B) (X := X₁)
    (by subst hx₁; wram_simp [hbeta]) (by subst hx₁; wram_simp [hhalf]) (by subst hx₁; wram_simp [hf])
    (by subst hx₁; wram_simp [hpb]) (by subst hx₁; wram_simp [hd]) (by subst hx₁; wram_simp [hr])
    (by subst hx₁; wram_simp [hpx]) hB₁ hX₁ hBs hXs (hfit.of_le (by omega)))
    with y₁ ⟨hR₁, hW₁, hlo₁, hhi₁, hmem₁, -, -, -, -, -, -, hout₁⟩
  obtain ⟨PR, hPR⟩ : ∃ v, y₁.regs (natBank h448 rgRes) = v := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ v, y₁.regs (natBank h448 rgWin) = v := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁⟩ : ∃ v, y₁.regs (natBank h448 rgFrontier) = v := ⟨_, rfl⟩
  have hR : RatFamAt w y₁.mem PR (iqsRegularize MaxMinorFinder.bareiss B D (r + 1) X₁).1 F₁ := by
    rw [← hPR, ← hF₁]; exact hR₁
  have hW : OptWindowAt y₁.mem Q (iqsRegularize MaxMinorFinder.bareiss B D (r + 1) X₁).2 F₁ := by
    rw [← hQ, ← hF₁]; exact hW₁
  have hlo : F ≤ F₁ := by rw [← hF₁]; exact hlo₁
  have hhi : F₁ ≤ F + RG.time p n n D (r + 1) h := by rw [← hF₁]; exact hhi₁
  have hm₁' : ∀ a < F, y₁.mem a = x.mem a := fun a ha => by rw [hmem₁ a ha, hm₁]
  have k₁' : ∀ j : Fin 576, 512 ≤ j.val → j ≠ uOne → j ≠ uR1 → y₁.regs j = x.regs j := fun j hj n₁ n₂ => by
    rw [hout₁ j fun i => natBank_ne _ (by omega) i, k₁ j hj n₁ n₂]
  have y₁one : y₁.regs uOne = 1 := by rw [hout₁ uOne fun i => natBank_ne _ (by decide) i, x₁one]
  have y₁r1 : y₁.regs uR1 = r + 1 := by rw [hout₁ uR1 fun i => natBank_ne _ (by decide) i, x₁r1]
  have hPR' : y₁.regs bgRes = PR := hPR
  have hQ' : y₁.regs bgWin = Q := hQ
  have hF₁' : y₁.regs bgFr = F₁ := hF₁
  have hBF : RatFamAt w y₁.mem PB B F₁ := (hB.mono_mem fun a ha => hm₁' a ha).mono hlo
  have hXF : RatFamAt w y₁.mem PX X₁ F₁ := (hX.mono_mem fun a ha => hm₁' a ha).mono hlo
  have kr : ∀ j : Fin 576, 560 ≤ j.val → y₁.regs j = x.regs j := fun j hj =>
    k₁' j (by omega) (fun e => by rw [e] at hj; exact absurd hj (by decide))
      (fun e => by rw [e] at hj; exact absurd hj (by decide))
  cases hreg : (iqsRegularize MaxMinorFinder.bareiss B D (r + 1) X₁).2 with
  | none =>
    rw [hreg] at hW
    obtain ⟨hQ2, hQ0⟩ := hW
    have hf₂ : Fits w (F₁ + 1) := hfit.of_le (by rw [hTt]; omega)
    have hf₃ : Fits w (F₁ + 1 + 1) := hfit.of_le (by rw [hTt]; omega)
    have y₁d : y₁.regs rfD = D := by rw [kr rfD (by decide), hd]
    have y₁px : y₁.regs rfPx = PX := by rw [kr rfPx (by decide), hpx]
    rw [roundFinish_eq_of_none MaxMinorFinder.bareiss (iqsRoundUpOpt MaxMinorFinder.bareiss) B r X₁ hreg]
    wram_exec [hPR', hQ', hF₁', hQ0, y₁one, y₁d, y₁px]
    refine ⟨⟨by wram_simp; omega, by wram_simp, ?_⟩, by wram_simp; omega, by wram_simp; omega,
      fun a ha => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · wram_simp
      exact (hXF.mono_mem fun a ha => by simp only [Function.update_apply]; split_ifs <;> omega).mono (by omega)
    · wram_simp
      rw [hm₁' a ha]
    · wram_simp; rw [kr rfBeta (by decide), hbeta]
    · wram_simp; rw [kr rfHalf (by decide), hhalf]
    · wram_simp; rw [kr rfPb (by decide), hpb]
    · wram_simp; exact y₁d
    · wram_simp; rw [kr rfR (by decide), hr]
    · wram_simp; exact y₁px
  | some IJ =>
    obtain ⟨I, J⟩ := IJ
    rw [hreg] at hW
    have hQ1 : y₁.mem Q = 1 := hW.2.1
    obtain ⟨hXs', hyp'⟩ := hwin I J hreg
    rw [roundFinish_eq_of_window MaxMinorFinder.bareiss (iqsRoundUpOpt MaxMinorFinder.bareiss) B r X₁ hreg]
    wram_exec [hPR', hQ', hF₁', hQ1, y₁one]
    refine WP.name fun x₂ hx₂ => ?_
    have hm₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
    have k₂ : ∀ j : Fin 576, j ≠ uX1 → j ≠ uWin → j ≠ uF1 → j ≠ uFlag → x₂.regs j = y₁.regs j :=
      fun j n₁ n₂ n₃ n₄ => by subst hx₂; wram_simp
    wram_call (some_exec RG hw x₂ (p := p) (n := n) (D := D) (r := r) (h := h) (β := β) (b := b) (F₁ := F₁)
      (PB := PB) (PX := PR) (Q := Q) (B := B) (X' := (iqsRegularize MaxMinorFinder.bareiss B D (r + 1) X₁).1)
      (I := I) (J := J)
      (by rw [k₂ rfBeta (by decide) (by decide) (by decide) (by decide), kr rfBeta (by decide), hbeta])
      (by rw [k₂ rfHalf (by decide) (by decide) (by decide) (by decide), kr rfHalf (by decide), hhalf])
      (by rw [k₂ rfPb (by decide) (by decide) (by decide) (by decide), kr rfPb (by decide), hpb])
      (by rw [k₂ rfD (by decide) (by decide) (by decide) (by decide), kr rfD (by decide), hd])
      (by rw [k₂ uOne (by decide) (by decide) (by decide) (by decide), y₁one])
      (by rw [k₂ uR1 (by decide) (by decide) (by decide) (by decide), y₁r1])
      (by subst hx₂; wram_simp [hPR']) (by subst hx₂; wram_simp [hQ']) (by subst hx₂; wram_simp [hF₁'])
      (by rw [hm₂]; exact hBF) (by rw [hm₂]; exact hR) (by rw [hm₂]; exact hW) hBs hXs' hyp'
      (hfit.of_le (by rw [hTt]; omega)))
      with y₂ ⟨hS₂, hlo₂, hhi₂, hmem₂, hk₂⟩
    refine ⟨by rw [hTt]; omega, hS₂, by omega, by rw [hTt]; omega, fun a ha => by rw [hmem₂ a (by omega), hm₂, hm₁' a ha],
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hk₂ rfBeta (by decide) (by decide) (by decide), k₂ rfBeta (by decide) (by decide) (by decide) (by decide),
        kr rfBeta (by decide), hbeta]
    · rw [hk₂ rfHalf (by decide) (by decide) (by decide), k₂ rfHalf (by decide) (by decide) (by decide) (by decide),
        kr rfHalf (by decide), hhalf]
    · rw [hk₂ rfPb (by decide) (by decide) (by decide), k₂ rfPb (by decide) (by decide) (by decide) (by decide),
        kr rfPb (by decide), hpb]
    · rw [hk₂ rfD (by decide) (by decide) (by decide), k₂ rfD (by decide) (by decide) (by decide) (by decide),
        kr rfD (by decide), hd]
    · rw [hk₂ rfR (by decide) (by decide) (by decide), k₂ rfR (by decide) (by decide) (by decide) (by decide),
        kr rfR (by decide), hr]
    · rw [hk₂ rfPx (by decide) (by decide) (by decide), k₂ rfPx (by decide) (by decide) (by decide) (by decide),
        kr rfPx (by decide), hpx]

/-- `RoundFinishW.exec` on renamed registers. -/
theorem exec_rename (RG : RegularizeSpec) {r' w : ℕ} (g : Fin 576 → Fin r') (hg : g.Injective) (hw : 2 ≤ w)
    (x : Data r') {p n D r h β b F PB PX : ℕ} {B : Fin p → Matrix (Fin n) (Fin n) ℚ}
    {X₁ : Fin p → Matrix (Fin D) (Fin D) ℚ}
    (hbeta : x.regs (g rfBeta) = radix w) (hhalf : x.regs (g rfHalf) = w / 2) (hf : x.regs (g rfFrontier) = F)
    (hpb : x.regs (g rfPb) = PB) (hd : x.regs (g rfD) = D) (hr : x.regs (g rfR) = r) (hpx : x.regs (g rfPx) = PX)
    (hB : RatFamAt w x.mem PB B F) (hX : RatFamAt w x.mem PX X₁ F) (hyp : RoundFinishHyp B r X₁ h β b)
    (hfit : Fits w (F + time RG p n D r h β b)) :
    ∃ y, ExecWithin w ((program RG).rename g) x y (time RG p n D r h β b) ∧
      StateAt w y.mem (y.regs (g rfRes))
        (roundFinish MaxMinorFinder.bareiss (iqsRoundUpOpt MaxMinorFinder.bareiss) B r X₁) (y.regs (g rfFrontier)) ∧
      F ≤ y.regs (g rfFrontier) ∧ y.regs (g rfFrontier) ≤ F + time RG p n D r h β b ∧
      (∀ a < F, y.mem a = x.mem a) ∧ y.regs (g rfBeta) = radix w ∧ y.regs (g rfHalf) = w / 2 ∧
      y.regs (g rfPb) = PB ∧ y.regs (g rfD) = D ∧ y.regs (g rfR) = r ∧ y.regs (g rfPx) = PX ∧
      ∀ j, (∀ i, g i ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec RG hw (x.comap g) hbeta hhalf hf hpb hd hr hpx hB hX hyp hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, hframe⟩

end RoundFinishW

end ShortestVectorLIP.WordRAM.IqsW
