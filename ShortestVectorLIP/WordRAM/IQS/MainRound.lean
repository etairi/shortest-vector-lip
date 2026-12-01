import ShortestVectorLIP.WordRAM.IQS.RoundFinish
import ShortestVectorLIP.WordRAM.IQS.CoeffsOf

/-!
# [IQS18] on the word RAM, XIX: one round of the main loop

One round `mainRound MaxMinorFinder.bareiss (iqsRoundUpOpt MaxMinorFinder.bareiss) B d X` of the main loop ([IQS18]
proof of Thm. 1.5, `ShrunkSubspace/IQS/MainLoop.lean`) on the word RAM, for codes `IR` of the rank increment
(`IncRankSpec`), `RG` of the regularity lemma (`RegularizeSpec`) and `SP` of the preimage (`PreSpec`), following
`mainRound_eq_let` (`FormsFInc.lean`): `A₀ = Σᵢ Bᵢ ⊗ Xᵢ` (`BlowupMatW`) and its rank `R` (`FinderW`) once; the rank
increment with `d' = R / d + 1` and the scalars `S = {0, …, (R / d + 1) R + 1}` (`natScalars`); on an increment `A''`,
its coefficients (`CoeffsOfW`, `r = R / d`) and steps 3–5 (`RoundFinishW`). The tags of `IncResAt` and `RoundResAt`
coincide (`0` certificate/done, `1` increment/next, `2` failure/fail). It proves no numbered lemma of the paper.

The sizes enter as one hypothesis `MainRoundHyp B d X β b K h`.

## Cost

With `R ≤ n d` (`bareiss_rk_le`), `d' ≤ n + 1`, `k ≤ (n + 1)(n d) + 2`, `r ≤ n` and `D = d (r + 1) ≤ d (n + 1)`:
`time IR RG SP p n d β b K h = frontTime + CoeffsOfW.time SP p n d n b K + RoundFinishW.time RG p n (d (n + 1)) n h β b
+ 40`, `frontTime` the blow-up matrix, the finder and the rank increment (instructions and cells).
-/

namespace ShortestVectorLIP.WordRAM.IqsW

open Cslib.WordRAM Cslib.WordRAM.Multiword ShortestVectorLIP.WordRAM ShortestVectorLIP.ShrunkSubspace
open SelMatW (famAlloc famTime famAlloc_mono famTime_mono)

/-! ### The round in cases -/

section Cases

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] (F : MaxMinorFinder K) (RU : RoundUpOpt K) {p n : ℕ}
  (B : Fin p → Matrix (Fin n) (Fin n) K) (d : ℕ) (X : Fin p → Matrix (Fin d) (Fin d) K)

omit [CharZero K] in
/-- A round whose rank increment returns the certificate is `done`. -/
theorem mainRound_of_certificate {gens : List (Fin n × Fin d → K)}
    (h : incrementRank F (blowupMatrix B X) (blowup B d) (F.rk (blowupMatrix B X) / d + 1)
      (natScalars ((F.rk (blowupMatrix B X) / d + 1) * F.rk (blowupMatrix B X))) = .certificate gens) :
    mainRound F RU B d X = .done := by
  unfold mainRound
  rw [h]

omit [CharZero K] in
/-- A round whose rank increment fails is `fail`. -/
theorem mainRound_of_failure
    (h : incrementRank F (blowupMatrix B X) (blowup B d) (F.rk (blowupMatrix B X) / d + 1)
      (natScalars ((F.rk (blowupMatrix B X) / d + 1) * F.rk (blowupMatrix B X))) = .failure) :
    mainRound F RU B d X = .fail := by
  unfold mainRound
  rw [h]

omit [CharZero K] in
/-- A round whose rank increment returns `A''` is the state of steps 3–5 on the coefficients of `A''`. -/
theorem mainRound_of_increment
    {A'' : Matrix ((Fin n × Fin d) × Fin (F.rk (blowupMatrix B X) / d + 1))
      ((Fin n × Fin d) × Fin (F.rk (blowupMatrix B X) / d + 1)) K}
    (h : incrementRank F (blowupMatrix B X) (blowup B d) (F.rk (blowupMatrix B X) / d + 1)
      (natScalars ((F.rk (blowupMatrix B X) / d + 1) * F.rk (blowupMatrix B X))) = .increment A'') :
    mainRound F RU B d X =
      .next (roundFinish F RU B (F.rk (blowupMatrix B X) / d) (roundCoeffs F B d (F.rk (blowupMatrix B X) / d) A'')).1
        (roundFinish F RU B (F.rk (blowupMatrix B X) / d) (roundCoeffs F B d (F.rk (blowupMatrix B X) / d) A'')).2 := by
  unfold mainRound
  rw [h]

end Cases

/-- The rank of `Σᵢ Bᵢ ⊗ Xᵢ` is at most `n d`. -/
theorem bareiss_rk_blowup_le {p n d : ℕ} (B : Fin p → Matrix (Fin n) (Fin n) ℚ) (X : Fin p → Matrix (Fin d) (Fin d) ℚ) :
    MaxMinorFinder.bareiss.rk (blowupMatrix B X) ≤ n * d := by
  rw [MaxMinorFinder.rk_eq]
  have := Matrix.rank_le_card_height (blowupMatrix B X)
  simpa [Fintype.card_prod, Fintype.card_fin] using this

/-- **The size hypothesis of a round**: the entries of `B` and `X` have at most `β` bits, those of `A₀ = Σᵢ Bᵢ ⊗ Xᵢ`
height at most `2 ^ b`, the rank increment satisfies its trace bound, and on an increment `A''` the coefficients and
steps 3–5 satisfy theirs. -/
def MainRoundHyp {p n d : ℕ} (B : Fin p → Matrix (Fin n) (Fin n) ℚ) (X : Fin p → Matrix (Fin d) (Fin d) ℚ)
    (β b K h : ℕ) : Prop :=
  (∀ i a a', ratBits (B i a a') ≤ β) ∧ (∀ i j k, ratBits (X i j k) ≤ β) ∧
    (∀ x y, RatHeightLE b (blowupMatrix B X x y)) ∧
    IncRankTraceLE B (blowupMatrix B X) (MaxMinorFinder.bareiss.rk (blowupMatrix B X) / d + 1)
      ((MaxMinorFinder.bareiss.rk (blowupMatrix B X) / d + 1) * MaxMinorFinder.bareiss.rk (blowupMatrix B X) + 2) β ∧
    ∀ A'', incrementRank MaxMinorFinder.bareiss (blowupMatrix B X) (blowup B d)
        (MaxMinorFinder.bareiss.rk (blowupMatrix B X) / d + 1)
        (natScalars ((MaxMinorFinder.bareiss.rk (blowupMatrix B X) / d + 1) *
          MaxMinorFinder.bareiss.rk (blowupMatrix B X))) = .increment A'' →
      CoeffsOfHyp B d (MaxMinorFinder.bareiss.rk (blowupMatrix B X) / d) A'' b K ∧
      RoundFinishHyp B (MaxMinorFinder.bareiss.rk (blowupMatrix B X) / d)
        (roundCoeffs MaxMinorFinder.bareiss B d (MaxMinorFinder.bareiss.rk (blowupMatrix B X) / d) A'') h β b

namespace MainRoundW

/-- Role: the family `B` (`RatFamAt`, `p` matrices `n × n`). -/
abbrev mrPb : Fin 640 := 624
/-- Role: the blow-up size `d`. -/
abbrev mrD : Fin 640 := 625
/-- Role: the coefficients `X` (`RatFamAt`, `p` matrices `d × d`). -/
abbrev mrPx : Fin 640 := 626
/-- Role: the radix. -/
abbrev mrBeta : Fin 640 := 627
/-- Role: `w / 2`. -/
abbrev mrHalf : Fin 640 := 628
/-- Role: the frontier. -/
abbrev mrFrontier : Fin 640 := 629
/-- Role (output): the result `mainRound … B d X` (`RoundResAt`). -/
abbrev mrRes : Fin 640 := 630
/-- `BlowupMatW` bank: the family. -/
abbrev bmPb : Fin 640 := 90
/-- `BlowupMatW` bank: the coefficients. -/
abbrev bmPx : Fin 640 := 91
/-- `BlowupMatW` bank: the radix. -/
abbrev bmBeta : Fin 640 := 92
/-- `BlowupMatW` bank: `w / 2`. -/
abbrev bmHalf : Fin 640 := 93
/-- `BlowupMatW` bank: the frontier. -/
abbrev bmFr : Fin 640 := 94
/-- `BlowupMatW` bank: the matrix. -/
abbrev bmRes : Fin 640 := 95
/-- `FinderW` bank: the matrix. -/
abbrev fwPm : Fin 640 := 111
/-- `FinderW` bank: the radix. -/
abbrev fwBeta : Fin 640 := 112
/-- `FinderW` bank: `w / 2`. -/
abbrev fwHalf : Fin 640 := 113
/-- `FinderW` bank: the frontier. -/
abbrev fwFr : Fin 640 := 114
/-- `FinderW` bank: the rank. -/
abbrev fwRk : Fin 640 := 116
/-- `IncRank` bank: the family. -/
abbrev biPb : Fin 640 := 368
/-- `IncRank` bank: `d`. -/
abbrev biD : Fin 640 := 369
/-- `IncRank` bank: `A₀`. -/
abbrev biPa : Fin 640 := 370
/-- `IncRank` bank: `d'`. -/
abbrev biDp : Fin 640 := 371
/-- `IncRank` bank: `k`. -/
abbrev biK : Fin 640 := 372
/-- `IncRank` bank: the radix. -/
abbrev biBeta : Fin 640 := 373
/-- `IncRank` bank: `w / 2`. -/
abbrev biHalf : Fin 640 := 374
/-- `IncRank` bank: the frontier. -/
abbrev biFr : Fin 640 := 375
/-- `IncRank` bank: the result. -/
abbrev biRes : Fin 640 := 376
/-- `CoeffsOfW` bank: the family. -/
abbrev bcPb : Fin 640 := 240
/-- `CoeffsOfW` bank: `d`. -/
abbrev bcD : Fin 640 := 241
/-- `CoeffsOfW` bank: `r`. -/
abbrev bcR : Fin 640 := 242
/-- `CoeffsOfW` bank: the increment. -/
abbrev bcPa : Fin 640 := 243
/-- `CoeffsOfW` bank: the radix. -/
abbrev bcBeta : Fin 640 := 244
/-- `CoeffsOfW` bank: `w / 2`. -/
abbrev bcHalf : Fin 640 := 245
/-- `CoeffsOfW` bank: the frontier. -/
abbrev bcFr : Fin 640 := 246
/-- `CoeffsOfW` bank: the coefficients. -/
abbrev bcRes : Fin 640 := 247
/-- `RoundFinishW` bank: the family. -/
abbrev bfPb : Fin 640 := 560
/-- `RoundFinishW` bank: `D`. -/
abbrev bfD : Fin 640 := 561
/-- `RoundFinishW` bank: `r`. -/
abbrev bfR : Fin 640 := 562
/-- `RoundFinishW` bank: the coefficients. -/
abbrev bfPx : Fin 640 := 563
/-- `RoundFinishW` bank: the radix. -/
abbrev bfBeta : Fin 640 := 564
/-- `RoundFinishW` bank: `w / 2`. -/
abbrev bfHalf : Fin 640 := 565
/-- `RoundFinishW` bank: the frontier. -/
abbrev bfFr : Fin 640 := 566
/-- `RoundFinishW` bank: the state. -/
abbrev bfRes : Fin 640 := 567
/-- Constant one. -/
abbrev uOne : Fin 640 := 576
/-- Constant two. -/
abbrev uTwo : Fin 640 := 577
/-- `A₀`. -/
abbrev uA : Fin 640 := 578
/-- The frontier after `A₀`. -/
abbrev uF1 : Fin 640 := 579
/-- `R`. -/
abbrev uRk : Fin 640 := 580
/-- `r = R / d`. -/
abbrev uRd : Fin 640 := 581
/-- `d' = R / d + 1`. -/
abbrev uDp : Fin 640 := 582
/-- `k = (R / d + 1) R + 2`. -/
abbrev uK : Fin 640 := 583
/-- The frontier after the finder. -/
abbrev uF2 : Fin 640 := 584
/-- The result of the rank increment. -/
abbrev uInc : Fin 640 := 585
/-- The frontier after the rank increment. -/
abbrev uF3 : Fin 640 := 586
/-- The tag. -/
abbrev uTag : Fin 640 := 587
/-- Scratch. -/
abbrev uS : Fin 640 := 588
/-- The increment. -/
abbrev uPa : Fin 640 := 589
/-- The coefficients of the increment. -/
abbrev uX1 : Fin 640 := 590
/-- The frontier after the coefficients. -/
abbrev uF4 : Fin 640 := 591
/-- `D = d (r + 1)`. -/
abbrev uDD : Fin 640 := 592
/-- The state of steps 3–5. -/
abbrev uSt : Fin 640 := 593
/-- The frontier after steps 3–5. -/
abbrev uF5 : Fin 640 := 594

/-- The bank of `BlowupMatW` and `FinderW`. -/
theorem h120 : 120 ≤ 640 := by norm_num
/-- The bank of `CoeffsOfW`. -/
theorem h256 : 256 ≤ 640 := by norm_num
/-- The bank of `IncRankSpec`. -/
theorem h384 : 384 ≤ 640 := by norm_num
/-- The bank of `RoundFinishW`. -/
theorem h576 : 576 ≤ 640 := by norm_num

/-- **The increment branch**: the coefficients of `A''`, steps 3–5 and the result `next`. -/
def incCode (RG : RegularizeSpec) (SP : PreSpec) : Code .standard 640 := ram[
  uS ← uInc + uOne; uPa ← *uS;
  bcPb ← mrPb; bcD ← mrD; bcR ← uRd; bcPa ← uPa; bcBeta ← mrBeta; bcHalf ← mrHalf; bcFr ← uF3;
  ⟪(CoeffsOfW.program SP).rename (natBank h256)⟫;
  uX1 ← bcRes; uF4 ← bcFr; uDD ← mrD * uDp;
  bfPb ← mrPb; bfD ← uDD; bfR ← uRd; bfPx ← uX1; bfBeta ← mrBeta; bfHalf ← mrHalf; bfFr ← uF4;
  ⟪(RoundFinishW.program RG).rename (natBank h576)⟫;
  uSt ← bfRes; uF5 ← bfFr;
  *uF5 ← uOne; uS ← uF5 + uOne; *uS ← uSt; uS ← uS + uOne; mrRes ← uF5; mrFrontier ← uS ]

/-- **One round of the main loop on the word RAM.** -/
def program (IR : IncRankSpec) (RG : RegularizeSpec) (SP : PreSpec) : Code .standard 640 := ram[
  uOne ← #1; uTwo ← #2;
  bmPb ← mrPb; bmPx ← mrPx; bmBeta ← mrBeta; bmHalf ← mrHalf; bmFr ← mrFrontier;
  ⟪BlowupMatW.program.rename (natBank h120)⟫;
  uA ← bmRes; uF1 ← bmFr;
  fwPm ← uA; fwBeta ← mrBeta; fwHalf ← mrHalf; fwFr ← uF1;
  ⟪FinderW.program.rename (natBank h120)⟫;
  uRk ← fwRk; uF2 ← fwFr; uRd ← uRk / mrD; uDp ← uRd + uOne; uK ← uDp * uRk; uK ← uK + uTwo;
  biPb ← mrPb; biD ← mrD; biPa ← uA; biDp ← uDp; biK ← uK; biBeta ← mrBeta; biHalf ← mrHalf; biFr ← uF2;
  ⟪IR.program.rename (natBank h384)⟫;
  uInc ← biRes; uF3 ← biFr; uTag ← *uInc;
  if uTag = uOne then [ ⟪incCode RG SP⟫ ]
  else [ *uF3 ← uTag; uS ← uF3 + uOne; uS ← uS + uOne; mrRes ← uF3; mrFrontier ← uS ] ]

/-- The instruction bound of the blow-up matrix, the finder and the rank increment (also the cell bound). -/
def frontTime (IR : IncRankSpec) (p n d β b : ℕ) : ℕ :=
  BlowupMatW.time p n n d β β + BlowupMatW.alloc p n n d β β + FinderW.time (n * d) (n * d) b +
    FinderW.alloc (n * d) (n * d) b + IR.time p n n d (n + 1) ((n + 1) * (n * d) + 2) β + (n + 1) * (n * d) + n + 60

/-- The instruction bound of the increment branch (also the cell bound). -/
def incTime (RG : RegularizeSpec) (SP : PreSpec) (p n d β b K h : ℕ) : ℕ :=
  CoeffsOfW.time SP p n d n b K + RoundFinishW.time RG p n (d * (n + 1)) n h β b + d * (n + 1) + 40

/-- **The instruction bound of `MainRoundW`** (also the cell bound). -/
def time (IR : IncRankSpec) (RG : RegularizeSpec) (SP : PreSpec) (p n d β b K h : ℕ) : ℕ :=
  frontTime IR p n d β b + incTime RG SP p n d β b K h + 20

/-- **`time` is monotone** in all its arguments. -/
theorem time_mono (IR : IncRankSpec) (RG : RegularizeSpec) (SP : PreSpec) {p n d β b K h p' n' d' β' b' K' h' : ℕ}
    (hp : p ≤ p') (hn : n ≤ n') (hd : d ≤ d') (hβ : β ≤ β') (hb : b ≤ b') (hK : K ≤ K') (hh : h ≤ h') :
    time IR RG SP p n d β b K h ≤ time IR RG SP p' n' d' β' b' K' h' := by
  have hnd : n * d ≤ n' * d' := Nat.mul_le_mul hn hd
  have hdn : d * (n + 1) ≤ d' * (n' + 1) := Nat.mul_le_mul hd (by omega)
  unfold time frontTime incTime
  have h1 := BlowupMatW.time_mono hp hn hn hd hβ hβ
  have h2 := BlowupMatW.alloc_mono hp hn hn hd hβ hβ
  have h3 := FinderW.time_mono hnd hnd hb
  have h4 := FinderW.alloc_mono hnd hnd hb
  have h5 := IR.time_mono hp hn hn hd (show n + 1 ≤ n' + 1 by omega)
    (show (n + 1) * (n * d) + 2 ≤ (n' + 1) * (n' * d') + 2 by
      have := Nat.mul_le_mul (show n + 1 ≤ n' + 1 by omega) hnd; omega) hβ
  have h6 := CoeffsOfW.time_mono SP hp hn hd hn hb hK
  have h8 := Nat.mul_le_mul (show n + 1 ≤ n' + 1 by omega) hnd
  have h7 := RoundFinishW.time_mono RG hp hn hdn hn hh hβ hb
  omega

/-! ### The increment branch -/

set_option maxHeartbeats 32000000 in
/-- **The increment branch.** From the result record `Q` of the rank increment (`IncResAt` of `increment A''`, below
`F₃`), the family `B` and `R / d` in `uRd`, the program writes `next st.1 st.2` (`RoundResAt`) for the state `st` of
steps 3–5 on the coefficients of `A''`, within `incTime RG SP p n d β b K h` instructions and cells. -/
theorem inc_exec (RG : RegularizeSpec) (SP : PreSpec) {w : ℕ} (hw : 2 ≤ w) (x : Data 640)
    {p n d r β b K h F₃ PB Q : ℕ} {B : Fin p → Matrix (Fin n) (Fin n) ℚ}
    {A'' : Matrix ((Fin n × Fin d) × Fin (r + 1)) ((Fin n × Fin d) × Fin (r + 1)) ℚ} (hrn : r ≤ n)
    (hbeta : x.regs mrBeta = radix w) (hhalf : x.regs mrHalf = w / 2) (hpb : x.regs mrPb = PB) (hd : x.regs mrD = d)
    (hone : x.regs uOne = 1) (hrd : x.regs uRd = r) (hdp : x.regs uDp = r + 1) (hinc : x.regs uInc = Q)
    (hf3 : x.regs uF3 = F₃) (hB : RatFamAt w x.mem PB B F₃) (hQ1 : Q + 1 < F₃)
    (hA : FMatAt w x.mem (x.mem (Q + 1)) A'' F₃) (hyp₁ : CoeffsOfHyp B d r A'' b K)
    (hyp₂ : RoundFinishHyp B r (roundCoeffs MaxMinorFinder.bareiss B d r A'') h β b)
    (hfit : Fits w (F₃ + incTime RG SP p n d β b K h)) :
    ∃ y, ExecWithin w (incCode RG SP) x y (incTime RG SP p n d β b K h) ∧
      RoundResAt w y.mem (y.regs mrRes)
        (.next (roundFinish MaxMinorFinder.bareiss (iqsRoundUpOpt MaxMinorFinder.bareiss) B r
            (roundCoeffs MaxMinorFinder.bareiss B d r A'')).1
          (roundFinish MaxMinorFinder.bareiss (iqsRoundUpOpt MaxMinorFinder.bareiss) B r
            (roundCoeffs MaxMinorFinder.bareiss B d r A'')).2) (y.regs mrFrontier) ∧
      F₃ ≤ y.regs mrFrontier ∧ y.regs mrFrontier ≤ F₃ + incTime RG SP p n d β b K h ∧
      (∀ a < F₃, y.mem a = x.mem a) ∧ ∀ j : Fin 640, 624 ≤ j.val → j ≠ mrRes → j ≠ mrFrontier → y.regs j = x.regs j := by
  obtain ⟨PA, hPA⟩ : ∃ v, x.mem (Q + 1) = v := ⟨_, rfl⟩
  rw [hPA] at hA
  have hIT : incTime RG SP p n d β b K h =
      CoeffsOfW.time SP p n d n b K + RoundFinishW.time RG p n (d * (n + 1)) n h β b + d * (n + 1) + 40 := rfl
  have hCT : CoeffsOfW.time SP p n d r b K ≤ CoeffsOfW.time SP p n d n b K :=
    CoeffsOfW.time_mono SP le_rfl le_rfl le_rfl hrn le_rfl le_rfl
  have hDle : d * (r + 1) ≤ d * (n + 1) := Nat.mul_le_mul_left _ (by omega)
  have hRT : RoundFinishW.time RG p n (d * (r + 1)) r h β b ≤ RoundFinishW.time RG p n (d * (n + 1)) n h β b :=
    RoundFinishW.time_mono RG le_rfl le_rfl hDle hrn le_rfl le_rfl le_rfl
  have hf₁ : Fits w (Q + 1) := hfit.of_le (by omega)
  unfold incCode
  wram_exec [hinc, hone, hPA, hpb, hd, hrd, hbeta, hhalf, hf3]
  refine WP.name fun x₁ hx₁ => ?_
  have hm₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have k₁ : ∀ j : Fin 640, 576 ≤ j.val → j ≠ uS → j ≠ uPa → x₁.regs j = x.regs j := fun j hj n₁ n₂ => by
    have n₃ : j ≠ bcPb := fun e => by rw [e] at hj; exact absurd hj (by decide)
    have n₄ : j ≠ bcD := fun e => by rw [e] at hj; exact absurd hj (by decide)
    have n₅ : j ≠ bcR := fun e => by rw [e] at hj; exact absurd hj (by decide)
    have n₆ : j ≠ bcPa := fun e => by rw [e] at hj; exact absurd hj (by decide)
    have n₇ : j ≠ bcBeta := fun e => by rw [e] at hj; exact absurd hj (by decide)
    have n₈ : j ≠ bcHalf := fun e => by rw [e] at hj; exact absurd hj (by decide)
    have n₉ : j ≠ bcFr := fun e => by rw [e] at hj; exact absurd hj (by decide)
    subst hx₁; wram_simp
  have hB₁ : RatFamAt w x₁.mem PB B F₃ := by rw [hm₁]; exact hB
  have hA₁ : FMatAt w x₁.mem PA A'' F₃ := by rw [hm₁]; exact hA
  wram_call (CoeffsOfW.exec_rename SP (natBank h256) (natBank_injective _) hw x₁ (p := p) (n := n) (d := d) (r := r)
    (b := b) (K := K) (F := F₃) (PB := PB) (PA := PA) (B := B) (A'' := A'')
    (by subst hx₁; wram_simp [hbeta]) (by subst hx₁; wram_simp [hhalf]) (by subst hx₁; wram_simp [hf3])
    (by subst hx₁; wram_simp [hpb]) (by subst hx₁; wram_simp [hd]) (by subst hx₁; wram_simp [hrd])
    (by subst hx₁; wram_simp [hinc, hone, hPA]) hB₁ hA₁ hyp₁ (hfit.of_le (by omega)))
    with y₁ ⟨hX₁, hlo₁, hhi₁, hmem₁, -, -, -, -, -, -, hout₁⟩
  obtain ⟨PX, hPX⟩ : ∃ v, y₁.regs (natBank h256 CoeffsOfW.coRes) = v := ⟨_, rfl⟩
  obtain ⟨F₄, hF₄⟩ : ∃ v, y₁.regs (natBank h256 CoeffsOfW.coFrontier) = v := ⟨_, rfl⟩
  have hX : RatFamAt w y₁.mem PX (roundCoeffs MaxMinorFinder.bareiss B d r A'') F₄ := by rw [← hPX, ← hF₄]; exact hX₁
  have hlo₁' : F₃ ≤ F₄ := by rw [← hF₄]; exact hlo₁
  have hhi₁' : F₄ ≤ F₃ + CoeffsOfW.time SP p n d r b K := by rw [← hF₄]; exact hhi₁
  have hm₁' : ∀ a < F₃, y₁.mem a = x.mem a := fun a ha => by rw [hmem₁ a ha, hm₁]
  have k₁' : ∀ j : Fin 640, 576 ≤ j.val → j ≠ uS → j ≠ uPa → y₁.regs j = x.regs j := fun j hj n₁ n₂ => by
    rw [hout₁ j fun i => natBank_ne _ (by omega) i, k₁ j hj n₁ n₂]
  have hPX' : y₁.regs bcRes = PX := hPX
  have hF₄' : y₁.regs bcFr = F₄ := hF₄
  have y₁d : y₁.regs mrD = d := by rw [k₁' mrD (by decide) (by decide) (by decide), hd]
  have y₁dp : y₁.regs uDp = r + 1 := by rw [k₁' uDp (by decide) (by decide) (by decide), hdp]
  have y₁pb : y₁.regs mrPb = PB := by rw [k₁' mrPb (by decide) (by decide) (by decide), hpb]
  have y₁rd : y₁.regs uRd = r := by rw [k₁' uRd (by decide) (by decide) (by decide), hrd]
  have y₁β : y₁.regs mrBeta = radix w := by rw [k₁' mrBeta (by decide) (by decide) (by decide), hbeta]
  have y₁h : y₁.regs mrHalf = w / 2 := by rw [k₁' mrHalf (by decide) (by decide) (by decide), hhalf]
  have hf₂ : Fits w (d * (r + 1)) := hfit.of_le (by omega)
  wram_exec [hPX', hF₄', y₁d, y₁dp, y₁pb, y₁rd, y₁β, y₁h]
  refine WP.name fun x₂ hx₂ => ?_
  have hm₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
  have k₂ : ∀ j : Fin 640, 576 ≤ j.val → j ≠ uX1 → j ≠ uF4 → j ≠ uDD → x₂.regs j = y₁.regs j :=
    fun j hj n₁ n₂ n₃ => by
      have n₄ : j ≠ bfPb := fun e => by rw [e] at hj; exact absurd hj (by decide)
      have n₅ : j ≠ bfD := fun e => by rw [e] at hj; exact absurd hj (by decide)
      have n₆ : j ≠ bfR := fun e => by rw [e] at hj; exact absurd hj (by decide)
      have n₇ : j ≠ bfPx := fun e => by rw [e] at hj; exact absurd hj (by decide)
      have n₈ : j ≠ bfBeta := fun e => by rw [e] at hj; exact absurd hj (by decide)
      have n₉ : j ≠ bfHalf := fun e => by rw [e] at hj; exact absurd hj (by decide)
      have n₁₀ : j ≠ bfFr := fun e => by rw [e] at hj; exact absurd hj (by decide)
      subst hx₂; wram_simp
  have hB₂ : RatFamAt w x₂.mem PB B F₄ := by
    rw [hm₂]; exact (hB.mono_mem fun a ha => hm₁' a ha).mono hlo₁'
  have hX₂ : RatFamAt w x₂.mem PX (roundCoeffs MaxMinorFinder.bareiss B d r A'') F₄ := by rw [hm₂]; exact hX
  wram_call (RoundFinishW.exec_rename RG (natBank h576) (natBank_injective _) hw x₂ (p := p) (n := n)
    (D := d * (r + 1)) (r := r) (h := h) (β := β) (b := b) (F := F₄) (PB := PB) (PX := PX) (B := B)
    (X₁ := roundCoeffs MaxMinorFinder.bareiss B d r A'')
    (by subst hx₂; wram_simp [y₁β]) (by subst hx₂; wram_simp [y₁h]) (by subst hx₂; wram_simp [hF₄'])
    (by subst hx₂; wram_simp [y₁pb]) (by subst hx₂; wram_simp [y₁d, y₁dp]) (by subst hx₂; wram_simp [y₁rd])
    (by subst hx₂; wram_simp [hPX']) hB₂ hX₂ hyp₂ (hfit.of_le (by omega)))
    with y₂ ⟨hS₂, hlo₂, hhi₂, hmem₂, -, -, -, -, -, -, hout₂⟩
  obtain ⟨PS, hPS⟩ : ∃ v, y₂.regs (natBank h576 RoundFinishW.rfRes) = v := ⟨_, rfl⟩
  obtain ⟨F₅, hF₅⟩ : ∃ v, y₂.regs (natBank h576 RoundFinishW.rfFrontier) = v := ⟨_, rfl⟩
  have hS : StateAt w y₂.mem PS (roundFinish MaxMinorFinder.bareiss (iqsRoundUpOpt MaxMinorFinder.bareiss) B r
      (roundCoeffs MaxMinorFinder.bareiss B d r A'')) F₅ := by rw [← hPS, ← hF₅]; exact hS₂
  have hlo₂' : F₄ ≤ F₅ := by rw [← hF₅]; exact hlo₂
  have hhi₂' : F₅ ≤ F₄ + RoundFinishW.time RG p n (d * (r + 1)) r h β b := by rw [← hF₅]; exact hhi₂
  have k₂' : ∀ j : Fin 640, 576 ≤ j.val → j ≠ uX1 → j ≠ uF4 → j ≠ uDD → y₂.regs j = y₁.regs j :=
    fun j hj n₁ n₂ n₃ => by rw [hout₂ j fun i => natBank_ne _ (by omega) i, k₂ j hj n₁ n₂ n₃]
  have hPS' : y₂.regs bfRes = PS := hPS
  have hF₅' : y₂.regs bfFr = F₅ := hF₅
  have y₂one : y₂.regs uOne = 1 := by
    rw [k₂' uOne (by decide) (by decide) (by decide) (by decide), k₁' uOne (by decide) (by decide) (by decide), hone]
  have hf₃ : Fits w (F₅ + 1) := hfit.of_le (by omega)
  have hf₄ : Fits w (F₅ + 1 + 1) := hfit.of_le (by omega)
  have hmem : ∀ a < F₃, y₂.mem a = x.mem a := fun a ha => by
    rw [hmem₂ a (by omega), hm₂, hm₁' a ha]
  wram_exec [hPS', hF₅', y₂one]
  refine ⟨⟨by wram_simp; omega, by wram_simp, ?_⟩, by wram_simp; omega, by wram_simp; omega,
    fun a ha => by wram_simp; exact hmem a ha, fun j hj n₁ n₂ => ?_⟩
  · wram_simp
    exact (hS.mono_mem fun a ha => by simp only [Function.update_apply]; split_ifs <;> omega).mono (by omega)
  · have hj₁ : j ≠ uS := fun e => by rw [e] at hj; exact absurd hj (by decide)
    have hj₂ : j ≠ uSt := fun e => by rw [e] at hj; exact absurd hj (by decide)
    have hj₃ : j ≠ uF5 := fun e => by rw [e] at hj; exact absurd hj (by decide)
    wram_simp
    rw [k₂' j (by omega) (fun e => by rw [e] at hj; exact absurd hj (by decide))
        (fun e => by rw [e] at hj; exact absurd hj (by decide)) (fun e => by rw [e] at hj; exact absurd hj (by decide)),
      k₁' j (by omega) hj₁ (fun e => by rw [e] at hj; exact absurd hj (by decide))]

/-! ### The program -/

set_option maxHeartbeats 32000000 in
/-- **One round of the main loop on the word RAM** (`mainRound_eq_let`). For the family `B` (`p` rational `n × n`
matrices) and the coefficients `X` (`p` matrices `d × d`) below the frontier `F`, `d` in `mrD`, and the size hypothesis
`MainRoundHyp B X β b K h`, the program writes
`mainRound MaxMinorFinder.bareiss (iqsRoundUpOpt MaxMinorFinder.bareiss) B d X` (`RoundResAt`) within
`time IR RG SP p n d β b K h` instructions and cells; memory below `F` and the input registers are unchanged. -/
theorem exec (IR : IncRankSpec) (RG : RegularizeSpec) (SP : PreSpec) {w : ℕ} (hw : 2 ≤ w) (x : Data 640)
    {p n d β b K h F PB PX : ℕ} {B : Fin p → Matrix (Fin n) (Fin n) ℚ} {X : Fin p → Matrix (Fin d) (Fin d) ℚ}
    (hbeta : x.regs mrBeta = radix w) (hhalf : x.regs mrHalf = w / 2) (hf : x.regs mrFrontier = F)
    (hpb : x.regs mrPb = PB) (hd : x.regs mrD = d) (hpx : x.regs mrPx = PX)
    (hB : RatFamAt w x.mem PB B F) (hX : RatFamAt w x.mem PX X F) (hyp : MainRoundHyp B X β b K h)
    (hfit : Fits w (F + time IR RG SP p n d β b K h)) :
    ∃ y, ExecWithin w (program IR RG SP) x y (time IR RG SP p n d β b K h) ∧
      RoundResAt w y.mem (y.regs mrRes)
        (mainRound MaxMinorFinder.bareiss (iqsRoundUpOpt MaxMinorFinder.bareiss) B d X) (y.regs mrFrontier) ∧
      F ≤ y.regs mrFrontier ∧ y.regs mrFrontier ≤ F + time IR RG SP p n d β b K h ∧ (∀ a < F, y.mem a = x.mem a) ∧
      y.regs mrBeta = radix w ∧ y.regs mrHalf = w / 2 ∧ y.regs mrPb = PB ∧ y.regs mrD = d ∧ y.regs mrPx = PX := by
  obtain ⟨hBb, hXb, hA₀b, htr, hinc⟩ := hyp
  have h1 : Fits w 1 := fits_one (by omega)
  have h2 : Fits w 2 := (fits_self w).of_le hw
  have hTt : time IR RG SP p n d β b K h = frontTime IR p n d β b + incTime RG SP p n d β b K h + 20 := rfl
  have hFT : frontTime IR p n d β b = BlowupMatW.time p n n d β β + BlowupMatW.alloc p n n d β β +
      FinderW.time (n * d) (n * d) b + FinderW.alloc (n * d) (n * d) b +
      IR.time p n n d (n + 1) ((n + 1) * (n * d) + 2) β + (n + 1) * (n * d) + n + 60 := rfl
  unfold program
  wram_exec [hpb, hpx, hbeta, hhalf, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have hm₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have k₁ : ∀ j : Fin 640, 576 ≤ j.val → j ≠ uOne → j ≠ uTwo → x₁.regs j = x.regs j := fun j hj n₁ n₂ => by
    have n₃ : j ≠ bmPb := fun e => by rw [e] at hj; exact absurd hj (by decide)
    have n₄ : j ≠ bmPx := fun e => by rw [e] at hj; exact absurd hj (by decide)
    have n₅ : j ≠ bmBeta := fun e => by rw [e] at hj; exact absurd hj (by decide)
    have n₆ : j ≠ bmHalf := fun e => by rw [e] at hj; exact absurd hj (by decide)
    have n₇ : j ≠ bmFr := fun e => by rw [e] at hj; exact absurd hj (by decide)
    subst hx₁; wram_simp
  have x₁one : x₁.regs uOne = 1 := by subst hx₁; wram_simp
  have x₁two : x₁.regs uTwo = 2 := by subst hx₁; wram_simp
  have hB₁ : RatFamAt w x₁.mem PB B F := by rw [hm₁]; exact hB
  have hX₁ : RatFamAt w x₁.mem PX X F := by rw [hm₁]; exact hX
  wram_call (BlowupMatW.exec_rename (natBank h120) (natBank_injective _) hw x₁ (B := B) (X := X) (f := F) (β := β)
    (ℓ := β) (by subst hx₁; wram_simp [hbeta]) (by subst hx₁; wram_simp [hhalf]) (by subst hx₁; wram_simp [hf])
    (by
      have e : x₁.regs (natBank h120 BlowupMatW.pB) = PB := by subst hx₁; wram_simp [hpb]
      rw [e]; exact hB₁)
    (by
      have e : x₁.regs (natBank h120 BlowupMatW.pX) = PX := by subst hx₁; wram_simp [hpx]
      rw [e]; exact hX₁)
    hBb (fun i a a' => (iqs_ratDigits_le_ratBits hw _).trans (hBb i a a')) hXb
    (fun i a a' => (iqs_ratDigits_le_ratBits hw _).trans (hXb i a a')) (hfit.of_le (by omega)))
    with y₁ ⟨hA₁, -, hlo₁, hhi₁, hmem₁, -, -, -, -, hout₁⟩
  obtain ⟨PA, hPA⟩ : ∃ v, y₁.regs (natBank h120 BlowupMatW.res) = v := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁⟩ : ∃ v, y₁.regs (natBank h120 BlowupMatW.frontier) = v := ⟨_, rfl⟩
  have hA : FMatAt w y₁.mem PA (blowupMatrix B X) F₁ := by rw [← hPA, ← hF₁]; exact hA₁
  have hlo₁' : F ≤ F₁ := by rw [← hF₁]; exact hlo₁
  have hhi₁' : F₁ ≤ F + BlowupMatW.alloc p n n d β β := by rw [← hF₁]; exact hhi₁
  have hm₁' : ∀ a < F, y₁.mem a = x.mem a := fun a ha => by rw [hmem₁ a ha, hm₁]
  have k₁' : ∀ j : Fin 640, 576 ≤ j.val → j ≠ uOne → j ≠ uTwo → y₁.regs j = x.regs j := fun j hj n₁ n₂ => by
    rw [hout₁ j fun i => natBank_ne _ (by omega) i, k₁ j hj n₁ n₂]
  have hPA' : y₁.regs bmRes = PA := hPA
  have hF₁' : y₁.regs bmFr = F₁ := hF₁
  have y₁β : y₁.regs mrBeta = radix w := by rw [k₁' mrBeta (by decide) (by decide) (by decide), hbeta]
  have y₁h : y₁.regs mrHalf = w / 2 := by rw [k₁' mrHalf (by decide) (by decide) (by decide), hhalf]
  wram_exec [hPA', hF₁', y₁β, y₁h]
  refine WP.name fun x₂ hx₂ => ?_
  have hm₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
  have k₂ : ∀ j : Fin 640, 576 ≤ j.val → j ≠ uA → j ≠ uF1 → x₂.regs j = y₁.regs j := fun j hj n₁ n₂ => by
    have n₃ : j ≠ fwPm := fun e => by rw [e] at hj; exact absurd hj (by decide)
    have n₄ : j ≠ fwBeta := fun e => by rw [e] at hj; exact absurd hj (by decide)
    have n₅ : j ≠ fwHalf := fun e => by rw [e] at hj; exact absurd hj (by decide)
    have n₆ : j ≠ fwFr := fun e => by rw [e] at hj; exact absurd hj (by decide)
    subst hx₂; wram_simp
  have x₂A : x₂.regs uA = PA := by subst hx₂; wram_simp [hPA']
  have hcard : FinEnum.card (Fin n × Fin d) = n * d := finEnum_card_fin_prod n d
  have hFiT : FinderW.time (FinEnum.card (Fin n × Fin d)) (FinEnum.card (Fin n × Fin d)) b =
      FinderW.time (n * d) (n * d) b := by rw [hcard]
  wram_call (FinderW.exec_rename (natBank h120) (natBank_injective _) hw x₂ (M := blowupMatrix B X) (b := b) (f := F₁)
    (by subst hx₂; wram_simp [y₁β]) (by subst hx₂; wram_simp [y₁h]) (by subst hx₂; wram_simp [hF₁'])
    (by
      have e : x₂.regs (natBank h120 FinderW.pm) = PA := by subst hx₂; wram_simp [hPA']
      rw [e, hm₂]; exact hA)
    hA₀b (by rw [hcard]; exact hfit.of_le (by omega)))
    with y₂ ⟨-, hrk₂, hlo₂, hhi₂, hmem₂, -, -, -, hout₂⟩
  obtain ⟨F₂, hF₂⟩ : ∃ v, y₂.regs (natBank h120 FinderW.frontier) = v := ⟨_, rfl⟩
  have hlo₂' : F₁ ≤ F₂ := by rw [← hF₂]; exact hlo₂
  have hhi₂' : F₂ ≤ F₁ + FinderW.alloc (n * d) (n * d) b := by rw [← hF₂, ← hcard]; exact hhi₂
  set R := MaxMinorFinder.bareiss.rk (blowupMatrix B X) with hR
  have hrk : y₂.regs fwRk = R := by rw [FinderW.rk_eq] at hrk₂; exact hrk₂
  have hF₂' : y₂.regs fwFr = F₂ := hF₂
  have hm₂' : ∀ a < F₁, y₂.mem a = y₁.mem a := fun a ha => by rw [hmem₂ a ha, hm₂]
  have k₂' : ∀ j : Fin 640, 576 ≤ j.val → j ≠ uA → j ≠ uF1 → y₂.regs j = y₁.regs j := fun j hj n₁ n₂ => by
    rw [hout₂ j fun i => natBank_ne _ (by omega) i, k₂ j hj n₁ n₂]
  have hRnd : R ≤ n * d := bareiss_rk_blowup_le B X
  have hRd : R / d ≤ n := Nat.div_le_of_le_mul (by rw [Nat.mul_comm]; exact hRnd)
  have hkle : (R / d + 1) * R + 2 ≤ (n + 1) * (n * d) + 2 := by
    have := Nat.mul_le_mul (show R / d + 1 ≤ n + 1 by omega) hRnd; omega
  have y₂one : y₂.regs uOne = 1 := by
    rw [k₂' uOne (by decide) (by decide) (by decide), hout₁ uOne fun i => natBank_ne _ (by decide) i, x₁one]
  have y₂two : y₂.regs uTwo = 2 := by
    rw [k₂' uTwo (by decide) (by decide) (by decide), hout₁ uTwo fun i => natBank_ne _ (by decide) i, x₁two]
  have y₂d : y₂.regs mrD = d := by
    rw [k₂' mrD (by decide) (by decide) (by decide), k₁' mrD (by decide) (by decide) (by decide), hd]
  have y₂pb : y₂.regs mrPb = PB := by
    rw [k₂' mrPb (by decide) (by decide) (by decide), k₁' mrPb (by decide) (by decide) (by decide), hpb]
  have y₂A : y₂.regs uA = PA := by rw [hout₂ uA fun i => natBank_ne _ (by decide) i, x₂A]
  have y₂β : y₂.regs mrBeta = radix w := by rw [k₂' mrBeta (by decide) (by decide) (by decide), y₁β]
  have y₂h : y₂.regs mrHalf = w / 2 := by rw [k₂' mrHalf (by decide) (by decide) (by decide), y₁h]
  have hf₃ : Fits w (R / d + 1) := hfit.of_le (by omega)
  have hf₄ : Fits w ((R / d + 1) * R) := hfit.of_le (by omega)
  have hf₅ : Fits w ((R / d + 1) * R + 2) := hfit.of_le (by omega)
  have hf₆ : Fits w (R / d) := hfit.of_le (by omega)
  wram_exec [hrk, hF₂', y₂d, y₂one, y₂two, y₂pb, y₂A, y₂β, y₂h]
  refine WP.name fun x₃ hx₃ => ?_
  have hm₃ : x₃.mem = y₂.mem := by subst hx₃; rfl
  have k₃ : ∀ j : Fin 640, 576 ≤ j.val → j ≠ uRk → j ≠ uF2 → j ≠ uRd → j ≠ uDp → j ≠ uK → x₃.regs j = y₂.regs j :=
    fun j hj n₁ n₂ n₃ n₄ n₅ => by
      have n₆ : j ≠ biPb := fun e => by rw [e] at hj; exact absurd hj (by decide)
      have n₇ : j ≠ biD := fun e => by rw [e] at hj; exact absurd hj (by decide)
      have n₈ : j ≠ biPa := fun e => by rw [e] at hj; exact absurd hj (by decide)
      have n₉ : j ≠ biDp := fun e => by rw [e] at hj; exact absurd hj (by decide)
      have n₁₀ : j ≠ biK := fun e => by rw [e] at hj; exact absurd hj (by decide)
      have n₁₁ : j ≠ biBeta := fun e => by rw [e] at hj; exact absurd hj (by decide)
      have n₁₂ : j ≠ biHalf := fun e => by rw [e] at hj; exact absurd hj (by decide)
      have n₁₃ : j ≠ biFr := fun e => by rw [e] at hj; exact absurd hj (by decide)
      subst hx₃; wram_simp
  have x₃rd : x₃.regs uRd = R / d := by subst hx₃; wram_simp [hrk, y₂d]
  have x₃dp : x₃.regs uDp = R / d + 1 := by subst hx₃; wram_simp [hrk, y₂d, y₂one]
  have hB₃ : RatFamAt w x₃.mem PB B F₂ := by
    rw [hm₃]; exact (hB.mono_mem fun a ha => by rw [hm₂' a (by omega), hm₁' a ha]).mono (by omega)
  have hA₃ : FMatAt w x₃.mem PA (blowupMatrix B X) F₂ := by
    rw [hm₃]; exact (hA.mono_mem fun a ha => hm₂' a ha).mono hlo₂'
  have hIRT : IR.time p n n d (R / d + 1) ((R / d + 1) * R + 2) β ≤ IR.time p n n d (n + 1) ((n + 1) * (n * d) + 2) β :=
    IR.time_mono le_rfl le_rfl le_rfl le_rfl (by omega) hkle le_rfl
  wram_call (IR.exec_rename (natBank h384) (natBank_injective _) hw x₃ (p := p) (m := n) (n := n) (d := d)
    (d' := R / d + 1) (k := (R / d + 1) * R + 2) (β := β) (F := F₂) (PB := PB) (PA := PA) (B := B)
    (A₀ := blowupMatrix B X)
    (by subst hx₃; wram_simp [y₂β]) (by subst hx₃; wram_simp [y₂h]) (by subst hx₃; wram_simp [hF₂'])
    (by subst hx₃; wram_simp [y₂pb]) (by subst hx₃; wram_simp [y₂d]) (by subst hx₃; wram_simp [y₂A])
    (by subst hx₃; wram_simp [hrk, y₂d, y₂one]) (by subst hx₃; wram_simp [hrk, y₂d, y₂one, y₂two])
    hB₃ hA₃ htr (hfit.of_le (by omega)))
    with y₃ ⟨hI₃, hlo₃, hhi₃, hmem₃, -, -, -, -, -, -, -, hout₃⟩
  obtain ⟨Q, hQ⟩ : ∃ v, y₃.regs (natBank h384 irRes) = v := ⟨_, rfl⟩
  obtain ⟨F₃, hF₃⟩ : ∃ v, y₃.regs (natBank h384 irFrontier) = v := ⟨_, rfl⟩
  have hI : IncResAt w y₃.mem Q (incrementRank MaxMinorFinder.bareiss (blowupMatrix B X) (blowup B d) (R / d + 1)
      (natScalars ((R / d + 1) * R))) F₃ := by rw [← hQ, ← hF₃]; exact hI₃
  have hlo₃' : F₂ ≤ F₃ := by rw [← hF₃]; exact hlo₃
  have hhi₃' : F₃ ≤ F₂ + IR.time p n n d (R / d + 1) ((R / d + 1) * R + 2) β := by rw [← hF₃]; exact hhi₃
  have hm₃' : ∀ a < F₂, y₃.mem a = y₂.mem a := fun a ha => by rw [hmem₃ a ha, hm₃]
  have k₃' : ∀ j : Fin 640, 576 ≤ j.val → j ≠ uRk → j ≠ uF2 → j ≠ uRd → j ≠ uDp → j ≠ uK → y₃.regs j = y₂.regs j :=
    fun j hj n₁ n₂ n₃ n₄ n₅ => by rw [hout₃ j fun i => natBank_ne _ (by omega) i, k₃ j hj n₁ n₂ n₃ n₄ n₅]
  have hQ' : y₃.regs biRes = Q := hQ
  have hF₃' : y₃.regs biFr = F₃ := hF₃
  have y₃one : y₃.regs uOne = 1 := by
    rw [k₃' uOne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), y₂one]
  have kr : ∀ j : Fin 640, 624 ≤ j.val → y₃.regs j = x.regs j := fun j hj => by
    rw [k₃' j (by omega) (fun e => by rw [e] at hj; exact absurd hj (by decide))
        (fun e => by rw [e] at hj; exact absurd hj (by decide)) (fun e => by rw [e] at hj; exact absurd hj (by decide))
        (fun e => by rw [e] at hj; exact absurd hj (by decide)) (fun e => by rw [e] at hj; exact absurd hj (by decide)),
      k₂' j (by omega) (fun e => by rw [e] at hj; exact absurd hj (by decide))
        (fun e => by rw [e] at hj; exact absurd hj (by decide)),
      k₁' j (by omega) (fun e => by rw [e] at hj; exact absurd hj (by decide))
        (fun e => by rw [e] at hj; exact absurd hj (by decide))]
  have hmem : ∀ a < F, y₃.mem a = x.mem a := fun a ha => by
    rw [hmem₃ a (by omega), hm₃, hm₂' a (by omega), hm₁' a ha]
  have hFr3 : F₃ ≤ F + frontTime IR p n d β b := by rw [hFT]; omega
  cases hres : incrementRank MaxMinorFinder.bareiss (blowupMatrix B X) (blowup B d) (R / d + 1)
      (natScalars ((R / d + 1) * R)) with
  | certificate gens =>
    rw [hres] at hI
    obtain ⟨hQ1, hQ0, -⟩ := hI
    rw [mainRound_of_certificate MaxMinorFinder.bareiss (iqsRoundUpOpt MaxMinorFinder.bareiss) B d X hres]
    have hf₇ : Fits w (F₃ + 1) := hfit.of_le (by rw [hTt]; omega)
    have hf₈ : Fits w (F₃ + 1 + 1) := hfit.of_le (by rw [hTt]; omega)
    wram_exec [hQ', hF₃', hQ0, y₃one]
    refine ⟨⟨by wram_simp; omega, by wram_simp⟩, by wram_simp; omega, by wram_simp; rw [hTt]; omega,
      fun a ha => by wram_simp; exact hmem a ha, ?_, ?_, ?_, ?_, ?_⟩
    · wram_simp; rw [kr mrBeta (by decide), hbeta]
    · wram_simp; rw [kr mrHalf (by decide), hhalf]
    · wram_simp; rw [kr mrPb (by decide), hpb]
    · wram_simp; rw [kr mrD (by decide), hd]
    · wram_simp; rw [kr mrPx (by decide), hpx]
  | failure =>
    rw [hres] at hI
    obtain ⟨hQ1, hQ2⟩ := hI
    rw [mainRound_of_failure MaxMinorFinder.bareiss (iqsRoundUpOpt MaxMinorFinder.bareiss) B d X hres]
    have hf₇ : Fits w (F₃ + 1) := hfit.of_le (by rw [hTt]; omega)
    have hf₈ : Fits w (F₃ + 1 + 1) := hfit.of_le (by rw [hTt]; omega)
    wram_exec [hQ', hF₃', hQ2, y₃one]
    refine ⟨⟨by wram_simp; omega, by wram_simp⟩, by wram_simp; omega, by wram_simp; rw [hTt]; omega,
      fun a ha => by wram_simp; exact hmem a ha, ?_, ?_, ?_, ?_, ?_⟩
    · wram_simp; rw [kr mrBeta (by decide), hbeta]
    · wram_simp; rw [kr mrHalf (by decide), hhalf]
    · wram_simp; rw [kr mrPb (by decide), hpb]
    · wram_simp; rw [kr mrD (by decide), hd]
    · wram_simp; rw [kr mrPx (by decide), hpx]
  | increment A'' =>
    rw [hres] at hI
    obtain ⟨hQ1, hQ1', hA''⟩ := hI
    obtain ⟨hyp₁, hyp₂⟩ := hinc A'' hres
    rw [mainRound_of_increment MaxMinorFinder.bareiss (iqsRoundUpOpt MaxMinorFinder.bareiss) B d X hres]
    wram_exec [hQ', hF₃', hQ1', y₃one]
    refine WP.name fun x₄ hx₄ => ?_
    have hm₄ : x₄.mem = y₃.mem := by subst hx₄; rfl
    have k₄ : ∀ j : Fin 640, j ≠ uInc → j ≠ uF3 → j ≠ uTag → x₄.regs j = y₃.regs j := fun j n₁ n₂ n₃ => by
      subst hx₄; wram_simp
    wram_call (inc_exec RG SP hw x₄ (p := p) (n := n) (d := d) (r := R / d) (β := β) (b := b) (K := K) (h := h)
      (F₃ := F₃) (PB := PB) (Q := Q) (B := B) (A'' := A'') hRd
      (by rw [k₄ mrBeta (by decide) (by decide) (by decide), kr mrBeta (by decide), hbeta])
      (by rw [k₄ mrHalf (by decide) (by decide) (by decide), kr mrHalf (by decide), hhalf])
      (by rw [k₄ mrPb (by decide) (by decide) (by decide), kr mrPb (by decide), hpb])
      (by rw [k₄ mrD (by decide) (by decide) (by decide), kr mrD (by decide), hd])
      (by rw [k₄ uOne (by decide) (by decide) (by decide), y₃one])
      (by rw [k₄ uRd (by decide) (by decide) (by decide), hout₃ uRd fun i => natBank_ne _ (by decide) i, x₃rd])
      (by rw [k₄ uDp (by decide) (by decide) (by decide), hout₃ uDp fun i => natBank_ne _ (by decide) i, x₃dp])
      (by subst hx₄; wram_simp [hQ']) (by subst hx₄; wram_simp [hF₃'])
      (by rw [hm₄]; exact (hB.mono_mem fun a ha => hmem a ha).mono (by omega)) hQ1 (by rw [hm₄]; exact hA'')
      hyp₁ hyp₂ (hfit.of_le (by rw [hTt]; omega)))
      with y₄ ⟨hR₄, hlo₄, hhi₄, hmem₄, hk₄⟩
    refine ⟨by rw [hTt]; omega, hR₄, by omega, by rw [hTt]; omega,
      fun a ha => by rw [hmem₄ a (by omega), hm₄, hmem a ha], ?_, ?_, ?_, ?_, ?_⟩
    · rw [hk₄ mrBeta (by decide) (by decide) (by decide), k₄ mrBeta (by decide) (by decide) (by decide),
        kr mrBeta (by decide), hbeta]
    · rw [hk₄ mrHalf (by decide) (by decide) (by decide), k₄ mrHalf (by decide) (by decide) (by decide),
        kr mrHalf (by decide), hhalf]
    · rw [hk₄ mrPb (by decide) (by decide) (by decide), k₄ mrPb (by decide) (by decide) (by decide),
        kr mrPb (by decide), hpb]
    · rw [hk₄ mrD (by decide) (by decide) (by decide), k₄ mrD (by decide) (by decide) (by decide),
        kr mrD (by decide), hd]
    · rw [hk₄ mrPx (by decide) (by decide) (by decide), k₄ mrPx (by decide) (by decide) (by decide),
        kr mrPx (by decide), hpx]

/-- `MainRoundW.exec` on renamed registers. -/
theorem exec_rename (IR : IncRankSpec) (RG : RegularizeSpec) (SP : PreSpec) {r' w : ℕ} (g : Fin 640 → Fin r')
    (hg : g.Injective) (hw : 2 ≤ w) (x : Data r') {p n d β b K h F PB PX : ℕ}
    {B : Fin p → Matrix (Fin n) (Fin n) ℚ} {X : Fin p → Matrix (Fin d) (Fin d) ℚ}
    (hbeta : x.regs (g mrBeta) = radix w) (hhalf : x.regs (g mrHalf) = w / 2) (hf : x.regs (g mrFrontier) = F)
    (hpb : x.regs (g mrPb) = PB) (hd : x.regs (g mrD) = d) (hpx : x.regs (g mrPx) = PX)
    (hB : RatFamAt w x.mem PB B F) (hX : RatFamAt w x.mem PX X F) (hyp : MainRoundHyp B X β b K h)
    (hfit : Fits w (F + time IR RG SP p n d β b K h)) :
    ∃ y, ExecWithin w ((program IR RG SP).rename g) x y (time IR RG SP p n d β b K h) ∧
      RoundResAt w y.mem (y.regs (g mrRes))
        (mainRound MaxMinorFinder.bareiss (iqsRoundUpOpt MaxMinorFinder.bareiss) B d X) (y.regs (g mrFrontier)) ∧
      F ≤ y.regs (g mrFrontier) ∧ y.regs (g mrFrontier) ≤ F + time IR RG SP p n d β b K h ∧
      (∀ a < F, y.mem a = x.mem a) ∧ y.regs (g mrBeta) = radix w ∧ y.regs (g mrHalf) = w / 2 ∧
      y.regs (g mrPb) = PB ∧ y.regs (g mrD) = d ∧ y.regs (g mrPx) = PX ∧
      ∀ j, (∀ i, g i ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec IR RG SP hw (x.comap g) hbeta hhalf hf hpb hd hpx hB hX hyp hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, hframe⟩

end MainRoundW

end ShortestVectorLIP.WordRAM.IqsW
