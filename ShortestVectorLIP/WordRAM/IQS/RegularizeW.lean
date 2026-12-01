import ShortestVectorLIP.WordRAM.IQS.Blocks2
import ShortestVectorLIP.WordRAM.IQS.BlowupView
import ShortestVectorLIP.WordRAM.IQS.BlowupCost
import ShortestVectorLIP.WordRAM.IQS.Specs
import ShortestVectorLIP.ShrunkSubspace.IQS.RoundUpBounds

/-!
# [IQS18] on the word RAM, VIII: the window loop of the regularity lemma

The regularity lemma with windows, [IQS18] Lemma 4.1 (`iqsRegularize MaxMinorFinder.bareiss B d r X`,
`Regularity.lean`), on the word RAM: an implementation of the contract `RegularizeSpec` (`Specs.lean`) from one of
`RoundUpRankSpec` (the rank part, [IQS17] Algorithm 1) and one of `SizedMinorSpec` (a nonsingular minor of prescribed
size, `iqsSizedMinor`), stated here. It proves no numbered lemma of the paper.

The program runs the window loop as a while loop over `iqsWindowRound` (`FormsFWin.lean`): the masks `aR`, `aC`
(`MaskAt`, full at the start, `FillW`) and the coefficients `X` (`RatFamAt`) of the current round are held through
pointers; one round writes the masked family `iqsMask aR aC B` (`MaskW`), rounds up the rank (`RoundUpRankSpec`), writes
the blow-up matrix (`BlowupMatW`), and takes a nonsingular minor of size `r d` (`SizedMinorSpec`); on `none` it stops;
otherwise it computes the blocks of both index maps (`BlocksW`) and deletes the first partial block column, or else the
first partial block row (`MaskUpdW`), or stops with the window of the blocks met. At most `m + n + 1` rounds run;
without a stop the result is the current coefficients with no window. All data are persistent.

## Main definitions

* `SizedMinorSpec`: the contract of a program computing `iqsSizedMinor MaxMinorFinder.bareiss M s` (`OptIdxPairAt`)
  from a matrix `M` (`FMatAt`) with entries of height at most `2 ^ b`, in `144` registers (roles `120, …, 125`, the
  layout of `SizedMinorW`).
* `RegularizeW.program RU SM`: the program (`448` registers); `RegularizeW.roundTime`, `RegularizeW.time`: its costs
  (instructions and cells).
-/

namespace ShortestVectorLIP.WordRAM.IqsW

open Cslib.WordRAM Cslib.WordRAM.Multiword ShortestVectorLIP.WordRAM ShortestVectorLIP.ShrunkSubspace

/-! ### The contract of a minor of prescribed size -/

/-- `SizedMinor` input: the matrix `M` (`FMatAt`). -/
abbrev smPm : Fin 144 := 120
/-- `SizedMinor` input: the size `s`. -/
abbrev smPs : Fin 144 := 121
/-- `SizedMinor`: the radix. -/
abbrev smBeta : Fin 144 := 122
/-- `SizedMinor`: `w / 2`. -/
abbrev smHalf : Fin 144 := 123
/-- `SizedMinor`: the frontier. -/
abbrev smFrontier : Fin 144 := 124
/-- `SizedMinor` output: the optional pair of index maps (`OptIdxPairAt`). -/
abbrev smRes : Fin 144 := 125

/-- **The contract of a nonsingular minor of prescribed size** (`iqsSizedMinor` with the Bareiss finder,
`Regularity.lean`) on the word RAM: a program of `144` registers that writes `iqsSizedMinor MaxMinorFinder.bareiss M s`
(`OptIdxPairAt`) for a matrix `M` over enumerated types (`FMatAt`) with entries of height at most `2 ^ b`, within
`time m n b` instructions (also the cell bound), `m`, `n` the numbers of rows and columns. -/
structure SizedMinorSpec where
  /-- The program. -/
  program : Code .standard 144
  /-- The instruction bound, in the numbers of rows and columns and the height exponent. -/
  time : ℕ → ℕ → ℕ → ℕ
  /-- The bound is monotone. -/
  time_mono : ∀ {m n b m' n' b' : ℕ}, m ≤ m' → n ≤ n' → b ≤ b' → time m n b ≤ time m' n' b'
  /-- The constant of the closed form. -/
  C : ℕ
  /-- The exponent of `m`. -/
  eM : ℕ
  /-- The exponent of `n`. -/
  eN : ℕ
  /-- The exponent of `b`. -/
  eB : ℕ
  /-- The closed form. -/
  time_le : ∀ m n b : ℕ, time m n b ≤ C * (m + 1) ^ eM * (n + 1) ^ eN * (b + 1) ^ eB
  /-- The contract. -/
  exec : ∀ {w : ℕ} (_ : 2 ≤ w) (x : Data 144) {α β : Type} [Fintype α] [Fintype β] [FinEnum α] [FinEnum β]
    {M : Matrix α β ℚ} {s b F PM : ℕ},
    x.regs smBeta = radix w → x.regs smHalf = w / 2 → x.regs smFrontier = F → x.regs smPm = PM →
    x.regs smPs = s → FMatAt w x.mem PM M F → (∀ i j, RatHeightLE b (M i j)) →
    Fits w (F + time (FinEnum.card α) (FinEnum.card β) b) →
    ∃ y, ExecWithin w program x y (time (FinEnum.card α) (FinEnum.card β) b) ∧
      OptIdxPairAt y.mem (y.regs smRes) (iqsSizedMinor MaxMinorFinder.bareiss M s) (y.regs smFrontier) ∧
      F ≤ y.regs smFrontier ∧ y.regs smFrontier ≤ F + time (FinEnum.card α) (FinEnum.card β) b ∧
      (∀ a < F, y.mem a = x.mem a) ∧ y.regs smBeta = radix w ∧ y.regs smHalf = w / 2 ∧ y.regs smPm = PM ∧
      y.regs smPs = s

/-- `SizedMinorSpec.exec` on renamed registers. -/
theorem SizedMinorSpec.exec_rename (S : SizedMinorSpec) {r' w : ℕ} (g : Fin 144 → Fin r') (hg : g.Injective)
    (hw : 2 ≤ w) (x : Data r') {α β : Type} [Fintype α] [Fintype β] [FinEnum α] [FinEnum β] {M : Matrix α β ℚ}
    {s b F PM : ℕ} (hbeta : x.regs (g smBeta) = radix w) (hhalf : x.regs (g smHalf) = w / 2)
    (hf : x.regs (g smFrontier) = F) (hpm : x.regs (g smPm) = PM) (hps : x.regs (g smPs) = s)
    (hM : FMatAt w x.mem PM M F) (hb : ∀ i j, RatHeightLE b (M i j))
    (hfit : Fits w (F + S.time (FinEnum.card α) (FinEnum.card β) b)) :
    ∃ y, ExecWithin w (S.program.rename g) x y (S.time (FinEnum.card α) (FinEnum.card β) b) ∧
      OptIdxPairAt y.mem (y.regs (g smRes)) (iqsSizedMinor MaxMinorFinder.bareiss M s) (y.regs (g smFrontier)) ∧
      F ≤ y.regs (g smFrontier) ∧ y.regs (g smFrontier) ≤ F + S.time (FinEnum.card α) (FinEnum.card β) b ∧
      (∀ a < F, y.mem a = x.mem a) ∧ y.regs (g smBeta) = radix w ∧ y.regs (g smHalf) = w / 2 ∧
      y.regs (g smPm) = PM ∧ y.regs (g smPs) = s ∧ ∀ j, (∀ i, g i ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩, hframe⟩ :=
    ExecWithin.rename_post hg (S.exec hw (x.comap g) hbeta hhalf hf hpm hps hM hb hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, hframe⟩

namespace RegularizeW

/-! ### Registers -/

/-- `MaskW`'s frontier (bank register `SelMatW.frontier`). -/
abbrev mwFr : Fin 448 := 0
/-- `MaskW`'s result (bank register `SelMatW.res`). -/
abbrev mwRes : Fin 448 := 1
/-- `MaskW`'s family (bank register `SelMatW.pb`). -/
abbrev mwPb : Fin 448 := 23
/-- `MaskW`'s row mask (bank register `SelMatW.pi`). -/
abbrev mwPi : Fin 448 := 24
/-- `MaskW`'s column mask (bank register `SelMatW.pj`). -/
abbrev mwPj : Fin 448 := 25
/-- `RoundUpRank`'s family (bank register `ruPb`). -/
abbrev uPb : Fin 448 := 368
/-- `RoundUpRank`'s `d` (bank register `ruD`). -/
abbrev uD : Fin 448 := 369
/-- `RoundUpRank`'s `r` (bank register `ruR`). -/
abbrev uR : Fin 448 := 370
/-- `RoundUpRank`'s coefficients (bank register `ruPx`). -/
abbrev uPx : Fin 448 := 371
/-- `RoundUpRank`'s radix (bank register `ruBeta`). -/
abbrev uBeta : Fin 448 := 372
/-- `RoundUpRank`'s half width (bank register `ruHalf`). -/
abbrev uHalf : Fin 448 := 373
/-- `RoundUpRank`'s frontier (bank register `ruFrontier`). -/
abbrev uFr : Fin 448 := 374
/-- `RoundUpRank`'s result (bank register `ruRes`). -/
abbrev uRes : Fin 448 := 375
/-- `BlowupMatW`'s family (bank register `BlowupMatW.pB`). -/
abbrev bmPB : Fin 448 := 90
/-- `BlowupMatW`'s coefficients (bank register `BlowupMatW.pX`). -/
abbrev bmPX : Fin 448 := 91
/-- `BlowupMatW`'s radix (bank register `BlowupMatW.beta`). -/
abbrev bmBeta : Fin 448 := 92
/-- `BlowupMatW`'s half width (bank register `BlowupMatW.half`). -/
abbrev bmHalf : Fin 448 := 93
/-- `BlowupMatW`'s frontier (bank register `BlowupMatW.frontier`). -/
abbrev bmFr : Fin 448 := 94
/-- `BlowupMatW`'s result (bank register `BlowupMatW.res`). -/
abbrev bmRes : Fin 448 := 95
/-- `SizedMinor`'s matrix (bank register `smPm`). -/
abbrev sPm : Fin 448 := 120
/-- `SizedMinor`'s size (bank register `smPs`). -/
abbrev sPs : Fin 448 := 121
/-- `SizedMinor`'s radix (bank register `smBeta`). -/
abbrev sBeta : Fin 448 := 122
/-- `SizedMinor`'s half width (bank register `smHalf`). -/
abbrev sHalf : Fin 448 := 123
/-- `SizedMinor`'s frontier (bank register `smFrontier`). -/
abbrev sFr : Fin 448 := 124
/-- `SizedMinor`'s result (bank register `smRes`). -/
abbrev sRes : Fin 448 := 125
/-- `BlocksW`'s frontier. -/
abbrev kFr : Fin 448 := 0
/-- `BlocksW`'s index array. -/
abbrev kPa : Fin 448 := 1
/-- `BlocksW`'s length. -/
abbrev kNs : Fin 448 := 2
/-- `BlocksW`'s number of blocks. -/
abbrev kNk : Fin 448 := 3
/-- `BlocksW`'s block size. -/
abbrev kNd : Fin 448 := 4
/-- `BlocksW`'s flag. -/
abbrev kFound : Fin 448 := 5
/-- `BlocksW`'s first partial block. -/
abbrev kIdx : Fin 448 := 6
/-- `BlocksW`'s list of the blocks met. -/
abbrev kList : Fin 448 := 7
/-- `BlocksW`'s length of the list. -/
abbrev kLen : Fin 448 := 8
/-- `MaskUpdW`'s frontier. -/
abbrev qFr : Fin 448 := 0
/-- `MaskUpdW`'s mask. -/
abbrev qPa : Fin 448 := 1
/-- `MaskUpdW`'s length. -/
abbrev qNk : Fin 448 := 2
/-- `MaskUpdW`'s block. -/
abbrev qNb : Fin 448 := 3
/-- `MaskUpdW`'s result. -/
abbrev qRes : Fin 448 := 4
/-- `FillW`'s frontier. -/
abbrev fFr : Fin 448 := 0
/-- `FillW`'s length. -/
abbrev fNk : Fin 448 := 1
/-- `FillW`'s result. -/
abbrev fRes : Fin 448 := 2
/-- Constant one. -/
abbrev one : Fin 448 := 384
/-- The number of rounds `m + n + 1`. -/
abbrev lim : Fin 448 := 385
/-- The round counter. -/
abbrev cnt : Fin 448 := 386
/-- `1` once a result is written. -/
abbrev done : Fin 448 := 387
/-- The row mask of the round. -/
abbrev pR : Fin 448 := 388
/-- The column mask of the round. -/
abbrev pC : Fin 448 := 389
/-- The coefficients of the round. -/
abbrev pXc : Fin 448 := 390
/-- The masked family. -/
abbrev pBm : Fin 448 := 391
/-- The rounded coefficients. -/
abbrev pXn : Fin 448 := 392
/-- The blow-up matrix. -/
abbrev pM : Fin 448 := 393
/-- The optional minor. -/
abbrev pSm : Fin 448 := 394
/-- The rows of the minor. -/
abbrev pI : Fin 448 := 395
/-- The columns of the minor. -/
abbrev pJ : Fin 448 := 396
/-- The flag of a partial block column. -/
abbrev fJ : Fin 448 := 397
/-- The first partial block column. -/
abbrev bJ : Fin 448 := 398
/-- The block columns met. -/
abbrev lJ : Fin 448 := 399
/-- Their number. -/
abbrev nJ : Fin 448 := 400
/-- The flag of a partial block row. -/
abbrev fI : Fin 448 := 401
/-- The first partial block row. -/
abbrev aI : Fin 448 := 402
/-- The block rows met. -/
abbrev lI : Fin 448 := 403
/-- Their number. -/
abbrev nI : Fin 448 := 404
/-- `m`. -/
abbrev mm : Fin 448 := 405
/-- `n`. -/
abbrev nn : Fin 448 := 406
/-- `r d`. -/
abbrev rd : Fin 448 := 407
/-- Scratch. -/
abbrev t : Fin 448 := 408
/-- The cell of the window. -/
abbrev qw : Fin 448 := 409
/-- The flag of the minor. -/
abbrev flg : Fin 448 := 410
/-- Constant three. -/
abbrev three : Fin 448 := 411

/-! ### The program -/

/-- **The setup**: the dimensions `m`, `n` from the header of `B`, `m + n + 1`, `r d`, the full masks. -/
def setup : Code .standard 448 := ram[
  one ← #1; three ← #3; t ← rgPb + one; mm ← *t; t ← t + one; nn ← *t;
  lim ← mm + nn; lim ← lim + one; rd ← rgR * rgD; cnt ← #0; done ← #0; pXc ← rgPx;
  fFr ← rgFrontier; fNk ← mm; ⟪FillW.program.rename (natBank (by norm_num))⟫; pR ← fRes; rgFrontier ← fFr;
  fFr ← rgFrontier; fNk ← nn; ⟪FillW.program.rename (natBank (by norm_num))⟫; pC ← fRes; rgFrontier ← fFr ]

/-- **The front of a round**: the masked family, the rank rounded up, the blow-up matrix and the minor of size
`r d`, and the flag of the minor. -/
def front (RU : Code .standard 384) (SM : Code .standard 144) : Code .standard 448 := ram[
  mwFr ← rgFrontier; mwPb ← rgPb; mwPi ← pR; mwPj ← pC; ⟪MaskW.program.rename (natBank (by norm_num))⟫;
  pBm ← mwRes; rgFrontier ← mwFr;
  uPb ← pBm; uD ← rgD; uR ← rgR; uPx ← pXc; uBeta ← rgBeta; uHalf ← rgHalf; uFr ← rgFrontier;
  ⟪RU.rename (natBank (by norm_num))⟫; pXn ← uRes; rgFrontier ← uFr;
  bmPB ← pBm; bmPX ← pXn; bmBeta ← rgBeta; bmHalf ← rgHalf; bmFr ← rgFrontier;
  ⟪BlowupMatW.program.rename (natBank (by norm_num))⟫; pM ← bmRes; rgFrontier ← bmFr;
  sPm ← pM; sPs ← rd; sBeta ← rgBeta; sHalf ← rgHalf; sFr ← rgFrontier;
  ⟪SM.rename (natBank (by norm_num))⟫; pSm ← sRes; rgFrontier ← sFr; flg ← *pSm ]

/-- **No minor**: the result is the rounded coefficients without a window. -/
def noneCode : Code .standard 448 := ram[
  qw ← rgFrontier; rgFrontier ← qw + three; t ← #0; *qw ← t; rgRes ← pXn; rgWin ← qw; done ← one; cnt ← lim ]

/-- Delete the first partial block column. -/
def updC : Code .standard 448 := ram[
  qFr ← rgFrontier; qPa ← pC; qNk ← nn; qNb ← bJ; ⟪MaskUpdW.program.rename (natBank (by norm_num))⟫;
  pC ← qRes; rgFrontier ← qFr; pXc ← pXn; cnt ← cnt + one ]

/-- Delete the first partial block row. -/
def updR : Code .standard 448 := ram[
  qFr ← rgFrontier; qPa ← pR; qNk ← mm; qNb ← aI; ⟪MaskUpdW.program.rename (natBank (by norm_num))⟫;
  pR ← qRes; rgFrontier ← qFr; pXc ← pXn; cnt ← cnt + one ]

/-- **The window**: if both block lists have `r` entries, the window of the blocks met; otherwise none. -/
def winCode : Code .standard 448 := ram[
  qw ← rgFrontier; rgFrontier ← qw + three;
  if nI = rgR then [ if nJ = rgR then [ *qw ← one; t ← qw + one; *t ← lI; t ← t + one; *t ← lJ ]
    else [ t ← #0; *qw ← t ] ] else [ t ← #0; *qw ← t ];
  rgRes ← pXn; rgWin ← qw; done ← one; cnt ← lim ]

/-- **The blocks of a minor**: the blocks of its columns (`BlocksW` on `J`), then of its rows (`BlocksW` on `I`). -/
def blocksPart : Code .standard 448 := ram[
  t ← pSm + one; pI ← *t; t ← t + one; pJ ← *t;
  kFr ← rgFrontier; kPa ← pJ; kNs ← rd; kNk ← nn; kNd ← rgD; ⟪BlocksW.program.rename (natBank (by norm_num))⟫;
  fJ ← kFound; bJ ← kIdx; lJ ← kList; nJ ← kLen; rgFrontier ← kFr;
  kFr ← rgFrontier; kPa ← pI; kNs ← rd; kNk ← mm; kNd ← rgD; ⟪BlocksW.program.rename (natBank (by norm_num))⟫;
  fI ← kFound; aI ← kIdx; lI ← kList; nI ← kLen; rgFrontier ← kFr ]

/-- **A minor**: the blocks of its columns and of its rows, then delete a partial block or write the window. -/
def someCode : Code .standard 448 := ram[
  ⟪blocksPart⟫; if fJ = one then [ ⟪updC⟫ ] else [ if fI = one then [ ⟪updR⟫ ] else [ ⟪winCode⟫ ] ] ]

/-- **One round of the window loop.** -/
def body (RU : Code .standard 384) (SM : Code .standard 144) : Code .standard 448 := ram[
  ⟪front RU SM⟫; if flg = one then [ ⟪someCode⟫ ] else [ ⟪noneCode⟫ ] ]

/-- **The end**: without a result after `m + n + 1` rounds, the coefficients of the round and no window. -/
def final : Code .standard 448 := ram[
  if done = one then [ t ← t ] else [ qw ← rgFrontier; rgFrontier ← qw + three; t ← #0; *qw ← t; rgRes ← pXc;
    rgWin ← qw ] ]

/-- **The window loop of [IQS18] Lemma 4.1 on the word RAM**, for the codes `RU` of `RoundUpRankSpec` and `SM` of
`SizedMinorSpec`. -/
def program (RU : Code .standard 384) (SM : Code .standard 144) : Code .standard 448 := ram[
  ⟪setup⟫; while cnt < lim do [ ⟪body RU SM⟫ ]; ⟪final⟫ ]

/-! ### Costs -/

/-- The bit size `2 (h + r + d) + 2` of the entries of the masked family and of the rounded coefficients. -/
def bitsB (h r d : ℕ) : ℕ := 2 * (h + r + d) + 2

/-- The cost (instructions and cells) of the front of a round. -/
def frontTime (RU : RoundUpRankSpec) (SM : SizedMinorSpec) (p m n d r h : ℕ) : ℕ :=
  (MaskW.time p m n + MaskW.alloc p m n) + 2 * RU.time p m n d r (h + r + d) +
    (BlowupMatW.time p m n d (bitsB h r d) (bitsB h r d) + BlowupMatW.alloc p m n d (bitsB h r d) (bitsB h r d)) +
    2 * SM.time (m * d) (n * d) (p + h + r + d) + 40

/-- The cost (instructions and cells) of the blocks of a minor and of the deletion of a block. -/
def backTime (m n d r : ℕ) : ℕ :=
  2 * (BlocksW.time (r * d) (m + n) d + BlocksW.alloc (m + n) d) + 2 * MaskUpdW.time (m + n) + 2 * (m + n) + 60

/-- **The cost of one round** (instructions and cells). -/
def roundTime (RU : RoundUpRankSpec) (SM : SizedMinorSpec) (p m n d r h : ℕ) : ℕ :=
  frontTime RU SM p m n d r h + backTime m n d r

/-- **The cost of the window loop** (instructions and cells): the setup, `m + n + 1` rounds, the end. -/
def time (RU : RoundUpRankSpec) (SM : SizedMinorSpec) (p m n d r h : ℕ) : ℕ :=
  (m + n + 1) * (roundTime RU SM p m n d r h + 2) + 2 * (FillW.time (m + n) + (m + n)) + 60

end RegularizeW

end ShortestVectorLIP.WordRAM.IqsW
