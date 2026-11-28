import SingleExponentialLIP.WordRAM.Machine.AsmPhaseSlice2
import SingleExponentialLIP.WordRAM.Machine.AsmPhaseSecond
import SingleExponentialLIP.WordRAM.Machine.AsmPhaseFirst

/-!
# Lemma 18 on the word RAM: the second call, with the target dimension

Part of the phases of the assembly (Lemma 18 of *Lattice Isomorphism in Single-Exponential Time
via the Geometry of Shortest Vectors*, §5.2); no numbered statement of the paper is proved here.
This file implements the contract `AsmCoW.SecondCode HO`, whose input `pn'` holds the target
dimension `n'` (`AsmPhaseSecondN.lean` records why the input is needed).

The second call `asmCoSecondReq G fr T' tbl.reverse = T'.secondCall fr.B₁ fr.gens₁ π₁ π₂ tbl.reverse`
(`π₁ = projF G fr.B₁`, `π₂ = projF G fr.B₂`) is the ten-cell record
`[|B₁|, →B₁, →gens₁, →π₁Y, →π₁Z, →P, →P', →C, →[], →[]]`, sharing `B₁`, `gens₁` with the frame and the
new labels with the pair data.

* `slices_eq`: the pieces computed by `sliceCode` are those of the second call.
* `sliceEnvAt_of`, `asmKeysAt_nil`, `tgtSrcAt_of`, `pairSrcAt_of`, `secondAt_of`: the records,
  cell by cell.
* **`SecondW`** (`SecondW.exec`): the environments `[→π₂Y, →π₁Y, →T', n]` and `[→π₂Z, →π₁Z, →T', n']`,
  the source pieces (`MapW` with `sliceCode (getPCode n n' n)`), the target pieces (`MapW` with
  `sliceCode (getPpCode n n' n')`, dimension `n'` from `pn'`), the pair table `tbl.reverse`
  (`TblArrW`), and, after all calls, the records.
* **`secondCodeOf HO : AsmCoW.SecondCode HO`** and `secondCodeOf_code`.
-/

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword Algorithm

namespace AsmPhaseW

variable {n n' : ℕ}

/-! ### Level F and the records -/

/-- **The pieces computed by the slices** are those of the second call. -/
theorem slices_eq {k : ℕ} (π₁ π₂ : Vec n → Vec n) (Y : List (Vec n)) (P : Vec n → List (Vec k))
    (L : List (Vec n)) :
    L.filterMap (fun a => some (a, (Step4CoW.keyFilter (Y.map π₂) (Y.map π₁) a).flatMap
      fun c => P (a + c))) = L.map fun a => (a, asmSlicePts π₁ π₂ Y P a) := by
  simp only [asmSlicePts, asmSlice_eq_keyFilter]
  simp

/-- **The environment of the slices**, cell by cell. -/
theorem sliceEnvAt_of {w k : ℕ} {m mx : ℕ → ℕ} {X K : List (Vec n)} {T : AsmTab n n'}
    {Q F F₀ PX PK PT Q' F' : ℕ} (hX : VecListAt w mx PX X.get F₀)
    (hK : VecListAt w mx PK K.get F₀) (hT : Step4CoW.AsmTabAt w mx PT T F₀)
    (hlen : X.length = K.length) (hm : ∀ b < F₀, m b = mx b) (hF₀ : F₀ ≤ Q) (hQF : Q + 3 < F)
    (c0 : m Q = PX) (c1 : m (Q + 1) = PK) (c2 : m (Q + 2) = PT) (c3 : m (Q + 3) = k)
    (hQ' : Q' = Q) (hF' : F' = F) : (sliceEnvRep n n' k X K T).At w m Q' () F' := by
  subst hQ' hF'
  exact ⟨hQF, hlen, by rw [c0]; exact Proj.vecListAt_mono (hX.mono_mem hm) (by omega),
    by rw [c1]; exact Proj.vecListAt_mono (hK.mono_mem hm) (by omega),
    by rw [c2]; exact (hT.mono_mem hm).mono (by omega), c3⟩

/-- An empty list of pending maps is a cell holding `0`. -/
theorem asmKeysAt_nil {w : ℕ} {m : ℕ → ℕ} {q f : ℕ} (hq : q < f) (h0 : m q = 0) :
    Step4CoW.AsmKeysAt w m q ([] : List (AsmKey n)) f :=
  ⟨hq, h0, fun i hi => absurd hi (Nat.not_lt_zero i)⟩

/-- Target pieces keyed by source coordinates: the record `[0, →t]`. -/
theorem tgtSrcAt_of {w : ℕ} {m : ℕ → ℕ} {q f : ℕ} {t : List (Vec n × List (Vec n'))}
    (hq : q + 1 < f) (h0 : m q = 0) (ht : Step4CoW.PieceTabAt w m (m (q + 1)) t f) :
    Step4CoW.AsmTgtTabAt w m q (.src t) f :=
  ⟨hq, h0, ht⟩

/-- Pair cosets keyed by source coordinates: the record `[0, →t]`. -/
theorem pairSrcAt_of {w : ℕ} {m : ℕ → ℕ} {q f : ℕ}
    {t : List ((Vec n × Vec n) × Option (CosetF n n'))} (hq : q + 1 < f) (h0 : m q = 0)
    (ht : Step4CoW.PairTabAt w m (m (q + 1)) t f) : Step4CoW.AsmPairTabAt w m q (.src t) f :=
  ⟨hq, h0, ht⟩

/-- **The second call**, cell by cell: `[0, →P']` at `Q`, `[0, →C]` at `Q + 2`, the empty lists of
pending maps at `Q + 4`, `Q + 5`, and the ten cells at `Q + 6`. -/
theorem secondAt_of {w : ℕ} {m mx : ℕ → ℕ} {G : Matrix (Fin n) (Fin n) ℚ}
    {fr : AsmCoFrame n n'} {T' : AsmTab n n'} {tbl : AsmCoTable n n'}
    {Q F F₀ PB PG1 LY LZ TP TQ TC R F' : ℕ}
    (hB : VecListAt w mx PB fr.B₁.get F₀) (hG1 : GLListAt w mx PG1 fr.gens₁ F₀)
    (hY : VecListAt w mx LY (AsmCoW.labsY G fr T').get F₀)
    (hZ : VecListAt w mx LZ (AsmCoW.labsZ G fr T').get F₀)
    (hP : ArrAt (pieceRep n n) 1 w mx TP ((AsmCoW.labsY G fr T').map fun a =>
      (a, asmSlicePts (projF G fr.B₁) (projF G fr.B₂) T'.Y T'.getP a)) F₀)
    (hP' : ArrAt (pieceRep n n') 1 w mx TQ ((AsmCoW.labsZ G fr T').map fun a' =>
      (a', asmSlicePts (projF G fr.B₁) (projF G fr.B₂) T'.Z T'.getP' a')) F₀)
    (hC : ArrAt (pairEntryRep n n' n n) 1 w mx TC tbl F₀)
    (hm : ∀ b < F₀, m b = mx b) (hF₀ : F₀ ≤ Q) (hQF : Q + 15 < F)
    (c0 : m Q = 0) (c1 : m (Q + 1) = TQ) (c2 : m (Q + 2) = 0) (c3 : m (Q + 3) = TC)
    (c4 : m (Q + 4) = 0) (c5 : m (Q + 5) = 0) (c6 : m (Q + 6) = fr.B₁.length)
    (c7 : m (Q + 6 + 1) = PB) (c8 : m (Q + 6 + 2) = PG1) (c9 : m (Q + 6 + 3) = LY)
    (c10 : m (Q + 6 + 4) = LZ) (c11 : m (Q + 6 + 5) = TP) (c12 : m (Q + 6 + 6) = Q)
    (c13 : m (Q + 6 + 7) = Q + 2) (c14 : m (Q + 6 + 8) = Q + 4) (c15 : m (Q + 6 + 9) = Q + 5)
    (hR : R = Q + 6) (hF' : F' = F) :
    Step4CoW.AsmTabAt w m R (asmCoSecondReq G fr T' tbl) F' := by
  subst hR hF'
  refine ⟨by omega, c6, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [c7]; exact Proj.vecListAt_mono (hB.mono_mem hm) (by omega)
  · rw [c8]; exact (hG1.mono_mem hm).mono (by omega)
  · rw [c9]; exact Proj.vecListAt_mono (hY.mono_mem hm) (by omega)
  · rw [c10]; exact Proj.vecListAt_mono (hZ.mono_mem hm) (by omega)
  · rw [c11]; exact pieceTabAt_iff.2 ((hP.mono_mem hm).mono (by omega))
  · rw [c12]
    exact tgtSrcAt_of (by omega) c0 (by rw [c1]; exact pieceTabAt_iff.2 ((hP'.mono_mem hm).mono
      (by omega)))
  · rw [c13]
    exact pairSrcAt_of (by omega) c2 (by rw [c3]; exact pairTabAt_iff.2 ((hC.mono_mem hm).mono
      (by omega)))
  · rw [c14]; exact asmKeysAt_nil (by omega) c4
  · rw [c15]; exact asmKeysAt_nil (by omega) c5

/-! ### The program -/

namespace SecondW

/-- Input: `G` (unused). -/
abbrev pg : Fin 560 := 510
/-- Input: the frame. -/
abbrev pfr : Fin 560 := 511
/-- Input: the relabeled node. -/
abbrev pt : Fin 560 := 512
/-- Input: its pair data. -/
abbrev pd : Fin 560 := 513
/-- Input: the chain of rows. -/
abbrev ptb : Fin 560 := 514
/-- Input: the number of rows. -/
abbrev pn : Fin 560 := 515
/-- Input: the target dimension `n'`. -/
abbrev pn' : Fin 560 := 516
/-- Holds `radix w` (preserved). -/
abbrev beta : Fin 560 := 517
/-- Holds `w / 2` (preserved). -/
abbrev half : Fin 560 := 518
/-- The first free address. -/
abbrev frontier : Fin 560 := 519
/-- Output: the second call. -/
abbrev res : Fin 560 := 520
/-- Constant zero. -/
abbrev zero : Fin 560 := 521
/-- Constant one. -/
abbrev one : Fin 560 := 522
/-- Constant two. -/
abbrev two : Fin 560 := 523
/-- Constant three. -/
abbrev three : Fin 560 := 524
/-- Scratch. -/
abbrev t : Fin 560 := 525
/-- Scratch. -/
abbrev u : Fin 560 := 526
/-- The dimension `n`. -/
abbrev nn : Fin 560 := 527
/-- The new source labels. -/
abbrev ly : Fin 560 := 528
/-- The new target labels. -/
abbrev lz : Fin 560 := 529
/-- The environment of the source slices. -/
abbrev ey : Fin 560 := 530
/-- The environment of the target slices. -/
abbrev ez : Fin 560 := 531
/-- The source pieces. -/
abbrev tp : Fin 560 := 532
/-- The target pieces. -/
abbrev tq : Fin 560 := 533
/-- The pair table. -/
abbrev tc : Fin 560 := 534
/-- The records. -/
abbrev q : Fin 560 := 535
/-- The basis `B₁`. -/
abbrev pb : Fin 560 := 536
/-- The generators `gens₁`. -/
abbrev pg1 : Fin 560 := 537
/-- The length of `B₁`. -/
abbrev ww : Fin 560 := 538
/-- The projections `π₁ Y`. -/
abbrev py1 : Fin 560 := 539
/-- The projections `π₂ Y`. -/
abbrev py2 : Fin 560 := 540
/-- The projections `π₁ Z`. -/
abbrev pz1 : Fin 560 := 541
/-- The projections `π₂ Z`. -/
abbrev pz2 : Fin 560 := 542

/-- Bank register `MapW.pa` (both maps). -/
abbrev yPa : Fin 560 := 480
/-- Bank register `MapW.pe`. -/
abbrev yPe : Fin 560 := 481
/-- Bank register `MapW.beta`. -/
abbrev yBeta : Fin 560 := 482
/-- Bank register `MapW.half`. -/
abbrev yHalf : Fin 560 := 483
/-- Bank register `MapW.frontier`. -/
abbrev yFrontier : Fin 560 := 484
/-- Bank register `MapW.res`. -/
abbrev yRes : Fin 560 := 485
/-- Bank register `TblArrW.ptb`. -/
abbrev tPtb : Fin 560 := 10
/-- Bank register `TblArrW.pn`. -/
abbrev tPn : Fin 560 := 11
/-- Bank register `TblArrW.frontier`. -/
abbrev tFrontier : Fin 560 := 12
/-- Bank register `TblArrW.res`. -/
abbrev tRes : Fin 560 := 13

/-- The bank of `MapW` with the source slices. -/
abbrev bY : Fin ((SliceW.data getPData).r + 34) → Fin 560 := natBank (by decide)
/-- The bank of `MapW` with the target slices. -/
abbrev bZ : Fin ((SliceW.data getPpData).r + 34) → Fin 560 := natBank (by decide)
/-- The bank of `TblArrW`. -/
abbrev bT : Fin 20 → Fin 560 := natBank (by decide)

/-- **The second call**: the reads, the environment of the source slices, the source pieces, the
environment of the target slices, the target pieces, the pair table, and the records. -/
def program : Code .standard 560 := ram[
  zero ← #0; one ← #1; two ← #2; three ← #3;
  ly ← *pd; t ← pd + one; lz ← *t; t ← ly + one; nn ← *t;
  t ← pd + two; py1 ← *t; t ← pd + three; py2 ← *t;
  t ← #4; t ← pd + t; pz1 ← *t; t ← #5; t ← pd + t; pz2 ← *t;
  pb ← pfr + three; pb ← *pb; ww ← *pb; t ← #5; pg1 ← pfr + t; pg1 ← *pg1;
  ey ← frontier; *ey ← py2; u ← ey + one; *u ← py1; u ← ey + two; *u ← pt;
  u ← ey + three; *u ← nn; t ← #4; frontier ← ey + t;
  yPa ← ly; yPe ← ey; yBeta ← beta; yHalf ← half; yFrontier ← frontier;
  ⟪(MapW.program (SliceW.data getPData) 2 1).rename bY⟫;
  tp ← yRes; frontier ← yFrontier;
  ez ← frontier; *ez ← pz2; u ← ez + one; *u ← pz1; u ← ez + two; *u ← pt;
  u ← ez + three; *u ← pn'; t ← #4; frontier ← ez + t;
  yPa ← lz; yPe ← ez; yBeta ← beta; yHalf ← half; yFrontier ← frontier;
  ⟪(MapW.program (SliceW.data getPpData) 2 1).rename bZ⟫;
  tq ← yRes; frontier ← yFrontier;
  tPtb ← ptb; tPn ← pn; tFrontier ← frontier;
  ⟪TblArrW.program.rename bT⟫;
  tc ← tRes; frontier ← tFrontier;
  q ← frontier;
  *q ← zero; t ← q + one; *t ← tq; t ← q + two; *t ← zero; t ← q + three; *t ← tc;
  t ← #4; t ← q + t; *t ← zero; t ← #5; t ← q + t; *t ← zero;
  t ← #6; res ← q + t;
  *res ← ww; t ← res + one; *t ← pb; t ← res + two; *t ← pg1; t ← res + three; *t ← ly;
  t ← #4; t ← res + t; *t ← lz; t ← #5; t ← res + t; *t ← tp;
  t ← #6; t ← res + t; *t ← q; t ← #7; t ← res + t; u ← q + two; *t ← u;
  t ← #8; t ← res + t; u ← #4; u ← q + u; *t ← u;
  t ← #9; t ← res + t; u ← #5; u ← q + u; *t ← u;
  t ← #16; frontier ← q + t ]

/-- The element routine of the source pieces. -/
abbrev srcCode (G : Matrix (Fin n) (Fin n) ℚ) (fr : AsmCoFrame n n') (T' : AsmTab n n') :=
  sliceCode (getPCode n n' n) (T'.Y.map (projF G fr.B₂)) (T'.Y.map (projF G fr.B₁)) T'

/-- The element routine of the target pieces. -/
abbrev tgtCode (G : Matrix (Fin n) (Fin n) ℚ) (fr : AsmCoFrame n n') (T' : AsmTab n n') :=
  sliceCode (getPpCode n n' n') (T'.Z.map (projF G fr.B₂)) (T'.Z.map (projF G fr.B₁)) T'

/-- **The instruction bound** of the second call (at the table in order; also a bound on the
cells). -/
def time (w : ℕ) (G : Matrix (Fin n) (Fin n) ℚ) (fr : AsmCoFrame n n') (T' : AsmTab n n')
    (tbl : AsmCoTable n n') : ℕ :=
  MapW.time (srcCode G fr T') w () (AsmCoW.labsY G fr T') +
    MapW.time (tgtCode G fr T') w () (AsmCoW.labsZ G fr T') + TblArrW.time tbl.length + 200

set_option maxHeartbeats 32000000 in
/-- **The second call on the word RAM** (contract `SecondCode`). For `w ≥ 2`, a frame `fr` at
`pfr` (`FrameAt HO`), a relabeled node `T'` at `pt` (`AsmTabAt`) and its pair data at `pd`
(`PairDataAt G`), the rows `tbl` at `ptb` (`TblAt`, most recent first), `|tbl|` in `pn` and `n'`
in `pn'`, below the frontier `f`, with `f + time w G fr T' tbl.reverse` fitting a word, the
program leaves at `res` the second call `asmCoSecondReq G fr T' tbl.reverse` (`AsmTabAt`), within
`time w G fr T' tbl.reverse` instructions; in the shape `CitedRun` (`beta`, `half` preserved). -/
theorem exec {HO : HermiteOracle} {w : ℕ} (x : Data 560) {n n' f : ℕ}
    {G : Matrix (Fin n) (Fin n) ℚ} {fr : AsmCoFrame n n'} {T' : AsmTab n n'}
    {tbl : AsmCoTable n n'} (hw : 2 ≤ w) (hbeta : x.regs beta = radix w)
    (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hfr : AsmCoW.FrameAt HO w x.mem (x.regs pfr) fr f)
    (hT : Step4CoW.AsmTabAt w x.mem (x.regs pt) T' f)
    (hpd : AsmCoW.PairDataAt G w x.mem (x.regs pd) fr T' f)
    (htb : AsmCoW.TblAt w x.mem (x.regs ptb) tbl f) (hn : x.regs pn = tbl.length)
    (hn' : x.regs pn' = n') (hfit : Fits w (f + time w G fr T' tbl.reverse)) :
    CitedRun w program x frontier [beta, half] f (time w G fr T' tbl.reverse) fun y =>
      Step4CoW.AsmTabAt w y.mem (y.regs res) (asmCoSecondReq G fr T' tbl.reverse)
        (y.regs frontier) := by
  obtain ⟨PFR, hPFR⟩ : ∃ p, x.regs pfr = p := ⟨_, rfl⟩
  obtain ⟨PT, hPT⟩ : ∃ p, x.regs pt = p := ⟨_, rfl⟩
  obtain ⟨PD, hPD⟩ : ∃ p, x.regs pd = p := ⟨_, rfl⟩
  obtain ⟨PTB, hPTB⟩ : ∃ p, x.regs ptb = p := ⟨_, rfl⟩
  rw [hPFR] at hfr
  rw [hPT] at hT
  rw [hPD] at hpd
  rw [hPTB] at htb
  obtain ⟨hfr7, -, -, -, hB1, -, hg1, -, -⟩ := hfr
  obtain ⟨hpd5, hLY, hLZ, hY1, hY2, hZ1, hZ2⟩ := hpd
  obtain ⟨LY, hLYv⟩ : ∃ p, x.mem PD = p := ⟨_, rfl⟩
  obtain ⟨LZ, hLZv⟩ : ∃ p, x.mem (PD + 1) = p := ⟨_, rfl⟩
  obtain ⟨Y1, hY1v⟩ : ∃ p, x.mem (PD + 2) = p := ⟨_, rfl⟩
  obtain ⟨Y2, hY2v⟩ : ∃ p, x.mem (PD + 3) = p := ⟨_, rfl⟩
  obtain ⟨Z1, hZ1v⟩ : ∃ p, x.mem (PD + 4) = p := ⟨_, rfl⟩
  obtain ⟨Z2, hZ2v⟩ : ∃ p, x.mem (PD + 5) = p := ⟨_, rfl⟩
  obtain ⟨PB, hPBv⟩ : ∃ p, x.mem (PFR + 3) = p := ⟨_, rfl⟩
  obtain ⟨PG1, hPG1v⟩ : ∃ p, x.mem (PFR + 5) = p := ⟨_, rfl⟩
  rw [hLYv] at hLY
  rw [hLZv] at hLZ
  rw [hY1v] at hY1
  rw [hY2v] at hY2
  rw [hZ1v] at hZ1
  rw [hZ2v] at hZ2
  rw [hPBv] at hB1
  rw [hPG1v] at hg1
  have hnn : x.mem (LY + 1) = n := hLY.2.2.1
  have hww : x.mem PB = fr.B₁.length := hB1.2.1
  have hlr : tbl.reverse.length = tbl.length := by simp
  have htm : time w G fr T' tbl.reverse =
      MapW.time (srcCode G fr T') w () (AsmCoW.labsY G fr T') +
        MapW.time (tgtCode G fr T') w () (AsmCoW.labsZ G fr T') +
        TblArrW.time tbl.reverse.length + 200 := rfl
  rw [hlr] at htm
  have h0 : Fits w 0 := (fits_one (by omega)).of_le (by omega)
  have h1 : Fits w 1 := fits_one (by omega)
  have h2 : Fits w 2 := (fits_self w).of_le hw
  have h16 : Fits w 16 := hfit.of_le (by omega)
  have h3 : Fits w 3 := h16.of_le (by omega)
  have h4 : Fits w 4 := h16.of_le (by omega)
  have h5 : Fits w 5 := h16.of_le (by omega)
  have h6 : Fits w 6 := h16.of_le (by omega)
  have h7 : Fits w 7 := h16.of_le (by omega)
  have h8 : Fits w 8 := h16.of_le (by omega)
  have h9 : Fits w 9 := h16.of_le (by omega)
  have fd1 : Fits w (PD + 1) := hfit.of_le (by omega)
  have fd2 : Fits w (PD + 2) := hfit.of_le (by omega)
  have fd3 : Fits w (PD + 3) := hfit.of_le (by omega)
  have fd4 : Fits w (PD + 4) := hfit.of_le (by omega)
  have fd5 : Fits w (PD + 5) := hfit.of_le (by omega)
  have fr3 : Fits w (PFR + 3) := hfit.of_le (by omega)
  have fr5 : Fits w (PFR + 5) := hfit.of_le (by omega)
  have fl1 : Fits w (LY + 1) := hfit.of_le (by have := hLY.1; omega)
  have ff1 : Fits w (f + 1) := hfit.of_le (by omega)
  have ff2 : Fits w (f + 2) := hfit.of_le (by omega)
  have ff3 : Fits w (f + 3) := hfit.of_le (by omega)
  have ff4 : Fits w (f + 4) := hfit.of_le (by omega)
  -- 1. the reads and the environment of the source slices
  unfold CitedRun program
  wram_exec [hPD, hPFR, hPT, hLYv, hLZv, hY1v, hY2v, hZ1v, hZ2v, hPBv, hPG1v, hnn, hww, hbeta,
    hhalf, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : ∀ b < f, x₁.mem b = x.mem b := fun b hb => by subst hx₁; wram_simp
  have c₀ : x₁.mem f = Y2 := by subst hx₁; wram_simp
  have c₁ : x₁.mem (f + 1) = Y1 := by subst hx₁; wram_simp
  have c₂ : x₁.mem (f + 2) = PT := by subst hx₁; wram_simp
  have c₃ : x₁.mem (f + 3) = n := by subst hx₁; wram_simp
  have b₁ : x₁.regs yPa = LY := by subst hx₁; wram_simp
  have b₂ : x₁.regs yPe = f := by subst hx₁; wram_simp
  have b₃ : x₁.regs yBeta = radix w := by subst hx₁; wram_simp
  have b₄ : x₁.regs yHalf = w / 2 := by subst hx₁; wram_simp
  have b₅ : x₁.regs yFrontier = f + 4 := by subst hx₁; wram_simp
  have x₁ly : x₁.regs ly = LY := by subst hx₁; wram_simp
  have x₁lz : x₁.regs lz = LZ := by subst hx₁; wram_simp
  have x₁pt : x₁.regs pt = PT := by subst hx₁; wram_simp [hPT]
  have x₁pz1 : x₁.regs pz1 = Z1 := by subst hx₁; wram_simp
  have x₁pz2 : x₁.regs pz2 = Z2 := by subst hx₁; wram_simp
  have x₁pn' : x₁.regs pn' = n' := by subst hx₁; wram_simp [hn']
  have x₁ptb : x₁.regs ptb = PTB := by subst hx₁; wram_simp [hPTB]
  have x₁pn : x₁.regs pn = tbl.length := by subst hx₁; wram_simp [hn]
  have x₁pb : x₁.regs pb = PB := by subst hx₁; wram_simp
  have x₁pg1 : x₁.regs pg1 = PG1 := by subst hx₁; wram_simp
  have x₁ww : x₁.regs ww = fr.B₁.length := by subst hx₁; wram_simp
  have x₁beta : x₁.regs beta = radix w := by subst hx₁; wram_simp [hbeta]
  have x₁half : x₁.regs half = w / 2 := by subst hx₁; wram_simp [hhalf]
  have x₁zero : x₁.regs zero = 0 := by subst hx₁; wram_simp
  have x₁one : x₁.regs one = 1 := by subst hx₁; wram_simp
  have x₁two : x₁.regs two = 2 := by subst hx₁; wram_simp
  have x₁three : x₁.regs three = 3 := by subst hx₁; wram_simp
  have hE₁ : (sliceEnvRep n n' n (T'.Y.map (projF G fr.B₂)) (T'.Y.map (projF G fr.B₁)) T').At w
      (x₁.comap bY).mem ((x₁.comap bY).regs MapW.pe) () (f + 4) := by
    show (sliceEnvRep n n' n _ _ T').At w x₁.mem (x₁.regs yPe) () (f + 4)
    rw [b₂]
    exact sliceEnvAt_of hY2 hY1 hT (by simp) em₁ le_rfl (by omega) c₀ c₁ c₂ c₃ rfl rfl
  have hL₁ : ArrAt (vecRep n) 2 w (x₁.comap bY).mem ((x₁.comap bY).regs MapW.pa)
      (AsmCoW.labsY G fr T') (f + 4) := by
    show ArrAt (vecRep n) 2 w x₁.mem (x₁.regs yPa) _ (f + 4)
    rw [b₁]
    exact ((arrAt_of_vecListAt hLY).mono_mem em₁).mono (by omega)
  wram_call ((MapW.exec (srcCode G fr T') 2 1 le_rfl le_rfl (by omega) hw (x₁.comap bY)
    (e := ()) (l := AsmCoW.labsY G fr T') (f := f + 4) (by exact b₃) (by exact b₄)
    (by exact b₅) hE₁ hL₁ (hfit.of_le (by omega))).rename (natBank_injective _))
    with y₁ ⟨⟨hP₁, -⟩, hlo₁, hhi₁, hmem₁, -, hout₁⟩
  obtain ⟨F₁, hF₁⟩ : ∃ F, y₁.regs yFrontier = F := ⟨_, rfl⟩
  obtain ⟨TP, hTP⟩ : ∃ p, y₁.regs yRes = p := ⟨_, rfl⟩
  have hP₁' : ArrAt (pieceRep n n) 1 w y₁.mem TP ((AsmCoW.labsY G fr T').map fun a =>
      (a, asmSlicePts (projF G fr.B₁) (projF G fr.B₂) T'.Y T'.getP a)) F₁ := by
    rw [← slices_eq, ← hTP, ← hF₁]; exact hP₁
  have hlo₁' : f + 4 ≤ F₁ := by rw [← hF₁]; exact hlo₁
  have hhi₁' : F₁ ≤ f + 4 + MapW.time (srcCode G fr T') w () (AsmCoW.labsY G fr T') := by
    rw [← hF₁]; exact hhi₁
  have k₁ : ∀ q : Fin 560, 510 ≤ q.val → y₁.regs q = x₁.regs q :=
    fun q hq => hout₁ q (natBank_ne _ (le_trans (by decide) hq))
  have hm₁ : ∀ b < f + 4, y₁.mem b = x₁.mem b := hmem₁
  have hmx₁ : ∀ b < f, y₁.mem b = x.mem b := fun b hb => by rw [hm₁ b (by omega), em₁ b hb]
  have y₁pt : y₁.regs pt = PT := by rw [k₁ pt (by decide), x₁pt]
  have y₁pz1 : y₁.regs pz1 = Z1 := by rw [k₁ pz1 (by decide), x₁pz1]
  have y₁pz2 : y₁.regs pz2 = Z2 := by rw [k₁ pz2 (by decide), x₁pz2]
  have y₁pn' : y₁.regs pn' = n' := by rw [k₁ pn' (by decide), x₁pn']
  have y₁lz : y₁.regs lz = LZ := by rw [k₁ lz (by decide), x₁lz]
  have y₁beta : y₁.regs beta = radix w := by rw [k₁ beta (by decide), x₁beta]
  have y₁half : y₁.regs half = w / 2 := by rw [k₁ half (by decide), x₁half]
  have y₁one : y₁.regs one = 1 := by rw [k₁ one (by decide), x₁one]
  have y₁two : y₁.regs two = 2 := by rw [k₁ two (by decide), x₁two]
  have y₁three : y₁.regs three = 3 := by rw [k₁ three (by decide), x₁three]
  have fF1 : Fits w (F₁ + 1) := hfit.of_le (by omega)
  have fF2 : Fits w (F₁ + 2) := hfit.of_le (by omega)
  have fF3 : Fits w (F₁ + 3) := hfit.of_le (by omega)
  have fF4 : Fits w (F₁ + 4) := hfit.of_le (by omega)
  -- 2. the environment of the target slices and the target pieces
  wram_exec [hTP, hF₁, y₁pt, y₁pz1, y₁pz2, y₁pn', y₁lz, y₁beta, y₁half, y₁one, y₁two, y₁three]
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : ∀ b < F₁, x₂.mem b = y₁.mem b := fun b hb => by subst hx₂; wram_simp
  have e₀ : x₂.mem F₁ = Z2 := by subst hx₂; wram_simp
  have e₁ : x₂.mem (F₁ + 1) = Z1 := by subst hx₂; wram_simp
  have e₂ : x₂.mem (F₁ + 2) = PT := by subst hx₂; wram_simp
  have e₃ : x₂.mem (F₁ + 3) = n' := by subst hx₂; wram_simp
  have d₁ : x₂.regs yPa = LZ := by subst hx₂; wram_simp
  have d₂ : x₂.regs yPe = F₁ := by subst hx₂; wram_simp
  have d₃ : x₂.regs yBeta = radix w := by subst hx₂; wram_simp
  have d₄ : x₂.regs yHalf = w / 2 := by subst hx₂; wram_simp
  have d₅ : x₂.regs yFrontier = F₁ + 4 := by subst hx₂; wram_simp
  have x₂tp : x₂.regs tp = TP := by subst hx₂; wram_simp
  have g₂ : ∀ q : Fin 560, 510 ≤ q.val → q ≠ tp → q ≠ frontier → q ≠ ez → q ≠ u → q ≠ t →
      x₂.regs q = y₁.regs q := by
    intro q hq h₁ h₂ h₃ h₄ h₅
    have n₁ : q ≠ yPa := RatVec.fin_ne_of_lt hq (by decide)
    have n₂ : q ≠ yPe := RatVec.fin_ne_of_lt hq (by decide)
    have n₃ : q ≠ yBeta := RatVec.fin_ne_of_lt hq (by decide)
    have n₄ : q ≠ yHalf := RatVec.fin_ne_of_lt hq (by decide)
    have n₅ : q ≠ yFrontier := RatVec.fin_ne_of_lt hq (by decide)
    subst hx₂; wram_simp
  have hE₂ : (sliceEnvRep n n' n' (T'.Z.map (projF G fr.B₂)) (T'.Z.map (projF G fr.B₁)) T').At w
      (x₂.comap bZ).mem ((x₂.comap bZ).regs MapW.pe) () (F₁ + 4) := by
    show (sliceEnvRep n n' n' _ _ T').At w x₂.mem (x₂.regs yPe) () (F₁ + 4)
    rw [d₂]
    exact sliceEnvAt_of hZ2 hZ1 hT (by simp) (fun b hb => by rw [em₂ b (by omega), hmx₁ b hb])
      (by omega) (by omega) e₀ e₁ e₂ e₃ rfl rfl
  have hL₂ : ArrAt (vecRep n) 2 w (x₂.comap bZ).mem ((x₂.comap bZ).regs MapW.pa)
      (AsmCoW.labsZ G fr T') (F₁ + 4) := by
    show ArrAt (vecRep n) 2 w x₂.mem (x₂.regs yPa) _ (F₁ + 4)
    rw [d₁]
    exact ((arrAt_of_vecListAt hLZ).mono_mem fun b hb => by
      rw [em₂ b (by omega), hmx₁ b hb]).mono (by omega)
  wram_call ((MapW.exec (tgtCode G fr T') 2 1 le_rfl le_rfl (by omega) hw (x₂.comap bZ)
    (e := ()) (l := AsmCoW.labsZ G fr T') (f := F₁ + 4) (by exact d₃) (by exact d₄)
    (by exact d₅) hE₂ hL₂ (hfit.of_le (by omega))).rename (natBank_injective _))
    with y₂ ⟨⟨hP₂, -⟩, hlo₂, hhi₂, hmem₂, -, hout₂⟩
  obtain ⟨F₂, hF₂⟩ : ∃ F, y₂.regs yFrontier = F := ⟨_, rfl⟩
  obtain ⟨TQ, hTQ⟩ : ∃ p, y₂.regs yRes = p := ⟨_, rfl⟩
  have hP₂' : ArrAt (pieceRep n n') 1 w y₂.mem TQ ((AsmCoW.labsZ G fr T').map fun a' =>
      (a', asmSlicePts (projF G fr.B₁) (projF G fr.B₂) T'.Z T'.getP' a')) F₂ := by
    rw [← slices_eq, ← hTQ, ← hF₂]; exact hP₂
  have hlo₂' : F₁ + 4 ≤ F₂ := by rw [← hF₂]; exact hlo₂
  have hhi₂' : F₂ ≤ F₁ + 4 + MapW.time (tgtCode G fr T') w () (AsmCoW.labsZ G fr T') := by
    rw [← hF₂]; exact hhi₂
  have k₂ : ∀ q : Fin 560, 510 ≤ q.val → y₂.regs q = x₂.regs q :=
    fun q hq => hout₂ q (natBank_ne _ (le_trans (by decide) hq))
  have hm₂ : ∀ b < F₁ + 4, y₂.mem b = x₂.mem b := hmem₂
  have hmx₂ : ∀ b < f, y₂.mem b = x.mem b := fun b hb => by
    rw [hm₂ b (by omega), em₂ b (by omega), hmx₁ b hb]
  have y₂ptb : y₂.regs ptb = PTB := by
    rw [k₂ ptb (by decide), g₂ ptb (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), k₁ ptb (by decide), x₁ptb]
  have y₂pn : y₂.regs pn = tbl.length := by
    rw [k₂ pn (by decide), g₂ pn (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), k₁ pn (by decide), x₁pn]
  -- 3. the pair table
  wram_exec [hTQ, hF₂, y₂ptb, y₂pn]
  refine WP.name fun x₃ hx₃ => ?_
  have em₃ : x₃.mem = y₂.mem := by subst hx₃; rfl
  have r₁ : x₃.regs tPtb = PTB := by subst hx₃; wram_simp
  have r₂ : x₃.regs tPn = tbl.length := by subst hx₃; wram_simp
  have r₃ : x₃.regs tFrontier = F₂ := by subst hx₃; wram_simp
  have x₃tq : x₃.regs tq = TQ := by subst hx₃; wram_simp
  have g₃ : ∀ q : Fin 560, 510 ≤ q.val → q ≠ tq → q ≠ frontier → x₃.regs q = y₂.regs q := by
    intro q hq h₁ h₂
    have n₁ : q ≠ tPtb := RatVec.fin_ne_of_lt hq (by decide)
    have n₂ : q ≠ tPn := RatVec.fin_ne_of_lt hq (by decide)
    have n₃ : q ≠ tFrontier := RatVec.fin_ne_of_lt hq (by decide)
    subst hx₃; wram_simp
  have htb₃ : AsmCoW.TblAt w (x₃.comap bT).mem ((x₃.comap bT).regs TblArrW.ptb) tbl F₂ := by
    show AsmCoW.TblAt w x₃.mem (x₃.regs tPtb) tbl F₂
    rw [r₁, em₃]
    exact AsmCoW.TblAt.mono (by omega) (AsmCoW.TblAt.mono_mem hmx₂ htb)
  wram_call ((TblArrW.exec hw (x₃.comap bT) (tbl := tbl) (f := F₂) (by exact r₃) htb₃
    (by exact r₂) (hfit.of_le (by omega))).rename (natBank_injective _))
    with y₃ ⟨⟨hC₃, hres₃⟩, hlo₃, hhi₃, hmem₃, -, hout₃⟩
  obtain ⟨F₃, hF₃⟩ : ∃ F, y₃.regs tFrontier = F := ⟨_, rfl⟩
  obtain ⟨TC, hTC⟩ : ∃ p, y₃.regs tRes = p := ⟨_, rfl⟩
  have hC₃' : ArrAt (pairEntryRep n n' n n) 1 w y₃.mem TC tbl.reverse F₃ := by
    rw [← hTC, ← hF₃]; exact hC₃
  have hlo₃' : F₂ ≤ F₃ := by rw [← hF₃]; exact hlo₃
  have hhi₃' : F₃ ≤ F₂ + TblArrW.time tbl.length := by rw [← hF₃]; exact hhi₃
  have k₃ : ∀ q : Fin 560, 510 ≤ q.val → y₃.regs q = x₃.regs q :=
    fun q hq => hout₃ q (natBank_ne _ (le_trans (by decide) hq))
  have hm₃ : ∀ b < F₂, y₃.mem b = y₂.mem b := fun b hb => by rw [hmem₃ b hb, em₃]
  have hmx₃ : ∀ b < f, y₃.mem b = x.mem b := fun b hb => by rw [hm₃ b (by omega), hmx₂ b hb]
  have kall : ∀ q : Fin 560, 510 ≤ q.val → q ≠ tp → q ≠ frontier → q ≠ ez → q ≠ u → q ≠ t →
      q ≠ tq → y₃.regs q = x₁.regs q := fun q hq h₁ h₂ h₃ h₄ h₅ h₆ => by
    rw [k₃ q hq, g₃ q hq h₆ h₂, k₂ q hq, g₂ q hq h₁ h₂ h₃ h₄ h₅, k₁ q hq]
  have y₃zero : y₃.regs zero = 0 := by
    rw [kall zero (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), x₁zero]
  have y₃one : y₃.regs one = 1 := by
    rw [kall one (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), x₁one]
  have y₃two : y₃.regs two = 2 := by
    rw [kall two (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), x₁two]
  have y₃three : y₃.regs three = 3 := by
    rw [kall three (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), x₁three]
  have y₃ww : y₃.regs ww = fr.B₁.length := by
    rw [kall ww (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), x₁ww]
  have y₃pb : y₃.regs pb = PB := by
    rw [kall pb (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), x₁pb]
  have y₃pg1 : y₃.regs pg1 = PG1 := by
    rw [kall pg1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), x₁pg1]
  have y₃ly : y₃.regs ly = LY := by
    rw [kall ly (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), x₁ly]
  have y₃lz : y₃.regs lz = LZ := by
    rw [kall lz (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), x₁lz]
  have y₃beta : y₃.regs beta = radix w := by
    rw [kall beta (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), x₁beta]
  have y₃half : y₃.regs half = w / 2 := by
    rw [kall half (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), x₁half]
  have y₃tp : y₃.regs tp = TP := by
    rw [k₃ tp (by decide), g₃ tp (by decide) (by decide) (by decide), k₂ tp (by decide), x₂tp]
  have y₃tq : y₃.regs tq = TQ := by rw [k₃ tq (by decide), x₃tq]
  -- the data of the record, below `F₃`
  have hB₃ : VecListAt w y₃.mem PB fr.B₁.get F₃ :=
    Proj.vecListAt_mono (hB1.mono_mem hmx₃) (by omega)
  have hg₃ : GLListAt w y₃.mem PG1 fr.gens₁ F₃ := (hg1.mono_mem hmx₃).mono (by omega)
  have hLY₃ : VecListAt w y₃.mem LY (AsmCoW.labsY G fr T').get F₃ :=
    Proj.vecListAt_mono (hLY.mono_mem hmx₃) (by omega)
  have hLZ₃ : VecListAt w y₃.mem LZ (AsmCoW.labsZ G fr T').get F₃ :=
    Proj.vecListAt_mono (hLZ.mono_mem hmx₃) (by omega)
  have hP₃ : ArrAt (pieceRep n n) 1 w y₃.mem TP ((AsmCoW.labsY G fr T').map fun a =>
      (a, asmSlicePts (projF G fr.B₁) (projF G fr.B₂) T'.Y T'.getP a)) F₃ :=
    (hP₁'.mono_mem fun b hb => by
      rw [hm₃ b (by omega), hm₂ b (by omega), em₂ b hb]).mono (by omega)
  have hQ₃ : ArrAt (pieceRep n n') 1 w y₃.mem TQ ((AsmCoW.labsZ G fr T').map fun a' =>
      (a', asmSlicePts (projF G fr.B₁) (projF G fr.B₂) T'.Z T'.getP' a')) F₃ :=
    (hP₂'.mono_mem fun b hb => by rw [hm₃ b hb]).mono hlo₃'
  have fq : ∀ c, c ≤ 16 → Fits w (F₃ + c) := fun c hc => hfit.of_le (by omega)
  have g1 := fq 1 (by omega)
  have g2 := fq 2 (by omega)
  have g3 := fq 3 (by omega)
  have g4 := fq 4 (by omega)
  have g5 := fq 5 (by omega)
  have g6 := fq 6 (by omega)
  have g16 := fq 16 (by omega)
  have fr6 : ∀ c, c ≤ 9 → Fits w (F₃ + 6 + c) := fun c hc => hfit.of_le (by omega)
  have g61 := fr6 1 (by omega)
  have g62 := fr6 2 (by omega)
  have g63 := fr6 3 (by omega)
  have g64 := fr6 4 (by omega)
  have g65 := fr6 5 (by omega)
  have g66 := fr6 6 (by omega)
  have g67 := fr6 7 (by omega)
  have g68 := fr6 8 (by omega)
  have g69 := fr6 9 (by omega)
  -- 4. the records
  wram_exec [hTC, hF₃, y₃zero, y₃one, y₃two, y₃three, y₃tq, y₃tp, y₃ww, y₃pb, y₃pg1, y₃ly, y₃lz]
  refine ⟨secondAt_of (Q := F₃) (F := F₃ + 16) hB₃ hg₃ hLY₃ hLZ₃ hP₃ hQ₃ hC₃'
    (fun b hb => ?_) le_rfl (by omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_,
    by wram_simp; omega, by wram_simp; omega, fun b hb => ?_, fun q hq => ?_⟩
  all_goals try (wram_simp; done)
  · wram_simp; exact hmx₃ b hb
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · wram_simp; rw [y₃beta, hbeta]
    · wram_simp; rw [y₃half, hhalf]

end SecondW

/-- **The second call** (contract `AsmCoW.SecondCode`), for every Hermite oracle. -/
def secondCodeOf (HO : HermiteOracle) : AsmCoW.SecondCode HO where
  r := 560
  code := SecondW.program
  pg := SecondW.pg
  pfr := SecondW.pfr
  pt := SecondW.pt
  pd := SecondW.pd
  ptb := SecondW.ptb
  pn := SecondW.pn
  pn' := SecondW.pn'
  beta := SecondW.beta
  half := SecondW.half
  frontier := SecondW.frontier
  res := SecondW.res
  roles_nodup := by decide
  time := fun w {_ _} G fr T' tbl => SecondW.time w G fr T' tbl
  exec := fun {_} x {_ _ _ _ _ _ _} hw hbeta hhalf hf _ _ hfr hT hpd htb hn hn' hfit =>
    SecondW.exec x hw hbeta hhalf hf hfr hT hpd htb hn hn' hfit

/-- The program of `secondCodeOf HO` is `SecondW.program`. -/
theorem secondCodeOf_code (HO : HermiteOracle) : (secondCodeOf HO).code = SecondW.program :=
  rfl

end AsmPhaseW

end SingleExponentialLIP.WordRAM
