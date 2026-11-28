import SingleExponentialLIP.WordRAM.Machine.Step4Co2

/-!
# Step 4 of `Shell_D` on the word RAM: the last phase and the table loop

Continuation of `Step4Co.lean` and `Step4Co2.lean` (the transitions of the coroutine
`step4Co BS PF MO HO G G'` of `Algorithm/Step4Co.lean` on the word RAM, for the explicit-stack driver
of `WordRAM/Machine/Driver.lean`). This file holds the last phase of Step 4 and the pieces of its
table loop; no numbered statement of the paper is proved here.

* **The last phase** (`fin`, `fin_exec`): the completed table as an array (`tab1`), the relabeled
  target labels `Z` (`bwd1`), the first-order instance `step4Tab` written as `AsmTabAt`
  (`finRec`, `asmTabAt_of_cells`), Lemma 18 through the contract `AssemblyCode` (`asm1`), and on a
  nonempty answer the rebase onto `spanBasis X` (`reb1`); the outcome is
  `done (step4CoFinish …)` (by `step4CoFinish_eq_assemblyTabF`), within `finTime`.
* **The table loop, bounds and invariants**: `advTime` (the bound of `step4CoAdvance`, by the same
  recursion), `LoopAt` (the registers of the loop), `IdxAt` (the label pairs left, by index), and
  one stored row (`rowStep`, `rowStep_exec`).
-/

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword Cslib.LinearAlgebra

namespace Step4CoW

open Algorithm

variable {n n' : ℕ}

variable {BS : BalancedSplit} {PF : PointFilter} {MO : MembershipOracle} {O : SquareHNFOracle}

/-- Reading a cell of a memory written by straight-line code. -/
macro "cell_tac" : tactic =>
  `(tactic| (simp (disch := omega) only [Function.update_apply, ite_eq_right, ite_true]))

/-! ### The last phase: Lemma 18 and the rebase -/

/-- **The first-order instance of Step 4 from its cells**: at `F` the target pieces
`[1, d, →src, →rep, →P']`, at `F + 5` the pair cosets `[1, d, →src, →rep, →T]`, at `F + 10` the
empty list of pending maps `[0]`, and at `F + 11` the record
`[d, →src, →gens, →Y, →Z, →P, →(F), →(F + 5), →(F + 10), →(F + 10)]` of
`step4Tab G G' X X' Eb Eb' C tbl`, over data valid below `F`. -/
theorem asmTabAt_of_cells {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ}
    {w : ℕ} {m m₀ : ℕ → ℕ} {F PC PY PZ PT PT' PA : ℕ} {fr : Step4CoFrame n n'}
    {C : CosetF n n'} {tbl : Step4CoTable n n'} (hm : ∀ c < F, m c = m₀ c)
    (hC : CosetAt w m₀ PC C F)
    (hY : VecListAt w m₀ PY (labelsF G fr.Eb fr.X).get F)
    (hZ : VecListAt w m₀ PZ ((labelsF G' fr.Eb' fr.X').map (step4BwdF C)).get F)
    (hP : PieceTabAt w m₀ PT (pieceTab G fr.Eb fr.X) F)
    (hP' : PieceTabAt w m₀ PT' (pieceTab G' fr.Eb' fr.X') F)
    (hA : PairTabAt w m₀ PA tbl F)
    (e₀ : m F = 1) (e₁ : m (F + 1) = C.d) (e₂ : m (F + 2) = m₀ (PC + 1))
    (e₃ : m (F + 3) = m₀ (PC + 2)) (e₄ : m (F + 4) = PT')
    (e₅ : m (F + 5) = 1) (e₆ : m (F + 6) = C.d) (e₇ : m (F + 7) = m₀ (PC + 1))
    (e₈ : m (F + 8) = m₀ (PC + 2)) (e₉ : m (F + 9) = PA) (e₁₀ : m (F + 10) = 0)
    (e₁₁ : m (F + 11) = C.d) (e₁₂ : m (F + 12) = m₀ (PC + 1)) (e₁₃ : m (F + 13) = m₀ (PC + 3))
    (e₁₄ : m (F + 14) = PY) (e₁₅ : m (F + 15) = PZ) (e₁₆ : m (F + 16) = PT)
    (e₁₇ : m (F + 17) = F) (e₁₈ : m (F + 18) = F + 5) (e₁₉ : m (F + 19) = F + 10)
    (e₂₀ : m (F + 20) = F + 10) :
    AsmTabAt w m (F + 11) (step4Tab G G' fr.X fr.X' fr.Eb fr.Eb' C tbl) (F + 21) := by
  obtain ⟨hPC, -, hsrc, hrep, hgen⟩ := hC
  have hs : VecListAt w m (m₀ (PC + 1)) C.src (F + 21) :=
    Proj.vecListAt_mono (hsrc.mono_mem hm) (by omega)
  have hr : VecListAt w m (m₀ (PC + 2)) C.rep (F + 21) :=
    Proj.vecListAt_mono (hrep.mono_mem hm) (by omega)
  refine ⟨by omega, e₁₁, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show F + 11 + 1 = F + 12 by omega, e₁₂]; exact hs
  · rw [show F + 11 + 2 = F + 13 by omega, e₁₃]; exact (hgen.mono_mem hm).mono (by omega)
  · rw [show F + 11 + 3 = F + 14 by omega, e₁₄]
    exact Proj.vecListAt_mono (hY.mono_mem hm) (by omega)
  · rw [show F + 11 + 4 = F + 15 by omega, e₁₅]
    exact Proj.vecListAt_mono (hZ.mono_mem hm) (by omega)
  · rw [show F + 11 + 5 = F + 16 by omega, e₁₆]; exact (hP.mono_mem hm).mono (by omega)
  · rw [show F + 11 + 6 = F + 17 by omega, e₁₇]
    refine ⟨by omega, e₀, e₁, by rw [e₂]; exact hs, by rw [e₃]; exact hr, ?_⟩
    rw [e₄]; exact (hP'.mono_mem hm).mono (by omega)
  · rw [show F + 11 + 7 = F + 18 by omega, e₁₈]
    refine ⟨by omega, e₅, by rw [show F + 5 + 1 = F + 6 by omega, e₆],
      by rw [show F + 5 + 2 = F + 7 by omega, e₇]; exact hs,
      by rw [show F + 5 + 3 = F + 8 by omega, e₈]; exact hr, ?_⟩
    rw [show F + 5 + 4 = F + 9 by omega, e₉]; exact (hA.mono_mem hm).mono (by omega)
  · show AsmKeysAt w m (m (F + 11 + 8)) [] (F + 21)
    rw [show F + 11 + 8 = F + 19 by omega, e₁₉]
    exact ⟨by simp only [List.length_nil]; omega, by rw [e₁₀]; rfl, fun i hi => absurd hi (by simp)⟩
  · show AsmKeysAt w m (m (F + 11 + 9)) [] (F + 21)
    rw [show F + 11 + 9 = F + 20 by omega, e₂₀]
    exact ⟨by simp only [List.length_nil]; omega, by rw [e₁₀]; rfl, fun i hi => absurd hi (by simp)⟩

/-- The answer of the last phase: Lemma 18 on `step4Tab` and the rebase (`step4CoFinish`). -/
abbrev finAns (BS : BalancedSplit) (PF : PointFilter) (MO : MembershipOracle) (O : SquareHNFOracle)
    (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ) (fr : Step4CoFrame n n')
    (C : CosetF n n') (tbl : Step4CoTable n n') : Option (CosetF n n') :=
  assemblyTabF BS PF MO (LatticeCoW.hermiteOf O) C.d G G' (step4Tab G G' fr.X fr.X' fr.Eb fr.Eb' C tbl)

/-- **The bound of the last phase** on the table `tbl` (in order): the table array, the
relabeled target labels, the assembly (`K.A.time`) and the rebase of its answer. -/
def finTime (K : Codes BS PF MO O) (w : ℕ) (G : Matrix (Fin n) (Fin n) ℚ)
    (G' : Matrix (Fin n') (Fin n') ℚ) (fr : Step4CoFrame n n') (C : CosetF n n')
    (tbl : Step4CoTable n n') : ℕ :=
  DichotomyW.ChainToArray.time tbl.length + tbl.length + 22 +
    bwdCost C (labelsF G' fr.Eb' fr.X') +
    K.A.time w G G' C.d (step4Tab G G' fr.X fr.X' fr.Eb fr.Eb' C tbl) + 20 +
    (match finAns BS PF MO O G G' fr C tbl with
      | none => 0
      | some A => rebCostL A (spanBasis (LatticeCoW.hermiteOf O) fr.X)) + 100

section Fin

variable (K : Codes BS PF MO O)

/-- **The records of the first-order instance** at the frontier (after the table array in `tb`
and the relabeled target labels in `tc`): the target pieces, the pair cosets, the empty pending
maps and the instance (address in `ab`). -/
def finRec : Code .standard (zone K + 64) := ram[
  l1 ← *pc; ta ← pc + cOne; pF1 ← *ta; ta ← ta + cOne; pF2 ← *ta; ta ← ta + cOne; po1 ← *ta;
  pr1 ← frontier; *pr1 ← cOne; ta ← pr1 + cOne; *ta ← l1; ta ← ta + cOne; *ta ← pF1;
  ta ← ta + cOne; *ta ← pF2; ta ← ta + cOne; *ta ← pt2;
  pr2 ← ta + cOne; *pr2 ← cOne; ta ← pr2 + cOne; *ta ← l1; ta ← ta + cOne; *ta ← pF1;
  ta ← ta + cOne; *ta ← pF2; ta ← ta + cOne; *ta ← tb;
  po2 ← ta + cOne; *po2 ← cZero;
  ab ← po2 + cOne; *ab ← l1; ta ← ab + cOne; *ta ← pF1; ta ← ta + cOne; *ta ← po1;
  ta ← ta + cOne; *ta ← py1; ta ← ta + cOne; *ta ← tc; ta ← ta + cOne; *ta ← pt1;
  ta ← ta + cOne; *ta ← pr1; ta ← ta + cOne; *ta ← pr2; ta ← ta + cOne; *ta ← po2;
  ta ← ta + cOne; *ta ← po2; frontier ← ta + cOne ]

set_option maxHeartbeats 4000000 in
/-- `finRec` writes the instance `step4Tab G G' X X' Eb Eb' C tbl` (`AsmTabAt`) at `ab`, with
`C.d` in `l1`, within `70` instructions and `21` cells. -/
theorem finRec_exec {w : ℕ} (x : Data (zone K + 64)) {f : ℕ} {G : Matrix (Fin n) (Fin n) ℚ}
    {G' : Matrix (Fin n') (Fin n') ℚ} {fr : Step4CoFrame n n'} {C : CosetF n n'}
    {tbl : Step4CoTable n n'} (hf : x.regs frontier = f) (c₀ : x.regs cZero = 0)
    (c₁ : x.regs cOne = 1) (hC : CosetAt w x.mem (x.regs pc) C f)
    (hY : VecListAt w x.mem (x.regs py1) (labelsF G fr.Eb fr.X).get f)
    (hZ : VecListAt w x.mem (x.regs tc) ((labelsF G' fr.Eb' fr.X').map (step4BwdF C)).get f)
    (hP : PieceTabAt w x.mem (x.regs pt1) (pieceTab G fr.Eb fr.X) f)
    (hP' : PieceTabAt w x.mem (x.regs pt2) (pieceTab G' fr.Eb' fr.X') f)
    (hA : PairTabAt w x.mem (x.regs tb) tbl f) (hfit : Fits w (f + 22)) :
    ∃ y, ExecWithin w (finRec K) x y 70 ∧
      AsmTabAt w y.mem (y.regs ab) (step4Tab G G' fr.X fr.X' fr.Eb fr.Eb' C tbl)
        (y.regs frontier) ∧ y.regs l1 = C.d ∧ y.regs frontier = f + 21 ∧
      (∀ c < f, y.mem c = x.mem c) ∧
      ∀ j : Fin (zone K + 64), j ≠ l1 → j ≠ ta → j ≠ pF1 → j ≠ pF2 → j ≠ po1 → j ≠ pr1 →
        j ≠ pr2 → j ≠ po2 → j ≠ ab → j ≠ frontier → y.regs j = x.regs j := by
  obtain ⟨PC, hPC⟩ : ∃ p, x.regs pc = p := ⟨_, rfl⟩
  rw [hPC] at hC
  have hC' := hC
  obtain ⟨hPC4, hd, -, -, -⟩ := hC'
  obtain ⟨PY, hPY⟩ : ∃ p, x.regs py1 = p := ⟨_, rfl⟩
  obtain ⟨PZ, hPZ⟩ : ∃ p, x.regs tc = p := ⟨_, rfl⟩
  obtain ⟨PT, hPT⟩ : ∃ p, x.regs pt1 = p := ⟨_, rfl⟩
  obtain ⟨PT', hPT'⟩ : ∃ p, x.regs pt2 = p := ⟨_, rfl⟩
  obtain ⟨PA, hPA⟩ : ∃ p, x.regs tb = p := ⟨_, rfl⟩
  rw [hPY] at hY
  rw [hPZ] at hZ
  rw [hPT] at hP
  rw [hPT'] at hP'
  rw [hPA] at hA
  have fz : ∀ c, c ≤ 21 → Fits w (f + c) := fun c hc => hfit.of_le (by omega)
  have fp : ∀ c, c ≤ 3 → Fits w (PC + c) := fun c hc => hfit.of_le (by omega)
  have p1 := fp 1 (by omega)
  have p2 : Fits w (PC + 1 + 1) := fp 2 (by omega)
  have p3 : Fits w (PC + 1 + 1 + 1) := fp 3 (by omega)
  have g1 : Fits w (f + 1) := fz 1 (by omega)
  have g2 : Fits w (f + 1 + 1) := fz 2 (by omega)
  have g3 : Fits w (f + 1 + 1 + 1) := fz 3 (by omega)
  have g4 : Fits w (f + 1 + 1 + 1 + 1) := fz 4 (by omega)
  have g5 : Fits w (f + 1 + 1 + 1 + 1 + 1) := fz 5 (by omega)
  have g6 : Fits w (f + 1 + 1 + 1 + 1 + 1 + 1) := fz 6 (by omega)
  have g7 : Fits w (f + 1 + 1 + 1 + 1 + 1 + 1 + 1) := fz 7 (by omega)
  have g8 : Fits w (f + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) := fz 8 (by omega)
  have g9 : Fits w (f + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) := fz 9 (by omega)
  have g10 : Fits w (f + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) := fz 10 (by omega)
  have g11 : Fits w (f + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) := fz 11 (by omega)
  have g12 : Fits w (f + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) := fz 12 (by omega)
  have g13 : Fits w (f + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) := fz 13 (by omega)
  have g14 : Fits w (f + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) :=
    fz 14 (by omega)
  have g15 : Fits w (f + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) :=
    fz 15 (by omega)
  have g16 : Fits w (f + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) :=
    fz 16 (by omega)
  have g17 : Fits w (f + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) :=
    fz 17 (by omega)
  have g18 : Fits w (f + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) :=
    fz 18 (by omega)
  have g19 : Fits w
      (f + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) :=
    fz 19 (by omega)
  have g20 : Fits w
      (f + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) :=
    fz 20 (by omega)
  have g21 : Fits w
      (f + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) :=
    fz 21 (by omega)
  unfold finRec
  wram_exec [hPC, hd, c₁, c₀, hf, hPY, hPZ, hPT, hPT', hPA]
  refine ⟨?_, by wram_simp, by wram_simp, fun c hc => by wram_simp, fun j a₁ a₂ a₃ a₄ a₅ a₆ a₇
    a₈ a₉ a₁₀ => by wram_simp⟩
  wram_simp
  exact asmTabAt_of_cells (m₀ := x.mem) (fun c hc => by
      simp (disch := omega) only [Function.update_of_ne]) hC hY hZ hP hP' hA
    (by cell_tac)
    (by cell_tac)
    (by cell_tac)
    (by cell_tac)
    (by cell_tac)
    (by cell_tac)
    (by cell_tac)
    (by cell_tac)
    (by cell_tac)
    (by cell_tac)
    (by cell_tac)
    (by cell_tac)
    (by cell_tac)
    (by cell_tac)
    (by cell_tac)
    (by cell_tac)
    (by cell_tac)
    (by cell_tac)
    (by cell_tac)
    (by cell_tac)
    (by cell_tac)

/-- **The last phase of Step 4**: the table array (`tab1`), the relabeled target labels
(`bwd1`), the instance (`finRec`), Lemma 18 (`asm1`), and on a nonempty answer the rebase to
`spanBasis X` (`reb1`); then the record `[1, →answer]`. The frame fields are read from `pfr`. -/
def fin : Code .standard (zone K + 64) := ram[
  ta ← pfr + cOne; py1 ← *ta; ta ← ta + cOne; py2 ← *ta; ta ← ta + cOne; pt1 ← *ta;
  ta ← ta + cOne; pt2 ← *ta; ta ← ta + cOne; ps1 ← *ta;
  ⟪tab1 K⟫; tb ← ao;
  ⟪bwd1 K⟫; tc ← ao;
  ⟪finRec K⟫;
  ⟪asm1 K⟫;
  ta ← *ao;
  if ta = cZero then [ pfin ← ao ] else [ ta ← ao + cOne; ab ← *ta; ⟪reb1 K⟫; pfin ← ao ];
  res ← frontier; *res ← cOne; ta ← res + cOne; *ta ← pfin; frontier ← ta + cOne ]

set_option maxHeartbeats 8000000 in
/-- **The last phase on the word RAM**: `fin` writes `done (step4CoFinish …)` for the table
`tbl.reverse`, within `finTime` instructions and cells. -/
theorem fin_exec {R : CoRep n n'} {G : Matrix (Fin n) (Fin n) ℚ}
    {G' : Matrix (Fin n') (Fin n') ℚ} (hR : Compat R G G') {σ : Type} (S : MemRep σ) {w : ℕ}
    (hw : 2 ≤ w) (x : Data (zone K + 64)) {f : ℕ} {fr : Step4CoFrame n n'} {C : CosetF n n'}
    {tbl : Step4CoTable n n'} (hG : G.PosDef) (hG' : G'.PosDef)
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (c₀ : x.regs cZero = 0) (c₁ : x.regs cOne = 1)
    (hpg : MatAt w x.mem (x.regs pg1) G f) (hpg' : MatAt w x.mem (x.regs pg2) G' f)
    (hfr : FrameAt (LatticeCoW.hermiteOf O) G G' w x.mem (x.regs pfr) fr f)
    (hC : CosetAt w x.mem (x.regs pc) C f) (htb : TblAt w x.mem (x.regs hd) tbl f)
    (hcnt : x.regs cnt = tbl.length) (hfit : Fits w (f + finTime K w G G' fr C tbl.reverse)) :
    ∃ y, ExecWithin w (fin K) x y (finTime K w G G' fr C tbl.reverse) ∧
      YieldAt R S w y.mem (y.regs res)
        (.done (step4CoFinish BS PF MO (LatticeCoW.hermiteOf O) G G' fr C tbl.reverse))
        (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + finTime K w G G' fr C tbl.reverse ∧
      (∀ c < f, y.mem c = x.mem c) ∧ ∀ j ∈ keepF K, y.regs j = x.regs j := by
  set HO := LatticeCoW.hermiteOf O with hHO
  set tb' := tbl.reverse with htb'
  have hlen' : tb'.length = tbl.length := List.length_reverse
  set T := step4Tab G G' fr.X fr.X' fr.Eb fr.Eb' C tb' with hTdef
  obtain ⟨RA, hRA⟩ : ∃ e, (match finAns BS PF MO O G G' fr C tb' with
      | none => 0 | some A => rebCostL A (spanBasis HO fr.X)) = e := ⟨_, rfl⟩
  have hT : finTime K w G G' fr C tb' = DichotomyW.ChainToArray.time tb'.length + tb'.length +
      22 + bwdCost C (labelsF G' fr.Eb' fr.X') + K.A.time w G G' C.d T + 20 + RA + 100 := by
    rw [← hRA]; rfl
  have hfits : ∀ v, v ≤ f + finTime K w G G' fr C tb' → Fits w v := fun v hv => hfit.of_le hv
  have hct : DichotomyW.ChainToArray.time tbl.length = DichotomyW.ChainToArray.time tb'.length := by
    rw [hlen']
  obtain ⟨PF₀, hPF₀⟩ : ∃ p, x.regs pfr = p := ⟨_, rfl⟩
  rw [hPF₀] at hfr
  have hfr' := hfr
  obtain ⟨hp5, -, hY, hY', hP, hP', hS⟩ := hfr'
  have fp : ∀ c, c ≤ 5 → Fits w (PF₀ + c) := fun c hc => hfits _ (by omega)
  have p1 : Fits w (PF₀ + 1) := fp 1 (by omega)
  have p2 : Fits w (PF₀ + 1 + 1) := fp 2 (by omega)
  have p3 : Fits w (PF₀ + 1 + 1 + 1) := fp 3 (by omega)
  have p4 : Fits w (PF₀ + 1 + 1 + 1 + 1) := fp 4 (by omega)
  have p5 : Fits w (PF₀ + 1 + 1 + 1 + 1 + 1) := fp 5 (by omega)
  have keep : ∀ j : Fin (zone K + 64), j ∈ keepF K → zone K ≤ (j : ℕ) ∧ j ≠ ta ∧ j ≠ py1 ∧
      j ≠ py2 ∧ j ≠ pt1 ∧ j ≠ pt2 ∧ j ≠ ps1 ∧ j ≠ ao ∧ j ≠ tb ∧ j ≠ tc ∧ j ≠ frontier ∧ j ≠ l1 ∧
      j ≠ pF1 ∧ j ≠ pF2 ∧ j ≠ po1 ∧ j ≠ pr1 ∧ j ≠ pr2 ∧ j ≠ po2 ∧ j ≠ ab ∧ j ≠ pfin ∧ j ≠ res := by
    intro j hj
    simp only [keepF, List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  unfold fin
  -- 0. the frame fields
  wram_exec [hPF₀, c₁]
  refine WP.name fun x₀ hx₀ => ?_
  have em₀ : x₀.mem = x.mem := by subst hx₀; rfl
  have e₀ : ∀ j : Fin (zone K + 64), j ≠ ta → j ≠ py1 → j ≠ py2 → j ≠ pt1 → j ≠ pt2 →
      j ≠ ps1 → x₀.regs j = x.regs j := by
    intro j a₁ a₂ a₃ a₄ a₅ a₆; subst hx₀; wram_simp
  have v₀ : x₀.regs py1 = x.mem (PF₀ + 1) ∧ x₀.regs py2 = x.mem (PF₀ + 2) ∧
      x₀.regs pt1 = x.mem (PF₀ + 3) ∧ x₀.regs pt2 = x.mem (PF₀ + 4) ∧
      x₀.regs ps1 = x.mem (PF₀ + 5) := by
    subst hx₀; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> wram_simp [hPF₀]
  obtain ⟨v₁, v₂, v₃, v₄, v₅⟩ := v₀
  have b₀ : ∀ j ∈ [beta, half, frontier, cZero, cOne, hd, cnt, pc, pg1, pg2, env],
      x₀.regs j = x.regs j := by
    intro j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact e₀ _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  -- 1. the table array
  have q₁ : x₀.regs frontier = f := by rw [b₀ frontier (by simp)]; exact hf
  have q₂ : x₀.regs cOne = 1 := by rw [b₀ cOne (by simp)]; exact c₁
  have q₃ : x₀.regs cnt = tbl.length := by rw [b₀ cnt (by simp)]; exact hcnt
  have q₄ : TblAt w x₀.mem (x₀.regs hd) tbl f := by rw [b₀ hd (by simp), em₀]; exact htb
  have q₅ : Fits w (f + tbl.length + 2) := hfits _ (by omega)
  wram_call (tab1_exec K x₀ (tbl := tbl) q₁ q₂ q₃ q₄ q₅) with y₁ ⟨hA₁, hfr₁, hm₁, hk₁⟩
  set F₁ := f + 1 + tbl.length with hF₁
  rw [hfr₁] at hA₁
  have hm₁' : ∀ c < f, y₁.mem c = x.mem c := fun c hc => by rw [hm₁ c hc, em₀]
  have k₁ : ∀ j : Fin (zone K + 64), zone K ≤ (j : ℕ) → j ≠ ao → j ≠ frontier →
      y₁.regs j = x₀.regs j := hk₁
  obtain ⟨PA, hPA⟩ : ∃ p, y₁.regs ao = p := ⟨_, rfl⟩
  rw [hPA] at hA₁
  -- 2. the relabeled target labels
  wram_exec [hPA]
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
  have e₂ : ∀ j : Fin (zone K + 64), j ≠ tb → x₂.regs j = y₁.regs j := by
    intro j hj; subst hx₂; wram_simp
  have x₂tb : x₂.regs tb = PA := by subst hx₂; wram_simp [hPA]
  have r₂ : ∀ j : Fin (zone K + 64), zone K ≤ (j : ℕ) → j ≠ ao → j ≠ frontier → j ≠ tb →
      x₂.regs j = x₀.regs j := fun j hj a₁ a₂ a₃ => by rw [e₂ j a₃, k₁ j hj a₁ a₂]
  have q₆ : x₂.regs beta = radix w := by
    rw [r₂ beta (by simp) (by simp) (by simp) (by simp), b₀ beta (by simp)]; exact hbeta
  have q₇ : x₂.regs half = w / 2 := by
    rw [r₂ half (by simp) (by simp) (by simp) (by simp), b₀ half (by simp)]; exact hhalf
  have q₈ : x₂.regs frontier = F₁ := by rw [e₂ frontier (by simp), hfr₁]
  have q₉ : CosetAt w x₂.mem (x₂.regs pc) C F₁ := by
    rw [r₂ pc (by simp) (by simp) (by simp) (by simp), b₀ pc (by simp), em₂]
    exact (hC.mono_mem hm₁').mono (by omega)
  have q₁₀ : VecListAt w x₂.mem (x₂.regs py2) (labelsF G' fr.Eb' fr.X').get F₁ := by
    rw [r₂ py2 (by simp) (by simp) (by simp) (by simp), v₂, em₂]
    exact Proj.vecListAt_mono (hY'.mono_mem hm₁') (by omega)
  have q₁₁ : Fits w (F₁ + bwdCost C (labelsF G' fr.Eb' fr.X')) := hfits _ (by omega)
  wram_call (bwd1_exec K hw x₂ q₆ q₇ q₈ q₉ q₁₀ q₁₁) with y₂ ⟨hZ₂, hF0₂, hF1₂, hm₂, hk₂⟩
  obtain ⟨F₂, hF₂⟩ : ∃ F, y₂.regs frontier = F := ⟨_, rfl⟩
  rw [hF₂] at hZ₂ hF0₂ hF1₂
  obtain ⟨PZ, hPZ⟩ : ∃ p, y₂.regs ao = p := ⟨_, rfl⟩
  rw [hPZ] at hZ₂
  have hm₂' : ∀ c < F₁, y₂.mem c = x₂.mem c := hm₂
  have k₂ : ∀ j : Fin (zone K + 64), zone K ≤ (j : ℕ) → j ≠ ao → j ≠ frontier →
      y₂.regs j = x₂.regs j := hk₂
  -- 3. the records of the instance
  wram_exec [hPZ]
  refine WP.name fun x₃ hx₃ => ?_
  have em₃ : x₃.mem = y₂.mem := by subst hx₃; rfl
  have e₃ : ∀ j : Fin (zone K + 64), j ≠ tc → x₃.regs j = y₂.regs j := by
    intro j hj; subst hx₃; wram_simp
  have x₃tc : x₃.regs tc = PZ := by subst hx₃; wram_simp [hPZ]
  have r₃ : ∀ j : Fin (zone K + 64), zone K ≤ (j : ℕ) → j ≠ ao → j ≠ frontier → j ≠ tb →
      j ≠ tc → x₃.regs j = x₀.regs j := fun j hj a₁ a₂ a₃ a₄ => by
    rw [e₃ j a₄, k₂ j hj a₁ a₂, r₂ j hj a₁ a₂ a₃]
  have m₃x : ∀ c < f, x₃.mem c = x.mem c := fun c hc => by
    rw [em₃, hm₂' c (by omega), em₂, hm₁' c hc]
  have m₃₁ : ∀ c < F₁, x₃.mem c = y₁.mem c := fun c hc => by rw [em₃, hm₂' c hc, em₂]
  have s₁ : x₃.regs frontier = F₂ := by rw [e₃ frontier (by simp), hF₂]
  have s₂ : x₃.regs cZero = 0 := by
    rw [r₃ cZero (by simp) (by simp) (by simp) (by simp) (by simp), b₀ cZero (by simp)]
    exact c₀
  have s₃ : x₃.regs cOne = 1 := by
    rw [r₃ cOne (by simp) (by simp) (by simp) (by simp) (by simp), b₀ cOne (by simp)]
    exact c₁
  have s₄ : CosetAt w x₃.mem (x₃.regs pc) C F₂ := by
    rw [r₃ pc (by simp) (by simp) (by simp) (by simp) (by simp), b₀ pc (by simp)]
    exact (hC.mono_mem m₃x).mono (by omega)
  have s₅ : VecListAt w x₃.mem (x₃.regs py1) (labelsF G fr.Eb fr.X).get F₂ := by
    rw [r₃ py1 (by simp) (by simp) (by simp) (by simp) (by simp), v₁]
    exact Proj.vecListAt_mono (hY.mono_mem m₃x) (by omega)
  have s₆ : VecListAt w x₃.mem (x₃.regs tc) ((labelsF G' fr.Eb' fr.X').map (step4BwdF C)).get
      F₂ := by rw [x₃tc, em₃]; exact hZ₂
  have s₇ : PieceTabAt w x₃.mem (x₃.regs pt1) (pieceTab G fr.Eb fr.X) F₂ := by
    rw [r₃ pt1 (by simp) (by simp) (by simp) (by simp) (by simp), v₃]
    exact (hP.mono_mem m₃x).mono (by omega)
  have s₈ : PieceTabAt w x₃.mem (x₃.regs pt2) (pieceTab G' fr.Eb' fr.X') F₂ := by
    rw [r₃ pt2 (by simp) (by simp) (by simp) (by simp) (by simp), v₄]
    exact (hP'.mono_mem m₃x).mono (by omega)
  have s₉ : PairTabAt w x₃.mem (x₃.regs tb) tbl.reverse F₂ := by
    rw [e₃ tb (by simp), k₂ tb (by simp) (by simp) (by simp), x₂tb]
    exact (hA₁.mono_mem m₃₁).mono hF0₂
  have s₁₀ : Fits w (F₂ + 22) := hfits _ (by omega)
  wram_call (finRec_exec K (G := G) (G' := G') (fr := fr) x₃ s₁ s₂ s₃ s₄ s₅ s₆ s₇ s₈ s₉ s₁₀)
    with y₄ ⟨hT₄, hl₄, hfr₄, hm₄, hk₄⟩
  set F₄ := F₂ + 21 with hF₄
  rw [hfr₄] at hT₄
  have r₄ : ∀ j : Fin (zone K + 64), zone K ≤ (j : ℕ) → j ≠ ao → j ≠ frontier → j ≠ tb →
      j ≠ tc → j ≠ l1 → j ≠ ta → j ≠ pF1 → j ≠ pF2 → j ≠ po1 → j ≠ pr1 → j ≠ pr2 → j ≠ po2 →
      j ≠ ab → y₄.regs j = x₀.regs j :=
    fun j hj a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃ => by
      rw [hk₄ j a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃ a₂, r₃ j hj a₁ a₂ a₃ a₄]
  have m₄x : ∀ c < f, y₄.mem c = x.mem c := fun c hc => by rw [hm₄ c (by omega), m₃x c hc]
  -- 4. Lemma 18
  have t₁ : y₄.regs beta = radix w := by
    rw [r₄ beta (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), b₀ beta (by simp)]
    exact hbeta
  have t₂ : y₄.regs half = w / 2 := by
    rw [r₄ half (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), b₀ half (by simp)]
    exact hhalf
  have t₃ : MatAt w y₄.mem (y₄.regs pg1) G F₄ := by
    rw [r₄ pg1 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), b₀ pg1 (by simp)]
    exact RatVec.matAt_mono (hpg.mono_mem m₄x) (by omega)
  have t₄ : MatAt w y₄.mem (y₄.regs pg2) G' F₄ := by
    rw [r₄ pg2 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), b₀ pg2 (by simp)]
    exact RatVec.matAt_mono (hpg'.mono_mem m₄x) (by omega)
  have t₅ : Fits w (F₄ + K.A.time w G G' C.d T + 20) := hfits _ (by omega)
  wram_exec
  wram_call (asm1_exec K hw y₄ (fuel := C.d) (T := T) hG hG' t₁ t₂ hfr₄ t₃ t₄ hT₄ hl₄ t₅)
    with y₅ ⟨hO₅, hF0₅, hF1₅, hm₅, hk₅⟩
  obtain ⟨F₅, hF₅⟩ : ∃ F, y₅.regs frontier = F := ⟨_, rfl⟩
  rw [hF₅] at hO₅ hF0₅ hF1₅
  obtain ⟨PO, hPO⟩ : ∃ p, y₅.regs ao = p := ⟨_, rfl⟩
  rw [hPO] at hO₅
  have r₅ : ∀ j : Fin (zone K + 64), zone K ≤ (j : ℕ) → j ≠ ao → j ≠ frontier → j ≠ tb →
      j ≠ tc → j ≠ l1 → j ≠ ta → j ≠ pF1 → j ≠ pF2 → j ≠ po1 → j ≠ pr1 → j ≠ pr2 → j ≠ po2 →
      j ≠ ab → y₅.regs j = x₀.regs j :=
    fun j hj a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃ => by
      rw [hk₅ j hj a₁ a₂, r₄ j hj a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃]
  have m₅x : ∀ c < f, y₅.mem c = x.mem c := fun c hc => by rw [hm₅ c (by omega), m₄x c hc]
  have u₀ : y₅.regs cZero = 0 := by
    rw [r₅ cZero (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), b₀ cZero (by simp)]
    exact c₀
  have u₁ : y₅.regs cOne = 1 := by
    rw [r₅ cOne (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), b₀ cOne (by simp)]
    exact c₁
  have hans : step4CoFinish BS PF MO HO G G' fr C tb' =
      (finAns BS PF MO O G G' fr C tb').bind fun A => A.rebaseList (spanBasis HO fr.X) :=
    step4CoFinish_eq_assemblyTabF BS PF MO HO G G' fr C tb'
  have keepEnd : ∀ j ∈ keepF K, ∀ y : Data (zone K + 64), (∀ q : Fin (zone K + 64),
      zone K ≤ (q : ℕ) → q ≠ ao → q ≠ frontier → q ≠ tb → q ≠ tc → q ≠ l1 → q ≠ ta → q ≠ pF1 →
      q ≠ pF2 → q ≠ po1 → q ≠ pr1 → q ≠ pr2 → q ≠ po2 → q ≠ ab → q ≠ pfin → q ≠ res →
      y.regs q = x₀.regs q) → y.regs j = x.regs j := by
    intro j hj y hy
    obtain ⟨h₀, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, h₁₃, h₁₄, h₁₅, h₁₆, h₁₇,
      h₁₈, h₁₉, h₂₀⟩ := keep j hj
    rw [hy j h₀ h₇ h₁₀ h₈ h₉ h₁₁ h₁ h₁₂ h₁₃ h₁₄ h₁₅ h₁₆ h₁₇ h₁₈ h₁₉ h₂₀]
    exact e₀ j h₁ h₂ h₃ h₄ h₅ h₆
  change OptCosetAt w y₅.mem PO (finAns BS PF MO O G G' fr C tb') F₅ at hO₅
  cases hA : finAns BS PF MO O G G' fr C tb' with
  | none =>
    rw [hA] at hO₅ hRA
    rw [hA] at hans
    rw [hans]
    have hO₅' := hO₅
    obtain ⟨hpo, hpo0⟩ := hO₅'
    have g₁ : Fits w (F₅ + 1) := hfits _ (by omega)
    have g₂ : Fits w (F₅ + 1 + 1) := hfits _ (by omega)
    wram_exec [hPO, hpo0, u₀, u₁, hF₅]
    refine ⟨?_, by wram_simp; omega, by wram_simp; rw [hT]; omega,
      fun c hc => by wram_simp; exact m₅x c hc, fun j hj => ?_⟩
    · wram_simp
      refine ⟨by omega, by simp (disch := omega) only [Function.update_of_ne, Function.update_self],
        ?_⟩
      rw [Function.update_self]
      exact hR.ans_mk ((OptCosetAt.mono_mem hO₅ fun c hc => by
        simp (disch := omega) only [Function.update_of_ne]).mono (by omega))
    · refine keepEnd j hj _ fun q hq a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃ a₁₄ a₁₅ => ?_
      wram_simp
      exact r₅ q hq a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃
  | some A =>
    rw [hA] at hO₅ hRA
    have hRA' : rebCostL A (spanBasis HO fr.X) = RA := hRA
    rw [hA] at hans
    rw [hans]
    obtain ⟨hpo, hpo1, hCA⟩ := hO₅
    have hpo1' : y₅.mem PO ≠ 0 := by rw [hpo1]; omega
    have g₀ : Fits w (PO + 1) := hfits _ (by omega)
    wram_exec [hPO, hpo1', u₀, u₁]
    refine WP.name fun x₆ hx₆ => ?_
    have em₆ : x₆.mem = y₅.mem := by subst hx₆; rfl
    have e₆ : ∀ j : Fin (zone K + 64), j ≠ ta → j ≠ ab → x₆.regs j = y₅.regs j := by
      intro j a₁ a₂; subst hx₆; wram_simp
    have x₆ab : x₆.regs ab = y₅.mem (PO + 1) := by subst hx₆; wram_simp [hPO, u₁]
    have w₁ : x₆.regs beta = radix w := by
      rw [e₆ beta (by simp) (by simp), r₅ beta (by simp) (by simp) (by simp) (by simp)
        (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
        (by simp) (by simp), b₀ beta (by simp)]
      exact hbeta
    have w₂ : x₆.regs half = w / 2 := by
      rw [e₆ half (by simp) (by simp), r₅ half (by simp) (by simp) (by simp) (by simp)
        (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
        (by simp) (by simp), b₀ half (by simp)]
      exact hhalf
    have w₃ : x₆.regs frontier = F₅ := by rw [e₆ frontier (by simp) (by simp), hF₅]
    have w₄ : CosetAt w x₆.mem (x₆.regs ab) A F₅ := by rw [x₆ab, em₆]; exact hCA
    have w₅ : VecListAt w x₆.mem (x₆.regs ps1) (spanBasis HO fr.X).get F₅ := by
      rw [e₆ ps1 (by simp) (by simp), r₅ ps1 (by simp) (by simp) (by simp) (by simp) (by simp)
        (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
        (by simp), v₅, em₆]
      exact Proj.vecListAt_mono (hS.mono_mem m₅x) (by omega)
    have w₆ : Fits w (F₅ + rebCostL A (spanBasis HO fr.X)) := hfits _ (by omega)
    wram_call (reb1_exec K hw x₆ w₁ w₂ w₃ w₄ w₅ w₆) with y₇ ⟨hR₇, hF0₇, hF1₇, hm₇, hk₇⟩
    obtain ⟨F₇, hF₇⟩ : ∃ F, y₇.regs frontier = F := ⟨_, rfl⟩
    rw [hF₇] at hR₇ hF0₇ hF1₇
    obtain ⟨PR, hPR⟩ : ∃ p, y₇.regs ao = p := ⟨_, rfl⟩
    rw [hPR] at hR₇
    have u₇ : y₇.regs cOne = 1 := by
      rw [hk₇ cOne (by simp) (by simp) (by simp), e₆ cOne (by simp) (by simp), u₁]
    have g₁ : Fits w (F₇ + 1) := hfits _ (by omega)
    have g₂ : Fits w (F₇ + 1 + 1) := hfits _ (by omega)
    wram_exec [hPR, u₇, hF₇]
    refine ⟨?_, by wram_simp; omega, by wram_simp; rw [hT]; omega,
      fun c hc => by wram_simp; rw [hm₇ c (by omega), em₆]; exact m₅x c hc, fun j hj => ?_⟩
    · wram_simp
      refine ⟨by omega, by simp (disch := omega) only [Function.update_of_ne, Function.update_self],
        ?_⟩
      rw [Function.update_self]
      exact hR.ans_mk ((OptCosetAt.mono_mem hR₇ fun c hc => by
        simp (disch := omega) only [Function.update_of_ne]).mono (by omega))
    · refine keepEnd j hj _ fun q hq a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃ a₁₄ a₁₅ => ?_
      wram_simp
      rw [hk₇ q hq a₁ a₂, e₆ q a₆ a₁₃]
      exact r₅ q hq a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃

end Fin

/-! ### The table loop: one label pair -/


/-- **The outcome of a fiber comparison from its cells**: at `F` the shell request
`[1, D, →Y, →ρ, →Y', →ρ']`, at `F + 6` the state `[1, →fr, →C, →tbl, |tbl|, i, j, →o, →o']`, at
`F + 15` the record `[0, →req, →st]`. -/
theorem yieldAt_reqRec {R : CoRep n n'} {HO : HermiteOracle} {G : Matrix (Fin n) (Fin n) ℚ}
    {G' : Matrix (Fin n') (Fin n') ℚ} (hR : Compat R G G') {w : ℕ} {m m₀ : ℕ → ℕ}
    {F PY PR PY' PR' PF PC PH PO PO' i j : ℕ} {fr : Step4CoFrame n n'} {C : CosetF n n'}
    {tbl : Step4CoTable n n'} {q : Vec n × Vec n'} {rest : List (Vec n × Vec n')}
    (hm : ∀ c < F, m c = m₀ c)
    (e₀ : m F = 1) (e₁ : m (F + 1) = fr.D) (e₂ : m (F + 2) = PY) (e₃ : m (F + 3) = PR)
    (e₄ : m (F + 4) = PY') (e₅ : m (F + 5) = PR') (e₆ : m (F + 6) = 1) (e₇ : m (F + 7) = PF)
    (e₈ : m (F + 8) = PC) (e₉ : m (F + 9) = PH) (e₁₀ : m (F + 10) = tbl.length)
    (e₁₁ : m (F + 11) = i) (e₁₂ : m (F + 12) = j) (e₁₃ : m (F + 13) = PO)
    (e₁₄ : m (F + 14) = PO') (e₁₅ : m (F + 15) = 0) (e₁₆ : m (F + 16) = F)
    (e₁₇ : m (F + 17) = F + 6)
    (hY : VecListAt w m₀ PY (centeredF G (fiberF G fr.Eb fr.X q.1)).get F)
    (hR₁ : RatAt w m₀ PR (headRho2F G (centeredF G (fiberF G fr.Eb fr.X q.1))) F)
    (hY' : VecListAt w m₀ PY' (centeredF G' (fiberF G' fr.Eb' fr.X' q.2)).get F)
    (hR₂ : RatAt w m₀ PR' (headRho2F G' (centeredF G' (fiberF G' fr.Eb' fr.X' q.2))) F)
    (hfr : FrameAt HO G G' w m₀ PF fr F) (hC : CosetAt w m₀ PC C F) (htb : TblAt w m₀ PH tbl F)
    (hi : i < (labelsF G fr.Eb fr.X).length) (hj : j < (labelsF G' fr.Eb' fr.X').length)
    (hq : q :: rest = (step4CoPairs G G' fr).drop (i * (labelsF G' fr.Eb' fr.X').length + j))
    (ho : VecAt w m₀ PO (centerF G (fiberF G fr.Eb fr.X q.1)) F)
    (ho' : VecAt w m₀ PO' (centerF G' (fiberF G' fr.Eb' fr.X' q.2)) F) :
    YieldAt R (stateRep HO G G') w m (F + 15) (.call (step4CoShellReq G G' fr q)
      (.fiber fr C tbl q rest)) (F + 18) := by
  refine ⟨by omega, e₁₅, ?_, ?_⟩
  · rw [show F + 15 + 1 = F + 16 by omega, e₁₆]
    refine hR.req ⟨e₀, by omega, e₁, ?_, ?_, ?_, ?_⟩
    · rw [e₂]; exact Proj.vecListAt_mono (hY.mono_mem hm) (by omega)
    · rw [e₃]; exact (hR₁.mono_mem hm).mono (by omega)
    · rw [e₄]; exact Proj.vecListAt_mono (hY'.mono_mem hm) (by omega)
    · rw [e₅]; exact (hR₂.mono_mem hm).mono (by omega)
  · rw [show F + 15 + 2 = F + 17 by omega, e₁₇]
    refine ⟨by omega, e₆, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [show F + 6 + 1 = F + 7 by omega, e₇]; exact (hfr.mono_mem hm).mono (by omega)
    · rw [show F + 6 + 2 = F + 8 by omega, e₈]; exact (hC.mono_mem hm).mono (by omega)
    · rw [show F + 6 + 3 = F + 9 by omega, e₉]; exact TblAt.mono (by omega) (TblAt.mono_mem hm htb)
    · rw [show F + 6 + 4 = F + 10 by omega, e₁₀]
    · rw [show F + 6 + 5 = F + 11 by omega, e₁₁]; exact hi
    · rw [show F + 6 + 6 = F + 12 by omega, e₁₂]; exact hj
    · rw [show F + 6 + 5 = F + 11 by omega, show F + 6 + 6 = F + 12 by omega, e₁₁, e₁₂]; exact hq
    · rw [show F + 6 + 7 = F + 13 by omega, e₁₃]; exact RatVec.vecAt_mono (ho.mono_mem hm) (by omega)
    · rw [show F + 6 + 8 = F + 14 by omega, e₁₄]
      exact RatVec.vecAt_mono (ho'.mono_mem hm) (by omega)

/-! ### The table loop: bounds -/

/-- The bound of one label pair before its request or row: the loads and the tests of `R_D`. -/
def pairCost (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ)
    (fr : Step4CoFrame n n') (p : Vec n × Vec n') : ℕ :=
  rdCost G G' (fiberF G fr.Eb fr.X p.1) (fiberF G' fr.Eb' fr.X' p.2) + 30

/-- The bound of the shell request of a label pair: the two squared radii and the records. -/
def reqCost (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ)
    (fr : Step4CoFrame n n') (p : Vec n × Vec n') : ℕ :=
  formCost G ((centeredF G (fiberF G fr.Eb fr.X p.1)).headD 0) +
    formCost G' ((centeredF G' (fiberF G' fr.Eb' fr.X' p.2)).headD 0) + 80

/-- **The bound of the table loop** from the rows `tbl` (most recent first) and the label pairs
`rest` still to visit, following `step4CoAdvance`: per pair the tests of `R_D`, then either its
shell request (where the loop stops) or its empty row; with no pair left, the last phase. -/
def advTime (K : Codes BS PF MO O) (w : ℕ) (G : Matrix (Fin n) (Fin n) ℚ)
    (G' : Matrix (Fin n') (Fin n') ℚ) (fr : Step4CoFrame n n') (C : CosetF n n') :
    Step4CoTable n n' → List (Vec n × Vec n') → ℕ
  | tbl, [] => finTime K w G G' fr C tbl.reverse + 20
  | tbl, p :: rest => pairCost G G' fr p +
      if step4CoTest G G' fr p then reqCost G G' fr p + tbl.length
      else 60 + advTime K w G G' fr C ((p, none) :: tbl) rest

section AdvTime

variable (K : Codes BS PF MO O) (w : ℕ) (G : Matrix (Fin n) (Fin n) ℚ)
  (G' : Matrix (Fin n') (Fin n') ℚ) (fr : Step4CoFrame n n') (C : CosetF n n')

theorem advTime_nil (tbl : Step4CoTable n n') :
    advTime K w G G' fr C tbl [] = finTime K w G G' fr C tbl.reverse + 20 := rfl

theorem advTime_cons (tbl : Step4CoTable n n') (p : Vec n × Vec n')
    (rest : List (Vec n × Vec n')) :
    advTime K w G G' fr C tbl (p :: rest) = pairCost G G' fr p +
      if step4CoTest G G' fr p then reqCost G G' fr p + tbl.length
      else 60 + advTime K w G G' fr C ((p, none) :: tbl) rest := rfl

/-- The table loop is charged at least the number of rows already stored (the bound of the count
of rows on the word RAM). -/
theorem length_le_advTime :
    ∀ (rest : List (Vec n × Vec n')) (tbl : Step4CoTable n n'),
      tbl.length ≤ advTime K w G G' fr C tbl rest
  | [], tbl => by
    rw [advTime_nil]
    unfold finTime
    rw [List.length_reverse]
    omega
  | p :: rest, tbl => by
    rw [advTime_cons]
    by_cases ht : step4CoTest G G' fr p
    · rw [ite_eq_left ht]; omega
    · rw [ite_eq_right ht]
      have := length_le_advTime rest ((p, none) :: tbl)
      rw [List.length_cons] at this
      omega

end AdvTime

theorem step4CoAdvance_nil (BS : BalancedSplit) (PF : PointFilter) (MO : MembershipOracle)
    (HO : HermiteOracle) (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ)
    (fr : Step4CoFrame n n') (C : CosetF n n') (tbl : Step4CoTable n n') :
    step4CoAdvance BS PF MO HO G G' fr C tbl [] =
      .done (step4CoFinish BS PF MO HO G G' fr C tbl.reverse) := rfl

theorem step4CoAdvance_cons (BS : BalancedSplit) (PF : PointFilter) (MO : MembershipOracle)
    (HO : HermiteOracle) (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ)
    (fr : Step4CoFrame n n') (C : CosetF n n') (tbl : Step4CoTable n n') (p : Vec n × Vec n')
    (rest : List (Vec n × Vec n')) :
    step4CoAdvance BS PF MO HO G G' fr C tbl (p :: rest) =
      if step4CoTest G G' fr p then .call (step4CoShellReq G G' fr p) (.fiber fr C tbl p rest)
      else step4CoAdvance BS PF MO HO G G' fr C ((p, none) :: tbl) rest := rfl

/-! ### The table loop: invariants -/

/-- **The registers of the table loop**: the constants, the Gram matrices, the frame and its
fields (the block `D` in `dd`, the labels, the piece tables and the numbers of labels), the label
coset and the rows stored so far (a chain at `hd`, with its length in `cnt`), all below the
frontier. -/
structure LoopAt (K : Codes BS PF MO O) (G : Matrix (Fin n) (Fin n) ℚ)
    (G' : Matrix (Fin n') (Fin n') ℚ) (w : ℕ) (fr : Step4CoFrame n n') (C : CosetF n n')
    (tbl : Step4CoTable n n') (x : Data (zone K + 64)) : Prop where
  hbeta : x.regs beta = radix w
  hhalf : x.regs half = w / 2
  h0 : x.regs cZero = 0
  h1 : x.regs cOne = 1
  h2 : x.regs cTwo = 2
  hG : G.PosDef
  hG' : G'.PosDef
  hpg1 : MatAt w x.mem (x.regs pg1) G (x.regs frontier)
  hpg2 : MatAt w x.mem (x.regs pg2) G' (x.regs frontier)
  hpfr : FrameAt (LatticeCoW.hermiteOf O) G G' w x.mem (x.regs pfr) fr (x.regs frontier)
  hdd : x.regs dd = fr.D
  hpy1 : VecListAt w x.mem (x.regs py1) (labelsF G fr.Eb fr.X).get (x.regs frontier)
  hpy2 : VecListAt w x.mem (x.regs py2) (labelsF G' fr.Eb' fr.X').get (x.regs frontier)
  hpt1 : PieceTabAt w x.mem (x.regs pt1) (pieceTab G fr.Eb fr.X) (x.regs frontier)
  hpt2 : PieceTabAt w x.mem (x.regs pt2) (pieceTab G' fr.Eb' fr.X') (x.regs frontier)
  hlen1 : x.regs len1 = (labelsF G fr.Eb fr.X).length
  hlen2 : x.regs len2 = (labelsF G' fr.Eb' fr.X').length
  hpc : CosetAt w x.mem (x.regs pc) C (x.regs frontier)
  hhd : TblAt w x.mem (x.regs hd) tbl (x.regs frontier)
  hcnt : x.regs cnt = tbl.length

/-- The registers kept by the steps of the table loop: those of `keepF` and those of `LoopAt`
other than the rows. -/
abbrev loopRegs (K : Codes BS PF MO O) : List (Fin (zone K + 64)) :=
  [pa, pb, env, beta, half, cZero, cOne, cTwo, cThree, cFour, pg1, pg2, pfr, dd, py1, py2, pt1,
    pt2, len1, len2, pc]

/-- The kept registers are distinct from the registers the steps of the loop write. -/
theorem loopRegs_ne (K : Codes BS PF MO O) : ∀ j ∈ loopRegs K, zone K ≤ (j : ℕ) ∧ j ≠ ta ∧
    j ≠ tb ∧ j ≠ tc ∧ j ≠ pF1 ∧ j ≠ pF2 ∧ j ≠ flag ∧ j ≠ po1 ∧ j ≠ po2 ∧ j ≠ pc1 ∧ j ≠ pc2 ∧
    j ≠ pfin ∧ j ≠ pent ∧ j ≠ hd ∧ j ≠ cnt ∧ j ≠ ii ∧ j ≠ jj ∧ j ≠ frontier ∧ j ≠ ag ∧ j ≠ ab ∧
    j ≠ aw ∧ j ≠ ao ∧ j ≠ pr1 ∧ j ≠ pr2 ∧ j ≠ preq ∧ j ≠ pst ∧ j ≠ res ∧ j ≠ go ∧ j ≠ pans ∧
    j ≠ pfo := by
  intro j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

/-- The registers of `keepF` are kept by the steps of the loop. -/
theorem mem_loopRegs_of_keepF (K : Codes BS PF MO O) : ∀ j ∈ keepF K, j ∈ loopRegs K := by
  intro j hj
  simp only [keepF, List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

/-- The registers of `keepF` are distinct from the registers the resumption loads. -/
theorem keepF_ne (K : Codes BS PF MO O) : ∀ j ∈ keepF K, j ≠ pg1 ∧ j ≠ pg2 ∧ j ≠ pfr ∧
    j ≠ dd ∧ j ≠ py1 ∧ j ≠ py2 ∧ j ≠ pt1 ∧ j ≠ pt2 ∧ j ≠ len1 ∧ j ≠ len2 ∧ j ≠ pc ∧ j ≠ ta ∧
    j ≠ tb ∧ j ≠ tc ∧ j ≠ hd ∧ j ≠ cnt ∧ j ≠ ii ∧ j ≠ jj ∧ j ≠ po1 ∧ j ≠ po2 ∧ j ≠ pans ∧
    j ≠ ao ∧ j ≠ pfin ∧ j ≠ pent ∧ j ≠ frontier ∧ j ≠ ab ∧ j ≠ aw ∧ j ≠ pfo ∧ j ≠ res ∧
    j ≠ go := by
  intro j hj
  simp only [keepF, List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

/-- **Moving the loop registers**: kept registers, memory unchanged below the old frontier and a
larger frontier keep `LoopAt`, for the rows given at the new state. -/
theorem LoopAt.transfer {K : Codes BS PF MO O} {G : Matrix (Fin n) (Fin n) ℚ}
    {G' : Matrix (Fin n') (Fin n') ℚ} {w : ℕ} {fr : Step4CoFrame n n'} {C : CosetF n n'}
    {tbl tbl' : Step4CoTable n n'} {x y : Data (zone K + 64)} (h : LoopAt K G G' w fr C tbl x)
    (hr : ∀ j ∈ loopRegs K, y.regs j = x.regs j)
    (hm : ∀ c < x.regs frontier, y.mem c = x.mem c) (hf : x.regs frontier ≤ y.regs frontier)
    (hhd : TblAt w y.mem (y.regs hd) tbl' (y.regs frontier)) (hcnt : y.regs cnt = tbl'.length) :
    LoopAt K G G' w fr C tbl' y where
  hbeta := by rw [hr beta (by simp)]; exact h.hbeta
  hhalf := by rw [hr half (by simp)]; exact h.hhalf
  h0 := by rw [hr cZero (by simp)]; exact h.h0
  h1 := by rw [hr cOne (by simp)]; exact h.h1
  h2 := by rw [hr cTwo (by simp)]; exact h.h2
  hG := h.hG
  hG' := h.hG'
  hpg1 := by rw [hr pg1 (by simp)]; exact RatVec.matAt_mono (h.hpg1.mono_mem hm) hf
  hpg2 := by rw [hr pg2 (by simp)]; exact RatVec.matAt_mono (h.hpg2.mono_mem hm) hf
  hpfr := by rw [hr pfr (by simp)]; exact (h.hpfr.mono_mem hm).mono hf
  hdd := by rw [hr dd (by simp)]; exact h.hdd
  hpy1 := by rw [hr py1 (by simp)]; exact Proj.vecListAt_mono (h.hpy1.mono_mem hm) hf
  hpy2 := by rw [hr py2 (by simp)]; exact Proj.vecListAt_mono (h.hpy2.mono_mem hm) hf
  hpt1 := by rw [hr pt1 (by simp)]; exact (h.hpt1.mono_mem hm).mono hf
  hpt2 := by rw [hr pt2 (by simp)]; exact (h.hpt2.mono_mem hm).mono hf
  hlen1 := by rw [hr len1 (by simp)]; exact h.hlen1
  hlen2 := by rw [hr len2 (by simp)]; exact h.hlen2
  hpc := by rw [hr pc (by simp)]; exact (h.hpc.mono_mem hm).mono hf
  hhd := hhd
  hcnt := hcnt

/-- `LoopAt.transfer` with the rows kept. -/
theorem LoopAt.transfer_same {K : Codes BS PF MO O} {G : Matrix (Fin n) (Fin n) ℚ}
    {G' : Matrix (Fin n') (Fin n') ℚ} {w : ℕ} {fr : Step4CoFrame n n'} {C : CosetF n n'}
    {tbl : Step4CoTable n n'} {x y : Data (zone K + 64)} (h : LoopAt K G G' w fr C tbl x)
    (hr : ∀ j ∈ loopRegs K, y.regs j = x.regs j) (hhd : y.regs hd = x.regs hd)
    (hcnt : y.regs cnt = x.regs cnt) (hm : ∀ c < x.regs frontier, y.mem c = x.mem c)
    (hf : x.regs frontier ≤ y.regs frontier) : LoopAt K G G' w fr C tbl y :=
  h.transfer hr hm hf (by rw [hhd]; exact TblAt.mono hf (TblAt.mono_mem hm h.hhd))
    (by rw [hcnt]; exact h.hcnt)

/-- **The index invariant of the table loop** at `(i, j)`: `rest` is the suffix of the label
pairs from the index `i |Y'| + j`, with `i ≤ |Y|`, `j < |Y'|` or `j = 0`, and `j = 0` once
`i = |Y|`. -/
def IdxAt (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ)
    (fr : Step4CoFrame n n') (rest : List (Vec n × Vec n')) (i j : ℕ) : Prop :=
  i ≤ (labelsF G fr.Eb fr.X).length ∧ (j < (labelsF G' fr.Eb' fr.X').length ∨ j = 0) ∧
    (i = (labelsF G fr.Eb fr.X).length → j = 0) ∧
    rest = (step4CoPairs G G' fr).drop (i * (labelsF G' fr.Eb' fr.X').length + j)

section Idx

variable {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ}
  {fr : Step4CoFrame n n'}

/-- Inside the index range, the pair at the index is `(Y[i], Y'[j])`. -/
theorem IdxAt.cons {rest : List (Vec n × Vec n')} {i j : ℕ} (h : IdxAt G G' fr rest i j)
    (hi : i < (labelsF G fr.Eb fr.X).length) (hj : j < (labelsF G' fr.Eb' fr.X').length) :
    rest = ((labelsF G fr.Eb fr.X)[i], (labelsF G' fr.Eb' fr.X')[j]) ::
      (step4CoPairs G G' fr).drop (i * (labelsF G' fr.Eb' fr.X').length + j + 1) := by
  rw [h.2.2.2, step4CoPairs_eq]
  exact drop_pairsOf _ _ hi hj

/-- Outside the index range, no pair is left. -/
theorem IdxAt.nil {rest : List (Vec n × Vec n')} {i j : ℕ} (h : IdxAt G G' fr rest i j)
    (hc : ¬ (i < (labelsF G fr.Eb fr.X).length ∧ j < (labelsF G' fr.Eb' fr.X').length)) :
    rest = [] := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h
  rw [h₄, step4CoPairs_eq]
  apply drop_pairsOf_eq_nil
  by_cases hi : i < (labelsF G fr.Eb fr.X).length
  · have hj : ¬ j < (labelsF G' fr.Eb' fr.X').length := fun hj => hc ⟨hi, hj⟩
    have hj0 : j = 0 := h₂.resolve_left hj
    have hl : (labelsF G' fr.Eb' fr.X').length = 0 := by omega
    rw [hl, Nat.mul_zero]
    exact Nat.zero_le _
  · have hi' : i = (labelsF G fr.Eb fr.X).length := by omega
    rw [← hi']
    exact Nat.le_add_right _ _

/-- **The next index pair**: `(i, j + 1)`, or `(i + 1, 0)` at the end of a row of pairs. -/
theorem idxAt_next {i j : ℕ} (hi : i < (labelsF G fr.Eb fr.X).length)
    (hj : j < (labelsF G' fr.Eb' fr.X').length) :
    IdxAt G G' fr ((step4CoPairs G G' fr).drop (i * (labelsF G' fr.Eb' fr.X').length + j + 1))
      (if j + 1 < (labelsF G' fr.Eb' fr.X').length then i else i + 1)
      (if j + 1 < (labelsF G' fr.Eb' fr.X').length then j + 1 else 0) := by
  by_cases h : j + 1 < (labelsF G' fr.Eb' fr.X').length
  · rw [ite_eq_left h, ite_eq_left h]
    exact ⟨by omega, Or.inl h, fun e => by omega, by rw [Nat.add_assoc]⟩
  · rw [ite_eq_right h, ite_eq_right h]
    have hl : (labelsF G' fr.Eb' fr.X').length = j + 1 := by omega
    refine ⟨by omega, Or.inr rfl, fun _ => rfl, ?_⟩
    rw [hl]
    congr 1
    ring

end Idx

/-- **A new row from its cells**: at `F` the row `[→y, →y', →C]` (pointers `P₁`, `P₂`, `P₃`), at
`F + 3` the node `[→row, →rest]` over the chain `H` of the earlier rows. -/
theorem tblAt_cons_of_cells {w : ℕ} {m m₀ : ℕ → ℕ} {F P₁ P₂ P₃ H : ℕ}
    {e : (Vec n × Vec n') × Option (CosetF n n')} {tbl : Step4CoTable n n'}
    (hm : ∀ c < F, m c = m₀ c) (e₀ : m F = P₁) (e₁ : m (F + 1) = P₂) (e₂ : m (F + 2) = P₃)
    (e₃ : m (F + 3) = F) (e₄ : m (F + 4) = H) (hy : VecAt w m₀ P₁ e.1.1 F)
    (hy' : VecAt w m₀ P₂ e.1.2 F) (hE : OptCosetAt w m₀ P₃ e.2 F) (htb : TblAt w m₀ H tbl F) :
    TblAt w m (F + 3) (e :: tbl) (F + 5) := by
  refine ⟨by omega, ?_, ?_⟩
  · rw [e₃]
    refine ⟨by omega, ?_, ?_, ?_⟩
    · rw [e₀]; exact RatVec.vecAt_mono (hy.mono_mem hm) (by omega)
    · rw [e₁]; exact RatVec.vecAt_mono (hy'.mono_mem hm) (by omega)
    · rw [e₂]; exact (hE.mono_mem hm).mono (by omega)
  · rw [show F + 3 + 1 = F + 4 by omega, e₄]
    exact TblAt.mono (by omega) (TblAt.mono_mem hm htb)

section Row

variable (K : Codes BS PF MO O)

/-- **One row**: the pointers to the labels `Y[i]`, `Y'[j]` (from `py1`, `py2`) and the answer at
`pfin` as a row at the frontier, the node `[→row, →hd]` after it (the new `hd`), one more row in
`cnt`, and the next index pair (`j + 1`, or `(i + 1, 0)` at the end of a row of pairs). -/
def rowStep : Code .standard (zone K + 64) := ram[
  ta ← py1 + cTwo; ta ← ta + ii; tb ← *ta;
  ta ← py2 + cTwo; ta ← ta + jj; tc ← *ta;
  pent ← frontier; *pent ← tb; ta ← pent + cOne; *ta ← tc; ta ← ta + cOne; *ta ← pfin;
  ta ← ta + cOne; *ta ← pent; tb ← ta + cOne; *tb ← hd; hd ← ta; frontier ← tb + cOne;
  cnt ← cnt + cOne; jj ← jj + cOne;
  if jj < len2 then [ ta ← ta ] else [ jj ← cZero; ii ← ii + cOne ] ]

set_option maxHeartbeats 4000000 in
/-- **One row on the word RAM**: `rowStep` stores the row `((Y[i], Y'[j]), e)` for the optional
coset `e` at `pfin`, within `30` instructions and `5` cells, and moves to the next index pair. -/
theorem rowStep_exec {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ} {w : ℕ}
    (x : Data (zone K + 64)) {fr : Step4CoFrame n n'} {C : CosetF n n'} {tbl : Step4CoTable n n'}
    {e : Option (CosetF n n')} {i j : ℕ} (hx : LoopAt K G G' w fr C tbl x) (hi : x.regs ii = i)
    (hj : x.regs jj = j) (hiY : i < (labelsF G fr.Eb fr.X).length)
    (hjY : j < (labelsF G' fr.Eb' fr.X').length)
    (he : OptCosetAt w x.mem (x.regs pfin) e (x.regs frontier))
    (hfit : Fits w (x.regs frontier + 5)) (hfit' : Fits w (tbl.length + 1)) :
    ∃ y, ExecWithin w (rowStep K) x y 30 ∧
      LoopAt K G G' w fr C
        ((((labelsF G fr.Eb fr.X)[i], (labelsF G' fr.Eb' fr.X')[j]), e) :: tbl) y ∧
      IdxAt G G' fr ((step4CoPairs G G' fr).drop (i * (labelsF G' fr.Eb' fr.X').length + j + 1))
        (y.regs ii) (y.regs jj) ∧
      y.regs frontier = x.regs frontier + 5 ∧ (∀ c < x.regs frontier, y.mem c = x.mem c) ∧
      ∀ k : Fin (zone K + 64), k ≠ ta → k ≠ tb → k ≠ tc → k ≠ pent → k ≠ hd → k ≠ frontier →
        k ≠ cnt → k ≠ jj → k ≠ ii → y.regs k = x.regs k := by
  set Y := labelsF G fr.Eb fr.X with hYdef
  set Y' := labelsF G' fr.Eb' fr.X' with hY'def
  obtain ⟨F, hF⟩ : ∃ F, x.regs frontier = F := ⟨_, rfl⟩
  obtain ⟨PY, hPY⟩ : ∃ p, x.regs py1 = p := ⟨_, rfl⟩
  obtain ⟨PY', hPY'⟩ : ∃ p, x.regs py2 = p := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ p, x.regs hd = p := ⟨_, rfl⟩
  obtain ⟨PE, hPE⟩ : ∃ p, x.regs pfin = p := ⟨_, rfl⟩
  have hY₀ := hx.hpy1
  have hY'₀ := hx.hpy2
  rw [hPY, hF] at hY₀
  rw [hPY', hF] at hY'₀
  rw [hPE, hF] at he
  have htb := hx.hhd
  rw [hH, hF] at htb
  have hl2 : x.regs len2 = Y'.length := hx.hlen2
  have c₁ : x.regs cOne = 1 := hx.h1
  have c₂ : x.regs cTwo = 2 := hx.h2
  have c₀ : x.regs cZero = 0 := hx.h0
  have hcnt : x.regs cnt = tbl.length := hx.hcnt
  rw [hF] at hfit
  obtain ⟨hYb, -, -, hYv⟩ := hY₀
  obtain ⟨hYb', -, -, hYv'⟩ := hY'₀
  have vY : VecAt w x.mem (x.mem (PY + 2 + i)) Y[i] F := hYv ⟨i, hiY⟩
  have vY' : VecAt w x.mem (x.mem (PY' + 2 + j)) Y'[j] F := hYv' ⟨j, hjY⟩
  have f₁ : Fits w (PY + 2) := hfit.of_le (by omega)
  have f₂ : Fits w (PY + 2 + i) := hfit.of_le (by omega)
  have f₃ : Fits w (PY' + 2) := hfit.of_le (by omega)
  have f₄ : Fits w (PY' + 2 + j) := hfit.of_le (by omega)
  have g₁ : Fits w (F + 1) := hfit.of_le (by omega)
  have g₂ : Fits w (F + 1 + 1) := hfit.of_le (by omega)
  have g₃ : Fits w (F + 1 + 1 + 1) := hfit.of_le (by omega)
  have g₄ : Fits w (F + 1 + 1 + 1 + 1) := hfit.of_le (by omega)
  have g₅ : Fits w (F + 1 + 1 + 1 + 1 + 1) := hfit.of_le (by omega)
  have fj : Fits w (j + 1) := hfit.of_le (by omega)
  have fi : Fits w (i + 1) := hfit.of_le (by omega)
  have hnx := idxAt_next (G := G) (G' := G') (fr := fr) hiY hjY
  unfold rowStep
  by_cases hj1 : j + 1 < Y'.length
  · rw [ite_eq_left hj1, ite_eq_left hj1] at hnx
    wram_exec [hPY, hPY', hi, hj, hF, hH, hPE, c₁, c₂, hcnt, hl2, hj1]
    refine ⟨LoopAt.transfer hx (fun k hk => ?_) (fun c hc => ?_) ?_ ?_ ?_, ?_, ?_,
      fun c hc => ?_, fun k a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ => by wram_simp⟩
    · obtain ⟨-, a₁, a₂, a₃, -, -, -, -, -, -, -, -, a₁₂, a₁₃, a₁₄, a₁₅, a₁₆, a₁₇, -⟩ :=
        loopRegs_ne K k hk
      wram_simp
    · rw [hF] at hc; wram_simp
    · wram_simp; omega
    · wram_simp
      exact tblAt_cons_of_cells (m₀ := x.mem) (fun c hc => by
          simp (disch := omega) only [Function.update_of_ne]) (by cell_tac) (by cell_tac)
        (by cell_tac) (by cell_tac) (by cell_tac) vY vY' he htb
    · wram_simp; rfl
    · wram_simp; rw [hi]; exact hnx
    · wram_simp; exact hF.symm
    · rw [hF] at hc; wram_simp
  · rw [ite_eq_right hj1, ite_eq_right hj1] at hnx
    wram_exec [hPY, hPY', hi, hj, hF, hH, hPE, c₁, c₂, c₀, hcnt, hl2, hj1]
    refine ⟨LoopAt.transfer hx (fun k hk => ?_) (fun c hc => ?_) ?_ ?_ ?_, ?_, ?_,
      fun c hc => ?_, fun k a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ => by wram_simp⟩
    · obtain ⟨-, a₁, a₂, a₃, -, -, -, -, -, -, -, -, a₁₂, a₁₃, a₁₄, a₁₅, a₁₆, a₁₇, -⟩ :=
        loopRegs_ne K k hk
      wram_simp
    · rw [hF] at hc; wram_simp
    · wram_simp; omega
    · wram_simp
      exact tblAt_cons_of_cells (m₀ := x.mem) (fun c hc => by
          simp (disch := omega) only [Function.update_of_ne]) (by cell_tac) (by cell_tac)
        (by cell_tac) (by cell_tac) (by cell_tac) vY vY' he htb
    · wram_simp; rfl
    · wram_simp; exact hnx
    · wram_simp; exact hF.symm
    · rw [hF] at hc; wram_simp

end Row

end Step4CoW

end SingleExponentialLIP.WordRAM
