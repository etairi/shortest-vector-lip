import ShortestVectorLIP.WordRAM.IQS.Specs

/-!
# [IQS18] on the word RAM: the contract of the main loop

The word-RAM implementation of the shrunk-subspace oracle `Algorithm.iqsShrunkSubspaceOracle` runs, on the zero-padded
square family `B = squarePad A` of the integer input `A`, the main loop of [IQS18] Thm. 1.5
(`ShrunkSubspace.ncCertificate` with the Bareiss finder and the constructive regularity lemma
`iqsRoundUpOpt MaxMinorFinder.bareiss`, [IQS18] Lemma 4.1). This module states the contract of that main loop as a
structure in the style of `Specs.lean`, so that the top program (`IqsTop*.lean`) can be written and verified before the
main loop exists; the final program instantiates it with the concrete code, so it stays one fixed program. It proves no
numbered lemma of the paper.

* `MainLoopSpec`: a program of `704` registers that computes the optional state
  `ncCertificate MaxMinorFinder.bareiss (iqsRoundUpOpt MaxMinorFinder.bareiss) (squarePad A)` (`OptStateAt`: a tag, and
  the blow-up size `d` with the coefficients `X`, a family of `p` matrices `d × d`) from the family `squarePad A`
  (`RatFamAt`), within `time s` instructions, `s = intMatFamilySize A`. The integer family `A` is quantified in the
  contract, so the implementation may use every Level-F size bound in terms of `s` (Track A's `iqsRoundBits s`,
  `iqsNcCertificate_bits`, S5.9a's `iqsRound_incRank_trace`, …) without further hypotheses. The roles are in the top
  `16` registers.
-/

namespace ShortestVectorLIP.WordRAM.IqsW

open Cslib.WordRAM Cslib.WordRAM.Multiword ShortestVectorLIP.WordRAM ShortestVectorLIP.ShrunkSubspace

/-! ### The main loop -/

/-- `MainLoop` input: the family `B = squarePad A` (`RatFamAt`). -/
abbrev mlPb : Fin 704 := 688
/-- `MainLoop`: the radix. -/
abbrev mlBeta : Fin 704 := 689
/-- `MainLoop`: `w / 2`. -/
abbrev mlHalf : Fin 704 := 690
/-- `MainLoop`: the frontier. -/
abbrev mlFrontier : Fin 704 := 691
/-- `MainLoop` output: the optional state `ncCertificate … (squarePad A)` (`OptStateAt`). -/
abbrev mlRes : Fin 704 := 692

/-- **The contract of the main loop** ([IQS18] Thm. 1.5 with [IQS18] Lemma 4.1 over `ℚ`) on the word RAM: a program of
`704` registers that computes `ncCertificate MaxMinorFinder.bareiss (iqsRoundUpOpt MaxMinorFinder.bareiss) (squarePad A)`
exactly (`OptStateAt`) from the family `squarePad A` (`RatFamAt`), for every integer family `A`, within
`time (intMatFamilySize A)` instructions (also the cell bound). -/
structure MainLoopSpec where
  /-- The program. -/
  program : Code .standard 704
  /-- The instruction bound, in the size `s = intMatFamilySize A` of the integer input. -/
  time : ℕ → ℕ
  /-- The bound is monotone. -/
  time_mono : ∀ {s s' : ℕ}, s ≤ s' → time s ≤ time s'
  /-- The constant of the closed form. -/
  C : ℕ
  /-- The exponent of the closed form. -/
  e : ℕ
  /-- The closed form. -/
  time_le : ∀ s : ℕ, time s ≤ C * (s + 1) ^ e
  /-- The contract. -/
  exec : ∀ {w : ℕ} (_ : 2 ≤ w) (x : Data 704) {p m n F PB : ℕ} {A : Fin p → Matrix (Fin m) (Fin n) ℤ},
    x.regs mlBeta = radix w → x.regs mlHalf = w / 2 → x.regs mlFrontier = F → x.regs mlPb = PB →
    RatFamAt w x.mem PB (squarePad A) F →
    Fits w (F + time (intMatFamilySize A)) →
    ∃ y, ExecWithin w program x y (time (intMatFamilySize A)) ∧
      OptStateAt w y.mem (y.regs mlRes)
        (ncCertificate MaxMinorFinder.bareiss (iqsRoundUpOpt MaxMinorFinder.bareiss) (squarePad A))
        (y.regs mlFrontier) ∧
      F ≤ y.regs mlFrontier ∧ y.regs mlFrontier ≤ F + time (intMatFamilySize A) ∧
      (∀ a < F, y.mem a = x.mem a) ∧ y.regs mlBeta = radix w ∧ y.regs mlHalf = w / 2 ∧ y.regs mlPb = PB

/-- `MainLoopSpec.exec` on renamed registers. -/
theorem MainLoopSpec.exec_rename (S : MainLoopSpec) {r' w : ℕ} (g : Fin 704 → Fin r') (hg : g.Injective)
    (hw : 2 ≤ w) (x : Data r') {p m n F PB : ℕ} {A : Fin p → Matrix (Fin m) (Fin n) ℤ}
    (hbeta : x.regs (g mlBeta) = radix w) (hhalf : x.regs (g mlHalf) = w / 2) (hf : x.regs (g mlFrontier) = F)
    (hpb : x.regs (g mlPb) = PB) (hB : RatFamAt w x.mem PB (squarePad A) F)
    (hfit : Fits w (F + S.time (intMatFamilySize A))) :
    ∃ y, ExecWithin w (S.program.rename g) x y (S.time (intMatFamilySize A)) ∧
      OptStateAt w y.mem (y.regs (g mlRes))
        (ncCertificate MaxMinorFinder.bareiss (iqsRoundUpOpt MaxMinorFinder.bareiss) (squarePad A))
        (y.regs (g mlFrontier)) ∧
      F ≤ y.regs (g mlFrontier) ∧ y.regs (g mlFrontier) ≤ F + S.time (intMatFamilySize A) ∧
      (∀ a < F, y.mem a = x.mem a) ∧ y.regs (g mlBeta) = radix w ∧ y.regs (g mlHalf) = w / 2 ∧
      y.regs (g mlPb) = PB ∧
      ∀ j, (∀ i, g i ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩, hframe⟩ :=
    ExecWithin.rename_post hg (S.exec hw (x.comap g) hbeta hhalf hf hpb hB hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, hframe⟩

end ShortestVectorLIP.WordRAM.IqsW
