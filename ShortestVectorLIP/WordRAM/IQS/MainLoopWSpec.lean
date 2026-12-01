import ShortestVectorLIP.WordRAM.IQS.MainLoopW
import ShortestVectorLIP.WordRAM.IQS.CoeffsOfPre

/-!
# [IQS18] on the word RAM, XXII: the main loop as a `MainLoopSpec`

The main loop `MainLoopW` (`MainLoopW.lean`) with the preimage of the finder kernel (`PreImplW.spec`), packaged as the
contract `MainLoopSpec` of the top program (`TopSpecs.lean`): **`MainLoopW.spec IR RG bd : MainLoopSpec`** for codes
`IR`, `RG` of the rank increment and the regularity lemma. It proves no numbered lemma of the paper.

`MainLoopSpec` has no size hypotheses: its time is a function of `s = intMatFamilySize A` alone. The size parameters of
`MainLoopW` (the bound `dB` on the blow-up sizes, the bit and height bounds `β`, `b`, `K`, `h`) are therefore functions of
`s`, collected with the Level-F proof of the size hypothesis `MainLoopHyp` for `B = squarePad A` and the closed form of the
resulting time in the record `MainLoopBounds IR RG`. The dimensions enter through `p + (m + n) ≤ s`
(`add_le_intMatFamilySize`) and the monotonicity of `MainLoopW.time`.
-/

namespace ShortestVectorLIP.WordRAM.IqsW

open Cslib.WordRAM ShortestVectorLIP.WordRAM ShortestVectorLIP.ShrunkSubspace

/-- **The size parameters of the main loop as functions of the input size** `s = intMatFamilySize A`, monotone, with the
size hypothesis of `MainLoopW` on `squarePad A` and the closed form of the resulting time (the Level-F bounds of the
main loop: `mainLoopInv_of_mainLoopState`, `iqsRound_incRank_trace`, `iqsFirstReg_fracBound`, `iqsNatReg_fracBound`,
`isIntLE_blowupMatrix_of_mem_reduceCoeffsTrace`, …). -/
structure MainLoopBounds (IR : IncRankSpec) (RG : RegularizeSpec) where
  /-- The bound on the blow-up sizes of the reached states. -/
  dB : ℕ → ℕ
  /-- The bit bound. -/
  β : ℕ → ℕ
  /-- The height bound. -/
  b : ℕ → ℕ
  /-- The bit bound of the increments. -/
  K : ℕ → ℕ
  /-- The common-denominator bound of the regularity lemma. -/
  h : ℕ → ℕ
  /-- The parameters are monotone. -/
  mono : ∀ {s s' : ℕ}, s ≤ s' → dB s ≤ dB s' ∧ β s ≤ β s' ∧ b s ≤ b s' ∧ K s ≤ K s' ∧ h s ≤ h s'
  /-- The size hypothesis of the main loop on every zero-padded integer family. -/
  hyp : ∀ {p m n : ℕ} (A : Fin p → Matrix (Fin m) (Fin n) ℤ),
    MainLoopHyp (squarePad A) (dB (intMatFamilySize A)) (β (intMatFamilySize A)) (b (intMatFamilySize A))
      (K (intMatFamilySize A)) (h (intMatFamilySize A))
  /-- The constant of the closed form. -/
  C : ℕ
  /-- The exponent of the closed form. -/
  e : ℕ
  /-- The closed form. -/
  time_le : ∀ s : ℕ, MainLoopW.time IR RG PreImplW.spec s s (dB s) (β s) (b s) (K s) (h s) ≤ C * (s + 1) ^ e

/-- **The main loop as the contract `MainLoopSpec`**, for codes `IR`, `RG` of the rank increment and the regularity
lemma and the size parameters `bd`. -/
def MainLoopW.spec (IR : IncRankSpec) (RG : RegularizeSpec) (bd : MainLoopBounds IR RG) : MainLoopSpec where
  program := MainLoopW.program IR RG PreImplW.spec
  time s := MainLoopW.time IR RG PreImplW.spec s s (bd.dB s) (bd.β s) (bd.b s) (bd.K s) (bd.h s)
  time_mono hs := by
    obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := bd.mono hs
    exact MainLoopW.time_mono IR RG PreImplW.spec hs hs h₁ h₂ h₃ h₄ h₅
  C := bd.C
  e := bd.e
  time_le := bd.time_le
  exec := by
    intro w hw x p m n F PB A hbeta hhalf hf hpb hB hfit
    have hs := add_le_intMatFamilySize A
    have hle : MainLoopW.time IR RG PreImplW.spec p (m + n) (bd.dB (intMatFamilySize A)) (bd.β (intMatFamilySize A))
        (bd.b (intMatFamilySize A)) (bd.K (intMatFamilySize A)) (bd.h (intMatFamilySize A)) ≤
        MainLoopW.time IR RG PreImplW.spec (intMatFamilySize A) (intMatFamilySize A) (bd.dB (intMatFamilySize A))
          (bd.β (intMatFamilySize A)) (bd.b (intMatFamilySize A)) (bd.K (intMatFamilySize A))
          (bd.h (intMatFamilySize A)) :=
      MainLoopW.time_mono IR RG PreImplW.spec (by omega) (by omega) le_rfl le_rfl le_rfl le_rfl le_rfl
    obtain ⟨y, hrun, hres, hlo, hhi, hmem, h₁, h₂, h₃⟩ :=
      MainLoopW.exec IR RG PreImplW.spec hw x hbeta hhalf hf hpb hB (bd.hyp A) (hfit.of_le (by omega))
    exact ⟨y, hrun.mono hle, hres, hlo, by omega, hmem, h₁, h₂, h₃⟩

end ShortestVectorLIP.WordRAM.IqsW
