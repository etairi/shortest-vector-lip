import ShortestVectorLIP.WordRAM.Bab16.AMSim
import ShortestVectorLIP.Bab16.Oracle

/-!
# [Bab16], route A: the compiled abstract-machine program for colored graph isomorphism

The generic simulation theorem `amCode_sim` (`ShortestVectorLIP/WordRAM/Bab16/AMSim.lean`),
instantiated at upstream's closed solver `qpSolver 192 181` and the colored decision entry
`babEntry` of `ShortestVectorLIP/Bab16/ColoredEntry.lean`, with the cost bound of
`babEntry_runs` (`ShortestVectorLIP/Bab16/Oracle.lean`). No numbered lemma of the paper corresponds
to this file; it serves the removal of the cited algorithm [Bab16], used as a decision procedure
in Shell step 1 of `spherical.tex`.

* `babAM`: **one fixed program**, the abstract-machine code of the solver and the entry. It is a
  closed term that depends on no instance data; it is never evaluated (its 785,151-node solver
  would take minutes and tens of gigabytes in the kernel, `docs/notes/Bab16-comp-handoff.md`).
* `babAM_runs`: there is `c` such that for all vertex-colored graphs `Γ`, `Δ`, the abstract
  machine on `babAM`, started at the entry with the input `babInput Γ Δ`, halts with
  `babOracle.run Γ Δ` in the accumulator, within total weight
  `babAMBase + babAMK * 2^{c (⌊log₂ (Γ.n + Δ.n)⌋ + 1)⁸}`.
-/

namespace ShortestVectorLIP.WordRAM.Bab16

open GraphIso.Cost GraphIso.Main ShortestVectorLIP.Bab16

/-- **The compiled program** of the closed solver `qpSolver 192 181` with the colored decision
entry `babEntry`. -/
def babAM : List Instr := amCode (qpSolver 192 181).proc babEntry

/-- The entry label of `babAM`. -/
def babAMEntry : ℕ := entryLabel (qpSolver 192 181).proc

/-- The label of the final `halt` of `babAM`. -/
def babAMHalt : ℕ := haltLabel (qpSolver 192 181).proc babEntry

/-- The additive constant of the weight bound: the code size of the entry. -/
def babAMBase : ℕ := csize 1 (babEntry Lv 0)

/-- The multiplicative constant of the weight bound. -/
def babAMK : ℕ := amK (qpSolver 192 181).proc babEntry

/-- The final label of `babAM` holds `halt`. -/
theorem babAM_halt : amTable babAM babAMHalt = .halt :=
  (placed_amCode (qpSolver 192 181).proc babEntry).2.2.2

/-- **[Bab16] on the abstract machine.** There is `c` such that for all vertex-colored graphs
`Γ`, `Δ`, the abstract machine on `babAM`, from the entry with the environment
`[babInput Γ Δ]`, any accumulator and the empty stack, reaches the final `halt` with
`babOracle.run Γ Δ` in the accumulator, with total weight at most
`babAMBase + babAMK * 2^{c (⌊log₂ (Γ.n + Δ.n)⌋ + 1)⁸}`. -/
theorem babAM_runs : ∃ c, ∀ (Γ Δ : Algorithm.ColoredGraph) (acc : AMVal), ∃ W,
    Steps (amTable babAM) ⟨babAMEntry, [⟨Ty.babInput, babInput Γ Δ⟩], acc, []⟩
      ⟨babAMHalt, [⟨Ty.babInput, babInput Γ Δ⟩], ⟨.bool, babOracle.run Γ Δ⟩, []⟩ W ∧
      W ≤ babAMBase + babAMK * 2 ^ (c * (Nat.log 2 (Γ.n + Δ.n) + 1) ^ 8) := by
  obtain ⟨c, hc⟩ := babEntry_runs
  refine ⟨c, fun Γ Δ acc => ?_⟩
  obtain ⟨tr, hr, hcost⟩ := hc Γ Δ
  obtain ⟨W, hW, hb⟩ := amCode_sim_wfProc (qpSolver 192 181) babEntry babEntry_wf Ctx.empty.O hr
    acc
  exact ⟨W, hW, hb.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hcost) _)⟩

end ShortestVectorLIP.WordRAM.Bab16
