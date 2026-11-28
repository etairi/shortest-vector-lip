import SingleExponentialLIP.WordRAM.Machine.AsmCoW6
import SingleExponentialLIP.WordRAM.Machine.AsmCoW7

/-!
# Lemma 18 on the word RAM: the assembly code from the phases

The transitions of `AsmCoW6.lean` (`transitionCode Φ G G'`, relative to the phases
`Φ : Phases BS PF MO HO`) and the generic instance of `AsmCoW7.lean` (`assemblyCodeOf`, the stack
driver of `WordRAM/Machine/GDriver.lean` with the gas `2 · asmCoNodes … (fuel + 1) T`) give the
word-RAM code of the first-order assembly of indexed point sets (Lemma 18 of *Lattice Isomorphism in
Single-Exponential Time via the Geometry of Shortest Vectors*, §5.2) in the form of the contract
`Step4CoW.AssemblyCode BS PF MO HO` used by Step 4 of `Shell_D`; no new statement of the paper is
proved here.

* `transitionsOf Φ`: the family of transition codes, with the common code part
  `transitionData Φ` (`codeData_transitionCode`, `rfl`).
* **`assemblyCodeOfPhases Φ : Step4CoW.AssemblyCode BS PF MO HO`**; **`assemblyCodeOfPhases_code`**
  (proof `rfl`): its program is `Inst.program (transitionData Φ)`, which mentions only the codes of
  the phases (the rule "one fixed program"); `assemblyCodeOfPhases_time` (`rfl`): its time is the
  driver's time at the gas `2 · asmCoNodes … (fuel + 1) T` plus `fuel + 40`;
  `assemblyCodeOfPhases_time_le`: at most `2 · asmCoNodes … (fuel + 1) T · (B + 34) + fuel + 50`
  when every executed transition costs at most `B` (`GMachineDriver.time_asmCo_le`).
-/

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword Algorithm

namespace AsmCoW

variable {BS : BalancedSplit} {PF : PointFilter} {MO : MembershipOracle} {HO : HermiteOracle}

/-- **The family of transition codes of the phases** `Φ` (one per pair of Gram matrices), with the
common code part `transitionData Φ`. -/
def transitionsOf (Φ : Phases BS PF MO HO) : Transitions BS PF MO HO where
  D := transitionData Φ
  code G G' := transitionCode Φ G G'
  codeData_eq G G' := codeData_transitionCode Φ G G'
  argAt := fun {_ _} G G' {_ _ _ _ _} h => transitionCode_argAt Φ G G' h

/-- **Lemma 18 on the word RAM** (relative to the phases `Φ`): a program computing
`assemblyTabF BS PF MO HO fuel G G' T` from pointers to `G`, `G'` and `T` and the fuel in a
register, in the form of the contract `Step4CoW.AssemblyCode`. -/
def assemblyCodeOfPhases (Φ : Phases BS PF MO HO) : Step4CoW.AssemblyCode BS PF MO HO :=
  assemblyCodeOf (transitionsOf Φ)

/-- **One fixed program**: the program of `assemblyCodeOfPhases Φ` is
`Inst.program (transitionData Φ)`, which mentions only the codes of the phases (proof `rfl`). -/
theorem assemblyCodeOfPhases_code (Φ : Phases BS PF MO HO) :
    (assemblyCodeOfPhases Φ).code = Inst.program (transitionData Φ) :=
  rfl

/-- **The time of the assembly code**: the driver's time at the gas `2 · asmCoNodes … (fuel + 1) T`
(the transition times of the run plus `34` per step and `10`), plus `fuel + 40`. -/
theorem assemblyCodeOfPhases_time (Φ : Phases BS PF MO HO) (w : ℕ) {n n' : ℕ}
    (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ) (fuel : ℕ)
    (T : AsmTab n n') :
    (assemblyCodeOfPhases Φ).time w G G' fuel T =
      GMachineDriver.time (transitionCode Φ G G') none w
        (2 * asmCoNodes BS PF MO HO G G' (fuel + 1) T) (GMachine.Config.init (fuel + 1) T) +
        fuel + 40 :=
  rfl

/-- **Bounding the time of the assembly code** by a bound `B` on every executed transition (start
transitions at `startTime`, resume transitions at `resumeTime`): at most
`2 · asmCoNodes … (fuel + 1) T · (B + 34) + fuel + 50` (`GMachineDriver.time_asmCo_le`). -/
theorem assemblyCodeOfPhases_time_le (Φ : Phases BS PF MO HO) (w : ℕ) {n n' : ℕ}
    {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ} {fuel : ℕ}
    {T : AsmTab n n'} {B : ℕ}
    (hstart : ∀ r', GMachineDriver.AsmExecStart BS PF MO HO G G' fuel T r' →
      startTime Φ w G G' r' ≤ B)
    (hresume : ∀ r'' s a, GMachineDriver.AsmExecResume BS PF MO HO G G' fuel T r'' s a →
      resumeTime Φ w G s a ≤ B) :
    (assemblyCodeOfPhases Φ).time w G G' fuel T ≤
      2 * asmCoNodes BS PF MO HO G G' (fuel + 1) T * (B + 34) + fuel + 50 := by
  rw [assemblyCodeOfPhases_time]
  have h := GMachineDriver.time_asmCo_le (transitionCode Φ G G') w hstart hresume
  omega

end AsmCoW

end SingleExponentialLIP.WordRAM
