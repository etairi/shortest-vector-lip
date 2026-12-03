import ShortestVectorLIP.WordRAM.KL90.SolNormResume

/-!
# [KL90] stage W3 on the word RAM: SOL-NORM on the generic driver

SOL-NORM (`Algorithm/KL90/SolNorm.lean`, `solNorm O S = GMachine.fuelRec none (solStep O) (n² + 1) S`)
runs on the generic word-RAM driver `WordRAM/Machine/GDriver.lean`: its transitions
(`SolNormStart.lean`, `SolNormResume.lean`) form a transition code `solTrans C L Z n` of the
coroutine `solCo O`, and this file wraps the driver into a program with a contract, as
`WordRAM/SW19/CoCode.lean` does for [SW19]. No result of the paper is proved here.

## The program (`SolNormW.program C L Z`)

Registers `Fin (14 + D.r + 16)`, `D = solCodeData C L Z`: the driver in the prefix bank `dk D`
(`Fin.castLE`), then `pS, nn, beta, half, frontier, res` and four scratch registers.

* **Setup**, at the frontier `f`: the environment cell `n` at `f`, the default answer `[0]` (`none`)
  at `f + 1`, and the initial configuration of the driver: empty stack, the request `S` with the
  fuel `n² + 1`, `pnone = f + 1`, the frontier `f + 2`, `env = f`, `radix w` and `w / 2` in its bank.
* The driver of the reference transition code with the code part `D`
  (`GMachineDriver.program_eq_codeData`): **one fixed program**, independent of `n`.
* **Epilogue**: the answer pointer and the frontier.

## Main results

* `solTrans C L Z n : GTransitionCode (solRep n) (solCo O)` and `codeData_solTrans` (proof `rfl`:
  the code part does not depend on `n`).
* `SolNormW.exec`: the program writes `solNorm O S` (`OptListAt`) within
  `solTime C L Z w S` instructions (the driver's time with the gas `2 · execNodes`, plus
  `n² + 40`).
-/

namespace ShortestVectorLIP.WordRAM.KL90W

open Cslib.WordRAM Cslib.WordRAM.Multiword
open ShortestVectorLIP.WordRAM
open Algorithm Algorithm.KL90

namespace SolW

variable {O : MembershipOracle} (C : MembershipCode O) (L : Lemma93Code O) (Z : CentralizerCodeW O)

/-- The register roles of the transitions are distinct. -/
theorem roles_nodup :
    ([pa, pb, env, beta, half, frontier, res] : List (Fin (16 + K C L Z))).Nodup := by
  simp

/-- **The code part of the transitions of SOL-NORM** (independent of the degree). -/
def solCodeData : GCodeData :=
  ⟨16 + K C L Z, startCode C L Z, resumeCode C L Z, pa, pb, env, beta, half, frontier, res,
    roles_nodup C L Z⟩

/-- **The transition code of SOL-NORM** for degree `n`. -/
def solTrans (n : ℕ) : GTransitionCode (solRep n) (solCo O (n := n)) where
  ArgAt := solReqRep n
  StateAt := solStateRep n
  r := 16 + K C L Z
  startCode := startCode C L Z
  resumeCode := resumeCode C L Z
  pa := pa
  pb := pb
  env := env
  beta := beta
  half := half
  frontier := frontier
  res := res
  roles_nodup := roles_nodup C L Z
  startTime := fun _ S => startTime C L n S.length
  resumeTime := fun _ st a => resumeTime C Z st a
  exec_start := by
    intro w x f S hw hbeta hhalf hf henv harg hfit
    exact start_exec C L Z hw x hbeta hhalf hf henv harg hfit
  exec_resume := by
    intro w x f st a hw hbeta hhalf hf henv hst hans hfit
    exact resume_exec C L Z hw x hbeta hhalf hf henv hst hans hfit

/-- The code part of `solTrans C L Z n` does not depend on `n`. -/
theorem codeData_solTrans (n : ℕ) : (solTrans C L Z n).codeData = solCodeData C L Z := rfl

end SolW

namespace SolNormW

open SolW

variable {O : MembershipOracle}

/-- The driver bank: the prefix `Fin (14 + D.r)`. -/
def dk (D : GCodeData) : Fin (14 + D.r) → Fin (14 + D.r + 16) :=
  Fin.castLE (by omega)

theorem dk_injective (D : GCodeData) : (dk D).Injective :=
  Fin.castLE_injective _

theorem dk_ne (D : GCodeData) (i : Fin (14 + D.r)) {q : Fin (14 + D.r + 16)}
    (hq : 14 + D.r ≤ (q : ℕ)) : dk D i ≠ q := fun e => by
  have h₁ := congrArg Fin.val e
  simp only [dk, Fin.val_castLE] at h₁
  have := i.2
  omega

section Regs

variable {z : ℕ}

/-- Input: a pointer to the generators `S` (kept). -/
abbrev pS : Fin (z + 16) := ⟨z, by omega⟩
/-- Input: the degree `n` (kept). -/
abbrev nn : Fin (z + 16) := ⟨z + 1, by omega⟩
/-- Holds `radix w` (kept). -/
abbrev beta : Fin (z + 16) := ⟨z + 2, by omega⟩
/-- Holds `w / 2` (kept). -/
abbrev half : Fin (z + 16) := ⟨z + 3, by omega⟩
/-- The first free address. -/
abbrev frontier : Fin (z + 16) := ⟨z + 4, by omega⟩
/-- Output: a pointer to `solNorm O S` (`OptListAt`). -/
abbrev res : Fin (z + 16) := ⟨z + 5, by omega⟩
/-- Constant zero. -/
abbrev c0 : Fin (z + 16) := ⟨z + 6, by omega⟩
/-- Constant one. -/
abbrev c1 : Fin (z + 16) := ⟨z + 7, by omega⟩
/-- Scratch. -/
abbrev tt : Fin (z + 16) := ⟨z + 8, by omega⟩
/-- Scratch (the fuel). -/
abbrev vv : Fin (z + 16) := ⟨z + 9, by omega⟩

end Regs

/-- **The setup**: the environment cell `n` at `f`, `[0]` at `f + 1`, and the initial
configuration of the driver (fuel `n² + 1`, frontier `f + 2`). -/
def setup (D : GCodeData) : Code .standard (14 + D.r + 16) :=
  .seq (ram[ c0 ← #0; c1 ← #1; *frontier ← nn; tt ← frontier + c1; *tt ← c0; vv ← nn * nn;
    vv ← vv + c1 ]) <|
  .seq (.op (.copy (dk D GMachineDriver.sp) c0)) <|
  .seq (.op (.copy (dk D GMachineDriver.tag) c0)) <|
  .seq (.op (.copy (dk D GMachineDriver.fuel) vv)) <|
  .seq (.op (.copy (dk D GMachineDriver.ptr) pS)) <|
  .seq (.op (.copy (dk D GMachineDriver.pnone) tt)) <|
  .seq (.op (.bin .add tt tt c1)) <|
  .seq (.op (.copy (dk D GMachineDriver.frontier) tt)) <|
  .seq (.op (.copy (dk D (GMachineDriver.bank D.env)) frontier)) <|
  .seq (.op (.copy (dk D (GMachineDriver.bank D.beta)) beta)) <|
  .op (.copy (dk D (GMachineDriver.bank D.half)) half)

/-- **The epilogue**: the answer pointer and the frontier of the driver. -/
def epilogue (D : GCodeData) : Code .standard (14 + D.r + 16) :=
  .seq (.op (.copy res (dk D GMachineDriver.ptr))) <|
  .op (.copy frontier (dk D GMachineDriver.frontier))

/-- **SOL-NORM** for the code part `D`: the setup, the driver of the reference transition code
with the code part `D`, and the epilogue. It mentions only `D`. -/
def programOf (D : GCodeData) : Code .standard (14 + D.r + 16) :=
  .seq (setup D) <|
  .seq ((GMachineDriver.program (GMachineDriver.gRefCode D)).rename (dk D)) (epilogue D)

/-- **The program of SOL-NORM**: one fixed program for all degrees. -/
abbrev program (C : MembershipCode O) (L : Lemma93Code O) (Z : CentralizerCodeW O) :
    Code .standard (14 + (solCodeData C L Z).r + 16) :=
  programOf (solCodeData C L Z)

/-- The gas: twice the executed calls of the call tree of `solNorm O S`. -/
abbrev solGas (O : MembershipOracle) {n : ℕ} (S : List (Equiv.Perm (Fin n))) : ℕ :=
  2 * GMachine.execNodes (solCo O) none (fun _ => 2) (solStep O) (n * n + 1) S

/-- **The instruction bound of the program**: the driver's time with the gas `2 · execNodes`
from the request `S` with the fuel `n² + 1`, plus `n² + 40`. -/
def solTime (C : MembershipCode O) (L : Lemma93Code O) (Z : CentralizerCodeW O) (w : ℕ) {n : ℕ}
    (S : List (Equiv.Perm (Fin n))) : ℕ :=
  GMachineDriver.time (solTrans C L Z n) none w (solGas O S)
    (GMachine.Config.init (n * n + 1) S) + n * n + 40

set_option maxHeartbeats 4000000 in
/-- **SOL-NORM on the word RAM.** With a pointer to `S` (`PermListAt`, degree `n` in `nn`) below
the frontier `f`, `radix w` and `w / 2` in `beta`, `half`, and `f + solTime C L Z w S` fitting a
word, the program puts in `res` a pointer to `solNorm O S` (`OptListAt`), within
`solTime C L Z w S` instructions. -/
theorem exec (C : MembershipCode O) (L : Lemma93Code O) (Z : CentralizerCodeW O) {w : ℕ}
    (x : Data (14 + (solCodeData C L Z).r + 16)) {n f : ℕ} {S : List (Equiv.Perm (Fin n))}
    (hw : 2 ≤ w) (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hf : x.regs frontier = f) (hnn : x.regs nn = n) (hS : PermListAt w x.mem (x.regs pS) S f)
    (hfit : Fits w (f + solTime C L Z w S)) :
    CitedRun w (program C L Z) x frontier [pS, nn, beta, half] f (solTime C L Z w S)
      fun y => OptListAt w y.mem (y.regs res) (solNorm O S) (y.regs frontier) := by
  set T := solTrans C L Z n with hT
  set gas := solGas O S with hgas
  set cfg : GMachine.Config (solCo O (n := n)).σ (List (Equiv.Perm (Fin n)))
    (Option (List (Equiv.Perm (Fin n)))) := GMachine.Config.init (n * n + 1) S with hcfg
  have hrun : gMachineRun (solCo O) none gas cfg = some (solNorm O S) :=
    GMachine.gMachineRun_eq_fuelRec_of_nodes none (solCo_computes (O := O)) (n * n + 1) S le_rfl
  have hal := GMachineDriver.alloc_le_time T none w gas cfg
  have htime : solTime C L Z w S = GMachineDriver.time T none w gas cfg + n * n + 40 := rfl
  have hinj := dk_injective (solCodeData C L Z)
  obtain ⟨PS, hPS⟩ : ∃ p, x.regs pS = p := ⟨_, rfl⟩
  rw [hPS] at hS
  rw [htime] at hfit
  have h1 : Fits w 1 := hfit.of_le (by omega)
  have g₁ : Fits w (f + 1) := hfit.of_le (by omega)
  have g₂ : Fits w (f + 1 + 1) := hfit.of_le (by omega)
  have fnn : Fits w (n * n) := hfit.of_le (by omega)
  have fk : Fits w (n * n + 1) := hfit.of_le (by omega)
  have b₁ : GMachineDriver.bank (solCodeData C L Z).env ≠ GMachineDriver.bank (solCodeData C L Z).beta := by
    have h := T.roles_ne
    exact fun e => h.2.2.2.2.2.2.2.2.2.2.2.1 (GMachineDriver.bank_injective e)
  have b₂ : GMachineDriver.bank (solCodeData C L Z).env ≠ GMachineDriver.bank (solCodeData C L Z).half := by
    have h := T.roles_ne
    exact fun e => h.2.2.2.2.2.2.2.2.2.2.2.2.1 (GMachineDriver.bank_injective e)
  have b₃ : GMachineDriver.bank (solCodeData C L Z).beta ≠ GMachineDriver.bank (solCodeData C L Z).half := by
    have h := T.roles_ne
    exact fun e => h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (GMachineDriver.bank_injective e)
  have o₁ : ∀ i, dk (solCodeData C L Z) i ≠ pS := fun i => dk_ne _ i (by simp)
  have o₂ : ∀ i, dk (solCodeData C L Z) i ≠ nn := fun i => dk_ne _ i (by simp)
  have o₄ : ∀ i, dk (solCodeData C L Z) i ≠ beta := fun i => dk_ne _ i (by simp)
  have o₅ : ∀ i, dk (solCodeData C L Z) i ≠ half := fun i => dk_ne _ i (by simp)
  have o₆ : ∀ i, dk (solCodeData C L Z) i ≠ frontier := fun i => dk_ne _ i (by simp)
  have o₇ : ∀ i, dk (solCodeData C L Z) i ≠ res := fun i => dk_ne _ i (by simp)
  have o₉ : ∀ i, dk (solCodeData C L Z) i ≠ c0 := fun i => dk_ne _ i (by simp)
  have o₁₀ : ∀ i, dk (solCodeData C L Z) i ≠ c1 := fun i => dk_ne _ i (by simp)
  have o₁₁ : ∀ i, dk (solCodeData C L Z) i ≠ tt := fun i => dk_ne _ i (by simp)
  have o₁₂ : ∀ i, dk (solCodeData C L Z) i ≠ vv := fun i => dk_ne _ i (by simp)
  have q₁ : ∀ k, GMachineDriver.bank k ≠ (GMachineDriver.sp : Fin (14 + (solCodeData C L Z).r)) :=
    fun k => GMachineDriver.bank_ne (by simp)
  have q₂ : ∀ k, GMachineDriver.bank k ≠ (GMachineDriver.tag : Fin (14 + (solCodeData C L Z).r)) :=
    fun k => GMachineDriver.bank_ne (by simp)
  have q₃ : ∀ k, GMachineDriver.bank k ≠ (GMachineDriver.fuel : Fin (14 + (solCodeData C L Z).r)) :=
    fun k => GMachineDriver.bank_ne (by simp)
  have q₄ : ∀ k, GMachineDriver.bank k ≠ (GMachineDriver.ptr : Fin (14 + (solCodeData C L Z).r)) :=
    fun k => GMachineDriver.bank_ne (by simp)
  have q₅ : ∀ k, GMachineDriver.bank k ≠ (GMachineDriver.pnone : Fin (14 + (solCodeData C L Z).r)) :=
    fun k => GMachineDriver.bank_ne (by simp)
  have q₆ : ∀ k, GMachineDriver.bank k ≠ (GMachineDriver.frontier : Fin (14 + (solCodeData C L Z).r)) :=
    fun k => GMachineDriver.bank_ne (by simp)
  show ∃ y, ExecWithin w (programOf (solCodeData C L Z)) x y _ ∧ _
  unfold programOf setup epilogue
  wram_exec [hf, hPS, hnn, hbeta, hhalf]
  refine WP.name fun x₁ hx₁ => ?_
  have m₁ : ∀ c < f, x₁.mem c = x.mem c := fun c hc => by subst hx₁; wram_simp
  have v₀ : x₁.mem f = n := by subst hx₁; wram_simp
  have v₁ : x₁.mem (f + 1) = 0 := by subst hx₁; wram_simp
  have r₁ : x₁.regs (dk (solCodeData C L Z) GMachineDriver.sp) = 0 := by subst hx₁; wram_simp
  have r₂ : x₁.regs (dk (solCodeData C L Z) GMachineDriver.tag) = 0 := by subst hx₁; wram_simp
  have r₃ : x₁.regs (dk (solCodeData C L Z) GMachineDriver.fuel) = n * n + 1 := by subst hx₁; wram_simp
  have r₄ : x₁.regs (dk (solCodeData C L Z) GMachineDriver.ptr) = PS := by subst hx₁; wram_simp
  have r₅ : x₁.regs (dk (solCodeData C L Z) GMachineDriver.pnone) = f + 1 := by subst hx₁; wram_simp
  have r₆ : x₁.regs (dk (solCodeData C L Z) GMachineDriver.frontier) = f + 2 := by subst hx₁; wram_simp
  have r₇ : x₁.regs (dk (solCodeData C L Z) (GMachineDriver.bank (solCodeData C L Z).env)) = f := by subst hx₁; wram_simp
  have r₈ : x₁.regs (dk (solCodeData C L Z) (GMachineDriver.bank (solCodeData C L Z).beta)) = radix w := by subst hx₁; wram_simp
  have r₉ : x₁.regs (dk (solCodeData C L Z) (GMachineDriver.bank (solCodeData C L Z).half)) = w / 2 := by subst hx₁; wram_simp
  have s₁ : x₁.regs pS = PS := by subst hx₁; wram_simp [hPS]
  have s₂ : x₁.regs nn = n := by subst hx₁; wram_simp [hnn]
  have s₄ : x₁.regs beta = radix w := by subst hx₁; wram_simp [hbeta]
  have s₅ : x₁.regs half = w / 2 := by subst hx₁; wram_simp [hhalf]
  have hrep : GMachineDriver.Rep T none w (x₁.comap (dk (solCodeData C L Z))) cfg := by
    refine GMachineDriver.Rep.init T (k := n * n + 1) (rq := S) r₁ r₂ r₃ fk ?_ ?_ ?_ r₈ r₉
    · show PermListAt w x₁.mem (x₁.regs (dk (solCodeData C L Z) GMachineDriver.ptr)) S
        (x₁.regs (dk (solCodeData C L Z) GMachineDriver.frontier))
      rw [r₄, r₆]
      exact (hS.mono_mem m₁).mono (by omega)
    · show x₁.regs (dk (solCodeData C L Z) (GMachineDriver.bank (solCodeData C L Z).env)) < x₁.regs (dk (solCodeData C L Z) GMachineDriver.frontier) ∧
        x₁.mem (x₁.regs (dk (solCodeData C L Z) (GMachineDriver.bank (solCodeData C L Z).env))) = n
      rw [r₇, r₆]
      exact ⟨by omega, v₀⟩
    · show OptListAt w x₁.mem (x₁.regs (dk (solCodeData C L Z) GMachineDriver.pnone))
        (none : Option (List (Equiv.Perm (Fin n)))) (x₁.regs (dk (solCodeData C L Z) GMachineDriver.frontier))
      rw [r₅, r₆]
      exact ⟨by omega, v₁⟩
  have hfit₁ : Fits w (f + 2 + GMachineDriver.alloc T none w gas cfg) := hfit.of_le (by omega)
  wram_call (GMachineDriver.exec_rename T (fun h => h) hinj hw x₁ hrun hrep r₆ hfit₁)
    with y₁ ⟨⟨hans, -⟩, hlo, hhi, hmem, -, hout⟩
  obtain ⟨PA, hPA⟩ : ∃ p, y₁.regs (dk (solCodeData C L Z) GMachineDriver.ptr) = p := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁⟩ : ∃ q, y₁.regs (dk (solCodeData C L Z) GMachineDriver.frontier) = q := ⟨_, rfl⟩
  have hans' : OptListAt w y₁.mem PA (solNorm O S) F₁ := by
    rw [← hPA, ← hF₁]; exact hans
  have hlo' : f + 2 ≤ F₁ := by rw [← hF₁]; exact hlo
  have hhi' : F₁ ≤ f + 2 + GMachineDriver.time T none w gas cfg := by
    rw [← hF₁]; exact hhi
  have t₁ : y₁.regs beta = radix w := by rw [hout beta fun k => o₄ k, s₄]
  have t₂ : y₁.regs half = w / 2 := by rw [hout half fun k => o₅ k, s₅]
  have t₃ : y₁.regs pS = PS := by rw [hout pS fun k => o₁ k, s₁]
  have t₄ : y₁.regs nn = n := by rw [hout nn fun k => o₂ k, s₂]
  wram_exec [hPA, hF₁]
  refine ⟨?_, ?_, ?_, fun c hc => ?_, ?_⟩
  · wram_simp
    exact hans'
  · wram_simp
    omega
  · wram_simp
    omega
  · wram_simp
    rw [hmem c (by omega), m₁ c hc]
  · intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl
    · wram_simp; rw [t₃, hPS]
    · wram_simp; rw [t₄, hnn]
    · wram_simp; rw [t₁, hbeta]
    · wram_simp; rw [t₂, hhalf]

end SolNormW

end ShortestVectorLIP.WordRAM.KL90W
