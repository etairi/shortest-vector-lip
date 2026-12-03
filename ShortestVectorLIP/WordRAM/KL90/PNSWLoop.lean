import ShortestVectorLIP.WordRAM.KL90.PNSWTrans

/-!
# [KL90] stage W4 on the word RAM: Luks's PNS on the generic driver

Luks's PNS (`Algorithm/KL90/PNS.lean`, Luk87, Problem 5.1):
`pns O T = (GMachine.fuelRec none (pnsStep O) (m + 1) ⟨m, T⟩).map (List.map (SLP.eval T))`. The
halving loop runs on the generic word-RAM driver `WordRAM/Machine/GDriver.lean` with the transition
code `pnsTrans R m |T|` of `PNSWTrans.lean`, for a round code `R : PnsRoundCode O`; this file wraps
the driver into a program with a contract, as `SolNormW.lean` does for SOL-NORM, and adds the final
evaluation of the answer on the input generators. No result of the paper is proved here.

## The program (`PnsW.program R C`)

Registers `Fin (14 + D.r + 16 + (16 + SLPMapListW.bk C))`, `D = pnsCodeData R`: the driver in the
prefix bank `dk D` (`Fin.castLE`), then `pT, nn, beta, half, frontier, res` and scratch, then
`SLPMapListW C` in the bank `lB C`.

* **Setup**, at the frontier `f`: the request `[m, →T]` at `f`, the default answer `[0]` (`none`)
  at `f + 2`, and the initial configuration of the driver: empty stack, the request with the fuel
  `m + 1`, `pnone = f + 2`, the frontier `f + 3`, `radix w` and `w / 2` in its bank.
* The driver of the reference transition code with the code part `D`
  (`GMachineDriver.program_eq_codeData`): **one fixed program**, independent of `m` and `|T|`.
* **The final evaluation** of the answer `a` at the driver's `ptr`: `[0]` for `none`; for an answer
  record `[1, k, →U, →N]` (`some (N.map (progOf O U))`) the list `N.map (slpMap O U T)` by
  `SLPMapListW C`, which is `ps.map (SLP.eval T)` (`slpMap_eq_eval`), and the record `[1, →list]`.

## Main results

* `PnsW.exec`: the program writes `pns O T` (`OptListAt`) within `pnsTime R C w T` instructions
  (the driver's time with the gas `2 · execNodes`, the evaluation at `k ≤ m` and at most `(m + m²)²`
  programs, plus `m + 60`).
* `PnsW.slpMapListTime_mono`, `PnsW.slpMapListAlloc_mono`: the bounds of `SLPMapListW` are monotone
  in the degree of the programs' generators and in the length of the list.
-/

namespace ShortestVectorLIP.WordRAM.KL90W

open Cslib.WordRAM Cslib.WordRAM.Multiword
open ShortestVectorLIP.WordRAM
open Algorithm Algorithm.KL90

namespace PnsW

open PnsTransW

variable {O : MembershipOracle}

/-! ### Monotonicity of the evaluation bounds -/

theorem slpMapTime_mono (C : MembershipCode O) {a a' b s : ℕ} (ha : a ≤ a') :
    SLPMapW.time C a b s ≤ SLPMapW.time C a' b s := by
  have h1 : citedPolyBound C.c (a + s) ≤ citedPolyBound C.c (a' + s) :=
    citedPolyBound_le_of_le _ (by omega)
  unfold SLPMapW.time SLPEvalPerm.time
  have h2 := Nat.mul_le_mul_right (SLPEvalPerm.bodyTime b + 2) h1
  omega

theorem slpMapAlloc_mono (C : MembershipCode O) {a a' b s : ℕ} (ha : a ≤ a') :
    SLPMapW.alloc C a b s ≤ SLPMapW.alloc C a' b s := by
  have h1 : citedPolyBound C.c (a + s) ≤ citedPolyBound C.c (a' + s) :=
    citedPolyBound_le_of_le _ (by omega)
  unfold SLPMapW.alloc SLPEvalPerm.alloc
  have h2 := Nat.mul_le_mul_right (b + 1) h1
  omega

/-- The instruction bound of `SLPMapListW` is monotone in the degree of `S` and the length. -/
theorem slpMapListTime_mono (C : MembershipCode O) {a a' b s l l' : ℕ} (ha : a ≤ a')
    (hl : l ≤ l') : SLPMapListW.time C a b s l ≤ SLPMapListW.time C a' b s l' := by
  unfold SLPMapListW.time SLPMapListW.stepTime
  have h1 := slpMapTime_mono C (b := b) (s := s) ha
  have h2 : l * (SLPMapW.time C a b s + 15 + 6) ≤ l' * (SLPMapW.time C a' b s + 15 + 6) :=
    Nat.mul_le_mul hl (by omega)
  omega

/-- The cells of `SLPMapListW` are monotone in the degree of `S` and the length. -/
theorem slpMapListAlloc_mono (C : MembershipCode O) {a a' b s l l' : ℕ} (ha : a ≤ a')
    (hl : l ≤ l') : SLPMapListW.alloc C a b s l ≤ SLPMapListW.alloc C a' b s l' := by
  unfold SLPMapListW.alloc
  have h1 := slpMapAlloc_mono C (b := b) (s := s) ha
  have h2 : l * SLPMapW.alloc C a b s ≤ l' * SLPMapW.alloc C a' b s := Nat.mul_le_mul hl h1
  omega

/-! ### Registers -/

/-- The driver bank: the prefix `Fin (14 + D.r)`. -/
def dk (D : GCodeData) (B : ℕ) : Fin (14 + D.r) → Fin (14 + D.r + 16 + B) :=
  Fin.castLE (by omega)

theorem dk_injective (D : GCodeData) (B : ℕ) : (dk D B).Injective :=
  Fin.castLE_injective _

theorem dk_ne (D : GCodeData) (B : ℕ) (i : Fin (14 + D.r)) {q : Fin (14 + D.r + 16 + B)}
    (hq : 14 + D.r ≤ (q : ℕ)) : dk D B i ≠ q := fun e => by
  have h₁ := congrArg Fin.val e
  simp only [dk, Fin.val_castLE] at h₁
  have := i.2
  omega

/-- The bank of `SLPMapListW C` after the own registers. -/
def lB (D : GCodeData) (C : MembershipCode O) (j : Fin (16 + SLPMapListW.bk C)) :
    Fin (14 + D.r + 16 + (16 + SLPMapListW.bk C)) :=
  ⟨14 + D.r + 16 + j.val, by have := j.2; omega⟩

theorem lB_injective (D : GCodeData) (C : MembershipCode O) : (lB D C).Injective := by
  intro a b e; have := congrArg Fin.val e; simp only [lB] at this; exact Fin.ext (by omega)

theorem lB_ne (D : GCodeData) (C : MembershipCode O) (j : Fin (16 + SLPMapListW.bk C))
    (i : Fin (14 + D.r + 16 + (16 + SLPMapListW.bk C))) (hi : i.val < 14 + D.r + 16) :
    lB D C j ≠ i := by
  intro e; have := congrArg Fin.val e; simp only [lB] at this; omega

section Regs

variable {z B : ℕ}

/-- Input: a pointer to the generators `T` (kept). -/
abbrev pT : Fin (z + 16 + B) := ⟨z, by omega⟩
/-- Input: the degree `m` (kept). -/
abbrev nn : Fin (z + 16 + B) := ⟨z + 1, by omega⟩
/-- Holds `radix w` (kept). -/
abbrev beta : Fin (z + 16 + B) := ⟨z + 2, by omega⟩
/-- Holds `w / 2` (kept). -/
abbrev half : Fin (z + 16 + B) := ⟨z + 3, by omega⟩
/-- The first free address. -/
abbrev frontier : Fin (z + 16 + B) := ⟨z + 4, by omega⟩
/-- Output: a pointer to `pns O T` (`OptListAt`). -/
abbrev res : Fin (z + 16 + B) := ⟨z + 5, by omega⟩
/-- Constant zero. -/
abbrev c0 : Fin (z + 16 + B) := ⟨z + 6, by omega⟩
/-- Constant one. -/
abbrev c1 : Fin (z + 16 + B) := ⟨z + 7, by omega⟩
/-- Scratch. -/
abbrev tt : Fin (z + 16 + B) := ⟨z + 8, by omega⟩
/-- Scratch (the fuel, then the evaluated list). -/
abbrev vv : Fin (z + 16 + B) := ⟨z + 9, by omega⟩
/-- The answer of the driver. -/
abbrev pA : Fin (z + 16 + B) := ⟨z + 10, by omega⟩
/-- The tag of the answer. -/
abbrev tg : Fin (z + 16 + B) := ⟨z + 11, by omega⟩
/-- The generators `U` of the answer. -/
abbrev pU : Fin (z + 16 + B) := ⟨z + 12, by omega⟩
/-- The list `N` of the answer. -/
abbrev pN : Fin (z + 16 + B) := ⟨z + 13, by omega⟩

end Regs

section LRegs

variable {D : GCodeData} {C : MembershipCode O}

/-- Bank register `SLPMapListW.pS`. -/
abbrev lS : Fin (14 + D.r + 16 + (16 + SLPMapListW.bk C)) := lB D C SLPMapListW.pS
/-- Bank register `SLPMapListW.pT`. -/
abbrev lT : Fin (14 + D.r + 16 + (16 + SLPMapListW.bk C)) := lB D C SLPMapListW.pT
/-- Bank register `SLPMapListW.pU`. -/
abbrev lU : Fin (14 + D.r + 16 + (16 + SLPMapListW.bk C)) := lB D C SLPMapListW.pU
/-- Bank register `SLPMapListW.mm`. -/
abbrev lM : Fin (14 + D.r + 16 + (16 + SLPMapListW.bk C)) := lB D C SLPMapListW.mm
/-- Bank register `SLPMapListW.beta`. -/
abbrev lBeta : Fin (14 + D.r + 16 + (16 + SLPMapListW.bk C)) := lB D C SLPMapListW.beta
/-- Bank register `SLPMapListW.half`. -/
abbrev lHalf : Fin (14 + D.r + 16 + (16 + SLPMapListW.bk C)) := lB D C SLPMapListW.half
/-- Bank register `SLPMapListW.frontier`. -/
abbrev lFr : Fin (14 + D.r + 16 + (16 + SLPMapListW.bk C)) := lB D C SLPMapListW.frontier
/-- Bank register `SLPMapListW.res`. -/
abbrev lRes : Fin (14 + D.r + 16 + (16 + SLPMapListW.bk C)) := lB D C SLPMapListW.res

end LRegs

/-! ### The program -/

/-- The number of registers of the evaluation bank. -/
abbrev eb (C : MembershipCode O) : ℕ := 16 + SLPMapListW.bk C

/-- **The setup**: the request `[m, →T]` at `f`, `[0]` at `f + 2`, and the initial configuration
of the driver (fuel `m + 1`, frontier `f + 3`). -/
def setup (D : GCodeData) (C : MembershipCode O) : Code .standard (14 + D.r + 16 + eb C) :=
  .seq (ram[ c0 ← #0; c1 ← #1; *frontier ← nn; tt ← frontier + c1; *tt ← pT; tt ← tt + c1;
    *tt ← c0; vv ← nn + c1 ]) <|
  .seq (.op (.copy (dk D (eb C) GMachineDriver.sp) c0)) <|
  .seq (.op (.copy (dk D (eb C) GMachineDriver.tag) c0)) <|
  .seq (.op (.copy (dk D (eb C) GMachineDriver.fuel) vv)) <|
  .seq (.op (.copy (dk D (eb C) GMachineDriver.ptr) frontier)) <|
  .seq (.op (.copy (dk D (eb C) GMachineDriver.pnone) tt)) <|
  .seq (.op (.bin .add tt tt c1)) <|
  .seq (.op (.copy (dk D (eb C) GMachineDriver.frontier) tt)) <|
  .seq (.op (.copy (dk D (eb C) (GMachineDriver.bank D.env)) frontier)) <|
  .seq (.op (.copy (dk D (eb C) (GMachineDriver.bank D.beta)) beta)) <|
  .op (.copy (dk D (eb C) (GMachineDriver.bank D.half)) half)

/-- **The epilogue**: the answer pointer and the frontier of the driver. -/
def epilogue (D : GCodeData) (C : MembershipCode O) : Code .standard (14 + D.r + 16 + eb C) :=
  .seq (.op (.copy pA (dk D (eb C) GMachineDriver.ptr))) <|
  .op (.copy frontier (dk D (eb C) GMachineDriver.frontier))

/-- **The final evaluation**: `[0]` for `none`; for `[1, k, →U, →N]` the list
`N.map (slpMap O U T)` (`SLPMapListW C`) and `[1, →list]`. -/
def evalCode (D : GCodeData) (C : MembershipCode O) : Code .standard (14 + D.r + 16 + eb C) :=
  ram[ tg ← *pA;
    if tg = c0 then [ res ← frontier; *res ← c0; frontier ← res + c1 ]
    else [ tt ← pA + c1; tt ← tt + c1; pU ← *tt; tt ← tt + c1; pN ← *tt;
      lS ← pU; lT ← pT; lU ← pN; lM ← nn; lBeta ← beta; lHalf ← half; lFr ← frontier;
      ⟪(SLPMapListW.program C).rename (lB D C)⟫; vv ← lRes; frontier ← lFr;
      res ← frontier; *res ← c1; tt ← res + c1; *tt ← vv; frontier ← tt + c1 ] ]

/-- **PNS** for the code part `D` and the membership code `C`: the setup, the driver of the
reference transition code with the code part `D`, the epilogue and the final evaluation. It
mentions only `D` and `C`. -/
def programOf (D : GCodeData) (C : MembershipCode O) : Code .standard (14 + D.r + 16 + eb C) :=
  .seq (setup D C) <|
  .seq ((GMachineDriver.program (GMachineDriver.gRefCode D)).rename (dk D (eb C))) <|
  .seq (epilogue D C) (evalCode D C)

/-- **The program of PNS**: one fixed program for all inputs. -/
abbrev program (R : PnsRoundCode O) (C : MembershipCode O) :
    Code .standard (14 + (pnsCodeData R).r + 16 + eb C) :=
  programOf (pnsCodeData R) C

/-- The gas: twice the executed calls of the call tree of `pns O T`. -/
abbrev pnsGas (O : MembershipOracle) {m : ℕ} (T : List (Equiv.Perm (Fin m))) : ℕ :=
  2 * GMachine.execNodes (pnsCo O) none (fun _ => 1) (pnsStep O) (m + 1) ⟨m, T⟩

/-- The bound of the final evaluation: `SLPMapListW` at degree `m` and `(m + m²)²` programs, time
and cells. -/
def evalB (C : MembershipCode O) (m s : ℕ) : ℕ :=
  SLPMapListW.time C m m s ((m + m * m) * (m + m * m)) +
    SLPMapListW.alloc C m m s ((m + m * m) * (m + m * m))

/-- **The instruction bound of the program**: the driver's time with the gas `2 · execNodes` from
the request `⟨m, T⟩` with the fuel `m + 1`, the final evaluation, plus `m + 60`. -/
def pnsTime (R : PnsRoundCode O) (C : MembershipCode O) (w : ℕ) {m : ℕ}
    (T : List (Equiv.Perm (Fin m))) : ℕ :=
  GMachineDriver.time (pnsTrans R m T.length) none w (pnsGas O T)
    (GMachine.Config.init (m + 1) ⟨m, T⟩) + evalB C m T.length + m + 60

/-- The final answer as evaluated programs. -/
theorem map_eval_progOf {k m : ℕ} (U N : List (Equiv.Perm (Fin k)))
    (T : List (Equiv.Perm (Fin m))) :
    (N.map (progOf O U)).map (SLP.eval T) = N.map (slpMap O U T) := by
  rw [List.map_map]
  refine List.map_congr_left fun g _ => ?_
  rw [slpMap_eq_eval]
  rfl

set_option maxHeartbeats 8000000 in
/-- **PNS on the word RAM.** With a pointer to `T` (`PermListAt`, degree `m` in `nn`) below the
frontier `f`, `radix w` and `w / 2` in `beta`, `half`, and `f + pnsTime R C w T` fitting a word, the
program puts in `res` a pointer to `pns O T` (`OptListAt`), within `pnsTime R C w T` instructions. -/
theorem exec (R : PnsRoundCode O) (C : MembershipCode O) {w : ℕ}
    (x : Data (14 + (pnsCodeData R).r + 16 + eb C)) {m f : ℕ} {T : List (Equiv.Perm (Fin m))}
    (hw : 2 ≤ w) (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hf : x.regs frontier = f) (hnn : x.regs nn = m) (hT : PermListAt w x.mem (x.regs pT) T f)
    (hfit : Fits w (f + pnsTime R C w T)) :
    CitedRun w (program R C) x frontier [pT, nn, beta, half] f (pnsTime R C w T)
      fun y => OptListAt w y.mem (y.regs res) (pns O T) (y.regs frontier) := by
  set Tr := pnsTrans R m T.length with hTr
  set gas := pnsGas O T with hgas
  set cfg : GMachine.Config (pnsCo O).σ PnsReq (Option (List SLP)) :=
    GMachine.Config.init (m + 1) ⟨m, T⟩ with hcfg
  have hrun : gMachineRun (pnsCo O) none gas cfg = some (pnsLoop O (m + 1) ⟨m, T⟩) :=
    GMachine.gMachineRun_eq_fuelRec_of_nodes none (pnsCo_computes (O := O)) (m + 1) ⟨m, T⟩ le_rfl
  have hal := GMachineDriver.alloc_le_time Tr none w gas cfg
  have htime : pnsTime R C w T =
      GMachineDriver.time Tr none w gas cfg + evalB C m T.length + m + 60 := rfl
  have hinj := dk_injective (pnsCodeData R) (eb C)
  obtain ⟨PT, hPT⟩ : ∃ p, x.regs pT = p := ⟨_, rfl⟩
  rw [hPT] at hT
  rw [htime] at hfit
  have h1 : Fits w 1 := hfit.of_le (by omega)
  have g₁ : Fits w (f + 1) := hfit.of_le (by omega)
  have g₂ : Fits w (f + 1 + 1) := hfit.of_le (by omega)
  have g₃ : Fits w (f + 1 + 1 + 1) := hfit.of_le (by omega)
  have hTf := hT.1
  have fm : Fits w m := hfit.of_le (by omega)
  have fk : Fits w (m + 1) := hfit.of_le (by omega)
  have b₁ : GMachineDriver.bank (pnsCodeData R).env ≠ GMachineDriver.bank (pnsCodeData R).beta := by
    have h := Tr.roles_ne
    exact fun e => h.2.2.2.2.2.2.2.2.2.2.2.1 (GMachineDriver.bank_injective e)
  have b₂ : GMachineDriver.bank (pnsCodeData R).env ≠ GMachineDriver.bank (pnsCodeData R).half := by
    have h := Tr.roles_ne
    exact fun e => h.2.2.2.2.2.2.2.2.2.2.2.2.1 (GMachineDriver.bank_injective e)
  have b₃ : GMachineDriver.bank (pnsCodeData R).beta ≠ GMachineDriver.bank (pnsCodeData R).half := by
    have h := Tr.roles_ne
    exact fun e => h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (GMachineDriver.bank_injective e)
  have o₁ : ∀ i, dk (pnsCodeData R) (eb C) i ≠ pT := fun i => dk_ne _ _ i (by simp)
  have o₂ : ∀ i, dk (pnsCodeData R) (eb C) i ≠ nn := fun i => dk_ne _ _ i (by simp)
  have o₄ : ∀ i, dk (pnsCodeData R) (eb C) i ≠ beta := fun i => dk_ne _ _ i (by simp)
  have o₅ : ∀ i, dk (pnsCodeData R) (eb C) i ≠ half := fun i => dk_ne _ _ i (by simp)
  have o₆ : ∀ i, dk (pnsCodeData R) (eb C) i ≠ frontier := fun i => dk_ne _ _ i (by simp)
  have o₇ : ∀ i, dk (pnsCodeData R) (eb C) i ≠ res := fun i => dk_ne _ _ i (by simp)
  have o₉ : ∀ i, dk (pnsCodeData R) (eb C) i ≠ c0 := fun i => dk_ne _ _ i (by simp)
  have o₁₀ : ∀ i, dk (pnsCodeData R) (eb C) i ≠ c1 := fun i => dk_ne _ _ i (by simp)
  have o₁₁ : ∀ i, dk (pnsCodeData R) (eb C) i ≠ tt := fun i => dk_ne _ _ i (by simp)
  have o₁₂ : ∀ i, dk (pnsCodeData R) (eb C) i ≠ vv := fun i => dk_ne _ _ i (by simp)
  have o₁₃ : ∀ i, dk (pnsCodeData R) (eb C) i ≠ pA := fun i => dk_ne _ _ i (by simp)
  have o₁₄ : ∀ i, dk (pnsCodeData R) (eb C) i ≠ tg := fun i => dk_ne _ _ i (by simp)
  have o₁₅ : ∀ i, dk (pnsCodeData R) (eb C) i ≠ pU := fun i => dk_ne _ _ i (by simp)
  have o₁₆ : ∀ i, dk (pnsCodeData R) (eb C) i ≠ pN := fun i => dk_ne _ _ i (by simp)
  have p₁ : ∀ i j, dk (pnsCodeData R) (eb C) i ≠ lB (pnsCodeData R) C j := fun i j =>
    dk_ne _ _ i (by simp only [lB]; omega)
  have q₁ : ∀ k, GMachineDriver.bank k ≠ (GMachineDriver.sp : Fin (14 + (pnsCodeData R).r)) :=
    fun k => GMachineDriver.bank_ne (by simp)
  have q₂ : ∀ k, GMachineDriver.bank k ≠ (GMachineDriver.tag : Fin (14 + (pnsCodeData R).r)) :=
    fun k => GMachineDriver.bank_ne (by simp)
  have q₃ : ∀ k, GMachineDriver.bank k ≠ (GMachineDriver.fuel : Fin (14 + (pnsCodeData R).r)) :=
    fun k => GMachineDriver.bank_ne (by simp)
  have q₄ : ∀ k, GMachineDriver.bank k ≠ (GMachineDriver.ptr : Fin (14 + (pnsCodeData R).r)) :=
    fun k => GMachineDriver.bank_ne (by simp)
  have q₅ : ∀ k, GMachineDriver.bank k ≠ (GMachineDriver.pnone : Fin (14 + (pnsCodeData R).r)) :=
    fun k => GMachineDriver.bank_ne (by simp)
  have q₆ : ∀ k, GMachineDriver.bank k ≠ (GMachineDriver.frontier : Fin (14 + (pnsCodeData R).r)) :=
    fun k => GMachineDriver.bank_ne (by simp)
  show ∃ y, ExecWithin w (programOf (pnsCodeData R) C) x y _ ∧ _
  unfold programOf setup epilogue
  wram_exec [hf, hPT, hnn, hbeta, hhalf]
  refine WP.name fun x₁ hx₁ => ?_
  have m₁ : ∀ c < f, x₁.mem c = x.mem c := fun c hc => by subst hx₁; wram_simp
  have v₀ : x₁.mem f = m := by subst hx₁; wram_simp
  have v₁ : x₁.mem (f + 1) = PT := by subst hx₁; wram_simp
  have v₂ : x₁.mem (f + 1 + 1) = 0 := by subst hx₁; wram_simp
  have r₁ : x₁.regs (dk (pnsCodeData R) (eb C) GMachineDriver.sp) = 0 := by subst hx₁; wram_simp
  have r₂ : x₁.regs (dk (pnsCodeData R) (eb C) GMachineDriver.tag) = 0 := by subst hx₁; wram_simp
  have r₃ : x₁.regs (dk (pnsCodeData R) (eb C) GMachineDriver.fuel) = m + 1 := by subst hx₁; wram_simp
  have r₄ : x₁.regs (dk (pnsCodeData R) (eb C) GMachineDriver.ptr) = f := by subst hx₁; wram_simp
  have r₅ : x₁.regs (dk (pnsCodeData R) (eb C) GMachineDriver.pnone) = f + 1 + 1 := by subst hx₁; wram_simp
  have r₆ : x₁.regs (dk (pnsCodeData R) (eb C) GMachineDriver.frontier) = f + 1 + 1 + 1 := by
    subst hx₁; wram_simp
  have r₈ : x₁.regs (dk (pnsCodeData R) (eb C) (GMachineDriver.bank (pnsCodeData R).beta)) = radix w := by
    subst hx₁; wram_simp
  have r₉ : x₁.regs (dk (pnsCodeData R) (eb C) (GMachineDriver.bank (pnsCodeData R).half)) = w / 2 := by
    subst hx₁; wram_simp
  have s₁ : x₁.regs pT = PT := by subst hx₁; wram_simp [hPT]
  have s₂ : x₁.regs nn = m := by subst hx₁; wram_simp [hnn]
  have s₄ : x₁.regs beta = radix w := by subst hx₁; wram_simp [hbeta]
  have s₅ : x₁.regs half = w / 2 := by subst hx₁; wram_simp [hhalf]
  have s₆ : x₁.regs c0 = 0 := by subst hx₁; wram_simp
  have s₇ : x₁.regs c1 = 1 := by subst hx₁; wram_simp
  have hrep : GMachineDriver.Rep Tr none w (x₁.comap (dk (pnsCodeData R) (eb C))) cfg := by
    refine GMachineDriver.Rep.init Tr (k := m + 1) (rq := ⟨m, T⟩) r₁ r₂ r₃ fk ?_ trivial ?_ r₈ r₉
    · show PnsReqAt m T.length w x₁.mem (x₁.regs (dk (pnsCodeData R) (eb C) GMachineDriver.ptr)) ⟨m, T⟩
        (x₁.regs (dk (pnsCodeData R) (eb C) GMachineDriver.frontier))
      rw [r₄, r₆]
      refine ⟨by omega, v₀, le_rfl, rfl, ?_⟩
      rw [v₁]
      exact (hT.mono_mem m₁).mono (by omega)
    · show PnsAnsAt O m T.length w x₁.mem (x₁.regs (dk (pnsCodeData R) (eb C) GMachineDriver.pnone)) none
        (x₁.regs (dk (pnsCodeData R) (eb C) GMachineDriver.frontier))
      rw [r₅, r₆]
      exact ⟨by omega, v₂⟩
  have hfit₁ : Fits w (f + 1 + 1 + 1 + GMachineDriver.alloc Tr none w gas cfg) :=
    hfit.of_le (by omega)
  wram_call (GMachineDriver.exec_rename Tr (fun h => h) hinj hw x₁ hrun hrep r₆ hfit₁)
    with y₁ ⟨⟨hans, -⟩, hlo, hhi, hmem, -, hout⟩
  obtain ⟨PA, hPA⟩ : ∃ p, y₁.regs (dk (pnsCodeData R) (eb C) GMachineDriver.ptr) = p := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁⟩ : ∃ q, y₁.regs (dk (pnsCodeData R) (eb C) GMachineDriver.frontier) = q := ⟨_, rfl⟩
  have hans' : PnsAnsAt O m T.length w y₁.mem PA (pnsLoop O (m + 1) ⟨m, T⟩) F₁ := by
    rw [← hPA, ← hF₁]; exact hans
  have hlo' : f + 1 + 1 + 1 ≤ F₁ := by rw [← hF₁]; exact hlo
  have hhi' : F₁ ≤ f + 1 + 1 + 1 + GMachineDriver.time Tr none w gas cfg := by
    rw [← hF₁]; exact hhi
  have t₁ : y₁.regs beta = radix w := by rw [hout beta fun k => o₄ k, s₄]
  have t₂ : y₁.regs half = w / 2 := by rw [hout half fun k => o₅ k, s₅]
  have t₃ : y₁.regs pT = PT := by rw [hout pT fun k => o₁ k, s₁]
  have t₄ : y₁.regs nn = m := by rw [hout nn fun k => o₂ k, s₂]
  have t₆ : y₁.regs c0 = 0 := by rw [hout c0 fun k => o₉ k, s₆]
  have t₇ : y₁.regs c1 = 1 := by rw [hout c1 fun k => o₁₀ k, s₇]
  have mT₁ : ∀ c < f, y₁.mem c = x.mem c := fun c hc => by rw [hmem c (by omega), m₁ c hc]
  have hT₁ : PermListAt w y₁.mem PT T F₁ := (hT.mono_mem mT₁).mono (by omega)
  wram_exec [hPA, hF₁]
  unfold evalCode
  cases ha : pnsLoop O (m + 1) ⟨m, T⟩ with
  | none =>
    rw [ha] at hans'
    obtain ⟨hPAlt, hPA0⟩ := hans'
    have hpns : pns O T = none := by unfold pns; rw [ha]; rfl
    have fF : Fits w (F₁ + 1) := hfit.of_le (by omega)
    wram_exec [hPA0, t₆, t₇]
    refine ⟨?_, ?_, ?_, fun c hc => ?_, ?_⟩
    · rw [hpns]
      wram_simp
      exact ⟨by omega, by simp⟩
    · wram_simp; omega
    · wram_simp; omega
    · wram_simp
      rw [mT₁ c hc]
    · intro i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl
      · wram_simp; rw [t₃, hPT]
      · wram_simp; rw [t₄, hnn]
      · wram_simp; rw [t₁, hbeta]
      · wram_simp; rw [t₂, hhalf]
  | some ps =>
    rw [ha] at hans'
    obtain ⟨hPAlt, hPA1, k, U, N, hps, hk, hkm, hUs, hNl, hU, hN⟩ := hans'
    have hpns : pns O T = some (N.map (slpMap O U T)) := by
      unfold pns; rw [ha, hps]; simp only [Option.map_some, map_eval_progOf]
    obtain ⟨PU, hPU⟩ : ∃ v, y₁.mem (PA + 1 + 1) = v := ⟨_, rfl⟩
    obtain ⟨PN, hPN⟩ : ∃ v, y₁.mem (PA + 1 + 1 + 1) = v := ⟨_, rfl⟩
    have hU' : PermListAt w y₁.mem PU U F₁ := by
      rw [← hPU, show PA + 1 + 1 = PA + 2 by omega]; exact hU
    have hN' : PermListAt w y₁.mem PN N F₁ := by
      rw [← hPN, show PA + 1 + 1 + 1 = PA + 3 by omega]; exact hN
    have hE1 : SLPMapListW.time C k m U.length N.length ≤
        SLPMapListW.time C m m T.length ((m + m * m) * (m + m * m)) := by
      rw [hUs]; exact slpMapListTime_mono C hkm hNl
    have hE2 : SLPMapListW.alloc C k m U.length N.length ≤
        SLPMapListW.alloc C m m T.length ((m + m * m) * (m + m * m)) := by
      rw [hUs]; exact slpMapListAlloc_mono C hkm hNl
    have hEB : evalB C m T.length = SLPMapListW.time C m m T.length ((m + m * m) * (m + m * m)) +
        SLPMapListW.alloc C m m T.length ((m + m * m) * (m + m * m)) := rfl
    have fPA : Fits w (PA + 1 + 1 + 1) := hfit.of_le (by omega)
    have fPA2 : Fits w (PA + 1 + 1) := hfit.of_le (by omega)
    have fPA1 : Fits w (PA + 1) := hfit.of_le (by omega)
    have hLi := lB_injective (pnsCodeData R) C
    have lne : ∀ i j : Fin (16 + SLPMapListW.bk C), i.val ≠ j.val →
        lB (pnsCodeData R) C i ≠ lB (pnsCodeData R) C j :=
      fun i j h e => h (congrArg Fin.val (hLi e))
    have bb1 : lS (D := pnsCodeData R) (C := C) ≠ lT := lne _ _ (by simp)
    have bb2 : lS (D := pnsCodeData R) (C := C) ≠ lU := lne _ _ (by simp)
    have bb3 : lS (D := pnsCodeData R) (C := C) ≠ lM := lne _ _ (by simp)
    have bb4 : lS (D := pnsCodeData R) (C := C) ≠ lBeta := lne _ _ (by simp)
    have bb5 : lS (D := pnsCodeData R) (C := C) ≠ lHalf := lne _ _ (by simp)
    have bb6 : lS (D := pnsCodeData R) (C := C) ≠ lFr := lne _ _ (by simp)
    have bb7 : lS (D := pnsCodeData R) (C := C) ≠ lRes := lne _ _ (by simp)
    have bb8 : lT (D := pnsCodeData R) (C := C) ≠ lS := lne _ _ (by simp)
    have bb9 : lT (D := pnsCodeData R) (C := C) ≠ lU := lne _ _ (by simp)
    have bb10 : lT (D := pnsCodeData R) (C := C) ≠ lM := lne _ _ (by simp)
    have bb11 : lT (D := pnsCodeData R) (C := C) ≠ lBeta := lne _ _ (by simp)
    have bb12 : lT (D := pnsCodeData R) (C := C) ≠ lHalf := lne _ _ (by simp)
    have bb13 : lT (D := pnsCodeData R) (C := C) ≠ lFr := lne _ _ (by simp)
    have bb14 : lT (D := pnsCodeData R) (C := C) ≠ lRes := lne _ _ (by simp)
    have bb15 : lU (D := pnsCodeData R) (C := C) ≠ lS := lne _ _ (by simp)
    have bb16 : lU (D := pnsCodeData R) (C := C) ≠ lT := lne _ _ (by simp)
    have bb17 : lU (D := pnsCodeData R) (C := C) ≠ lM := lne _ _ (by simp)
    have bb18 : lU (D := pnsCodeData R) (C := C) ≠ lBeta := lne _ _ (by simp)
    have bb19 : lU (D := pnsCodeData R) (C := C) ≠ lHalf := lne _ _ (by simp)
    have bb20 : lU (D := pnsCodeData R) (C := C) ≠ lFr := lne _ _ (by simp)
    have bb21 : lU (D := pnsCodeData R) (C := C) ≠ lRes := lne _ _ (by simp)
    have bb22 : lM (D := pnsCodeData R) (C := C) ≠ lS := lne _ _ (by simp)
    have bb23 : lM (D := pnsCodeData R) (C := C) ≠ lT := lne _ _ (by simp)
    have bb24 : lM (D := pnsCodeData R) (C := C) ≠ lU := lne _ _ (by simp)
    have bb25 : lM (D := pnsCodeData R) (C := C) ≠ lBeta := lne _ _ (by simp)
    have bb26 : lM (D := pnsCodeData R) (C := C) ≠ lHalf := lne _ _ (by simp)
    have bb27 : lM (D := pnsCodeData R) (C := C) ≠ lFr := lne _ _ (by simp)
    have bb28 : lM (D := pnsCodeData R) (C := C) ≠ lRes := lne _ _ (by simp)
    have bb29 : lBeta (D := pnsCodeData R) (C := C) ≠ lS := lne _ _ (by simp)
    have bb30 : lBeta (D := pnsCodeData R) (C := C) ≠ lT := lne _ _ (by simp)
    have bb31 : lBeta (D := pnsCodeData R) (C := C) ≠ lU := lne _ _ (by simp)
    have bb32 : lBeta (D := pnsCodeData R) (C := C) ≠ lM := lne _ _ (by simp)
    have bb33 : lBeta (D := pnsCodeData R) (C := C) ≠ lHalf := lne _ _ (by simp)
    have bb34 : lBeta (D := pnsCodeData R) (C := C) ≠ lFr := lne _ _ (by simp)
    have bb35 : lBeta (D := pnsCodeData R) (C := C) ≠ lRes := lne _ _ (by simp)
    have bb36 : lHalf (D := pnsCodeData R) (C := C) ≠ lS := lne _ _ (by simp)
    have bb37 : lHalf (D := pnsCodeData R) (C := C) ≠ lT := lne _ _ (by simp)
    have bb38 : lHalf (D := pnsCodeData R) (C := C) ≠ lU := lne _ _ (by simp)
    have bb39 : lHalf (D := pnsCodeData R) (C := C) ≠ lM := lne _ _ (by simp)
    have bb40 : lHalf (D := pnsCodeData R) (C := C) ≠ lBeta := lne _ _ (by simp)
    have bb41 : lHalf (D := pnsCodeData R) (C := C) ≠ lFr := lne _ _ (by simp)
    have bb42 : lHalf (D := pnsCodeData R) (C := C) ≠ lRes := lne _ _ (by simp)
    have bb43 : lFr (D := pnsCodeData R) (C := C) ≠ lS := lne _ _ (by simp)
    have bb44 : lFr (D := pnsCodeData R) (C := C) ≠ lT := lne _ _ (by simp)
    have bb45 : lFr (D := pnsCodeData R) (C := C) ≠ lU := lne _ _ (by simp)
    have bb46 : lFr (D := pnsCodeData R) (C := C) ≠ lM := lne _ _ (by simp)
    have bb47 : lFr (D := pnsCodeData R) (C := C) ≠ lBeta := lne _ _ (by simp)
    have bb48 : lFr (D := pnsCodeData R) (C := C) ≠ lHalf := lne _ _ (by simp)
    have bb49 : lFr (D := pnsCodeData R) (C := C) ≠ lRes := lne _ _ (by simp)
    have bb50 : lRes (D := pnsCodeData R) (C := C) ≠ lS := lne _ _ (by simp)
    have bb51 : lRes (D := pnsCodeData R) (C := C) ≠ lT := lne _ _ (by simp)
    have bb52 : lRes (D := pnsCodeData R) (C := C) ≠ lU := lne _ _ (by simp)
    have bb53 : lRes (D := pnsCodeData R) (C := C) ≠ lM := lne _ _ (by simp)
    have bb54 : lRes (D := pnsCodeData R) (C := C) ≠ lBeta := lne _ _ (by simp)
    have bb55 : lRes (D := pnsCodeData R) (C := C) ≠ lHalf := lne _ _ (by simp)
    have bb56 : lRes (D := pnsCodeData R) (C := C) ≠ lFr := lne _ _ (by simp)
    have bo0 : ∀ j, lB (pnsCodeData R) C j ≠ pT := fun j => lB_ne _ C j _ (by simp)
    have bo1 : ∀ j, lB (pnsCodeData R) C j ≠ nn := fun j => lB_ne _ C j _ (by simp)
    have bo2 : ∀ j, lB (pnsCodeData R) C j ≠ beta := fun j => lB_ne _ C j _ (by simp)
    have bo3 : ∀ j, lB (pnsCodeData R) C j ≠ half := fun j => lB_ne _ C j _ (by simp)
    have bo4 : ∀ j, lB (pnsCodeData R) C j ≠ frontier := fun j => lB_ne _ C j _ (by simp)
    have bo5 : ∀ j, lB (pnsCodeData R) C j ≠ res := fun j => lB_ne _ C j _ (by simp)
    have bo6 : ∀ j, lB (pnsCodeData R) C j ≠ c0 := fun j => lB_ne _ C j _ (by simp)
    have bo7 : ∀ j, lB (pnsCodeData R) C j ≠ c1 := fun j => lB_ne _ C j _ (by simp)
    have bo8 : ∀ j, lB (pnsCodeData R) C j ≠ tt := fun j => lB_ne _ C j _ (by simp)
    have bo9 : ∀ j, lB (pnsCodeData R) C j ≠ vv := fun j => lB_ne _ C j _ (by simp)
    have bo10 : ∀ j, lB (pnsCodeData R) C j ≠ pA := fun j => lB_ne _ C j _ (by simp)
    have bo11 : ∀ j, lB (pnsCodeData R) C j ≠ tg := fun j => lB_ne _ C j _ (by simp)
    have bo12 : ∀ j, lB (pnsCodeData R) C j ≠ pU := fun j => lB_ne _ C j _ (by simp)
    have bo13 : ∀ j, lB (pnsCodeData R) C j ≠ pN := fun j => lB_ne _ C j _ (by simp)
    wram_exec [hPA1, t₆, t₇, hPU, hPN]
    refine WP.name fun y₂ hy₂ => ?_
    have em₂ : y₂.mem = y₁.mem := by subst hy₂; rfl
    have hcall := (SLPMapListW.exec C hw (y₂.comap (lB (pnsCodeData R) C)) (a := k) (b := m) (f := F₁)
        (S := U) (T := T) (U := N)
        (by show y₂.regs lFr = F₁; subst hy₂; wram_simp [hF₁])
        (by show y₂.regs lM = m; subst hy₂; wram_simp [t₄])
        (by show y₂.regs lBeta = radix w; subst hy₂; wram_simp [t₁])
        (by show y₂.regs lHalf = w / 2; subst hy₂; wram_simp [t₂])
        (by show PermListAt w y₂.mem (y₂.regs lS) U F₁; rw [em₂]; subst hy₂
            wram_simp [hPU]; exact hU')
        (by show PermListAt w y₂.mem (y₂.regs lT) T F₁; rw [em₂]; subst hy₂
            wram_simp [t₃]; exact hT₁)
        (by show PermListAt w y₂.mem (y₂.regs lU) N F₁; rw [em₂]; subst hy₂
            wram_simp [hPN]; exact hN')
        (hfit.of_le (by omega)))
    wram_call hcall renamed hLi with y₃ ⟨⟨hres₃, hL₃, hfr₃, hmem₃, -, -, -, -, -, -⟩, hout₃⟩
    have k₃ : ∀ q, q.val < 14 + (pnsCodeData R).r + 16 → y₃.regs q = y₂.regs q := fun q hq =>
      hout₃ q fun j => lB_ne (pnsCodeData R) C j q hq
    obtain ⟨F₃, hF₃⟩ : ∃ v, y₃.regs lFr = v := ⟨_, rfl⟩
    have hres₃' : y₃.regs lRes = F₁ := hres₃
    have hL₃' : PermListAt w y₃.mem F₁ (N.map (slpMap O U T)) F₃ := by rw [← hF₃]; exact hL₃
    have hfr₃' : F₃ ≤ F₁ + SLPMapListW.alloc C k m U.length N.length := by rw [← hF₃]; exact hfr₃
    have hlo₃ : F₁ + 1 + (N.map (slpMap O U T)).length ≤ F₃ := hL₃'.1
    have fF₃ : Fits w (F₃ + 1) := hfit.of_le (by omega)
    have fF₃' : Fits w (F₃ + 1 + 1) := hfit.of_le (by omega)
    have y₂c1 : y₂.regs c1 = 1 := by subst hy₂; wram_simp [t₇]
    wram_exec [hres₃', hF₃, k₃ c1 (by simp), y₂c1]
    have m₃ : ∀ c < F₁, y₃.mem c = y₁.mem c := fun c hc => by rw [hmem₃ c hc, em₂]
    refine ⟨?_, ?_, ?_, fun c hc => ?_, ?_⟩
    · rw [hpns]
      wram_simp [y₂c1]
      refine ⟨by omega, by simp, ?_⟩
      simp only [Function.update_self]
      refine (hL₃'.mono_mem fun a ha => ?_).mono (by omega)
      rw [Function.update_of_ne (show a ≠ F₃ + 1 by omega),
        Function.update_of_ne (show a ≠ F₃ by omega)]
    · wram_simp; omega
    · wram_simp; omega
    · wram_simp
      rw [m₃ c (by omega), mT₁ c hc]
    · intro i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl
      · wram_simp; rw [k₃ pT (by simp)]; subst hy₂; wram_simp; rw [t₃, hPT]
      · wram_simp; rw [k₃ nn (by simp)]; subst hy₂; wram_simp; rw [t₄, hnn]
      · wram_simp; rw [k₃ beta (by simp)]; subst hy₂; wram_simp; rw [t₁, hbeta]
      · wram_simp; rw [k₃ half (by simp)]; subst hy₂; wram_simp; rw [t₂, hhalf]

end PnsW

end ShortestVectorLIP.WordRAM.KL90W
