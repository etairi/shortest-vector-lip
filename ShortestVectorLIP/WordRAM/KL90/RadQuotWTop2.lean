import ShortestVectorLIP.WordRAM.KL90.RadQuotWTop

/-!
# [KL90] stage W9 on the word RAM: the top level of RadQ

The program of P16(i) for every normal `K` (`radQuot O sf gG gK`, `Algorithm/KL90/RadQuot.lean`):
`[]` if `gG = []` (`radQuot_nil`), otherwise the embedding of `RadQuotWTop.lean`, RadQ on the
generic driver (`WordRAM/Machine/GDriver.lean`) with the transition code `RadW.radTrans` in degree
`D = N + N²` with fuel `N² + 1`, and the pullback `PreimageGensW`. No result of the paper is proved
here.

## The driver stage `RadTopW.runCode C Dd` (`RadTopW.run_exec`)

The environment cell `D` and the request record `[→gG', →gK']` at the frontier, the initial
configuration of the driver (empty stack, fuel `N² + 1`, the default answer `[]` at `pE`), the
driver of the reference transition code with the code part `Dd` (`GMachineDriver.program_eq_codeData`),
and `PreimageGensW` on `(gG, gG', answer)`.

## Main results

* `RadTopW.program C R Z F`: **one fixed program** (`programOf C (RadW.radCodeData C R Z F)`).
* `RadTopW.exec`: the program writes `radQuot O sf gG gK` within `topTime C R Z F w gG gK`
  instructions.
-/

namespace ShortestVectorLIP.WordRAM.KL90W

open Cslib.WordRAM Cslib.WordRAM.Multiword
open ShortestVectorLIP.WordRAM
open Algorithm Algorithm.KL90

namespace RadTopW

variable {O : MembershipOracle} {sf : SocleFactorsFn}

/-! ### The driver bank and the bank registers of `PreimageGensW` -/

/-- The driver bank: the prefix `Fin (14 + Dd.r)`. -/
def dk (C : MembershipCode O) (Dd : GCodeData) :
    Fin (14 + Dd.r) → Fin (14 + Dd.r + 32 + (16 + PreimageGensW.bk C)) :=
  Fin.castLE (by omega)

theorem dk_injective (C : MembershipCode O) (Dd : GCodeData) : (dk C Dd).Injective :=
  Fin.castLE_injective _

theorem dk_ne (C : MembershipCode O) (Dd : GCodeData) (i : Fin (14 + Dd.r))
    {q : Fin (14 + Dd.r + 32 + (16 + PreimageGensW.bk C))} (hq : 14 + Dd.r ≤ (q : ℕ)) :
    dk C Dd i ≠ q := fun e => by
  have h₁ := congrArg Fin.val e
  simp only [dk, Fin.val_castLE] at h₁
  have := i.2
  omega

section BankRegs

variable {C : MembershipCode O} {z : ℕ}

/-- `PreimageGensW.pS`. -/
abbrev gS : Fin (z + 32 + (16 + PreimageGensW.bk C)) := ⟨z + 32 + 0, by have := le_preBk C; omega⟩
/-- `PreimageGensW.pT`. -/
abbrev gT : Fin (z + 32 + (16 + PreimageGensW.bk C)) := ⟨z + 32 + 1, by have := le_preBk C; omega⟩
/-- `PreimageGensW.pU`. -/
abbrev gU : Fin (z + 32 + (16 + PreimageGensW.bk C)) := ⟨z + 32 + 2, by have := le_preBk C; omega⟩
/-- `PreimageGensW.nn`. -/
abbrev gnn : Fin (z + 32 + (16 + PreimageGensW.bk C)) :=
  ⟨z + 32 + 3, by have := le_preBk C; omega⟩
/-- `PreimageGensW.mm`. -/
abbrev gmm : Fin (z + 32 + (16 + PreimageGensW.bk C)) :=
  ⟨z + 32 + 4, by have := le_preBk C; omega⟩
/-- `PreimageGensW.beta`. -/
abbrev gbeta : Fin (z + 32 + (16 + PreimageGensW.bk C)) :=
  ⟨z + 32 + 5, by have := le_preBk C; omega⟩
/-- `PreimageGensW.half`. -/
abbrev ghalf : Fin (z + 32 + (16 + PreimageGensW.bk C)) :=
  ⟨z + 32 + 6, by have := le_preBk C; omega⟩
/-- `PreimageGensW.frontier`. -/
abbrev gfr : Fin (z + 32 + (16 + PreimageGensW.bk C)) :=
  ⟨z + 32 + 7, by have := le_preBk C; omega⟩
/-- `PreimageGensW.res`. -/
abbrev gres : Fin (z + 32 + (16 + PreimageGensW.bk C)) :=
  ⟨z + 32 + 8, by have := le_preBk C; omega⟩

end BankRegs

/-! ### The driver stage -/

/-- **The driver stage**: the environment cell and the request record, the initial configuration,
the driver of the reference transition code with the code part `Dd`, and the pullback. -/
def runCode (C : MembershipCode O) (Dd : GCodeData) :
    Code .standard (14 + Dd.r + 32 + (16 + PreimageGensW.bk C)) :=
  .seq (ram[ t ← frontier; *t ← dD; pEnv ← t; t ← t + c1; pRq ← t; *t ← pG2; t ← t + c1;
    *t ← pK2; frontier ← t + c1; vv ← n2 + c1 ]) <|
  .seq (.op (.copy (dk C Dd GMachineDriver.sp) c0)) <|
  .seq (.op (.copy (dk C Dd GMachineDriver.tag) c0)) <|
  .seq (.op (.copy (dk C Dd GMachineDriver.fuel) vv)) <|
  .seq (.op (.copy (dk C Dd GMachineDriver.ptr) pRq)) <|
  .seq (.op (.copy (dk C Dd GMachineDriver.pnone) pE)) <|
  .seq (.op (.copy (dk C Dd GMachineDriver.frontier) frontier)) <|
  .seq (.op (.copy (dk C Dd (GMachineDriver.bank Dd.env)) pEnv)) <|
  .seq (.op (.copy (dk C Dd (GMachineDriver.bank Dd.beta)) beta)) <|
  .seq (.op (.copy (dk C Dd (GMachineDriver.bank Dd.half)) half)) <|
  .seq ((GMachineDriver.program (GMachineDriver.gRefCode Dd)).rename (dk C Dd)) <|
  .seq (.op (.copy pAns (dk C Dd GMachineDriver.ptr))) <|
  .seq (.op (.copy frontier (dk C Dd GMachineDriver.frontier))) <|
  ram[ gS ← pG; gT ← pG2; gU ← pAns; gnn ← nN; gmm ← dD; gbeta ← beta; ghalf ← half;
    gfr ← frontier; ⟪(PreimageGensW.program C).rename (tbk C le_rfl)⟫; res ← gres;
    frontier ← gfr ]

/-- The request of RadQ at the top level: the embedded generators. -/
abbrev radTopReq {N : ℕ} (gG gK : List (Equiv.Perm (Fin N))) :
    List (Equiv.Perm (Fin (N + N * N))) × List (Equiv.Perm (Fin (N + N * N))) :=
  (gG.map (radEmb N), gK.map (radEmb N))

/-- The gas of the driver: twice the executed calls of RadQ with fuel `N² + 1`. -/
abbrev radGas (O : MembershipOracle) (sf : SocleFactorsFn) {N : ℕ}
    (gG gK : List (Equiv.Perm (Fin N))) : ℕ :=
  2 * GMachine.execNodes (radCo O sf) [] (fun _ => 1) (radQStep O sf) (N * N + 1)
    (radTopReq gG gK)

/-- The instruction bound of the driver. -/
def drvTime (C : MembershipCode O) (R : RadImagesCodeW O) (Z : CentralizerCodeW O)
    (F : SocleFactorsCodeW O sf) (w : ℕ) {N : ℕ} (gG gK : List (Equiv.Perm (Fin N))) : ℕ :=
  GMachineDriver.time (RadW.radTrans C R Z F (N + N * N)) [] w (radGas O sf gG gK)
    (GMachine.Config.init (N * N + 1) (radTopReq gG gK))

/-- The instruction bound of the driver stage (it also bounds the allocation). -/
def runTime (C : MembershipCode O) (R : RadImagesCodeW O) (Z : CentralizerCodeW O)
    (F : SocleFactorsCodeW O sf) (w : ℕ) {N : ℕ} (gG gK : List (Equiv.Perm (Fin N))) : ℕ :=
  drvTime C R Z F w gG gK +
    PreimageGensW.time C N (N + N * N) gG.length gG.length
      (radQ O sf (N * N + 1) (radTopReq gG gK)).length +
    PreimageGensW.alloc C N (N + N * N) gG.length gG.length
      (radQ O sf (N * N + 1) (radTopReq gG gK)).length + N * N + 60

set_option maxHeartbeats 16000000 in
/-- **The driver stage.** With `N`, `N²`, `N + N²` in `nN`, `n2`, `dD`, the empty list at `pE`,
`gG` at `pG` and `gG' = gG.map (radEmb N)`, `gK' = gK.map (radEmb N)` at `pG2`, `pK2` below the
frontier `F₀`, the program writes `radQuot O sf gG gK` at `res`. -/
theorem run_exec (C : MembershipCode O) (R : RadImagesCodeW O) (Z : CentralizerCodeW O)
    (F : SocleFactorsCodeW O sf) {w : ℕ} (hw : 2 ≤ w)
    (y : Data (14 + (RadW.radCodeData C R Z F).r + 32 + (16 + PreimageGensW.bk C))) {N F₀ : ℕ}
    {gG gK : List (Equiv.Perm (Fin N))} (hbeta : y.regs beta = radix w)
    (hhalf : y.regs half = w / 2) (hfr : y.regs frontier = F₀) (hc0 : y.regs c0 = 0)
    (hc1 : y.regs c1 = 1) (hnN : y.regs nN = N) (hn2 : y.regs n2 = N * N)
    (hdD : y.regs dD = N + N * N) (hE : y.regs pE < F₀) (hE0 : y.mem (y.regs pE) = 0)
    (hG : PermListAt w y.mem (y.regs pG) gG F₀)
    (hG2 : PermListAt w y.mem (y.regs pG2) (gG.map (radEmb N)) F₀)
    (hK2 : PermListAt w y.mem (y.regs pK2) (gK.map (radEmb N)) F₀)
    (hfit : Fits w (F₀ + runTime C R Z F w gG gK)) :
    ∃ z, ExecWithin w (runCode C (RadW.radCodeData C R Z F)) y z (runTime C R Z F w gG gK) ∧
      PermListAt w z.mem (z.regs res) (radQuot O sf gG gK) (z.regs frontier) ∧
      F₀ ≤ z.regs frontier ∧ z.regs frontier ≤ F₀ + runTime C R Z F w gG gK ∧
      (∀ a < F₀, z.mem a = y.mem a) ∧ z.regs pG = y.regs pG ∧ z.regs pK = y.regs pK ∧
      z.regs beta = radix w ∧ z.regs half = w / 2 := by
  set T := RadW.radTrans C R Z F (N + N * N) with hT
  set gas := radGas O sf gG gK with hgas
  set cfg : GMachine.Config (radCo O sf (n := N + N * N)).σ
    (List (Equiv.Perm (Fin (N + N * N))) × List (Equiv.Perm (Fin (N + N * N))))
    (List (Equiv.Perm (Fin (N + N * N)))) := GMachine.Config.init (N * N + 1) (radTopReq gG gK)
    with hcfg
  have hrun : gMachineRun (radCo O sf) [] gas cfg =
      some (radQ O sf (N * N + 1) (radTopReq gG gK)) :=
    GMachine.gMachineRun_eq_fuelRec_of_nodes [] (radCo_computes (O := O) (sf := sf))
      (N * N + 1) (radTopReq gG gK) le_rfl
  have hal := GMachineDriver.alloc_le_time T [] w gas cfg
  have htime : runTime C R Z F w gG gK = GMachineDriver.time T [] w gas cfg +
      PreimageGensW.time C N (N + N * N) gG.length gG.length
        (radQ O sf (N * N + 1) (radTopReq gG gK)).length +
      PreimageGensW.alloc C N (N + N * N) gG.length gG.length
        (radQ O sf (N * N + 1) (radTopReq gG gK)).length + N * N + 60 := rfl
  have hinj := dk_injective C (RadW.radCodeData C R Z F)
  obtain ⟨PE, hPE⟩ : ∃ p, y.regs pE = p := ⟨_, rfl⟩
  obtain ⟨PG, hPG⟩ : ∃ p, y.regs pG = p := ⟨_, rfl⟩
  obtain ⟨PG2, hPG2⟩ : ∃ p, y.regs pG2 = p := ⟨_, rfl⟩
  obtain ⟨PK2, hPK2⟩ : ∃ p, y.regs pK2 = p := ⟨_, rfl⟩
  rw [hPE] at hE hE0
  rw [hPG] at hG
  rw [hPG2] at hG2
  rw [hPK2] at hK2
  rw [htime] at hfit
  have h1 : Fits w 1 := hfit.of_le (by omega)
  have g₁ : Fits w (F₀ + 1) := hfit.of_le (by omega)
  have g₂ : Fits w (F₀ + 1 + 1) := hfit.of_le (by omega)
  have g₃ : Fits w (F₀ + 1 + 1 + 1) := hfit.of_le (by omega)
  have fk : Fits w (N * N + 1) := hfit.of_le (by omega)
  have b₁ : GMachineDriver.bank (RadW.radCodeData C R Z F).env ≠ GMachineDriver.bank (RadW.radCodeData C R Z F).beta := by
    have h := T.roles_ne
    exact fun e => h.2.2.2.2.2.2.2.2.2.2.2.1 (GMachineDriver.bank_injective e)
  have b₂ : GMachineDriver.bank (RadW.radCodeData C R Z F).env ≠ GMachineDriver.bank (RadW.radCodeData C R Z F).half := by
    have h := T.roles_ne
    exact fun e => h.2.2.2.2.2.2.2.2.2.2.2.2.1 (GMachineDriver.bank_injective e)
  have b₃ : GMachineDriver.bank (RadW.radCodeData C R Z F).beta ≠ GMachineDriver.bank (RadW.radCodeData C R Z F).half := by
    have h := T.roles_ne
    exact fun e => h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (GMachineDriver.bank_injective e)
  have o₁ : ∀ i, dk C (RadW.radCodeData C R Z F) i ≠ pG := fun i => dk_ne _ _ i (by simp)
  have o₂ : ∀ i, dk C (RadW.radCodeData C R Z F) i ≠ pK := fun i => dk_ne _ _ i (by simp)
  have o₃ : ∀ i, dk C (RadW.radCodeData C R Z F) i ≠ beta := fun i => dk_ne _ _ i (by simp)
  have o₄ : ∀ i, dk C (RadW.radCodeData C R Z F) i ≠ half := fun i => dk_ne _ _ i (by simp)
  have o₅ : ∀ i, dk C (RadW.radCodeData C R Z F) i ≠ frontier := fun i => dk_ne _ _ i (by simp)
  have o₆ : ∀ i, dk C (RadW.radCodeData C R Z F) i ≠ c0 := fun i => dk_ne _ _ i (by simp)
  have o₇ : ∀ i, dk C (RadW.radCodeData C R Z F) i ≠ c1 := fun i => dk_ne _ _ i (by simp)
  have o₈ : ∀ i, dk C (RadW.radCodeData C R Z F) i ≠ t := fun i => dk_ne _ _ i (by simp)
  have o₉ : ∀ i, dk C (RadW.radCodeData C R Z F) i ≠ nN := fun i => dk_ne _ _ i (by simp)
  have o₁₀ : ∀ i, dk C (RadW.radCodeData C R Z F) i ≠ dD := fun i => dk_ne _ _ i (by simp)
  have o₁₁ : ∀ i, dk C (RadW.radCodeData C R Z F) i ≠ pE := fun i => dk_ne _ _ i (by simp)
  have o₁₂ : ∀ i, dk C (RadW.radCodeData C R Z F) i ≠ pG2 := fun i => dk_ne _ _ i (by simp)
  have o₁₃ : ∀ i, dk C (RadW.radCodeData C R Z F) i ≠ pEnv := fun i => dk_ne _ _ i (by simp)
  have o₁₄ : ∀ i, dk C (RadW.radCodeData C R Z F) i ≠ pRq := fun i => dk_ne _ _ i (by simp)
  have o₁₅ : ∀ i, dk C (RadW.radCodeData C R Z F) i ≠ vv := fun i => dk_ne _ _ i (by simp)
  have o₁₆ : ∀ i, dk C (RadW.radCodeData C R Z F) i ≠ pAns := fun i => dk_ne _ _ i (by simp)
  have o₁₇ : ∀ i, dk C (RadW.radCodeData C R Z F) i ≠ res := fun i => dk_ne _ _ i (by simp)
  have q₁ : ∀ k, GMachineDriver.bank k ≠ (GMachineDriver.sp : Fin (14 + (RadW.radCodeData C R Z F).r)) :=
    fun k => GMachineDriver.bank_ne (by simp)
  have q₂ : ∀ k, GMachineDriver.bank k ≠ (GMachineDriver.tag : Fin (14 + (RadW.radCodeData C R Z F).r)) :=
    fun k => GMachineDriver.bank_ne (by simp)
  have q₃ : ∀ k, GMachineDriver.bank k ≠ (GMachineDriver.fuel : Fin (14 + (RadW.radCodeData C R Z F).r)) :=
    fun k => GMachineDriver.bank_ne (by simp)
  have q₄ : ∀ k, GMachineDriver.bank k ≠ (GMachineDriver.ptr : Fin (14 + (RadW.radCodeData C R Z F).r)) :=
    fun k => GMachineDriver.bank_ne (by simp)
  have q₅ : ∀ k, GMachineDriver.bank k ≠ (GMachineDriver.pnone : Fin (14 + (RadW.radCodeData C R Z F).r)) :=
    fun k => GMachineDriver.bank_ne (by simp)
  have q₆ : ∀ k, GMachineDriver.bank k ≠ (GMachineDriver.frontier : Fin (14 + (RadW.radCodeData C R Z F).r)) :=
    fun k => GMachineDriver.bank_ne (by simp)
  unfold runCode
  wram_exec [hfr, hdD, hPG2, hPK2, hc1, hn2, hc0, hPE, hbeta, hhalf]
  refine WP.name fun x₁ hx₁ => ?_
  have m₁ : ∀ a < F₀, x₁.mem a = y.mem a := fun a ha => by subst hx₁; wram_simp
  have v₀ : x₁.mem F₀ = N + N * N := by subst hx₁; wram_simp
  have v₁ : x₁.mem (F₀ + 1) = PG2 := by subst hx₁; wram_simp
  have v₂ : x₁.mem (F₀ + 1 + 1) = PK2 := by subst hx₁; wram_simp
  have vE : x₁.mem PE = 0 := by rw [m₁ PE hE, hE0]
  have r₁ : x₁.regs (dk C (RadW.radCodeData C R Z F) GMachineDriver.sp) = 0 := by subst hx₁; wram_simp
  have r₂ : x₁.regs (dk C (RadW.radCodeData C R Z F) GMachineDriver.tag) = 0 := by subst hx₁; wram_simp
  have r₃ : x₁.regs (dk C (RadW.radCodeData C R Z F) GMachineDriver.fuel) = N * N + 1 := by subst hx₁; wram_simp
  have r₄ : x₁.regs (dk C (RadW.radCodeData C R Z F) GMachineDriver.ptr) = F₀ + 1 := by subst hx₁; wram_simp
  have r₅ : x₁.regs (dk C (RadW.radCodeData C R Z F) GMachineDriver.pnone) = PE := by subst hx₁; wram_simp
  have r₆ : x₁.regs (dk C (RadW.radCodeData C R Z F) GMachineDriver.frontier) = F₀ + 1 + 1 + 1 := by
    subst hx₁; wram_simp
  have r₇ : x₁.regs (dk C (RadW.radCodeData C R Z F) (GMachineDriver.bank (RadW.radCodeData C R Z F).env)) = F₀ := by subst hx₁; wram_simp
  have r₈ : x₁.regs (dk C (RadW.radCodeData C R Z F) (GMachineDriver.bank (RadW.radCodeData C R Z F).beta)) = radix w := by subst hx₁; wram_simp
  have r₉ : x₁.regs (dk C (RadW.radCodeData C R Z F) (GMachineDriver.bank (RadW.radCodeData C R Z F).half)) = w / 2 := by subst hx₁; wram_simp
  have s₁ : x₁.regs pG = PG := by subst hx₁; wram_simp [hPG]
  have s₂ : x₁.regs pK = y.regs pK := by subst hx₁; wram_simp
  have s₃ : x₁.regs beta = radix w := by subst hx₁; wram_simp [hbeta]
  have s₄ : x₁.regs half = w / 2 := by subst hx₁; wram_simp [hhalf]
  have s₅ : x₁.regs nN = N := by subst hx₁; wram_simp [hnN]
  have s₆ : x₁.regs dD = N + N * N := by subst hx₁; wram_simp [hdD]
  have s₇ : x₁.regs pG2 = PG2 := by subst hx₁; wram_simp [hPG2]
  have hrep : GMachineDriver.Rep T [] w (x₁.comap (dk C (RadW.radCodeData C R Z F))) cfg := by
    refine GMachineDriver.Rep.init T (k := N * N + 1) (rq := radTopReq gG gK) r₁ r₂ r₃ fk ?_ ?_
      ?_ r₈ r₉
    · show RadReqAt (N + N * N) w x₁.mem (x₁.regs (dk C (RadW.radCodeData C R Z F) GMachineDriver.ptr)) _
        (x₁.regs (dk C (RadW.radCodeData C R Z F) GMachineDriver.frontier))
      rw [r₄, r₆]
      refine ⟨by omega, ?_, ?_⟩
      · rw [v₁]; exact (hG2.mono_mem m₁).mono (by omega)
      · rw [v₂]; exact (hK2.mono_mem m₁).mono (by omega)
    · show x₁.regs (dk C (RadW.radCodeData C R Z F) (GMachineDriver.bank (RadW.radCodeData C R Z F).env)) <
          x₁.regs (dk C (RadW.radCodeData C R Z F) GMachineDriver.frontier) ∧
        x₁.mem (x₁.regs (dk C (RadW.radCodeData C R Z F) (GMachineDriver.bank (RadW.radCodeData C R Z F).env))) = N + N * N
      rw [r₇, r₆]
      exact ⟨by omega, v₀⟩
    · show PermListAt w x₁.mem (x₁.regs (dk C (RadW.radCodeData C R Z F) GMachineDriver.pnone))
        ([] : List (Equiv.Perm (Fin (N + N * N)))) (x₁.regs (dk C (RadW.radCodeData C R Z F) GMachineDriver.frontier))
      rw [r₅, r₆]
      exact radQ_permListAt_nil vE (by omega)
  have hfit₁ : Fits w (F₀ + 1 + 1 + 1 + GMachineDriver.alloc T [] w gas cfg) :=
    hfit.of_le (by omega)
  wram_call (GMachineDriver.exec_rename T (fun h => h) hinj hw x₁ hrun hrep r₆ hfit₁)
    with y₁ ⟨⟨hans, -⟩, hlo, hhi, hmem, -, hout⟩
  obtain ⟨PA, hPA⟩ : ∃ p, y₁.regs (dk C (RadW.radCodeData C R Z F) GMachineDriver.ptr) = p := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁⟩ : ∃ q, y₁.regs (dk C (RadW.radCodeData C R Z F) GMachineDriver.frontier) = q := ⟨_, rfl⟩
  have hans' : PermListAt w y₁.mem PA (radQ O sf (N * N + 1) (radTopReq gG gK)) F₁ := by
    rw [← hPA, ← hF₁]; exact hans
  have hlo' : F₀ + 1 + 1 + 1 ≤ F₁ := by rw [← hF₁]; exact hlo
  have hhi' : F₁ ≤ F₀ + 1 + 1 + 1 + GMachineDriver.time T [] w gas cfg := by
    rw [← hF₁]; exact hhi
  have mm₁ : ∀ a < F₀, y₁.mem a = y.mem a := fun a ha => by rw [hmem a (by omega), m₁ a ha]
  have t₁ : y₁.regs beta = radix w := by rw [hout beta fun k => o₃ k, s₃]
  have t₂ : y₁.regs half = w / 2 := by rw [hout half fun k => o₄ k, s₄]
  have t₃ : y₁.regs pG = PG := by rw [hout pG fun k => o₁ k, s₁]
  have t₄ : y₁.regs pK = y.regs pK := by rw [hout pK fun k => o₂ k, s₂]
  have t₅ : y₁.regs nN = N := by rw [hout nN fun k => o₉ k, s₅]
  have t₆ : y₁.regs dD = N + N * N := by rw [hout dD fun k => o₁₀ k, s₆]
  have t₇ : y₁.regs pG2 = PG2 := by rw [hout pG2 fun k => o₁₂ k, s₇]
  wram_exec [hPA, hF₁, t₃, t₇, t₅, t₆, t₁, t₂]
  refine WP.name fun y₂ hy₂ => ?_
  have em₂ : y₂.mem = y₁.mem := by subst hy₂; rfl
  obtain ⟨y₃, hy₃, hP₃, hlo₃, hhi₃, hmem₃, -, -, -, -, -, -, -, hframe₃⟩ :=
    PreimageGensW.exec_rename C (tbk C le_rfl) (tbk_injective _ _) hw y₂ (n := N)
      (m := N + N * N) (f := F₁) (S := gG) (T := gG.map (radEmb N))
      (U := radQ O sf (N * N + 1) (radTopReq gG gK))
      (by show y₂.regs gfr = F₁; subst hy₂; wram_simp)
      (by show y₂.regs gnn = N; subst hy₂; wram_simp)
      (by show y₂.regs gmm = N + N * N; subst hy₂; wram_simp)
      (by show y₂.regs gbeta = radix w; subst hy₂; wram_simp)
      (by show y₂.regs ghalf = w / 2; subst hy₂; wram_simp)
      (by show PermListAt w y₂.mem (y₂.regs gS) gG F₁; rw [em₂]; subst hy₂; wram_simp
          exact (hG.mono_mem mm₁).mono (by have := hG.1; omega))
      (by show PermListAt w y₂.mem (y₂.regs gT) _ F₁; rw [em₂]; subst hy₂; wram_simp
          exact (hG2.mono_mem mm₁).mono (by have := hG2.1; omega))
      (by show PermListAt w y₂.mem (y₂.regs gU) _ F₁; rw [em₂]; subst hy₂; wram_simp
          exact hans')
      (hfit.of_le (by rw [List.length_map]; omega))
  rw [List.length_map] at hy₃ hhi₃
  refine WP.of_execWithin hy₃ ?_
  have k₃ : ∀ q : Fin (14 + (RadW.radCodeData C R Z F).r + 32 + (16 + PreimageGensW.bk C)), q.val < 14 + (RadW.radCodeData C R Z F).r + 32 →
      y₃.regs q = y₂.regs q := fun q hq => hframe₃ q fun k => tbk_ne _ _ k q hq
  obtain ⟨P3, hP3⟩ : ∃ p, y₃.regs gres = p := ⟨_, rfl⟩
  obtain ⟨F3, hF3⟩ : ∃ p, y₃.regs gfr = p := ⟨_, rfl⟩
  have hP₃' : PermListAt w y₃.mem P3 (radQuot O sf gG gK) F3 := by
    rw [← hP3, ← hF3]; exact hP₃
  have hlo₃' : F₁ ≤ P3 := by rw [← hP3]; exact hlo₃
  have hhi₃' : F3 ≤ F₁ + PreimageGensW.alloc C N (N + N * N) gG.length gG.length
      (radQ O sf (N * N + 1) (radTopReq gG gK)).length := by rw [← hF3]; exact hhi₃
  have hP3f := hP₃'.1
  have m₃ : ∀ a < F₁, y₃.mem a = y₁.mem a := fun a ha => by rw [hmem₃ a ha, em₂]
  wram_exec [hP3, hF3]
  refine ⟨by wram_simp; exact hP₃', by wram_simp; omega, by wram_simp; omega, fun a ha => ?_,
    ?_, ?_, ?_, ?_⟩
  · wram_simp
    rw [m₃ a (by omega), mm₁ a ha]
  · wram_simp [k₃ pG (by simp)]; subst hy₂; wram_simp [t₃, hPG]
  · wram_simp [k₃ pK (by simp)]; subst hy₂; wram_simp [t₄]
  · wram_simp [k₃ beta (by simp)]; subst hy₂; wram_simp [t₁]
  · wram_simp [k₃ half (by simp)]; subst hy₂; wram_simp [t₂]

/-! ### The program -/

/-- **RadQ at the top level** for the code part `Dd`: `[]` if `gG = []`, otherwise the embedding
and the driver stage. It mentions only `C` and `Dd`. -/
def programOf (C : MembershipCode O) (Dd : GCodeData) :
    Code .standard (14 + Dd.r + 32 + (16 + PreimageGensW.bk C)) := ram[
  c0 ← #0; c1 ← #1; nG ← *pG;
  if nG = c0 then [ *frontier ← c0; res ← frontier; frontier ← frontier + c1 ]
  else [ ⟪embedCode C Dd⟫; ⟪runCode C Dd⟫ ] ]

/-- **The program of P16(i) for every normal `K`**: one fixed program, which mentions only the
membership code `C` and the code part `RadW.radCodeData C R Z F` of the transitions. -/
abbrev program (C : MembershipCode O) (R : RadImagesCodeW O) (Z : CentralizerCodeW O)
    (F : SocleFactorsCodeW O sf) :
    Code .standard (14 + (RadW.radCodeData C R Z F).r + 32 + (16 + PreimageGensW.bk C)) :=
  programOf C (RadW.radCodeData C R Z F)

/-- **The instruction bound of the program**: the embedding and the driver stage. -/
def topTime (C : MembershipCode O) (R : RadImagesCodeW O) (Z : CentralizerCodeW O)
    (F : SocleFactorsCodeW O sf) (w : ℕ) {N : ℕ} (gG gK : List (Equiv.Perm (Fin N))) : ℕ :=
  embTime C N gG.length gK.length + embAlloc C N gG.length gK.length + runTime C R Z F w gG gK +
    20

set_option maxHeartbeats 16000000 in
/-- **RadQ on the word RAM.** With `gG`, `gK` (`PermListAt`, degree `N`) at `pG`, `pK` below the
frontier `f`, `radix w` and `w / 2` in `beta`, `half`, and `f + topTime C R Z F w gG gK` fitting a
word, the program writes `radQuot O sf gG gK` (`PermListAt`) at `res` within
`topTime C R Z F w gG gK` instructions. -/
theorem exec (C : MembershipCode O) (R : RadImagesCodeW O) (Z : CentralizerCodeW O)
    (F : SocleFactorsCodeW O sf) {w : ℕ}
    (x : Data (14 + (RadW.radCodeData C R Z F).r + 32 + (16 + PreimageGensW.bk C))) {N f : ℕ}
    {gG gK : List (Equiv.Perm (Fin N))} (hw : 2 ≤ w) (hbeta : x.regs beta = radix w)
    (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hG : PermListAt w x.mem (x.regs pG) gG f) (hK : PermListAt w x.mem (x.regs pK) gK f)
    (hfit : Fits w (f + topTime C R Z F w gG gK)) :
    CitedRun w (program C R Z F) x frontier [pG, pK, beta, half] f (topTime C R Z F w gG gK)
      fun y => PermListAt w y.mem (y.regs res) (radQuot O sf gG gK) (y.regs frontier) := by
  obtain ⟨PG, hPG⟩ : ∃ p, x.regs pG = p := ⟨_, rfl⟩
  obtain ⟨PK, hPK⟩ : ∃ p, x.regs pK = p := ⟨_, rfl⟩
  rw [hPG] at hG
  rw [hPK] at hK
  have hGl : x.mem PG = gG.length := hG.2.1
  have htt : topTime C R Z F w gG gK = embTime C N gG.length gK.length +
      embAlloc C N gG.length gK.length + runTime C R Z F w gG gK + 20 := rfl
  have he60 : 60 ≤ embTime C N gG.length gK.length := by unfold embTime; omega
  have f1 : Fits w 1 := hfit.of_le (by omega)
  unfold CitedRun program programOf
  by_cases hg : gG.length = 0
  · obtain rfl : gG = [] := List.eq_nil_of_length_eq_zero hg
    have ff : Fits w (f + 1) := hfit.of_le (by omega)
    wram_exec [hPG, hGl, hf, List.length_nil]
    refine ⟨?_, by wram_simp; omega, by wram_simp; omega, fun a ha => by wram_simp,
      fun i hi => ?_⟩
    · wram_simp
      rw [radQuot_nil]
      exact radQ_permListAt_nil (by simp) (by omega)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl <;> wram_simp
  · have hne : gG ≠ [] := fun h => hg (by rw [h]; rfl)
    wram_exec [hPG, hGl, hf]
    refine WP.name fun x₁ hx₁ => ?_
    have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
    obtain ⟨y₁, hy₁, h1N, h1n2, h1D, h1E, h1E0, h1G2, h1K2, h1lo, h1hi, h1m, h1pG, h1pK, h1beta,
      h1half, h1c0, h1c1⟩ :=
      embed_exec C (RadW.radCodeData C R Z F) hw x₁ (N := N) (f := f) (gG := gG) (gK := gK) hne
        (by subst hx₁; wram_simp [hbeta]) (by subst hx₁; wram_simp [hhalf])
        (by subst hx₁; wram_simp [hf]) (by subst hx₁; wram_simp) (by subst hx₁; wram_simp)
        (by rw [em₁]; subst hx₁; wram_simp [hPG]; exact hG)
        (by rw [em₁]; subst hx₁; wram_simp [hPK]; exact hK)
        (hfit.of_le (by omega))
    refine WP.of_execWithin hy₁ ?_
    obtain ⟨F₁, hF₁⟩ : ∃ p, y₁.regs frontier = p := ⟨_, rfl⟩
    rw [hF₁] at h1G2 h1K2 h1lo h1hi
    have x₁pG : x₁.regs pG = PG := by subst hx₁; wram_simp [hPG]
    have x₁pK : x₁.regs pK = PK := by subst hx₁; wram_simp [hPK]
    obtain ⟨y₂, hy₂, h2out, h2lo, h2hi, h2m, h2pG, h2pK, h2beta, h2half⟩ :=
      run_exec C R Z F hw y₁ (N := N) (F₀ := F₁) (gG := gG) (gK := gK) h1beta h1half hF₁ h1c0
        h1c1 h1N h1n2 h1D (by rw [h1E]; omega) (by rw [h1E]; exact h1E0)
        (by rw [h1pG, x₁pG]
            exact ((hG.mono_mem fun a ha => by rw [h1m a ha, em₁]).mono (by omega)))
        h1G2 h1K2 (hfit.of_le (by omega))
    refine WP.of_execWithin hy₂ ?_
    refine ⟨by omega, h2out, by omega, by omega, fun a ha => ?_, fun i hi => ?_⟩
    · rw [h2m a (by omega), h1m a ha, em₁]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl
      · rw [h2pG, h1pG, x₁pG, hPG]
      · rw [h2pK, h1pK, x₁pK, hPK]
      · rw [h2beta, hbeta]
      · rw [h2half, hhalf]

end RadTopW

end ShortestVectorLIP.WordRAM.KL90W
