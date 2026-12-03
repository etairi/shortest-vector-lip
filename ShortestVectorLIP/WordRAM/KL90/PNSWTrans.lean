import ShortestVectorLIP.WordRAM.KL90.PNSWCodes

/-!
# [KL90] stage W4 on the word RAM: the transitions of the halving loop

The coroutine `pnsCo O` of Luks's halving loop (`Algorithm/KL90/PNS.lean`, Luk87, Problem 5.1) has
one start transition, `pnsStart O ⟨k, U⟩`: one round (`pnsRound O U`), then `done none` (simple),
`done (some (N.map (progOf O U)))` (a normal subgroup `N`) or `call ⟨k', U'⟩ ()` (a faithful action
on `k' ≤ k/2` points), and one resume transition, `pnsResume () a = done a`. This file gives their
word-RAM code for a round code `R : PnsRoundCode O` and the transition code
`pnsTrans R m s : GTransitionCode (pnsRep O m s) (pnsCo O)`. No result of the paper is proved here.

## The register file (`16 + R.r` registers)

Own registers `pa 0, pb 1, env 2, beta 3, half 4, frontier 5, res 6, one 7, zero 8, t 9, kd 10,
pU 11, tg 12, dg 13, pN 14`, and the round code `R` in the bank at `16` (`rB R`).

## The codes

* `startCode R`: `kd ← *pa`, `pU ← *(pa + 1)`; the round code on `U` (degree `kd`); tag `0` →
  `RecW.doneNone`; tag `1` → `PnsRecW.ansSome` (the answer `[1, k, →U, →N]`); otherwise
  `PnsRecW.callReq` (the request `[k', →U']`). Bound `R.time k |U| + 40`.
* `resumeCode`: `PnsRecW.doneAns` with the answer pointer `pb`. Bound `7`.

## Main results

* `PnsTransW.start_exec`, `PnsTransW.resume_exec`: the contracts of `GTransitionCode`.
* `PnsTransW.pnsTrans R m s` and `PnsTransW.codeData_pnsTrans` (proof `rfl`: the code part does
  not depend on `m` or `s`).
-/

namespace ShortestVectorLIP.WordRAM.KL90W

open Cslib.WordRAM Cslib.WordRAM.Multiword
open ShortestVectorLIP.WordRAM
open Algorithm Algorithm.KL90

namespace PnsTransW

variable {O : MembershipOracle}

/-- The bank of the round code: register `j` is register `16 + j`. -/
def rB (R : PnsRoundCode O) (j : Fin R.r) : Fin (16 + R.r) := Fin.natAdd 16 j

theorem rB_injective (R : PnsRoundCode O) : (rB R).Injective := Fin.natAdd_injective _ _

theorem rB_ne (R : PnsRoundCode O) (j : Fin R.r) (i : Fin (16 + R.r)) (hi : i.val < 16) :
    rB R j ≠ i := by
  intro e; have := congrArg Fin.val e; simp only [rB, Fin.val_natAdd] at this; omega

section Regs

variable {M : ℕ}

/-- First input: the request (start) or the state (resume). -/
abbrev pa : Fin (16 + M) := ⟨0, by omega⟩
/-- Second input: the answer (resume). -/
abbrev pb : Fin (16 + M) := ⟨1, by omega⟩
/-- The environment (unused). -/
abbrev env : Fin (16 + M) := ⟨2, by omega⟩
/-- Holds `radix w`. -/
abbrev beta : Fin (16 + M) := ⟨3, by omega⟩
/-- Holds `w / 2`. -/
abbrev half : Fin (16 + M) := ⟨4, by omega⟩
/-- The frontier. -/
abbrev frontier : Fin (16 + M) := ⟨5, by omega⟩
/-- Output: the outcome record. -/
abbrev res : Fin (16 + M) := ⟨6, by omega⟩
/-- Constant one. -/
abbrev one : Fin (16 + M) := ⟨7, by omega⟩
/-- Constant zero. -/
abbrev zero : Fin (16 + M) := ⟨8, by omega⟩
/-- Scratch of the record writers. -/
abbrev t : Fin (16 + M) := ⟨9, by omega⟩
/-- The degree `k` of the request. -/
abbrev kd : Fin (16 + M) := ⟨10, by omega⟩
/-- The generators `U` of the request. -/
abbrev pU : Fin (16 + M) := ⟨11, by omega⟩
/-- The tag of the round. -/
abbrev tg : Fin (16 + M) := ⟨12, by omega⟩
/-- The degree of a smaller action. -/
abbrev dg : Fin (16 + M) := ⟨13, by omega⟩
/-- The list of the round. -/
abbrev pN : Fin (16 + M) := ⟨14, by omega⟩

end Regs

section RRegs

variable {R : PnsRoundCode O}

/-- Bank register `R.pT`. -/
abbrev qT : Fin (16 + R.r) := rB R R.pT
/-- Bank register `R.nn`. -/
abbrev qN : Fin (16 + R.r) := rB R R.nn
/-- Bank register `R.beta`. -/
abbrev qB : Fin (16 + R.r) := rB R R.beta
/-- Bank register `R.half`. -/
abbrev qH : Fin (16 + R.r) := rB R R.half
/-- Bank register `R.frontier`. -/
abbrev qF : Fin (16 + R.r) := rB R R.frontier
/-- Bank register `R.tag`. -/
abbrev qTag : Fin (16 + R.r) := rB R R.tag
/-- Bank register `R.deg`. -/
abbrev qDeg : Fin (16 + R.r) := rB R R.deg
/-- Bank register `R.res`. -/
abbrev qRes : Fin (16 + R.r) := rB R R.res

end RRegs

variable (R : PnsRoundCode O)

/-- **The start transition** `pnsStart O ⟨k, U⟩`. -/
def startCode : Code .standard (16 + R.r) := ram[
  one ← #1; zero ← #0; kd ← *pa; t ← pa + one; pU ← *t;
  qT ← pU; qN ← kd; qB ← beta; qH ← half; qF ← frontier;
  ⟪R.code.rename (rB R)⟫; tg ← qTag; dg ← qDeg; pN ← qRes; frontier ← qF;
  if tg = zero then [ ⟪RecW.doneNone frontier res t one zero⟫ ]
  else [ if tg = one then [ ⟪PnsRecW.ansSome frontier res t one kd pU pN⟫ ]
    else [ ⟪PnsRecW.callReq frontier res t one zero dg pN⟫ ] ] ]

/-- **The resume transition** `pnsResume () a = done a`. -/
def resumeCode : Code .standard (16 + R.r) := ram[
  one ← #1; ⟪PnsRecW.doneAns frontier res t one pb⟫ ]

/-- The instruction bound of the start transition for degree `k` and `s` generators. -/
def startTime (k s : ℕ) : ℕ := R.time k s + 40

/-- The register roles of the round code are distinct. -/
theorem roundCode_roles_ne :
    R.pT ≠ R.nn ∧ R.pT ≠ R.beta ∧ R.pT ≠ R.half ∧ R.pT ≠ R.frontier ∧ R.pT ≠ R.tag ∧
    R.pT ≠ R.deg ∧ R.pT ≠ R.res ∧ R.nn ≠ R.beta ∧ R.nn ≠ R.half ∧ R.nn ≠ R.frontier ∧
    R.nn ≠ R.tag ∧ R.nn ≠ R.deg ∧ R.nn ≠ R.res ∧ R.beta ≠ R.half ∧ R.beta ≠ R.frontier ∧
    R.beta ≠ R.tag ∧ R.beta ≠ R.deg ∧ R.beta ≠ R.res ∧ R.half ≠ R.frontier ∧ R.half ≠ R.tag ∧
    R.half ≠ R.deg ∧ R.half ≠ R.res ∧ R.frontier ≠ R.tag ∧ R.frontier ≠ R.deg ∧
    R.frontier ≠ R.res ∧ R.tag ≠ R.deg ∧ R.tag ≠ R.res ∧ R.deg ≠ R.res := by
  have h := R.roles_nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at h
  tauto

/-- The start outcome of a simple round. -/
theorem pnsStart_simple {k : ℕ} {U : List (Equiv.Perm (Fin k))} (h : pnsRound O U = .simple) :
    pnsStart O ⟨k, U⟩ = .done none := by
  simp only [pnsStart, h]

/-- The start outcome of a round with a normal subgroup. -/
theorem pnsStart_normal {k : ℕ} {U N : List (Equiv.Perm (Fin k))}
    (h : pnsRound O U = .normal N) : pnsStart O ⟨k, U⟩ = .done (some (N.map (progOf O U))) := by
  simp only [pnsStart, h]

/-- The start outcome of a round with a smaller action. -/
theorem pnsStart_smaller {k k' : ℕ} {U : List (Equiv.Perm (Fin k))}
    {U' : List (Equiv.Perm (Fin k'))} (h : pnsRound O U = .smaller k' U') :
    pnsStart O ⟨k, U⟩ = .call ⟨k', U'⟩ () := by
  simp only [pnsStart, h]

set_option maxHeartbeats 8000000 in
/-- **The start transition.** From a request `⟨k, U⟩` (`PnsReqAt m s`) at `pa`, the code writes the
outcome `pnsStart O ⟨k, U⟩` (`GYieldAt` for `pnsRep O m s`) at `res`, within
`startTime R k |U|` instructions, in the shape of `GTransitionCode.exec_start`. -/
theorem start_exec {m s : ℕ} {w : ℕ} (hw : 2 ≤ w) (x : Data (16 + R.r)) {f : ℕ} {q : PnsReq}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hq : PnsReqAt m s w x.mem (x.regs pa) q f)
    (hfit : Fits w (f + startTime R q.1 q.2.length)) :
    CitedRun w (startCode R) x frontier [env, beta, half] f (startTime R q.1 q.2.length)
      fun y => GYieldAt (pnsRep O m s) (GMachineDriver.gTrueRep Unit) w y.mem (y.regs res)
        (pnsStart O q) (y.regs frontier) := by
  obtain ⟨k, U⟩ := q
  obtain ⟨hp1, hpk, hkm, hUs, hU⟩ := hq
  obtain ⟨PA, hPA⟩ : ∃ v, x.regs pa = v := ⟨_, rfl⟩
  rw [hPA] at hp1 hpk hU
  obtain ⟨PU, hPU⟩ : ∃ v, x.mem (PA + 1) = v := ⟨_, rfl⟩
  rw [hPU] at hU
  have hstT : startTime R k U.length = R.time k U.length + 40 := rfl
  simp only at hfit ⊢
  rw [hstT] at hfit ⊢
  have f0 : Fits w 1 := hfit.of_le (by omega)
  have fpa : Fits w (PA + 1) := hfit.of_le (by omega)
  obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, d16, d17, d18,
    d19, d20, d21, d22, d23, d24, d25, d26, d27, d28⟩ := roundCode_roles_ne R
  have hRi := rB_injective R
  have l1 : qT (R := R) ≠ qN := fun e => d1 (hRi e)
  have l2 : qT (R := R) ≠ qB := fun e => d2 (hRi e)
  have l3 : qT (R := R) ≠ qH := fun e => d3 (hRi e)
  have l4 : qT (R := R) ≠ qF := fun e => d4 (hRi e)
  have l8 : qN (R := R) ≠ qB := fun e => d8 (hRi e)
  have l9 : qN (R := R) ≠ qH := fun e => d9 (hRi e)
  have l10 : qN (R := R) ≠ qF := fun e => d10 (hRi e)
  have l14 : qB (R := R) ≠ qH := fun e => d14 (hRi e)
  have l15 : qB (R := R) ≠ qF := fun e => d15 (hRi e)
  have l19 : qH (R := R) ≠ qF := fun e => d19 (hRi e)
  have o0 : ∀ j, rB R j ≠ pa := fun j => rB_ne R j pa (by simp)
  have o1 : ∀ j, rB R j ≠ kd := fun j => rB_ne R j kd (by simp)
  have o2 : ∀ j, rB R j ≠ beta := fun j => rB_ne R j beta (by simp)
  have o3 : ∀ j, rB R j ≠ half := fun j => rB_ne R j half (by simp)
  have o4 : ∀ j, rB R j ≠ frontier := fun j => rB_ne R j frontier (by simp)
  have o5 : ∀ j, rB R j ≠ pU := fun j => rB_ne R j pU (by simp)
  unfold CitedRun startCode
  refine WP.exists_execWithin ?_
  wram_exec [hPA, hpk, hPU]
  refine WP.name fun y₂ hy₂ => ?_
  have em₂ : y₂.mem = x.mem := by subst hy₂; rfl
  have k₂ : ∀ q : Fin (16 + R.r), q.val < 16 → q ≠ one → q ≠ zero → q ≠ kd → q ≠ t →
      q ≠ pU → y₂.regs q = x.regs q := by
    intro q hq e1 e2 e3 e4 e5
    have : ∀ j, rB R j ≠ q := fun j => rB_ne R j q hq
    subst hy₂; wram_simp
  have y₂one : y₂.regs one = 1 := by subst hy₂; wram_simp
  have y₂zero : y₂.regs zero = 0 := by subst hy₂; wram_simp
  have y₂kd : y₂.regs kd = k := by subst hy₂; wram_simp [hPA, hpk]
  have y₂pU : y₂.regs pU = PU := by subst hy₂; wram_simp [hPA, hPU]
  have hfit₂ : Fits w (f + R.time k U.length) := hfit.of_le (by omega)
  obtain ⟨y₃, hy₃, hout₃, hlo₃, hhi₃, hmem₃, -, hframe₃⟩ :=
    R.exec_rename hRi y₂ hw
      (by show y₂.regs qB = radix w; subst hy₂; wram_simp [hbeta])
      (by show y₂.regs qH = w / 2; subst hy₂; wram_simp [hhalf])
      (by show y₂.regs qF = f; subst hy₂; wram_simp [hf])
      (by show y₂.regs qN = k; subst hy₂; wram_simp [hPA, hpk])
      (by show PermListAt w y₂.mem (y₂.regs qT) U f; rw [em₂]; subst hy₂
          wram_simp [hPA, hPU]; exact hU)
      hfit₂
  refine WP.of_execWithin hy₃ ?_
  have r₃ : ∀ q : Fin (16 + R.r), q.val < 16 → y₃.regs q = y₂.regs q := fun q hq =>
    hframe₃ q fun j => rB_ne R j q hq
  obtain ⟨F₂, hF₂⟩ : ∃ v, y₃.regs qF = v := ⟨_, rfl⟩
  have hlo₃' : f ≤ F₂ := by rw [← hF₂]; exact hlo₃
  have hhi₃' : F₂ ≤ f + R.time k U.length := by rw [← hF₂]; exact hhi₃
  have m₃ : ∀ a < f, y₃.mem a = x.mem a := fun a ha => by rw [hmem₃ a ha, em₂]
  obtain ⟨TG, hTG⟩ : ∃ v, y₃.regs qTag = v := ⟨_, rfl⟩
  obtain ⟨DG, hDG⟩ : ∃ v, y₃.regs qDeg = v := ⟨_, rfl⟩
  obtain ⟨PN, hPN⟩ : ∃ v, y₃.regs qRes = v := ⟨_, rfl⟩
  have hout₃' : RoundOutAt w y₃.mem TG DG PN (pnsRound O U) F₂ := by
    rw [← hTG, ← hDG, ← hPN, ← hF₂]; exact hout₃
  have hU₃ : PermListAt w y₃.mem PU U F₂ := (hU.mono_mem m₃).mono hlo₃'
  have keep₃ : ∀ q : Fin (16 + R.r), q ∈ [env, beta, half] → y₃.regs q = x.regs q := by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> rw [r₃ _ (by simp), k₂ _ (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp)]
  cases hr : pnsRound O U with
  | simple =>
    rw [hr] at hout₃'
    have hTG0 : TG = 0 := hout₃'
    wram_exec [hTG, hDG, hPN, hF₂, hTG0, r₃ zero (by simp), y₂zero]
    refine WP.name fun y₄ hy₄ => ?_
    have r₄ : ∀ q : Fin (16 + R.r), q.val < 16 → q ≠ tg → q ≠ dg → q ≠ pN → q ≠ frontier →
        y₄.regs q = y₃.regs q := by
      intro q hq e1 e2 e3 e4; subst hy₄; wram_simp
    have hfr₄ : y₄.regs frontier = F₂ := by subst hy₄; wram_simp [hF₂]
    have em₄ : y₄.mem = y₃.mem := by subst hy₄; rfl
    wram_call (RecW.doneNone_exec (w := w) (frontier := frontier) (res := res) (t := t)
        (one := one) (zero := zero) (by simp) y₄ (F := F₂) hfr₄
        (by rw [r₄ one (by simp) (by simp) (by simp) (by simp) (by simp), r₃ one (by simp),
          y₂one])
        (by rw [r₄ zero (by simp) (by simp) (by simp) (by simp) (by simp), r₃ zero (by simp),
          y₂zero])
        (hfit.of_le (by omega)))
      with y₅ ⟨hres₅, hfr₅, hc0, hc1, hc2, hmem₅, hk₅⟩
    refine ⟨by omega, ?_, by rw [hfr₅]; omega, by rw [hfr₅]; omega, fun a ha => ?_,
      fun q hq => ?_⟩
    · rw [pnsStart_simple hr, hres₅, hfr₅]
      exact gYieldAt_pnsDoneNone hc0 hc1 hc2
    · rw [hmem₅ a (by omega), em₄, m₃ a ha]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl <;>
        rw [hk₅ _ (by simp) (by simp) (by simp),
          r₄ _ (by simp) (by simp) (by simp) (by simp) (by simp)] <;> exact keep₃ _ (by simp)
  | normal N =>
    rw [hr] at hout₃'
    obtain ⟨hTG1, hN₃⟩ := hout₃'
    wram_exec [hTG, hDG, hPN, hF₂, hTG1, r₃ zero (by simp), y₂zero, r₃ one (by simp), y₂one]
    refine WP.name fun y₄ hy₄ => ?_
    have r₄ : ∀ q : Fin (16 + R.r), q.val < 16 → q ≠ tg → q ≠ dg → q ≠ pN → q ≠ frontier →
        y₄.regs q = y₃.regs q := by
      intro q hq e1 e2 e3 e4; subst hy₄; wram_simp
    have hfr₄ : y₄.regs frontier = F₂ := by subst hy₄; wram_simp [hF₂]
    have hpN₄ : y₄.regs pN = PN := by subst hy₄; wram_simp [hPN]
    have em₄ : y₄.mem = y₃.mem := by subst hy₄; rfl
    wram_call (PnsRecW.ansSome_exec (w := w) (frontier := frontier) (res := res) (t := t)
        (one := one) (kd := kd) (a := pU) (b := pN) (by simp) y₄ (F := F₂) hfr₄
        (by rw [r₄ one (by simp) (by simp) (by simp) (by simp) (by simp), r₃ one (by simp),
          y₂one])
        (hfit.of_le (by omega)))
      with y₅ ⟨hres₅, hfr₅, hc0, hc1, hc2, hc3, hc4, hc5, hmem₅, hk₅⟩
    have m₅ : ∀ a < F₂, y₅.mem a = y₃.mem a := fun a ha => by rw [hmem₅ a ha, em₄]
    have hkd₄ : y₄.regs kd = k := by
      rw [r₄ kd (by simp) (by simp) (by simp) (by simp) (by simp), r₃ kd (by simp), y₂kd]
    have hpU₄ : y₄.regs pU = PU := by
      rw [r₄ pU (by simp) (by simp) (by simp) (by simp) (by simp), r₃ pU (by simp), y₂pU]
    have hNlen : N.length ≤ (m + m * m) * (m + m * m) := by
      have h1 := length_pnsRound_normal_le hr
      have h2 : k + k * k ≤ m + m * m := Nat.add_le_add hkm (Nat.mul_le_mul hkm hkm)
      exact h1.trans (Nat.mul_le_mul h2 h2)
    refine ⟨by omega, ?_, by rw [hfr₅]; omega, by rw [hfr₅]; omega, fun a ha => ?_,
      fun q hq => ?_⟩
    · rw [pnsStart_normal hr, hres₅, hfr₅]
      refine gYieldAt_ansSome hc0 (hc1.trans hkd₄) (hc2.trans hpU₄) (hc3.trans hpN₄) hc4 hc5
        hkm hUs hNlen ((hU₃.mono_mem m₅).mono (by omega)) ((hN₃.mono_mem m₅).mono (by omega))
    · rw [m₅ a (by omega), m₃ a ha]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl <;>
        rw [hk₅ _ (by simp) (by simp) (by simp),
          r₄ _ (by simp) (by simp) (by simp) (by simp) (by simp)] <;> exact keep₃ _ (by simp)
  | smaller k' U' =>
    rw [hr] at hout₃'
    obtain ⟨hTG2, hDGk, hU'₃⟩ := hout₃'
    wram_exec [hTG, hDG, hPN, hF₂, hTG2, r₃ zero (by simp), y₂zero, r₃ one (by simp), y₂one]
    refine WP.name fun y₄ hy₄ => ?_
    have r₄ : ∀ q : Fin (16 + R.r), q.val < 16 → q ≠ tg → q ≠ dg → q ≠ pN → q ≠ frontier →
        y₄.regs q = y₃.regs q := by
      intro q hq e1 e2 e3 e4; subst hy₄; wram_simp
    have hfr₄ : y₄.regs frontier = F₂ := by subst hy₄; wram_simp [hF₂]
    have hpN₄ : y₄.regs pN = PN := by subst hy₄; wram_simp [hPN]
    have hdg₄ : y₄.regs dg = DG := by subst hy₄; wram_simp [hDG]
    have em₄ : y₄.mem = y₃.mem := by subst hy₄; rfl
    wram_call (PnsRecW.callReq_exec (w := w) (frontier := frontier) (res := res) (t := t)
        (one := one) (zero := zero) (kd := dg) (a := pN) (by simp) y₄ (F := F₂) hfr₄
        (by rw [r₄ one (by simp) (by simp) (by simp) (by simp) (by simp), r₃ one (by simp),
          y₂one])
        (by rw [r₄ zero (by simp) (by simp) (by simp) (by simp) (by simp), r₃ zero (by simp),
          y₂zero])
        (hfit.of_le (by omega)))
      with y₅ ⟨hres₅, hfr₅, hc0, hc1, hc2, hc3, hc4, hmem₅, hk₅⟩
    have m₅ : ∀ a < F₂, y₅.mem a = y₃.mem a := fun a ha => by rw [hmem₅ a ha, em₄]
    obtain ⟨φ, -, -, hU'e, hk'⟩ := pnsRound_smaller hr
    have hk'm : k' ≤ m := by omega
    have hU's : U'.length = s := by rw [hU'e, List.length_map, hUs]
    refine ⟨by omega, ?_, by rw [hfr₅]; omega, by rw [hfr₅]; omega, fun a ha => ?_,
      fun q hq => ?_⟩
    · rw [pnsStart_smaller hr, hres₅, hfr₅]
      exact gYieldAt_callReq (hc0.trans (hdg₄.trans hDGk)) (hc1.trans hpN₄) hc2 hc3 hk'm hU's
        ((hU'₃.mono_mem m₅).mono (by omega))
    · rw [m₅ a (by omega), m₃ a ha]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl <;>
        rw [hk₅ _ (by simp) (by simp) (by simp),
          r₄ _ (by simp) (by simp) (by simp) (by simp) (by simp)] <;> exact keep₃ _ (by simp)

/-- **The resume transition.** From an answer `a` (`PnsAnsAt O m s`) at `pb`, the code writes the
outcome `done a` at `res`, within `7` instructions. -/
theorem resume_exec {m s : ℕ} {w : ℕ} (x : Data (16 + R.r)) {f : ℕ} {a : Option (List SLP)}
    (hf : x.regs frontier = f) (hans : PnsAnsAt O m s w x.mem (x.regs pb) a f)
    (hfit : Fits w (f + 7)) :
    CitedRun w (resumeCode R) x frontier [env, beta, half] f 7
      fun y => GYieldAt (pnsRep O m s) (GMachineDriver.gTrueRep Unit) w y.mem (y.regs res)
        (pnsResume () a) (y.regs frontier) := by
  have f0 : Fits w 1 := hfit.of_le (by omega)
  unfold CitedRun resumeCode
  refine WP.exists_execWithin ?_
  wram_exec []
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = x.mem := by subst hy₁; rfl
  wram_call (PnsRecW.doneAns_exec (w := w) (frontier := frontier) (res := res) (t := t)
      (one := one) (a := pb) (by simp) y₁ (F := f) (by subst hy₁; wram_simp [hf])
      (by subst hy₁; wram_simp) (hfit.of_le (by omega)))
    with y₂ ⟨hres₂, hfr₂, hc0, hc1, hmem₂, hk₂⟩
  have hpb₁ : y₁.regs pb = x.regs pb := by subst hy₁; wram_simp
  refine ⟨by omega, ?_, by rw [hfr₂]; omega, by rw [hfr₂]; omega, fun c hc => ?_,
    fun q hq => ?_⟩
  · rw [hres₂, hfr₂]
    refine gYieldAt_doneAns hc0 (hc1.trans hpb₁) le_rfl ?_
    refine (hans.mono_mem fun c hc => ?_).mono (by omega)
    rw [hmem₂ c hc, em₁]
  · rw [hmem₂ c hc, em₁]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> rw [hk₂ _ (by simp) (by simp) (by simp)] <;>
      subst hy₁ <;> wram_simp

/-- The register roles of the transitions are distinct. -/
theorem roles_nodup :
    ([pa, pb, env, beta, half, frontier, res] : List (Fin (16 + R.r))).Nodup := by
  simp

/-- **The code part of the transitions of the halving loop** (independent of the degree and the
number of generators). -/
def pnsCodeData : GCodeData :=
  ⟨16 + R.r, startCode R, resumeCode R, pa, pb, env, beta, half, frontier, res, roles_nodup R⟩

/-- **The transition code of the halving loop** for the run parameters `m` (degree bound) and `s`
(number of generators). -/
def pnsTrans (m s : ℕ) : GTransitionCode (pnsRep O m s) (pnsCo O) where
  ArgAt := pnsReqRep m s
  StateAt := GMachineDriver.gTrueRep Unit
  r := 16 + R.r
  startCode := startCode R
  resumeCode := resumeCode R
  pa := pa
  pb := pb
  env := env
  beta := beta
  half := half
  frontier := frontier
  res := res
  roles_nodup := roles_nodup R
  startTime := fun _ q => startTime R q.1 q.2.length
  resumeTime := fun _ _ _ => 7
  exec_start := by
    intro w x f q hw hbeta hhalf hf _ harg hfit
    exact start_exec R hw x hbeta hhalf hf harg hfit
  exec_resume := by
    intro w x f st a hw hbeta hhalf hf _ _ hans hfit
    exact resume_exec R x hf hans hfit

/-- The code part of `pnsTrans R m s` does not depend on `m` or `s`. -/
theorem codeData_pnsTrans (m s : ℕ) : (pnsTrans R m s).codeData = pnsCodeData R := rfl

end PnsTransW

end ShortestVectorLIP.WordRAM.KL90W
