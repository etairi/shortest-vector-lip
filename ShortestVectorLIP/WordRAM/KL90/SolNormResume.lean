import ShortestVectorLIP.WordRAM.KL90.SolNormStart

/-!
# [KL90] stage W3 on the word RAM: the resume transition of SOL-NORM

The transition `solResume O st a` of the coroutine `solCo O` (`Algorithm/KL90/SolNorm.lean`): with
an answer `some R`, finish with the normal closure of `R` in `⟨S⟩`; with `none` after SOL-NORM(`N`),
request SOL-NORM(`C_G(N)`) (the centralizer code `Z`); with `none` after SOL-NORM(`C_G(N)`), finish
with `none`. No result of the paper is proved here.

## The resume code (`resumeCode C L Z`, the register file of `SolNormStart.lean`)

`n ← *env`, the state kind `kd ← *pa`, the answer tag `fl ← *pb`. Tag `1`: `NormalClosureW C` on
`(S, R)` (`pX 0, pY 1, nn 2, beta 3, half 4, frontier 5, res 6` in the bank), then
`RecW.doneSome`. Tag `0`, kind `0`: `Z.code` on `(S, N)`, then `RecW.callC` (state `afterC S`,
request `C_G(N)`). Tag `0`, kind `1`: `RecW.doneNone`.

`resume_exec`: the contract of `GTransitionCode.exec_resume`, with the bound
`resumeTime C Z n st a`.
-/

namespace ShortestVectorLIP.WordRAM.KL90W

open Cslib.WordRAM Cslib.WordRAM.Multiword
open ShortestVectorLIP.WordRAM
open Algorithm Algorithm.KL90

namespace SolW

variable {O : MembershipOracle}

section ZRegs

variable {C : MembershipCode O} {L : Lemma93Code O} {Z : CentralizerCodeW O}

/-- Bank register `Z.pS`. -/
abbrev zpS : Fin (16 + K C L Z) := zB C L Z Z.pS
/-- Bank register `Z.pH`. -/
abbrev zpH : Fin (16 + K C L Z) := zB C L Z Z.pH
/-- Bank register `Z.nn`. -/
abbrev znn : Fin (16 + K C L Z) := zB C L Z Z.nn
/-- Bank register `Z.beta`. -/
abbrev zbeta : Fin (16 + K C L Z) := zB C L Z Z.beta
/-- Bank register `Z.half`. -/
abbrev zhalf : Fin (16 + K C L Z) := zB C L Z Z.half
/-- Bank register `Z.frontier`. -/
abbrev zfr : Fin (16 + K C L Z) := zB C L Z Z.frontier
/-- Bank register `Z.res`. -/
abbrev zres : Fin (16 + K C L Z) := zB C L Z Z.res

end ZRegs

variable (C : MembershipCode O) (L : Lemma93Code O) (Z : CentralizerCodeW O)

/-- **The resume transition** `solResume O st a`. -/
def resumeCode : Code .standard (16 + K C L Z) := ram[
  one ← #1; zero ← #0; nn ← *env; kd ← *pa; fl ← *pb;
  if fl = one then [
    u1 ← pa + one; u1 ← *u1; u2 ← pb + one; u2 ← *u2;
    b0 ← u1; b1 ← u2; b2 ← nn; b3 ← beta; b4 ← half; b5 ← frontier;
    ⟪(NormalClosureW.program C).rename (ncB C L Z)⟫; u3 ← b6; frontier ← b5;
    ⟪RecW.doneSome frontier res t one u3⟫ ]
  else [
    if kd = zero then [
      u1 ← pa + one; u1 ← *u1; u2 ← pa + one; u2 ← u2 + one; u2 ← *u2;
      zpS ← u1; zpH ← u2; znn ← nn; zbeta ← beta; zhalf ← half; zfr ← frontier;
      ⟪Z.code.rename (zB C L Z)⟫; u3 ← zres; frontier ← zfr;
      ⟪RecW.callC frontier res t one zero u1 u3⟫ ]
    else [ ⟪RecW.doneNone frontier res t one zero⟫ ] ] ]

/-- The generators `S` of a state. -/
def stS {n : ℕ} : SolState n → List (Equiv.Perm (Fin n))
  | .afterN S _ => S
  | .afterC S => S

/-- The list `N` of a state (`[]` after the centralizer request). -/
def stN {n : ℕ} : SolState n → List (Equiv.Perm (Fin n))
  | .afterN _ N => N
  | .afterC _ => []

/-- The number of generators of an answer (`0` for `none`). -/
def ansLen {n : ℕ} : Option (List (Equiv.Perm (Fin n))) → ℕ
  | none => 0
  | some R => R.length

/-- The instruction bound of the resume transition. -/
def resumeTime {n : ℕ} (st : SolState n) (a : Option (List (Equiv.Perm (Fin n)))) : ℕ :=
  NormalClosureW.time C n (stS st).length (ansLen a) +
    NormalClosureW.alloc C n (stS st).length (ansLen a) +
    Z.time n (stS st).length (stN st).length + 40

/-- The register roles of the centralizer code are distinct. -/
theorem centralizerCodeW_roles_ne :
    Z.pS ≠ Z.pH ∧ Z.pS ≠ Z.nn ∧ Z.pS ≠ Z.beta ∧ Z.pS ≠ Z.half ∧ Z.pS ≠ Z.frontier ∧
    Z.pS ≠ Z.res ∧ Z.pH ≠ Z.nn ∧ Z.pH ≠ Z.beta ∧ Z.pH ≠ Z.half ∧ Z.pH ≠ Z.frontier ∧
    Z.pH ≠ Z.res ∧ Z.nn ≠ Z.beta ∧ Z.nn ≠ Z.half ∧ Z.nn ≠ Z.frontier ∧ Z.nn ≠ Z.res ∧
    Z.beta ≠ Z.half ∧ Z.beta ≠ Z.frontier ∧ Z.beta ≠ Z.res ∧ Z.half ≠ Z.frontier ∧
    Z.half ≠ Z.res ∧ Z.frontier ≠ Z.res := by
  have h := Z.roles_nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at h
  tauto

set_option maxHeartbeats 8000000 in
/-- **The resume transition.** From a state `st` (`SolStateAt`) at `pa`, an answer `a`
(`OptListAt`) at `pb` and the environment cell `n` at `env`, the code writes the outcome
`solResume O st a` (`GYieldAt` for `solRep n`) at `res`, within `resumeTime C Z st a`
instructions, in the shape of `GTransitionCode.exec_resume`. -/
theorem resume_exec {w : ℕ} (hw : 2 ≤ w) (x : Data (16 + K C L Z)) {n f : ℕ}
    {st : SolState n} {a : Option (List (Equiv.Perm (Fin n)))}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (henv : x.regs env < f ∧ x.mem (x.regs env) = n)
    (hst : SolStateAt w x.mem (x.regs pa) st f) (hans : OptListAt w x.mem (x.regs pb) a f)
    (hfit : Fits w (f + resumeTime C Z st a)) :
    CitedRun w (resumeCode C L Z) x frontier [env, beta, half] f (resumeTime C Z st a)
      fun y => GYieldAt (solRep n) (solStateRep n) w y.mem (y.regs res) (solResume O st a)
        (y.regs frontier) := by
  have hrT : resumeTime C Z st a = NormalClosureW.time C n (stS st).length (ansLen a) +
      NormalClosureW.alloc C n (stS st).length (ansLen a) +
      Z.time n (stS st).length (stN st).length + 40 := rfl
  have f0 : Fits w 1 := hfit.of_le (by omega)
  unfold CitedRun resumeCode
  refine WP.exists_execWithin ?_
  cases a with
  | some R =>
    obtain ⟨ha1, ha2, hR⟩ := hans
    obtain ⟨S, hSe, hS, hpa1⟩ : ∃ S, stS st = S ∧
        PermListAt w x.mem (x.mem (x.regs pa + 1)) S f ∧ x.regs pa + 1 < f := by
      cases st with
      | afterN S N => exact ⟨S, rfl, hst.2.2.1, by have := hst.1; omega⟩
      | afterC S => exact ⟨S, rfl, hst.2.2, hst.1⟩
    have hres : solResume O st (some R) = .done (some (normalClosureGens O S R)) := by
      cases st with
      | afterN S' N => simp only [stS] at hSe; subst hSe; rfl
      | afterC S' => simp only [stS] at hSe; subst hSe; rfl
    rw [hSe] at hrT
    simp only [ansLen] at hrT
    have fpa : Fits w (x.regs pa + 1) := hfit.of_le (by omega)
    have fpb : Fits w (x.regs pb + 1) := hfit.of_le (by omega)
    wram_exec [henv.2, ha2]
    refine WP.name fun y₁ hy₁ => ?_
    have em₁ : y₁.mem = x.mem := by subst hy₁; rfl
    wram_call (NormalClosureW.exec C hw (y₁.comap (ncB C L Z)) (n := n) (f := f) (X := S) (Y := R)
        (by show y₁.regs b5 = f; subst hy₁; wram_simp [hf])
        (by show y₁.regs b2 = n; subst hy₁; wram_simp [henv.2])
        (by show y₁.regs b3 = radix w; subst hy₁; wram_simp [hbeta])
        (by show y₁.regs b4 = w / 2; subst hy₁; wram_simp [hhalf])
        (by show PermListAt w y₁.mem (y₁.regs b0) S f; subst hy₁; wram_simp; exact hS)
        (by show PermListAt w y₁.mem (y₁.regs b1) R f; subst hy₁; wram_simp; exact hR)
        (hfit.of_le (by omega)))
      renamed (ncB_injective C L Z) with y₂ ⟨⟨hL₂, hlo₂, hhi₂, hmem₂, -, -, -, -, -⟩, hout₂⟩
    have k₂ : ∀ q : Fin (16 + K C L Z), q.val < 16 → y₂.regs q = y₁.regs q :=
      fun q hq => hout₂ q fun k => ncB_ne C L Z k q hq
    obtain ⟨P, hP⟩ : ∃ v, y₂.regs b6 = v := ⟨_, rfl⟩
    obtain ⟨F₁, hF₁⟩ : ∃ v, y₂.regs b5 = v := ⟨_, rfl⟩
    have hL₂' : PermListAt w y₂.mem P (normalClosureGens O S R) F₁ := by
      rw [← hP, ← hF₁]; exact hL₂
    have hlo₂' : f ≤ F₁ := by rw [← hF₁]; exact hlo₂
    have hhi₂' : F₁ ≤ f + NormalClosureW.alloc C n S.length R.length := by rw [← hF₁]; exact hhi₂
    wram_exec [hP, hF₁]
    refine WP.name fun y₃ hy₃ => ?_
    have r₃ : ∀ q : Fin (16 + K C L Z), q.val < 16 → q ≠ u3 → q ≠ frontier →
        y₃.regs q = y₁.regs q := by
      intro q hq e1 e2; rw [← k₂ q hq]; subst hy₃; wram_simp
    have r₁ : ∀ q : Fin (16 + K C L Z), q.val < 7 → q ≠ frontier → y₁.regs q = x.regs q := by
      intro q hq e
      have e3 : q ≠ one := Fin.ne_of_val_ne (by show q.val ≠ 8; omega)
      have e4 : q ≠ zero := Fin.ne_of_val_ne (by show q.val ≠ 9; omega)
      have e5 : q ≠ nn := Fin.ne_of_val_ne (by show q.val ≠ 7; omega)
      have e6 : q ≠ kd := Fin.ne_of_val_ne (by show q.val ≠ 15; omega)
      have e7 : q ≠ fl := Fin.ne_of_val_ne (by show q.val ≠ 14; omega)
      have e8 : q ≠ u1 := Fin.ne_of_val_ne (by show q.val ≠ 11; omega)
      have e9 : q ≠ u2 := Fin.ne_of_val_ne (by show q.val ≠ 12; omega)
      have e10 : q ≠ b0 := Fin.ne_of_val_ne (by show q.val ≠ 16; omega)
      have e11 : q ≠ b1 := Fin.ne_of_val_ne (by show q.val ≠ 17; omega)
      have e12 : q ≠ b2 := Fin.ne_of_val_ne (by show q.val ≠ 18; omega)
      have e13 : q ≠ b3 := Fin.ne_of_val_ne (by show q.val ≠ 19; omega)
      have e14 : q ≠ b4 := Fin.ne_of_val_ne (by show q.val ≠ 20; omega)
      have e15 : q ≠ b5 := Fin.ne_of_val_ne (by show q.val ≠ 21; omega)
      subst hy₁; wram_simp
    have h1₃ : y₃.regs one = 1 := by
      rw [r₃ one (by simp) (by simp) (by simp)]; subst hy₁; wram_simp
    have hfr₃ : y₃.regs frontier = F₁ := by subst hy₃; wram_simp [hF₁]
    have hu₃ : y₃.regs u3 = P := by subst hy₃; wram_simp [hP]
    have em₃ : y₃.mem = y₂.mem := by subst hy₃; rfl
    wram_call (RecW.doneSome_exec (w := w) (frontier := frontier) (res := res) (t := t)
        (one := one) (a := u3) (by simp) y₃ (F := F₁) hfr₃ h1₃ (hfit.of_le (by omega)))
      with y₄ ⟨hres₄, hfr₄, hc0, hc1, hc2, hc3, hmem₄, hk₄⟩
    have m₄ : ∀ a < F₁, y₄.mem a = y₂.mem a := fun a ha => by rw [hmem₄ a ha, em₃]
    refine ⟨by omega, ?_, by rw [hfr₄]; omega, by rw [hfr₄]; omega, fun a ha => ?_,
      fun q hq => ?_⟩
    · rw [hres, hres₄, hfr₄]
      exact gYieldAt_doneSome hc0 (hc1.trans hu₃) hc2 hc3 ((hL₂'.mono_mem m₄).mono (by omega))
    · rw [m₄ a (by omega), hmem₂ a ha, em₁]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl <;>
        rw [hk₄ _ (by simp) (by simp) (by simp), r₃ _ (by simp) (by simp) (by simp),
          r₁ _ (by simp) (by simp)]
  | none =>
    obtain ⟨ha1, ha2⟩ := hans
    obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, d16, d17, d18,
      d19, d20, d21⟩ := centralizerCodeW_roles_ne Z
    have hZi := zB_injective C L Z
    cases st with
    | afterN S N =>
      obtain ⟨hs1, hs2, hS, hN⟩ := hst
      simp only [stS, stN, ansLen] at hrT
      have hres : solResume O (.afterN S N) none = .call (centralizerGens O S N) (.afterC S) :=
        rfl
      have z1 : zpS (C := C) (L := L) (Z := Z) ≠ zpH := fun e => d1 (hZi e)
      have z2 : zpS (C := C) (L := L) (Z := Z) ≠ znn := fun e => d2 (hZi e)
      have z3 : zpS (C := C) (L := L) (Z := Z) ≠ zbeta := fun e => d3 (hZi e)
      have z4 : zpS (C := C) (L := L) (Z := Z) ≠ zhalf := fun e => d4 (hZi e)
      have z5 : zpS (C := C) (L := L) (Z := Z) ≠ zfr := fun e => d5 (hZi e)
      have z7 : zpH (C := C) (L := L) (Z := Z) ≠ znn := fun e => d7 (hZi e)
      have z8 : zpH (C := C) (L := L) (Z := Z) ≠ zbeta := fun e => d8 (hZi e)
      have z9 : zpH (C := C) (L := L) (Z := Z) ≠ zhalf := fun e => d9 (hZi e)
      have z10 : zpH (C := C) (L := L) (Z := Z) ≠ zfr := fun e => d10 (hZi e)
      have z12 : znn (C := C) (L := L) (Z := Z) ≠ zbeta := fun e => d12 (hZi e)
      have z13 : znn (C := C) (L := L) (Z := Z) ≠ zhalf := fun e => d13 (hZi e)
      have z14 : znn (C := C) (L := L) (Z := Z) ≠ zfr := fun e => d14 (hZi e)
      have z16 : zbeta (C := C) (L := L) (Z := Z) ≠ zhalf := fun e => d16 (hZi e)
      have z17 : zbeta (C := C) (L := L) (Z := Z) ≠ zfr := fun e => d17 (hZi e)
      have z19 : zhalf (C := C) (L := L) (Z := Z) ≠ zfr := fun e => d19 (hZi e)
      have o1 : ∀ j, zB C L Z j ≠ u1 := fun j => zB_ne C L Z j u1 (by simp)
      have o2 : ∀ j, zB C L Z j ≠ u2 := fun j => zB_ne C L Z j u2 (by simp)
      have o3 : ∀ j, zB C L Z j ≠ nn := fun j => zB_ne C L Z j nn (by simp)
      have o4 : ∀ j, zB C L Z j ≠ beta := fun j => zB_ne C L Z j beta (by simp)
      have o5 : ∀ j, zB C L Z j ≠ half := fun j => zB_ne C L Z j half (by simp)
      have o6 : ∀ j, zB C L Z j ≠ frontier := fun j => zB_ne C L Z j frontier (by simp)
      have fpa : Fits w (x.regs pa + 1) := hfit.of_le (by omega)
      have fpa2 : Fits w (x.regs pa + 1 + 1) := hfit.of_le (by omega)
      wram_exec [henv.2, ha2, hs2]
      refine WP.name fun y₁ hy₁ => ?_
      have em₁ : y₁.mem = x.mem := by subst hy₁; rfl
      obtain ⟨y₂, hy₂, hout₂, hlo₂, hhi₂, hmem₂, -, hframe₂⟩ :=
        Z.exec_rename hZi y₁ hw (S := S) (H := N)
          (by show y₁.regs zbeta = radix w; subst hy₁; wram_simp [hbeta])
          (by show y₁.regs zhalf = w / 2; subst hy₁; wram_simp [hhalf])
          (by show y₁.regs zfr = f; subst hy₁; wram_simp [hf])
          (by show y₁.regs znn = n; subst hy₁; wram_simp [henv.2])
          (by show PermListAt w y₁.mem (y₁.regs zpS) S f; rw [em₁]; subst hy₁; wram_simp
              exact hS)
          (by show PermListAt w y₁.mem (y₁.regs zpH) N f; rw [em₁]; subst hy₁; wram_simp
              exact hN)
          (hfit.of_le (by omega))
      refine WP.of_execWithin hy₂ ?_
      have k₂ : ∀ q : Fin (16 + K C L Z), q.val < 16 → y₂.regs q = y₁.regs q :=
        fun q hq => hframe₂ q fun k => zB_ne C L Z k q hq
      obtain ⟨P, hP⟩ : ∃ v, y₂.regs zres = v := ⟨_, rfl⟩
      obtain ⟨F₁, hF₁⟩ : ∃ v, y₂.regs zfr = v := ⟨_, rfl⟩
      have hC₂ : PermListAt w y₂.mem P (centralizerGens O S N) F₁ := by
        rw [← hP, ← hF₁]; exact hout₂
      have hlo₂' : f ≤ F₁ := by rw [← hF₁]; exact hlo₂
      have hhi₂' : F₁ ≤ f + Z.time n S.length N.length := by rw [← hF₁]; exact hhi₂
      wram_exec [hP, hF₁]
      refine WP.name fun y₃ hy₃ => ?_
      have r₃ : ∀ q : Fin (16 + K C L Z), q.val < 16 → q ≠ u3 → q ≠ frontier →
          y₃.regs q = y₁.regs q := by
        intro q hq e1 e2; rw [← k₂ q hq]; subst hy₃; wram_simp
      have r₁ : ∀ q : Fin (16 + K C L Z), q.val < 7 → q ≠ frontier → y₁.regs q = x.regs q := by
        intro q hq e
        have e3 : q ≠ one := Fin.ne_of_val_ne (by show q.val ≠ 8; omega)
        have e4 : q ≠ zero := Fin.ne_of_val_ne (by show q.val ≠ 9; omega)
        have e5 : q ≠ nn := Fin.ne_of_val_ne (by show q.val ≠ 7; omega)
        have e6 : q ≠ kd := Fin.ne_of_val_ne (by show q.val ≠ 15; omega)
        have e7 : q ≠ fl := Fin.ne_of_val_ne (by show q.val ≠ 14; omega)
        have e8 : q ≠ u1 := Fin.ne_of_val_ne (by show q.val ≠ 11; omega)
        have e9 : q ≠ u2 := Fin.ne_of_val_ne (by show q.val ≠ 12; omega)
        have e10 : ∀ j, zB C L Z j ≠ q := fun j => zB_ne C L Z j q (by omega)
        subst hy₁; wram_simp
      have h1₃ : y₃.regs one = 1 := by
        rw [r₃ one (by simp) (by simp) (by simp)]; subst hy₁; wram_simp
      have h0₃ : y₃.regs zero = 0 := by
        rw [r₃ zero (by simp) (by simp) (by simp)]; subst hy₁; wram_simp
      have hfr₃ : y₃.regs frontier = F₁ := by subst hy₃; wram_simp [hF₁]
      have hu₃ : y₃.regs u3 = P := by subst hy₃; wram_simp [hP]
      have hu1 : y₃.regs u1 = x.mem (x.regs pa + 1) := by
        rw [r₃ u1 (by simp) (by simp) (by simp)]; subst hy₁; wram_simp
      have em₃ : y₃.mem = y₂.mem := by subst hy₃; rfl
      wram_call (RecW.callC_exec (w := w) (frontier := frontier) (res := res) (t := t)
          (one := one) (zero := zero) (a := u1) (b := u3) (by simp) y₃ (F := F₁) hfr₃ h1₃ h0₃
          (hfit.of_le (by omega)))
        with y₄ ⟨hres₄, hfr₄, hc0, hc1, hc2, hc3, hc4, hmem₄, hk₄⟩
      have m₄ : ∀ a < F₁, y₄.mem a = y₂.mem a := fun a ha => by rw [hmem₄ a ha, em₃]
      have m₂ : ∀ a < f, y₂.mem a = x.mem a := fun a ha => by rw [hmem₂ a ha, em₁]
      refine ⟨by omega, ?_, by rw [hfr₄]; omega, by rw [hfr₄]; omega, fun a ha => ?_,
        fun q hq => ?_⟩
      · rw [hres, hres₄, hfr₄]
        refine gYieldAt_callC hc0 (hc1.trans hu1) hc2 (hc3.trans hu₃) hc4 ?_
          ((hC₂.mono_mem m₄).mono (by omega))
        refine (hS.mono_mem fun a ha => ?_).mono (by omega)
        rw [m₄ a (by omega), m₂ a ha]
      · rw [m₄ a (by omega), m₂ a ha]
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl <;>
          rw [hk₄ _ (by simp) (by simp) (by simp), r₃ _ (by simp) (by simp) (by simp),
            r₁ _ (by simp) (by simp)]
    | afterC S =>
      obtain ⟨hs1, hs2, hS⟩ := hst
      have hres : solResume O (.afterC S) none = .done none := rfl
      wram_exec [henv.2, ha2, hs2]
      refine WP.name fun y₁ hy₁ => ?_
      have r₁ : ∀ q : Fin (16 + K C L Z), q.val < 7 → y₁.regs q = x.regs q := by
        intro q hq
        have e3 : q ≠ one := Fin.ne_of_val_ne (by show q.val ≠ 8; omega)
        have e4 : q ≠ zero := Fin.ne_of_val_ne (by show q.val ≠ 9; omega)
        have e5 : q ≠ nn := Fin.ne_of_val_ne (by show q.val ≠ 7; omega)
        have e6 : q ≠ kd := Fin.ne_of_val_ne (by show q.val ≠ 15; omega)
        have e7 : q ≠ fl := Fin.ne_of_val_ne (by show q.val ≠ 14; omega)
        subst hy₁; wram_simp
      have em₁ : y₁.mem = x.mem := by subst hy₁; rfl
      wram_call (RecW.doneNone_exec (w := w) (frontier := frontier) (res := res) (t := t)
          (one := one) (zero := zero) (by simp) y₁ (F := f)
          (by rw [r₁ frontier (by simp)]; exact hf)
          (by subst hy₁; wram_simp) (by subst hy₁; wram_simp) (hfit.of_le (by omega)))
        with y₂ ⟨hres₂, hfr₂, hc0, hc1, hc2, hmem₂, hk₂⟩
      refine ⟨by omega, ?_, by rw [hfr₂]; omega, by rw [hfr₂]; omega, fun a ha => ?_,
        fun q hq => ?_⟩
      · rw [hres, hres₂, hfr₂]
        exact gYieldAt_doneNone hc0 hc1 hc2
      · rw [hmem₂ a ha, em₁]
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl <;>
          rw [hk₂ _ (by simp) (by simp) (by simp), r₁ _ (by simp)]

end SolW

end ShortestVectorLIP.WordRAM.KL90W
