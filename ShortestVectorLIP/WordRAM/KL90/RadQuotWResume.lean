import ShortestVectorLIP.WordRAM.KL90.RadQuotWFactList
import ShortestVectorLIP.WordRAM.KL90.PreimageW

/-!
# [KL90] stage W9 on the word RAM: the register file of RadQ and the resume transition

The transitions of the coroutine `radCo O sf` (`Algorithm/KL90/RadQuot.lean`) share one register
file `Fin (32 + radK C R Z F)`: the roles and scratch of the transitions in the registers `0–31`,
and one bank at `32` large enough for every program they call (`SLPMapListW`, `TrivBW`,
`KernelGensW`, the centralizer code `Z`, the radical chain code `R`, the socle-factor code `F`,
`FactPermListW`, `PreimageGensW`, `PruneW`). This file fixes the layout and proves the resume
transition. No result of the paper is proved here.

## The resume transition `RadW.resumeCode` (`radResume O st R = done (radPull O S T C Cπ R)`)

`D ← *env`; `S, T, C, Cπ` from the state record `[→S, →T, →C, →Cπ]` at `pa`; `PreimageGensW` on
`(C, Cπ, R)` (`R` at `pb`), `PreimageGensW` on `(S, T, ·)`, `PruneW`, and the record `[1, →out]`.
-/

namespace ShortestVectorLIP.WordRAM.KL90W

open Cslib.WordRAM Cslib.WordRAM.Multiword
open ShortestVectorLIP.WordRAM
open Algorithm Algorithm.KL90

namespace RadW

variable {O : MembershipOracle} {sf : SocleFactorsFn}

/-- The size of the shared bank. -/
def radK (C : MembershipCode O) (R : RadImagesCodeW O) (Z : CentralizerCodeW O)
    (F : SocleFactorsCodeW O sf) : ℕ :=
  max (16 + PreimageGensW.bk C) (max (C.r + 16) (max (C.r + 16 + 16 + 48 + 32)
    (max (16 + SLPMapListW.bk C) (max (16 + KernelGensW.bk C) (max R.r (max Z.r F.r))))))

section Bank

variable {C : MembershipCode O} {R : RadImagesCodeW O} {Z : CentralizerCodeW O}
  {F : SocleFactorsCodeW O sf}

theorem le_radK_pre : 16 + PreimageGensW.bk C ≤ radK C R Z F := le_max_left _ _
theorem le_radK_prune : C.r + 16 ≤ radK C R Z F :=
  (le_max_left _ _).trans (le_max_right _ _)
theorem le_radK_fact : C.r + 16 + 16 + 48 + 32 ≤ radK C R Z F :=
  ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
theorem le_radK_slp : 16 + SLPMapListW.bk C ≤ radK C R Z F :=
  (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)
theorem le_radK_ker : 16 + KernelGensW.bk C ≤ radK C R Z F :=
  ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
    (le_max_right _ _)).trans (le_max_right _ _)
theorem le_radK_R : R.r ≤ radK C R Z F :=
  (((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
    (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)
theorem le_radK_Z : Z.r ≤ radK C R Z F :=
  ((((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
    (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
    (le_max_right _ _)
theorem le_radK_F : F.r ≤ radK C R Z F :=
  ((((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
    (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
    (le_max_right _ _)

/-- **The bank**: register `j` of a program with at most `radK` registers is register `32 + j`. -/
abbrev bnk (C : MembershipCode O) (R : RadImagesCodeW O) (Z : CentralizerCodeW O)
    (F : SocleFactorsCodeW O sf) {r : ℕ} (h : r ≤ radK C R Z F) (j : Fin r) :
    Fin (32 + radK C R Z F) :=
  ⟨32 + j.val, by have := j.2; omega⟩

theorem bnk_injective {r : ℕ} (h : r ≤ radK C R Z F) : (bnk C R Z F h).Injective := by
  intro a b e; have := congrArg Fin.val e; simp only at this; exact Fin.ext (by omega)

theorem bnk_ne {r : ℕ} (h : r ≤ radK C R Z F) (j : Fin r) (i : Fin (32 + radK C R Z F))
    (hi : i.val < 32) : bnk C R Z F h j ≠ i := by
  intro e; have := congrArg Fin.val e; simp only at this; omega

end Bank

section Regs

variable {M : ℕ}

/-- First input: the request (start) or the state (resume). -/
abbrev pa : Fin (32 + M) := ⟨0, by omega⟩
/-- Second input: the answer (resume). -/
abbrev pb : Fin (32 + M) := ⟨1, by omega⟩
/-- The environment (one cell holding `D`). -/
abbrev env : Fin (32 + M) := ⟨2, by omega⟩
/-- Holds `radix w`. -/
abbrev beta : Fin (32 + M) := ⟨3, by omega⟩
/-- Holds `w / 2`. -/
abbrev half : Fin (32 + M) := ⟨4, by omega⟩
/-- The frontier. -/
abbrev frontier : Fin (32 + M) := ⟨5, by omega⟩
/-- Output: the outcome record. -/
abbrev res : Fin (32 + M) := ⟨6, by omega⟩
/-- Constant one. -/
abbrev one : Fin (32 + M) := ⟨7, by omega⟩
/-- The degree `D`. -/
abbrev nn : Fin (32 + M) := ⟨8, by omega⟩
/-- Scratch: addresses. -/
abbrev t : Fin (32 + M) := ⟨9, by omega⟩
/-- `S`. -/
abbrev pS : Fin (32 + M) := ⟨10, by omega⟩
/-- `T`. -/
abbrev pT : Fin (32 + M) := ⟨11, by omega⟩
/-- `C`. -/
abbrev pC : Fin (32 + M) := ⟨12, by omega⟩
/-- `Cπ`. -/
abbrev pCp : Fin (32 + M) := ⟨13, by omega⟩
/-- First intermediate list. -/
abbrev p1 : Fin (32 + M) := ⟨14, by omega⟩
/-- Second intermediate list. -/
abbrev p2 : Fin (32 + M) := ⟨15, by omega⟩
/-- Third intermediate list. -/
abbrev p3 : Fin (32 + M) := ⟨16, by omega⟩
/-- `K`. -/
abbrev pK : Fin (32 + M) := ⟨17, by omega⟩
/-- `Y = ψ(K)`. -/
abbrev pY : Fin (32 + M) := ⟨18, by omega⟩
/-- A flag. -/
abbrev fl : Fin (32 + M) := ⟨19, by omega⟩
/-- `C_X(Y)`. -/
abbrev pCY : Fin (32 + M) := ⟨20, by omega⟩
/-- The socle factors. -/
abbrev pF : Fin (32 + M) := ⟨21, by omega⟩
/-- `Yπ`. -/
abbrev pYp : Fin (32 + M) := ⟨22, by omega⟩
/-- Constant zero. -/
abbrev zero : Fin (32 + M) := ⟨23, by omega⟩

end Regs

/-- The register roles of the transitions are distinct. -/
theorem roles_nodup {M : ℕ} :
    ([pa, pb, env, beta, half, frontier, res] : List (Fin (32 + M))).Nodup := by
  simp

section BankRegs

variable {C : MembershipCode O} {R : RadImagesCodeW O} {Z : CentralizerCodeW O}
  {F : SocleFactorsCodeW O sf}

theorem lt_radK_pre (k : ℕ) (hk : k < 16) : 32 + k < 32 + radK C R Z F := by
  have := le_radK_pre (C := C) (R := R) (Z := Z) (F := F); unfold PreimageGensW.bk at this
  omega

theorem lt_radK_prune (k : ℕ) (hk : k < 16) : 32 + C.r + k < 32 + radK C R Z F := by
  have := le_radK_prune (C := C) (R := R) (Z := Z) (F := F); omega

/-- `PreimageGensW.pS`. -/
abbrev gS : Fin (32 + radK C R Z F) := ⟨32 + 0, lt_radK_pre 0 (by omega)⟩
/-- `PreimageGensW.pT`. -/
abbrev gT : Fin (32 + radK C R Z F) := ⟨32 + 1, lt_radK_pre 1 (by omega)⟩
/-- `PreimageGensW.pU`. -/
abbrev gU : Fin (32 + radK C R Z F) := ⟨32 + 2, lt_radK_pre 2 (by omega)⟩
/-- `PreimageGensW.nn`. -/
abbrev gnn : Fin (32 + radK C R Z F) := ⟨32 + 3, lt_radK_pre 3 (by omega)⟩
/-- `PreimageGensW.mm`. -/
abbrev gmm : Fin (32 + radK C R Z F) := ⟨32 + 4, lt_radK_pre 4 (by omega)⟩
/-- `PreimageGensW.beta`. -/
abbrev gbeta : Fin (32 + radK C R Z F) := ⟨32 + 5, lt_radK_pre 5 (by omega)⟩
/-- `PreimageGensW.half`. -/
abbrev ghalf : Fin (32 + radK C R Z F) := ⟨32 + 6, lt_radK_pre 6 (by omega)⟩
/-- `PreimageGensW.frontier`. -/
abbrev gfr : Fin (32 + radK C R Z F) := ⟨32 + 7, lt_radK_pre 7 (by omega)⟩
/-- `PreimageGensW.res`. -/
abbrev gres : Fin (32 + radK C R Z F) := ⟨32 + 8, lt_radK_pre 8 (by omega)⟩
/-- `PruneW.pl`. -/
abbrev Qpl : Fin (32 + radK C R Z F) := ⟨32 + C.r + 0, lt_radK_prune 0 (by omega)⟩
/-- `PruneW.beta`. -/
abbrev Qbeta : Fin (32 + radK C R Z F) := ⟨32 + C.r + 1, lt_radK_prune 1 (by omega)⟩
/-- `PruneW.half`. -/
abbrev Qhalf : Fin (32 + radK C R Z F) := ⟨32 + C.r + 2, lt_radK_prune 2 (by omega)⟩
/-- `PruneW.frontier`. -/
abbrev Qfr : Fin (32 + radK C R Z F) := ⟨32 + C.r + 3, lt_radK_prune 3 (by omega)⟩
/-- `PruneW.res`. -/
abbrev Qres : Fin (32 + radK C R Z F) := ⟨32 + C.r + 4, lt_radK_prune 4 (by omega)⟩

end BankRegs

section Resume

variable (C : MembershipCode O) (R : RadImagesCodeW O) (Z : CentralizerCodeW O)
  (F : SocleFactorsCodeW O sf)

/-- `PreimageGensW` in the bank. -/
abbrev gb : Fin (16 + PreimageGensW.bk C) → Fin (32 + radK C R Z F) :=
  bnk C R Z F le_radK_pre

/-- `PruneW` in the bank. -/
abbrev qb : Fin (C.r + 16) → Fin (32 + radK C R Z F) :=
  bnk C R Z F le_radK_prune

/-- **The resume transition**: the two preimages, the pruning and the record `done`. -/
def resumeCode : Code .standard (32 + radK C R Z F) := ram[
  one ← #1; nn ← *env;
  pS ← *pa; t ← pa + one; pT ← *t; t ← t + one; pC ← *t; t ← t + one; pCp ← *t;
  gS ← pC; gT ← pCp; gU ← pb; gnn ← nn; gmm ← nn; gbeta ← beta; ghalf ← half; gfr ← frontier;
  ⟪(PreimageGensW.program C).rename (gb C R Z F)⟫; p1 ← gres; frontier ← gfr;
  gS ← pS; gT ← pT; gU ← p1; gnn ← nn; gmm ← nn; gbeta ← beta; ghalf ← half; gfr ← frontier;
  ⟪(PreimageGensW.program C).rename (gb C R Z F)⟫; p2 ← gres; frontier ← gfr;
  Qpl ← p2; Qbeta ← beta; Qhalf ← half; Qfr ← frontier;
  ⟪(PruneW.program C).rename (qb C R Z F)⟫; p3 ← Qres; frontier ← Qfr;
  t ← frontier; *t ← one; t ← t + one; *t ← p3; res ← frontier; frontier ← t + one ]

/-- The instruction bound of the resume transition (it also bounds the allocation). -/
def resumeTime {D : ℕ} (st : RadState D) (Rl : List (Equiv.Perm (Fin D))) : ℕ :=
  PreimageGensW.time C D D st.C.length st.Cπ.length Rl.length +
    PreimageGensW.alloc C D D st.C.length st.Cπ.length Rl.length +
    PreimageGensW.time C D D st.S.length st.T.length
      (preimageGens O st.C st.Cπ Rl).length +
    PreimageGensW.alloc C D D st.S.length st.T.length
      (preimageGens O st.C st.Cπ Rl).length +
    PruneW.time C D (preimageGens O st.S st.T (preimageGens O st.C st.Cπ Rl)).length +
    PruneW.alloc C D (preimageGens O st.S st.T (preimageGens O st.C st.Cπ Rl)).length + 60

set_option maxHeartbeats 16000000 in
/-- **The resume transition** `radResume O st R` (the contract `exec_resume` of a
`GTransitionCode`). -/
theorem resume_exec {w : ℕ} (x : Data (32 + radK C R Z F)) {D f : ℕ} {st : RadState D}
    {Rl : List (Equiv.Perm (Fin D))} (hw : 2 ≤ w) (hbeta : x.regs beta = radix w)
    (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (henv : (solEnvRep D).At w x.mem (x.regs env) () f)
    (hst : (radStateRep D).At w x.mem (x.regs pa) st f)
    (hR : (solReqRep D).At w x.mem (x.regs pb) Rl f)
    (hfit : Fits w (f + resumeTime C st Rl)) :
    CitedRun w (resumeCode C R Z F) x frontier [env, beta, half] f (resumeTime C st Rl)
      fun y => GYieldAt (radRep D) (radStateRep D) w y.mem (y.regs res)
        ((radCo O sf).resume st Rl) (y.regs frontier) := by
  obtain ⟨PA, hPA⟩ : ∃ p, x.regs pa = p := ⟨_, rfl⟩
  obtain ⟨PE, hPE⟩ : ∃ p, x.regs env = p := ⟨_, rfl⟩
  obtain ⟨PB, hPB⟩ : ∃ p, x.regs pb = p := ⟨_, rfl⟩
  rw [hPA] at hst
  rw [hPE] at henv
  rw [hPB] at hR
  obtain ⟨hst0, hS, hT, hC, hCp⟩ := hst
  obtain ⟨he0, he1⟩ := henv
  have hR' : PermListAt w x.mem PB Rl f := hR
  have hRf := hR'.1
  have hTdef : resumeTime C st Rl =
      PreimageGensW.time C D D st.C.length st.Cπ.length Rl.length +
      PreimageGensW.alloc C D D st.C.length st.Cπ.length Rl.length +
      PreimageGensW.time C D D st.S.length st.T.length (preimageGens O st.C st.Cπ Rl).length +
      PreimageGensW.alloc C D D st.S.length st.T.length (preimageGens O st.C st.Cπ Rl).length +
      PruneW.time C D (preimageGens O st.S st.T (preimageGens O st.C st.Cπ Rl)).length +
      PruneW.alloc C D (preimageGens O st.S st.T (preimageGens O st.C st.Cπ Rl)).length + 60 :=
    rfl
  have fa1 : Fits w (PA + 1) := hfit.of_le (by omega)
  have fa2 : Fits w (PA + 1 + 1) := hfit.of_le (by omega)
  have fa3 : Fits w (PA + 1 + 1 + 1) := hfit.of_le (by omega)
  have f0 : Fits w 1 := hfit.of_le (by omega)
  unfold CitedRun resumeCode
  wram_exec [hPA, hPE, he1, hPB, hbeta, hhalf, hf]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = x.mem := by subst hy₁; rfl
  -- the first preimage
  obtain ⟨y₂, hy₂, hP1, hlo₂, hhi₂, hmem₂, -, -, -, -, -, -, -, hframe₂⟩ :=
    PreimageGensW.exec_rename C (gb C R Z F) (bnk_injective _) hw y₁ (n := D) (m := D) (f := f)
      (S := st.C) (T := st.Cπ) (U := Rl)
      (by show y₁.regs gfr = f; subst hy₁; wram_simp [hf])
      (by show y₁.regs gnn = D; subst hy₁; wram_simp [he1])
      (by show y₁.regs gmm = D; subst hy₁; wram_simp [he1])
      (by show y₁.regs gbeta = radix w; subst hy₁; wram_simp [hbeta])
      (by show y₁.regs ghalf = w / 2; subst hy₁; wram_simp [hhalf])
      (by show PermListAt w y₁.mem (y₁.regs gS) _ f; rw [em₁]; subst hy₁; wram_simp; exact hC)
      (by show PermListAt w y₁.mem (y₁.regs gT) _ f; rw [em₁]; subst hy₁; wram_simp; exact hCp)
      (by show PermListAt w y₁.mem (y₁.regs gU) _ f; rw [em₁]; subst hy₁; wram_simp [hPB]
          exact hR')
      (hfit.of_le (by omega))
  refine WP.of_execWithin hy₂ ?_
  have k₂ : ∀ q : Fin (32 + radK C R Z F), q.val < 32 → y₂.regs q = y₁.regs q :=
    fun q hq => hframe₂ q fun k => bnk_ne _ k q hq
  obtain ⟨P1, hP1a⟩ : ∃ p, y₂.regs gres = p := ⟨_, rfl⟩
  obtain ⟨F1, hF1⟩ : ∃ p, y₂.regs gfr = p := ⟨_, rfl⟩
  rw [hP1a, hF1] at hP1
  rw [hP1a] at hlo₂
  rw [hF1] at hhi₂
  have hP1f := hP1.1
  have m₂ : ∀ a < f, y₂.mem a = x.mem a := fun a ha => by rw [hmem₂ a ha, em₁]
  have y₂pS : y₂.regs pS = x.mem PA := by rw [k₂ pS (by simp)]; subst hy₁; wram_simp
  have y₂pT : y₂.regs pT = x.mem (PA + 1) := by rw [k₂ pT (by simp)]; subst hy₁; wram_simp
  have y₂nn : y₂.regs nn = D := by rw [k₂ nn (by simp)]; subst hy₁; wram_simp [he1]
  have y₂beta : y₂.regs beta = radix w := by rw [k₂ beta (by simp)]; subst hy₁; wram_simp [hbeta]
  have y₂half : y₂.regs half = w / 2 := by rw [k₂ half (by simp)]; subst hy₁; wram_simp [hhalf]
  have y₂one : y₂.regs one = 1 := by rw [k₂ one (by simp)]; subst hy₁; wram_simp
  have y₂env : y₂.regs env = PE := by rw [k₂ env (by simp)]; subst hy₁; wram_simp [hPE]
  wram_exec [hP1a, hF1, y₂pS, y₂pT, y₂nn, y₂beta, y₂half]
  refine WP.name fun y₃ hy₃ => ?_
  have em₃ : y₃.mem = y₂.mem := by subst hy₃; rfl
  -- the second preimage
  obtain ⟨y₄, hy₄, hP2, hlo₄, hhi₄, hmem₄, -, -, -, -, -, -, -, hframe₄⟩ :=
    PreimageGensW.exec_rename C (gb C R Z F) (bnk_injective _) hw y₃ (n := D) (m := D)
      (f := F1) (S := st.S) (T := st.T) (U := preimageGens O st.C st.Cπ Rl)
      (by show y₃.regs gfr = F1; subst hy₃; wram_simp [hF1])
      (by show y₃.regs gnn = D; subst hy₃; wram_simp [y₂nn])
      (by show y₃.regs gmm = D; subst hy₃; wram_simp [y₂nn])
      (by show y₃.regs gbeta = radix w; subst hy₃; wram_simp [y₂beta])
      (by show y₃.regs ghalf = w / 2; subst hy₃; wram_simp [y₂half])
      (by show PermListAt w y₃.mem (y₃.regs gS) _ F1; rw [em₃]; subst hy₃; wram_simp [y₂pS]
          exact ((hS.mono_mem m₂).mono (by omega)))
      (by show PermListAt w y₃.mem (y₃.regs gT) _ F1; rw [em₃]; subst hy₃; wram_simp [y₂pT]
          exact ((hT.mono_mem m₂).mono (by omega)))
      (by show PermListAt w y₃.mem (y₃.regs gU) _ F1; rw [em₃]; subst hy₃; wram_simp [hP1a]
          exact hP1)
      (hfit.of_le (by omega))
  refine WP.of_execWithin hy₄ ?_
  have k₄ : ∀ q : Fin (32 + radK C R Z F), q.val < 32 → y₄.regs q = y₃.regs q :=
    fun q hq => hframe₄ q fun k => bnk_ne _ k q hq
  obtain ⟨P2, hP2a⟩ : ∃ p, y₄.regs gres = p := ⟨_, rfl⟩
  obtain ⟨F2, hF2⟩ : ∃ p, y₄.regs gfr = p := ⟨_, rfl⟩
  rw [hP2a, hF2] at hP2
  rw [hP2a] at hlo₄
  rw [hF2] at hhi₄
  have hP2f := hP2.1
  have y₄nn : y₄.regs nn = D := by rw [k₄ nn (by simp)]; subst hy₃; wram_simp [y₂nn]
  have y₄beta : y₄.regs beta = radix w := by
    rw [k₄ beta (by simp)]; subst hy₃; wram_simp [y₂beta]
  have y₄half : y₄.regs half = w / 2 := by rw [k₄ half (by simp)]; subst hy₃; wram_simp [y₂half]
  have y₄one : y₄.regs one = 1 := by rw [k₄ one (by simp)]; subst hy₃; wram_simp [y₂one]
  have y₄env : y₄.regs env = PE := by rw [k₄ env (by simp)]; subst hy₃; wram_simp [y₂env]
  wram_exec [hP2a, hF2, y₄beta, y₄half]
  refine WP.name fun y₅ hy₅ => ?_
  have em₅ : y₅.mem = y₄.mem := by subst hy₅; rfl
  -- the pruning
  obtain ⟨y₆, hy₆, hres₆, hP3, -, -, hfr₆, hmem₆, -, -, -, hframe₆⟩ :=
    PruneW.exec_rename C (qb C R Z F) (bnk_injective _) hw y₅ (N := D)
      (ps := preimageGens O st.S st.T (preimageGens O st.C st.Cπ Rl)) (f := F2)
      (by show y₅.regs Qfr = F2; subst hy₅; wram_simp [hF2])
      (by show y₅.regs Qbeta = radix w; subst hy₅; wram_simp [y₄beta])
      (by show y₅.regs Qhalf = w / 2; subst hy₅; wram_simp [y₄half])
      (by show PermListAt w y₅.mem (y₅.regs Qpl) _ F2; rw [em₅]; subst hy₅; wram_simp [hP2a]
          exact hP2)
      (hfit.of_le (by omega))
  refine WP.of_execWithin hy₆ ?_
  have k₆ : ∀ q : Fin (32 + radK C R Z F), q.val < 32 → y₆.regs q = y₅.regs q :=
    fun q hq => hframe₆ q fun k => bnk_ne _ k q hq
  obtain ⟨F3, hF3⟩ : ∃ p, y₆.regs Qfr = p := ⟨_, rfl⟩
  have hres₆' : y₆.regs Qres = F2 := hres₆
  have hP3' : PermListAt w y₆.mem F2
      (PermGroup.prune O (preimageGens O st.S st.T (preimageGens O st.C st.Cπ Rl))) F3 := by
    rw [← hF3]; exact hP3
  have hfr₆' : F3 = F2 + 2 + 2 * (preimageGens O st.S st.T (preimageGens O st.C st.Cπ Rl)).length := by
    rw [← hF3]; exact hfr₆
  have y₆one : y₆.regs one = 1 := by rw [k₆ one (by simp)]; subst hy₅; wram_simp [y₄one]
  have y₆env : y₆.regs env = PE := by rw [k₆ env (by simp)]; subst hy₅; wram_simp [y₄env]
  have y₆beta : y₆.regs beta = radix w := by
    rw [k₆ beta (by simp)]; subst hy₅; wram_simp [y₄beta]
  have y₆half : y₆.regs half = w / 2 := by rw [k₆ half (by simp)]; subst hy₅; wram_simp [y₄half]
  have hPA3 : PruneW.alloc C D (preimageGens O st.S st.T (preimageGens O st.C st.Cπ Rl)).length =
      2 + 2 * (preimageGens O st.S st.T (preimageGens O st.C st.Cπ Rl)).length +
        citedPolyBound C.c (D + (preimageGens O st.S st.T (preimageGens O st.C st.Cπ Rl)).length) :=
    rfl
  have g1 : Fits w (F3 + 1) := hfit.of_le (by omega)
  wram_exec [hres₆', hF3, y₆one]
  refine ⟨⟨by wram_simp; omega, by wram_simp, ?_⟩, by wram_simp; omega, by wram_simp; omega,
    fun a ha => ?_, fun q hq => ?_⟩
  · wram_simp
    refine (hP3'.mono_mem fun a ha => ?_).mono (by omega)
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
  · wram_simp
    rw [hmem₆ a (by omega), em₅, hmem₄ a (by omega), em₃, m₂ a ha]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · wram_simp; rw [y₆env, hPE]
    · wram_simp; rw [y₆beta, hbeta]
    · wram_simp; rw [y₆half, hhalf]

end Resume

end RadW

end ShortestVectorLIP.WordRAM.KL90W
