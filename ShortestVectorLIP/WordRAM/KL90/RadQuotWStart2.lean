import ShortestVectorLIP.WordRAM.KL90.RadQuotWStart

/-!
# [KL90] stage W9 on the word RAM: the start transition of RadQ, main branch

The main branch of `radStart O sf (S, K)` (`ψ(K) ≠ 1`, `Algorithm/KL90/RadQuot.lean`) on the
register file of `RadQuotWResume.lean`, after the prefix of `RadQuotWStart.lean`. No result of the
paper is proved here.

## The programs

* `RadW.zzfCode`: the centralizer code `Z` on `(T, Y)` gives `C_X(Y) = radCY O S K`, again on
  `(T, C_X(Y))` gives `C = radC O S K`; the socle-factor code `F` on `C` gives `fs = sf D C`.
* `RadW.factCode`: `FactPermListW` on `(C, fs)` and on `(Y, fs)` gives `π(C)`, `π(Y)` (the request
  `radReq O sf S K`), then `RadW.callRec` writes the request `[→π(C), →π(Y)]`, the state
  `[→S, →T, →C, →π(C)]` and the outcome `[0, →request, →state]`.

The factors are searched with the length bound `RadW.factLen fs` (the longest factor).
-/

namespace ShortestVectorLIP.WordRAM.KL90W

open Cslib.WordRAM Cslib.WordRAM.Multiword
open ShortestVectorLIP.WordRAM
open Algorithm Algorithm.KL90

namespace RadW

variable {O : MembershipOracle} {sf : SocleFactorsFn}

/-! ### Factor lengths -/

/-- The length of the longest factor. -/
def factLen {n : ℕ} (fs : List (List (Equiv.Perm (Fin n)))) : ℕ :=
  (fs.map List.length).foldr max 0

/-- Every factor is at most `factLen fs` long. -/
theorem le_factLen {n : ℕ} :
    ∀ (fs : List (List (Equiv.Perm (Fin n)))) (k : ℕ) (hk : k < fs.length),
      fs[k].length ≤ factLen fs
  | [], k, hk => absurd hk (Nat.not_lt_zero _)
  | a :: fs, 0, _ => by
    show a.length ≤ max a.length (factLen fs)
    exact le_max_left _ _
  | a :: fs, k + 1, hk => by
    have h := le_factLen fs k (by simp only [List.length_cons] at hk; omega)
    exact h.trans (le_max_right a.length (factLen fs))

/-- `factLen fs` is at most a bound on the factors. -/
theorem factLen_le {n B : ℕ} :
    ∀ (fs : List (List (Equiv.Perm (Fin n)))), (∀ L ∈ fs, L.length ≤ B) → factLen fs ≤ B
  | [], _ => Nat.zero_le _
  | a :: fs, h => by
    show max a.length (factLen fs) ≤ B
    exact max_le (h a List.mem_cons_self)
      (factLen_le fs fun L hL => h L (List.mem_cons_of_mem a hL))

/-- Raising the bound keeps a list of generator lists valid. -/
theorem pll_mono {w q N f f' : ℕ} {m : ℕ → ℕ} {L : List (List (Equiv.Perm (Fin N)))}
    (h : PermListListAt w m q L f) (hf : f ≤ f') : PermListListAt w m q L f' :=
  ⟨by have := h.1; omega, h.2.1, fun k hk => (h.2.2 k hk).mono hf⟩

/-! ### The call record -/

section CallRec

variable {M : ℕ}

/-- **The call record** at the frontier `F`: the request `[π(C), π(Y)]` at `F`, the state
`[S, T, C, π(C)]` at `F + 2`, the outcome `[0, F, F + 2]` at `F + 6`; the frontier moves to
`F + 9`. -/
def callRec : Code .standard (32 + M) := ram[
  t ← frontier; *t ← pCp; t ← t + one; *t ← pYp;
  t ← t + one; p1 ← t; *t ← pS; t ← t + one; *t ← pT; t ← t + one; *t ← pC;
  t ← t + one; *t ← pCp; t ← t + one; res ← t; *t ← zero; t ← t + one; *t ← frontier;
  t ← t + one; *t ← p1; frontier ← t + one ]

set_option maxHeartbeats 4000000 in
/-- **The call record.** -/
theorem callRec_exec {w : ℕ} (x : Data (32 + M)) {F₀ : ℕ} (hfr : x.regs frontier = F₀)
    (hone : x.regs one = 1) (hzero : x.regs zero = 0) (hfit : Fits w (F₀ + 9)) :
    ∃ y, ExecWithin w callRec x y 30 ∧ y.regs res = F₀ + 6 ∧ y.regs frontier = F₀ + 9 ∧
      y.mem F₀ = x.regs pCp ∧ y.mem (F₀ + 1) = x.regs pYp ∧ y.mem (F₀ + 2) = x.regs pS ∧
      y.mem (F₀ + 2 + 1) = x.regs pT ∧ y.mem (F₀ + 2 + 2) = x.regs pC ∧
      y.mem (F₀ + 2 + 3) = x.regs pCp ∧ y.mem (F₀ + 6) = 0 ∧ y.mem (F₀ + 6 + 1) = F₀ ∧
      y.mem (F₀ + 6 + 2) = F₀ + 2 ∧ (∀ a < F₀, y.mem a = x.mem a) ∧
      ∀ q : Fin (32 + M), q ≠ t → q ≠ p1 → q ≠ res → q ≠ frontier → y.regs q = x.regs q := by
  have f1 : Fits w 1 := hfit.of_le (by omega)
  unfold callRec
  wram_exec [hfr, hone, hzero]
  refine ⟨by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp,
    by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp, fun a ha => ?_,
    fun q e1 e2 e3 e4 => ?_⟩
  · wram_simp
  · wram_simp

end CallRec

/-! ### Centralizers and socle factors -/

section Main

variable (C : MembershipCode O) (R : RadImagesCodeW O) (Z : CentralizerCodeW O)
  (F : SocleFactorsCodeW O sf)

/-- **Centralizers and factors**: `C_X(Y)`, `C = C_X(C_X(Y))` (`Z` twice) and `fs = sf D C`
(`F`). -/
def zzfCode : Code .standard (32 + radK C R Z F) := ram[
  zS ← pT; zH ← pY; zNN ← nn; zBeta ← beta; zHalf ← half; zFr ← frontier;
  ⟪Z.code.rename (bnk C R Z F le_radK_Z)⟫; pCY ← zRes; frontier ← zFr;
  zS ← pT; zH ← pCY; zNN ← nn; zBeta ← beta; zHalf ← half; zFr ← frontier;
  ⟪Z.code.rename (bnk C R Z F le_radK_Z)⟫; pC ← zRes; frontier ← zFr;
  fS ← pC; fNN ← nn; fBeta ← beta; fHalf ← half; fFr ← frontier;
  ⟪F.code.rename (bnk C R Z F le_radK_F)⟫; pF ← fRes; frontier ← fFr ]

/-- The cells allocated by `zzfCode` (the three calls). -/
def zzfAlloc {D : ℕ} (S K : List (Equiv.Perm (Fin D))) : ℕ :=
  Z.time D (radImages O S).length (radPsiK O S K).length +
    Z.time D (radImages O S).length (radCY O S K).length + F.time D (radC O S K).length

/-- The instruction bound of `zzfCode`. -/
def zzfTime {D : ℕ} (S K : List (Equiv.Perm (Fin D))) : ℕ := zzfAlloc Z F S K + 30

set_option maxHeartbeats 16000000 in
/-- **Centralizers and factors.** With `T = radImages O S` and `Y = radPsiK O S K` at `pT`, `pY`
below the frontier `F₀`, the program leaves pointers to `C = radC O S K` (`PermListAt`) and to
`sf D C` (`PermListListAt`) in `pC`, `pF`. -/
theorem zzf_exec {w : ℕ} (hw : 2 ≤ w) (y : Data (32 + radK C R Z F)) {D F₀ : ℕ}
    {S K : List (Equiv.Perm (Fin D))} (hbeta : y.regs beta = radix w)
    (hhalf : y.regs half = w / 2) (hfr : y.regs frontier = F₀) (hnn : y.regs nn = D)
    (hT : PermListAt w y.mem (y.regs pT) (radImages O S) F₀)
    (hY : PermListAt w y.mem (y.regs pY) (radPsiK O S K) F₀)
    (hfit : Fits w (F₀ + zzfAlloc Z F S K)) :
    ∃ z, ExecWithin w (zzfCode C R Z F) y z (zzfTime Z F S K) ∧
      PermListAt w z.mem (z.regs pC) (radC O S K) (z.regs frontier) ∧
      PermListListAt w z.mem (z.regs pF) (sf D (radC O S K)) (z.regs frontier) ∧
      F₀ ≤ z.regs frontier ∧ z.regs frontier ≤ F₀ + zzfAlloc Z F S K ∧
      (∀ a < F₀, z.mem a = y.mem a) ∧
      ∀ q : Fin (32 + radK C R Z F), q.val < 32 → q ≠ pCY → q ≠ pC → q ≠ pF → q ≠ frontier →
        z.regs q = y.regs q := by
  obtain ⟨z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15⟩ :=
    zRoles_bank_ne (C := C) (R := R) (Z := Z) (F := F)
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10⟩ :=
    fRoles_bank_ne (C := C) (R := R) (Z := Z) (F := F)
  have hal : zzfAlloc Z F S K = Z.time D (radImages O S).length (radPsiK O S K).length +
      Z.time D (radImages O S).length (radCY O S K).length + F.time D (radC O S K).length := rfl
  have htm : zzfTime Z F S K = zzfAlloc Z F S K + 30 := rfl
  obtain ⟨PT, hPT⟩ : ∃ p, y.regs pT = p := ⟨_, rfl⟩
  obtain ⟨PY, hPY⟩ : ∃ p, y.regs pY = p := ⟨_, rfl⟩
  rw [hPT] at hT
  rw [hPY] at hY
  rw [htm]
  unfold zzfCode
  wram_exec [hPT, hPY, hfr, hnn, hbeta, hhalf]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
  -- `C_X(Y)`
  obtain ⟨y₂, hy₂, hCY₂, hlo₂, hhi₂, hmem₂, -, hframe₂⟩ :=
    Z.exec_rename (bnk_injective (C := C) (R := R) (Z := Z) (F := F) le_radK_Z) y₁ hw
      (n := D) (f := F₀) (S := radImages O S) (H := radPsiK O S K)
      (by show y₁.regs zBeta = radix w; subst hy₁; wram_simp [hbeta])
      (by show y₁.regs zHalf = w / 2; subst hy₁; wram_simp [hhalf])
      (by show y₁.regs zFr = F₀; subst hy₁; wram_simp [hfr])
      (by show y₁.regs zNN = D; subst hy₁; wram_simp [hnn])
      (by show PermListAt w y₁.mem (y₁.regs zS) _ F₀; rw [em₁]; subst hy₁; wram_simp
          exact hT)
      (by show PermListAt w y₁.mem (y₁.regs zH) _ F₀; rw [em₁]; subst hy₁; wram_simp
          exact hY)
      (hfit.of_le (by omega))
  refine WP.of_execWithin hy₂ ?_
  have k₂ : ∀ q : Fin (32 + radK C R Z F), q.val < 32 → y₂.regs q = y₁.regs q :=
    fun q hq => hframe₂ q fun k => bnk_ne _ k q hq
  obtain ⟨PCY, hPCY⟩ : ∃ p, y₂.regs zRes = p := ⟨_, rfl⟩
  obtain ⟨F1, hF1⟩ : ∃ p, y₂.regs zFr = p := ⟨_, rfl⟩
  have hCY₂' : PermListAt w y₂.mem PCY (radCY O S K) F1 := by rw [← hPCY, ← hF1]; exact hCY₂
  have hlo₂' : F₀ ≤ F1 := by rw [← hF1]; exact hlo₂
  have hhi₂' : F1 ≤ F₀ + Z.time D (radImages O S).length (radPsiK O S K).length := by
    rw [← hF1]; exact hhi₂
  have m₂ : ∀ a < F₀, y₂.mem a = y.mem a := fun a ha => by rw [hmem₂ a ha, em₁]
  have y₂pT : y₂.regs pT = PT := by rw [k₂ pT (by simp)]; subst hy₁; wram_simp [hPT]
  have y₂nn : y₂.regs nn = D := by rw [k₂ nn (by simp)]; subst hy₁; wram_simp [hnn]
  have y₂beta : y₂.regs beta = radix w := by rw [k₂ beta (by simp)]; subst hy₁; wram_simp [hbeta]
  have y₂half : y₂.regs half = w / 2 := by rw [k₂ half (by simp)]; subst hy₁; wram_simp [hhalf]
  have hT₂ : PermListAt w y₂.mem PT (radImages O S) F1 := (hT.mono_mem m₂).mono hlo₂'
  wram_exec [hPCY, hF1, y₂pT, y₂nn, y₂beta, y₂half]
  refine WP.name fun y₃ hy₃ => ?_
  have em₃ : y₃.mem = y₂.mem := by subst hy₃; rfl
  -- `C = C_X(C_X(Y))`
  obtain ⟨y₄, hy₄, hC₄, hlo₄, hhi₄, hmem₄, -, hframe₄⟩ :=
    Z.exec_rename (bnk_injective (C := C) (R := R) (Z := Z) (F := F) le_radK_Z) y₃ hw
      (n := D) (f := F1) (S := radImages O S) (H := radCY O S K)
      (by show y₃.regs zBeta = radix w; subst hy₃; wram_simp [y₂beta])
      (by show y₃.regs zHalf = w / 2; subst hy₃; wram_simp [y₂half])
      (by show y₃.regs zFr = F1; subst hy₃; wram_simp [hF1])
      (by show y₃.regs zNN = D; subst hy₃; wram_simp [y₂nn])
      (by show PermListAt w y₃.mem (y₃.regs zS) _ F1; rw [em₃]; subst hy₃; wram_simp
          exact hT₂)
      (by show PermListAt w y₃.mem (y₃.regs zH) _ F1; rw [em₃]; subst hy₃; wram_simp [hPCY]
          exact hCY₂')
      (hfit.of_le (by omega))
  refine WP.of_execWithin hy₄ ?_
  have k₄ : ∀ q : Fin (32 + radK C R Z F), q.val < 32 → y₄.regs q = y₃.regs q :=
    fun q hq => hframe₄ q fun k => bnk_ne _ k q hq
  obtain ⟨PC, hPC⟩ : ∃ p, y₄.regs zRes = p := ⟨_, rfl⟩
  obtain ⟨F2, hF2⟩ : ∃ p, y₄.regs zFr = p := ⟨_, rfl⟩
  have hC₄' : PermListAt w y₄.mem PC (radC O S K) F2 := by rw [← hPC, ← hF2]; exact hC₄
  have hlo₄' : F1 ≤ F2 := by rw [← hF2]; exact hlo₄
  have hhi₄' : F2 ≤ F1 + Z.time D (radImages O S).length (radCY O S K).length := by
    rw [← hF2]; exact hhi₄
  have y₄nn : y₄.regs nn = D := by rw [k₄ nn (by simp)]; subst hy₃; wram_simp [y₂nn]
  have y₄beta : y₄.regs beta = radix w := by
    rw [k₄ beta (by simp)]; subst hy₃; wram_simp [y₂beta]
  have y₄half : y₄.regs half = w / 2 := by rw [k₄ half (by simp)]; subst hy₃; wram_simp [y₂half]
  wram_exec [hPC, hF2, y₄nn, y₄beta, y₄half]
  refine WP.name fun y₅ hy₅ => ?_
  have em₅ : y₅.mem = y₄.mem := by subst hy₅; rfl
  -- `fs = sf D C`
  obtain ⟨y₆, hy₆, hF₆, hlo₆, hhi₆, hmem₆, -, hframe₆⟩ :=
    F.exec_rename (bnk_injective (C := C) (R := R) (Z := Z) (F := F) le_radK_F) y₅ hw
      (d := D) (f := F2) (S := radC O S K)
      (by show y₅.regs fBeta = radix w; subst hy₅; wram_simp [y₄beta])
      (by show y₅.regs fHalf = w / 2; subst hy₅; wram_simp [y₄half])
      (by show y₅.regs fFr = F2; subst hy₅; wram_simp [hF2])
      (by show y₅.regs fNN = D; subst hy₅; wram_simp [y₄nn])
      (by show PermListAt w y₅.mem (y₅.regs fS) _ F2; rw [em₅]; subst hy₅; wram_simp [hPC]
          exact hC₄')
      (hfit.of_le (by omega))
  refine WP.of_execWithin hy₆ ?_
  have k₆ : ∀ q : Fin (32 + radK C R Z F), q.val < 32 → y₆.regs q = y₅.regs q :=
    fun q hq => hframe₆ q fun k => bnk_ne _ k q hq
  obtain ⟨PF, hPF⟩ : ∃ p, y₆.regs fRes = p := ⟨_, rfl⟩
  obtain ⟨F3, hF3⟩ : ∃ p, y₆.regs fFr = p := ⟨_, rfl⟩
  have hF₆' : PermListListAt w y₆.mem PF (sf D (radC O S K)) F3 := by
    rw [← hPF, ← hF3]; exact hF₆
  have hlo₆' : F2 ≤ F3 := by rw [← hF3]; exact hlo₆
  have hhi₆' : F3 ≤ F2 + F.time D (radC O S K).length := by rw [← hF3]; exact hhi₆
  have y₆pC : y₆.regs pC = PC := by rw [k₆ pC (by simp)]; subst hy₅; wram_simp [hPC]
  have m₆ : ∀ a < F2, y₆.mem a = y₄.mem a := fun a ha => by rw [hmem₆ a ha, em₅]
  wram_exec [hPF, hF3]
  refine ⟨by wram_simp [y₆pC]; exact (hC₄'.mono_mem m₆).mono hlo₆', by wram_simp; exact hF₆',
    by wram_simp; omega, by wram_simp; omega, fun a ha => ?_, fun q hq e1 e2 e3 e4 => ?_⟩
  · wram_simp
    rw [m₆ a (by omega), hmem₄ a (by omega), em₃, m₂ a ha]
  · wram_simp
    rw [k₆ q hq]
    subst hy₅
    wram_simp
    rw [k₄ q hq]
    subst hy₃
    wram_simp
    rw [k₂ q hq]
    subst hy₁
    wram_simp

/-! ### The request and the record -/

/-- **The request and the record**: `π(C)`, `π(Y)` (`FactPermListW` twice) and `callRec`. -/
def factCode : Code .standard (32 + radK C R Z F) := ram[
  xL ← pC; xF ← pF; xN ← nn; xBeta ← beta; xHalf ← half; xFr ← frontier;
  ⟪(FactPermListW.program C).rename (bnk C R Z F le_radK_fact)⟫; pCp ← xRes; frontier ← xFr;
  xL ← pY; xF ← pF; xN ← nn; xBeta ← beta; xHalf ← half; xFr ← frontier;
  ⟪(FactPermListW.program C).rename (bnk C R Z F le_radK_fact)⟫; pYp ← xRes; frontier ← xFr;
  ⟪callRec⟫ ]

/-- The instruction bound of `factCode` (factors of length at most `l`, `|C| = c`, `|Y| = k`). -/
def factTime (D l c k : ℕ) : ℕ :=
  FactPermListW.time C D l c + FactPermListW.time C D l k + 60

/-- The cells allocated by `factCode`. -/
def factAlloc (D c k : ℕ) : ℕ := FactPermListW.alloc D c + FactPermListW.alloc D k + 9

set_option maxHeartbeats 16000000 in
/-- **The request and the record.** With `S`, `T = radImages O S`, `C = radC O S K`,
`Y = radPsiK O S K` and `fs = sf D C` below the frontier `F₀`, the program writes the outcome
`call (radReq O sf S K) ⟨S, T, C, π(C)⟩` (`GYieldAt`) at `res`. -/
theorem fact_exec {w : ℕ} (hw : 2 ≤ w) (y : Data (32 + radK C R Z F)) {D F₀ : ℕ}
    {S K : List (Equiv.Perm (Fin D))} (hbeta : y.regs beta = radix w)
    (hhalf : y.regs half = w / 2) (hfr : y.regs frontier = F₀) (hnn : y.regs nn = D)
    (hone : y.regs one = 1) (hzero : y.regs zero = 0)
    (hS : PermListAt w y.mem (y.regs pS) S F₀)
    (hT : PermListAt w y.mem (y.regs pT) (radImages O S) F₀)
    (hC : PermListAt w y.mem (y.regs pC) (radC O S K) F₀)
    (hY : PermListAt w y.mem (y.regs pY) (radPsiK O S K) F₀)
    (hF : PermListListAt w y.mem (y.regs pF) (sf D (radC O S K)) F₀)
    (hfit : Fits w (F₀ + factAlloc D (radC O S K).length (radPsiK O S K).length +
      FactFunW.scratch C D (factLen (sf D (radC O S K))))) :
    ∃ z, ExecWithin w (factCode C R Z F) y z
        (factTime C D (factLen (sf D (radC O S K))) (radC O S K).length
          (radPsiK O S K).length) ∧
      GYieldAt (radRep D) (radStateRep D) w z.mem (z.regs res)
        (.call (radReq O sf S K)
          ⟨S, radImages O S, radC O S K, (radC O S K).map (radPi O sf S K)⟩) (z.regs frontier) ∧
      F₀ ≤ z.regs frontier ∧
      z.regs frontier ≤ F₀ + factAlloc D (radC O S K).length (radPsiK O S K).length ∧
      (∀ a < F₀, z.mem a = y.mem a) ∧
      ∀ q : Fin (32 + radK C R Z F), q.val < 32 → q ≠ pCp → q ≠ pYp → q ≠ t → q ≠ p1 →
        q ≠ res → q ≠ frontier → z.regs q = y.regs q := by
  obtain ⟨PS, hPS⟩ : ∃ p, y.regs pS = p := ⟨_, rfl⟩
  obtain ⟨PT, hPT⟩ : ∃ p, y.regs pT = p := ⟨_, rfl⟩
  obtain ⟨PC, hPC⟩ : ∃ p, y.regs pC = p := ⟨_, rfl⟩
  obtain ⟨PY, hPY⟩ : ∃ p, y.regs pY = p := ⟨_, rfl⟩
  obtain ⟨PF, hPF⟩ : ∃ p, y.regs pF = p := ⟨_, rfl⟩
  rw [hPS] at hS
  rw [hPT] at hT
  rw [hPC] at hC
  rw [hPY] at hY
  rw [hPF] at hF
  have hal : factAlloc D (radC O S K).length (radPsiK O S K).length =
      FactPermListW.alloc D (radC O S K).length + FactPermListW.alloc D (radPsiK O S K).length +
        9 := rfl
  unfold factCode factTime
  wram_exec [hPC, hPF, hfr, hnn, hbeta, hhalf]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
  -- `π(C)`
  obtain ⟨y₂, hy₂, hres₂, hCp₂, hhi₂, hmem₂, hframe₂⟩ :=
    factListExec_rename C (bnk C R Z F le_radK_fact) (bnk_injective _) hw y₁ (n := D) (f := F₀)
      (l := factLen (sf D (radC O S K))) (L := radC O S K) (fs := sf D (radC O S K))
      (by show y₁.regs xFr = F₀; subst hy₁; wram_simp [hfr])
      (by show y₁.regs xN = D; subst hy₁; wram_simp [hnn])
      (by show y₁.regs xBeta = radix w; subst hy₁; wram_simp [hbeta])
      (by show y₁.regs xHalf = w / 2; subst hy₁; wram_simp [hhalf])
      (by show PermListAt w y₁.mem (y₁.regs xL) _ F₀; rw [em₁]; subst hy₁; wram_simp; exact hC)
      (by show PermListListAt w y₁.mem (y₁.regs xF) _ F₀; rw [em₁]; subst hy₁; wram_simp
          exact hF)
      (le_factLen _) (hfit.of_le (by omega))
  refine WP.of_execWithin hy₂ ?_
  have k₂ : ∀ q : Fin (32 + radK C R Z F), q.val < 32 → y₂.regs q = y₁.regs q :=
    fun q hq => hframe₂ q fun k => bnk_ne _ k q hq
  obtain ⟨F1, hF1⟩ : ∃ p, y₂.regs xFr = p := ⟨_, rfl⟩
  have hres₂' : y₂.regs xRes = F₀ := hres₂
  have hCp₂' : PermListAt w y₂.mem F₀ (radReq O sf S K).1 F1 := by rw [← hF1]; exact hCp₂
  have hhi₂' : F1 ≤ F₀ + FactPermListW.alloc D (radC O S K).length := by rw [← hF1]; exact hhi₂
  have hlo₂' : F₀ ≤ F1 := by have := hCp₂'.1; omega
  have m₂ : ∀ a < F₀, y₂.mem a = y.mem a := fun a ha => by rw [hmem₂ a ha, em₁]
  have y₂pY : y₂.regs pY = PY := by rw [k₂ pY (by simp)]; subst hy₁; wram_simp [hPY]
  have y₂pF : y₂.regs pF = PF := by rw [k₂ pF (by simp)]; subst hy₁; wram_simp [hPF]
  have y₂nn : y₂.regs nn = D := by rw [k₂ nn (by simp)]; subst hy₁; wram_simp [hnn]
  have y₂beta : y₂.regs beta = radix w := by rw [k₂ beta (by simp)]; subst hy₁; wram_simp [hbeta]
  have y₂half : y₂.regs half = w / 2 := by rw [k₂ half (by simp)]; subst hy₁; wram_simp [hhalf]
  wram_exec [hres₂', hF1, y₂pY, y₂pF, y₂nn, y₂beta, y₂half]
  refine WP.name fun y₃ hy₃ => ?_
  have em₃ : y₃.mem = y₂.mem := by subst hy₃; rfl
  -- `π(Y)`
  obtain ⟨y₄, hy₄, hres₄, hYp₄, hhi₄, hmem₄, hframe₄⟩ :=
    factListExec_rename C (bnk C R Z F le_radK_fact) (bnk_injective _) hw y₃ (n := D) (f := F1)
      (l := factLen (sf D (radC O S K))) (L := radPsiK O S K) (fs := sf D (radC O S K))
      (by show y₃.regs xFr = F1; subst hy₃; wram_simp [hF1])
      (by show y₃.regs xN = D; subst hy₃; wram_simp [y₂nn])
      (by show y₃.regs xBeta = radix w; subst hy₃; wram_simp [y₂beta])
      (by show y₃.regs xHalf = w / 2; subst hy₃; wram_simp [y₂half])
      (by show PermListAt w y₃.mem (y₃.regs xL) _ F1; rw [em₃]; subst hy₃; wram_simp [y₂pY]
          exact (hY.mono_mem m₂).mono hlo₂')
      (by show PermListListAt w y₃.mem (y₃.regs xF) _ F1; rw [em₃]; subst hy₃; wram_simp [y₂pF]
          exact pll_mono (hF.mono_mem m₂) hlo₂')
      (le_factLen _) (hfit.of_le (by omega))
  refine WP.of_execWithin hy₄ ?_
  have k₄ : ∀ q : Fin (32 + radK C R Z F), q.val < 32 → y₄.regs q = y₃.regs q :=
    fun q hq => hframe₄ q fun k => bnk_ne _ k q hq
  obtain ⟨F2, hF2⟩ : ∃ p, y₄.regs xFr = p := ⟨_, rfl⟩
  have hres₄' : y₄.regs xRes = F1 := hres₄
  have hYp₄' : PermListAt w y₄.mem F1 (radReq O sf S K).2 F2 := by rw [← hF2]; exact hYp₄
  have hhi₄' : F2 ≤ F1 + FactPermListW.alloc D (radPsiK O S K).length := by
    rw [← hF2]; exact hhi₄
  have hlo₄' : F1 ≤ F2 := by have := hYp₄'.1; omega
  have m₄ : ∀ a < F1, y₄.mem a = y₂.mem a := fun a ha => by rw [hmem₄ a ha, em₃]
  have y₄one : y₄.regs one = 1 := by
    rw [k₄ one (by simp)]; subst hy₃; wram_simp; rw [k₂ one (by simp)]; subst hy₁
    wram_simp [hone]
  have y₄zero : y₄.regs zero = 0 := by
    rw [k₄ zero (by simp)]; subst hy₃; wram_simp; rw [k₂ zero (by simp)]; subst hy₁
    wram_simp [hzero]
  wram_exec [hres₄', hF2]
  refine WP.name fun y₅ hy₅ => ?_
  have em₅ : y₅.mem = y₄.mem := by subst hy₅; rfl
  have back : ∀ q : Fin (32 + radK C R Z F), q.val < 32 → q ≠ pCp → q ≠ pYp → q ≠ frontier →
      y₅.regs q = y.regs q := by
    intro q hq e1 e2 e3
    subst hy₅
    wram_simp
    rw [k₄ q hq]
    subst hy₃
    wram_simp
    rw [k₂ q hq]
    subst hy₁
    wram_simp
  obtain ⟨y₆, hy₆, hres₆, hfr₆, c0, c1, c2, c3, c4, c5, c6, c7, c8, hmem₆, hk₆⟩ :=
    callRec_exec (w := w) y₅ (F₀ := F2) (by subst hy₅; wram_simp [hF2])
      (by subst hy₅; wram_simp [y₄one]) (by subst hy₅; wram_simp [y₄zero])
      (hfit.of_le (by omega))
  refine WP.of_execWithin hy₆ ?_
  have y₅pCp : y₅.regs pCp = F₀ := by
    subst hy₅; wram_simp; rw [k₄ pCp (by simp)]; subst hy₃; wram_simp
  have y₅pYp : y₅.regs pYp = F1 := by subst hy₅; wram_simp
  have m₆ : ∀ a < F1, y₆.mem a = y₂.mem a := fun a ha => by
    rw [hmem₆ a (by omega), em₅, m₄ a ha]
  have m₆' : ∀ a < F2, y₆.mem a = y₄.mem a := fun a ha => by rw [hmem₆ a ha, em₅]
  have hfin : F2 + 9 ≤ F₀ + factAlloc D (radC O S K).length (radPsiK O S K).length := by omega
  refine ⟨by omega, ⟨by rw [hres₆, hfr₆]; omega, by rw [hres₆]; exact c6, ?_, ?_⟩,
    by rw [hfr₆]; omega, by rw [hfr₆]; exact hfin, fun a ha => ?_, fun q hq e1 e2 e3 e4 e5 e6 => ?_⟩
  · rw [hres₆, c7, hfr₆]
    refine ⟨by omega, ?_, ?_⟩
    · rw [c0, y₅pCp]
      exact (hCp₂'.mono_mem m₆).mono (by omega)
    · rw [c1, y₅pYp]
      exact (hYp₄'.mono_mem m₆').mono (by omega)
  · rw [hres₆, c8, hfr₆]
    refine ⟨by omega, ?_, ?_, ?_, ?_⟩
    · rw [c2, back pS (by simp) (by simp) (by simp) (by simp), hPS]
      exact ((hS.mono_mem fun a ha => by rw [m₆ a (by omega), m₂ a ha]).mono (by omega))
    · rw [c3, back pT (by simp) (by simp) (by simp) (by simp), hPT]
      exact ((hT.mono_mem fun a ha => by rw [m₆ a (by omega), m₂ a ha]).mono (by omega))
    · rw [c4, back pC (by simp) (by simp) (by simp) (by simp), hPC]
      exact ((hC.mono_mem fun a ha => by rw [m₆ a (by omega), m₂ a ha]).mono (by omega))
    · rw [c5, y₅pCp]
      exact (hCp₂'.mono_mem m₆).mono (by omega)
  · rw [m₆ a (by omega), m₂ a ha]
  · rw [hk₆ q e3 e4 e5 e6]
    exact back q hq e1 e2 e6

end Main

end RadW

end ShortestVectorLIP.WordRAM.KL90W
