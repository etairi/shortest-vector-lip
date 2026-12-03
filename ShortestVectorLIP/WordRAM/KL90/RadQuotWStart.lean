import ShortestVectorLIP.WordRAM.KL90.RadQuotWResume

/-!
# [KL90] stage W9 on the word RAM: the start transition of RadQ, first part

The first transition `radStart O sf (S, K)` of the coroutine `radCo O sf`
(`Algorithm/KL90/RadQuot.lean`) on the register file of `RadQuotWResume.lean`. This file proves the
common prefix and the trivial branch; the main branch and the whole transition are in
`RadQuotWStart2.lean`. No result of the paper is proved here.

## The prefix `RadW.prefixCode` (`RadW.prefix_exec`)

`D ← *env`; `S, K` from the request record `[→S, →K]` at `pa`; the radical chain code `R` on `S`
gives `T = radImages O S`; `SLPMapListW` gives `Y = K.map (slpMap O S T) = radPsiK O S K`; `TrivBW`
puts `trivB Y` in `fl`.

## The trivial branch `RadW.trivCode` (`RadW.triv_exec`)

`KernelGensW` on `(S, T)` and the record `[1, →kernelGens O S T]` (`radStart` is `done`).

## Bank registers

Registers of the called programs in the bank at `32`: literal names for the toolkit programs
(`SLPMapListW`, `TrivBW`, `KernelGensW`, `FactPermListW`), and `bnk … R.pS`-style names for the
roles of the codes `R`, `Z`, `F`, which are opaque: their pairwise distinctness comes from the
`roles_nodup` fields (`rRoles_bank_ne`, `zRoles_bank_ne`, `fRoles_bank_ne`).
-/

namespace ShortestVectorLIP.WordRAM.KL90W

open Cslib.WordRAM Cslib.WordRAM.Multiword
open ShortestVectorLIP.WordRAM
open Algorithm Algorithm.KL90

namespace RadW

variable {O : MembershipOracle} {sf : SocleFactorsFn}

/-! ### Renamed contracts of toolkit programs -/

/-- `KernelGensW.exec` on renamed registers. -/
theorem kerExec_rename (C : MembershipCode O) {r w : ℕ} (gr : Fin (16 + KernelGensW.bk C) → Fin r)
    (hgr : gr.Injective) (hw : 2 ≤ w) (x : Data r) {n m f : ℕ}
    {S : List (Equiv.Perm (Fin n))} {T : List (Equiv.Perm (Fin m))}
    (hf : x.regs (gr KernelGensW.frontier) = f) (hnn : x.regs (gr KernelGensW.nn) = n)
    (hmm : x.regs (gr KernelGensW.mm) = m) (hbeta : x.regs (gr KernelGensW.beta) = radix w)
    (hhalf : x.regs (gr KernelGensW.half) = w / 2)
    (hS : PermListAt w x.mem (x.regs (gr KernelGensW.pS)) S f)
    (hT : PermListAt w x.mem (x.regs (gr KernelGensW.pT)) T f)
    (hfit : Fits w (f + KernelGensW.alloc C n m (min S.length T.length))) :
    ∃ y, ExecWithin w ((KernelGensW.program C).rename gr) x y
        (KernelGensW.time C n m (min S.length T.length)) ∧
      PermListAt w y.mem (y.regs (gr KernelGensW.res)) (kernelGens O S T)
        (y.regs (gr KernelGensW.frontier)) ∧ f ≤ y.regs (gr KernelGensW.res) ∧
      y.regs (gr KernelGensW.frontier) ≤ f + KernelGensW.alloc C n m (min S.length T.length) ∧
      (∀ a < f, y.mem a = x.mem a) ∧ ∀ j, (∀ k, gr k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, -, -, -, -, -, -⟩, hframe⟩ :=
    ExecWithin.rename_post hgr
      (KernelGensW.exec C hw (x.comap gr) hf hnn hmm hbeta hhalf hS hT hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, hframe⟩

/-- `FactPermListW.exec` on renamed registers. -/
theorem factListExec_rename (C : MembershipCode O) {r w : ℕ}
    (gr : Fin (C.r + 16 + 16 + 48 + 32) → Fin r) (hgr : gr.Injective) (hw : 2 ≤ w) (x : Data r)
    {n f l : ℕ} {L : List (Equiv.Perm (Fin n))} {fs : List (List (Equiv.Perm (Fin n)))}
    (hf : x.regs (gr (FactPermListW.frontier (C := C))) = f)
    (hnn : x.regs (gr (FactPermListW.nn (C := C))) = n)
    (hbeta : x.regs (gr (FactPermListW.beta (C := C))) = radix w)
    (hhalf : x.regs (gr (FactPermListW.half (C := C))) = w / 2)
    (hL : PermListAt w x.mem (x.regs (gr (FactPermListW.pL (C := C)))) L f)
    (hF : PermListListAt w x.mem (x.regs (gr (FactPermListW.pF (C := C)))) fs f)
    (hl : ∀ k (hk : k < fs.length), fs[k].length ≤ l)
    (hfit : Fits w (f + FactPermListW.alloc n L.length + FactFunW.scratch C n l)) :
    ∃ y, ExecWithin w ((FactPermListW.program C).rename gr) x y
        (FactPermListW.time C n l L.length) ∧
      y.regs (gr (FactPermListW.res (C := C))) = f ∧
      PermListAt w y.mem f (L.map (factPerm O n fs)) (y.regs (gr (FactPermListW.frontier (C := C)))) ∧
      y.regs (gr (FactPermListW.frontier (C := C))) ≤ f + FactPermListW.alloc n L.length ∧
      (∀ a < f, y.mem a = x.mem a) ∧ ∀ j, (∀ k, gr k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, -, h₄, h₅, -, -, -, -, -⟩, hframe⟩ :=
    ExecWithin.rename_post hgr
      (FactPermListW.exec C hw (x.comap gr) hf hnn hbeta hhalf hL hF hl hfit)
  exact ⟨y, hy, h₁, h₂, h₄, h₅, hframe⟩

/-! ### Bank registers -/

section BankRegs

variable {C : MembershipCode O} {R : RadImagesCodeW O} {Z : CentralizerCodeW O}
  {F : SocleFactorsCodeW O sf}

theorem le_radK_tb : 16 ≤ radK C R Z F :=
  le_trans (by omega) (le_radK_prune (C := C) (R := R) (Z := Z) (F := F))

theorem lt_radK_slp (k : ℕ) (hk : k < 16) : 32 + k < 32 + radK C R Z F := by
  have := le_radK_slp (C := C) (R := R) (Z := Z) (F := F); omega

theorem lt_radK_ker (k : ℕ) (hk : k < 16) : 32 + k < 32 + radK C R Z F := by
  have := le_radK_ker (C := C) (R := R) (Z := Z) (F := F); omega

theorem lt_radK_fact (k : ℕ) (hk : k < 112) : 32 + C.r + k < 32 + radK C R Z F := by
  have := le_radK_fact (C := C) (R := R) (Z := Z) (F := F); omega

/-- `R.pS`. -/
abbrev rS : Fin (32 + radK C R Z F) := bnk C R Z F le_radK_R R.pS
/-- `R.nn`. -/
abbrev rNN : Fin (32 + radK C R Z F) := bnk C R Z F le_radK_R R.nn
/-- `R.beta`. -/
abbrev rBeta : Fin (32 + radK C R Z F) := bnk C R Z F le_radK_R R.beta
/-- `R.half`. -/
abbrev rHalf : Fin (32 + radK C R Z F) := bnk C R Z F le_radK_R R.half
/-- `R.frontier`. -/
abbrev rFr : Fin (32 + radK C R Z F) := bnk C R Z F le_radK_R R.frontier
/-- `R.res`. -/
abbrev rRes : Fin (32 + radK C R Z F) := bnk C R Z F le_radK_R R.res

/-- `Z.pS`. -/
abbrev zS : Fin (32 + radK C R Z F) := bnk C R Z F le_radK_Z Z.pS
/-- `Z.pH`. -/
abbrev zH : Fin (32 + radK C R Z F) := bnk C R Z F le_radK_Z Z.pH
/-- `Z.nn`. -/
abbrev zNN : Fin (32 + radK C R Z F) := bnk C R Z F le_radK_Z Z.nn
/-- `Z.beta`. -/
abbrev zBeta : Fin (32 + radK C R Z F) := bnk C R Z F le_radK_Z Z.beta
/-- `Z.half`. -/
abbrev zHalf : Fin (32 + radK C R Z F) := bnk C R Z F le_radK_Z Z.half
/-- `Z.frontier`. -/
abbrev zFr : Fin (32 + radK C R Z F) := bnk C R Z F le_radK_Z Z.frontier
/-- `Z.res`. -/
abbrev zRes : Fin (32 + radK C R Z F) := bnk C R Z F le_radK_Z Z.res

/-- `F.pS`. -/
abbrev fS : Fin (32 + radK C R Z F) := bnk C R Z F le_radK_F F.pS
/-- `F.nn`. -/
abbrev fNN : Fin (32 + radK C R Z F) := bnk C R Z F le_radK_F F.nn
/-- `F.beta`. -/
abbrev fBeta : Fin (32 + radK C R Z F) := bnk C R Z F le_radK_F F.beta
/-- `F.half`. -/
abbrev fHalf : Fin (32 + radK C R Z F) := bnk C R Z F le_radK_F F.half
/-- `F.frontier`. -/
abbrev fFr : Fin (32 + radK C R Z F) := bnk C R Z F le_radK_F F.frontier
/-- `F.res`. -/
abbrev fRes : Fin (32 + radK C R Z F) := bnk C R Z F le_radK_F F.res

/-- `SLPMapListW.pS`. -/
abbrev sS : Fin (32 + radK C R Z F) := ⟨32 + 0, lt_radK_slp 0 (by omega)⟩
/-- `SLPMapListW.pT`. -/
abbrev sT : Fin (32 + radK C R Z F) := ⟨32 + 1, lt_radK_slp 1 (by omega)⟩
/-- `SLPMapListW.pU`. -/
abbrev sU : Fin (32 + radK C R Z F) := ⟨32 + 2, lt_radK_slp 2 (by omega)⟩
/-- `SLPMapListW.mm`. -/
abbrev sMM : Fin (32 + radK C R Z F) := ⟨32 + 3, lt_radK_slp 3 (by omega)⟩
/-- `SLPMapListW.beta`. -/
abbrev sBeta : Fin (32 + radK C R Z F) := ⟨32 + 4, lt_radK_slp 4 (by omega)⟩
/-- `SLPMapListW.half`. -/
abbrev sHalf : Fin (32 + radK C R Z F) := ⟨32 + 5, lt_radK_slp 5 (by omega)⟩
/-- `SLPMapListW.frontier`. -/
abbrev sFr : Fin (32 + radK C R Z F) := ⟨32 + 6, lt_radK_slp 6 (by omega)⟩
/-- `SLPMapListW.res`. -/
abbrev sRes : Fin (32 + radK C R Z F) := ⟨32 + 7, lt_radK_slp 7 (by omega)⟩

/-- `TrivBW.pL`. -/
abbrev bL : Fin (32 + radK C R Z F) := ⟨32 + 0, lt_radK_slp 0 (by omega)⟩
/-- `TrivBW.nn`. -/
abbrev bN : Fin (32 + radK C R Z F) := ⟨32 + 1, lt_radK_slp 1 (by omega)⟩
/-- `TrivBW.flag`. -/
abbrev bFl : Fin (32 + radK C R Z F) := ⟨32 + 2, lt_radK_slp 2 (by omega)⟩

/-- `KernelGensW.pS`. -/
abbrev kS : Fin (32 + radK C R Z F) := ⟨32 + 0, lt_radK_ker 0 (by omega)⟩
/-- `KernelGensW.pT`. -/
abbrev kT : Fin (32 + radK C R Z F) := ⟨32 + 1, lt_radK_ker 1 (by omega)⟩
/-- `KernelGensW.nn`. -/
abbrev kN : Fin (32 + radK C R Z F) := ⟨32 + 2, lt_radK_ker 2 (by omega)⟩
/-- `KernelGensW.mm`. -/
abbrev kM : Fin (32 + radK C R Z F) := ⟨32 + 3, lt_radK_ker 3 (by omega)⟩
/-- `KernelGensW.beta`. -/
abbrev kBeta : Fin (32 + radK C R Z F) := ⟨32 + 4, lt_radK_ker 4 (by omega)⟩
/-- `KernelGensW.half`. -/
abbrev kHalf : Fin (32 + radK C R Z F) := ⟨32 + 5, lt_radK_ker 5 (by omega)⟩
/-- `KernelGensW.frontier`. -/
abbrev kFr : Fin (32 + radK C R Z F) := ⟨32 + 6, lt_radK_ker 6 (by omega)⟩
/-- `KernelGensW.res`. -/
abbrev kRes : Fin (32 + radK C R Z F) := ⟨32 + 7, lt_radK_ker 7 (by omega)⟩

/-- `FactPermListW.pL`. -/
abbrev xL : Fin (32 + radK C R Z F) := ⟨32 + C.r + 80, lt_radK_fact 80 (by omega)⟩
/-- `FactPermListW.pF`. -/
abbrev xF : Fin (32 + radK C R Z F) := ⟨32 + C.r + 81, lt_radK_fact 81 (by omega)⟩
/-- `FactPermListW.nn`. -/
abbrev xN : Fin (32 + radK C R Z F) := ⟨32 + C.r + 82, lt_radK_fact 82 (by omega)⟩
/-- `FactPermListW.beta`. -/
abbrev xBeta : Fin (32 + radK C R Z F) := ⟨32 + C.r + 83, lt_radK_fact 83 (by omega)⟩
/-- `FactPermListW.half`. -/
abbrev xHalf : Fin (32 + radK C R Z F) := ⟨32 + C.r + 84, lt_radK_fact 84 (by omega)⟩
/-- `FactPermListW.frontier`. -/
abbrev xFr : Fin (32 + radK C R Z F) := ⟨32 + C.r + 85, lt_radK_fact 85 (by omega)⟩
/-- `FactPermListW.res`. -/
abbrev xRes : Fin (32 + radK C R Z F) := ⟨32 + C.r + 86, lt_radK_fact 86 (by omega)⟩

/-- The roles of `R` in the bank are distinct. -/
theorem rRoles_bank_ne :
    rS (C := C) (R := R) (Z := Z) (F := F) ≠ rNN ∧ rS (C := C) (R := R) (Z := Z) (F := F) ≠ rBeta ∧
    rS (C := C) (R := R) (Z := Z) (F := F) ≠ rHalf ∧ rS (C := C) (R := R) (Z := Z) (F := F) ≠ rFr ∧
    rNN (C := C) (R := R) (Z := Z) (F := F) ≠ rBeta ∧
    rNN (C := C) (R := R) (Z := Z) (F := F) ≠ rHalf ∧
    rNN (C := C) (R := R) (Z := Z) (F := F) ≠ rFr ∧
    rBeta (C := C) (R := R) (Z := Z) (F := F) ≠ rHalf ∧
    rBeta (C := C) (R := R) (Z := Z) (F := F) ≠ rFr ∧
    rHalf (C := C) (R := R) (Z := Z) (F := F) ≠ rFr := by
  have h := R.roles_nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at h
  have hi := bnk_injective (C := C) (R := R) (Z := Z) (F := F) le_radK_R
  exact ⟨fun e => h.1.1 (hi e), fun e => h.1.2.1 (hi e), fun e => h.1.2.2.1 (hi e),
    fun e => h.1.2.2.2.1 (hi e), fun e => h.2.1.1 (hi e), fun e => h.2.1.2.1 (hi e),
    fun e => h.2.1.2.2.1 (hi e), fun e => h.2.2.1.1 (hi e), fun e => h.2.2.1.2.1 (hi e),
    fun e => h.2.2.2.1.1 (hi e)⟩

/-- The roles of `Z` in the bank are distinct. -/
theorem zRoles_bank_ne :
    zS (C := C) (R := R) (Z := Z) (F := F) ≠ zH ∧ zS (C := C) (R := R) (Z := Z) (F := F) ≠ zNN ∧
    zS (C := C) (R := R) (Z := Z) (F := F) ≠ zBeta ∧
    zS (C := C) (R := R) (Z := Z) (F := F) ≠ zHalf ∧ zS (C := C) (R := R) (Z := Z) (F := F) ≠ zFr ∧
    zH (C := C) (R := R) (Z := Z) (F := F) ≠ zNN ∧ zH (C := C) (R := R) (Z := Z) (F := F) ≠ zBeta ∧
    zH (C := C) (R := R) (Z := Z) (F := F) ≠ zHalf ∧ zH (C := C) (R := R) (Z := Z) (F := F) ≠ zFr ∧
    zNN (C := C) (R := R) (Z := Z) (F := F) ≠ zBeta ∧
    zNN (C := C) (R := R) (Z := Z) (F := F) ≠ zHalf ∧
    zNN (C := C) (R := R) (Z := Z) (F := F) ≠ zFr ∧
    zBeta (C := C) (R := R) (Z := Z) (F := F) ≠ zHalf ∧
    zBeta (C := C) (R := R) (Z := Z) (F := F) ≠ zFr ∧
    zHalf (C := C) (R := R) (Z := Z) (F := F) ≠ zFr := by
  have h := Z.roles_nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at h
  have hi := bnk_injective (C := C) (R := R) (Z := Z) (F := F) le_radK_Z
  exact ⟨fun e => h.1.1 (hi e), fun e => h.1.2.1 (hi e), fun e => h.1.2.2.1 (hi e),
    fun e => h.1.2.2.2.1 (hi e), fun e => h.1.2.2.2.2.1 (hi e),
    fun e => h.2.1.1 (hi e), fun e => h.2.1.2.1 (hi e), fun e => h.2.1.2.2.1 (hi e),
    fun e => h.2.1.2.2.2.1 (hi e),
    fun e => h.2.2.1.1 (hi e), fun e => h.2.2.1.2.1 (hi e), fun e => h.2.2.1.2.2.1 (hi e),
    fun e => h.2.2.2.1.1 (hi e), fun e => h.2.2.2.1.2.1 (hi e),
    fun e => h.2.2.2.2.1.1 (hi e)⟩

/-- The roles of `F` in the bank are distinct. -/
theorem fRoles_bank_ne :
    fS (C := C) (R := R) (Z := Z) (F := F) ≠ fNN ∧ fS (C := C) (R := R) (Z := Z) (F := F) ≠ fBeta ∧
    fS (C := C) (R := R) (Z := Z) (F := F) ≠ fHalf ∧ fS (C := C) (R := R) (Z := Z) (F := F) ≠ fFr ∧
    fNN (C := C) (R := R) (Z := Z) (F := F) ≠ fBeta ∧
    fNN (C := C) (R := R) (Z := Z) (F := F) ≠ fHalf ∧
    fNN (C := C) (R := R) (Z := Z) (F := F) ≠ fFr ∧
    fBeta (C := C) (R := R) (Z := Z) (F := F) ≠ fHalf ∧
    fBeta (C := C) (R := R) (Z := Z) (F := F) ≠ fFr ∧
    fHalf (C := C) (R := R) (Z := Z) (F := F) ≠ fFr := by
  have h := F.roles_nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at h
  have hi := bnk_injective (C := C) (R := R) (Z := Z) (F := F) le_radK_F
  exact ⟨fun e => h.1.1 (hi e), fun e => h.1.2.1 (hi e), fun e => h.1.2.2.1 (hi e),
    fun e => h.1.2.2.2.1 (hi e), fun e => h.2.1.1 (hi e), fun e => h.2.1.2.1 (hi e),
    fun e => h.2.1.2.2.1 (hi e), fun e => h.2.2.1.1 (hi e), fun e => h.2.2.1.2.1 (hi e),
    fun e => h.2.2.2.1.1 (hi e)⟩

end BankRegs

/-! ### The prefix -/

section Prefix

variable (C : MembershipCode O) (R : RadImagesCodeW O) (Z : CentralizerCodeW O)
  (F : SocleFactorsCodeW O sf)

/-- **The prefix of the start transition**: `D`, `S`, `K`; `T = radImages O S` (`R`);
`Y = radPsiK O S K` (`SLPMapListW`); `fl = trivB Y` (`TrivBW`). -/
def prefixCode : Code .standard (32 + radK C R Z F) := ram[
  one ← #1; zero ← #0; nn ← *env; pS ← *pa; t ← pa + one; pK ← *t;
  rS ← pS; rNN ← nn; rBeta ← beta; rHalf ← half; rFr ← frontier;
  ⟪R.code.rename (bnk C R Z F le_radK_R)⟫; pT ← rRes; frontier ← rFr;
  sS ← pS; sT ← pT; sU ← pK; sMM ← nn; sBeta ← beta; sHalf ← half; sFr ← frontier;
  ⟪(SLPMapListW.program C).rename (bnk C R Z F le_radK_slp)⟫; pY ← sRes; frontier ← sFr;
  bL ← pY; bN ← nn; ⟪TrivBW.program.rename (bnk C R Z F le_radK_tb)⟫; fl ← bFl ]

/-- The instruction bound of the prefix (degree `D`, `|S| = s`, `|K| = k`). -/
def preTime (D s k : ℕ) : ℕ :=
  R.time D s + SLPMapListW.time C D D s k + TrivBW.time D k + 30

/-- The cells allocated by the prefix. -/
def preAlloc (D s k : ℕ) : ℕ := R.time D s + SLPMapListW.alloc C D D s k

set_option maxHeartbeats 16000000 in
/-- **The prefix.** From the request `(S, K)` at `pa` and the environment cell `D` at `env`, the
prefix leaves `trivB (radPsiK O S K)` in `fl` and pointers to `S`, `K`, `T = radImages O S` and
`Y = radPsiK O S K` in `pS`, `pK`, `pT`, `pY`. -/
theorem prefix_exec {w : ℕ} (hw : 2 ≤ w) (x : Data (32 + radK C R Z F)) {D f : ℕ}
    {S K : List (Equiv.Perm (Fin D))} (hbeta : x.regs beta = radix w)
    (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (henv : (solEnvRep D).At w x.mem (x.regs env) () f)
    (hreq : (radReqRep D).At w x.mem (x.regs pa) (S, K) f)
    (hfit : Fits w (f + preAlloc C R D S.length K.length + TrivBW.time D K.length)) :
    ∃ y, ExecWithin w (prefixCode C R Z F) x y (preTime C R D S.length K.length) ∧
      y.regs fl = (if trivB (radPsiK O S K) = true then 1 else 0) ∧ y.regs one = 1 ∧
      y.regs zero = 0 ∧ y.regs nn = D ∧ y.regs env = x.regs env ∧ y.regs beta = radix w ∧
      y.regs half = w / 2 ∧ f ≤ y.regs frontier ∧
      y.regs frontier ≤ f + preAlloc C R D S.length K.length ∧ (∀ a < f, y.mem a = x.mem a) ∧
      PermListAt w y.mem (y.regs pS) S (y.regs frontier) ∧
      PermListAt w y.mem (y.regs pK) K (y.regs frontier) ∧
      PermListAt w y.mem (y.regs pT) (radImages O S) (y.regs frontier) ∧
      PermListAt w y.mem (y.regs pY) (radPsiK O S K) (y.regs frontier) := by
  obtain ⟨PA, hPA⟩ : ∃ p, x.regs pa = p := ⟨_, rfl⟩
  obtain ⟨PE, hPE⟩ : ∃ p, x.regs env = p := ⟨_, rfl⟩
  rw [hPA] at hreq
  rw [hPE] at henv
  obtain ⟨hq0, hS, hK⟩ := hreq
  obtain ⟨he0, he1⟩ := henv
  have hSf := hS.1
  have hKf := hK.1
  have hpre : preAlloc C R D S.length K.length =
      R.time D S.length + SLPMapListW.alloc C D D S.length K.length := rfl
  have hTB : K.length * D ≤ TrivBW.time D K.length := by unfold TrivBW.time; omega
  have fa1 : Fits w (PA + 1) := hfit.of_le (by omega)
  have f0 : Fits w 1 := hfit.of_le (by unfold TrivBW.time at hTB ⊢; omega)
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10⟩ :=
    rRoles_bank_ne (C := C) (R := R) (Z := Z) (F := F)
  unfold prefixCode preTime
  wram_exec [hPA, hPE, he1, hbeta, hhalf, hf]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = x.mem := by subst hy₁; rfl
  -- the radical chain `T = radImages O S`
  obtain ⟨y₂, hy₂, hT₂, hlo₂, hhi₂, hmem₂, -, hframe₂⟩ :=
    R.exec_rename (bnk_injective (C := C) (R := R) (Z := Z) (F := F) le_radK_R) y₁ hw
      (n := D) (f := f) (S := S)
      (by show y₁.regs rBeta = radix w; subst hy₁; wram_simp [hbeta])
      (by show y₁.regs rHalf = w / 2; subst hy₁; wram_simp [hhalf])
      (by show y₁.regs rFr = f; subst hy₁; wram_simp [hf])
      (by show y₁.regs rNN = D; subst hy₁; wram_simp [he1])
      (by show PermListAt w y₁.mem (y₁.regs rS) S f; rw [em₁]; subst hy₁; wram_simp [hPA]
          exact hS)
      (hfit.of_le (by omega))
  refine WP.of_execWithin hy₂ ?_
  have k₂ : ∀ q : Fin (32 + radK C R Z F), q.val < 32 → y₂.regs q = y₁.regs q :=
    fun q hq => hframe₂ q fun k => bnk_ne _ k q hq
  obtain ⟨PT, hPT⟩ : ∃ p, y₂.regs rRes = p := ⟨_, rfl⟩
  obtain ⟨F1, hF1⟩ : ∃ p, y₂.regs rFr = p := ⟨_, rfl⟩
  have hT₂' : PermListAt w y₂.mem PT (radImages O S) F1 := by rw [← hPT, ← hF1]; exact hT₂
  have hlo₂' : f ≤ F1 := by rw [← hF1]; exact hlo₂
  have hhi₂' : F1 ≤ f + R.time D S.length := by rw [← hF1]; exact hhi₂
  have m₂ : ∀ a < f, y₂.mem a = x.mem a := fun a ha => by rw [hmem₂ a ha, em₁]
  have y₂pS : y₂.regs pS = x.mem PA := by rw [k₂ pS (by simp)]; subst hy₁; wram_simp [hPA]
  have y₂pK : y₂.regs pK = x.mem (PA + 1) := by
    rw [k₂ pK (by simp)]; subst hy₁; wram_simp [hPA]
  have y₂nn : y₂.regs nn = D := by rw [k₂ nn (by simp)]; subst hy₁; wram_simp [he1]
  have y₂beta : y₂.regs beta = radix w := by rw [k₂ beta (by simp)]; subst hy₁; wram_simp [hbeta]
  have y₂half : y₂.regs half = w / 2 := by rw [k₂ half (by simp)]; subst hy₁; wram_simp [hhalf]
  have y₂one : y₂.regs one = 1 := by rw [k₂ one (by simp)]; subst hy₁; wram_simp
  have y₂zero : y₂.regs zero = 0 := by rw [k₂ zero (by simp)]; subst hy₁; wram_simp
  have y₂env : y₂.regs env = PE := by rw [k₂ env (by simp)]; subst hy₁; wram_simp [hPE]
  have hS₂ : PermListAt w y₂.mem (x.mem PA) S F1 := (hS.mono_mem m₂).mono hlo₂'
  have hK₂ : PermListAt w y₂.mem (x.mem (PA + 1)) K F1 := (hK.mono_mem m₂).mono hlo₂'
  wram_exec [hPT, hF1, y₂pS, y₂pK, y₂nn, y₂beta, y₂half]
  refine WP.name fun y₃ hy₃ => ?_
  have em₃ : y₃.mem = y₂.mem := by subst hy₃; rfl
  -- `Y = radPsiK O S K`
  obtain ⟨y₄, hy₄, hres₄, hY₄, hhi₄, hmem₄, -, -, -, -, -, -, hframe₄⟩ :=
    SLPMapListW.exec_rename C (bnk C R Z F le_radK_slp) (bnk_injective _) hw y₃ (a := D) (b := D)
      (f := F1) (S := S) (T := radImages O S) (U := K)
      (by show y₃.regs sFr = F1; subst hy₃; wram_simp [hF1])
      (by show y₃.regs sMM = D; subst hy₃; wram_simp [y₂nn])
      (by show y₃.regs sBeta = radix w; subst hy₃; wram_simp [y₂beta])
      (by show y₃.regs sHalf = w / 2; subst hy₃; wram_simp [y₂half])
      (by show PermListAt w y₃.mem (y₃.regs sS) S F1; rw [em₃]; subst hy₃; wram_simp [y₂pS]
          exact hS₂)
      (by show PermListAt w y₃.mem (y₃.regs sT) _ F1; rw [em₃]; subst hy₃; wram_simp [hPT]
          exact hT₂')
      (by show PermListAt w y₃.mem (y₃.regs sU) K F1; rw [em₃]; subst hy₃; wram_simp [y₂pK]
          exact hK₂)
      (hfit.of_le (by omega))
  refine WP.of_execWithin hy₄ ?_
  have k₄ : ∀ q : Fin (32 + radK C R Z F), q.val < 32 → y₄.regs q = y₃.regs q :=
    fun q hq => hframe₄ q fun k => bnk_ne _ k q hq
  obtain ⟨F2, hF2⟩ : ∃ p, y₄.regs sFr = p := ⟨_, rfl⟩
  have hres₄' : y₄.regs sRes = F1 := hres₄
  have hY₄' : PermListAt w y₄.mem F1 (radPsiK O S K) F2 := by rw [← hF2]; exact hY₄
  have hhi₄' : F2 ≤ F1 + SLPMapListW.alloc C D D S.length K.length := by rw [← hF2]; exact hhi₄
  have hlo₄' : F1 ≤ F2 := by have := hY₄'.1; omega
  have m₄ : ∀ a < F1, y₄.mem a = y₂.mem a := fun a ha => by rw [hmem₄ a ha, em₃]
  have y₄nn : y₄.regs nn = D := by rw [k₄ nn (by simp)]; subst hy₃; wram_simp [y₂nn]
  wram_exec [hres₄', hF2, y₄nn]
  refine WP.name fun y₅ hy₅ => ?_
  have em₅ : y₅.mem = y₄.mem := by subst hy₅; rfl
  -- `fl = trivB Y`
  obtain ⟨y₆, hy₆, hfl₆, hmem₆, -, -, hframe₆⟩ :=
    TrivBW.exec_rename (bnk C R Z F le_radK_tb) (bnk_injective _) y₅ (N := D) (f := F2)
      (L := radPsiK O S K)
      (by show PermListAt w y₅.mem (y₅.regs bL) _ F2; rw [em₅]; subst hy₅; wram_simp
          exact hY₄')
      (by show y₅.regs bN = D; subst hy₅; wram_simp [y₄nn])
      (hfit.of_le (by rw [length_radPsiK]; omega))
  refine WP.of_execWithin hy₆ ?_
  have k₆ : ∀ q : Fin (32 + radK C R Z F), q.val < 32 → y₆.regs q = y₅.regs q :=
    fun q hq => hframe₆ q fun k => bnk_ne _ k q hq
  have hfl₆' : y₆.regs bFl = if trivB (radPsiK O S K) = true then 1 else 0 := hfl₆
  have back : ∀ q : Fin (32 + radK C R Z F), q.val < 32 → q ≠ pT → q ≠ frontier → q ≠ pY →
      y₆.regs q = y₂.regs q := by
    intro q hq e1 e2 e3
    rw [k₆ q hq]
    subst hy₅
    wram_simp
    rw [k₄ q hq]
    subst hy₃
    wram_simp
  have y₆fr : y₆.regs frontier = F2 := by rw [k₆ frontier (by simp)]; subst hy₅; wram_simp [hF2]
  have y₆pT : y₆.regs pT = PT := by
    rw [k₆ pT (by simp)]; subst hy₅; wram_simp; rw [k₄ pT (by simp)]; subst hy₃; wram_simp [hPT]
  have y₆pY : y₆.regs pY = F1 := by rw [k₆ pY (by simp)]; subst hy₅; wram_simp [hres₄']
  have m₆ : ∀ a < F1, y₆.mem a = y₂.mem a := fun a ha => by rw [hmem₆, em₅, m₄ a ha]
  have hTBe : TrivBW.time D (radPsiK O S K).length = TrivBW.time D K.length := by
    rw [length_radPsiK]
  wram_exec [hfl₆']
  refine ⟨by wram_simp, by wram_simp [back one (by simp) (by simp) (by simp) (by simp), y₂one],
    by wram_simp [back zero (by simp) (by simp) (by simp) (by simp), y₂zero],
    by wram_simp [back nn (by simp) (by simp) (by simp) (by simp), y₂nn],
    by wram_simp [back env (by simp) (by simp) (by simp) (by simp), y₂env, hPE],
    by wram_simp [back beta (by simp) (by simp) (by simp) (by simp), y₂beta],
    by wram_simp [back half (by simp) (by simp) (by simp) (by simp), y₂half],
    by wram_simp [y₆fr]; omega, by wram_simp [y₆fr]; omega, fun a ha => ?_, ?_, ?_, ?_, ?_⟩
  · wram_simp
    rw [hmem₆, em₅, m₄ a (by omega), m₂ a ha]
  · wram_simp [back pS (by simp) (by simp) (by simp) (by simp), y₂pS, y₆fr]
    exact ((hS₂.mono_mem m₆).mono (by omega))
  · wram_simp [back pK (by simp) (by simp) (by simp) (by simp), y₂pK, y₆fr]
    exact ((hK₂.mono_mem m₆).mono (by omega))
  · wram_simp [y₆pT, y₆fr]
    exact ((hT₂'.mono_mem m₆).mono (by omega))
  · wram_simp [y₆pY, y₆fr]
    rw [hmem₆, em₅]
    exact hY₄'

/-! ### The trivial branch -/

/-- **The trivial branch** (`trivB Y`): `KernelGensW` on `(S, T)` and the record
`[1, →kernelGens O S T]`. -/
def trivCode : Code .standard (32 + radK C R Z F) := ram[
  kS ← pS; kT ← pT; kN ← nn; kM ← nn; kBeta ← beta; kHalf ← half; kFr ← frontier;
  ⟪(KernelGensW.program C).rename (bnk C R Z F le_radK_ker)⟫; p1 ← kRes; frontier ← kFr;
  t ← frontier; *t ← one; t ← t + one; *t ← p1; res ← frontier; frontier ← t + one ]

/-- The instruction bound of the trivial branch for `|S| = s`. -/
def trivTime (D s : ℕ) : ℕ := KernelGensW.time C D D s + 20

/-- The cells allocated by the trivial branch. -/
def trivAlloc (D s : ℕ) : ℕ := KernelGensW.alloc C D D s + 2

set_option maxHeartbeats 8000000 in
/-- **The trivial branch.** With `S` and `T = radImages O S` at `pS`, `pT` below the frontier `F`,
it writes the outcome `done (kernelGens O S T)` (`GYieldAt`) at `res`. -/
theorem triv_exec {w : ℕ} (hw : 2 ≤ w) (y : Data (32 + radK C R Z F)) {D F₀ : ℕ}
    {S : List (Equiv.Perm (Fin D))} (hbeta : y.regs beta = radix w)
    (hhalf : y.regs half = w / 2) (hfr : y.regs frontier = F₀) (hone : y.regs one = 1)
    (hnn : y.regs nn = D) (hS : PermListAt w y.mem (y.regs pS) S F₀)
    (hT : PermListAt w y.mem (y.regs pT) (radImages O S) F₀)
    (hfit : Fits w (F₀ + trivAlloc C D S.length)) :
    ∃ z, ExecWithin w (trivCode C R Z F) y z (trivTime C D S.length) ∧
      GYieldAt (radRep D) (radStateRep D) w z.mem (z.regs res)
        (.done (kernelGens O S (radImages O S))) (z.regs frontier) ∧
      F₀ ≤ z.regs frontier ∧ z.regs frontier ≤ F₀ + trivAlloc C D S.length ∧
      (∀ a < F₀, z.mem a = y.mem a) ∧
      ∀ q : Fin (32 + radK C R Z F), q.val < 32 → q ≠ p1 → q ≠ frontier → q ≠ t → q ≠ res →
        z.regs q = y.regs q := by
  have hmin : min S.length (radImages O S).length = S.length := by
    rw [length_radImages, min_self]
  have hal : trivAlloc C D S.length = KernelGensW.alloc C D D S.length + 2 := rfl
  have f0 : Fits w 1 := hfit.of_le (by omega)
  unfold trivCode trivTime
  wram_exec [hfr, hnn, hbeta, hhalf]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
  obtain ⟨y₂, hy₂, hK₂, hlo₂, hhi₂, hmem₂, hframe₂⟩ :=
    kerExec_rename C (bnk C R Z F le_radK_ker) (bnk_injective _) hw y₁ (n := D) (m := D)
      (f := F₀) (S := S) (T := radImages O S)
      (by show y₁.regs kFr = F₀; subst hy₁; wram_simp [hfr])
      (by show y₁.regs kN = D; subst hy₁; wram_simp [hnn])
      (by show y₁.regs kM = D; subst hy₁; wram_simp [hnn])
      (by show y₁.regs kBeta = radix w; subst hy₁; wram_simp [hbeta])
      (by show y₁.regs kHalf = w / 2; subst hy₁; wram_simp [hhalf])
      (by show PermListAt w y₁.mem (y₁.regs kS) S F₀; rw [em₁]; subst hy₁; wram_simp; exact hS)
      (by show PermListAt w y₁.mem (y₁.regs kT) _ F₀; rw [em₁]; subst hy₁; wram_simp; exact hT)
      (hfit.of_le (by rw [hmin]; omega))
  rw [hmin] at hy₂ hhi₂
  refine WP.of_execWithin hy₂ ?_
  have k₂ : ∀ q : Fin (32 + radK C R Z F), q.val < 32 → y₂.regs q = y₁.regs q :=
    fun q hq => hframe₂ q fun k => bnk_ne _ k q hq
  obtain ⟨P1, hP1⟩ : ∃ p, y₂.regs kRes = p := ⟨_, rfl⟩
  obtain ⟨F1, hF1⟩ : ∃ p, y₂.regs kFr = p := ⟨_, rfl⟩
  have hK₂' : PermListAt w y₂.mem P1 (kernelGens O S (radImages O S)) F1 := by
    rw [← hP1, ← hF1]; exact hK₂
  have hlo₂' : F₀ ≤ P1 := by rw [← hP1]; exact hlo₂
  have hhi₂' : F1 ≤ F₀ + KernelGensW.alloc C D D S.length := by rw [← hF1]; exact hhi₂
  have hP1f := hK₂'.1
  have y₂one : y₂.regs one = 1 := by rw [k₂ one (by simp)]; subst hy₁; wram_simp [hone]
  have g1 : Fits w (F1 + 1) := hfit.of_le (by omega)
  wram_exec [hP1, hF1, y₂one]
  refine ⟨⟨by wram_simp; omega, by wram_simp, ?_⟩, by wram_simp; omega, by wram_simp; omega,
    fun a ha => ?_, fun q hq e1 e2 e3 e4 => ?_⟩
  · wram_simp
    refine (hK₂'.mono_mem fun a ha => ?_).mono (by omega)
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
  · wram_simp
    rw [hmem₂ a ha, em₁]
  · wram_simp
    rw [k₂ q hq]
    have e5 : q ≠ kS := Fin.ne_of_val_ne (by show q.val ≠ 32 + 0; omega)
    have e6 : q ≠ kT := Fin.ne_of_val_ne (by show q.val ≠ 32 + 1; omega)
    have e7 : q ≠ kN := Fin.ne_of_val_ne (by show q.val ≠ 32 + 2; omega)
    have e8 : q ≠ kM := Fin.ne_of_val_ne (by show q.val ≠ 32 + 3; omega)
    have e9 : q ≠ kBeta := Fin.ne_of_val_ne (by show q.val ≠ 32 + 4; omega)
    have e10 : q ≠ kHalf := Fin.ne_of_val_ne (by show q.val ≠ 32 + 5; omega)
    have e11 : q ≠ kFr := Fin.ne_of_val_ne (by show q.val ≠ 32 + 6; omega)
    subst hy₁
    wram_simp

end Prefix

end RadW

end ShortestVectorLIP.WordRAM.KL90W
