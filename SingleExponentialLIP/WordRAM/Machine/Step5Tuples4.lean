import SingleExponentialLIP.WordRAM.Machine.Step5Tuples3
import SingleExponentialLIP.WordRAM.Machine.TopLevel

/-!
# Step 5 of `Shell_D`: the tuple phase as a `TupleCode`

The tuple phase of the coroutine `step5Co` of Step 5 of *Lattice Isomorphism in Single-Exponential
Time via the Geometry of Shortest Vectors* (§3.3, "Spanning stars", Eqs. (16), (17), Lemmas 5 and
17) on the word RAM, as the parameter `Step5CoW.TupleCode R PF MO HO G G'` of the Step 5
transitions (`WordRAM/Machine/Step5Co.lean`), for `HO = LatticeCoW.hermiteOf O`.

* Entering the tuple phase (`step5CoLevels PF MO HO G G' fr ans []`): the data of the frame
  (`CtxSpec`, `CtxAt`), the table of the cosets `M_{z,z'}` from the stored answers (`MTabSpec`,
  `MTabAt`), the empty list of kept cosets, and the tuple loop from the first tuple (`LoopW`).
* Resuming a state `star fr Mt Cs ws Gw rest` with an answer `a` (`step5CoResume`): the coset
  `C_w = step5CoTupleCoset PF HO G G' fr ws Gw a` (`CosetSpec`), kept if nonempty (`step5CoPush`,
  the array of `Cs.reverse` grown by copying, `CSnocW`), and the tuple loop from the next tuple.

The state of the tuple phase is `starRep HO G G'` (first-order). The programs `TopW.enter D` and
`TopW.resume D` are functions of the code part `D : TupData PF MO O` alone (the codes of the gluing
and the code parts of the three routines above); the instance enters only through the contracts
`TupSpec PF MO O G G' D`. Results: `tupleCodeOf hR S` (the `TupleCode`), `transitionCode`,
`coRepTransitionCode`, `subCodes` (Step 5 in `ShellCoW.SubCodes`), and
`tupleData_tupleCodeOf : TopLevelW.tupleData (tupleCodeOf hR S) = tupleDataOf D` (`rfl`).
-/

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword

namespace Step5TuplesW

open Algorithm

variable {n n' : ℕ}

/-! ### The code parts and the contracts of the routines of the tuple phase -/

/-- **The code part of a routine computing the data of a frame**: registers, program, roles. -/
structure CtxData where
  /-- The number of registers. -/
  r : ℕ
  /-- The program. -/
  code : Code .standard r
  /-- Input: the frame. -/
  pfr : Fin r
  /-- The environment (preserved). -/
  env : Fin r
  /-- The radix (preserved). -/
  beta : Fin r
  /-- `w / 2` (preserved). -/
  half : Fin r
  /-- The frontier. -/
  frontier : Fin r
  /-- Output: the address of the data. -/
  res : Fin r
  /-- The roles are distinct. -/
  roles_nodup : [pfr, env, beta, half, frontier, res].Nodup

/-- **The code part of a routine computing the table of the cosets `M_{z,z'}`**. -/
structure MTabData where
  /-- The number of registers. -/
  r : ℕ
  /-- The program. -/
  code : Code .standard r
  /-- Input: the frame. -/
  pfr : Fin r
  /-- Input: the stored answers. -/
  pans : Fin r
  /-- The environment (preserved). -/
  env : Fin r
  /-- The radix (preserved). -/
  beta : Fin r
  /-- `w / 2` (preserved). -/
  half : Fin r
  /-- The frontier. -/
  frontier : Fin r
  /-- Output: the address of the table. -/
  res : Fin r
  /-- The roles are distinct. -/
  roles_nodup : [pfr, pans, env, beta, half, frontier, res].Nodup

/-- **The code part of a routine computing the coset `C_w`**. -/
structure CosetData where
  /-- The number of registers. -/
  r : ℕ
  /-- The program. -/
  code : Code .standard r
  /-- Input: the frame. -/
  pfr : Fin r
  /-- Input: the data of the frame. -/
  pctx : Fin r
  /-- Input: the named gluing `G_w`. -/
  pgw : Fin r
  /-- Input: the answer. -/
  pb : Fin r
  /-- Input: the tuple `w`. -/
  pws : Fin r
  /-- The environment (preserved). -/
  env : Fin r
  /-- The radix (preserved). -/
  beta : Fin r
  /-- `w / 2` (preserved). -/
  half : Fin r
  /-- The frontier. -/
  frontier : Fin r
  /-- Output: the optional coset `C_w`. -/
  res : Fin r
  /-- The roles are distinct. -/
  roles_nodup : [pfr, pctx, pgw, pb, pws, env, beta, half, frontier, res].Nodup

/-- **The contract of a routine with code part `D` computing the data of the tuple phase of a
frame** (`CtxAt`): from a frame `fr` (`FrameAt`) and the environment, below the frontier `f`, it
writes `CtxAt HO G G' … fr` within `time w fr` instructions and cells (`CitedRun`). -/
structure CtxSpec (HO : HermiteOracle) (G : Matrix (Fin n) (Fin n) ℚ)
    (G' : Matrix (Fin n') (Fin n') ℚ) (D : CtxData) where
  /-- The instruction bound. -/
  time : ℕ → Step5CoFrame n n' → ℕ
  /-- The contract. -/
  exec : ∀ {w : ℕ} (x : Data D.r) {f : ℕ} {fr : Step5CoFrame n n'}, 2 ≤ w →
    x.regs D.beta = radix w → x.regs D.half = w / 2 → x.regs D.frontier = f →
    LatticeCoW.EnvAt G G' w x.mem (x.regs D.env) f →
    Step5CoW.FrameAt G G' w x.mem (x.regs D.pfr) fr f → Fits w (f + time w fr) →
    CitedRun w D.code x D.frontier [D.env, D.beta, D.half] f (time w fr) fun y =>
      CtxAt HO G G' w y.mem (y.regs D.res) fr (y.regs D.frontier)

/-- **The contract of a routine with code part `D` computing the table of the cosets `M_{z,z'}`**
(`step5CoMTable`, Eq. (16): the level tests, the comparisons `R_D` with the stored answers looked
up by first match, the gluing with the pivot lines): from a frame `fr` (`FrameAt`), the stored
answers `ans` (`AnsChainAt`) and the environment, below the frontier `f`, it writes
`step5CoMTable PF MO HO G G' fr ans` (`MTabAt`) within `time w fr ans` instructions and cells. -/
structure MTabSpec (PF : PointFilter) (MO : MembershipOracle) (HO : HermiteOracle)
    (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ) (D : MTabData) where
  /-- The instruction bound. -/
  time : ℕ → Step5CoFrame n n' → Step5CoAnswers n n' → ℕ
  /-- The contract. -/
  exec : ∀ {w : ℕ} (x : Data D.r) {f : ℕ} {fr : Step5CoFrame n n'} {ans : Step5CoAnswers n n'},
    2 ≤ w → x.regs D.beta = radix w → x.regs D.half = w / 2 → x.regs D.frontier = f →
    LatticeCoW.EnvAt G G' w x.mem (x.regs D.env) f →
    Step5CoW.FrameAt G G' w x.mem (x.regs D.pfr) fr f →
    Step5CoW.AnsChainAt w x.mem (x.regs D.pans) ans f → Fits w (f + time w fr ans) →
    CitedRun w D.code x D.frontier [D.env, D.beta, D.half] f (time w fr ans) fun y =>
      MTabAt G' w y.mem (y.regs D.res) fr (step5CoMTable PF MO HO G G' fr ans) (y.regs D.frontier)

/-- **The contract of a routine with code part `D` computing the coset `C_w`**
(`step5CoTupleCoset`: the product `G_w ⊕ L_w`, the point filter on the records `pivotRecordsF`,
the coset with the filtered data and the rebase to `spanBasis H X`): from a frame `fr`, its data
(`CtxAt`), the named gluing `Gw` (`CosetAt`), the answer `a` (`OptCosetAt`) and the tuple `ws`
(`VecListAt`), below the frontier `f`, it writes `step5CoTupleCoset PF HO G G' fr ws Gw a`
(`OptCosetAt`) within `time w fr ws Gw a` instructions and cells. -/
structure CosetSpec (PF : PointFilter) (HO : HermiteOracle) (G : Matrix (Fin n) (Fin n) ℚ)
    (G' : Matrix (Fin n') (Fin n') ℚ) (D : CosetData) where
  /-- The instruction bound. -/
  time : ℕ → Step5CoFrame n n' → List (Vec n') → CosetF n n' → Ans n n' → ℕ
  /-- The contract. -/
  exec : ∀ {w : ℕ} (x : Data D.r) {f : ℕ} {fr : Step5CoFrame n n'} {ws : List (Vec n')}
    {Gw : CosetF n n'} {a : Ans n n'}, 2 ≤ w → x.regs D.beta = radix w →
    x.regs D.half = w / 2 → x.regs D.frontier = f →
    LatticeCoW.EnvAt G G' w x.mem (x.regs D.env) f →
    Step5CoW.FrameAt G G' w x.mem (x.regs D.pfr) fr f →
    CtxAt HO G G' w x.mem (x.regs D.pctx) fr f → CosetAt w x.mem (x.regs D.pgw) Gw f →
    OptCosetAt w x.mem (x.regs D.pb) a f → VecListAt w x.mem (x.regs D.pws) ws.get f →
    Fits w (f + time w fr ws Gw a) →
    CitedRun w D.code x D.frontier [D.env, D.beta, D.half] f (time w fr ws Gw a) fun y =>
      OptCosetAt w y.mem (y.regs D.res) (step5CoTupleCoset PF HO G G' fr ws Gw a)
        (y.regs D.frontier)

/-- **The code part of the tuple phase**: the codes of the gluing (the point filter, the
membership test, the normal form) and the code parts of the routines of the data of a frame, of
the table and of the coset `C_w`. -/
structure TupData (PF : PointFilter) (MO : MembershipOracle) (O : SquareHNFOracle) where
  /-- The point filter, the membership test and the normal form. -/
  K : GlueW.GlueCodes PF MO O
  /-- The data of a frame. -/
  X : CtxData
  /-- The table of the cosets `M_{z,z'}`. -/
  M : MTabData
  /-- The coset `C_w`. -/
  C : CosetData

/-- **The contracts of the routines of the tuple phase** with code part `D`, for the instance
`G`, `G'`. -/
structure TupSpec (PF : PointFilter) (MO : MembershipOracle) (O : SquareHNFOracle)
    (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ) (D : TupData PF MO O) where
  /-- The data of a frame. -/
  X : CtxSpec (LatticeCoW.hermiteOf O) G G' D.X
  /-- The table of the cosets `M_{z,z'}`. -/
  M : MTabSpec PF MO (LatticeCoW.hermiteOf O) G G' D.M
  /-- The coset `C_w`. -/
  C : CosetSpec PF (LatticeCoW.hermiteOf O) G G' D.C

/-! ### Appending a coset to a list: `CSnocW` -/

namespace CSnocW

/-- Bank register `ArrayCopy.src`. -/
abbrev aSrc : Fin 16 := 0
/-- Bank register `ArrayCopy.dst`. -/
abbrev aDst : Fin 16 := 1
/-- Bank register `ArrayCopy.len`. -/
abbrev aLen : Fin 16 := 2
/-- The address of the input list (preserved). -/
abbrev pa : Fin 16 := 7
/-- The address of the appended coset (preserved). -/
abbrev pb : Fin 16 := 8
/-- The frontier. -/
abbrev frontier : Fin 16 := 9
/-- The result: the address of the new list, the initial frontier. -/
abbrev res : Fin 16 := 10
/-- The length of the input list. -/
abbrev na : Fin 16 := 11
/-- Scratch. -/
abbrev s : Fin 16 := 14
/-- Scratch. -/
abbrev t : Fin 16 := 15

/-- **The list `l ++ [C]`** at the frontier: the length `|l| + 1`, a copy of the pointers of `l`
(`ArrayCopy`), and the pointer `pb` of `C`. -/
def program : Code .standard 16 := ram[
  t ← #1; res ← frontier; na ← *pa; s ← na + t; *res ← s;
  aSrc ← pa + t; aDst ← res + t; aLen ← na;
  ⟪ArrayCopy.program.rename (natBank (by norm_num))⟫;
  s ← aDst + na; *s ← pb; s ← s + t; frontier ← s ]

/-- The instruction bound. -/
def time (na : ℕ) : ℕ := 7 * na + 30

/-- The cells allocated. -/
def alloc (na : ℕ) : ℕ := na + 2

/-- **Appending a coset on the word RAM.** For a list of cosets `l` at `pa` (`CosetListAt`) and a
coset `C` at `pb` (`CosetAt`) below the frontier `f`, the program writes `l ++ [C]` at `f`. -/
theorem exec {w : ℕ} (x : Data 16) {l : List (CosetF n n')} {C : CosetF n n'} {f : ℕ}
    (hf : x.regs frontier = f) (hA : CosetListAt w x.mem (x.regs pa) l f)
    (hC : CosetAt w x.mem (x.regs pb) C f) (hfit : Fits w (f + alloc l.length)) :
    ∃ y, ExecWithin w program x y (time l.length) ∧ y.regs res = f ∧
      CosetListAt w y.mem f (l ++ [C]) (y.regs frontier) ∧
      y.regs frontier = f + alloc l.length ∧ (∀ c < f, y.mem c = x.mem c) := by
  obtain ⟨PA, hPA⟩ : ∃ p, x.regs pa = p := ⟨_, rfl⟩
  obtain ⟨PV, hPV⟩ : ∃ p, x.regs pb = p := ⟨_, rfl⟩
  rw [hPA] at hA
  rw [hPV] at hC
  have hA' := hA
  obtain ⟨hAf, hAn, hAV⟩ := hA'
  have hal : alloc l.length = l.length + 2 := rfl
  have h1 : Fits w 1 := hfit.of_le (by omega)
  have hf1 : Fits w (f + 1) := hfit.of_le (by omega)
  have hpa1 : Fits w (PA + 1) := hfit.of_le (by omega)
  have hna1 : Fits w (l.length + 1) := hfit.of_le (by omega)
  have hf1a : Fits w (f + 1 + l.length) := hfit.of_le (by omega)
  have hf1a1 : Fits w (f + 1 + l.length + 1) := hfit.of_le (by omega)
  unfold program
  wram_exec [hf, hPA, hAn]
  refine WP.name fun x₁ hx₁ => ?_
  obtain ⟨m₁f, m₁lo, x₁s, x₁d, x₁l⟩ : x₁.mem f = l.length + 1 ∧
      (∀ c, c ≠ f → x₁.mem c = x.mem c) ∧
      x₁.regs aSrc = PA + 1 ∧ x₁.regs aDst = f + 1 ∧ x₁.regs aLen = l.length := by
    subst hx₁
    exact ⟨by wram_simp, fun c h₁ => by wram_simp, by wram_simp, by wram_simp, by wram_simp⟩
  wram_call (ArrayCopy.exec (x₁.comap (natBank (k := 7) (n := 16) (by norm_num))) h1
    (by show Fits w (x₁.regs aSrc + x₁.regs aLen); rw [x₁s, x₁l]; exact hfit.of_le (by omega))
    (by show Fits w (x₁.regs aDst + x₁.regs aLen); rw [x₁d, x₁l]; exact hf1a)
    (by show x₁.regs aSrc + x₁.regs aLen ≤ x₁.regs aDst; rw [x₁s, x₁l, x₁d]; omega))
    renamed (natBank_injective _) with y₁ ⟨⟨hm₁, hs₁, hd₁, hl₁⟩, hout₁⟩
  have hm₁' : y₁.mem = ArrayCopy.copyPrefix x₁.mem (PA + 1) (f + 1) l.length := by
    rw [hm₁]; show ArrayCopy.copyPrefix x₁.mem (x₁.regs aSrc) (x₁.regs aDst) (x₁.regs aLen) = _
    rw [x₁s, x₁d, x₁l]
  have k₁ : ∀ r : Fin 16, 7 ≤ r.val → y₁.regs r = x₁.regs r :=
    fun r hr => hout₁ r (natBank_ne _ hr)
  have y₁d : y₁.regs aDst = f + 1 := hd₁.trans x₁d
  have y₁pb : y₁.regs pb = PV := by rw [k₁ pb (by decide)]; subst hx₁; wram_simp [hPV]
  have y₁na : y₁.regs na = l.length := by rw [k₁ na (by decide)]; subst hx₁; wram_simp [hPA, hAn]
  have y₁t : y₁.regs t = 1 := by rw [k₁ t (by decide)]; subst hx₁; wram_simp
  have hlow : ∀ c < f, y₁.mem c = x.mem c := by
    intro c hc
    rw [hm₁', ArrayCopy.copyPrefix_outside (by omega), m₁lo c (by omega)]
  have hcA : ∀ j < l.length, y₁.mem (f + 1 + j) = x.mem (PA + 1 + j) := by
    intro j hj
    rw [hm₁', ArrayCopy.copyPrefix_read hj, m₁lo _ (by omega)]
  have hc0 : y₁.mem f = l.length + 1 := by
    rw [hm₁', ArrayCopy.copyPrefix_outside (by omega), m₁f]
  have x₁l' : x₁.regs (natBank (k := 7) (n := 16) (by norm_num) ArrayCopy.len) = l.length := x₁l
  wram_exec [y₁d, y₁na, y₁pb, y₁t]
  refine ⟨by unfold time; rw [x₁l']; omega, ?_, ?_, ?_, fun c hc => ?_⟩
  · wram_simp; rw [k₁ res (by decide)]; subst hx₁; wram_simp [hf]
  · wram_simp
    refine ⟨by simp; omega, by rw [Function.update_of_ne (by omega), hc0]; simp, fun j hj => ?_⟩
    have hj' : j < l.length + 1 := by simpa using hj
    by_cases hjA : j < l.length
    · have hget : (l ++ [C])[j] = l[j] := List.getElem_append_left hjA
      rw [hget, Function.update_of_ne (by omega), hcA j hjA]
      exact ((hAV j hjA).mono_mem fun c hc => by
        rw [Function.update_of_ne (by omega), hlow c hc]).mono (by omega)
    · have hjv : j = l.length := by omega
      have hget : (l ++ [C])[j] = C := by simp [hjv]
      rw [hget, hjv, Function.update_self]
      exact (hC.mono_mem fun c hc => by
        rw [Function.update_of_ne (by omega), hlow c hc]).mono (by omega)
  · wram_simp; omega
  · wram_simp; exact hlow c hc

/-- **Appending a coset on renamed registers.** -/
theorem exec_rename {r w : ℕ} (g : Fin 16 → Fin r) (hg : g.Injective) (x : Data r)
    {l : List (CosetF n n')} {C : CosetF n n'} {f : ℕ} (hf : x.regs (g frontier) = f)
    (hA : CosetListAt w x.mem (x.regs (g pa)) l f) (hC : CosetAt w x.mem (x.regs (g pb)) C f)
    (hfit : Fits w (f + alloc l.length)) :
    ∃ y, ExecWithin w (program.rename g) x y (time l.length) ∧ y.regs (g res) = f ∧
      CosetListAt w y.mem f (l ++ [C]) (y.regs (g frontier)) ∧
      y.regs (g frontier) = f + alloc l.length ∧ (∀ c < f, y.mem c = x.mem c) ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec (x.comap g) hf hA hC hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, hframe⟩

end CSnocW

/-! ### The register file of the tuple phase -/

namespace TopW

variable {PF : PointFilter} {MO : MembershipOracle} {O : SquareHNFOracle}

/-- The size of the bank of the called programs. -/
abbrev zoneD (D : TupData PF MO O) : ℕ :=
  D.X.r + D.M.r + D.C.r + (32 + LoopW.zoneL D.K) + 16

/-- The bank of a called program of `k` registers (registers `32, …`). -/
def bnk (D : TupData PF MO O) {k : ℕ} (h : k ≤ zoneD D) : Fin k → Fin (32 + zoneD D) :=
  fun q => Fin.natAdd 32 (Fin.castLE h q)

theorem bnk_injective (D : TupData PF MO O) {k : ℕ} (h : k ≤ zoneD D) :
    (bnk D h).Injective := fun a b e => by
  have := congrArg Fin.val e
  simp only [bnk, Fin.val_natAdd, Fin.val_castLE] at this
  exact Fin.ext (by omega)

theorem bnk_ne (D : TupData PF MO O) {k : ℕ} (h : k ≤ zoneD D) (q : Fin k)
    {j : Fin (32 + zoneD D)} (hj : j.val < 32) : bnk D h q ≠ j := fun e => by
  have := congrArg Fin.val e
  simp only [bnk, Fin.val_natAdd, Fin.val_castLE] at this
  omega

/-- The bank of the frame-data routine. -/
def bX (D : TupData PF MO O) : Fin D.X.r → Fin (32 + zoneD D) := bnk D (by unfold zoneD; omega)
/-- The bank of the table routine. -/
def bM (D : TupData PF MO O) : Fin D.M.r → Fin (32 + zoneD D) := bnk D (by unfold zoneD; omega)
/-- The bank of the coset routine. -/
def bC (D : TupData PF MO O) : Fin D.C.r → Fin (32 + zoneD D) := bnk D (by unfold zoneD; omega)
/-- The bank of the tuple loop. -/
def bL (D : TupData PF MO O) : Fin (32 + LoopW.zoneL D.K) → Fin (32 + zoneD D) :=
  bnk D (by unfold zoneD; omega)
/-- The bank of `CSnocW`. -/
def bS (D : TupData PF MO O) : Fin 16 → Fin (32 + zoneD D) := bnk D (by unfold zoneD; omega)

theorem bX_injective (D : TupData PF MO O) : (bX D).Injective := bnk_injective D _
theorem bM_injective (D : TupData PF MO O) : (bM D).Injective := bnk_injective D _
theorem bC_injective (D : TupData PF MO O) : (bC D).Injective := bnk_injective D _
theorem bL_injective (D : TupData PF MO O) : (bL D).Injective := bnk_injective D _
theorem bS_injective (D : TupData PF MO O) : (bS D).Injective := bnk_injective D _
theorem bX_ne (D : TupData PF MO O) (q : Fin D.X.r) {j : Fin (32 + zoneD D)} (hj : j.val < 32) :
    bX D q ≠ j := bnk_ne D _ q hj
theorem bM_ne (D : TupData PF MO O) (q : Fin D.M.r) {j : Fin (32 + zoneD D)} (hj : j.val < 32) :
    bM D q ≠ j := bnk_ne D _ q hj
theorem bC_ne (D : TupData PF MO O) (q : Fin D.C.r) {j : Fin (32 + zoneD D)} (hj : j.val < 32) :
    bC D q ≠ j := bnk_ne D _ q hj
theorem bL_ne (D : TupData PF MO O) (q : Fin (32 + LoopW.zoneL D.K)) {j : Fin (32 + zoneD D)}
    (hj : j.val < 32) : bL D q ≠ j := bnk_ne D _ q hj
theorem bS_ne (D : TupData PF MO O) (q : Fin 16) {j : Fin (32 + zoneD D)} (hj : j.val < 32) :
    bS D q ≠ j := bnk_ne D _ q hj

/-- Input (enter): the frame. -/
abbrev pfr {z : ℕ} : Fin (32 + z) := ⟨0, by omega⟩
/-- Input (enter): the stored answers. -/
abbrev pans {z : ℕ} : Fin (32 + z) := ⟨1, by omega⟩
/-- Input (resume): the state. -/
abbrev pst {z : ℕ} : Fin (32 + z) := ⟨2, by omega⟩
/-- Input (resume): the answer. -/
abbrev pb {z : ℕ} : Fin (32 + z) := ⟨3, by omega⟩
/-- The environment (preserved). -/
abbrev env {z : ℕ} : Fin (32 + z) := ⟨4, by omega⟩
/-- The radix (preserved). -/
abbrev beta {z : ℕ} : Fin (32 + z) := ⟨5, by omega⟩
/-- `w / 2` (preserved). -/
abbrev half {z : ℕ} : Fin (32 + z) := ⟨6, by omega⟩
/-- The frontier. -/
abbrev frontier {z : ℕ} : Fin (32 + z) := ⟨7, by omega⟩
/-- Output: the outcome record. -/
abbrev res {z : ℕ} : Fin (32 + z) := ⟨8, by omega⟩
/-- The data of the frame. -/
abbrev pctx {z : ℕ} : Fin (32 + z) := ⟨9, by omega⟩
/-- The table. -/
abbrev pmt {z : ℕ} : Fin (32 + z) := ⟨10, by omega⟩
/-- The cursor. -/
abbrev tt {z : ℕ} : Fin (32 + z) := ⟨11, by omega⟩
/-- The kept cosets. -/
abbrev pcs {z : ℕ} : Fin (32 + z) := ⟨12, by omega⟩
/-- The named gluing. -/
abbrev pgw {z : ℕ} : Fin (32 + z) := ⟨13, by omega⟩
/-- The tuple. -/
abbrev pws {z : ℕ} : Fin (32 + z) := ⟨14, by omega⟩
/-- The optional coset `C_w`. -/
abbrev oc {z : ℕ} : Fin (32 + z) := ⟨15, by omega⟩
/-- Constant one. -/
abbrev one {z : ℕ} : Fin (32 + z) := ⟨16, by omega⟩
/-- Constant zero. -/
abbrev zero {z : ℕ} : Fin (32 + z) := ⟨17, by omega⟩
/-- Scratch. -/
abbrev ta {z : ℕ} : Fin (32 + z) := ⟨18, by omega⟩
/-- Scratch. -/
abbrev tb {z : ℕ} : Fin (32 + z) := ⟨19, by omega⟩

/-! ### Calling the routines -/

/-- **The data of the frame** (the routine `D.X`) on the frame at `pfr`; result in `pctx`. -/
def callX (D : TupData PF MO O) : Code .standard (32 + zoneD D) :=
  .seq (.op (.copy (bX D D.X.pfr) pfr)) <|
  .seq (.op (.copy (bX D D.X.env) env)) <|
  .seq (.op (.copy (bX D D.X.beta) beta)) <|
  .seq (.op (.copy (bX D D.X.half) half)) <|
  .seq (.op (.copy (bX D D.X.frontier) frontier)) <|
  .seq (D.X.code.rename (bX D)) <|
  .seq (.op (.copy pctx (bX D D.X.res))) <|
  .op (.copy frontier (bX D D.X.frontier))

variable {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
/-- **The data of the frame on the word RAM** (`callX`). -/
theorem callX_exec {D : TupData PF MO O} (S : TupSpec PF MO O G G' D) {w : ℕ} (hw : 2 ≤ w)
    (x : Data (32 + zoneD D)) {fr : Step5CoFrame n n'} {f : ℕ} (hbeta : x.regs beta = radix w)
    (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (henv : LatticeCoW.EnvAt G G' w x.mem (x.regs env) f)
    (hfr : Step5CoW.FrameAt G G' w x.mem (x.regs pfr) fr f) (hfit : Fits w (f + S.X.time w fr)) :
    ∃ y, ExecWithin w (callX D) x y (S.X.time w fr + 10) ∧
      CtxAt (LatticeCoW.hermiteOf O) G G' w y.mem (y.regs pctx) fr (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + S.X.time w fr ∧ (∀ a < f, y.mem a = x.mem a) ∧
      ∀ q : Fin (32 + zoneD D), q.val < 32 → q ≠ pctx → q ≠ frontier → y.regs q = x.regs q := by
  have hnd := D.X.roles_nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hnd
  obtain ⟨⟨e₁, e₂, e₃, e₄, e₅⟩, ⟨e₆, e₇, e₈, e₉⟩, ⟨e₁₀, e₁₁, e₁₂⟩, ⟨e₁₃, e₁₄⟩, e₁₅⟩ := hnd
  have hinj := bX_injective D
  obtain ⟨P1, hP1⟩ : ∃ p, x.regs pfr = p := ⟨_, rfl⟩
  obtain ⟨P2, hP2⟩ : ∃ p, x.regs env = p := ⟨_, rfl⟩
  rw [hP1] at hfr
  rw [hP2] at henv
  unfold callX
  wram_exec [hP1, hP2, hbeta, hhalf, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have a₁ : x₁.regs (bX D D.X.pfr) = P1 := by subst hx₁; wram_simp
  have a₂ : x₁.regs (bX D D.X.env) = P2 := by subst hx₁; wram_simp
  have a₃ : x₁.regs (bX D D.X.beta) = radix w := by subst hx₁; wram_simp
  have a₄ : x₁.regs (bX D D.X.half) = w / 2 := by subst hx₁; wram_simp
  have a₅ : x₁.regs (bX D D.X.frontier) = f := by subst hx₁; wram_simp
  have g₁ : ∀ q : Fin (32 + zoneD D), q.val < 32 → x₁.regs q = x.regs q := by
    intro q hq
    have m₁ := bX_ne D D.X.pfr hq
    have m₂ := bX_ne D D.X.env hq
    have m₃ := bX_ne D D.X.beta hq
    have m₄ := bX_ne D D.X.half hq
    have m₅ := bX_ne D D.X.frontier hq
    subst hx₁; wram_simp
  wram_call ((S.X.exec (x₁.comap (bX D)) (fr := fr) hw a₃ a₄ a₅
    (by show LatticeCoW.EnvAt G G' w x₁.mem (x₁.regs (bX D D.X.env)) f
        rw [a₂, em₁]; exact henv)
    (by show Step5CoW.FrameAt G G' w x₁.mem (x₁.regs (bX D D.X.pfr)) fr f
        rw [a₁, em₁]; exact hfr)
    (hfit.of_le (by omega))).rename (bX_injective D))
    with y₁ ⟨hO₁, hF0₁, hF1₁, hmem₁, -, hout₁⟩
  obtain ⟨PO, hPO⟩ : ∃ p, y₁.regs (bX D D.X.res) = p := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁r⟩ : ∃ F, y₁.regs (bX D D.X.frontier) = F := ⟨_, rfl⟩
  rw [hPO, hF₁r] at hO₁
  rw [hF₁r] at hF0₁ hF1₁
  have hfr₁ : ∀ q : Fin (32 + zoneD D), q.val < 32 → y₁.regs q = x.regs q :=
    fun q hq => (hout₁ q fun j => bX_ne D j hq).trans (g₁ q hq)
  wram_exec [hPO, hF₁r]
  refine ⟨by wram_simp; exact hO₁, by wram_simp; omega, by wram_simp; omega,
    fun a ha => by wram_simp; rw [hmem₁ a ha, em₁],
    fun q hq e₁ e₂ => by wram_simp; exact hfr₁ q hq⟩

/-- **The table** (the routine `D.M`) on the frame at `pfr` and the stored answers at `pans`;
result in `pmt`. -/
def callM (D : TupData PF MO O) : Code .standard (32 + zoneD D) :=
  .seq (.op (.copy (bM D D.M.pfr) pfr)) <|
  .seq (.op (.copy (bM D D.M.pans) pans)) <|
  .seq (.op (.copy (bM D D.M.env) env)) <|
  .seq (.op (.copy (bM D D.M.beta) beta)) <|
  .seq (.op (.copy (bM D D.M.half) half)) <|
  .seq (.op (.copy (bM D D.M.frontier) frontier)) <|
  .seq (D.M.code.rename (bM D)) <|
  .seq (.op (.copy pmt (bM D D.M.res))) <|
  .op (.copy frontier (bM D D.M.frontier))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
/-- **The table on the word RAM** (`callM`). -/
theorem callM_exec {D : TupData PF MO O} (S : TupSpec PF MO O G G' D) {w : ℕ} (hw : 2 ≤ w)
    (x : Data (32 + zoneD D)) {fr : Step5CoFrame n n'} {ans : Step5CoAnswers n n'} {f : ℕ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (henv : LatticeCoW.EnvAt G G' w x.mem (x.regs env) f)
    (hfr : Step5CoW.FrameAt G G' w x.mem (x.regs pfr) fr f)
    (hans : Step5CoW.AnsChainAt w x.mem (x.regs pans) ans f)
    (hfit : Fits w (f + S.M.time w fr ans)) :
    ∃ y, ExecWithin w (callM D) x y (S.M.time w fr ans + 10) ∧
      MTabAt G' w y.mem (y.regs pmt) fr (step5CoMTable PF MO (LatticeCoW.hermiteOf O) G G' fr ans)
        (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + S.M.time w fr ans ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      ∀ q : Fin (32 + zoneD D), q.val < 32 → q ≠ pmt → q ≠ frontier → y.regs q = x.regs q := by
  have hnd := D.M.roles_nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hnd
  obtain ⟨⟨e₁, e₂, e₃, e₄, e₅, e₆⟩, ⟨e₇, e₈, e₉, e₁₀, e₁₁⟩, ⟨e₁₂, e₁₃, e₁₄, e₁₅⟩, ⟨e₁₆, e₁₇, e₁₈⟩,
    ⟨e₁₉, e₂₀⟩, e₂₁⟩ := hnd
  have hinj := bM_injective D
  obtain ⟨P1, hP1⟩ : ∃ p, x.regs pfr = p := ⟨_, rfl⟩
  obtain ⟨P2, hP2⟩ : ∃ p, x.regs pans = p := ⟨_, rfl⟩
  obtain ⟨P3, hP3⟩ : ∃ p, x.regs env = p := ⟨_, rfl⟩
  rw [hP1] at hfr
  rw [hP2] at hans
  rw [hP3] at henv
  unfold callM
  wram_exec [hP1, hP2, hP3, hbeta, hhalf, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have a₁ : x₁.regs (bM D D.M.pfr) = P1 := by subst hx₁; wram_simp
  have a₂ : x₁.regs (bM D D.M.pans) = P2 := by subst hx₁; wram_simp
  have a₃ : x₁.regs (bM D D.M.env) = P3 := by subst hx₁; wram_simp
  have a₄ : x₁.regs (bM D D.M.beta) = radix w := by subst hx₁; wram_simp
  have a₅ : x₁.regs (bM D D.M.half) = w / 2 := by subst hx₁; wram_simp
  have a₆ : x₁.regs (bM D D.M.frontier) = f := by subst hx₁; wram_simp
  have g₁ : ∀ q : Fin (32 + zoneD D), q.val < 32 → x₁.regs q = x.regs q := by
    intro q hq
    have m₁ := bM_ne D D.M.pfr hq
    have m₂ := bM_ne D D.M.pans hq
    have m₃ := bM_ne D D.M.env hq
    have m₄ := bM_ne D D.M.beta hq
    have m₅ := bM_ne D D.M.half hq
    have m₆ := bM_ne D D.M.frontier hq
    subst hx₁; wram_simp
  wram_call ((S.M.exec (x₁.comap (bM D)) (fr := fr) (ans := ans) hw a₄ a₅ a₆
    (by show LatticeCoW.EnvAt G G' w x₁.mem (x₁.regs (bM D D.M.env)) f
        rw [a₃, em₁]; exact henv)
    (by show Step5CoW.FrameAt G G' w x₁.mem (x₁.regs (bM D D.M.pfr)) fr f
        rw [a₁, em₁]; exact hfr)
    (by show Step5CoW.AnsChainAt w x₁.mem (x₁.regs (bM D D.M.pans)) ans f
        rw [a₂, em₁]; exact hans)
    (hfit.of_le (by omega))).rename (bM_injective D))
    with y₁ ⟨hO₁, hF0₁, hF1₁, hmem₁, -, hout₁⟩
  obtain ⟨PO, hPO⟩ : ∃ p, y₁.regs (bM D D.M.res) = p := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁r⟩ : ∃ F, y₁.regs (bM D D.M.frontier) = F := ⟨_, rfl⟩
  rw [hPO, hF₁r] at hO₁
  rw [hF₁r] at hF0₁ hF1₁
  have hfr₁ : ∀ q : Fin (32 + zoneD D), q.val < 32 → y₁.regs q = x.regs q :=
    fun q hq => (hout₁ q fun j => bM_ne D j hq).trans (g₁ q hq)
  wram_exec [hPO, hF₁r]
  refine ⟨by wram_simp; exact hO₁, by wram_simp; omega, by wram_simp; omega,
    fun a ha => by wram_simp; rw [hmem₁ a ha, em₁],
    fun q hq e₁ e₂ => by wram_simp; exact hfr₁ q hq⟩

/-- **The coset `C_w`** (the routine `D.C`) on the frame at `pfr`, its data at `pctx`, the named
gluing at `pgw`, the answer at `pb` and the tuple at `pws`; result in `oc`. -/
def callC (D : TupData PF MO O) : Code .standard (32 + zoneD D) :=
  .seq (.op (.copy (bC D D.C.pfr) pfr)) <|
  .seq (.op (.copy (bC D D.C.pctx) pctx)) <|
  .seq (.op (.copy (bC D D.C.pgw) pgw)) <|
  .seq (.op (.copy (bC D D.C.pb) pb)) <|
  .seq (.op (.copy (bC D D.C.pws) pws)) <|
  .seq (.op (.copy (bC D D.C.env) env)) <|
  .seq (.op (.copy (bC D D.C.beta) beta)) <|
  .seq (.op (.copy (bC D D.C.half) half)) <|
  .seq (.op (.copy (bC D D.C.frontier) frontier)) <|
  .seq (D.C.code.rename (bC D)) <|
  .seq (.op (.copy oc (bC D D.C.res))) <|
  .op (.copy frontier (bC D D.C.frontier))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
/-- **The coset `C_w` on the word RAM** (`callC`). -/
theorem callC_exec {D : TupData PF MO O} (S : TupSpec PF MO O G G' D) {w : ℕ} (hw : 2 ≤ w)
    (x : Data (32 + zoneD D)) {fr : Step5CoFrame n n'} {ws : List (Vec n')} {Gw : CosetF n n'}
    {a : Ans n n'} {f : ℕ} (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hf : x.regs frontier = f) (henv : LatticeCoW.EnvAt G G' w x.mem (x.regs env) f)
    (hfr : Step5CoW.FrameAt G G' w x.mem (x.regs pfr) fr f)
    (hctx : CtxAt (LatticeCoW.hermiteOf O) G G' w x.mem (x.regs pctx) fr f)
    (hgw : CosetAt w x.mem (x.regs pgw) Gw f) (ha : OptCosetAt w x.mem (x.regs pb) a f)
    (hws : VecListAt w x.mem (x.regs pws) ws.get f) (hfit : Fits w (f + S.C.time w fr ws Gw a)) :
    ∃ y, ExecWithin w (callC D) x y (S.C.time w fr ws Gw a + 14) ∧
      OptCosetAt w y.mem (y.regs oc)
        (step5CoTupleCoset PF (LatticeCoW.hermiteOf O) G G' fr ws Gw a) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + S.C.time w fr ws Gw a ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      ∀ q : Fin (32 + zoneD D), q.val < 32 → q ≠ oc → q ≠ frontier → y.regs q = x.regs q := by
  have hnd := D.C.roles_nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hnd
  obtain ⟨⟨e₁, e₂, e₃, e₄, e₅, e₆, e₇, e₈, e₉⟩, ⟨e₁₀, e₁₁, e₁₂, e₁₃, e₁₄, e₁₅, e₁₆, e₁₇⟩,
    ⟨e₁₈, e₁₉, e₂₀, e₂₁, e₂₂, e₂₃, e₂₄⟩, ⟨e₂₅, e₂₆, e₂₇, e₂₈, e₂₉, e₃₀⟩, ⟨e₃₁, e₃₂, e₃₃, e₃₄, e₃₅⟩,
    ⟨e₃₆, e₃₇, e₃₈, e₃₉⟩, ⟨e₄₀, e₄₁, e₄₂⟩, ⟨e₄₃, e₄₄⟩, e₄₅⟩ := hnd
  have hinj := bC_injective D
  obtain ⟨P1, hP1⟩ : ∃ p, x.regs pfr = p := ⟨_, rfl⟩
  obtain ⟨P2, hP2⟩ : ∃ p, x.regs pctx = p := ⟨_, rfl⟩
  obtain ⟨P3, hP3⟩ : ∃ p, x.regs pgw = p := ⟨_, rfl⟩
  obtain ⟨P4, hP4⟩ : ∃ p, x.regs pb = p := ⟨_, rfl⟩
  obtain ⟨P5, hP5⟩ : ∃ p, x.regs pws = p := ⟨_, rfl⟩
  obtain ⟨P6, hP6⟩ : ∃ p, x.regs env = p := ⟨_, rfl⟩
  rw [hP1] at hfr
  rw [hP2] at hctx
  rw [hP3] at hgw
  rw [hP4] at ha
  rw [hP5] at hws
  rw [hP6] at henv
  unfold callC
  wram_exec [hP1, hP2, hP3, hP4, hP5, hP6, hbeta, hhalf, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have a₁ : x₁.regs (bC D D.C.pfr) = P1 := by subst hx₁; wram_simp
  have a₂ : x₁.regs (bC D D.C.pctx) = P2 := by subst hx₁; wram_simp
  have a₃ : x₁.regs (bC D D.C.pgw) = P3 := by subst hx₁; wram_simp
  have a₄ : x₁.regs (bC D D.C.pb) = P4 := by subst hx₁; wram_simp
  have a₅ : x₁.regs (bC D D.C.pws) = P5 := by subst hx₁; wram_simp
  have a₆ : x₁.regs (bC D D.C.env) = P6 := by subst hx₁; wram_simp
  have a₇ : x₁.regs (bC D D.C.beta) = radix w := by subst hx₁; wram_simp
  have a₈ : x₁.regs (bC D D.C.half) = w / 2 := by subst hx₁; wram_simp
  have a₉ : x₁.regs (bC D D.C.frontier) = f := by subst hx₁; wram_simp
  have g₁ : ∀ q : Fin (32 + zoneD D), q.val < 32 → x₁.regs q = x.regs q := by
    intro q hq
    have m₁ := bC_ne D D.C.pfr hq
    have m₂ := bC_ne D D.C.pctx hq
    have m₃ := bC_ne D D.C.pgw hq
    have m₄ := bC_ne D D.C.pb hq
    have m₅ := bC_ne D D.C.pws hq
    have m₆ := bC_ne D D.C.env hq
    have m₇ := bC_ne D D.C.beta hq
    have m₈ := bC_ne D D.C.half hq
    have m₉ := bC_ne D D.C.frontier hq
    subst hx₁; wram_simp
  wram_call ((S.C.exec (x₁.comap (bC D)) (fr := fr) (ws := ws) (Gw := Gw) (a := a) hw a₇ a₈ a₉
    (by show LatticeCoW.EnvAt G G' w x₁.mem (x₁.regs (bC D D.C.env)) f
        rw [a₆, em₁]; exact henv)
    (by show Step5CoW.FrameAt G G' w x₁.mem (x₁.regs (bC D D.C.pfr)) fr f
        rw [a₁, em₁]; exact hfr)
    (by show CtxAt (LatticeCoW.hermiteOf O) G G' w x₁.mem (x₁.regs (bC D D.C.pctx)) fr f
        rw [a₂, em₁]; exact hctx)
    (by show CosetAt w x₁.mem (x₁.regs (bC D D.C.pgw)) Gw f
        rw [a₃, em₁]; exact hgw)
    (by show OptCosetAt w x₁.mem (x₁.regs (bC D D.C.pb)) a f
        rw [a₄, em₁]; exact ha)
    (by show VecListAt w x₁.mem (x₁.regs (bC D D.C.pws)) ws.get f
        rw [a₅, em₁]; exact hws)
    (hfit.of_le (by omega))).rename (bC_injective D))
    with y₁ ⟨hO₁, hF0₁, hF1₁, hmem₁, -, hout₁⟩
  obtain ⟨PO, hPO⟩ : ∃ p, y₁.regs (bC D D.C.res) = p := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁r⟩ : ∃ F, y₁.regs (bC D D.C.frontier) = F := ⟨_, rfl⟩
  rw [hPO, hF₁r] at hO₁
  rw [hF₁r] at hF0₁ hF1₁
  have hfr₁ : ∀ q : Fin (32 + zoneD D), q.val < 32 → y₁.regs q = x.regs q :=
    fun q hq => (hout₁ q fun j => bC_ne D j hq).trans (g₁ q hq)
  wram_exec [hPO, hF₁r]
  refine ⟨by wram_simp; exact hO₁, by wram_simp; omega, by wram_simp; omega,
    fun a ha => by wram_simp; rw [hmem₁ a ha, em₁],
    fun q hq e₁ e₂ => by wram_simp; exact hfr₁ q hq⟩

/-- **Keeping the coset `C_w`** (`some C` at `oc`): the list at `pcs` is replaced by a copy with
`C` appended (`CSnocW`). -/
def callS (D : TupData PF MO O) : Code .standard (32 + zoneD D) :=
  .seq (.op (.bin .add tb oc one)) <| .seq (.op (.load tb tb)) <|
  .seq (.op (.copy (bS D CSnocW.pa) pcs)) <|
  .seq (.op (.copy (bS D CSnocW.pb) tb)) <|
  .seq (.op (.copy (bS D CSnocW.frontier) frontier)) <|
  .seq (CSnocW.program.rename (bS D)) <|
  .seq (.op (.copy pcs (bS D CSnocW.res))) <|
  .op (.copy frontier (bS D CSnocW.frontier))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
/-- **Keeping a coset on the word RAM** (`callS`). -/
theorem callS_exec (D : TupData PF MO O) {w : ℕ} (x : Data (32 + zoneD D))
    {l : List (CosetF n n')} {C : CosetF n n'} {f : ℕ} (hf : x.regs frontier = f)
    (hone : x.regs one = 1) (hoc : x.regs oc + 2 ≤ f)
    (hC : CosetAt w x.mem (x.mem (x.regs oc + 1)) C f)
    (hcs : CosetListAt w x.mem (x.regs pcs) l f) (hfit : Fits w (f + CSnocW.alloc l.length)) :
    ∃ y, ExecWithin w (callS D) x y (CSnocW.time l.length + 10) ∧
      CosetListAt w y.mem (y.regs pcs) (l ++ [C]) (y.regs frontier) ∧
      y.regs frontier = f + CSnocW.alloc l.length ∧ (∀ a < f, y.mem a = x.mem a) ∧
      ∀ q : Fin (32 + zoneD D), q.val < 32 → q ≠ pcs → q ≠ frontier → q ≠ tb →
        y.regs q = x.regs q := by
  obtain ⟨PO, hPO⟩ : ∃ p, x.regs oc = p := ⟨_, rfl⟩
  obtain ⟨PC, hPC⟩ : ∃ p, x.regs pcs = p := ⟨_, rfl⟩
  rw [hPO] at hoc hC
  obtain ⟨PG, hPG⟩ : ∃ p, x.mem (PO + 1) = p := ⟨_, rfl⟩
  rw [hPG] at hC
  rw [hPC] at hcs
  have f1 : Fits w (PO + 1) := hfit.of_le (by unfold CSnocW.alloc; omega)
  have hinj := bS_injective D
  unfold callS
  wram_exec [hPO, hPC, hPG, hone, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have a₁ : x₁.regs (bS D CSnocW.pa) = PC := by subst hx₁; wram_simp
  have a₂ : x₁.regs (bS D CSnocW.pb) = PG := by subst hx₁; wram_simp
  have a₃ : x₁.regs (bS D CSnocW.frontier) = f := by subst hx₁; wram_simp
  have g₁ : ∀ q : Fin (32 + zoneD D), q.val < 32 → q ≠ tb → x₁.regs q = x.regs q := by
    intro q hq hq'
    have m₁ := bS_ne D CSnocW.pa hq
    have m₂ := bS_ne D CSnocW.pb hq
    have m₃ := bS_ne D CSnocW.frontier hq
    subst hx₁; wram_simp
  wram_call (CSnocW.exec (x₁.comap (bS D)) (l := l) (C := C) (f := f) a₃
    (by show CosetListAt w x₁.mem (x₁.regs (bS D CSnocW.pa)) l f
        rw [a₁, em₁]; exact hcs)
    (by show CosetAt w x₁.mem (x₁.regs (bS D CSnocW.pb)) C f
        rw [a₂, em₁]; exact hC) hfit)
    renamed (bS_injective D) with y₁ ⟨⟨hres₁, hL₁, hF₁, hmem₁⟩, hout₁⟩
  obtain ⟨F₁, hF₁r⟩ : ∃ F, y₁.regs (bS D CSnocW.frontier) = F := ⟨_, rfl⟩
  have hres₁' : y₁.regs (bS D CSnocW.res) = f := hres₁
  rw [hF₁r] at hL₁ hF₁
  have hfr₁ : ∀ q : Fin (32 + zoneD D), q.val < 32 → q ≠ tb → y₁.regs q = x.regs q :=
    fun q hq hq' => (hout₁ q fun j => bS_ne D j hq).trans (g₁ q hq hq')
  wram_exec [hres₁', hF₁r]
  refine ⟨by wram_simp; exact hL₁, by wram_simp; exact hF₁,
    fun a ha => by wram_simp; rw [hmem₁ a ha, em₁],
    fun q hq e₁ e₂ e₃ => by wram_simp; exact hfr₁ q hq e₃⟩

/-- **The tuple loop** (`LoopW.program D.K`) on the frame at `pfr`, its data at `pctx`, the table
at `pmt`, the cursor `tt` and the kept cosets at `pcs`; outcome record in `res`. -/
def callL (D : TupData PF MO O) : Code .standard (32 + zoneD D) :=
  .seq (.op (.copy (bL D LoopW.pfr) pfr)) <|
  .seq (.op (.copy (bL D LoopW.pctx) pctx)) <|
  .seq (.op (.copy (bL D LoopW.pmt) pmt)) <|
  .seq (.op (.copy (bL D LoopW.tt) tt)) <|
  .seq (.op (.copy (bL D LoopW.pcs) pcs)) <|
  .seq (.op (.copy (bL D LoopW.env) env)) <|
  .seq (.op (.copy (bL D LoopW.beta) beta)) <|
  .seq (.op (.copy (bL D LoopW.half) half)) <|
  .seq (.op (.copy (bL D LoopW.frontier) frontier)) <|
  .seq ((LoopW.program D.K).rename (bL D)) <|
  .seq (.op (.copy res (bL D LoopW.res))) <|
  .op (.copy frontier (bL D LoopW.frontier))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
/-- **The tuple loop on the word RAM** (`callL`): the outcome record of
`step5CoTuples PF MO HO G G' fr Mt Cs` on the tuples from the cursor `t` on. -/
theorem callL_exec {D : TupData PF MO O} {R : CoRep n n'} (hR : Step5CoW.Compat R G G') {w : ℕ}
    (hw : 2 ≤ w) (x : Data (32 + zoneD D)) {fr : Step5CoFrame n n'} {Mt : Step5CoTable n n'}
    {Cs : List (CosetF n n')} {f t : ℕ} (hbeta : x.regs beta = radix w)
    (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (henv : LatticeCoW.EnvAt G G' w x.mem (x.regs env) f)
    (hfr : Step5CoW.FrameAt G G' w x.mem (x.regs pfr) fr f)
    (hctx : CtxAt (LatticeCoW.hermiteOf O) G G' w x.mem (x.regs pctx) fr f)
    (hmt : MTabAt G' w x.mem (x.regs pmt) fr Mt f)
    (hcs : CosetListAt w x.mem (x.regs pcs) Cs.reverse f) (htt : x.regs tt = t)
    (ht : t ≤ (jsF G' fr).length) (hfit : Fits w (f + LoopW.time D.K w G G' fr Mt Cs t)) :
    ∃ y, ExecWithin w (callL D) x y (LoopW.time D.K w G G' fr Mt Cs t + 12) ∧
      YieldAt R (Step5CoW.stateRep G G' (starRep (LatticeCoW.hermiteOf O) G G')) w y.mem
        (y.regs res) (step5CoTuples PF MO (LatticeCoW.hermiteOf O) G G' fr Mt Cs
          (((jsF G' fr).drop t).map (wsOf G' fr))) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + LoopW.time D.K w G G' fr Mt Cs t ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      ∀ q : Fin (32 + zoneD D), q.val < 32 → q ≠ res → q ≠ frontier → y.regs q = x.regs q := by
  have hinj := bL_injective D
  obtain ⟨P1, hP1⟩ : ∃ p, x.regs pfr = p := ⟨_, rfl⟩
  obtain ⟨P2, hP2⟩ : ∃ p, x.regs pctx = p := ⟨_, rfl⟩
  obtain ⟨P3, hP3⟩ : ∃ p, x.regs pmt = p := ⟨_, rfl⟩
  obtain ⟨P4, hP4⟩ : ∃ p, x.regs pcs = p := ⟨_, rfl⟩
  obtain ⟨P5, hP5⟩ : ∃ p, x.regs env = p := ⟨_, rfl⟩
  rw [hP1] at hfr
  rw [hP2] at hctx
  rw [hP3] at hmt
  rw [hP4] at hcs
  rw [hP5] at henv
  unfold callL
  wram_exec [hP1, hP2, hP3, hP4, hP5, htt, hbeta, hhalf, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have a₁ : x₁.regs (bL D LoopW.pfr) = P1 := by subst hx₁; wram_simp
  have a₂ : x₁.regs (bL D LoopW.pctx) = P2 := by subst hx₁; wram_simp
  have a₃ : x₁.regs (bL D LoopW.pmt) = P3 := by subst hx₁; wram_simp
  have a₄ : x₁.regs (bL D LoopW.tt) = t := by subst hx₁; wram_simp
  have a₅ : x₁.regs (bL D LoopW.pcs) = P4 := by subst hx₁; wram_simp
  have a₆ : x₁.regs (bL D LoopW.env) = P5 := by subst hx₁; wram_simp
  have a₇ : x₁.regs (bL D LoopW.beta) = radix w := by subst hx₁; wram_simp
  have a₈ : x₁.regs (bL D LoopW.half) = w / 2 := by subst hx₁; wram_simp
  have a₉ : x₁.regs (bL D LoopW.frontier) = f := by subst hx₁; wram_simp
  have g₁ : ∀ q : Fin (32 + zoneD D), q.val < 32 → x₁.regs q = x.regs q := by
    intro q hq
    have m₁ := bL_ne D LoopW.pfr hq
    have m₂ := bL_ne D LoopW.pctx hq
    have m₃ := bL_ne D LoopW.pmt hq
    have m₄ := bL_ne D LoopW.tt hq
    have m₅ := bL_ne D LoopW.pcs hq
    have m₆ := bL_ne D LoopW.env hq
    have m₇ := bL_ne D LoopW.beta hq
    have m₈ := bL_ne D LoopW.half hq
    have m₉ := bL_ne D LoopW.frontier hq
    subst hx₁; wram_simp
  wram_call (LoopW.exec D.K hR hw (x₁.comap (bL D)) (fr := fr) (Mt := Mt) (Cs := Cs) (f := f)
      (t := t) a₇ a₈ a₉
      (by show LatticeCoW.EnvAt G G' w x₁.mem (x₁.regs (bL D LoopW.env)) f
          rw [a₆, em₁]; exact henv)
      (by show Step5CoW.FrameAt G G' w x₁.mem (x₁.regs (bL D LoopW.pfr)) fr f
          rw [a₁, em₁]; exact hfr)
      (by show CtxAt (LatticeCoW.hermiteOf O) G G' w x₁.mem (x₁.regs (bL D LoopW.pctx)) fr f
          rw [a₂, em₁]; exact hctx)
      (by show MTabAt G' w x₁.mem (x₁.regs (bL D LoopW.pmt)) fr Mt f
          rw [a₃, em₁]; exact hmt)
      (by show CosetListAt w x₁.mem (x₁.regs (bL D LoopW.pcs)) Cs.reverse f
          rw [a₅, em₁]; exact hcs) a₄ ht hfit)
    renamed (bL_injective D) with y₁ ⟨⟨hY₁, hF0₁, hF1₁, hmem₁, -, -, -⟩, hout₁⟩
  obtain ⟨PO, hPO⟩ : ∃ p, y₁.regs (bL D LoopW.res) = p := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁r⟩ : ∃ F, y₁.regs (bL D LoopW.frontier) = F := ⟨_, rfl⟩
  have hY₁' : YieldAt R (Step5CoW.stateRep G G' (starRep (LatticeCoW.hermiteOf O) G G')) w y₁.mem
      PO (step5CoTuples PF MO (LatticeCoW.hermiteOf O) G G' fr Mt Cs
        (((jsF G' fr).drop t).map (wsOf G' fr))) F₁ := by
    have := hY₁; rw [← hPO, ← hF₁r]; exact this
  have hF0' : f ≤ F₁ := hF₁r ▸ hF0₁
  have hF1' : F₁ ≤ f + LoopW.time D.K w G G' fr Mt Cs t := hF₁r ▸ hF1₁
  have hfr₁ : ∀ q : Fin (32 + zoneD D), q.val < 32 → y₁.regs q = x.regs q :=
    fun q hq => (hout₁ q fun j => bL_ne D j hq).trans (g₁ q hq)
  wram_exec [hPO, hF₁r]
  refine ⟨by wram_simp; exact hY₁', by wram_simp; exact hF0', by wram_simp; exact hF1',
    fun a ha => by wram_simp; rw [hmem₁ a ha, em₁],
    fun q hq e₁ e₂ => by wram_simp; exact hfr₁ q hq⟩

/-- **Keeping `C_w` if nonempty** (`step5CoPush`): on `some C` at `oc`, `callS`. -/
def pushW (D : TupData PF MO O) : Code .standard (32 + zoneD D) := ram[
  ta ← *oc; if ta = one then [ ⟪callS D⟫ ] else [ tb ← zero ] ]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
/-- **Keeping `C_w` on the word RAM** (`pushW`): the list at `pcs` becomes the array of
`(step5CoPush o Cs).reverse`. -/
theorem pushW_exec (D : TupData PF MO O) {w : ℕ} (x : Data (32 + zoneD D))
    {o : Option (CosetF n n')} {Cs : List (CosetF n n')} {f : ℕ} (hf : x.regs frontier = f)
    (hone : x.regs one = 1) (hzero : x.regs zero = 0) (ho : OptCosetAt w x.mem (x.regs oc) o f)
    (hcs : CosetListAt w x.mem (x.regs pcs) Cs.reverse f)
    (hfit : Fits w (f + CSnocW.alloc Cs.length)) :
    ∃ y, ExecWithin w (pushW D) x y (CSnocW.time Cs.length + 20) ∧
      CosetListAt w y.mem (y.regs pcs) (step5CoPush o Cs).reverse (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + CSnocW.alloc Cs.length ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      ∀ q : Fin (32 + zoneD D), q.val < 32 → q ≠ pcs → q ≠ frontier → q ≠ ta → q ≠ tb →
        y.regs q = x.regs q := by
  obtain ⟨PO, hPO⟩ : ∃ p, x.regs oc = p := ⟨_, rfl⟩
  rw [hPO] at ho
  cases o with
  | none =>
    obtain ⟨-, h0⟩ := ho
    unfold pushW
    wram_exec [hPO, h0, hone, hzero]
    refine ⟨?_, by wram_simp; omega, by wram_simp; omega, fun a ha => by wram_simp,
      fun q hq e₁ e₂ e₃ e₄ => by wram_simp⟩
    wram_simp
    show CosetListAt w x.mem (x.regs pcs) Cs.reverse (x.regs frontier)
    rw [hf]; exact hcs
  | some C =>
    obtain ⟨hpo, h1, hC⟩ := ho
    unfold pushW
    wram_exec [hPO, h1, hone]
    refine WP.name fun x₁ hx₁ => ?_
    have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
    have x₁f : x₁.regs frontier = f := by subst hx₁; wram_simp [hf]
    have x₁one : x₁.regs one = 1 := by subst hx₁; wram_simp [hone]
    have x₁oc : x₁.regs oc = PO := by subst hx₁; wram_simp [hPO]
    have x₁cs : x₁.regs pcs = x.regs pcs := by subst hx₁; wram_simp
    have x₁r : ∀ q : Fin (32 + zoneD D), q ≠ ta → x₁.regs q = x.regs q := by
      intro q hq; subst hx₁; wram_simp
    obtain ⟨y₁, hy₁, hL₁, hF₁, hm₁, hr₁⟩ := callS_exec D x₁ (l := Cs.reverse) (C := C) (f := f)
      x₁f x₁one (by rw [x₁oc]; omega) (by rw [x₁oc, em₁]; exact hC)
      (by rw [x₁cs, em₁]; exact hcs) (by rw [List.length_reverse]; exact hfit)
    refine WP.of_execWithin hy₁ ?_
    refine ⟨by rw [List.length_reverse]; omega, ?_, by rw [hF₁]; omega,
      by rw [hF₁, List.length_reverse], fun a ha => by rw [hm₁ a ha, em₁],
      fun q hq e₁ e₂ e₃ e₄ => by rw [hr₁ q hq e₁ e₂ e₄, x₁r q e₃]⟩
    have : (step5CoPush (some C) Cs).reverse = Cs.reverse ++ [C] := by
      simp [step5CoPush]
    rw [this]
    exact hL₁

/-! ### Entering and resuming the tuple phase -/

/-- From `(l.drop t).map g = b :: rest`: the cursor is in range, the entries after it are `rest`,
and `|l| - |rest| = t + 1`. -/
theorem map_drop_eq_cons {α β : Type} {l : List α} {g : α → β} {t : ℕ} {b : β}
    {rest : List β} (h : (l.drop t).map g = b :: rest) :
    t < l.length ∧ (l.drop (t + 1)).map g = rest ∧ l.length - rest.length = t + 1 := by
  have hlen : l.length - t = rest.length + 1 := by
    have := congrArg List.length h
    simpa using this
  refine ⟨by omega, ?_, by omega⟩
  rw [← List.tail_drop, List.map_tail, h, List.tail_cons]

/-- **Entering the tuple phase**: the data of the frame, the table, the empty list of kept cosets,
and the tuple loop from the first tuple. -/
def enter (D : TupData PF MO O) : Code .standard (32 + zoneD D) := ram[
  one ← #1; zero ← #0; ⟪callX D⟫; ⟪callM D⟫; pcs ← frontier; *pcs ← zero;
  frontier ← frontier + one; tt ← #0; ⟪callL D⟫ ]

/-- **The instruction bound of `enter`**: the data of the frame, the table and the tuple loop from
the first tuple, with no coset kept. -/
def enterTime {D : TupData PF MO O} (S : TupSpec PF MO O G G' D) (w : ℕ)
    (fr : Step5CoFrame n n') (ans : Step5CoAnswers n n') : ℕ :=
  S.X.time w fr + S.M.time w fr ans +
    LoopW.time D.K w G G' fr (step5CoMTable PF MO (LatticeCoW.hermiteOf O) G G' fr ans) [] 0 + 60

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
/-- **Entering the tuple phase on the word RAM** (`enter`): the outcome record of
`step5CoLevels PF MO HO G G' fr ans []` (the table of the stored answers, then the tuple loop on
all candidate tuples). -/
theorem enter_exec {D : TupData PF MO O} (S : TupSpec PF MO O G G' D) {R : CoRep n n'}
    (hR : Step5CoW.Compat R G G') {w : ℕ} (x : Data (32 + zoneD D)) {f : ℕ}
    {fr : Step5CoFrame n n'} {ans : Step5CoAnswers n n'} (hw : 2 ≤ w)
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (henv : R.EnvAt.At w x.mem (x.regs env) () f)
    (hfr : Step5CoW.FrameAt G G' w x.mem (x.regs pfr) fr f)
    (hans : Step5CoW.AnsChainAt w x.mem (x.regs pans) ans f)
    (hfit : Fits w (f + enterTime S w fr ans)) :
    CitedRun w (enter D) x frontier [env, beta, half] f (enterTime S w fr ans) fun y =>
      YieldAt R (Step5CoW.stateRep G G' (starRep (LatticeCoW.hermiteOf O) G G')) w y.mem
        (y.regs res) (step5CoLevels PF MO (LatticeCoW.hermiteOf O) G G' fr ans [])
        (y.regs frontier) := by
  have henv' := hR.env henv
  have h1 : Fits w 1 := hfit.of_le (by unfold enterTime; omega)
  unfold CitedRun enter
  wram_exec
  refine WP.name fun x₀ hx₀ => ?_
  have em₀ : x₀.mem = x.mem := by subst hx₀; rfl
  have e₀ : ∀ q : Fin (32 + zoneD D), q ≠ one → q ≠ zero → x₀.regs q = x.regs q := by
    intro q h₁ h₂; subst hx₀; wram_simp
  have x₀one : x₀.regs one = 1 := by subst hx₀; wram_simp
  have x₀zero : x₀.regs zero = 0 := by subst hx₀; wram_simp
  have E₀ : ∀ q : Fin (32 + zoneD D), q.val ≤ 15 → x₀.regs q = x.regs q := fun q hq =>
    e₀ q (Fin.ne_of_val_ne (by simp; omega)) (Fin.ne_of_val_ne (by simp; omega))
  obtain ⟨y₁, hy₁, hX₁, hF0₁, hF1₁, hm₁, hr₁⟩ := callX_exec S hw x₀ (fr := fr) (f := f)
    (by rw [E₀ beta (by simp), hbeta]) (by rw [E₀ half (by simp), hhalf])
    (by rw [E₀ frontier (by simp), hf]) (by rw [E₀ env (by simp), em₀]; exact henv')
    (by rw [E₀ pfr (by simp), em₀]; exact hfr) (hfit.of_le (by unfold enterTime; omega))
  refine WP.of_execWithin hy₁ ?_
  wram_exec
  obtain ⟨F₁, hF₁⟩ : ∃ F, y₁.regs frontier = F := ⟨_, rfl⟩
  rw [hF₁] at hX₁ hF0₁ hF1₁
  have Y₁ : ∀ q : Fin (32 + zoneD D), q.val < 32 → q ≠ pctx → q ≠ frontier →
      y₁.regs q = x₀.regs q := hr₁
  have mm₁ : ∀ a < f, y₁.mem a = x.mem a := fun a ha => by rw [hm₁ a ha, em₀]
  obtain ⟨y₂, hy₂, hM₂, hF0₂, hF1₂, hm₂, hr₂⟩ := callM_exec S hw y₁ (fr := fr) (ans := ans)
    (f := F₁)
    (by rw [Y₁ beta (by simp) (by simp) (by simp), E₀ beta (by simp), hbeta])
    (by rw [Y₁ half (by simp) (by simp) (by simp), E₀ half (by simp), hhalf]) hF₁
    (by rw [Y₁ env (by simp) (by simp) (by simp), E₀ env (by simp)]
        exact (henv'.mono_mem mm₁).mono hF0₁)
    (by rw [Y₁ pfr (by simp) (by simp) (by simp), E₀ pfr (by simp)]
        exact (hfr.mono_mem mm₁).mono hF0₁)
    (by rw [Y₁ pans (by simp) (by simp) (by simp), E₀ pans (by simp)]
        exact Step5CoW.AnsChainAt.mono hF0₁ (Step5CoW.AnsChainAt.mono_mem mm₁ hans))
    (hfit.of_le (by unfold enterTime; omega))
  refine WP.of_execWithin hy₂ ?_
  obtain ⟨F₂, hF₂⟩ : ∃ F, y₂.regs frontier = F := ⟨_, rfl⟩
  rw [hF₂] at hM₂ hF0₂ hF1₂
  have Y₂ : ∀ q : Fin (32 + zoneD D), q.val < 32 → q ≠ pmt → q ≠ frontier →
      y₂.regs q = y₁.regs q := hr₂
  have y₂one : y₂.regs one = 1 := by
    rw [Y₂ one (by simp) (by simp) (by simp), Y₁ one (by simp) (by simp) (by simp), x₀one]
  have y₂zero : y₂.regs zero = 0 := by
    rw [Y₂ zero (by simp) (by simp) (by simp), Y₁ zero (by simp) (by simp) (by simp), x₀zero]
  have fF : Fits w (F₂ + 1) := hfit.of_le (by unfold enterTime; omega)
  wram_exec [hF₂, y₂one, y₂zero]
  refine WP.name fun y₃ hy₃ => ?_
  have m₃ : ∀ a, a ≠ F₂ → y₃.mem a = y₂.mem a := by intro a ha; subst hy₃; wram_simp
  have m₃F : y₃.mem F₂ = 0 := by subst hy₃; wram_simp
  have y₃pcs : y₃.regs pcs = F₂ := by subst hy₃; wram_simp
  have y₃fr : y₃.regs frontier = F₂ + 1 := by subst hy₃; wram_simp
  have y₃tt : y₃.regs tt = 0 := by subst hy₃; wram_simp
  have Y₃ : ∀ q : Fin (32 + zoneD D), q ≠ pcs → q ≠ frontier → q ≠ tt →
      y₃.regs q = y₂.regs q := by
    intro q h₁ h₂ h₃; subst hy₃; wram_simp
  have U : ∀ q : Fin (32 + zoneD D), q.val < 9 → q ≠ frontier → y₃.regs q = x.regs q := by
    intro q hq h₂
    rw [Y₃ q (Fin.ne_of_val_ne (by simp; omega)) h₂ (Fin.ne_of_val_ne (by simp; omega)),
      Y₂ q (by omega) (Fin.ne_of_val_ne (by simp; omega)) h₂,
      Y₁ q (by omega) (Fin.ne_of_val_ne (by simp; omega)) h₂, E₀ q (by omega)]
  have mm₂ : ∀ a < F₁, y₃.mem a = y₁.mem a := fun a ha => by
    rw [m₃ a (by omega), hm₂ a ha]
  have mm₃ : ∀ a < F₂, y₃.mem a = y₂.mem a := fun a ha => m₃ a (by omega)
  have mmf : ∀ a < f, y₃.mem a = x.mem a := fun a ha => by
    rw [mm₂ a (by omega), mm₁ a ha]
  have hcs₃ : CosetListAt w y₃.mem (y₃.regs pcs) ([] : List (CosetF n n')).reverse (F₂ + 1) := by
    rw [y₃pcs]
    exact ⟨by simp, by rw [m₃F]; simp, fun k hk => by simp at hk⟩
  obtain ⟨z, hz, hY, hzF0, hzF1, hzm, hzr⟩ := callL_exec (D := D) hR hw y₃ (fr := fr)
    (Mt := step5CoMTable PF MO (LatticeCoW.hermiteOf O) G G' fr ans) (Cs := []) (f := F₂ + 1)
    (t := 0) (by rw [U beta (by simp) (by simp), hbeta]) (by rw [U half (by simp) (by simp), hhalf])
    y₃fr (by rw [U env (by simp) (by simp)]; exact (henv'.mono_mem mmf).mono (by omega))
    (by rw [U pfr (by simp) (by simp)]; exact (hfr.mono_mem mmf).mono (by omega))
    (by rw [Y₃ pctx (by simp) (by simp) (by simp), Y₂ pctx (by simp) (by simp) (by simp)]
        exact (hX₁.mono_mem mm₂).mono (by omega))
    (by rw [Y₃ pmt (by simp) (by simp) (by simp)]; exact (hM₂.mono_mem mm₃).mono (by omega))
    hcs₃ y₃tt (Nat.zero_le _) (hfit.of_le (by unfold enterTime; omega))
  refine WP.of_execWithin hz ⟨by unfold enterTime; omega, ?_, by omega,
    by unfold enterTime; omega, fun a ha => by rw [hzm a (by omega), mmf a ha], ?_⟩
  · rw [step5CoLevels_nil, step5CoCandidates_eq]
    simpa using hY
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro i (rfl | rfl | rfl)
    · rw [hzr env (by simp) (by simp) (by simp), U env (by simp) (by simp)]
    · rw [hzr beta (by simp) (by simp) (by simp), U beta (by simp) (by simp)]
    · rw [hzr half (by simp) (by simp) (by simp), U half (by simp) (by simp)]

/-- **Resuming the tuple phase**: the fields of the state `star fr Mt Cs ws Gw rest`, the coset
`C_w` from the answer, `C_w` kept if nonempty, and the tuple loop from the next tuple. -/
def resume (D : TupData PF MO O) : Code .standard (32 + zoneD D) := ram[
  one ← #1; zero ← #0; pfr ← *pst;
  ta ← #1; ta ← pst + ta; pctx ← *ta; ta ← #2; ta ← pst + ta; pmt ← *ta;
  ta ← #3; ta ← pst + ta; tt ← *ta; ta ← #4; ta ← pst + ta; pcs ← *ta;
  ta ← #5; ta ← pst + ta; pgw ← *ta; ta ← #6; ta ← pst + ta; pws ← *ta;
  ⟪callC D⟫; ⟪pushW D⟫; tt ← tt + one; ⟪callL D⟫ ]

/-- **The instruction bound of `resume`**: on a state `star fr Mt Cs ws Gw rest` and an answer `a`,
the coset `C_w`, the copy of the kept cosets, and the tuple loop from the next tuple (of index
`|jsF G' fr| - |rest|`) with `C_w` kept if nonempty; `0` on the states of the level phase. -/
def resumeTime {D : TupData PF MO O} (S : TupSpec PF MO O G G' D) (w : ℕ) :
    Step5CoState n n' → Ans n n' → ℕ
  | .level _ _ _ _, _ => 0
  | .star fr Mt Cs ws Gw rest, a =>
    S.C.time w fr ws Gw a + CSnocW.time Cs.length + CSnocW.alloc Cs.length +
      LoopW.time D.K w G G' fr Mt
        (step5CoPush (step5CoTupleCoset PF (LatticeCoW.hermiteOf O) G G' fr ws Gw a) Cs)
        ((jsF G' fr).length - rest.length) + (jsF G' fr).length + 80

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
/-- **Resuming the tuple phase on the word RAM** (`resume`): the outcome record of
`step5CoResume PF MO HO G G' s a` for a state `s` of the tuple phase (`starRep`) and an answer
`a`. -/
theorem resume_exec {D : TupData PF MO O} (S : TupSpec PF MO O G G' D) {R : CoRep n n'}
    (hR : Step5CoW.Compat R G G') {w : ℕ} (x : Data (32 + zoneD D)) {f : ℕ}
    {s : Step5CoState n n'} {a : Ans n n'} (hw : 2 ≤ w) (hbeta : x.regs beta = radix w)
    (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (henv : R.EnvAt.At w x.mem (x.regs env) () f)
    (hs : (starRep (LatticeCoW.hermiteOf O) G G').At w x.mem (x.regs pst) s f)
    (ha : R.AnsAt.At w x.mem (x.regs pb) a f) (hfit : Fits w (f + resumeTime S w s a)) :
    CitedRun w (resume D) x frontier [env, beta, half] f (resumeTime S w s a) fun y =>
      YieldAt R (Step5CoW.stateRep G G' (starRep (LatticeCoW.hermiteOf O) G G')) w y.mem
        (y.regs res) (step5CoResume PF MO (LatticeCoW.hermiteOf O) G G' s a)
        (y.regs frontier) := by
  cases s with
  | level fr ans q rest => exact (hs : False).elim
  | star fr Mt Cs ws Gw rest =>
    have henv' := hR.env henv
    have ha' := hR.ans ha
    obtain ⟨P, hP⟩ : ∃ p, x.regs pst = p := ⟨_, rfl⟩
    have hs' : StarRecAt (LatticeCoW.hermiteOf O) G G' w x.mem P (.star fr Mt Cs ws Gw rest) f := by
      rw [← hP]; exact hs
    obtain ⟨hp, hfrS, hctxS, hmtS, hdrop, hcsS, hgwS, hwsS⟩ := hs'
    obtain ⟨T, hT⟩ : ∃ t, x.mem (P + 3) = t := ⟨_, rfl⟩
    rw [hT] at hdrop
    obtain ⟨htlt, hrest, hlen⟩ := map_drop_eq_cons hdrop
    set o := step5CoTupleCoset PF (LatticeCoW.hermiteOf O) G G' fr ws Gw a with ho_def
    have hRT : resumeTime S w (.star fr Mt Cs ws Gw rest) a = S.C.time w fr ws Gw a +
        CSnocW.time Cs.length + CSnocW.alloc Cs.length +
        LoopW.time D.K w G G' fr Mt (step5CoPush o Cs) (T + 1) + (jsF G' fr).length + 80 := by
      simp only [resumeTime]; rw [hlen]
    rw [hRT] at hfit ⊢
    have f6 : Fits w (P + 6) := hfit.of_le (by omega)
    have c6 : Fits w 6 := hfit.of_le (by omega)
    have fT : Fits w (T + 1) := hfit.of_le (by omega)
    unfold CitedRun resume
    wram_exec [hP, hT]
    refine WP.name fun x₁ hx₁ => ?_
    have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
    have x₁pfr : x₁.regs pfr = x.mem P := by subst hx₁; wram_simp
    have x₁pctx : x₁.regs pctx = x.mem (P + 1) := by subst hx₁; wram_simp
    have x₁pmt : x₁.regs pmt = x.mem (P + 2) := by subst hx₁; wram_simp
    have x₁tt : x₁.regs tt = T := by subst hx₁; wram_simp [hT]
    have x₁pcs : x₁.regs pcs = x.mem (P + 4) := by subst hx₁; wram_simp
    have x₁pgw : x₁.regs pgw = x.mem (P + 5) := by subst hx₁; wram_simp
    have x₁pws : x₁.regs pws = x.mem (P + 6) := by subst hx₁; wram_simp
    have x₁one : x₁.regs one = 1 := by subst hx₁; wram_simp
    have x₁zero : x₁.regs zero = 0 := by subst hx₁; wram_simp
    have E₁ : ∀ q : Fin (32 + zoneD D), q.val ≤ 8 → q ≠ pfr → x₁.regs q = x.regs q := by
      intro q hq h₁
      have n₁ : q ≠ one := Fin.ne_of_val_ne (by simp; omega)
      have n₂ : q ≠ zero := Fin.ne_of_val_ne (by simp; omega)
      have n₃ : q ≠ ta := Fin.ne_of_val_ne (by simp; omega)
      have n₄ : q ≠ pctx := Fin.ne_of_val_ne (by simp; omega)
      have n₅ : q ≠ pmt := Fin.ne_of_val_ne (by simp; omega)
      have n₆ : q ≠ tt := Fin.ne_of_val_ne (by simp; omega)
      have n₇ : q ≠ pcs := Fin.ne_of_val_ne (by simp; omega)
      have n₈ : q ≠ pgw := Fin.ne_of_val_ne (by simp; omega)
      have n₉ : q ≠ pws := Fin.ne_of_val_ne (by simp; omega)
      subst hx₁; wram_simp
    obtain ⟨y₁, hy₁, hO₁, hF0₁, hF1₁, hm₁, hr₁⟩ := callC_exec S hw x₁ (fr := fr) (ws := ws)
      (Gw := Gw) (a := a) (f := f) (by rw [E₁ beta (by simp) (by simp), hbeta])
      (by rw [E₁ half (by simp) (by simp), hhalf]) (by rw [E₁ frontier (by simp) (by simp), hf])
      (by rw [E₁ env (by simp) (by simp), em₁]; exact henv')
      (by rw [x₁pfr, em₁]; exact hfrS) (by rw [x₁pctx, em₁]; exact hctxS)
      (by rw [x₁pgw, em₁]; exact hgwS) (by rw [E₁ pb (by simp) (by simp), em₁]; exact ha')
      (by rw [x₁pws, em₁]; exact hwsS) (hfit.of_le (by omega))
    refine WP.of_execWithin hy₁ ?_
    wram_exec
    obtain ⟨F₁, hF₁⟩ : ∃ F, y₁.regs frontier = F := ⟨_, rfl⟩
    rw [hF₁] at hO₁ hF0₁ hF1₁
    have Y₁ : ∀ q : Fin (32 + zoneD D), q.val < 32 → q ≠ oc → q ≠ frontier →
        y₁.regs q = x₁.regs q := hr₁
    have mm₁ : ∀ c < f, y₁.mem c = x.mem c := fun c hc => by rw [hm₁ c hc, em₁]
    obtain ⟨y₂, hy₂, hL₂, hF0₂, hF1₂, hm₂, hr₂⟩ := pushW_exec D y₁ (o := o) (Cs := Cs) (f := F₁)
      hF₁ (by rw [Y₁ one (by simp) (by simp) (by simp), x₁one])
      (by rw [Y₁ zero (by simp) (by simp) (by simp), x₁zero]) hO₁
      (by rw [Y₁ pcs (by simp) (by simp) (by simp), x₁pcs]
          exact (hcsS.mono_mem mm₁).mono hF0₁) (hfit.of_le (by omega))
    refine WP.of_execWithin hy₂ ?_
    obtain ⟨F₂, hF₂⟩ : ∃ F, y₂.regs frontier = F := ⟨_, rfl⟩
    rw [hF₂] at hL₂ hF0₂ hF1₂
    have Y₂ : ∀ q : Fin (32 + zoneD D), q.val < 32 → q ≠ pcs → q ≠ frontier → q ≠ ta → q ≠ tb →
        y₂.regs q = y₁.regs q := hr₂
    have y₂tt : y₂.regs tt = T := by
      rw [Y₂ tt (by simp) (by simp) (by simp) (by simp) (by simp),
        Y₁ tt (by simp) (by simp) (by simp), x₁tt]
    have y₂one : y₂.regs one = 1 := by
      rw [Y₂ one (by simp) (by simp) (by simp) (by simp) (by simp),
        Y₁ one (by simp) (by simp) (by simp), x₁one]
    wram_exec [y₂tt, y₂one]
    refine WP.name fun y₃ hy₃ => ?_
    have em₃ : y₃.mem = y₂.mem := by subst hy₃; rfl
    have y₃tt : y₃.regs tt = T + 1 := by subst hy₃; wram_simp
    have Y₃ : ∀ q : Fin (32 + zoneD D), q ≠ tt → y₃.regs q = y₂.regs q := by
      intro q h; subst hy₃; wram_simp
    have U : ∀ q : Fin (32 + zoneD D), q.val ≤ 8 → q ≠ pfr → q ≠ frontier →
        y₃.regs q = x.regs q := by
      intro q hq h₁ h₂
      rw [Y₃ q (Fin.ne_of_val_ne (by simp; omega)),
        Y₂ q (by omega) (Fin.ne_of_val_ne (by simp; omega)) h₂ (Fin.ne_of_val_ne (by simp; omega))
          (Fin.ne_of_val_ne (by simp; omega)),
        Y₁ q (by omega) (Fin.ne_of_val_ne (by simp; omega)) h₂, E₁ q hq h₁]
    have mm₂ : ∀ c < F₁, y₃.mem c = y₁.mem c := fun c hc => by rw [em₃, hm₂ c hc]
    have mmf : ∀ c < f, y₃.mem c = x.mem c := fun c hc => by rw [mm₂ c (by omega), mm₁ c hc]
    have K₃ : ∀ q : Fin (32 + zoneD D), q.val < 32 → q ≠ oc → q ≠ frontier → q ≠ pcs →
        q ≠ ta → q ≠ tb → q ≠ tt → y₃.regs q = x₁.regs q := by
      intro q hq h₁ h₂ h₃ h₄ h₅ h₆
      rw [Y₃ q h₆, Y₂ q hq h₃ h₂ h₄ h₅, Y₁ q hq h₁ h₂]
    obtain ⟨z, hz, hY, hzF0, hzF1, hzm, hzr⟩ := callL_exec (D := D) hR hw y₃ (fr := fr)
      (Mt := Mt) (Cs := step5CoPush o Cs) (f := F₂) (t := T + 1)
      (by rw [U beta (by simp) (by simp) (by simp), hbeta])
      (by rw [U half (by simp) (by simp) (by simp), hhalf])
      (by rw [Y₃ frontier (by simp), hF₂])
      (by rw [U env (by simp) (by simp) (by simp)]; exact (henv'.mono_mem mmf).mono (by omega))
      (by rw [K₃ pfr (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp),
            x₁pfr]
          exact (hfrS.mono_mem mmf).mono (by omega))
      (by rw [K₃ pctx (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp),
            x₁pctx]
          exact (hctxS.mono_mem mmf).mono (by omega))
      (by rw [K₃ pmt (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp),
            x₁pmt]
          exact (hmtS.mono_mem mmf).mono (by omega))
      (by rw [Y₃ pcs (by simp), em₃]; exact hL₂) y₃tt (by omega) (hfit.of_le (by omega))
    refine WP.of_execWithin hz ⟨by omega, ?_, by omega, by omega,
      fun c hc => by rw [hzm c (by omega), mmf c hc], ?_⟩
    · rw [step5CoResume_star, ← hrest]
      exact hY
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro i (rfl | rfl | rfl)
      · rw [hzr env (by simp) (by simp) (by simp), U env (by simp) (by simp) (by simp)]
      · rw [hzr beta (by simp) (by simp) (by simp), U beta (by simp) (by simp) (by simp)]
      · rw [hzr half (by simp) (by simp) (by simp), U half (by simp) (by simp) (by simp)]

/-- The roles of the tuple phase are distinct. -/
theorem roles_nodup (D : TupData PF MO O) :
    [(pfr : Fin (32 + zoneD D)), pans, pst, pb, env, beta, half, frontier, res].Nodup := by
  simp [List.nodup_cons, Fin.ext_iff]

end TopW

/-! ### The tuple code and the Step 5 transitions -/

section Final

variable {PF : PointFilter} {MO : MembershipOracle} {O : SquareHNFOracle}
  {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ}

/-- **The tuple phase of Step 5 on the word RAM** (`Step5CoW.TupleCode`): the programs
`TopW.enter D` and `TopW.resume D` (functions of the code part `D` alone), the first-order states
`starRep`, the bounds `TopW.enterTime S` and `TopW.resumeTime S`, and the contracts
`TopW.enter_exec`, `TopW.resume_exec` (exact refinement of `step5CoLevels … []` and
`step5CoResume` on the states of the tuple phase). -/
def tupleCodeOf {D : TupData PF MO O} {R : CoRep n n'} (hR : Step5CoW.Compat R G G')
    (S : TupSpec PF MO O G G' D) : Step5CoW.TupleCode R PF MO (LatticeCoW.hermiteOf O) G G' where
  StarAt := starRep (LatticeCoW.hermiteOf O) G G'
  r := 32 + TopW.zoneD D
  enterCode := TopW.enter D
  resumeCode := TopW.resume D
  pfr := TopW.pfr
  pans := TopW.pans
  pst := TopW.pst
  pb := TopW.pb
  env := TopW.env
  beta := TopW.beta
  half := TopW.half
  frontier := TopW.frontier
  res := TopW.res
  roles_nodup := TopW.roles_nodup D
  enterTime := TopW.enterTime S
  resumeTime := TopW.resumeTime S
  exec_enter := by
    intro w x f fr ans hw hbeta hhalf hf henv hfr hans hfit
    exact TopW.enter_exec S hR x hw hbeta hhalf hf henv hfr hans hfit
  exec_resume := by
    intro w x f s a hw hbeta hhalf hf henv hs ha hfit
    exact TopW.resume_exec S hR x hw hbeta hhalf hf henv hs ha hfit

/-- **Step 5 of `Shell_D` on the word RAM** (`TransitionCode` of `step5Co PF MO HO G G'`, for
`HO = LatticeCoW.hermiteOf O`): the frame, the greedy pivots and the level comparisons
(`Step5TriplesW.triplesCode`), and the tuple phase `tupleCodeOf hR S`. -/
def transitionCode {D : TupData PF MO O} {R : CoRep n n'} (hR : Step5CoW.Compat R G G')
    (S : TupSpec PF MO O G G' D) :
    TransitionCode R (step5Co PF MO (LatticeCoW.hermiteOf O) G G') :=
  Step5TriplesW.transitionCode hR (tupleCodeOf hR S)

/-- **Step 5 for the shared representations** `LatticeCoW.coRep G G'`. -/
def coRepTransitionCode {D : TupData PF MO O} (S : TupSpec PF MO O G G' D) :
    TransitionCode (LatticeCoW.coRep G G') (step5Co PF MO (LatticeCoW.hermiteOf O) G G') :=
  Step5TriplesW.coRepTransitionCode (tupleCodeOf (Step5CoW.compat_coRep G G') S)

/-- **The codes of Steps 4 and 5 for the shell step** (`ShellCoW.SubCodes`), with Step 5 given by
`transitionCode hR S`. -/
def subCodes {D : TupData PF MO O} {R : CoRep n n'} {SO : ShrunkSubspaceOracle}
    {c4 : StepCo (Machine.Step4Args n n') n n'} (T4 : TransitionCode R c4)
    (arg4 : ∀ {w : ℕ} {m : ℕ → ℕ} {p f d : ℕ} {X : List (Vec n)} {ρ : ℚ} {X' : List (Vec n')}
      {ρ' : ℚ} {W : List (Vec n)} {W' : List (Vec n')},
      branchF SO (LatticeCoW.hermiteOf O) d G G' X X' ρ ρ' = .cut4 W W' →
      ShellCoW.Step4ArgAt w m p (d, X, X', W, W') f → T4.ArgAt.At w m p (d, X, X', W, W') f)
    (hR : Step5CoW.Compat R G G') (S : TupSpec PF MO O G G' D) :
    ShellCoW.SubCodes R O SO G G' c4 (step5Co PF MO (LatticeCoW.hermiteOf O) G G') :=
  Step5CoW.subCodes T4 arg4 hR (Step5CoW.PrepW.prepCodeOf (Step5TriplesW.triplesCode G G'))
    (tupleCodeOf hR S)

/-- The Step 5 code of `subCodes` is `transitionCode hR S`. -/
theorem subCodes_T5 {D : TupData PF MO O} {R : CoRep n n'} {SO : ShrunkSubspaceOracle}
    {c4 : StepCo (Machine.Step4Args n n') n n'} (T4 : TransitionCode R c4)
    (arg4 : ∀ {w : ℕ} {m : ℕ → ℕ} {p f d : ℕ} {X : List (Vec n)} {ρ : ℚ} {X' : List (Vec n')}
      {ρ' : ℚ} {W : List (Vec n)} {W' : List (Vec n')},
      branchF SO (LatticeCoW.hermiteOf O) d G G' X X' ρ ρ' = .cut4 W W' →
      ShellCoW.Step4ArgAt w m p (d, X, X', W, W') f → T4.ArgAt.At w m p (d, X, X', W, W') f)
    (hR : Step5CoW.Compat R G G') (S : TupSpec PF MO O G G' D) :
    (subCodes (SO := SO) T4 arg4 hR S).T5 = transitionCode hR S :=
  rfl

/-! ### Instance independence -/

/-- **The code part of the tuple phase** with code part `D` (`TopLevelW.TupleData`): the programs
`TopW.enter D`, `TopW.resume D` and the roles. It depends on `D` only. -/
def tupleDataOf (D : TupData PF MO O) : TopLevelW.TupleData :=
  ⟨32 + TopW.zoneD D, TopW.enter D, TopW.resume D, TopW.pfr, TopW.pans, TopW.pst, TopW.pb,
    TopW.env, TopW.beta, TopW.half, TopW.frontier, TopW.res, TopW.roles_nodup D⟩

/-- **The tuple code does not depend on the instance** beyond its code part: the code part
`TopLevelW.tupleData` of `tupleCodeOf hR S` is `tupleDataOf D`, the same term for every instance
`G`, `G'`, every representation `R` and every contract `S` (proof `rfl`). -/
theorem tupleData_tupleCodeOf {D : TupData PF MO O} {R : CoRep n n'}
    (hR : Step5CoW.Compat R G G') (S : TupSpec PF MO O G G' D) :
    TopLevelW.tupleData (tupleCodeOf hR S) = tupleDataOf D :=
  rfl

/-- **The Step 5 transitions do not depend on the instance** beyond `D`: the code part of
`transitionCode hR S` is that of the reference code with `tupleDataOf D`
(`TopLevelW.codeData_step5`). -/
theorem codeData_transitionCode {D : TupData PF MO O} {R : CoRep n n'}
    (hR : Step5CoW.Compat R G G') (S : TupSpec PF MO O G G' D) :
    TopLevelW.codeData (transitionCode hR S) =
      TopLevelW.codeData (Step5TriplesW.transitionCode TopLevelW.refRep_compat5
        (TopLevelW.refTuple PF MO (LatticeCoW.hermiteOf O) (tupleDataOf D))) :=
  TopLevelW.codeData_step5 hR (tupleCodeOf hR S)

end Final

end Step5TuplesW

end SingleExponentialLIP.WordRAM
