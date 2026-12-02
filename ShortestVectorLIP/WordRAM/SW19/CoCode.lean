import ShortestVectorLIP.WordRAM.SW19.CoDispatch
import ShortestVectorLIP.Algorithm.CanonSW19

/-!
# [SW19, Theorem 17] on the word RAM: the contract `CanonLabelingCode` (M9, W6)

The canonical labeling of [SW19] is the fuel recursion of the one step function `sw19Step O` at
the request `.obj N X (ρ, S)` (`Algorithm/CanonSW19.lean`). The one coroutine `sw19Co P₀ … P₅`
computes the step (`sw19Co_computes`), its transition code `Disp.code F`
(`WordRAM/SW19/CoDispatch.lean`) runs on the generic driver (`WordRAM/Machine/GDriver.lean`), and
this file wraps the driver into the contract `CanonLabelingCode (sw19OracleOf O)` of
`WordRAM/OracleContracts.lean`. It is parametric in the transitions `F` of the six procedures. It
proves no numbered statement of [SW19] or of the paper.

## The program (`Sw19CodeW.program D`, for the code part `D` of the transition code)

Registers `Fin (14 + D.r + 13)`: the driver in the prefix bank `dk D` (`Fin.castLE`), then the roles
of the contract (`pX, pRho, pS, beta, half, frontier, resRep, resGens`) and five scratch registers.

* **Setup** (`setup`), at the frontier `f`: the default answer `sw19Ans₀` (the coset node of
  `(1, [])` over `Fin 0`: `[1, f+3, f+3, 0]` at `f`), the coset node `[1, →ρ, →S]` of `ρ⟨S⟩` at
  `f + 4`, the request record `[5, N, →X, f + 4]` of `.obj N X (ρ, S)` at `f + 7` (`N` is the first
  cell of `ρ`), and the initial configuration of the driver: empty stack, the request with the
  **fuel `2^w - 1`**, `pnone = f`, the frontier `f + 11`, `radix w` and `w / 2` in its bank.
* The driver of the reference transition code with the code part `D`
  (`GMachineDriver.program_eq_codeData`).
* **Epilogue**: the representative and the generators of the answer (cells `1`, `2` of its coset
  node) into `resRep`, `resGens`.

**The fuel.** The word RAM cannot afford to compute the potential `potObj N X` (a recursion over
`X`), so the driver runs with the largest word `2^w - 1` as fuel. Any fuel above the potential gives
the same answer (`fuelRec_sw19Step`), and `2^w - 1 ≥ potObj N X + 1 = sw19Fuel N X` as soon as the
time bound, which fits a word, is at least `sw19Fuel N X`. The number of executed calls does not
grow with the fuel beyond the potential (`sw19Nodes_le`), so the cost bound of stage W7 is uniform.

## Main results

* `Sw19CodeW.exec` (**hypothesis-free**): with `sw19Fuel N X < 2^w`, the program writes
  `(sw19OracleOf O).run X ρ S` within `codeTime F w X ρ S` instructions (the driver's time with the
  gas `2 · execNodes` at the fuel `2^w - 1`, plus `sw19Codeκ = 80`).
* `Sw19Cert F`: **what stage W7 must supply**: a constant `c ≥ 2` with
  `sw19Fuel N X ≤ citedExpPolyBound c N s` and `codeTime F w X ρ S ≤ citedExpPolyBound c N s` for
  `s = N + hfObjSize X + |S|` (whenever `2 ≤ w` and `sw19Fuel N X < 2^w`). W7 obtains the second
  from `GMachineDriver.time_init_nodes_le_of_exec` (a uniform bound on the executed start and resume
  times of `Disp.code F`, i.e. on `(F.trans i).startTime + dispκ` and
  `(F.trans i).resumeTime + dispκ`, along `GMachine.ExecStart`, `ExecResume`) and the node count
  `execNodes ≤ potObj N X` (`execNodes_eq_sw19Nodes` from the calls lemmas of the procedures,
  then `sw19Nodes_le` at the fuel `2^w - 1 > potObj N X`, and `potObj_le_citedExpPolyBound`).
* **`sw19CodeOf F H : CanonLabelingCode (sw19OracleOf O)`**, and `sw19Code F H` for
  `O = schreierSimsOracle` (`CanonLabelingCode sw19Oracle`).
* `sw19CodeOf_code` (proof `rfl`): **one fixed program**, `program (Disp.code F).codeData`, which
  mentions only the code part of the transition code (`Disp.codeData_code`: the six programs and
  their register counts).
-/

namespace ShortestVectorLIP.WordRAM.SW19W

open Cslib.WordRAM Cslib.WordRAM.Multiword Algorithm Algorithm.SW19

namespace Sw19CodeW

/-! ### Registers -/

/-- Input: a pointer to the object `X` (kept). -/
abbrev pX {z : ℕ} : Fin (z + 13) := ⟨z, by omega⟩
/-- Input: a pointer to `ρ` (kept). -/
abbrev pRho {z : ℕ} : Fin (z + 13) := ⟨z + 1, by omega⟩
/-- Input: a pointer to `S` (kept). -/
abbrev pS {z : ℕ} : Fin (z + 13) := ⟨z + 2, by omega⟩
/-- Holds `radix w` (kept). -/
abbrev beta {z : ℕ} : Fin (z + 13) := ⟨z + 3, by omega⟩
/-- Holds `w / 2` (kept). -/
abbrev half {z : ℕ} : Fin (z + 13) := ⟨z + 4, by omega⟩
/-- The first free address. -/
abbrev frontier {z : ℕ} : Fin (z + 13) := ⟨z + 5, by omega⟩
/-- Output: a pointer to the representative of the canonical labeling coset. -/
abbrev resRep {z : ℕ} : Fin (z + 13) := ⟨z + 6, by omega⟩
/-- Output: a pointer to its generators. -/
abbrev resGens {z : ℕ} : Fin (z + 13) := ⟨z + 7, by omega⟩
/-- Constant zero. -/
abbrev c0 {z : ℕ} : Fin (z + 13) := ⟨z + 8, by omega⟩
/-- Constant one. -/
abbrev c1 {z : ℕ} : Fin (z + 13) := ⟨z + 9, by omega⟩
/-- Scratch: addresses. -/
abbrev tt {z : ℕ} : Fin (z + 13) := ⟨z + 10, by omega⟩
/-- Scratch: values. -/
abbrev vv {z : ℕ} : Fin (z + 13) := ⟨z + 11, by omega⟩
/-- Scratch: the degree `N`. -/
abbrev nn {z : ℕ} : Fin (z + 13) := ⟨z + 12, by omega⟩

/-- The bank of the driver: the registers `0, …, 14 + D.r - 1`. -/
def dk (D : GCodeData) : Fin (14 + D.r) → Fin (14 + D.r + 13) :=
  Fin.castLE (by omega)

theorem dk_injective (D : GCodeData) : (dk D).Injective :=
  Fin.castLE_injective _

theorem dk_ne (D : GCodeData) (i : Fin (14 + D.r)) {q : Fin (14 + D.r + 13)}
    (hq : 14 + D.r ≤ (q : ℕ)) : dk D i ≠ q := fun e => by
  have h₁ := congrArg Fin.val e
  simp only [dk, Fin.val_castLE] at h₁
  have := i.2
  omega

/-! ### The program -/

/-- **The setup**: the default answer at `f`, the coset node of `ρ⟨S⟩` at `f + 4`, the request
record at `f + 7`, the fuel `2^w - 1`, and the initial configuration of the driver. -/
def setup (D : GCodeData) : Code .standard (14 + D.r + 13) :=
  .seq (ram[ c0 ← #0; c1 ← #1; nn ← *pRho;
    *frontier ← c1; tt ← frontier + c1; vv ← tt + c1; vv ← vv + c1; *tt ← vv;
    tt ← tt + c1; *tt ← vv; tt ← tt + c1; *tt ← c0;
    tt ← tt + c1; *tt ← c1; vv ← tt; tt ← tt + c1; *tt ← pRho; tt ← tt + c1; *tt ← pS;
    tt ← tt + c1; resRep ← #5; *tt ← resRep; resGens ← tt; tt ← tt + c1; *tt ← nn;
    tt ← tt + c1; *tt ← pX; tt ← tt + c1; *tt ← vv; tt ← tt + c1;
    vv ← width%; vv ← vv - c1; vv ← c1 <<< vv; vv ← vv - c1; vv ← vv + vv; vv ← vv + c1 ]) <|
  .seq (.op (.copy (dk D GMachineDriver.sp) c0)) <|
  .seq (.op (.copy (dk D GMachineDriver.tag) c0)) <|
  .seq (.op (.copy (dk D GMachineDriver.fuel) vv)) <|
  .seq (.op (.copy (dk D GMachineDriver.ptr) resGens)) <|
  .seq (.op (.copy (dk D GMachineDriver.pnone) frontier)) <|
  .seq (.op (.copy (dk D GMachineDriver.frontier) tt)) <|
  .seq (.op (.copy (dk D (GMachineDriver.bank D.env)) frontier)) <|
  .seq (.op (.copy (dk D (GMachineDriver.bank D.beta)) beta)) <|
  .op (.copy (dk D (GMachineDriver.bank D.half)) half)

/-- **The epilogue**: the representative and the generators of the answer of the driver, and its
frontier. -/
def epilogue (D : GCodeData) : Code .standard (14 + D.r + 13) :=
  .seq (.op (.copy tt (dk D GMachineDriver.ptr))) <|
  .seq (.op (.copy frontier (dk D GMachineDriver.frontier))) <|
  ram[ tt ← tt + c1; resRep ← *tt; tt ← tt + c1; resGens ← *tt ]

/-- **The program of [SW19]** for the code part `D`: the setup, the driver of the reference
transition code with the code part `D`, and the epilogue. It mentions only `D`. -/
def program (D : GCodeData) : Code .standard (14 + D.r + 13) :=
  .seq (setup D) <|
  .seq ((GMachineDriver.program (GMachineDriver.gRefCode D)).rename (dk D)) (epilogue D)

/-- The register roles of the contract are distinct. -/
theorem roles_nodup (D : GCodeData) :
    ([pX, pRho, pS, beta, half, frontier, resRep, resGens] :
      List (Fin (14 + D.r + 13))).Nodup := by
  simp

/-! ### The time -/

/-- The instructions of the setup and the epilogue, at most. -/
def sw19Codeκ : ℕ := 80

variable {O : MembershipOracle} {P₀ : ProcCo O 0} {P₁ : ProcCo O 1} {P₂ : ProcCo O 2}
  {P₃ : ProcCo O 3} {P₄ : ProcCo O 4} {P₅ : ProcCo O 5}

/-- **The instruction bound of the program** on `(X, ρ⟨S⟩)` at width `w`: the driver's time with
the gas `2 · execNodes` (twice the executed calls) from the request with the fuel `2^w - 1`, plus
`sw19Codeκ`. -/
def codeTime (F : DispFam P₀ P₁ P₂ P₃ P₄ P₅) (w : ℕ) {N : ℕ} (X : HFObj N)
    (ρ : Equiv.Perm (Fin N)) (S : List (Equiv.Perm (Fin N))) : ℕ :=
  GMachineDriver.time (Disp.code F) sw19Ans₀ w
      (2 * GMachine.execNodes (sw19Co P₀ P₁ P₂ P₃ P₄ P₅) sw19Ans₀ (sw19CoBound P₀ P₁ P₂ P₃ P₄ P₅)
        (sw19Step O) (2 ^ w - 1) (.obj N X (ρ, S)))
      (GMachine.Config.init (2 ^ w - 1) (.obj N X (ρ, S))) + sw19Codeκ

/-- The code part of the transition code of the one coroutine. -/
abbrev codeD (F : DispFam P₀ P₁ P₂ P₃ P₄ P₅) : GCodeData :=
  (Disp.code F).codeData

/-! ### The answer -/

/-- **The answer of the recursion with any fuel above the potential** is the canonical labeling
coset of the oracle, over `Fin N`. -/
theorem fuelRec_obj_eq (O : MembershipOracle) {N k : ℕ} (X : HFObj N) (ρ : Equiv.Perm (Fin N))
    (S : List (Equiv.Perm (Fin N))) (hk : sw19Fuel N X ≤ k) :
    GMachine.fuelRec sw19Ans₀ (sw19Step O) k (.obj N X (ρ, S)) =
      ⟨N, (sw19OracleOf O).run X ρ S⟩ := by
  have hk' : reqPot (.obj N X (ρ, S)) < k := by
    show potObj N X < k
    unfold sw19Fuel at hk
    omega
  rw [fuelRec_sw19Step O k (.obj N X (ρ, S)) trivial hk',
    ← fuelRec_sw19Step O (sw19Fuel N X) (.obj N X (ρ, S)) trivial (Nat.lt_succ_self _),
    sw19OracleOf_run_eq]
  show GMachine.fuelRec sw19Ans₀ (sw19Step O) (potObj N X + 1) (.obj N X (ρ, S)) =
    ⟨N, (GMachine.fuelRec sw19Ans₀ (sw19Step O) (potObj N X + 1) (.obj N X (ρ, S))).get N⟩
  rw [GMachine.fuelRec_succ]
  show (⟨N, _⟩ : Ans) = ⟨N, Ans.get ⟨N, _⟩ N⟩
  rw [Ans.get_mk]

/-! ### The contract -/

set_option maxHeartbeats 4000000 in
/-- **[SW19, Theorem 17] on the word RAM** (hypothesis-free form). With pointers to an object `X`
(`HFObjAt`), to `ρ` (`PermAt`) and to `S` (`PermListAt`) below the frontier `f`, `radix w` and
`w / 2` in `beta`, `half`, the potential below `2^w - 1` (`sw19Fuel N X < 2^w`) and
`f + codeTime F w X ρ S` fitting a word, the program puts in `resRep`, `resGens` the representative
and the generators of `(sw19OracleOf O).run X ρ S`, within `codeTime F w X ρ S` instructions. -/
theorem exec (F : DispFam P₀ P₁ P₂ P₃ P₄ P₅) {w : ℕ} (x : Data (14 + (codeD F).r + 13))
    {N f : ℕ} {X : HFObj N} {ρ : Equiv.Perm (Fin N)} {S : List (Equiv.Perm (Fin N))} (hw : 2 ≤ w)
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hX : HFObjAt w x.mem (x.regs pX) X f) (hρ : PermAt w x.mem (x.regs pRho) ρ f)
    (hS : PermListAt w x.mem (x.regs pS) S f) (hpot : sw19Fuel N X < 2 ^ w)
    (hfit : Fits w (f + codeTime F w X ρ S)) :
    CitedRun w (program (codeD F)) x frontier [pX, pRho, pS, beta, half] f
      (codeTime F w X ρ S)
      fun y => PermAt w y.mem (y.regs resRep) ((sw19OracleOf O).run X ρ S).1 (y.regs frontier) ∧
        PermListAt w y.mem (y.regs resGens) ((sw19OracleOf O).run X ρ S).2 (y.regs frontier) := by
  set k := 2 ^ w - 1 with hkdef
  set r : Req := .obj N X (ρ, S) with hr
  set gas := 2 * GMachine.execNodes (sw19Co P₀ P₁ P₂ P₃ P₄ P₅) sw19Ans₀
    (sw19CoBound P₀ P₁ P₂ P₃ P₄ P₅) (sw19Step O) k r with hgas
  set cfg : GMachine.Config (sw19Co P₀ P₁ P₂ P₃ P₄ P₅).σ Req Ans := GMachine.Config.init k r
    with hcfg
  have hrun : gMachineRun (sw19Co P₀ P₁ P₂ P₃ P₄ P₅) sw19Ans₀ gas cfg =
      some ⟨N, (sw19OracleOf O).run X ρ S⟩ := by
    rw [GMachine.gMachineRun_eq_fuelRec_of_nodes sw19Ans₀ (sw19Co_computes P₀ P₁ P₂ P₃ P₄ P₅) k r
      le_rfl]
    exact congrArg some (fuelRec_obj_eq O X ρ S (by omega))
  have hal := GMachineDriver.alloc_le_time (Disp.code F) sw19Ans₀ w gas cfg
  have htime : codeTime F w X ρ S =
      GMachineDriver.time (Disp.code F) sw19Ans₀ w gas cfg + sw19Codeκ := rfl
  have hinj := dk_injective (codeD F)
  obtain ⟨PX, hPX⟩ : ∃ p, x.regs pX = p := ⟨_, rfl⟩
  obtain ⟨PR, hPR⟩ : ∃ p, x.regs pRho = p := ⟨_, rfl⟩
  obtain ⟨PS, hPS⟩ : ∃ p, x.regs pS = p := ⟨_, rfl⟩
  rw [hPX] at hX
  rw [hPR] at hρ
  rw [hPS] at hS
  have hN : x.mem PR = N := hρ.2.1
  have hκ : sw19Codeκ = 80 := rfl
  rw [htime, hκ] at hfit
  have hpow : 2 ^ w = 2 * 2 ^ (w - 1) := by rw [← pow_succ']; congr 1; omega
  have hpos : 1 ≤ 2 ^ (w - 1) := Nat.one_le_two_pow
  have hsh : (1 : ℕ) <<< (w - 1) = 2 ^ (w - 1) := Nat.one_shiftLeft _
  have fw1 : Fits w (w - 1) := by
    show w - 1 < 2 ^ w
    have := @Nat.lt_two_pow_self w
    omega
  have fp : Fits w (2 ^ (w - 1)) := by show 2 ^ (w - 1) < 2 ^ w; omega
  have fp1 : Fits w (2 ^ (w - 1) - 1) := by show 2 ^ (w - 1) - 1 < 2 ^ w; omega
  have fp2 : Fits w (2 ^ (w - 1) - 1 + (2 ^ (w - 1) - 1)) := by
    show 2 ^ (w - 1) - 1 + (2 ^ (w - 1) - 1) < 2 ^ w; omega
  have fV : Fits w (2 ^ w - 1) := by show 2 ^ w - 1 < 2 ^ w; omega
  have hV2 : 2 ^ (w - 1) - 1 + (2 ^ (w - 1) - 1) + 1 = 2 ^ w - 1 := by omega
  have h1 : Fits w 1 := hfit.of_le (by omega)
  have h5 : Fits w 5 := hfit.of_le (by omega)
  have g₁ : Fits w (f + 1) := hfit.of_le (by omega)
  have g₂ : Fits w (f + 1 + 1) := hfit.of_le (by omega)
  have g₃ : Fits w (f + 1 + 1 + 1) := hfit.of_le (by omega)
  have g₄ : Fits w (f + 1 + 1 + 1 + 1) := hfit.of_le (by omega)
  have g₅ : Fits w (f + 1 + 1 + 1 + 1 + 1) := hfit.of_le (by omega)
  have g₆ : Fits w (f + 1 + 1 + 1 + 1 + 1 + 1) := hfit.of_le (by omega)
  have g₇ : Fits w (f + 1 + 1 + 1 + 1 + 1 + 1 + 1) := hfit.of_le (by omega)
  have g₈ : Fits w (f + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) := hfit.of_le (by omega)
  have g₉ : Fits w (f + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) := hfit.of_le (by omega)
  have g₁₀ : Fits w (f + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) := hfit.of_le (by omega)
  have g₁₁ : Fits w (f + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) := hfit.of_le (by omega)
  have b₁ : GMachineDriver.bank (codeD F).env ≠ GMachineDriver.bank (codeD F).beta := by
    have h := (Disp.code F).roles_ne
    exact fun e => h.2.2.2.2.2.2.2.2.2.2.2.1 (GMachineDriver.bank_injective e)
  have b₂ : GMachineDriver.bank (codeD F).env ≠ GMachineDriver.bank (codeD F).half := by
    have h := (Disp.code F).roles_ne
    exact fun e => h.2.2.2.2.2.2.2.2.2.2.2.2.1 (GMachineDriver.bank_injective e)
  have b₃ : GMachineDriver.bank (codeD F).beta ≠ GMachineDriver.bank (codeD F).half := by
    have h := (Disp.code F).roles_ne
    exact fun e => h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (GMachineDriver.bank_injective e)
  have o₁ : ∀ i, dk (codeD F) i ≠ pX := fun i => dk_ne _ i (by simp)
  have o₂ : ∀ i, dk (codeD F) i ≠ pRho := fun i => dk_ne _ i (by simp)
  have o₃ : ∀ i, dk (codeD F) i ≠ pS := fun i => dk_ne _ i (by simp)
  have o₄ : ∀ i, dk (codeD F) i ≠ beta := fun i => dk_ne _ i (by simp)
  have o₅ : ∀ i, dk (codeD F) i ≠ half := fun i => dk_ne _ i (by simp)
  have o₆ : ∀ i, dk (codeD F) i ≠ frontier := fun i => dk_ne _ i (by simp)
  have o₇ : ∀ i, dk (codeD F) i ≠ resRep := fun i => dk_ne _ i (by simp)
  have o₈ : ∀ i, dk (codeD F) i ≠ resGens := fun i => dk_ne _ i (by simp)
  have o₉ : ∀ i, dk (codeD F) i ≠ c0 := fun i => dk_ne _ i (by simp)
  have o₁₀ : ∀ i, dk (codeD F) i ≠ c1 := fun i => dk_ne _ i (by simp)
  have o₁₁ : ∀ i, dk (codeD F) i ≠ tt := fun i => dk_ne _ i (by simp)
  have o₁₂ : ∀ i, dk (codeD F) i ≠ vv := fun i => dk_ne _ i (by simp)
  have o₁₃ : ∀ i, dk (codeD F) i ≠ nn := fun i => dk_ne _ i (by simp)
  have q₁ : ∀ k, GMachineDriver.bank k ≠ (GMachineDriver.sp : Fin (14 + (codeD F).r)) :=
    fun k => GMachineDriver.bank_ne (by simp)
  have q₂ : ∀ k, GMachineDriver.bank k ≠ (GMachineDriver.tag : Fin (14 + (codeD F).r)) :=
    fun k => GMachineDriver.bank_ne (by simp)
  have q₃ : ∀ k, GMachineDriver.bank k ≠ (GMachineDriver.fuel : Fin (14 + (codeD F).r)) :=
    fun k => GMachineDriver.bank_ne (by simp)
  have q₄ : ∀ k, GMachineDriver.bank k ≠ (GMachineDriver.ptr : Fin (14 + (codeD F).r)) :=
    fun k => GMachineDriver.bank_ne (by simp)
  have q₅ : ∀ k, GMachineDriver.bank k ≠ (GMachineDriver.pnone : Fin (14 + (codeD F).r)) :=
    fun k => GMachineDriver.bank_ne (by simp)
  have q₆ : ∀ k, GMachineDriver.bank k ≠ (GMachineDriver.frontier : Fin (14 + (codeD F).r)) :=
    fun k => GMachineDriver.bank_ne (by simp)
  show ∃ y, ExecWithin w (program (codeD F)) x y _ ∧ _
  unfold program setup epilogue
  wram_exec [hf, hPX, hPR, hPS, hN, hbeta, hhalf, hsh, hV2]
  refine WP.name fun x₁ hx₁ => ?_
  have m₁ : ∀ c < f, x₁.mem c = x.mem c := fun c hc => by subst hx₁; wram_simp
  have v₀ : x₁.mem f = 1 := by subst hx₁; wram_simp
  have v₁ : x₁.mem (f + 1) = f + 3 := by subst hx₁; wram_simp
  have v₂ : x₁.mem (f + 2) = f + 3 := by subst hx₁; wram_simp
  have v₃ : x₁.mem (f + 3) = 0 := by subst hx₁; wram_simp
  have v₄ : x₁.mem (f + 4) = 1 := by subst hx₁; wram_simp
  have v₅ : x₁.mem (f + 5) = PR := by subst hx₁; wram_simp
  have v₆ : x₁.mem (f + 6) = PS := by subst hx₁; wram_simp
  have v₇ : x₁.mem (f + 7) = 5 := by subst hx₁; wram_simp
  have v₈ : x₁.mem (f + 8) = N := by subst hx₁; wram_simp
  have v₉ : x₁.mem (f + 9) = PX := by subst hx₁; wram_simp
  have v₁₀ : x₁.mem (f + 10) = f + 4 := by subst hx₁; wram_simp
  have r₁ : x₁.regs (dk (codeD F) GMachineDriver.sp) = 0 := by subst hx₁; wram_simp
  have r₂ : x₁.regs (dk (codeD F) GMachineDriver.tag) = 0 := by subst hx₁; wram_simp
  have r₃ : x₁.regs (dk (codeD F) GMachineDriver.fuel) = k := by subst hx₁; wram_simp; rfl
  have r₄ : x₁.regs (dk (codeD F) GMachineDriver.ptr) = f + 7 := by subst hx₁; wram_simp
  have r₅ : x₁.regs (dk (codeD F) GMachineDriver.pnone) = f := by subst hx₁; wram_simp
  have r₆ : x₁.regs (dk (codeD F) GMachineDriver.frontier) = f + 11 := by subst hx₁; wram_simp
  have r₈ : x₁.regs (dk (codeD F) (GMachineDriver.bank (codeD F).beta)) = radix w := by
    subst hx₁; wram_simp
  have r₉ : x₁.regs (dk (codeD F) (GMachineDriver.bank (codeD F).half)) = w / 2 := by
    subst hx₁; wram_simp
  have s₀ : x₁.regs c1 = 1 := by subst hx₁; wram_simp
  have s₁ : x₁.regs pX = PX := by subst hx₁; wram_simp [hPX]
  have s₂ : x₁.regs pRho = PR := by subst hx₁; wram_simp [hPR]
  have s₃ : x₁.regs pS = PS := by subst hx₁; wram_simp [hPS]
  have s₄ : x₁.regs beta = radix w := by subst hx₁; wram_simp [hbeta]
  have s₅ : x₁.regs half = w / 2 := by subst hx₁; wram_simp [hhalf]
  have hrep : GMachineDriver.Rep (Disp.code F) sw19Ans₀ w (x₁.comap (dk (codeD F))) cfg := by
    refine GMachineDriver.Rep.init (Disp.code F) (k := k) (rq := r) r₁ r₂ r₃ fV ?_ trivial ?_ r₈ r₉
    · show CoReqAt w x₁.mem (x₁.regs (dk (codeD F) GMachineDriver.ptr)) r
        (x₁.regs (dk (codeD F) GMachineDriver.frontier))
      rw [r₄, r₆]
      refine ⟨by omega, ?_, ?_, ?_, ?_⟩
      · rw [v₇]; rfl
      · rw [show f + 7 + 1 = f + 8 by omega, v₈]; rfl
      · show CoReqField w x₁.mem (x₁.mem (f + 7 + 2)) r (f + 11)
        rw [show f + 7 + 2 = f + 9 by omega, v₉]
        exact ((show CoReqField w x.mem PX r f from hX).mono_mem fun c hc => m₁ c hc).mono
          (by omega)
      · show LCosetAt w x₁.mem (x₁.mem (f + 7 + 3)) (ρ, S) (f + 11)
        rw [show f + 7 + 3 = f + 10 by omega, v₁₀]
        refine LCosetAt.of_cells (by omega) v₄ ?_ ?_
        · rw [show f + 4 + 1 = f + 5 by omega, v₅]
          exact (hρ.mono_mem m₁).mono (by omega)
        · rw [show f + 4 + 2 = f + 6 by omega, v₆]
          exact (hS.mono_mem m₁).mono (by omega)
    · show LCosetAt w x₁.mem (x₁.regs (dk (codeD F) GMachineDriver.pnone))
        ((1, []) : LCoset 0) (x₁.regs (dk (codeD F) GMachineDriver.frontier))
      rw [r₅, r₆]
      refine LCosetAt.of_cells (by omega) v₀ ?_ ?_
      · rw [v₁]
        exact ⟨by omega, v₃, fun i => i.elim0⟩
      · rw [v₂]
        exact ⟨by rw [List.length_nil]; omega, by rw [v₃]; rfl,
          fun k hk => absurd hk (by simp)⟩
  have hfit₁ : Fits w (f + 11 + GMachineDriver.alloc (Disp.code F) sw19Ans₀ w gas cfg) :=
    hfit.of_le (by omega)
  wram_call (GMachineDriver.exec_rename (Disp.code F) (fun h => h) hinj hw x₁ hrun hrep r₆ hfit₁)
    with y₁ ⟨⟨hans, -⟩, hlo, hhi, hmem, -, hout⟩
  obtain ⟨PA, hPA⟩ : ∃ p, y₁.regs (dk (codeD F) GMachineDriver.ptr) = p := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁⟩ : ∃ q, y₁.regs (dk (codeD F) GMachineDriver.frontier) = q := ⟨_, rfl⟩
  have hans' : LCosetAt w y₁.mem PA ((sw19OracleOf O).run X ρ S) F₁ := by
    rw [← hPA, ← hF₁]; exact hans
  have hlo' : f + 11 ≤ F₁ := by rw [← hF₁]; exact hlo
  have hhi' : F₁ ≤ f + 11 + GMachineDriver.time (Disp.code F) sw19Ans₀ w gas cfg := by
    rw [← hF₁]; exact hhi
  have t₀ : y₁.regs c1 = 1 := by rw [hout c1 fun k => o₁₀ k, s₀]
  have t₁ : y₁.regs beta = radix w := by rw [hout beta fun k => o₄ k, s₄]
  have t₂ : y₁.regs half = w / 2 := by rw [hout half fun k => o₅ k, s₅]
  have t₃ : y₁.regs pX = PX := by rw [hout pX fun k => o₁ k, s₁]
  have t₄ : y₁.regs pRho = PR := by rw [hout pRho fun k => o₂ k, s₂]
  have t₅ : y₁.regs pS = PS := by rw [hout pS fun k => o₃ k, s₃]
  have hPA2 : PA + 2 < F₁ := hans'.1
  have fA1 : Fits w (PA + 1) := hfit.of_le (by omega)
  have fA2 : Fits w (PA + 1 + 1) := hfit.of_le (by omega)
  wram_exec [hPA, hF₁, t₀]
  refine ⟨⟨?_, ?_⟩, ?_, ?_, fun c hc => ?_, ?_⟩
  · wram_simp
    exact hans'.2.2.1
  · wram_simp
    rw [show PA + 1 + 1 = PA + 2 by omega]
    exact hans'.2.2.2
  · wram_simp
    omega
  · wram_simp
    rw [htime, hκ]
    omega
  · wram_simp
    rw [hmem c (by omega), m₁ c hc]
  · intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl
    · wram_simp; rw [t₃, hPX]
    · wram_simp; rw [t₄, hPR]
    · wram_simp; rw [t₅, hPS]
    · wram_simp; rw [t₁, hbeta]
    · wram_simp; rw [t₂, hhalf]

/-! ### What stage W7 supplies, and the contract -/

/-- `citedExpPolyBound` is monotone in its constant. -/
theorem sw19Code_bound_mono {c c' : ℕ} (h : c ≤ c') (k s : ℕ) :
    citedExpPolyBound c k s ≤ citedExpPolyBound c' k s := by
  unfold citedExpPolyBound
  rcases Nat.eq_zero_or_pos c' with h0 | hpos
  · have : c = 0 := by omega
    subst h0; subst this; exact le_rfl
  · refine Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right _ h)) ?_
    calc (c * (s + 1)) ^ c ≤ (c' * (s + 1)) ^ c := Nat.pow_le_pow_left (Nat.mul_le_mul_right _ h) c
      _ ≤ (c' * (s + 1)) ^ c' := Nat.pow_le_pow_right (Nat.mul_pos hpos (by omega)) h

/-- **The time certificate of stage W7** for the transitions `F`: a constant `c ≥ 2` such that the
fuel `sw19Fuel N X` and the instruction bound `codeTime F w X ρ S` of the program are at most
`citedExpPolyBound c N (N + hfObjSize X + |S|)` (the latter at every width `w ≥ 2` above the
fuel). -/
structure Sw19Cert (F : DispFam P₀ P₁ P₂ P₃ P₄ P₅) where
  /-- The constant of the time bound. -/
  c : ℕ
  /-- At least the constant of the output-size bound (`sw19OracleOf_run_size`). -/
  two_le : 2 ≤ c
  /-- The fuel is within the bound. -/
  fuel_le : ∀ {N : ℕ} (X : HFObj N) (S : List (Equiv.Perm (Fin N))),
    sw19Fuel N X ≤ citedExpPolyBound c N (N + hfObjSize X + S.length)
  /-- The instruction bound of the program is within the bound. -/
  time_le : ∀ (w : ℕ) {N : ℕ} (X : HFObj N) (ρ : Equiv.Perm (Fin N))
    (S : List (Equiv.Perm (Fin N))), 2 ≤ w → sw19Fuel N X < 2 ^ w →
    codeTime F w X ρ S ≤ citedExpPolyBound c N (N + hfObjSize X + S.length)

/-- **The contract from the certificate**: the program runs within
`citedExpPolyBound c N (N + hfObjSize X + |S|)`. -/
theorem exec_of_cert (F : DispFam P₀ P₁ P₂ P₃ P₄ P₅) (H : Sw19Cert F) {w : ℕ}
    (x : Data (14 + (codeD F).r + 13)) {N f : ℕ} {X : HFObj N} {ρ : Equiv.Perm (Fin N)}
    {S : List (Equiv.Perm (Fin N))} (hw : 2 ≤ w) (hbeta : x.regs beta = radix w)
    (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hX : HFObjAt w x.mem (x.regs pX) X f) (hρ : PermAt w x.mem (x.regs pRho) ρ f)
    (hS : PermListAt w x.mem (x.regs pS) S f)
    (hfit : Fits w (f + citedExpPolyBound H.c N (N + hfObjSize X + S.length))) :
    CitedRun w (program (codeD F)) x frontier [pX, pRho, pS, beta, half] f
      (citedExpPolyBound H.c N (N + hfObjSize X + S.length))
      fun y => PermAt w y.mem (y.regs resRep) ((sw19OracleOf O).run X ρ S).1 (y.regs frontier) ∧
        PermListAt w y.mem (y.regs resGens) ((sw19OracleOf O).run X ρ S).2 (y.regs frontier) := by
  have hpot : sw19Fuel N X < 2 ^ w := by
    have := H.fuel_le X S
    have h' : f + citedExpPolyBound H.c N (N + hfObjSize X + S.length) < 2 ^ w := hfit
    omega
  have hle := H.time_le w X ρ S hw hpot
  obtain ⟨y, hy, hout, h1, h2, hmem, hkeep⟩ :=
    exec F x hw hbeta hhalf hf hX hρ hS hpot (hfit.of_le (by omega))
  exact ⟨y, hy.mono hle, hout, h1, by omega, hmem, hkeep⟩

end Sw19CodeW

open Sw19CodeW

variable {O : MembershipOracle} {P₀ : ProcCo O 0} {P₁ : ProcCo O 1} {P₂ : ProcCo O 2}
  {P₃ : ProcCo O 3} {P₄ : ProcCo O 4} {P₅ : ProcCo O 5}

/-- **[SW19, Theorem 17] on the word RAM** (`CanonLabelingCode`), for the toolkit of the membership
oracle `O`, from word-RAM transitions `F` of the six procedures and the time certificate `H` of
stage W7: the setup, the generic driver of the transition code `Disp.code F` with the fuel
`2^w - 1`, and the epilogue, within `citedExpPolyBound H.c N (N + hfObjSize X + |S|)`
instructions. -/
def sw19CodeOf (F : DispFam P₀ P₁ P₂ P₃ P₄ P₅) (H : Sw19Cert F) :
    CanonLabelingCode (sw19OracleOf O) where
  r := 14 + (codeD F).r + 13
  code := program (codeD F)
  pX := pX
  pRho := pRho
  pS := pS
  beta := beta
  half := half
  frontier := frontier
  resRep := resRep
  resGens := resGens
  roles_nodup := roles_nodup (codeD F)
  c := H.c
  run_size := fun X ρ S =>
    (sw19OracleOf_run_size O X ρ S).trans (sw19Code_bound_mono H.two_le _ _)
  exec := fun {_} x {_ _} {_ _ _} hw hbeta hhalf hf hX hρ hS hfit =>
    exec_of_cert F H x hw hbeta hhalf hf hX hρ hS hfit

/-- **One fixed program**: the program of `sw19CodeOf F H` is `program (codeD F)`, which mentions
only the code part of the transition code `Disp.code F` (the six programs of the procedures and
their register counts, `Disp.codeData_code`), and not the certificate (proof `rfl`). -/
theorem sw19CodeOf_code (F : DispFam P₀ P₁ P₂ P₃ P₄ P₅) (H : Sw19Cert F) :
    (sw19CodeOf F H).code = program (codeD F) :=
  rfl

/-- The code part of the transition code, spelled out (proof `rfl`). -/
theorem sw19CodeOf_codeD (F : DispFam P₀ P₁ P₂ P₃ P₄ P₅) :
    codeD F = ⟨7 + (F.maxRk + 2), Disp.startCode F, Disp.resumeCode F, coPa, coPb, coEnv, coBeta,
      coHalf, coFr, coRes, Disp.roles_nodup F⟩ :=
  rfl

/-- The time constant of `sw19CodeOf F H` is the constant of the certificate (proof `rfl`). -/
theorem sw19CodeOf_c (F : DispFam P₀ P₁ P₂ P₃ P₄ P₅) (H : Sw19Cert F) :
    (sw19CodeOf F H).c = H.c :=
  rfl

/-- **The word-RAM code of [SW19] with Schreier–Sims membership** (`sw19Oracle`), from transitions
of the six procedures for `O = schreierSimsOracle` and the time certificate of stage W7. -/
def sw19Code {P₀ : ProcCo schreierSimsOracle 0} {P₁ : ProcCo schreierSimsOracle 1}
    {P₂ : ProcCo schreierSimsOracle 2} {P₃ : ProcCo schreierSimsOracle 3}
    {P₄ : ProcCo schreierSimsOracle 4} {P₅ : ProcCo schreierSimsOracle 5}
    (F : DispFam P₀ P₁ P₂ P₃ P₄ P₅) (H : Sw19Cert F) : CanonLabelingCode sw19Oracle :=
  sw19CodeOf F H

end ShortestVectorLIP.WordRAM.SW19W
