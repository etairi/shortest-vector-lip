import SingleExponentialLIP.WordRAM.Machine.AsmCoW

/-!
# Lemma 18 on the word RAM: the contract `AssemblyCode` from the transitions of the assembly

`Algorithm/AssemblyCo.lean` presents one node of the first-order assembly of indexed point sets
(Lemma 18 of *Lattice Isomorphism in Single-Exponential Time via the Geometry of Shortest Vectors*,
§5.2, `assemblyTabF` of `Algorithm/AssemblyTab.lean`) as a coroutine `asmCo BS PF MO HO G G'`, and
`WordRAM/Machine/GDriver.lean` runs any word-RAM transition code of a generic coroutine on an
explicit stack. This file turns transition codes of `asmCo`, one per instance with a common code
part, into the contract `Step4CoW.AssemblyCode BS PF MO HO` used by Step 4 of `Shell_D`
(`WordRAM/Machine/Step4Co*.lean`). No numbered statement of the paper is proved here.

## Main definitions and results

* `Transitions BS PF MO HO`: a code part `D` (`GCodeData`) and, for every pair of Gram matrices
  `G`, `G'`, a transition code of `asmCo BS PF MO HO G G'` for the representations `coRep G G'`
  whose code part is `D` and whose arguments are the requests (`AsmTabAt`).
* **`assemblyCodeOf K : Step4CoW.AssemblyCode BS PF MO HO`**: the setup (the environment record
  `[→G, →G']` and a record `[0, 0]` of the empty coset at the frontier, the initial configuration
  `Config.init (fuel + 1) T` in the registers of the driver), the driver `GMachineDriver.program` of
  the reference transition code with the code part `D`, and the copy of the answer pointer.
* **`assemblyCodeOf_code`** (proof `rfl`): its program is `Inst.program K.D`, which mentions only
  the code part `D` (the rule "one fixed program").
* **`assemblyCodeOf_time`** (proof `rfl`): its time is the driver's time with the gas
  `2 · asmCoNodes … (fuel + 1) T` (twice the executed calls) on the initial configuration with fuel
  `fuel + 1`, plus `fuel + 40` (the setup, and `fuel + 1` fitting a word).
* `Inst.exec`: the contract, from `GMachineDriver.exec_rename` and `gMachineRun_asmCo`.

## Notes

* The fuel shift: `assemblyTabF … fuel` runs one node even at `fuel = 0`, while the machine answers
  calls with no fuel `none`; so the driver starts with fuel `fuel + 1` (`gMachineRun_asmCo`).
* The reserved-cell hazard: the two records are written before the driver runs, and nothing is
  written below the driver's initial frontier afterwards (only registers are copied).
-/

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword Algorithm

namespace AsmCoW

/-- **Transition codes of the assembly**, one for each pair of Gram matrices, with a common code
part `D` (so that one driver program serves every instance) and with the requests (`AsmTabAt`)
as arguments. -/
structure Transitions (BS : BalancedSplit) (PF : PointFilter) (MO : MembershipOracle)
    (HO : HermiteOracle) where
  /-- The common code part. -/
  D : GCodeData
  /-- The transition code on each instance. -/
  code : ∀ {n n' : ℕ} (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ),
    GTransitionCode (coRep G G') (asmCo BS PF MO HO G G')
  /-- The code part of every transition code is `D`. -/
  codeData_eq : ∀ {n n' : ℕ} (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ),
    (code G G').codeData = D
  /-- The requests are arguments. -/
  argAt : ∀ {n n' : ℕ} (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ)
    {w : ℕ} {m : ℕ → ℕ} {p : ℕ} {rq : AsmTab n n'} {f : ℕ},
    Step4CoW.AsmTabAt w m p rq f → (code G G').ArgAt.At w m p rq f

namespace Inst

/-! ### Registers

The program runs on `Fin (14 + D.r + 11)`: the driver of the code part `D` in the prefix bank
`dk D`, and eleven registers above it. -/

/-- Input: a pointer to `G`. -/
abbrev pg {z : ℕ} : Fin (z + 11) := ⟨z, by omega⟩
/-- Input: a pointer to `G'`. -/
abbrev pg' {z : ℕ} : Fin (z + 11) := ⟨z + 1, by omega⟩
/-- Input: a pointer to the instance. -/
abbrev pt {z : ℕ} : Fin (z + 11) := ⟨z + 2, by omega⟩
/-- Input: the fuel. -/
abbrev pk {z : ℕ} : Fin (z + 11) := ⟨z + 3, by omega⟩
/-- Holds `radix w` (preserved). -/
abbrev beta {z : ℕ} : Fin (z + 11) := ⟨z + 4, by omega⟩
/-- Holds `w / 2` (preserved). -/
abbrev half {z : ℕ} : Fin (z + 11) := ⟨z + 5, by omega⟩
/-- The first free address. -/
abbrev frontier {z : ℕ} : Fin (z + 11) := ⟨z + 6, by omega⟩
/-- Output: a pointer to the answer. -/
abbrev res {z : ℕ} : Fin (z + 11) := ⟨z + 7, by omega⟩
/-- Constant zero. -/
abbrev c0 {z : ℕ} : Fin (z + 11) := ⟨z + 8, by omega⟩
/-- Constant one. -/
abbrev c1 {z : ℕ} : Fin (z + 11) := ⟨z + 9, by omega⟩
/-- Scratch. -/
abbrev tt {z : ℕ} : Fin (z + 11) := ⟨z + 10, by omega⟩

/-- The bank of the driver: the registers `0, …, 14 + D.r - 1`. -/
def dk (D : GCodeData) : Fin (14 + D.r) → Fin (14 + D.r + 11) :=
  Fin.castLE (by omega)

/-- The bank of the driver is injective. -/
theorem dk_injective (D : GCodeData) : (dk D).Injective :=
  Fin.castLE_injective _

/-- The bank of the driver avoids the registers from `14 + D.r` on. -/
theorem dk_ne (D : GCodeData) (i : Fin (14 + D.r)) {q : Fin (14 + D.r + 11)}
    (hq : 14 + D.r ≤ (q : ℕ)) : dk D i ≠ q := fun e => by
  have h₁ := congrArg Fin.val e
  simp only [dk, Fin.val_castLE] at h₁
  have := i.2
  omega

/-! ### The program -/

/-- **The setup**: the environment record `[→G, →G']` at the frontier `f`, the record `[0, 0]` of
the empty coset at `f + 2`, and the initial configuration in the registers of the driver: empty
stack, the request event with fuel `fuel + 1` and a pointer to the instance, `pnone = f + 2`, the
frontier `f + 4`, and the environment pointer, `radix w` and `w / 2` in its bank. -/
def setup (D : GCodeData) : Code .standard (14 + D.r + 11) :=
  .seq (ram[ c0 ← #0; c1 ← #1; *frontier ← pg; tt ← frontier + c1; *tt ← pg'; tt ← tt + c1;
    *tt ← c0; tt ← tt + c1; *tt ← c0; tt ← tt + c1 ]) <|
  .seq (.op (.copy (dk D GMachineDriver.sp) c0)) <|
  .seq (.op (.copy (dk D GMachineDriver.tag) c0)) <|
  .seq (.op (.bin .add (dk D GMachineDriver.fuel) pk c1)) <|
  .seq (.op (.copy (dk D GMachineDriver.ptr) pt)) <|
  .seq (.op (.bin .add (dk D GMachineDriver.pnone) frontier c1)) <|
  .seq (.op (.bin .add (dk D GMachineDriver.pnone) (dk D GMachineDriver.pnone) c1)) <|
  .seq (.op (.copy (dk D GMachineDriver.frontier) tt)) <|
  .seq (.op (.copy (dk D (GMachineDriver.bank D.env)) frontier)) <|
  .seq (.op (.copy (dk D (GMachineDriver.bank D.beta)) beta)) <|
  .op (.copy (dk D (GMachineDriver.bank D.half)) half)

/-- The epilogue: the answer pointer of the driver in `res`, its frontier in `frontier`. -/
def epilogue (D : GCodeData) : Code .standard (14 + D.r + 11) :=
  .seq (.op (.copy res (dk D GMachineDriver.ptr)))
    (.op (.copy frontier (dk D GMachineDriver.frontier)))

/-- **The program of the assembly** for the code part `D`: the setup, the driver of the reference
transition code with the code part `D` (`GMachineDriver.program_eq_codeData`: the driver of every
transition code with this code part), and the epilogue. It mentions only `D`. -/
def program (D : GCodeData) : Code .standard (14 + D.r + 11) :=
  .seq (setup D) <|
  .seq ((GMachineDriver.program (GMachineDriver.gRefCode D)).rename (dk D)) (epilogue D)

/-- The register roles of the program are distinct. -/
theorem roles_nodup (D : GCodeData) :
    ([pg, pg', pt, pk, beta, half, frontier, res] : List (Fin (14 + D.r + 11))).Nodup := by
  simp

/-! ### The contract -/

variable {BS : BalancedSplit} {PF : PointFilter} {MO : MembershipOracle} {HO : HermiteOracle}

set_option maxHeartbeats 4000000 in
/-- **The assembly on the word RAM**, for one transition code `T` of `asmCo BS PF MO HO G G'` with
the code part `D` whose arguments are the requests: from pointers to `G`, `G'` (positive
definite), to the instance `T₀` and the fuel in `pk`, `program D` writes
`assemblyTabF BS PF MO HO fuel G G' T₀` (`OptCosetAt`) and puts its address in `res`, within the
driver's time plus `fuel + 40` instructions (the gas `2 · asmCoNodes … (fuel + 1) T₀`), keeping
`beta` and `half`. -/
theorem exec (D : GCodeData) {n n' : ℕ} {G : Matrix (Fin n) (Fin n) ℚ}
    {G' : Matrix (Fin n') (Fin n') ℚ} (T : GTransitionCode (coRep G G') (asmCo BS PF MO HO G G'))
    (hD : T.codeData = D)
    (hreq : ∀ {w m p rq f}, (coRep G G').ReqAt.At w m p rq f → T.ArgAt.At w m p rq f)
    {w : ℕ} (x : Data (14 + D.r + 11)) {f fuel : ℕ} {T₀ : AsmTab n n'} (hw : 2 ≤ w)
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hG : G.PosDef) (hG' : G'.PosDef) (hpg : MatAt w x.mem (x.regs pg) G f)
    (hpg' : MatAt w x.mem (x.regs pg') G' f) (hT : Step4CoW.AsmTabAt w x.mem (x.regs pt) T₀ f)
    (hk : x.regs pk = fuel)
    (hfit : Fits w (f + (GMachineDriver.time T none w
      (2 * asmCoNodes BS PF MO HO G G' (fuel + 1) T₀) (GMachine.Config.init (fuel + 1) T₀) +
        fuel + 40))) :
    CitedRun w (program D) x frontier [beta, half] f
      (GMachineDriver.time T none w (2 * asmCoNodes BS PF MO HO G G' (fuel + 1) T₀)
        (GMachine.Config.init (fuel + 1) T₀) + fuel + 40)
      fun y => OptCosetAt w y.mem (y.regs res) (assemblyTabF BS PF MO HO fuel G G' T₀)
        (y.regs frontier) := by
  subst hD
  set gas := 2 * asmCoNodes BS PF MO HO G G' (fuel + 1) T₀ with hgas
  set cfg : GMachine.Config (asmCo BS PF MO HO G G').σ (AsmTab n n') (Option (CosetF n n')) :=
    GMachine.Config.init (fuel + 1) T₀ with hcfg
  have hrun : gMachineRun (asmCo BS PF MO HO G G') none gas cfg =
      some (assemblyTabF BS PF MO HO fuel G G' T₀) :=
    gMachineRun_asmCo BS PF MO HO G G' fuel T₀ le_rfl
  have hal := GMachineDriver.alloc_le_time T none w gas cfg
  have hinj := dk_injective T.codeData
  obtain ⟨PG, hPG⟩ : ∃ p, x.regs pg = p := ⟨_, rfl⟩
  obtain ⟨PG', hPG'⟩ : ∃ p, x.regs pg' = p := ⟨_, rfl⟩
  obtain ⟨PT, hPT⟩ : ∃ p, x.regs pt = p := ⟨_, rfl⟩
  rw [hPG] at hpg
  rw [hPG'] at hpg'
  rw [hPT] at hT
  have h1 : Fits w 1 := hfit.of_le (by omega)
  have g₁ : Fits w (f + 1) := hfit.of_le (by omega)
  have g₂ : Fits w (f + 1 + 1) := hfit.of_le (by omega)
  have g₃ : Fits w (f + 1 + 1 + 1) := hfit.of_le (by omega)
  have g₄ : Fits w (f + 1 + 1 + 1 + 1) := hfit.of_le (by omega)
  have gk : Fits w (fuel + 1) := hfit.of_le (by omega)
  have b₁ : GMachineDriver.bank T.codeData.env ≠ GMachineDriver.bank T.codeData.beta := by
    have h := T.roles_ne
    exact fun e => h.2.2.2.2.2.2.2.2.2.2.2.1 (GMachineDriver.bank_injective e)
  have b₂ : GMachineDriver.bank T.codeData.env ≠ GMachineDriver.bank T.codeData.half := by
    have h := T.roles_ne
    exact fun e => h.2.2.2.2.2.2.2.2.2.2.2.2.1 (GMachineDriver.bank_injective e)
  have b₃ : GMachineDriver.bank T.codeData.beta ≠ GMachineDriver.bank T.codeData.half := by
    have h := T.roles_ne
    exact fun e => h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (GMachineDriver.bank_injective e)
  have o₁ : ∀ i, dk T.codeData i ≠ pg := fun i => dk_ne _ i (by simp)
  have o₂ : ∀ i, dk T.codeData i ≠ pg' := fun i => dk_ne _ i (by simp)
  have o₃ : ∀ i, dk T.codeData i ≠ pt := fun i => dk_ne _ i (by simp)
  have o₄ : ∀ i, dk T.codeData i ≠ pk := fun i => dk_ne _ i (by simp)
  have o₅ : ∀ i, dk T.codeData i ≠ beta := fun i => dk_ne _ i (by simp)
  have o₆ : ∀ i, dk T.codeData i ≠ half := fun i => dk_ne _ i (by simp)
  have o₇ : ∀ i, dk T.codeData i ≠ frontier := fun i => dk_ne _ i (by simp)
  have o₈ : ∀ i, dk T.codeData i ≠ res := fun i => dk_ne _ i (by simp)
  have o₉ : ∀ i, dk T.codeData i ≠ c0 := fun i => dk_ne _ i (by simp)
  have o₁₀ : ∀ i, dk T.codeData i ≠ c1 := fun i => dk_ne _ i (by simp)
  have o₁₁ : ∀ i, dk T.codeData i ≠ tt := fun i => dk_ne _ i (by simp)
  have q₁ : ∀ k, GMachineDriver.bank k ≠ (GMachineDriver.sp : Fin (14 + T.codeData.r)) :=
    fun k => GMachineDriver.bank_ne (by simp)
  have q₂ : ∀ k, GMachineDriver.bank k ≠ (GMachineDriver.tag : Fin (14 + T.codeData.r)) :=
    fun k => GMachineDriver.bank_ne (by simp)
  have q₃ : ∀ k, GMachineDriver.bank k ≠ (GMachineDriver.fuel : Fin (14 + T.codeData.r)) :=
    fun k => GMachineDriver.bank_ne (by simp)
  have q₄ : ∀ k, GMachineDriver.bank k ≠ (GMachineDriver.ptr : Fin (14 + T.codeData.r)) :=
    fun k => GMachineDriver.bank_ne (by simp)
  have q₅ : ∀ k, GMachineDriver.bank k ≠ (GMachineDriver.pnone : Fin (14 + T.codeData.r)) :=
    fun k => GMachineDriver.bank_ne (by simp)
  have q₆ : ∀ k, GMachineDriver.bank k ≠ (GMachineDriver.frontier : Fin (14 + T.codeData.r)) :=
    fun k => GMachineDriver.bank_ne (by simp)
  show ∃ y, ExecWithin w (program T.codeData) x y _ ∧ _
  unfold program setup epilogue
  wram_exec [hf, hk, hPG, hPG', hPT, hbeta, hhalf]
  refine WP.name fun x₁ hx₁ => ?_
  have m₁ : ∀ c < f, x₁.mem c = x.mem c := fun c hc => by subst hx₁; wram_simp
  have v₀ : x₁.mem f = PG := by subst hx₁; wram_simp
  have v₁ : x₁.mem (f + 1) = PG' := by subst hx₁; wram_simp
  have v₂ : x₁.mem (f + 2) = 0 := by subst hx₁; wram_simp
  have r₁ : x₁.regs (dk T.codeData GMachineDriver.sp) = 0 := by subst hx₁; wram_simp
  have r₂ : x₁.regs (dk T.codeData GMachineDriver.tag) = 0 := by subst hx₁; wram_simp
  have r₃ : x₁.regs (dk T.codeData GMachineDriver.fuel) = fuel + 1 := by subst hx₁; wram_simp
  have r₄ : x₁.regs (dk T.codeData GMachineDriver.ptr) = PT := by subst hx₁; wram_simp
  have r₅ : x₁.regs (dk T.codeData GMachineDriver.pnone) = f + 2 := by subst hx₁; wram_simp
  have r₆ : x₁.regs (dk T.codeData GMachineDriver.frontier) = f + 4 := by subst hx₁; wram_simp
  have r₇ : x₁.regs (dk T.codeData (GMachineDriver.bank T.codeData.env)) = f := by
    subst hx₁; wram_simp
  have r₈ : x₁.regs (dk T.codeData (GMachineDriver.bank T.codeData.beta)) = radix w := by
    subst hx₁; wram_simp
  have r₉ : x₁.regs (dk T.codeData (GMachineDriver.bank T.codeData.half)) = w / 2 := by
    subst hx₁; wram_simp
  have s₁ : x₁.regs beta = x.regs beta := by subst hx₁; wram_simp
  have s₂ : x₁.regs half = x.regs half := by subst hx₁; wram_simp
  have hm₁ : ∀ c < f, x₁.mem c = x.mem c := m₁
  have hrep : GMachineDriver.Rep T none w (x₁.comap (dk T.codeData)) cfg := by
    refine GMachineDriver.Rep.init T (k := fuel + 1) (rq := T₀) r₁ r₂ r₃ gk ?_ ?_ ?_ r₈ r₉
    · show T.ArgAt.At w x₁.mem (x₁.regs (dk T.codeData GMachineDriver.ptr)) T₀
        (x₁.regs (dk T.codeData GMachineDriver.frontier))
      rw [r₄, r₆]
      exact hreq ((hT.mono_mem hm₁).mono (by omega))
    · show LatticeCoW.EnvAt G G' w x₁.mem (x₁.regs (dk T.codeData (GMachineDriver.bank T.env)))
        (x₁.regs (dk T.codeData GMachineDriver.frontier))
      rw [show (dk T.codeData (GMachineDriver.bank T.env)) =
        dk T.codeData (GMachineDriver.bank T.codeData.env) from rfl, r₇, r₆]
      refine ⟨by omega, ?_, ?_, hG, hG'⟩
      · rw [v₀]; exact RatVec.matAt_mono (hpg.mono_mem hm₁) (by omega)
      · rw [v₁]; exact RatVec.matAt_mono (hpg'.mono_mem hm₁) (by omega)
    · show OptCosetAt w x₁.mem (x₁.regs (dk T.codeData GMachineDriver.pnone))
        (none : Option (CosetF n n')) (x₁.regs (dk T.codeData GMachineDriver.frontier))
      rw [r₅, r₆]
      exact ⟨by omega, v₂⟩
  have hfit₁ : Fits w (f + 4 + GMachineDriver.alloc T none w gas cfg) := hfit.of_le (by omega)
  wram_call (GMachineDriver.exec_rename T hreq hinj hw x₁ hrun hrep r₆ hfit₁)
    with y₁ ⟨⟨hans, -⟩, hlo, hhi, hmem, -, hout⟩
  obtain ⟨PA, hPA⟩ : ∃ p, y₁.regs (dk T.codeData GMachineDriver.ptr) = p := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁⟩ : ∃ F, y₁.regs (dk T.codeData GMachineDriver.frontier) = F := ⟨_, rfl⟩
  have hans' : OptCosetAt w y₁.mem PA (assemblyTabF BS PF MO HO fuel G G' T₀) F₁ := by
    rw [← hPA, ← hF₁]; exact hans
  have hlo' : f + 4 ≤ F₁ := by rw [← hF₁]; exact hlo
  have hhi' : F₁ ≤ f + 4 + GMachineDriver.time T none w gas cfg := by rw [← hF₁]; exact hhi
  have t₁ : y₁.regs beta = radix w := by
    rw [hout beta fun k => o₅ k, s₁]; exact hbeta
  have t₂ : y₁.regs half = w / 2 := by
    rw [hout half fun k => o₆ k, s₂]; exact hhalf
  wram_exec [hPA, hF₁]
  refine ⟨by wram_simp; exact hans', by wram_simp; omega, by wram_simp; omega,
    fun c hc => by wram_simp; rw [hmem c (by omega), hm₁ c hc], ?_⟩
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl
  · wram_simp; rw [t₁, hbeta]
  · wram_simp; rw [t₂, hhalf]

end Inst

variable {BS : BalancedSplit} {PF : PointFilter} {MO : MembershipOracle} {HO : HermiteOracle}

/-- **Lemma 18 on the word RAM, as the contract of Step 4** (`Step4CoW.AssemblyCode`): from
transition codes of the assembly with a common code part `K.D`, the program `Inst.program K.D`
(setup, the driver of the code part `K.D`, the copy of the answer pointer), within the driver's
time with the gas `2 · asmCoNodes … (fuel + 1) T` from the initial configuration with fuel
`fuel + 1`, plus `fuel + 40`. -/
def assemblyCodeOf (K : Transitions BS PF MO HO) : Step4CoW.AssemblyCode BS PF MO HO where
  r := 14 + K.D.r + 11
  code := Inst.program K.D
  pg := Inst.pg
  pg' := Inst.pg'
  pt := Inst.pt
  pk := Inst.pk
  beta := Inst.beta
  half := Inst.half
  frontier := Inst.frontier
  res := Inst.res
  roles_nodup := Inst.roles_nodup K.D
  time := fun w {_ _} G G' fuel T =>
    GMachineDriver.time (K.code G G') none w (2 * asmCoNodes BS PF MO HO G G' (fuel + 1) T)
      (GMachine.Config.init (fuel + 1) T) + fuel + 40
  exec := fun {_} x {_ _ _ _} {G G' _} hw hbeta hhalf hf hG hG' hpg hpg' hT hk hfit =>
    Inst.exec K.D (K.code G G') (K.codeData_eq G G') (fun h => K.argAt G G' h) x hw hbeta hhalf
      hf hG hG' hpg hpg' hT hk hfit

/-- **One fixed program**: the program of `assemblyCodeOf K` is `Inst.program K.D`, which mentions
only the common code part `K.D` of the transition codes (proof `rfl`). -/
theorem assemblyCodeOf_code (K : Transitions BS PF MO HO) :
    (assemblyCodeOf K).code = Inst.program K.D :=
  rfl

/-- **The time of `assemblyCodeOf K`**: the driver's time with the gas
`2 · asmCoNodes … (fuel + 1) T` (twice the number of executed calls of the machine from `T` with
fuel `fuel + 1`) on the initial configuration, plus `fuel + 40` (proof `rfl`). -/
theorem assemblyCodeOf_time (K : Transitions BS PF MO HO) (w : ℕ) {n n' : ℕ}
    (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ) (fuel : ℕ)
    (T : AsmTab n n') :
    (assemblyCodeOf K).time w G G' fuel T =
      GMachineDriver.time (K.code G G') none w (2 * asmCoNodes BS PF MO HO G G' (fuel + 1) T)
        (GMachine.Config.init (fuel + 1) T) + fuel + 40 :=
  rfl

end AsmCoW

end SingleExponentialLIP.WordRAM
