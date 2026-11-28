import SingleExponentialLIP.WordRAM.Linear.Lemma16WStep

/-!
# Lemma 16 on the word RAM: the calls of the halving step, part 1

The halving step of Lemma 14 of *Lattice Isomorphism in Single-Exponential Time via the Geometry
of Shortest Vectors* (Section 5.1; Lemma 16's loop) runs on the register file `StepW.nn MC CQ CF +
19` of `WordRAM/Linear/Lemma16WStep.lean`. Every library routine is called through a small
wrapper: the arguments are copied from own registers into the roles of the routine in the bank
`96 + j`, the routine runs, and its results are copied back into own registers. This file gives
the wrappers of `FinsetLowW`, `StabFinsetW`, `KerGensW`, `RmListW`, `EqsBasisW`, `GLPairsOfW`,
`StabConjW` and `ChainExtW` with their contracts (`*_exec`): the outputs at the new frontier, the
frontier within the routine's cells, memory below the initial frontier unchanged, and the own
registers outside the written ones unchanged (`StepW.Keeps`). Each wrapper takes at most twenty
instructions beyond its routine. No numbered statement of the paper is proved here.
-/

namespace SingleExponentialLIP.WordRAM.Lemma16W

open Cslib.WordRAM Cslib.WordRAM.Multiword
open Algorithm Algorithm.Isotypic Algorithm.BalancedSplitF Algorithm.PairStabilizer
open scoped Matrix

namespace StepW

variable {M : MembershipOracle} {OL : SimpleQuotientRepOracle} {FO : FactorOracle}

section BankRegs

variable {MC : MembershipCode M} {CQ : SimpleQuotientRepCode OL} {CF : FactorCode FO}

/-! #### Bank registers -/

/-- `FinsetLowW.mm`. -/
abbrev flMm : Fin (nn MC CQ CF + 19) := ⟨96, by unfold nn bk; omega⟩
/-- `FinsetLowW.frontier`. -/
abbrev flFr : Fin (nn MC CQ CF + 19) := ⟨97, by unfold nn bk; omega⟩
/-- `FinsetLowW.res`. -/
abbrev flRes : Fin (nn MC CQ CF + 19) := ⟨98, by unfold nn bk; omega⟩

/-- `StabFinsetW.pgl`. -/
abbrev sfPgl : Fin (nn MC CQ CF + 19) :=
  ⟨96 + (HalvingToolsW.StabFinsetW.sb MC + 11), by unfold nn bk; omega⟩
/-- `StabFinsetW.ps0`. -/
abbrev sfPs0 : Fin (nn MC CQ CF + 19) :=
  ⟨96 + (HalvingToolsW.StabFinsetW.sb MC + 12), by unfold nn bk; omega⟩
/-- `StabFinsetW.pperm`. -/
abbrev sfPperm : Fin (nn MC CQ CF + 19) :=
  ⟨96 + (HalvingToolsW.StabFinsetW.sb MC + 13), by unfold nn bk; omega⟩
/-- `StabFinsetW.dd`. -/
abbrev sfDd : Fin (nn MC CQ CF + 19) :=
  ⟨96 + (HalvingToolsW.StabFinsetW.sb MC + 14), by unfold nn bk; omega⟩
/-- `StabFinsetW.beta`. -/
abbrev sfBeta : Fin (nn MC CQ CF + 19) :=
  ⟨96 + (HalvingToolsW.StabFinsetW.sb MC + 15), by unfold nn bk; omega⟩
/-- `StabFinsetW.half`. -/
abbrev sfHalf : Fin (nn MC CQ CF + 19) :=
  ⟨96 + (HalvingToolsW.StabFinsetW.sb MC + 16), by unfold nn bk; omega⟩
/-- `StabFinsetW.frontier`. -/
abbrev sfFr : Fin (nn MC CQ CF + 19) :=
  ⟨96 + (HalvingToolsW.StabFinsetW.sb MC + 17), by unfold nn bk; omega⟩
/-- `StabFinsetW.res1`. -/
abbrev sfRes1 : Fin (nn MC CQ CF + 19) :=
  ⟨96 + (HalvingToolsW.StabFinsetW.sb MC + 18), by unfold nn bk; omega⟩
/-- `StabFinsetW.res2`. -/
abbrev sfRes2 : Fin (nn MC CQ CF + 19) :=
  ⟨96 + (HalvingToolsW.StabFinsetW.sb MC + 19), by unfold nn bk; omega⟩

/-- `KerGensW.pg`. -/
abbrev kgPg : Fin (nn MC CQ CF + 19) := ⟨96 + (MC.r + 226), by unfold nn bk; omega⟩
/-- `KerGensW.pa`. -/
abbrev kgPa : Fin (nn MC CQ CF + 19) := ⟨96 + (MC.r + 227), by unfold nn bk; omega⟩
/-- `KerGensW.kk`. -/
abbrev kgKk : Fin (nn MC CQ CF + 19) := ⟨96 + (MC.r + 228), by unfold nn bk; omega⟩
/-- `KerGensW.dd`. -/
abbrev kgDd : Fin (nn MC CQ CF + 19) := ⟨96 + (MC.r + 229), by unfold nn bk; omega⟩
/-- `KerGensW.beta`. -/
abbrev kgBeta : Fin (nn MC CQ CF + 19) := ⟨96 + (MC.r + 230), by unfold nn bk; omega⟩
/-- `KerGensW.half`. -/
abbrev kgHalf : Fin (nn MC CQ CF + 19) := ⟨96 + (MC.r + 231), by unfold nn bk; omega⟩
/-- `KerGensW.frontier`. -/
abbrev kgFr : Fin (nn MC CQ CF + 19) := ⟨96 + (MC.r + 232), by unfold nn bk; omega⟩
/-- `KerGensW.res`. -/
abbrev kgRes : Fin (nn MC CQ CF + 19) := ⟨96 + (MC.r + 233), by unfold nn bk; omega⟩

/-- `RmListW.pl`. -/
abbrev rmPl : Fin (nn MC CQ CF + 19) := ⟨110, by unfold nn bk; omega⟩
/-- `RmListW.dd`. -/
abbrev rmDd : Fin (nn MC CQ CF + 19) := ⟨111, by unfold nn bk; omega⟩
/-- `RmListW.frontier`. -/
abbrev rmFr : Fin (nn MC CQ CF + 19) := ⟨112, by unfold nn bk; omega⟩
/-- `RmListW.res`. -/
abbrev rmRes : Fin (nn MC CQ CF + 19) := ⟨113, by unfold nn bk; omega⟩

/-- `EqsBasisW.pe`. -/
abbrev ebPe : Fin (nn MC CQ CF + 19) := ⟨222, by unfold nn bk; omega⟩
/-- `EqsBasisW.beta`. -/
abbrev ebBeta : Fin (nn MC CQ CF + 19) := ⟨223, by unfold nn bk; omega⟩
/-- `EqsBasisW.half`. -/
abbrev ebHalf : Fin (nn MC CQ CF + 19) := ⟨224, by unfold nn bk; omega⟩
/-- `EqsBasisW.frontier`. -/
abbrev ebFr : Fin (nn MC CQ CF + 19) := ⟨225, by unfold nn bk; omega⟩
/-- `EqsBasisW.res`. -/
abbrev ebRes : Fin (nn MC CQ CF + 19) := ⟨226, by unfold nn bk; omega⟩

/-- `GLPairsOfW.pl`. -/
abbrev gpPl : Fin (nn MC CQ CF + 19) := ⟨260, by unfold nn bk; omega⟩
/-- `GLPairsOfW.beta`. -/
abbrev gpBeta : Fin (nn MC CQ CF + 19) := ⟨261, by unfold nn bk; omega⟩
/-- `GLPairsOfW.half`. -/
abbrev gpHalf : Fin (nn MC CQ CF + 19) := ⟨262, by unfold nn bk; omega⟩
/-- `GLPairsOfW.frontier`. -/
abbrev gpFr : Fin (nn MC CQ CF + 19) := ⟨263, by unfold nn bk; omega⟩
/-- `GLPairsOfW.res`. -/
abbrev gpRes : Fin (nn MC CQ CF + 19) := ⟨264, by unfold nn bk; omega⟩

/-- `StabConjW.pgl`. -/
abbrev scPgl : Fin (nn MC CQ CF + 19) :=
  ⟨96 + (HalvingToolsW.StabConjW.sb MC + 11), by unfold nn bk; omega⟩
/-- `StabConjW.pxs`. -/
abbrev scPxs : Fin (nn MC CQ CF + 19) :=
  ⟨96 + (HalvingToolsW.StabConjW.sb MC + 12), by unfold nn bk; omega⟩
/-- `StabConjW.ptb`. -/
abbrev scPtb : Fin (nn MC CQ CF + 19) :=
  ⟨96 + (HalvingToolsW.StabConjW.sb MC + 13), by unfold nn bk; omega⟩
/-- `StabConjW.dd`. -/
abbrev scDd : Fin (nn MC CQ CF + 19) :=
  ⟨96 + (HalvingToolsW.StabConjW.sb MC + 14), by unfold nn bk; omega⟩
/-- `StabConjW.beta`. -/
abbrev scBeta : Fin (nn MC CQ CF + 19) :=
  ⟨96 + (HalvingToolsW.StabConjW.sb MC + 15), by unfold nn bk; omega⟩
/-- `StabConjW.half`. -/
abbrev scHalf : Fin (nn MC CQ CF + 19) :=
  ⟨96 + (HalvingToolsW.StabConjW.sb MC + 16), by unfold nn bk; omega⟩
/-- `StabConjW.frontier`. -/
abbrev scFr : Fin (nn MC CQ CF + 19) :=
  ⟨96 + (HalvingToolsW.StabConjW.sb MC + 17), by unfold nn bk; omega⟩
/-- `StabConjW.res1`. -/
abbrev scRes1 : Fin (nn MC CQ CF + 19) :=
  ⟨96 + (HalvingToolsW.StabConjW.sb MC + 18), by unfold nn bk; omega⟩
/-- `StabConjW.res2`. -/
abbrev scRes2 : Fin (nn MC CQ CF + 19) :=
  ⟨96 + (HalvingToolsW.StabConjW.sb MC + 19), by unfold nn bk; omega⟩

/-- `ChainExtW.pb`. -/
abbrev cePb : Fin (nn MC CQ CF + 19) := ⟨96, by unfold nn bk; omega⟩
/-- `ChainExtW.nb`. -/
abbrev ceNb : Fin (nn MC CQ CF + 19) := ⟨97, by unfold nn bk; omega⟩
/-- `ChainExtW.bit`. -/
abbrev ceBit : Fin (nn MC CQ CF + 19) := ⟨98, by unfold nn bk; omega⟩
/-- `ChainExtW.frontier`. -/
abbrev ceFr : Fin (nn MC CQ CF + 19) := ⟨99, by unfold nn bk; omega⟩
/-- `ChainExtW.res`. -/
abbrev ceRes : Fin (nn MC CQ CF + 19) := ⟨100, by unfold nn bk; omega⟩

end BankRegs

/-! ### The wrappers -/

section Codes

variable (MC : MembershipCode M) (CQ : SimpleQuotientRepCode OL) (CF : FactorCode FO)

/-- **The set `Ω₁`** (`FinsetLowW`) of the `m` symbols, into `pS1`. -/
def finsetCall : Code .standard (nn MC CQ CF + 19) := ram[
  flMm ← m; flFr ← frontier;
  ⟪FinsetLowW.program.rename (bank MC CQ CF (hFL MC CQ CF))⟫;
  pS1 ← flRes; frontier ← flFr ]

/-- **The setwise stabilizer of `Ω₁`** (`StabFinsetW`) of the generators with inverses `pgp`, from
the set `pS1` and the permutations `pperm`, into `pr1a` (generators) and `pt1` (transversal). -/
def stabFinsetCall : Code .standard (nn MC CQ CF + 19) := ram[
  sfPgl ← pgp; sfPs0 ← pS1; sfPperm ← pperm; sfDd ← dd; sfBeta ← beta; sfHalf ← half;
  sfFr ← frontier;
  ⟪(HalvingToolsW.StabFinsetW.program MC).rename (bank MC CQ CF (hSF MC CQ CF))⟫;
  pr1a ← sfRes1; pt1 ← sfRes2; frontier ← sfFr ]

/-- **The kernel of an auxiliary action** (`KerGensW`) of the generators `gs` with permutations
`pa` of `kr` symbols, into `dst`. -/
def kerCall (gs pa kr dst : Fin (nn MC CQ CF + 19)) : Code .standard (nn MC CQ CF + 19) := ram[
  kgPg ← gs; kgPa ← pa; kgKk ← kr; kgDd ← dd; kgBeta ← beta; kgHalf ← half; kgFr ← frontier;
  ⟪(HalvingToolsW.KerGensW.program MC).rename (bank MC CQ CF (hKG MC CQ CF))⟫;
  dst ← kgRes; frontier ← kgFr ]

/-- **The rational matrices** (`RmListW`) of the list `src`, into `dst`. -/
def rmCall (src dst : Fin (nn MC CQ CF + 19)) : Code .standard (nn MC CQ CF + 19) := ram[
  rmPl ← src; rmDd ← dd; rmFr ← frontier;
  ⟪RmListW.program.rename (bank MC CQ CF (hRM MC CQ CF))⟫;
  dst ← rmRes; frontier ← rmFr ]

/-- **The basis of the subspace of equations** (`EqsBasisW`) `src`, into `dst`. -/
def eqsCall (src dst : Fin (nn MC CQ CF + 19)) : Code .standard (nn MC CQ CF + 19) := ram[
  ebPe ← src; ebBeta ← beta; ebHalf ← half; ebFr ← frontier;
  ⟪HalvingToolsW.EqsBasisW.program.rename (bank MC CQ CF (hEB MC CQ CF))⟫;
  dst ← ebRes; frontier ← ebFr ]

/-- **A list with inverses** (`GLPairsOfW`) from `src` into `dst`. -/
def pairsCall (src dst : Fin (nn MC CQ CF + 19)) : Code .standard (nn MC CQ CF + 19) := ram[
  gpPl ← src; gpBeta ← beta; gpHalf ← half; gpFr ← frontier;
  ⟪RadicalRemovalW.GLPairsOfW.program.rename (bank MC CQ CF (hGP MC CQ CF))⟫;
  dst ← gpRes; frontier ← gpFr ]

/-- **A stabilizer under conjugation** (`StabConjW`) in the generators with inverses `gp` of the
matrices `xs` compared on `tb`, into `dst1` (generators) and `dst2` (transversal). -/
def conjCall (gp xs tb dst1 dst2 : Fin (nn MC CQ CF + 19)) :
    Code .standard (nn MC CQ CF + 19) := ram[
  scPgl ← gp; scPxs ← xs; scPtb ← tb; scDd ← dd; scBeta ← beta; scHalf ← half;
  scFr ← frontier;
  ⟪(HalvingToolsW.StabConjW.program MC).rename (bank MC CQ CF (hSC MC CQ CF))⟫;
  dst1 ← scRes1; dst2 ← scRes2; frontier ← scFr ]

/-- **The chain extended by a bit** (`ChainExtW`): the chain `pbits` of length `nbits` and the
word in `bit`, into `dst`. -/
def chainCall (bit dst : Fin (nn MC CQ CF + 19)) : Code .standard (nn MC CQ CF + 19) := ram[
  cePb ← pbits; ceNb ← nbits; ceBit ← bit; ceFr ← frontier;
  ⟪ChainExtW.program.rename (bank MC CQ CF (hCE MC CQ CF))⟫;
  dst ← ceRes; frontier ← ceFr ]

end Codes

/-! ### The contracts of the wrappers -/

section Execs

variable (MC : MembershipCode M) (CQ : SimpleQuotientRepCode OL) (CF : FactorCode FO)

set_option maxHeartbeats 8000000 in
/-- **The set `Ω₁`.** -/
theorem finsetCall_exec {w : ℕ} (hw : 2 ≤ w) (x : Data (nn MC CQ CF + 19)) {Mm f : ℕ}
    (hm : x.regs m = Mm) (hf : x.regs frontier = f)
    (hfit : Fits w (f + FinsetLowW.alloc Mm)) :
    ∃ y, ExecWithin w (finsetCall MC CQ CF) x y (FinsetLowW.time Mm + 20) ∧
      HalvingToolsW.FinsetAt y.mem (y.regs pS1) (lowList Mm).toFinset (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + FinsetLowW.alloc Mm ∧
      (∀ a < f, y.mem a = x.mem a) ∧ Keeps MC CQ CF x y [pS1, frontier] := by
  unfold finsetCall
  wram_exec
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have g₁ : ∀ r : Fin (nn MC CQ CF + 19), r.val < 96 → x₁.regs r = x.regs r := by
    intro r hr
    have n₀ : r ≠ flMm := Fin.ne_of_val_ne (by show r.val ≠ 96; omega)
    have n₁ : r ≠ flFr := Fin.ne_of_val_ne (by show r.val ≠ 97; omega)
    subst hx₁
    wram_simp
  have e₀ : x₁.regs flMm = Mm := by subst hx₁; wram_simp [hm]
  have e₁ : x₁.regs flFr = f := by subst hx₁; wram_simp [hf]
  obtain ⟨y₁, hy₁, c₁, c₂, c₃, c₄, -, hframe⟩ :=
    FinsetLowW.exec_rename (bank MC CQ CF (hFL MC CQ CF)) (bank_injective MC CQ CF (hFL MC CQ CF))
      hw x₁ (show x₁.regs flFr = f from e₁) (show x₁.regs flMm = Mm from e₀) hfit
  have k₁ : ∀ r : Fin (nn MC CQ CF + 19), r.val < 96 → y₁.regs r = x₁.regs r :=
    fun r hr => hframe r fun q => bank_ne MC CQ CF (hFL MC CQ CF) q r hr
  obtain ⟨F₁, hF₁⟩ : ∃ v, y₁.regs flFr = v := ⟨_, rfl⟩
  have c₁' : y₁.regs flRes = f := c₁
  have c₂' : HalvingToolsW.FinsetAt y₁.mem f (lowList Mm).toFinset F₁ := by rw [← hF₁]; exact c₂
  have c₃' : F₁ = f + FinsetLowW.alloc Mm := by rw [← hF₁]; exact c₃
  refine WP.of_execWithin hy₁ ?_
  wram_exec [c₁', hF₁]
  refine ⟨?_, ?_, ?_, fun a ha => ?_, fun i hi hW => ?_⟩
  · simp only [Data.set_regs, Data.set_mem]
    exact c₂'
  · wram_simp
    omega
  · wram_simp
    omega
  · wram_simp
    rw [c₄ a ha, em₁]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hW
    obtain ⟨h₁, h₂⟩ := hW
    simp only [Data.set_regs, Function.update_of_ne h₁, Function.update_of_ne h₂]
    rw [k₁ i hi, g₁ i hi]

set_option maxHeartbeats 8000000 in
/-- **The setwise stabilizer of `Ω₁`.** -/
theorem stabFinsetCall_exec {w : ℕ} (hw : 2 ≤ w) (x : Data (nn MC CQ CF + 19)) {Mm d L f : ℕ}
    {gens : List (GL (Fin d) ℤ)} {sym : GL (Fin d) ℤ → Equiv.Perm (Fin Mm)}
    {s₀ : Finset (Fin Mm)} {Q : Matrix (Fin d) (Fin d) ℚ} (hQ : Q.PosDef)
    (hgens : ∀ g ∈ gens, IsQIsometry Q g)
    (hmul : ∀ g ∈ closureList gens, ∀ h ∈ closureList gens, sym (g * h) = sym g * sym h)
    (hL : ∀ g ∈ Subgroup.closure {u | u ∈ gens}, ∀ r c, digitLen w (g.1 r c).natAbs ≤ L)
    (hf : x.regs frontier = f) (hd : x.regs dd = d) (hbeta : x.regs beta = radix w)
    (hhalf : x.regs half = w / 2)
    (hS : TupleTransporterW.GLPairListAt w x.mem (x.regs pgp) gens f)
    (hs : HalvingToolsW.FinsetAt x.mem (x.regs pS1) s₀ f)
    (hP : PermListAt w x.mem (x.regs pperm) (gens.map sym) f)
    (hfit : Fits w (f + HalvingToolsW.StabFinsetW.alloc MC d L gens.length Mm
      (actOrbit (HalvingToolsW.encAct gens (finsetAct sym) (N := gens.length))
        (fun a b => decide (a = b)) (HalvingToolsW.encGens gens.length) s₀
        (orbitFuel d)).length)) :
    ∃ y, ExecWithin w (stabFinsetCall MC CQ CF) x y
        (HalvingToolsW.StabFinsetW.time MC d L gens.length Mm
          (actOrbit (HalvingToolsW.encAct gens (finsetAct sym) (N := gens.length))
            (fun a b => decide (a = b)) (HalvingToolsW.encGens gens.length) s₀
            (orbitFuel d)).length + 20) ∧
      GLListAt w y.mem (y.regs pr1a)
        (stabF M gens (finsetAct sym) (fun a b => decide (a = b)) s₀).1 (y.regs frontier) ∧
      GLListAt w y.mem (y.regs pt1)
        (stabF M gens (finsetAct sym) (fun a b => decide (a = b)) s₀).2 (y.regs frontier) ∧
      f ≤ y.regs frontier ∧
      y.regs frontier ≤ f + HalvingToolsW.StabFinsetW.alloc MC d L gens.length Mm
        (actOrbit (HalvingToolsW.encAct gens (finsetAct sym) (N := gens.length))
          (fun a b => decide (a = b)) (HalvingToolsW.encGens gens.length) s₀
          (orbitFuel d)).length ∧
      (∀ a < f, y.mem a = x.mem a) ∧ Keeps MC CQ CF x y [pr1a, pt1, frontier] := by
  unfold stabFinsetCall
  wram_exec
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have g₁ : ∀ r : Fin (nn MC CQ CF + 19), r.val < 96 → x₁.regs r = x.regs r := by
    intro r hr
    have n₀ : r ≠ sfPgl := Fin.ne_of_val_ne (by
      show r.val ≠ 96 + (HalvingToolsW.StabFinsetW.sb MC + 11); omega)
    have n₁ : r ≠ sfPs0 := Fin.ne_of_val_ne (by
      show r.val ≠ 96 + (HalvingToolsW.StabFinsetW.sb MC + 12); omega)
    have n₂ : r ≠ sfPperm := Fin.ne_of_val_ne (by
      show r.val ≠ 96 + (HalvingToolsW.StabFinsetW.sb MC + 13); omega)
    have n₃ : r ≠ sfDd := Fin.ne_of_val_ne (by
      show r.val ≠ 96 + (HalvingToolsW.StabFinsetW.sb MC + 14); omega)
    have n₄ : r ≠ sfBeta := Fin.ne_of_val_ne (by
      show r.val ≠ 96 + (HalvingToolsW.StabFinsetW.sb MC + 15); omega)
    have n₅ : r ≠ sfHalf := Fin.ne_of_val_ne (by
      show r.val ≠ 96 + (HalvingToolsW.StabFinsetW.sb MC + 16); omega)
    have n₆ : r ≠ sfFr := Fin.ne_of_val_ne (by
      show r.val ≠ 96 + (HalvingToolsW.StabFinsetW.sb MC + 17); omega)
    subst hx₁
    wram_simp
  have e₀ : x₁.regs sfPgl = x.regs pgp := by subst hx₁; wram_simp
  have e₁ : x₁.regs sfPs0 = x.regs pS1 := by subst hx₁; wram_simp
  have e₂ : x₁.regs sfPperm = x.regs pperm := by subst hx₁; wram_simp
  have e₃ : x₁.regs sfDd = d := by subst hx₁; wram_simp [hd]
  have e₄ : x₁.regs sfBeta = radix w := by subst hx₁; wram_simp [hbeta]
  have e₅ : x₁.regs sfHalf = w / 2 := by subst hx₁; wram_simp [hhalf]
  have e₆ : x₁.regs sfFr = f := by subst hx₁; wram_simp [hf]
  obtain ⟨y₁, hy₁, c₁, c₂, c₃, c₄, c₅, -, -, -, -, -, -, hframe⟩ :=
    HalvingToolsW.StabFinsetW.exec_rename MC (bank MC CQ CF (hSF MC CQ CF))
      (bank_injective MC CQ CF (hSF MC CQ CF)) hw x₁ (s₀ := s₀) (sym := sym) hQ hgens hmul hL
      (show x₁.regs sfFr = f from e₆) (show x₁.regs sfDd = d from e₃)
      (show x₁.regs sfBeta = radix w from e₄) (show x₁.regs sfHalf = w / 2 from e₅)
      (show TupleTransporterW.GLPairListAt w x₁.mem (x₁.regs sfPgl) gens f by
        rw [e₀, em₁]; exact hS)
      (show HalvingToolsW.FinsetAt x₁.mem (x₁.regs sfPs0) s₀ f by rw [e₁, em₁]; exact hs)
      (show PermListAt w x₁.mem (x₁.regs sfPperm) (gens.map sym) f by rw [e₂, em₁]; exact hP)
      hfit
  have k₁ : ∀ r : Fin (nn MC CQ CF + 19), r.val < 96 → y₁.regs r = x₁.regs r :=
    fun r hr => hframe r fun q => bank_ne MC CQ CF (hSF MC CQ CF) q r hr
  obtain ⟨F₁, hF₁⟩ : ∃ v, y₁.regs sfFr = v := ⟨_, rfl⟩
  obtain ⟨H₁, hH₁⟩ : ∃ v, y₁.regs sfRes1 = v := ⟨_, rfl⟩
  obtain ⟨T₁, hT₁⟩ : ∃ v, y₁.regs sfRes2 = v := ⟨_, rfl⟩
  have c₁' : GLListAt w y₁.mem H₁
      (stabF M gens (finsetAct sym) (fun a b => decide (a = b)) s₀).1 F₁ := by
    rw [← hH₁, ← hF₁]; exact c₁
  have c₂' : GLListAt w y₁.mem T₁
      (stabF M gens (finsetAct sym) (fun a b => decide (a = b)) s₀).2 F₁ := by
    rw [← hT₁, ← hF₁]; exact c₂
  have c₃' : f ≤ F₁ := by rw [← hF₁]; exact c₃
  have c₄' : F₁ ≤ f + HalvingToolsW.StabFinsetW.alloc MC d L gens.length Mm
      (actOrbit (HalvingToolsW.encAct gens (finsetAct sym) (N := gens.length))
        (fun a b => decide (a = b)) (HalvingToolsW.encGens gens.length) s₀
        (orbitFuel d)).length := by rw [← hF₁]; exact c₄
  refine WP.of_execWithin hy₁ ?_
  wram_exec [hF₁, hH₁, hT₁]
  refine ⟨?_, ?_, ?_, ?_, fun a ha => ?_, fun i hi hW => ?_⟩
  all_goals try wram_simp
  · exact c₁'
  · exact c₂'
  · exact c₃'
  · exact c₄'
  · rw [c₅ a ha, em₁]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hW
    obtain ⟨h₁, h₂, h₃⟩ := hW
    simp only [Data.set_regs, Function.update_of_ne h₁, Function.update_of_ne h₂,
      Function.update_of_ne h₃]
    rw [k₁ i hi, g₁ i hi]

set_option maxHeartbeats 8000000 in
/-- **The kernel of an auxiliary action.** -/
theorem kerCall_exec {w : ℕ} (hw : 2 ≤ w) (x : Data (nn MC CQ CF + 19)) {d k : ℕ}
    {gens : List (GL (Fin d) ℤ)} {α : GL (Fin d) ℤ → Equiv.Perm (Fin k)} {f L b : ℕ}
    (gs pa kr dst : Fin (nn MC CQ CF + 19)) (hpa : pa.val < 96) (hkr : kr.val < 96)
    (hdst : dst.val < 96) (hdf : dst ≠ frontier) (hf : x.regs frontier = f) (hkk : x.regs kr = k) (hdd : x.regs dd = d)
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hS : GLListAt w x.mem (x.regs gs) gens f)
    (hA : PermListAt w x.mem (x.regs pa) (gens.map α) f)
    (hb : ∀ g ∈ gens, ∀ i j, (g.1 i j).natAbs ≤ 2 ^ b)
    (hL : ∀ g ∈ Subgroup.closure {u | u ∈ gens}, ∀ r c, digitLen w (g.1 r c).natAbs ≤ L)
    (hfit : Fits w (f + HalvingToolsW.KerGensW.alloc MC d k gens.length L b
      (RadicalRemoval.stabGensAt M gens (combinedPermFun α) (HalvingToolsW.kerPts d k)).length)) :
    ∃ y, ExecWithin w (kerCall MC CQ CF gs pa kr dst) x y
        (HalvingToolsW.KerGensW.time MC d k gens.length L b
          (RadicalRemoval.stabGensAt M gens (combinedPermFun α)
            (HalvingToolsW.kerPts d k)).length + 20) ∧
      GLListAt w y.mem (y.regs dst) (kerGensF M gens α) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧
      y.regs frontier ≤ f + HalvingToolsW.KerGensW.alloc MC d k gens.length L b
        (RadicalRemoval.stabGensAt M gens (combinedPermFun α) (HalvingToolsW.kerPts d k)).length ∧
      (∀ a < f, y.mem a = x.mem a) ∧ Keeps MC CQ CF x y [dst, frontier] := by
  unfold kerCall
  wram_exec
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have g₁ : ∀ r : Fin (nn MC CQ CF + 19), r.val < 96 → x₁.regs r = x.regs r := by
    intro r hr
    have n₀ : r ≠ kgPg := Fin.ne_of_val_ne (by show r.val ≠ 96 + (MC.r + 226); omega)
    have n₁ : r ≠ kgPa := Fin.ne_of_val_ne (by show r.val ≠ 96 + (MC.r + 227); omega)
    have n₂ : r ≠ kgKk := Fin.ne_of_val_ne (by show r.val ≠ 96 + (MC.r + 228); omega)
    have n₃ : r ≠ kgDd := Fin.ne_of_val_ne (by show r.val ≠ 96 + (MC.r + 229); omega)
    have n₄ : r ≠ kgBeta := Fin.ne_of_val_ne (by show r.val ≠ 96 + (MC.r + 230); omega)
    have n₅ : r ≠ kgHalf := Fin.ne_of_val_ne (by show r.val ≠ 96 + (MC.r + 231); omega)
    have n₆ : r ≠ kgFr := Fin.ne_of_val_ne (by show r.val ≠ 96 + (MC.r + 232); omega)
    subst hx₁
    wram_simp
  have e₀ : x₁.regs kgPg = x.regs gs := by subst hx₁; wram_simp
  have e₁ : x₁.regs kgPa = x.regs pa := by subst hx₁; wram_simp
  have e₂ : x₁.regs kgKk = k := by subst hx₁; wram_simp [hkk]
  have e₃ : x₁.regs kgDd = d := by subst hx₁; wram_simp [hdd]
  have e₄ : x₁.regs kgBeta = radix w := by subst hx₁; wram_simp [hbeta]
  have e₅ : x₁.regs kgHalf = w / 2 := by subst hx₁; wram_simp [hhalf]
  have e₆ : x₁.regs kgFr = f := by subst hx₁; wram_simp [hf]
  obtain ⟨y₁, hy₁, -, c₂, c₃, c₄, c₅, -, -, -, -, -, -, hframe⟩ :=
    HalvingToolsW.KerGensW.exec_rename MC (bank MC CQ CF (hKG MC CQ CF))
      (bank_injective MC CQ CF (hKG MC CQ CF)) hw x₁ (α := α) (L := L) (b := b)
      (show x₁.regs kgFr = f from e₆) (show x₁.regs kgKk = k from e₂)
      (show x₁.regs kgDd = d from e₃) (show x₁.regs kgBeta = radix w from e₄)
      (show x₁.regs kgHalf = w / 2 from e₅)
      (show GLListAt w x₁.mem (x₁.regs kgPg) gens f by rw [e₀, em₁]; exact hS)
      (show PermListAt w x₁.mem (x₁.regs kgPa) (gens.map α) f by rw [e₁, em₁]; exact hA)
      hb hL hfit
  have k₁ : ∀ r : Fin (nn MC CQ CF + 19), r.val < 96 → y₁.regs r = x₁.regs r :=
    fun r hr => hframe r fun q => bank_ne MC CQ CF (hKG MC CQ CF) q r hr
  obtain ⟨F₁, hF₁⟩ : ∃ v, y₁.regs kgFr = v := ⟨_, rfl⟩
  obtain ⟨R₁, hR₁⟩ : ∃ v, y₁.regs kgRes = v := ⟨_, rfl⟩
  have c₂' : GLListAt w y₁.mem R₁ (kerGensF M gens α) F₁ := by rw [← hR₁, ← hF₁]; exact c₂
  have c₃' : f ≤ F₁ := by rw [← hF₁]; exact c₃
  have c₄' : F₁ ≤ f + HalvingToolsW.KerGensW.alloc MC d k gens.length L b
      (RadicalRemoval.stabGensAt M gens (combinedPermFun α) (HalvingToolsW.kerPts d k)).length := by
    rw [← hF₁]; exact c₄
  refine WP.of_execWithin hy₁ ?_
  wram_exec [hR₁, hF₁]
  refine ⟨?_, ?_, ?_, fun a ha => ?_, fun i hi hW => ?_⟩
  · simp only [Data.set_regs, Data.set_mem]
    rw [Function.update_of_ne hdf, Function.update_self]
    exact c₂'
  · wram_simp
    exact c₃'
  · wram_simp
    exact c₄'
  · wram_simp
    rw [c₅ a ha, em₁]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hW
    obtain ⟨h₁, h₂⟩ := hW
    simp only [Data.set_regs, Function.update_of_ne h₁, Function.update_of_ne h₂]
    rw [k₁ i hi, g₁ i hi]

set_option maxHeartbeats 8000000 in
/-- **The rational matrices of a list.** -/
theorem rmCall_exec {w : ℕ} (hw : 2 ≤ w) (x : Data (nn MC CQ CF + 19)) {d f : ℕ}
    {gens : List (GL (Fin d) ℤ)} (src dst : Fin (nn MC CQ CF + 19)) (hdst : dst.val < 96)
    (hdf : dst ≠ frontier) (hf : x.regs frontier = f) (hdd : x.regs dd = d)
    (hS : GLListAt w x.mem (x.regs src) gens f)
    (hfit : Fits w (f + RmListW.alloc gens.length d)) :
    ∃ y, ExecWithin w (rmCall MC CQ CF src dst) x y (RmListW.time gens.length d + 20) ∧
      IsoMat.MatListAt w y.mem (y.regs dst) (gens.map rm) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + RmListW.alloc gens.length d ∧
      (∀ a < f, y.mem a = x.mem a) ∧ Keeps MC CQ CF x y [dst, frontier] := by
  unfold rmCall
  wram_exec
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have g₁ : ∀ r : Fin (nn MC CQ CF + 19), r.val < 96 → x₁.regs r = x.regs r := by
    intro r hr
    have n₀ : r ≠ rmPl := Fin.ne_of_val_ne (by show r.val ≠ 110; omega)
    have n₁ : r ≠ rmDd := Fin.ne_of_val_ne (by show r.val ≠ 111; omega)
    have n₂ : r ≠ rmFr := Fin.ne_of_val_ne (by show r.val ≠ 112; omega)
    subst hx₁
    wram_simp
  have e₀ : x₁.regs rmPl = x.regs src := by subst hx₁; wram_simp
  have e₁ : x₁.regs rmDd = d := by subst hx₁; wram_simp [hdd]
  have e₂ : x₁.regs rmFr = f := by subst hx₁; wram_simp [hf]
  obtain ⟨y₁, hy₁, -, c₂, c₃, c₄, c₅, -, -, hframe⟩ :=
    RmListW.exec_rename (bank MC CQ CF (hRM MC CQ CF)) (bank_injective MC CQ CF (hRM MC CQ CF))
      hw x₁ (show x₁.regs rmFr = f from e₂) (show x₁.regs rmDd = d from e₁)
      (show GLListAt w x₁.mem (x₁.regs rmPl) gens f by rw [e₀, em₁]; exact hS) hfit
  have k₁ : ∀ r : Fin (nn MC CQ CF + 19), r.val < 96 → y₁.regs r = x₁.regs r :=
    fun r hr => hframe r fun q => bank_ne MC CQ CF (hRM MC CQ CF) q r hr
  obtain ⟨F₁, hF₁⟩ : ∃ v, y₁.regs rmFr = v := ⟨_, rfl⟩
  obtain ⟨R₁, hR₁⟩ : ∃ v, y₁.regs rmRes = v := ⟨_, rfl⟩
  have c₂' : IsoMat.MatListAt w y₁.mem R₁ (gens.map rm) F₁ := by rw [← hR₁, ← hF₁]; exact c₂
  have c₃' : f ≤ F₁ := by rw [← hF₁]; exact c₃
  have c₄' : F₁ ≤ f + RmListW.alloc gens.length d := by rw [← hF₁]; exact c₄
  refine WP.of_execWithin hy₁ ?_
  wram_exec [hR₁, hF₁]
  refine ⟨?_, ?_, ?_, fun a ha => ?_, fun i hi hW => ?_⟩
  · simp only [Data.set_regs, Data.set_mem]
    rw [Function.update_of_ne hdf, Function.update_self]
    exact c₂'
  · wram_simp
    exact c₃'
  · wram_simp
    exact c₄'
  · wram_simp
    rw [c₅ a ha, em₁]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hW
    obtain ⟨h₁, h₂⟩ := hW
    simp only [Data.set_regs, Function.update_of_ne h₁, Function.update_of_ne h₂]
    rw [k₁ i hi, g₁ i hi]

set_option maxHeartbeats 8000000 in
/-- **The basis of the subspace of equations.** -/
theorem eqsCall_exec {w : ℕ} (hw : 2 ≤ w) (x : Data (nn MC CQ CF + 19)) {d : ℕ}
    {eqs : List (Vec d)} {b f : ℕ} (src dst : Fin (nn MC CQ CF + 19)) (hdst : dst.val < 96)
    (hdf : dst ≠ frontier) (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hf : x.regs frontier = f) (he : VecListAt w x.mem (x.regs src) eqs.get f)
    (hb : ∀ v ∈ eqs, ∀ j, (v j).num.natAbs ≤ 2 ^ b ∧ (v j).den ≤ 2 ^ b)
    (hfit : Fits w (f + HalvingToolsW.EqsBasisW.alloc eqs.length d b)) :
    ∃ y, ExecWithin w (eqsCall MC CQ CF src dst) x y
        (HalvingToolsW.EqsBasisW.time eqs.length d b + 20) ∧
      VecListAt w y.mem (y.regs dst) (eqsBasis eqs).get (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + HalvingToolsW.EqsBasisW.alloc eqs.length d b ∧
      (∀ a < f, y.mem a = x.mem a) ∧ Keeps MC CQ CF x y [dst, frontier] := by
  unfold eqsCall
  wram_exec
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have g₁ : ∀ r : Fin (nn MC CQ CF + 19), r.val < 96 → x₁.regs r = x.regs r := by
    intro r hr
    have n₀ : r ≠ ebPe := Fin.ne_of_val_ne (by show r.val ≠ 222; omega)
    have n₁ : r ≠ ebBeta := Fin.ne_of_val_ne (by show r.val ≠ 223; omega)
    have n₂ : r ≠ ebHalf := Fin.ne_of_val_ne (by show r.val ≠ 224; omega)
    have n₃ : r ≠ ebFr := Fin.ne_of_val_ne (by show r.val ≠ 225; omega)
    subst hx₁
    wram_simp
  have e₀ : x₁.regs ebPe = x.regs src := by subst hx₁; wram_simp
  have e₁ : x₁.regs ebBeta = radix w := by subst hx₁; wram_simp [hbeta]
  have e₂ : x₁.regs ebHalf = w / 2 := by subst hx₁; wram_simp [hhalf]
  have e₃ : x₁.regs ebFr = f := by subst hx₁; wram_simp [hf]
  obtain ⟨y₁, hy₁, -, c₂, c₃, c₄, c₅, -, -, -, hframe⟩ :=
    HalvingToolsW.EqsBasisW.exec_rename (bank MC CQ CF (hEB MC CQ CF))
      (bank_injective MC CQ CF (hEB MC CQ CF)) hw x₁ (eqs := eqs) (b := b)
      (show x₁.regs ebBeta = radix w from e₁) (show x₁.regs ebHalf = w / 2 from e₂)
      (show x₁.regs ebFr = f from e₃)
      (show VecListAt w x₁.mem (x₁.regs ebPe) eqs.get f by rw [e₀, em₁]; exact he) hb hfit
  have k₁ : ∀ r : Fin (nn MC CQ CF + 19), r.val < 96 → y₁.regs r = x₁.regs r :=
    fun r hr => hframe r fun q => bank_ne MC CQ CF (hEB MC CQ CF) q r hr
  obtain ⟨F₁, hF₁⟩ : ∃ v, y₁.regs ebFr = v := ⟨_, rfl⟩
  obtain ⟨R₁, hR₁⟩ : ∃ v, y₁.regs ebRes = v := ⟨_, rfl⟩
  have c₂' : VecListAt w y₁.mem R₁ (eqsBasis eqs).get F₁ := by rw [← hR₁, ← hF₁]; exact c₂
  have c₃' : f ≤ F₁ := by rw [← hF₁]; exact c₃
  have c₄' : F₁ ≤ f + HalvingToolsW.EqsBasisW.alloc eqs.length d b := by rw [← hF₁]; exact c₄
  refine WP.of_execWithin hy₁ ?_
  wram_exec [hR₁, hF₁]
  refine ⟨?_, ?_, ?_, fun a ha => ?_, fun i hi hW => ?_⟩
  · simp only [Data.set_regs, Data.set_mem]
    rw [Function.update_of_ne hdf, Function.update_self]
    exact c₂'
  · wram_simp
    exact c₃'
  · wram_simp
    exact c₄'
  · wram_simp
    rw [c₅ a ha, em₁]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hW
    obtain ⟨h₁, h₂⟩ := hW
    simp only [Data.set_regs, Function.update_of_ne h₁, Function.update_of_ne h₂]
    rw [k₁ i hi, g₁ i hi]

set_option maxHeartbeats 8000000 in
/-- **A list with inverses.** -/
theorem pairsCall_exec {w : ℕ} (hw : 2 ≤ w) (x : Data (nn MC CQ CF + 19)) {d b f : ℕ}
    {S : List (GL (Fin d) ℤ)} (src dst : Fin (nn MC CQ CF + 19)) (hdst : dst.val < 96)
    (hdf : dst ≠ frontier) (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hf : x.regs frontier = f) (hS : GLListAt w x.mem (x.regs src) S f)
    (hb : ∀ g ∈ S, ∀ i j, (g.1 i j).natAbs ≤ 2 ^ b)
    (hfit : Fits w (f + RadicalRemovalW.GLPairsOfW.alloc S.length d b)) :
    ∃ y, ExecWithin w (pairsCall MC CQ CF src dst) x y
        (RadicalRemovalW.GLPairsOfW.time S.length d b + 20) ∧
      TupleTransporterW.GLPairListAt w y.mem (y.regs dst) S (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + RadicalRemovalW.GLPairsOfW.alloc S.length d b ∧
      (∀ a < f, y.mem a = x.mem a) ∧ Keeps MC CQ CF x y [dst, frontier] := by
  unfold pairsCall
  wram_exec
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have g₁ : ∀ r : Fin (nn MC CQ CF + 19), r.val < 96 → x₁.regs r = x.regs r := by
    intro r hr
    have n₀ : r ≠ gpPl := Fin.ne_of_val_ne (by show r.val ≠ 260; omega)
    have n₁ : r ≠ gpBeta := Fin.ne_of_val_ne (by show r.val ≠ 261; omega)
    have n₂ : r ≠ gpHalf := Fin.ne_of_val_ne (by show r.val ≠ 262; omega)
    have n₃ : r ≠ gpFr := Fin.ne_of_val_ne (by show r.val ≠ 263; omega)
    subst hx₁
    wram_simp
  have e₀ : x₁.regs gpPl = x.regs src := by subst hx₁; wram_simp
  have e₁ : x₁.regs gpBeta = radix w := by subst hx₁; wram_simp [hbeta]
  have e₂ : x₁.regs gpHalf = w / 2 := by subst hx₁; wram_simp [hhalf]
  have e₃ : x₁.regs gpFr = f := by subst hx₁; wram_simp [hf]
  obtain ⟨y₁, hy₁, c₁, c₂, c₃, c₄, c₅, -, -, -, hframe⟩ :=
    RadicalRemovalW.GLPairsOfW.exec_rename (bank MC CQ CF (hGP MC CQ CF))
      (bank_injective MC CQ CF (hGP MC CQ CF)) hw x₁ (b := b)
      (show x₁.regs gpFr = f from e₃) (show x₁.regs gpBeta = radix w from e₁)
      (show x₁.regs gpHalf = w / 2 from e₂)
      (show GLListAt w x₁.mem (x₁.regs gpPl) S f by rw [e₀, em₁]; exact hS) hb hfit
  have k₁ : ∀ r : Fin (nn MC CQ CF + 19), r.val < 96 → y₁.regs r = x₁.regs r :=
    fun r hr => hframe r fun q => bank_ne MC CQ CF (hGP MC CQ CF) q r hr
  obtain ⟨F₁, hF₁⟩ : ∃ v, y₁.regs gpFr = v := ⟨_, rfl⟩
  have c₁' : y₁.regs gpRes = f := c₁
  have c₂' : TupleTransporterW.GLPairListAt w y₁.mem f S F₁ := by rw [← hF₁]; exact c₂
  have c₃' : f + 1 + S.length ≤ F₁ := by rw [← hF₁]; exact c₃
  have c₄' : F₁ ≤ f + RadicalRemovalW.GLPairsOfW.alloc S.length d b := by rw [← hF₁]; exact c₄
  refine WP.of_execWithin hy₁ ?_
  wram_exec [c₁', hF₁]
  refine ⟨?_, ?_, ?_, fun a ha => ?_, fun i hi hW => ?_⟩
  · simp only [Data.set_regs, Data.set_mem]
    rw [Function.update_of_ne hdf, Function.update_self]
    exact c₂'
  · wram_simp
    omega
  · wram_simp
    exact c₄'
  · wram_simp
    rw [c₅ a ha, em₁]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hW
    obtain ⟨h₁, h₂⟩ := hW
    simp only [Data.set_regs, Function.update_of_ne h₁, Function.update_of_ne h₂]
    rw [k₁ i hi, g₁ i hi]

set_option maxHeartbeats 8000000 in
/-- **A stabilizer under conjugation.** -/
theorem conjCall_exec {w : ℕ} (hw : 2 ≤ w) (x : Data (nn MC CQ CF + 19)) {d β L f : ℕ}
    {gens : List (GL (Fin d) ℤ)} {Tb : List (Vec d)} {Xs₀ : List (Mat d)}
    {Q : Matrix (Fin d) (Fin d) ℚ} (gp xs tb dst1 dst2 : Fin (nn MC CQ CF + 19))
    (hxs : xs.val < 96) (htb : tb.val < 96) (hd1 : dst1.val < 96) (hd2 : dst2.val < 96) (hd12 : dst1 ≠ dst2) (hd1f : dst1 ≠ frontier)
    (hd2f : dst2 ≠ frontier) (hQ : Q.PosDef) (hgens : ∀ g ∈ gens, IsQIsometry Q g)
    (hinv : ∀ g ∈ gens, ∀ v ∈ Submodule.span ℚ {x | x ∈ Tb},
      rm g *ᵥ v ∈ Submodule.span ℚ {x | x ∈ Tb})
    (hOb : ∀ g ∈ closureList gens, ∀ X ∈ conjAct g Xs₀, ∀ i j, ratBits (X i j) ≤ β)
    (hgb : ∀ g ∈ gens, (∀ i j, ratBits (rm g i j) ≤ β) ∧ ∀ i j, ratBits (rm g⁻¹ i j) ≤ β)
    (hL : ∀ g ∈ Subgroup.closure {u | u ∈ gens}, ∀ r c, digitLen w (g.1 r c).natAbs ≤ L)
    (hf : x.regs frontier = f) (hd : x.regs dd = d) (hbeta : x.regs beta = radix w)
    (hhalf : x.regs half = w / 2)
    (hS : TupleTransporterW.GLPairListAt w x.mem (x.regs gp) gens f)
    (hX : IsoMat.MatListAt w x.mem (x.regs xs) Xs₀ f)
    (hT : VecListAt w x.mem (x.regs tb) Tb.get f) (hTb : ∀ t ∈ Tb, ∀ j, ratBits (t j) ≤ β)
    (hfit : Fits w (f + HalvingToolsW.StabConjW.alloc MC d β L gens.length Tb.length Xs₀.length
      (actOrbit (HalvingToolsW.encAct gens conjAct (N := gens.length)) (agreeB Tb)
        (HalvingToolsW.encGens gens.length) Xs₀ (orbitFuel d)).length)) :
    ∃ y, ExecWithin w (conjCall MC CQ CF gp xs tb dst1 dst2) x y
        (HalvingToolsW.StabConjW.time MC d β L gens.length Tb.length Xs₀.length
          (actOrbit (HalvingToolsW.encAct gens conjAct (N := gens.length)) (agreeB Tb)
            (HalvingToolsW.encGens gens.length) Xs₀ (orbitFuel d)).length + 20) ∧
      GLListAt w y.mem (y.regs dst1) (stabF M gens conjAct (agreeB Tb) Xs₀).1 (y.regs frontier) ∧
      GLListAt w y.mem (y.regs dst2) (stabF M gens conjAct (agreeB Tb) Xs₀).2 (y.regs frontier) ∧
      f ≤ y.regs frontier ∧
      y.regs frontier ≤ f + HalvingToolsW.StabConjW.alloc MC d β L gens.length Tb.length
        Xs₀.length (actOrbit (HalvingToolsW.encAct gens conjAct (N := gens.length)) (agreeB Tb)
          (HalvingToolsW.encGens gens.length) Xs₀ (orbitFuel d)).length ∧
      (∀ a < f, y.mem a = x.mem a) ∧ Keeps MC CQ CF x y [dst1, dst2, frontier] := by
  unfold conjCall
  wram_exec
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have g₁ : ∀ r : Fin (nn MC CQ CF + 19), r.val < 96 → x₁.regs r = x.regs r := by
    intro r hr
    have n₀ : r ≠ scPgl := Fin.ne_of_val_ne (by
      show r.val ≠ 96 + (HalvingToolsW.StabConjW.sb MC + 11); omega)
    have n₁ : r ≠ scPxs := Fin.ne_of_val_ne (by
      show r.val ≠ 96 + (HalvingToolsW.StabConjW.sb MC + 12); omega)
    have n₂ : r ≠ scPtb := Fin.ne_of_val_ne (by
      show r.val ≠ 96 + (HalvingToolsW.StabConjW.sb MC + 13); omega)
    have n₃ : r ≠ scDd := Fin.ne_of_val_ne (by
      show r.val ≠ 96 + (HalvingToolsW.StabConjW.sb MC + 14); omega)
    have n₄ : r ≠ scBeta := Fin.ne_of_val_ne (by
      show r.val ≠ 96 + (HalvingToolsW.StabConjW.sb MC + 15); omega)
    have n₅ : r ≠ scHalf := Fin.ne_of_val_ne (by
      show r.val ≠ 96 + (HalvingToolsW.StabConjW.sb MC + 16); omega)
    have n₆ : r ≠ scFr := Fin.ne_of_val_ne (by
      show r.val ≠ 96 + (HalvingToolsW.StabConjW.sb MC + 17); omega)
    subst hx₁
    wram_simp
  have e₀ : x₁.regs scPgl = x.regs gp := by subst hx₁; wram_simp
  have e₁ : x₁.regs scPxs = x.regs xs := by subst hx₁; wram_simp
  have e₂ : x₁.regs scPtb = x.regs tb := by subst hx₁; wram_simp
  have e₃ : x₁.regs scDd = d := by subst hx₁; wram_simp [hd]
  have e₄ : x₁.regs scBeta = radix w := by subst hx₁; wram_simp [hbeta]
  have e₅ : x₁.regs scHalf = w / 2 := by subst hx₁; wram_simp [hhalf]
  have e₆ : x₁.regs scFr = f := by subst hx₁; wram_simp [hf]
  obtain ⟨y₁, hy₁, c₁, c₂, c₃, c₄, c₅, -, -, -, -, -, -, hframe⟩ :=
    HalvingToolsW.StabConjW.exec_rename MC (bank MC CQ CF (hSC MC CQ CF))
      (bank_injective MC CQ CF (hSC MC CQ CF)) hw x₁ hQ hgens hinv hOb hgb hL
      (show x₁.regs scFr = f from e₆) (show x₁.regs scDd = d from e₃)
      (show x₁.regs scBeta = radix w from e₄) (show x₁.regs scHalf = w / 2 from e₅)
      (show TupleTransporterW.GLPairListAt w x₁.mem (x₁.regs scPgl) gens f by
        rw [e₀, em₁]; exact hS)
      (show IsoMat.MatListAt w x₁.mem (x₁.regs scPxs) Xs₀ f by rw [e₁, em₁]; exact hX)
      (show VecListAt w x₁.mem (x₁.regs scPtb) Tb.get f by rw [e₂, em₁]; exact hT) hTb hfit
  have k₁ : ∀ r : Fin (nn MC CQ CF + 19), r.val < 96 → y₁.regs r = x₁.regs r :=
    fun r hr => hframe r fun q => bank_ne MC CQ CF (hSC MC CQ CF) q r hr
  obtain ⟨F₁, hF₁⟩ : ∃ v, y₁.regs scFr = v := ⟨_, rfl⟩
  obtain ⟨H₁, hH₁⟩ : ∃ v, y₁.regs scRes1 = v := ⟨_, rfl⟩
  obtain ⟨T₁, hT₁⟩ : ∃ v, y₁.regs scRes2 = v := ⟨_, rfl⟩
  have c₁' : GLListAt w y₁.mem H₁ (stabF M gens conjAct (agreeB Tb) Xs₀).1 F₁ := by
    rw [← hH₁, ← hF₁]; exact c₁
  have c₂' : GLListAt w y₁.mem T₁ (stabF M gens conjAct (agreeB Tb) Xs₀).2 F₁ := by
    rw [← hT₁, ← hF₁]; exact c₂
  have c₃' : f ≤ F₁ := by rw [← hF₁]; exact c₃
  have c₄' : F₁ ≤ f + HalvingToolsW.StabConjW.alloc MC d β L gens.length Tb.length Xs₀.length
      (actOrbit (HalvingToolsW.encAct gens conjAct (N := gens.length)) (agreeB Tb)
        (HalvingToolsW.encGens gens.length) Xs₀ (orbitFuel d)).length := by
    rw [← hF₁]; exact c₄
  refine WP.of_execWithin hy₁ ?_
  wram_exec [hH₁, hT₁, hF₁]
  refine ⟨?_, ?_, ?_, ?_, fun a ha => ?_, fun i hi hW => ?_⟩
  · simp only [Data.set_regs, Data.set_mem]
    rw [Function.update_of_ne hd1f, Function.update_of_ne hd12, Function.update_self]
    exact c₁'
  · simp only [Data.set_regs, Data.set_mem]
    rw [Function.update_of_ne hd2f, Function.update_self]
    exact c₂'
  · wram_simp
    exact c₃'
  · wram_simp
    exact c₄'
  · wram_simp
    rw [c₅ a ha, em₁]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hW
    obtain ⟨h₁, h₂, h₃⟩ := hW
    simp only [Data.set_regs, Function.update_of_ne h₁, Function.update_of_ne h₂,
      Function.update_of_ne h₃]
    rw [k₁ i hi, g₁ i hi]

set_option maxHeartbeats 8000000 in
/-- **The chain extended by a bit.** -/
theorem chainCall_exec {w : ℕ} (x : Data (nn MC CQ CF + 19)) {bs : List Bool} {b : Bool}
    {f : ℕ} (bit dst : Fin (nn MC CQ CF + 19)) (hbitv : bit.val < 96) (hdst : dst.val < 96)
    (hdf : dst ≠ frontier)
    (hf : x.regs frontier = f) (hn : x.regs nbits = bs.length)
    (hbit : x.regs bit = if b then 1 else 0)
    (hP : WordsAt x.mem (x.regs pbits) (chainWords bs) f) (hfit : Fits w (f + bs.length + 1)) :
    ∃ y, ExecWithin w (chainCall MC CQ CF bit dst) x y (ChainExtW.time bs.length + 20) ∧
      WordsAt y.mem (y.regs dst) (chainWords (bs ++ [b])) (y.regs frontier) ∧
      y.regs frontier = f + bs.length + 1 ∧
      (∀ a < f, y.mem a = x.mem a) ∧ Keeps MC CQ CF x y [dst, frontier] := by
  unfold chainCall
  wram_exec
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have g₁ : ∀ r : Fin (nn MC CQ CF + 19), r.val < 96 → x₁.regs r = x.regs r := by
    intro r hr
    have n₀ : r ≠ cePb := Fin.ne_of_val_ne (by show r.val ≠ 96; omega)
    have n₁ : r ≠ ceNb := Fin.ne_of_val_ne (by show r.val ≠ 97; omega)
    have n₂ : r ≠ ceBit := Fin.ne_of_val_ne (by show r.val ≠ 98; omega)
    have n₃ : r ≠ ceFr := Fin.ne_of_val_ne (by show r.val ≠ 99; omega)
    subst hx₁
    wram_simp
  have e₀ : x₁.regs cePb = x.regs pbits := by subst hx₁; wram_simp
  have e₁ : x₁.regs ceNb = bs.length := by subst hx₁; wram_simp [hn]
  have e₂ : x₁.regs ceBit = if b then 1 else 0 := by subst hx₁; wram_simp [hbit]
  have e₃ : x₁.regs ceFr = f := by subst hx₁; wram_simp [hf]
  obtain ⟨y₁, hy₁, c₁, c₂, c₃, c₄, -, -, -, hframe⟩ :=
    ChainExtW.exec_rename (bank MC CQ CF (hCE MC CQ CF)) (bank_injective MC CQ CF (hCE MC CQ CF))
      x₁ (w := w) (bs := bs) (b := b) (show x₁.regs ceFr = f from e₃)
      (show x₁.regs ceNb = bs.length from e₁) (show x₁.regs ceBit = if b then 1 else 0 from e₂)
      (show WordsAt x₁.mem (x₁.regs cePb) (chainWords bs) f by rw [e₀, em₁]; exact hP) hfit
  have k₁ : ∀ r : Fin (nn MC CQ CF + 19), r.val < 96 → y₁.regs r = x₁.regs r :=
    fun r hr => hframe r fun q => bank_ne MC CQ CF (hCE MC CQ CF) q r hr
  obtain ⟨F₁, hF₁⟩ : ∃ v, y₁.regs ceFr = v := ⟨_, rfl⟩
  have c₁' : y₁.regs ceRes = f := c₁
  have c₂' : WordsAt y₁.mem f (chainWords (bs ++ [b])) F₁ := by rw [← hF₁]; exact c₂
  have c₃' : F₁ = f + bs.length + 1 := by rw [← hF₁]; exact c₃
  refine WP.of_execWithin hy₁ ?_
  wram_exec [c₁', hF₁]
  refine ⟨?_, ?_, fun a ha => ?_, fun i hi hW => ?_⟩
  · simp only [Data.set_regs, Data.set_mem]
    rw [Function.update_of_ne hdf, Function.update_self]
    exact c₂'
  · wram_simp
    exact c₃'
  · wram_simp
    rw [c₄ a ha, em₁]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hW
    obtain ⟨h₁, h₂⟩ := hW
    simp only [Data.set_regs, Function.update_of_ne h₁, Function.update_of_ne h₂]
    rw [k₁ i hi, g₁ i hi]

end Execs

end StepW

end SingleExponentialLIP.WordRAM.Lemma16W
