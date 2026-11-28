import SingleExponentialLIP.WordRAM.Linear.Lemma16WStep2

/-!
# Lemma 16 on the word RAM: the calls of the halving step, part 2

Continuation of `WordRAM/Linear/Lemma16WStep2.lean` (Lemma 14 of *Lattice Isomorphism in
Single-Exponential Time via the Geometry of Shortest Vectors*, Section 5.1): the wrappers of
`SymListW`, `CentBasisW`, `IsoAlgBasisW` (`exec_scaled`), `ResRankW`, `ProdTransW`, `SummandW` and
`BalTailW` on the register file `StepW.nn MC CQ CF + 19`, with their contracts. No numbered
statement of the paper is proved here.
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

/-- `SymListW.pl`. -/
abbrev slPl : Fin (nn MC CQ CF + 19) := ⟨96, by unfold nn bk; omega⟩
/-- `SymListW.pT`. -/
abbrev slPT : Fin (nn MC CQ CF + 19) := ⟨97, by unfold nn bk; omega⟩
/-- `SymListW.pR`. -/
abbrev slPR : Fin (nn MC CQ CF + 19) := ⟨98, by unfold nn bk; omega⟩
/-- `SymListW.pB`. -/
abbrev slPB : Fin (nn MC CQ CF + 19) := ⟨99, by unfold nn bk; omega⟩
/-- `SymListW.nB`. -/
abbrev slNB : Fin (nn MC CQ CF + 19) := ⟨100, by unfold nn bk; omega⟩
/-- `SymListW.beta`. -/
abbrev slBeta : Fin (nn MC CQ CF + 19) := ⟨101, by unfold nn bk; omega⟩
/-- `SymListW.half`. -/
abbrev slHalf : Fin (nn MC CQ CF + 19) := ⟨102, by unfold nn bk; omega⟩
/-- `SymListW.pbits`. -/
abbrev slPbits : Fin (nn MC CQ CF + 19) := ⟨103, by unfold nn bk; omega⟩
/-- `SymListW.nbits`. -/
abbrev slNbits : Fin (nn MC CQ CF + 19) := ⟨104, by unfold nn bk; omega⟩
/-- `SymListW.frontier`. -/
abbrev slFr : Fin (nn MC CQ CF + 19) := ⟨105, by unfold nn bk; omega⟩
/-- `SymListW.res`. -/
abbrev slRes : Fin (nn MC CQ CF + 19) := ⟨106, by unfold nn bk; omega⟩

/-- `CentBasisW.pe`. -/
abbrev cbPe : Fin (nn MC CQ CF + 19) := ⟨232, by unfold nn bk; omega⟩
/-- `CentBasisW.ptb`. -/
abbrev cbPtb : Fin (nn MC CQ CF + 19) := ⟨233, by unfold nn bk; omega⟩
/-- `CentBasisW.pm`. -/
abbrev cbPm : Fin (nn MC CQ CF + 19) := ⟨234, by unfold nn bk; omega⟩
/-- `CentBasisW.dd`. -/
abbrev cbDd : Fin (nn MC CQ CF + 19) := ⟨235, by unfold nn bk; omega⟩
/-- `CentBasisW.beta`. -/
abbrev cbBeta : Fin (nn MC CQ CF + 19) := ⟨236, by unfold nn bk; omega⟩
/-- `CentBasisW.half`. -/
abbrev cbHalf : Fin (nn MC CQ CF + 19) := ⟨237, by unfold nn bk; omega⟩
/-- `CentBasisW.frontier`. -/
abbrev cbFr : Fin (nn MC CQ CF + 19) := ⟨238, by unfold nn bk; omega⟩
/-- `CentBasisW.res`. -/
abbrev cbRes : Fin (nn MC CQ CF + 19) := ⟨239, by unfold nn bk; omega⟩

/-- `IsoAlgBasisW.pg`. -/
abbrev abPg : Fin (nn MC CQ CF + 19) := ⟨256, by unfold nn bk; omega⟩
/-- `IsoAlgBasisW.dd`. -/
abbrev abDd : Fin (nn MC CQ CF + 19) := ⟨257, by unfold nn bk; omega⟩
/-- `IsoAlgBasisW.beta`. -/
abbrev abBeta : Fin (nn MC CQ CF + 19) := ⟨258, by unfold nn bk; omega⟩
/-- `IsoAlgBasisW.half`. -/
abbrev abHalf : Fin (nn MC CQ CF + 19) := ⟨259, by unfold nn bk; omega⟩
/-- `IsoAlgBasisW.frontier`. -/
abbrev abFr : Fin (nn MC CQ CF + 19) := ⟨260, by unfold nn bk; omega⟩
/-- `IsoAlgBasisW.res`. -/
abbrev abRes : Fin (nn MC CQ CF + 19) := ⟨261, by unfold nn bk; omega⟩

/-- `ResRankW.px`. -/
abbrev rrPx : Fin (nn MC CQ CF + 19) := ⟨230, by unfold nn bk; omega⟩
/-- `ResRankW.ptb`. -/
abbrev rrPtb : Fin (nn MC CQ CF + 19) := ⟨231, by unfold nn bk; omega⟩
/-- `ResRankW.dd`. -/
abbrev rrDd : Fin (nn MC CQ CF + 19) := ⟨232, by unfold nn bk; omega⟩
/-- `ResRankW.beta`. -/
abbrev rrBeta : Fin (nn MC CQ CF + 19) := ⟨233, by unfold nn bk; omega⟩
/-- `ResRankW.half`. -/
abbrev rrHalf : Fin (nn MC CQ CF + 19) := ⟨234, by unfold nn bk; omega⟩
/-- `ResRankW.frontier`. -/
abbrev rrFr : Fin (nn MC CQ CF + 19) := ⟨235, by unfold nn bk; omega⟩
/-- `ResRankW.rk`. -/
abbrev rrRk : Fin (nn MC CQ CF + 19) := ⟨236, by unfold nn bk; omega⟩

/-- `ProdTransW.p1`. -/
abbrev ptP1 : Fin (nn MC CQ CF + 19) := ⟨180, by unfold nn bk; omega⟩
/-- `ProdTransW.p2`. -/
abbrev ptP2 : Fin (nn MC CQ CF + 19) := ⟨181, by unfold nn bk; omega⟩
/-- `ProdTransW.beta`. -/
abbrev ptBeta : Fin (nn MC CQ CF + 19) := ⟨182, by unfold nn bk; omega⟩
/-- `ProdTransW.frontier`. -/
abbrev ptFr : Fin (nn MC CQ CF + 19) := ⟨183, by unfold nn bk; omega⟩
/-- `ProdTransW.res`. -/
abbrev ptRes : Fin (nn MC CQ CF + 19) := ⟨184, by unfold nn bk; omega⟩

/-- `SummandW.pm`. -/
abbrev suPm : Fin (nn MC CQ CF + 19) := ⟨96, by unfold nn bk; omega⟩
/-- `SummandW.pe`. -/
abbrev suPe : Fin (nn MC CQ CF + 19) := ⟨97, by unfold nn bk; omega⟩
/-- `SummandW.dd`. -/
abbrev suDd : Fin (nn MC CQ CF + 19) := ⟨98, by unfold nn bk; omega⟩
/-- `SummandW.beta`. -/
abbrev suBeta : Fin (nn MC CQ CF + 19) := ⟨99, by unfold nn bk; omega⟩
/-- `SummandW.half`. -/
abbrev suHalf : Fin (nn MC CQ CF + 19) := ⟨100, by unfold nn bk; omega⟩
/-- `SummandW.frontier`. -/
abbrev suFr : Fin (nn MC CQ CF + 19) := ⟨101, by unfold nn bk; omega⟩
/-- `SummandW.res`. -/
abbrev suRes : Fin (nn MC CQ CF + 19) := ⟨102, by unfold nn bk; omega⟩
/-- `SummandW.tag`. -/
abbrev suTag : Fin (nn MC CQ CF + 19) := ⟨103, by unfold nn bk; omega⟩

/-- `BalTailW.pg2`. -/
abbrev btPg2 : Fin (nn MC CQ CF + 19) := ⟨96, by unfold nn bk; omega⟩
/-- `BalTailW.pSb`. -/
abbrev btPSb : Fin (nn MC CQ CF + 19) := ⟨97, by unfold nn bk; omega⟩
/-- `BalTailW.pt1`. -/
abbrev btPt1 : Fin (nn MC CQ CF + 19) := ⟨98, by unfold nn bk; omega⟩
/-- `BalTailW.pt2`. -/
abbrev btPt2 : Fin (nn MC CQ CF + 19) := ⟨99, by unfold nn bk; omega⟩
/-- `BalTailW.dd`. -/
abbrev btDd : Fin (nn MC CQ CF + 19) := ⟨100, by unfold nn bk; omega⟩
/-- `BalTailW.beta`. -/
abbrev btBeta : Fin (nn MC CQ CF + 19) := ⟨101, by unfold nn bk; omega⟩
/-- `BalTailW.half`. -/
abbrev btHalf : Fin (nn MC CQ CF + 19) := ⟨102, by unfold nn bk; omega⟩
/-- `BalTailW.frontier`. -/
abbrev btFr : Fin (nn MC CQ CF + 19) := ⟨103, by unfold nn bk; omega⟩
/-- `BalTailW.resH`. -/
abbrev btResH : Fin (nn MC CQ CF + 19) := ⟨104, by unfold nn bk; omega⟩
/-- `BalTailW.resT`. -/
abbrev btResT : Fin (nn MC CQ CF + 19) := ⟨105, by unfold nn bk; omega⟩

end BankRegs

/-! ### The wrappers -/

section Codes

variable (MC : MembershipCode M) (CQ : SimpleQuotientRepCode OL) (CF : FactorCode FO)

/-- **The symbol permutations of a list of matrices** (`SymListW`): the matrices `gl`, the data
of `ρ`, the chain `ch` of length `nbr`, into `dst`. -/
def symCall (gl ch nbr dst : Fin (nn MC CQ CF + 19)) : Code .standard (nn MC CQ CF + 19) := ram[
  slPl ← gl; slPT ← pT; slPR ← pR; slPB ← pB; slNB ← nB; slBeta ← beta; slHalf ← half;
  slPbits ← ch; slNbits ← nbr; slFr ← frontier;
  ⟪(SymListW.program MC CQ).rename (bank MC CQ CF (hSL MC CQ CF))⟫;
  dst ← slRes; frontier ← slFr ]

/-- **`B = End_A(T')`** (`CentBasisW`) from the equations `psum`, the basis `pTb2` and the
matrices `pmats`, into `pBb`. -/
def centCall : Code .standard (nn MC CQ CF + 19) := ram[
  cbPe ← psum; cbPtb ← pTb2; cbPm ← pmats; cbDd ← dd; cbBeta ← beta; cbHalf ← half;
  cbFr ← frontier;
  ⟪HalvingToolsW.CentBasisW.program.rename (bank MC CQ CF (hCB MC CQ CF))⟫;
  pBb ← cbRes; frontier ← cbFr ]

/-- **The algebra `A`** (`IsoAlgBasisW`) of the matrices `pmats`, into `pAb`. -/
def algCall : Code .standard (nn MC CQ CF + 19) := ram[
  abPg ← pmats; abDd ← dd; abBeta ← beta; abHalf ← half; abFr ← frontier;
  ⟪IsoAlgBasisW.program.rename (bank MC CQ CF (hAB MC CQ CF))⟫;
  pAb ← abRes; frontier ← abFr ]

/-- **The dimension of the restrictions** (`ResRankW`) of the matrices `xs` to the basis `pTb2`,
into `dst`. -/
def rrCall (xs dst : Fin (nn MC CQ CF + 19)) : Code .standard (nn MC CQ CF + 19) := ram[
  rrPx ← xs; rrPtb ← pTb2; rrDd ← dd; rrBeta ← beta; rrHalf ← half; rrFr ← frontier;
  ⟪HalvingToolsW.ResRankW.program.rename (bank MC CQ CF (hRR MC CQ CF))⟫;
  dst ← rrRk; frontier ← rrFr ]

/-- **A product of transversals** (`ProdTransW`) of `a` and `b`, into `dst`. -/
def prodCall (a b dst : Fin (nn MC CQ CF + 19)) : Code .standard (nn MC CQ CF + 19) := ram[
  ptP1 ← a; ptP2 ← b; ptBeta ← beta; ptFr ← frontier;
  ⟪RemoveRadicalW.ProdTransW.program.rename (bank MC CQ CF (hPT MC CQ CF))⟫;
  dst ← ptRes; frontier ← ptFr ]

/-- **The summand** (`SummandW`) of the matrices `pmr` and the equations `per`, its flag into
`dtag` and its list into `dres`. -/
def sumCall (pmr per dtag dres : Fin (nn MC CQ CF + 19)) : Code .standard (nn MC CQ CF + 19) :=
  ram[
  suPm ← pmr; suPe ← per; suDd ← dd; suBeta ← beta; suHalf ← half; suFr ← frontier;
  ⟪(SummandW.program CF).rename (bank MC CQ CF (hSU MC CQ CF))⟫;
  dtag ← suTag; dres ← suRes; frontier ← suFr ]

/-- **The balanced tail** (`BalTailW`) of the generators with inverses `pg2p`, the basis `psum`
and the transversals `pt1`, `pt2`, into `oH` and `oT`. -/
def balCall : Code .standard (nn MC CQ CF + 19) := ram[
  btPg2 ← pg2p; btPSb ← psum; btPt1 ← pt1; btPt2 ← pt2; btDd ← dd; btBeta ← beta;
  btHalf ← half; btFr ← frontier;
  ⟪(BalTailW.program MC).rename (bank MC CQ CF (hBT MC CQ CF))⟫;
  oH ← btResH; oT ← btResT; frontier ← btFr ]

end Codes

/-! ### The contracts of the wrappers -/

section Execs

variable (MC : MembershipCode M) (CQ : SimpleQuotientRepCode OL) (CF : FactorCode FO)

set_option maxHeartbeats 8000000 in
/-- **The symbol permutations of a list of matrices.** -/
theorem symCall_exec {w : ℕ} (hw : 2 ≤ w) (x : Data (nn MC CQ CF + 19))
    {P16 : QuotientSolvableRadicalOracle} {O15 : QuotientSocleOracle}
    {O11 : QuotientChiefSeriesOracle} {O6 : QuotientCentralizerOracle} {d f Lg L : ℕ}
    {S : List (GL (Fin d) ℤ)} {gens : List (GL (Fin d) ℤ)} {bs : List Bool}
    (gl ch nbr dst : Fin (nn MC CQ CF + 19)) (hch : ch.val < 96) (hnbr : nbr.val < 96)
    (hdst : dst.val < 96) (hdf : dst ≠ frontier)
    (hf : x.regs frontier = f) (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hgs : GLListAt w x.mem (x.regs gl) gens f)
    (hLg : ∀ g ∈ gens, ∀ i j, digitLen w (g.1 i j).natAbs ≤ Lg)
    (hρ : RhoDataAt M P16 O15 O11 O6 OL w x.mem S (x.regs pT) (x.regs pR) (x.regs pB)
      (x.regs nB) f)
    (hL : ∀ T ∈ Lemma10.factorsF P16 O15 O11 O6 S,
      T.length + (RadicalRemoval.radicalPerms P16 S).length ≤ L)
    (hbits : WordsAt x.mem (x.regs ch) (chainWords bs) f) (hnbits : x.regs nbr = bs.length)
    (hfit : Fits w (f + SymListW.alloc MC CQ d (Lemma10.factorsF P16 O15 O11 O6 S).length L
      (Lemma10.lemma10F M P16 O15 O11 O6 OL S).m bs.length gens.length)) :
    ∃ y, ExecWithin w (symCall MC CQ CF gl ch nbr dst) x y
        (SymListW.time MC CQ d (Lemma10.factorsF P16 O15 O11 O6 S).length Lg L
          (Lemma10.lemma10F M P16 O15 O11 O6 OL S).m bs.length gens.length + 20) ∧
      PermListAt w y.mem (y.regs dst) (gens.map (symChain (rho0 M P16 O15 O11 O6 OL S) bs).2)
        (y.regs frontier) ∧
      f ≤ y.regs frontier ∧
      y.regs frontier ≤ f + SymListW.alloc MC CQ d (Lemma10.factorsF P16 O15 O11 O6 S).length L
        (Lemma10.lemma10F M P16 O15 O11 O6 OL S).m bs.length gens.length ∧
      (∀ a < f, y.mem a = x.mem a) ∧ Keeps MC CQ CF x y [dst, frontier] := by
  unfold symCall
  wram_exec
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have g₁ : ∀ r : Fin (nn MC CQ CF + 19), r.val < 96 → x₁.regs r = x.regs r := by
    intro r hr
    have n₀ : r ≠ slPl := Fin.ne_of_val_ne (by show r.val ≠ 96; omega)
    have n₁ : r ≠ slPT := Fin.ne_of_val_ne (by show r.val ≠ 97; omega)
    have n₂ : r ≠ slPR := Fin.ne_of_val_ne (by show r.val ≠ 98; omega)
    have n₃ : r ≠ slPB := Fin.ne_of_val_ne (by show r.val ≠ 99; omega)
    have n₄ : r ≠ slNB := Fin.ne_of_val_ne (by show r.val ≠ 100; omega)
    have n₅ : r ≠ slBeta := Fin.ne_of_val_ne (by show r.val ≠ 101; omega)
    have n₆ : r ≠ slHalf := Fin.ne_of_val_ne (by show r.val ≠ 102; omega)
    have n₇ : r ≠ slPbits := Fin.ne_of_val_ne (by show r.val ≠ 103; omega)
    have n₈ : r ≠ slNbits := Fin.ne_of_val_ne (by show r.val ≠ 104; omega)
    have n₉ : r ≠ slFr := Fin.ne_of_val_ne (by show r.val ≠ 105; omega)
    subst hx₁
    wram_simp
  have e₀ : x₁.regs slPl = x.regs gl := by subst hx₁; wram_simp
  have e₁ : x₁.regs slPT = x.regs pT := by subst hx₁; wram_simp
  have e₂ : x₁.regs slPR = x.regs pR := by subst hx₁; wram_simp
  have e₃ : x₁.regs slPB = x.regs pB := by subst hx₁; wram_simp
  have e₄ : x₁.regs slNB = x.regs nB := by subst hx₁; wram_simp
  have e₅ : x₁.regs slBeta = radix w := by subst hx₁; wram_simp [hbeta]
  have e₆ : x₁.regs slHalf = w / 2 := by subst hx₁; wram_simp [hhalf]
  have e₇ : x₁.regs slPbits = x.regs ch := by subst hx₁; wram_simp
  have e₈ : x₁.regs slNbits = bs.length := by subst hx₁; wram_simp [hnbits]
  have e₉ : x₁.regs slFr = f := by subst hx₁; wram_simp [hf]
  obtain ⟨y₁, hy₁, c₁, c₂, -, c₄, c₅, -, hframe⟩ :=
    SymListW.exec_rename MC CQ (bank MC CQ CF (hSL MC CQ CF))
      (bank_injective MC CQ CF (hSL MC CQ CF)) hw x₁ (Lg := Lg) (L := L) (bs := bs)
      (show x₁.regs slFr = f from e₉) (show x₁.regs slBeta = radix w from e₅)
      (show x₁.regs slHalf = w / 2 from e₆)
      (show GLListAt w x₁.mem (x₁.regs slPl) gens f by rw [e₀, em₁]; exact hgs) hLg
      (show RhoDataAt M P16 O15 O11 O6 OL w x₁.mem S (x₁.regs slPT) (x₁.regs slPR)
        (x₁.regs slPB) (x₁.regs slNB) f by rw [e₁, e₂, e₃, e₄, em₁]; exact hρ) hL
      (show WordsAt x₁.mem (x₁.regs slPbits) (chainWords bs) f by rw [e₇, em₁]; exact hbits)
      (show x₁.regs slNbits = bs.length from e₈) hfit
  have k₁ : ∀ r : Fin (nn MC CQ CF + 19), r.val < 96 → y₁.regs r = x₁.regs r :=
    fun r hr => hframe r fun q => bank_ne MC CQ CF (hSL MC CQ CF) q r hr
  obtain ⟨F₁, hF₁⟩ : ∃ v, y₁.regs slFr = v := ⟨_, rfl⟩
  have c₁' : y₁.regs slRes = f := c₁
  have c₂' : PermListAt w y₁.mem f (gens.map (symChain (rho0 M P16 O15 O11 O6 OL S) bs).2) F₁ := by
    rw [← hF₁]; exact c₂
  have c₃' : f ≤ F₁ := by have := c₂'.1; omega
  have c₄' : F₁ ≤ f + SymListW.alloc MC CQ d (Lemma10.factorsF P16 O15 O11 O6 S).length L
      (Lemma10.lemma10F M P16 O15 O11 O6 OL S).m bs.length gens.length := by
    rw [← hF₁]; exact c₄
  refine WP.of_execWithin hy₁ ?_
  wram_exec [c₁', hF₁]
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
/-- **`B = End_A(T')`.** -/
theorem centCall_exec {w : ℕ} (hw : 2 ≤ w) (x : Data (nn MC CQ CF + 19)) {d : ℕ}
    {eqs Tb : List (Vec d)} {mats : List (Mat d)} {f β : ℕ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hdd : x.regs dd = d)
    (he : VecListAt w x.mem (x.regs psum) eqs.get f)
    (hT : VecListAt w x.mem (x.regs pTb2) Tb.get f)
    (hM : IsoMat.MatListAt w x.mem (x.regs pmats) mats f)
    (heb : ∀ r ∈ eqs, ∀ j, ratBits (r j) ≤ β) (hTb : ∀ t ∈ Tb, ∀ j, ratBits (t j) ≤ β)
    (hMb : ∀ n ∈ mats, ∀ i j, ratBits (n i j) ≤ β)
    (hfit : Fits w (f + HalvingToolsW.CentBasisW.alloc d eqs.length Tb.length mats.length β)) :
    ∃ y, ExecWithin w (centCall MC CQ CF) x y
        (HalvingToolsW.CentBasisW.time d eqs.length Tb.length mats.length β + 20) ∧
      IsoMat.MatListAt w y.mem (y.regs pBb) (centBasis eqs Tb mats) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧
      y.regs frontier ≤ f + HalvingToolsW.CentBasisW.alloc d eqs.length Tb.length mats.length β ∧
      (∀ a < f, y.mem a = x.mem a) ∧ Keeps MC CQ CF x y [pBb, frontier] := by
  unfold centCall
  wram_exec
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have g₁ : ∀ r : Fin (nn MC CQ CF + 19), r.val < 96 → x₁.regs r = x.regs r := by
    intro r hr
    have n₀ : r ≠ cbPe := Fin.ne_of_val_ne (by show r.val ≠ 232; omega)
    have n₁ : r ≠ cbPtb := Fin.ne_of_val_ne (by show r.val ≠ 233; omega)
    have n₂ : r ≠ cbPm := Fin.ne_of_val_ne (by show r.val ≠ 234; omega)
    have n₃ : r ≠ cbDd := Fin.ne_of_val_ne (by show r.val ≠ 235; omega)
    have n₄ : r ≠ cbBeta := Fin.ne_of_val_ne (by show r.val ≠ 236; omega)
    have n₅ : r ≠ cbHalf := Fin.ne_of_val_ne (by show r.val ≠ 237; omega)
    have n₆ : r ≠ cbFr := Fin.ne_of_val_ne (by show r.val ≠ 238; omega)
    subst hx₁
    wram_simp
  have e₀ : x₁.regs cbPe = x.regs psum := by subst hx₁; wram_simp
  have e₁ : x₁.regs cbPtb = x.regs pTb2 := by subst hx₁; wram_simp
  have e₂ : x₁.regs cbPm = x.regs pmats := by subst hx₁; wram_simp
  have e₃ : x₁.regs cbDd = d := by subst hx₁; wram_simp [hdd]
  have e₄ : x₁.regs cbBeta = radix w := by subst hx₁; wram_simp [hbeta]
  have e₅ : x₁.regs cbHalf = w / 2 := by subst hx₁; wram_simp [hhalf]
  have e₆ : x₁.regs cbFr = f := by subst hx₁; wram_simp [hf]
  obtain ⟨y₁, hy₁, -, c₂, c₃, c₄, c₅, -, -, -, -, -, -, hframe⟩ :=
    HalvingToolsW.CentBasisW.exec_rename (bank MC CQ CF (hCB MC CQ CF))
      (bank_injective MC CQ CF (hCB MC CQ CF)) hw x₁ (β := β)
      (show x₁.regs cbBeta = radix w from e₄) (show x₁.regs cbHalf = w / 2 from e₅)
      (show x₁.regs cbFr = f from e₆) (show x₁.regs cbDd = d from e₃)
      (show VecListAt w x₁.mem (x₁.regs cbPe) eqs.get f by rw [e₀, em₁]; exact he)
      (show VecListAt w x₁.mem (x₁.regs cbPtb) Tb.get f by rw [e₁, em₁]; exact hT)
      (show IsoMat.MatListAt w x₁.mem (x₁.regs cbPm) mats f by rw [e₂, em₁]; exact hM)
      heb hTb hMb hfit
  have k₁ : ∀ r : Fin (nn MC CQ CF + 19), r.val < 96 → y₁.regs r = x₁.regs r :=
    fun r hr => hframe r fun q => bank_ne MC CQ CF (hCB MC CQ CF) q r hr
  obtain ⟨F₁, hF₁⟩ : ∃ v, y₁.regs cbFr = v := ⟨_, rfl⟩
  obtain ⟨R₁, hR₁⟩ : ∃ v, y₁.regs cbRes = v := ⟨_, rfl⟩
  have c₂' : IsoMat.MatListAt w y₁.mem R₁ (centBasis eqs Tb mats) F₁ := by
    rw [← hR₁, ← hF₁]; exact c₂
  have c₃' : f ≤ F₁ := by rw [← hF₁]; exact c₃
  have c₄' : F₁ ≤ f + HalvingToolsW.CentBasisW.alloc d eqs.length Tb.length mats.length β := by
    rw [← hF₁]; exact c₄
  refine WP.of_execWithin hy₁ ?_
  wram_exec [hR₁, hF₁]
  refine ⟨?_, ?_, ?_, fun a ha => ?_, fun i hi hW => ?_⟩
  · simp only [Data.set_regs, Data.set_mem]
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
/-- **The algebra `A` of integral matrices.** -/
theorem algCall_exec {w : ℕ} (hw : 2 ≤ w) (x : Data (nn MC CQ CF + 19)) {d : ℕ}
    {gens : List (Mat d)} {N f : ℕ} (hbeta : x.regs beta = radix w)
    (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f) (hdd : x.regs dd = d)
    (hG : IsoMat.MatListAt w x.mem (x.regs pmats) gens f) (hgen : ∀ g ∈ gens, IsoAlg.Scaled g 1 N)
    (hfit : Fits w (f + IsoAlgBasisW.alloc d gens.length (IsoAlg.wordBits d 1 N (d * d + 1)))) :
    ∃ y, ExecWithin w (algCall MC CQ CF) x y
        (IsoAlgBasisW.time d gens.length (IsoAlg.wordBits d 1 N (d * d + 1)) + 20) ∧
      IsoMat.MatListAt w y.mem (y.regs pAb) (algBasis gens) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧
      y.regs frontier ≤ f + IsoAlgBasisW.alloc d gens.length (IsoAlg.wordBits d 1 N (d * d + 1)) ∧
      (∀ a < f, y.mem a = x.mem a) ∧ Keeps MC CQ CF x y [pAb, frontier] := by
  unfold algCall
  wram_exec
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have g₁ : ∀ r : Fin (nn MC CQ CF + 19), r.val < 96 → x₁.regs r = x.regs r := by
    intro r hr
    have n₀ : r ≠ abPg := Fin.ne_of_val_ne (by show r.val ≠ 256; omega)
    have n₁ : r ≠ abDd := Fin.ne_of_val_ne (by show r.val ≠ 257; omega)
    have n₂ : r ≠ abBeta := Fin.ne_of_val_ne (by show r.val ≠ 258; omega)
    have n₃ : r ≠ abHalf := Fin.ne_of_val_ne (by show r.val ≠ 259; omega)
    have n₄ : r ≠ abFr := Fin.ne_of_val_ne (by show r.val ≠ 260; omega)
    subst hx₁
    wram_simp
  have e₀ : x₁.regs abPg = x.regs pmats := by subst hx₁; wram_simp
  have e₁ : x₁.regs abDd = d := by subst hx₁; wram_simp [hdd]
  have e₂ : x₁.regs abBeta = radix w := by subst hx₁; wram_simp [hbeta]
  have e₃ : x₁.regs abHalf = w / 2 := by subst hx₁; wram_simp [hhalf]
  have e₄ : x₁.regs abFr = f := by subst hx₁; wram_simp [hf]
  obtain ⟨y₁, hy₁, ⟨c₁, c₂, c₃, c₄, -, -, -, -⟩, hframe⟩ := ExecWithin.rename_post
    (bank_injective MC CQ CF (hAB MC CQ CF))
    (IsoAlgBasisW.exec_scaled hw (x₁.comap (bank MC CQ CF (hAB MC CQ CF))) (gens := gens) (D := 1)
      (N := N) (show x₁.regs abBeta = radix w from e₂) (show x₁.regs abHalf = w / 2 from e₃)
      (show x₁.regs abFr = f from e₄) (show x₁.regs abDd = d from e₁)
      (show IsoMat.MatListAt w x₁.mem (x₁.regs abPg) gens f by rw [e₀, em₁]; exact hG)
      one_pos hgen hfit)
  have k₁ : ∀ r : Fin (nn MC CQ CF + 19), r.val < 96 → y₁.regs r = x₁.regs r :=
    fun r hr => hframe r fun q => bank_ne MC CQ CF (hAB MC CQ CF) q r hr
  obtain ⟨F₁, hF₁⟩ : ∃ v, y₁.regs abFr = v := ⟨_, rfl⟩
  obtain ⟨R₁, hR₁⟩ : ∃ v, y₁.regs abRes = v := ⟨_, rfl⟩
  have c₁' : IsoMat.MatListAt w y₁.mem R₁ (algBasis gens) F₁ := by
    rw [← hR₁, ← hF₁]; exact c₁
  have c₂' : f ≤ F₁ := by rw [← hF₁]; exact c₂
  have c₃' : F₁ ≤ f + IsoAlgBasisW.alloc d gens.length (IsoAlg.wordBits d 1 N (d * d + 1)) := by
    rw [← hF₁]; exact c₃
  have c₄' : ∀ a < f, y₁.mem a = x₁.mem a := c₄
  refine WP.of_execWithin hy₁ ?_
  wram_exec [hR₁, hF₁]
  refine ⟨?_, ?_, ?_, fun a ha => ?_, fun i hi hW => ?_⟩
  · simp only [Data.set_regs, Data.set_mem]
    exact c₁'
  · wram_simp
    exact c₂'
  · wram_simp
    exact c₃'
  · wram_simp
    rw [c₄' a ha, em₁]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hW
    obtain ⟨h₁, h₂⟩ := hW
    simp only [Data.set_regs, Function.update_of_ne h₁, Function.update_of_ne h₂]
    rw [k₁ i hi, g₁ i hi]

set_option maxHeartbeats 8000000 in
/-- **The dimension of the restrictions.** -/
theorem rrCall_exec {w : ℕ} (hw : 2 ≤ w) (x : Data (nn MC CQ CF + 19)) {d : ℕ}
    {Tb : List (Vec d)} {Xs : List (Mat d)} {f β ℓ : ℕ} (xs dst : Fin (nn MC CQ CF + 19))
    (hdst : dst.val < 96) (hdf : dst ≠ frontier)
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hdd : x.regs dd = d)
    (hXs : IsoMat.MatListAt w x.mem (x.regs xs) Xs f)
    (hTb : VecListAt w x.mem (x.regs pTb2) Tb.get f)
    (hXb : ∀ X ∈ Xs, ∀ i j, ratBits (X i j) ≤ β) (hXd : ∀ X ∈ Xs, ∀ i j, ratDigits w (X i j) ≤ ℓ)
    (hTbb : ∀ t ∈ Tb, ∀ j, ratBits (t j) ≤ β) (hTbd : ∀ t ∈ Tb, ∀ j, ratDigits w (t j) ≤ ℓ)
    (hfit : Fits w (f + HalvingToolsW.ResRankW.alloc Xs.length Tb.length d β ℓ)) :
    ∃ y, ExecWithin w (rrCall MC CQ CF xs dst) x y
        (HalvingToolsW.ResRankW.time Xs.length Tb.length d β ℓ + 20) ∧
      y.regs dst = resRank Tb Xs ∧
      f ≤ y.regs frontier ∧
      y.regs frontier ≤ f + HalvingToolsW.ResRankW.alloc Xs.length Tb.length d β ℓ ∧
      (∀ a < f, y.mem a = x.mem a) ∧ Keeps MC CQ CF x y [dst, frontier] := by
  unfold rrCall
  wram_exec
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have g₁ : ∀ r : Fin (nn MC CQ CF + 19), r.val < 96 → x₁.regs r = x.regs r := by
    intro r hr
    have n₀ : r ≠ rrPx := Fin.ne_of_val_ne (by show r.val ≠ 230; omega)
    have n₁ : r ≠ rrPtb := Fin.ne_of_val_ne (by show r.val ≠ 231; omega)
    have n₂ : r ≠ rrDd := Fin.ne_of_val_ne (by show r.val ≠ 232; omega)
    have n₃ : r ≠ rrBeta := Fin.ne_of_val_ne (by show r.val ≠ 233; omega)
    have n₄ : r ≠ rrHalf := Fin.ne_of_val_ne (by show r.val ≠ 234; omega)
    have n₅ : r ≠ rrFr := Fin.ne_of_val_ne (by show r.val ≠ 235; omega)
    subst hx₁
    wram_simp
  have e₀ : x₁.regs rrPx = x.regs xs := by subst hx₁; wram_simp
  have e₁ : x₁.regs rrPtb = x.regs pTb2 := by subst hx₁; wram_simp
  have e₂ : x₁.regs rrDd = d := by subst hx₁; wram_simp [hdd]
  have e₃ : x₁.regs rrBeta = radix w := by subst hx₁; wram_simp [hbeta]
  have e₄ : x₁.regs rrHalf = w / 2 := by subst hx₁; wram_simp [hhalf]
  have e₅ : x₁.regs rrFr = f := by subst hx₁; wram_simp [hf]
  obtain ⟨y₁, hy₁, c₁, -, -, c₃, c₄, c₅, -, -, -, -, -, hframe⟩ :=
    HalvingToolsW.ResRankW.exec_rename (bank MC CQ CF (hRR MC CQ CF))
      (bank_injective MC CQ CF (hRR MC CQ CF)) hw x₁ (Tb := Tb) (Xs := Xs) (β := β) (ℓ := ℓ)
      (show x₁.regs rrBeta = radix w from e₃) (show x₁.regs rrHalf = w / 2 from e₄)
      (show x₁.regs rrFr = f from e₅) (show x₁.regs rrDd = d from e₂)
      (show IsoMat.MatListAt w x₁.mem (x₁.regs rrPx) Xs f by rw [e₀, em₁]; exact hXs)
      (show VecListAt w x₁.mem (x₁.regs rrPtb) Tb.get f by rw [e₁, em₁]; exact hTb)
      hXb hXd hTbb hTbd hfit
  have k₁ : ∀ r : Fin (nn MC CQ CF + 19), r.val < 96 → y₁.regs r = x₁.regs r :=
    fun r hr => hframe r fun q => bank_ne MC CQ CF (hRR MC CQ CF) q r hr
  obtain ⟨F₁, hF₁⟩ : ∃ v, y₁.regs rrFr = v := ⟨_, rfl⟩
  have c₁' : y₁.regs rrRk = resRank Tb Xs := c₁
  have c₃' : f ≤ F₁ := by rw [← hF₁]; exact c₃
  have c₄' : F₁ ≤ f + HalvingToolsW.ResRankW.alloc Xs.length Tb.length d β ℓ := by
    rw [← hF₁]; exact c₄
  refine WP.of_execWithin hy₁ ?_
  wram_exec [c₁', hF₁]
  refine ⟨?_, ?_, ?_, fun a ha => ?_, fun i hi hW => ?_⟩
  · simp only [Data.set_regs]
    rw [Function.update_of_ne hdf, Function.update_self]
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
/-- **A product of transversals.** -/
theorem prodCall_exec {w : ℕ} (hw : 2 ≤ w) (x : Data (nn MC CQ CF + 19)) {d L f : ℕ}
    {T₁ T₂ : List (GL (Fin d) ℤ)} (a b dst : Fin (nn MC CQ CF + 19)) (hb : b.val < 96)
    (hdst : dst.val < 96) (hdf : dst ≠ frontier)
    (hbeta : x.regs beta = radix w) (hf : x.regs frontier = f)
    (hT₁ : TupleTransporterW.GLPairListAt w x.mem (x.regs a) T₁ f)
    (hT₂ : TupleTransporterW.GLPairListAt w x.mem (x.regs b) T₂ f)
    (hL₁ : ∀ t ∈ T₁, ∀ r c, digitLen w (t.1 r c).natAbs ≤ L ∧ digitLen w (t⁻¹.1 r c).natAbs ≤ L)
    (hL₂ : ∀ t ∈ T₂, ∀ r c, digitLen w (t.1 r c).natAbs ≤ L ∧ digitLen w (t⁻¹.1 r c).natAbs ≤ L)
    (hfit : Fits w (f + RemoveRadicalW.ProdTransW.alloc T₁.length T₂.length d L)) :
    ∃ y, ExecWithin w (prodCall MC CQ CF a b dst) x y
        (RemoveRadicalW.ProdTransW.time T₁.length T₂.length d L + 20) ∧
      TupleTransporterW.GLPairListAt w y.mem (y.regs dst) (prodTransversal T₁ T₂)
        (y.regs frontier) ∧
      f ≤ y.regs frontier ∧
      y.regs frontier ≤ f + RemoveRadicalW.ProdTransW.alloc T₁.length T₂.length d L ∧
      (∀ c < f, y.mem c = x.mem c) ∧ Keeps MC CQ CF x y [dst, frontier] := by
  unfold prodCall
  wram_exec
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have g₁ : ∀ r : Fin (nn MC CQ CF + 19), r.val < 96 → x₁.regs r = x.regs r := by
    intro r hr
    have n₀ : r ≠ ptP1 := Fin.ne_of_val_ne (by show r.val ≠ 180; omega)
    have n₁ : r ≠ ptP2 := Fin.ne_of_val_ne (by show r.val ≠ 181; omega)
    have n₂ : r ≠ ptBeta := Fin.ne_of_val_ne (by show r.val ≠ 182; omega)
    have n₃ : r ≠ ptFr := Fin.ne_of_val_ne (by show r.val ≠ 183; omega)
    subst hx₁
    wram_simp
  have e₀ : x₁.regs ptP1 = x.regs a := by subst hx₁; wram_simp
  have e₁ : x₁.regs ptP2 = x.regs b := by subst hx₁; wram_simp
  have e₂ : x₁.regs ptBeta = radix w := by subst hx₁; wram_simp [hbeta]
  have e₃ : x₁.regs ptFr = f := by subst hx₁; wram_simp [hf]
  obtain ⟨y₁, hy₁, c₁, c₂, c₃, c₄, -, -, -, hframe⟩ :=
    RemoveRadicalW.ProdTransW.exec_rename (bank MC CQ CF (hPT MC CQ CF))
      (bank_injective MC CQ CF (hPT MC CQ CF)) hw x₁ (L := L)
      (show x₁.regs ptFr = f from e₃) (show x₁.regs ptBeta = radix w from e₂)
      (show TupleTransporterW.GLPairListAt w x₁.mem (x₁.regs ptP1) T₁ f by
        rw [e₀, em₁]; exact hT₁)
      (show TupleTransporterW.GLPairListAt w x₁.mem (x₁.regs ptP2) T₂ f by
        rw [e₁, em₁]; exact hT₂)
      hL₁ hL₂ hfit
  have k₁ : ∀ r : Fin (nn MC CQ CF + 19), r.val < 96 → y₁.regs r = x₁.regs r :=
    fun r hr => hframe r fun q => bank_ne MC CQ CF (hPT MC CQ CF) q r hr
  obtain ⟨F₁, hF₁⟩ : ∃ v, y₁.regs ptFr = v := ⟨_, rfl⟩
  have c₁' : y₁.regs ptRes = f := c₁
  have c₂' : TupleTransporterW.GLPairListAt w y₁.mem f (prodTransversal T₁ T₂) F₁ := by
    rw [← hF₁]; exact c₂
  have c₃' : F₁ ≤ f + RemoveRadicalW.ProdTransW.alloc T₁.length T₂.length d L := by
    rw [← hF₁]; exact c₃
  have c₅' : f ≤ F₁ := by have := c₂'.1; omega
  refine WP.of_execWithin hy₁ ?_
  wram_exec [c₁', hF₁]
  refine ⟨?_, ?_, ?_, fun c hc => ?_, fun i hi hW => ?_⟩
  · simp only [Data.set_regs, Data.set_mem]
    rw [Function.update_of_ne hdf, Function.update_self]
    exact c₂'
  · wram_simp
    exact c₅'
  · wram_simp
    exact c₃'
  · wram_simp
    rw [c₄ c hc, em₁]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hW
    obtain ⟨h₁, h₂⟩ := hW
    simp only [Data.set_regs, Function.update_of_ne h₁, Function.update_of_ne h₂]
    rw [k₁ i hi, g₁ i hi]

set_option maxHeartbeats 8000000 in
/-- **The summand.** -/
theorem sumCall_exec {w : ℕ} (hw : 2 ≤ w) (x : Data (nn MC CQ CF + 19)) {d : ℕ}
    {mats : List (Isotypic.Mat d)} {eqs : List (Vec d)} {N be f : ℕ}
    (pmr per dtag dres : Fin (nn MC CQ CF + 19)) (hper : per.val < 96) (hdt : dtag.val < 96)
    (hdr : dres.val < 96) (htr : dtag ≠ dres) (htf : dtag ≠ frontier) (hrf : dres ≠ frontier)
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hdd : x.regs dd = d) (hM : IsoMat.MatListAt w x.mem (x.regs pmr) mats f)
    (he : VecListAt w x.mem (x.regs per) eqs.get f)
    (hint : ∀ X ∈ mats, IsoAlg.Scaled X 1 N) (heb : ∀ v ∈ eqs, ∀ j, ratBits (v j) ≤ be)
    (hfit : Fits w (f + SummandW.alloc CF mats eqs.length N be)) :
    ∃ y, ExecWithin w (sumCall MC CQ CF pmr per dtag dres) x y
        (SummandW.time CF mats eqs.length N be + 20) ∧
      y.regs dtag = (if (summandF FO d mats eqs).1 = true then 1 else 0) ∧
      VecListAt w y.mem (y.regs dres) (summandF FO d mats eqs).2.get (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + SummandW.alloc CF mats eqs.length N be ∧
      (∀ a < f, y.mem a = x.mem a) ∧ Keeps MC CQ CF x y [dtag, dres, frontier] := by
  unfold sumCall
  wram_exec
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have g₁ : ∀ r : Fin (nn MC CQ CF + 19), r.val < 96 → x₁.regs r = x.regs r := by
    intro r hr
    have n₀ : r ≠ suPm := Fin.ne_of_val_ne (by show r.val ≠ 96; omega)
    have n₁ : r ≠ suPe := Fin.ne_of_val_ne (by show r.val ≠ 97; omega)
    have n₂ : r ≠ suDd := Fin.ne_of_val_ne (by show r.val ≠ 98; omega)
    have n₃ : r ≠ suBeta := Fin.ne_of_val_ne (by show r.val ≠ 99; omega)
    have n₄ : r ≠ suHalf := Fin.ne_of_val_ne (by show r.val ≠ 100; omega)
    have n₅ : r ≠ suFr := Fin.ne_of_val_ne (by show r.val ≠ 101; omega)
    subst hx₁
    wram_simp
  have e₀ : x₁.regs suPm = x.regs pmr := by subst hx₁; wram_simp
  have e₁ : x₁.regs suPe = x.regs per := by subst hx₁; wram_simp
  have e₂ : x₁.regs suDd = d := by subst hx₁; wram_simp [hdd]
  have e₃ : x₁.regs suBeta = radix w := by subst hx₁; wram_simp [hbeta]
  have e₄ : x₁.regs suHalf = w / 2 := by subst hx₁; wram_simp [hhalf]
  have e₅ : x₁.regs suFr = f := by subst hx₁; wram_simp [hf]
  obtain ⟨y₁, hy₁, c₁, c₂, c₃, c₄, c₅, -, -, -, -, -, hframe⟩ :=
    SummandW.exec_rename CF (bank MC CQ CF (hSU MC CQ CF)) (bank_injective MC CQ CF (hSU MC CQ CF))
      hw x₁ (mats := mats) (eqs := eqs) (N := N) (be := be)
      (show x₁.regs suBeta = radix w from e₃) (show x₁.regs suHalf = w / 2 from e₄)
      (show x₁.regs suFr = f from e₅) (show x₁.regs suDd = d from e₂)
      (show IsoMat.MatListAt w x₁.mem (x₁.regs suPm) mats f by rw [e₀, em₁]; exact hM)
      (show VecListAt w x₁.mem (x₁.regs suPe) eqs.get f by rw [e₁, em₁]; exact he)
      hint heb hfit
  have k₁ : ∀ r : Fin (nn MC CQ CF + 19), r.val < 96 → y₁.regs r = x₁.regs r :=
    fun r hr => hframe r fun q => bank_ne MC CQ CF (hSU MC CQ CF) q r hr
  obtain ⟨F₁, hF₁⟩ : ∃ v, y₁.regs suFr = v := ⟨_, rfl⟩
  obtain ⟨R₁, hR₁⟩ : ∃ v, y₁.regs suRes = v := ⟨_, rfl⟩
  obtain ⟨G₁, hG₁⟩ : ∃ v, y₁.regs suTag = v := ⟨_, rfl⟩
  have c₁' : G₁ = (if (summandF FO d mats eqs).1 = true then 1 else 0) := by rw [← hG₁]; exact c₁
  have c₂' : VecListAt w y₁.mem R₁ (summandF FO d mats eqs).2.get F₁ := by
    rw [← hR₁, ← hF₁]; exact c₂
  have c₃' : f ≤ F₁ := by rw [← hF₁]; exact c₃
  have c₄' : F₁ ≤ f + SummandW.alloc CF mats eqs.length N be := by rw [← hF₁]; exact c₄
  refine WP.of_execWithin hy₁ ?_
  wram_exec [hG₁, hR₁, hF₁]
  refine ⟨?_, ?_, ?_, ?_, fun a ha => ?_, fun i hi hW => ?_⟩
  · simp only [Data.set_regs]
    rw [Function.update_of_ne htf, Function.update_of_ne htr, Function.update_self]
    exact c₁'
  · simp only [Data.set_regs, Data.set_mem]
    rw [Function.update_of_ne hrf, Function.update_self]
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
set_option maxRecDepth 8000 in
/-- **The balanced tail.** -/
theorem balCall_exec {w : ℕ} (hw : 2 ≤ w) (x : Data (nn MC CQ CF + 19)) {d f : ℕ}
    {Q : Matrix (Fin d) (Fin d) ℚ} {g₂ t₁ t₂ : List (GL (Fin d) ℤ)} {Sb : List (Vec d)} {βS : ℕ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hdd : x.regs dd = d)
    (hg₂ : TupleTransporterW.GLPairListAt w x.mem (x.regs pg2p) g₂ f)
    (hSb : VecListAt w x.mem (x.regs psum) Sb.get f)
    (ht₁ : GLListAt w x.mem (x.regs pt1) t₁ f) (ht₂ : GLListAt w x.mem (x.regs pt2) t₂ f)
    (hQ : Q.PosDef) (hiso₂ : ∀ g ∈ g₂, IsQIsometry Q g) (hiso₁ : ∀ t ∈ t₁, IsQIsometry Q t)
    (hisoT : ∀ t ∈ t₂, IsQIsometry Q t) (hβS : ∀ v ∈ Sb, ∀ j, ratBits (v j) ≤ βS)
    (hfit : Fits w (f + BalTailW.cost MC Q g₂ Sb t₁ t₂ βS)) :
    ∃ y, ExecWithin w (balCall MC CQ CF) x y (BalTailW.cost MC Q g₂ Sb t₁ t₂ βS + 20) ∧
      GLListAt w y.mem (y.regs oH) (stabF M g₂ vecAct spanEqB Sb).1 (y.regs frontier) ∧
      TupleTransporterW.GLPairListAt w y.mem (y.regs oT)
        (prodTransversal t₁ (prodTransversal t₂ (stabF M g₂ vecAct spanEqB Sb).2))
        (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + BalTailW.cost MC Q g₂ Sb t₁ t₂ βS ∧
      (∀ a < f, y.mem a = x.mem a) ∧ Keeps MC CQ CF x y [oH, oT, frontier] := by
  unfold balCall
  wram_exec
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have g₁ : ∀ r : Fin (nn MC CQ CF + 19), r.val < 96 → x₁.regs r = x.regs r := by
    intro r hr
    have n₀ : r ≠ btPg2 := Fin.ne_of_val_ne (by show r.val ≠ 96; omega)
    have n₁ : r ≠ btPSb := Fin.ne_of_val_ne (by show r.val ≠ 97; omega)
    have n₂ : r ≠ btPt1 := Fin.ne_of_val_ne (by show r.val ≠ 98; omega)
    have n₃ : r ≠ btPt2 := Fin.ne_of_val_ne (by show r.val ≠ 99; omega)
    have n₄ : r ≠ btDd := Fin.ne_of_val_ne (by show r.val ≠ 100; omega)
    have n₅ : r ≠ btBeta := Fin.ne_of_val_ne (by show r.val ≠ 101; omega)
    have n₆ : r ≠ btHalf := Fin.ne_of_val_ne (by show r.val ≠ 102; omega)
    have n₇ : r ≠ btFr := Fin.ne_of_val_ne (by show r.val ≠ 103; omega)
    subst hx₁
    wram_simp
  have e₀ : x₁.regs btPg2 = x.regs pg2p := by subst hx₁; wram_simp
  have e₁ : x₁.regs btPSb = x.regs psum := by subst hx₁; wram_simp
  have e₂ : x₁.regs btPt1 = x.regs pt1 := by subst hx₁; wram_simp
  have e₃ : x₁.regs btPt2 = x.regs pt2 := by subst hx₁; wram_simp
  have e₄ : x₁.regs btDd = d := by subst hx₁; wram_simp [hdd]
  have e₅ : x₁.regs btBeta = radix w := by subst hx₁; wram_simp [hbeta]
  have e₆ : x₁.regs btHalf = w / 2 := by subst hx₁; wram_simp [hhalf]
  have e₇ : x₁.regs btFr = f := by subst hx₁; wram_simp [hf]
  obtain ⟨y₁, hy₁, ⟨c₁, c₂, c₃, c₄, c₅, -⟩, hframe⟩ := ExecWithin.rename_post
    (bank_injective MC CQ CF (hBT MC CQ CF))
    (BalTailW.exec MC hw (x₁.comap (bank MC CQ CF (hBT MC CQ CF))) (Q := Q) (g₂ := g₂) (t₁ := t₁)
      (t₂ := t₂) (Sb := Sb) (βS := βS)
      (show x₁.regs btBeta = radix w from e₅) (show x₁.regs btHalf = w / 2 from e₆)
      (show x₁.regs btFr = f from e₇) (show x₁.regs btDd = d from e₄)
      (show TupleTransporterW.GLPairListAt w x₁.mem (x₁.regs btPg2) g₂ f by
        rw [e₀, em₁]; exact hg₂)
      (show VecListAt w x₁.mem (x₁.regs btPSb) Sb.get f by rw [e₁, em₁]; exact hSb)
      (show GLListAt w x₁.mem (x₁.regs btPt1) t₁ f by rw [e₂, em₁]; exact ht₁)
      (show GLListAt w x₁.mem (x₁.regs btPt2) t₂ f by rw [e₃, em₁]; exact ht₂)
      hQ hiso₂ hiso₁ hisoT hβS hfit)
  have k₁ : ∀ r : Fin (nn MC CQ CF + 19), r.val < 96 → y₁.regs r = x₁.regs r :=
    fun r hr => hframe r fun q => bank_ne MC CQ CF (hBT MC CQ CF) q r hr
  obtain ⟨F₁, hF₁⟩ : ∃ v, y₁.regs btFr = v := ⟨_, rfl⟩
  obtain ⟨H₁, hH₁⟩ : ∃ v, y₁.regs btResH = v := ⟨_, rfl⟩
  obtain ⟨T₁, hT₁⟩ : ∃ v, y₁.regs btResT = v := ⟨_, rfl⟩
  have c₁' : GLListAt w y₁.mem H₁ (stabF M g₂ vecAct spanEqB Sb).1 F₁ := by
    rw [← hH₁, ← hF₁]; exact c₁
  have c₂' : TupleTransporterW.GLPairListAt w y₁.mem T₁
      (prodTransversal t₁ (prodTransversal t₂ (stabF M g₂ vecAct spanEqB Sb).2)) F₁ := by
    rw [← hT₁, ← hF₁]; exact c₂
  have c₃' : f ≤ F₁ := by rw [← hF₁]; exact c₃
  have c₄' : F₁ ≤ f + BalTailW.cost MC Q g₂ Sb t₁ t₂ βS := by rw [← hF₁]; exact c₄
  have c₅' : ∀ a < f, y₁.mem a = x₁.mem a := c₅
  refine WP.of_execWithin hy₁ ?_
  wram_exec [hH₁, hT₁, hF₁]
  refine ⟨?_, ?_, ?_, ?_, fun a ha => ?_, fun i hi hW => ?_⟩
  all_goals try wram_simp
  · exact c₁'
  · exact c₂'
  · exact c₃'
  · exact c₄'
  · rw [c₅' a ha, em₁]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hW
    obtain ⟨h₁, h₂, h₃⟩ := hW
    simp only [Data.set_regs, Function.update_of_ne h₁, Function.update_of_ne h₂,
      Function.update_of_ne h₃]
    rw [k₁ i hi, g₁ i hi]

end Execs

end StepW

end SingleExponentialLIP.WordRAM.Lemma16W
