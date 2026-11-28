import SingleExponentialLIP.WordRAM.Linear.Lemma16WF

/-!
# Lemma 16 on the word RAM: the loop, relative to the step and terminal contracts

Lemma 16 of *Lattice Isomorphism in Single-Exponential Time via the Geometry of Shortest Vectors*
(*A balanced subspace with a small orbit*, Section 5.1) runs "Apply Lemma 14 until a balanced sum
is returned or `m ≤ 1`" (`Algorithm.BalancedSplitF.loopF`, on first-order states `loopD` of
`WordRAM/Linear/Lemma16WF.lean`). This file runs that loop on the word RAM, relative to two
contracts in the shape of the cited contracts (`CitedRun`; total time bounds that also bound the
cells used), with fixed role registers:

* `StepCode M FO P16 O15 O11 O6 OL`: one halving step `halvingStepD M FO s₀ D` (Lemma 14) from a
  first-order state `D` in memory (`StateAt`) and the data of Lemma 10's action (`RhoDataAt`),
  under the validity `StepValid` that holds inside the guard (`Q` positive definite, isometric
  generators, `StateInv`, at least two symbols); the outcome in memory is `StepOutAt`;
* `TermCode M`: the terminal case `terminalF` (`termOut`).

The loop program `LoopW.loop SC TC` (one fixed program; its code depends only on the two codes)
keeps the state, the accumulated transversal (`GLPairListAt`), the fuel and a done flag in
registers; each iteration either runs the terminal code (fuel `0` or at most one symbol), or runs
the step and multiplies the transversals (`RemoveRadicalW.ProdTransW`), then stops on a balanced
outcome. **`LoopW.loop_exec`** refines `loopD` exactly, within `loopTime` (defined by the same
recursion as `loopD`, from the contract bounds and `ProdTransW`'s bounds at the actual lengths).
The validity of the next states is Lemma 14 at Level F (`halvingStepF_spec`, assuming [KP89] and
a Jordan constant), transported by `halvingStepF_eq`.

No numbered statement of the paper is proved here.
-/

namespace SingleExponentialLIP.WordRAM.Lemma16W

open Cslib.WordRAM Cslib.WordRAM.Multiword
open Algorithm Algorithm.BalancedSplitF Algorithm.PairStabilizer

variable {d : ℕ}

/-! ### The terminal output and the outcomes in memory -/

/-- **The output of the terminal case** (`terminalF_eq`): the kernel of the action on a basis of
`T`, the transversal multiplied by its transversal, and the first `⌈d/3⌉` basis vectors. -/
def termOut (M : MembershipOracle) (D : HData d) (tr : List (GL (Fin d) ℤ)) :
    List (GL (Fin d) ℤ) × List (GL (Fin d) ℤ) × List (Vec d) :=
  ((stabF M D.gens vecAct (fun a b => decide (a = b)) (eqsBasis D.eqs)).1,
    prodTransversal tr (stabF M D.gens vecAct (fun a b => decide (a = b)) (eqsBasis D.eqs)).2,
    (eqsBasis D.eqs).take ((d + 2) / 3))

/-- `terminalF` is `termOut` (by definition). -/
theorem terminalF_eq_termOut (M : MembershipOracle) (s₀ : SymAct d) (D : HData d)
    (tr : List (GL (Fin d) ℤ)) : terminalF M (D.toHState s₀) tr = termOut M D tr :=
  rfl

/-- **The outcome of a halving step in memory**: a balanced outcome `(H, tr, S)` is the tag `0`
with `H` (`GLListAt`), `tr` (`GLPairListAt`) and `S` (`VecListAt`); a new state `(D, tr)` is the
tag `1` with `D` (`StateAt`) and `tr` (`GLPairListAt`). -/
def StepOutAt (w : ℕ) (mem : ℕ → ℕ) (s₀ : SymAct d) (o : StepOutD d)
    (tag oH oT oS m pgl pgp pperm pbits nbits peqs f : ℕ) : Prop :=
  match o with
  | .balanced H tr S => tag = 0 ∧ GLListAt w mem oH H f ∧
      TupleTransporterW.GLPairListAt w mem oT tr f ∧ VecListAt w mem oS S.get f
  | .next D tr => tag = 1 ∧ StateAt w mem s₀ D m pgl pgp pperm pbits nbits peqs f ∧
      TupleTransporterW.GLPairListAt w mem oT tr f

/-- **The validity of a halving step**, which holds inside the guard: `Q` positive definite, the
generators `S` of `G` are `Q`-isometries, `d ≥ 2`, the state satisfies (21) (`StateInv`), its group
lies in `G`, and there are at least two symbols. -/
structure StepValid (s₀ : SymAct d) (Q : Matrix (Fin d) (Fin d) ℚ) (S : List (GL (Fin d) ℤ))
    (D : HData d) : Prop where
  /-- `Q` is positive definite. -/
  posDef : Q.PosDef
  /-- The generators of `G` are isometries. -/
  iso : ∀ g ∈ S, IsQIsometry Q g
  /-- `d ≥ 2`. -/
  two_le : 2 ≤ d
  /-- The invariant (21). -/
  inv : StateInv Q (D.toHState s₀)
  /-- `Γ ≤ G`. -/
  le : closureList D.gens ≤ closureList S
  /-- At least two symbols. -/
  m_ge : 2 ≤ (symChain s₀ D.bits).1

/-- **The validity of the terminal case**: `Q` positive definite, isometric generators of `G`,
`Γ ≤ G` and the transversal in `G`. -/
structure TermValid (Q : Matrix (Fin d) (Fin d) ℚ) (S : List (GL (Fin d) ℤ)) (D : HData d)
    (tr : List (GL (Fin d) ℤ)) : Prop where
  /-- `Q` is positive definite. -/
  posDef : Q.PosDef
  /-- The generators of `G` are isometries. -/
  iso : ∀ g ∈ S, IsQIsometry Q g
  /-- `Γ ≤ G`. -/
  le : closureList D.gens ≤ closureList S
  /-- The transversal lies in `G`. -/
  tr_mem : ∀ t ∈ tr, t ∈ closureList S

/-! ### The contracts -/

/-! The role registers of a step code (register file `n + 19`). -/

namespace SR

variable (n : ℕ)

/-- Input/output: the degree of the action. -/
abbrev m : Fin (n + 19) := ⟨0, by omega⟩
/-- Input/output: the generators (`GLListAt`). -/
abbrev pgl : Fin (n + 19) := ⟨1, by omega⟩
/-- Input/output: the generators with inverses (`GLPairListAt`). -/
abbrev pgp : Fin (n + 19) := ⟨2, by omega⟩
/-- Input/output: the symbol permutations of the generators (`PermListAt`). -/
abbrev pperm : Fin (n + 19) := ⟨3, by omega⟩
/-- Input/output: the chain (`WordsAt`). -/
abbrev pbits : Fin (n + 19) := ⟨4, by omega⟩
/-- Input/output: the length of the chain. -/
abbrev nbits : Fin (n + 19) := ⟨5, by omega⟩
/-- Input/output: the equations of `T` (`VecListAt`). -/
abbrev peqs : Fin (n + 19) := ⟨6, by omega⟩
/-- Input (preserved): the socle factors of Lemma 10. -/
abbrev pT : Fin (n + 19) := ⟨7, by omega⟩
/-- Input (preserved): the radical generators of Lemma 10. -/
abbrev pR : Fin (n + 19) := ⟨8, by omega⟩
/-- Input (preserved): the indices `I_B` of Lemma 10. -/
abbrev pB : Fin (n + 19) := ⟨9, by omega⟩
/-- Input (preserved): the number of indices `I_B`. -/
abbrev nB : Fin (n + 19) := ⟨10, by omega⟩
/-- Input (preserved): the dimension `d`. -/
abbrev dd : Fin (n + 19) := ⟨11, by omega⟩
/-- Input (preserved): `radix w`. -/
abbrev beta : Fin (n + 19) := ⟨12, by omega⟩
/-- Input (preserved): `w / 2`. -/
abbrev half : Fin (n + 19) := ⟨13, by omega⟩
/-- The frontier. -/
abbrev frontier : Fin (n + 19) := ⟨14, by omega⟩
/-- Output: `0` for a balanced outcome, `1` for a new state. -/
abbrev tag : Fin (n + 19) := ⟨15, by omega⟩
/-- Output: the generators of `H` (balanced outcome). -/
abbrev oH : Fin (n + 19) := ⟨16, by omega⟩
/-- Output: the transversal of the step (`GLPairListAt`). -/
abbrev oT : Fin (n + 19) := ⟨17, by omega⟩
/-- Output: the basis of `S` (balanced outcome). -/
abbrev oS : Fin (n + 19) := ⟨18, by omega⟩

end SR

/-- **The contract of one halving step on the word RAM** (Lemma 14 computed on first-order
states, `halvingStepD`), in the `CitedRun` shape: from the state `D` (`StateAt`) and the data of
Lemma 10's action `ρ` for the generators `S` of `G` (`RhoDataAt`), under the validity `StepValid`,
the program writes the outcome `StepOutAt` within `time w Q S D` instructions (which also bounds
the cells used); the data of `ρ`, `d`, `radix w` and `w / 2` are preserved. The program is a field,
independent of the instance. -/
structure StepCode (M : MembershipOracle) (FO : FactorOracle) (P16 : QuotientSolvableRadicalOracle)
    (O15 : QuotientSocleOracle) (O11 : QuotientChiefSeriesOracle) (O6 : QuotientCentralizerOracle)
    (OL : SimpleQuotientRepOracle) where
  /-- The number of registers beyond the nineteen role registers. -/
  n : ℕ
  /-- The program. -/
  code : Code .standard (n + 19)
  /-- The instruction bound. -/
  time : ℕ → {d : ℕ} → Matrix (Fin d) (Fin d) ℚ → List (GL (Fin d) ℤ) → HData d → ℕ
  /-- The contract. -/
  exec : ∀ {w : ℕ} (x : Data (n + 19)) {d f : ℕ} {Q : Matrix (Fin d) (Fin d) ℚ}
    {S : List (GL (Fin d) ℤ)} {D : HData d}, 2 ≤ w →
    x.regs (SR.beta n) = radix w → x.regs (SR.half n) = w / 2 → x.regs (SR.frontier n) = f →
    x.regs (SR.dd n) = d →
    StateAt w x.mem (rho0 M P16 O15 O11 O6 OL S) D (x.regs (SR.m n)) (x.regs (SR.pgl n))
      (x.regs (SR.pgp n)) (x.regs (SR.pperm n)) (x.regs (SR.pbits n)) (x.regs (SR.nbits n))
      (x.regs (SR.peqs n)) f →
    RhoDataAt M P16 O15 O11 O6 OL w x.mem S (x.regs (SR.pT n)) (x.regs (SR.pR n))
      (x.regs (SR.pB n)) (x.regs (SR.nB n)) f →
    StepValid (rho0 M P16 O15 O11 O6 OL S) Q S D →
    Fits w (f + time w Q S D) →
    CitedRun w code x (SR.frontier n)
      [SR.pT n, SR.pR n, SR.pB n, SR.nB n, SR.dd n, SR.beta n, SR.half n] f (time w Q S D)
      fun y => StepOutAt w y.mem (rho0 M P16 O15 O11 O6 OL S)
        (halvingStepD M FO (rho0 M P16 O15 O11 O6 OL S) D)
        (y.regs (SR.tag n)) (y.regs (SR.oH n)) (y.regs (SR.oT n)) (y.regs (SR.oS n))
        (y.regs (SR.m n)) (y.regs (SR.pgl n)) (y.regs (SR.pgp n)) (y.regs (SR.pperm n))
        (y.regs (SR.pbits n)) (y.regs (SR.nbits n)) (y.regs (SR.peqs n))
        (y.regs (SR.frontier n))

/-! The role registers of a terminal code (register file `n + 11`). -/

namespace TR

variable (n : ℕ)

/-- Input: the generators (`GLListAt`). -/
abbrev pgl : Fin (n + 11) := ⟨0, by omega⟩
/-- Input: the generators with inverses (`GLPairListAt`). -/
abbrev pgp : Fin (n + 11) := ⟨1, by omega⟩
/-- Input: the equations of `T` (`VecListAt`). -/
abbrev peqs : Fin (n + 11) := ⟨2, by omega⟩
/-- Input: the accumulated transversal (`GLPairListAt`). -/
abbrev ptr : Fin (n + 11) := ⟨3, by omega⟩
/-- Input (preserved): the dimension `d`. -/
abbrev dd : Fin (n + 11) := ⟨4, by omega⟩
/-- Input (preserved): `radix w`. -/
abbrev beta : Fin (n + 11) := ⟨5, by omega⟩
/-- Input (preserved): `w / 2`. -/
abbrev half : Fin (n + 11) := ⟨6, by omega⟩
/-- The frontier. -/
abbrev frontier : Fin (n + 11) := ⟨7, by omega⟩
/-- Output: the generators of `H` (`GLListAt`). -/
abbrev resH : Fin (n + 11) := ⟨8, by omega⟩
/-- Output: the transversal (`GLPairListAt`). -/
abbrev resT : Fin (n + 11) := ⟨9, by omega⟩
/-- Output: the basis of `S` (`VecListAt`). -/
abbrev resS : Fin (n + 11) := ⟨10, by omega⟩

end TR

/-- **The contract of the terminal case on the word RAM** (`terminalF`, i.e. `termOut`), in the
`CitedRun` shape: from the generators (`GLListAt` and `GLPairListAt`), the equations of `T`
(`VecListAt`) and the accumulated transversal (`GLPairListAt`), under `TermValid`, the program
writes `termOut M D tr` within `time w Q S D tr` instructions; `d`, `radix w` and `w / 2` are
preserved. The program is a field, independent of the instance. -/
structure TermCode (M : MembershipOracle) where
  /-- The number of registers beyond the eleven role registers. -/
  n : ℕ
  /-- The program. -/
  code : Code .standard (n + 11)
  /-- The instruction bound. -/
  time : ℕ → {d : ℕ} → Matrix (Fin d) (Fin d) ℚ → List (GL (Fin d) ℤ) → HData d →
    List (GL (Fin d) ℤ) → ℕ
  /-- The contract. -/
  exec : ∀ {w : ℕ} (x : Data (n + 11)) {d f : ℕ} {Q : Matrix (Fin d) (Fin d) ℚ}
    {S : List (GL (Fin d) ℤ)} {D : HData d} {tr : List (GL (Fin d) ℤ)}, 2 ≤ w →
    x.regs (TR.beta n) = radix w → x.regs (TR.half n) = w / 2 → x.regs (TR.frontier n) = f →
    x.regs (TR.dd n) = d →
    GLListAt w x.mem (x.regs (TR.pgl n)) D.gens f →
    TupleTransporterW.GLPairListAt w x.mem (x.regs (TR.pgp n)) D.gens f →
    VecListAt w x.mem (x.regs (TR.peqs n)) D.eqs.get f →
    TupleTransporterW.GLPairListAt w x.mem (x.regs (TR.ptr n)) tr f →
    TermValid Q S D tr → Fits w (f + time w Q S D tr) →
    CitedRun w code x (TR.frontier n) [TR.dd n, TR.beta n, TR.half n] f (time w Q S D tr)
      fun y => GLListAt w y.mem (y.regs (TR.resH n)) (termOut M D tr).1 (y.regs (TR.frontier n)) ∧
        TupleTransporterW.GLPairListAt w y.mem (y.regs (TR.resT n)) (termOut M D tr).2.1
          (y.regs (TR.frontier n)) ∧
        VecListAt w y.mem (y.regs (TR.resS n)) (termOut M D tr).2.2.get (y.regs (TR.frontier n))

/-- Raising the bound keeps a state valid. -/
theorem StateAt.mono {w : ℕ} {mem : ℕ → ℕ} {s₀ : SymAct d} {D : HData d}
    {m pgl pgp pperm pbits nbits peqs f f' : ℕ}
    (h : StateAt w mem s₀ D m pgl pgp pperm pbits nbits peqs f) (hf : f ≤ f') :
    StateAt w mem s₀ D m pgl pgp pperm pbits nbits peqs f' :=
  ⟨h.m_eq, h.gl.mono hf, h.gp.mono hf, h.perm.mono hf, h.bits.mono hf, h.nbits_eq,
    Proj.vecListAt_mono h.eqs hf⟩

/-! ### The loop program -/

namespace LoopW

variable {M : MembershipOracle} {FO : FactorOracle} {P16 : QuotientSolvableRadicalOracle}
  {O15 : QuotientSocleOracle} {O11 : QuotientChiefSeriesOracle} {O6 : QuotientCentralizerOracle}
  {OL : SimpleQuotientRepOracle}

/-- The size of the shared bank of the called programs. -/
def bkSize (SC : StepCode M FO P16 O15 O11 O6 OL) (TC : TermCode M) : ℕ := SC.n + TC.n + 120

/-- The bank: register `j` of a called program is register `32 + j`. -/
def bank (SC : StepCode M FO P16 O15 O11 O6 OL) (TC : TermCode M) {k : ℕ}
    (h : k ≤ bkSize SC TC) (j : Fin k) : Fin (32 + bkSize SC TC) :=
  ⟨32 + j.val, by have := j.2; omega⟩

/-- The bank is injective. -/
theorem bank_injective (SC : StepCode M FO P16 O15 O11 O6 OL) (TC : TermCode M) {k : ℕ}
    (h : k ≤ bkSize SC TC) : (bank SC TC h).Injective := by
  intro a b e
  have := congrArg Fin.val e
  simp only [bank] at this
  exact Fin.ext (by omega)

/-- The bank avoids the own registers `0, …, 31`. -/
theorem bank_ne (SC : StepCode M FO P16 O15 O11 O6 OL) (TC : TermCode M) {k : ℕ}
    (h : k ≤ bkSize SC TC) (j : Fin k) (i : Fin (32 + bkSize SC TC)) (hi : i.val < 32) :
    bank SC TC h j ≠ i := by
  intro e
  have := congrArg Fin.val e
  simp only [bank] at this
  omega

/-- The step code fits the bank. -/
theorem hSC (SC : StepCode M FO P16 O15 O11 O6 OL) (TC : TermCode M) :
    SC.n + 19 ≤ bkSize SC TC := by unfold bkSize; omega

/-- The terminal code fits the bank. -/
theorem hTC (SC : StepCode M FO P16 O15 O11 O6 OL) (TC : TermCode M) :
    TC.n + 11 ≤ bkSize SC TC := by unfold bkSize; omega

/-- `ProdTransW` fits the bank. -/
theorem hPT (SC : StepCode M FO P16 O15 O11 O6 OL) (TC : TermCode M) :
    101 ≤ bkSize SC TC := by unfold bkSize; omega

section Regs

variable {SC : StepCode M FO P16 O15 O11 O6 OL} {TC : TermCode M}

/-- The degree of the action. -/
abbrev m : Fin (32 + bkSize SC TC) := ⟨0, by omega⟩
/-- The generators (`GLListAt`). -/
abbrev pgl : Fin (32 + bkSize SC TC) := ⟨1, by omega⟩
/-- The generators with inverses (`GLPairListAt`). -/
abbrev pgp : Fin (32 + bkSize SC TC) := ⟨2, by omega⟩
/-- The symbol permutations of the generators (`PermListAt`). -/
abbrev pperm : Fin (32 + bkSize SC TC) := ⟨3, by omega⟩
/-- The chain (`WordsAt`). -/
abbrev pbits : Fin (32 + bkSize SC TC) := ⟨4, by omega⟩
/-- The length of the chain. -/
abbrev nbits : Fin (32 + bkSize SC TC) := ⟨5, by omega⟩
/-- The equations of `T` (`VecListAt`). -/
abbrev peqs : Fin (32 + bkSize SC TC) := ⟨6, by omega⟩
/-- The socle factors of Lemma 10 (preserved). -/
abbrev pT : Fin (32 + bkSize SC TC) := ⟨7, by omega⟩
/-- The radical generators of Lemma 10 (preserved). -/
abbrev pR : Fin (32 + bkSize SC TC) := ⟨8, by omega⟩
/-- The indices `I_B` of Lemma 10 (preserved). -/
abbrev pB : Fin (32 + bkSize SC TC) := ⟨9, by omega⟩
/-- The number of indices `I_B` (preserved). -/
abbrev nB : Fin (32 + bkSize SC TC) := ⟨10, by omega⟩
/-- The dimension `d` (preserved). -/
abbrev dd : Fin (32 + bkSize SC TC) := ⟨11, by omega⟩
/-- `radix w` (preserved). -/
abbrev beta : Fin (32 + bkSize SC TC) := ⟨12, by omega⟩
/-- `w / 2` (preserved). -/
abbrev half : Fin (32 + bkSize SC TC) := ⟨13, by omega⟩
/-- The frontier. -/
abbrev frontier : Fin (32 + bkSize SC TC) := ⟨14, by omega⟩
/-- The tag of the last step. -/
abbrev tag : Fin (32 + bkSize SC TC) := ⟨15, by omega⟩
/-- Output: the generators of `H` (`GLListAt`). -/
abbrev resH : Fin (32 + bkSize SC TC) := ⟨16, by omega⟩
/-- The transversal of the last step (`GLPairListAt`). -/
abbrev oT : Fin (32 + bkSize SC TC) := ⟨17, by omega⟩
/-- Output: the basis of `S` (`VecListAt`). -/
abbrev resS : Fin (32 + bkSize SC TC) := ⟨18, by omega⟩
/-- The accumulated transversal (`GLPairListAt`; the output transversal at the end). -/
abbrev ptr : Fin (32 + bkSize SC TC) := ⟨19, by omega⟩
/-- The fuel. -/
abbrev fuel : Fin (32 + bkSize SC TC) := ⟨20, by omega⟩
/-- `1` once the loop is done. -/
abbrev done : Fin (32 + bkSize SC TC) := ⟨21, by omega⟩
/-- Constant one. -/
abbrev one : Fin (32 + bkSize SC TC) := ⟨22, by omega⟩
/-- Constant zero. -/
abbrev zero : Fin (32 + bkSize SC TC) := ⟨23, by omega⟩
/-- Constant two. -/
abbrev two : Fin (32 + bkSize SC TC) := ⟨24, by omega⟩

/-- Bank register `0`. -/
abbrev b0 : Fin (32 + bkSize SC TC) := ⟨32, by unfold bkSize; omega⟩
/-- Bank register `1`. -/
abbrev b1 : Fin (32 + bkSize SC TC) := ⟨33, by unfold bkSize; omega⟩
/-- Bank register `2`. -/
abbrev b2 : Fin (32 + bkSize SC TC) := ⟨34, by unfold bkSize; omega⟩
/-- Bank register `3`. -/
abbrev b3 : Fin (32 + bkSize SC TC) := ⟨35, by unfold bkSize; omega⟩
/-- Bank register `4`. -/
abbrev b4 : Fin (32 + bkSize SC TC) := ⟨36, by unfold bkSize; omega⟩
/-- Bank register `5`. -/
abbrev b5 : Fin (32 + bkSize SC TC) := ⟨37, by unfold bkSize; omega⟩
/-- Bank register `6`. -/
abbrev b6 : Fin (32 + bkSize SC TC) := ⟨38, by unfold bkSize; omega⟩
/-- Bank register `7`. -/
abbrev b7 : Fin (32 + bkSize SC TC) := ⟨39, by unfold bkSize; omega⟩
/-- Bank register `8`. -/
abbrev b8 : Fin (32 + bkSize SC TC) := ⟨40, by unfold bkSize; omega⟩
/-- Bank register `9`. -/
abbrev b9 : Fin (32 + bkSize SC TC) := ⟨41, by unfold bkSize; omega⟩
/-- Bank register `10`. -/
abbrev b10 : Fin (32 + bkSize SC TC) := ⟨42, by unfold bkSize; omega⟩
/-- Bank register `11`. -/
abbrev b11 : Fin (32 + bkSize SC TC) := ⟨43, by unfold bkSize; omega⟩
/-- Bank register `12`. -/
abbrev b12 : Fin (32 + bkSize SC TC) := ⟨44, by unfold bkSize; omega⟩
/-- Bank register `13`. -/
abbrev b13 : Fin (32 + bkSize SC TC) := ⟨45, by unfold bkSize; omega⟩
/-- Bank register `14`. -/
abbrev b14 : Fin (32 + bkSize SC TC) := ⟨46, by unfold bkSize; omega⟩
/-- Bank register `15`. -/
abbrev b15 : Fin (32 + bkSize SC TC) := ⟨47, by unfold bkSize; omega⟩
/-- Bank register `16`. -/
abbrev b16 : Fin (32 + bkSize SC TC) := ⟨48, by unfold bkSize; omega⟩
/-- Bank register `17`. -/
abbrev b17 : Fin (32 + bkSize SC TC) := ⟨49, by unfold bkSize; omega⟩
/-- Bank register `18`. -/
abbrev b18 : Fin (32 + bkSize SC TC) := ⟨50, by unfold bkSize; omega⟩
/-- Bank register `ProdTransW.p1`. -/
abbrev q1 : Fin (32 + bkSize SC TC) := ⟨116, by unfold bkSize; omega⟩
/-- Bank register `ProdTransW.p2`. -/
abbrev q2 : Fin (32 + bkSize SC TC) := ⟨117, by unfold bkSize; omega⟩
/-- Bank register `ProdTransW.beta`. -/
abbrev qBeta : Fin (32 + bkSize SC TC) := ⟨118, by unfold bkSize; omega⟩
/-- Bank register `ProdTransW.frontier`. -/
abbrev qFr : Fin (32 + bkSize SC TC) := ⟨119, by unfold bkSize; omega⟩
/-- Bank register `ProdTransW.res`. -/
abbrev qRes : Fin (32 + bkSize SC TC) := ⟨120, by unfold bkSize; omega⟩

end Regs

/-- **The step call**: the state, the data of `ρ`, `d`, `radix w`, `w / 2` and the frontier into
the roles of the step code, the step code in the bank, then the new state and the outcome back. -/
def stepCall (SC : StepCode M FO P16 O15 O11 O6 OL) (TC : TermCode M) :
    Code .standard (32 + bkSize SC TC) := ram[
  b0 ← m; b1 ← pgl; b2 ← pgp; b3 ← pperm; b4 ← pbits; b5 ← nbits; b6 ← peqs; b7 ← pT;
  b8 ← pR; b9 ← pB; b10 ← nB; b11 ← dd; b12 ← beta; b13 ← half; b14 ← frontier;
  ⟪SC.code.rename (bank SC TC (hSC SC TC))⟫;
  m ← b0; pgl ← b1; pgp ← b2; pperm ← b3; pbits ← b4; nbits ← b5; peqs ← b6; frontier ← b14;
  tag ← b15; resH ← b16; oT ← b17; resS ← b18 ]

/-- **The terminal call**: the generators, the equations, the transversal, `d`, `radix w`,
`w / 2` and the frontier into the roles of the terminal code, the code in the bank, then the
outputs back. -/
def termCall (SC : StepCode M FO P16 O15 O11 O6 OL) (TC : TermCode M) :
    Code .standard (32 + bkSize SC TC) := ram[
  b0 ← pgl; b1 ← pgp; b2 ← peqs; b3 ← ptr; b4 ← dd; b5 ← beta; b6 ← half; b7 ← frontier;
  ⟪TC.code.rename (bank SC TC (hTC SC TC))⟫;
  resH ← b8; ptr ← b9; resS ← b10; frontier ← b7 ]

/-- **The product call**: `prodTransversal tr tr'` (`ProdTransW`) of the accumulated transversal
and the transversal of the step, into `ptr`. -/
def prodCall (SC : StepCode M FO P16 O15 O11 O6 OL) (TC : TermCode M) :
    Code .standard (32 + bkSize SC TC) := ram[
  q1 ← ptr; q2 ← oT; qBeta ← beta; qFr ← frontier;
  ⟪RemoveRadicalW.ProdTransW.program.rename (bank SC TC (hPT SC TC))⟫;
  ptr ← qRes; frontier ← qFr ]

/-- **One iteration**: the terminal case (fuel `0` or at most one symbol), or a halving step
followed by the product of the transversals; done on the terminal case and on a balanced
outcome, otherwise one unit of fuel less. -/
def body (SC : StepCode M FO P16 O15 O11 O6 OL) (TC : TermCode M) :
    Code .standard (32 + bkSize SC TC) := ram[
  if fuel = zero then [ ⟪termCall SC TC⟫; done ← one ]
  else [ if m < two then [ ⟪termCall SC TC⟫; done ← one ]
    else [ ⟪stepCall SC TC⟫; ⟪prodCall SC TC⟫;
      if tag = zero then [ done ← one ] else [ fuel ← fuel - one ] ] ] ]

/-- **Lemma 16's loop on the word RAM**: iterate until done. -/
def loop (SC : StepCode M FO P16 O15 O11 O6 OL) (TC : TermCode M) :
    Code .standard (32 + bkSize SC TC) := ram[ while done = zero do [ ⟪body SC TC⟫ ] ]

/-! ### The calls -/

/-- The own registers outside `W` keep their values. -/
def Keeps (SC : StepCode M FO P16 O15 O11 O6 OL) (TC : TermCode M)
    (x y : Data (32 + bkSize SC TC)) (W : List (Fin (32 + bkSize SC TC))) : Prop :=
  ∀ i : Fin (32 + bkSize SC TC), i.val < 32 → i ∉ W → y.regs i = x.regs i

set_option maxHeartbeats 4000000 in
/-- **The terminal call.** -/
theorem termCall_exec (SC : StepCode M FO P16 O15 O11 O6 OL) (TC : TermCode M) {w : ℕ}
    (hw : 2 ≤ w) (x : Data (32 + bkSize SC TC)) {d f : ℕ} {Q : Matrix (Fin d) (Fin d) ℚ}
    {S : List (GL (Fin d) ℤ)} {D : HData d} {tr : List (GL (Fin d) ℤ)}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hdd : x.regs dd = d) (hgl : GLListAt w x.mem (x.regs pgl) D.gens f)
    (hgp : TupleTransporterW.GLPairListAt w x.mem (x.regs pgp) D.gens f)
    (heqs : VecListAt w x.mem (x.regs peqs) D.eqs.get f)
    (htr : TupleTransporterW.GLPairListAt w x.mem (x.regs ptr) tr f)
    (hv : TermValid Q S D tr) (hfit : Fits w (f + TC.time w Q S D tr)) :
    ∃ y, ExecWithin w (termCall SC TC) x y (TC.time w Q S D tr + 12) ∧
      GLListAt w y.mem (y.regs resH) (termOut M D tr).1 (y.regs frontier) ∧
      TupleTransporterW.GLPairListAt w y.mem (y.regs ptr) (termOut M D tr).2.1
        (y.regs frontier) ∧
      VecListAt w y.mem (y.regs resS) (termOut M D tr).2.2.get (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + TC.time w Q S D tr ∧
      (∀ a < f, y.mem a = x.mem a) ∧ Keeps SC TC x y [resH, ptr, resS, frontier] := by
  unfold termCall
  wram_exec
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have g₁ : ∀ r : Fin (32 + bkSize SC TC), r.val < 32 → x₁.regs r = x.regs r := by
    intro r hr
    have n₀ : r ≠ b0 := Fin.ne_of_val_ne (by show r.val ≠ 32; omega)
    have n₁ : r ≠ b1 := Fin.ne_of_val_ne (by show r.val ≠ 33; omega)
    have n₂ : r ≠ b2 := Fin.ne_of_val_ne (by show r.val ≠ 34; omega)
    have n₃ : r ≠ b3 := Fin.ne_of_val_ne (by show r.val ≠ 35; omega)
    have n₄ : r ≠ b4 := Fin.ne_of_val_ne (by show r.val ≠ 36; omega)
    have n₅ : r ≠ b5 := Fin.ne_of_val_ne (by show r.val ≠ 37; omega)
    have n₆ : r ≠ b6 := Fin.ne_of_val_ne (by show r.val ≠ 38; omega)
    have n₇ : r ≠ b7 := Fin.ne_of_val_ne (by show r.val ≠ 39; omega)
    subst hx₁
    wram_simp
  have e₀ : x₁.regs b0 = x.regs pgl := by subst hx₁; wram_simp
  have e₁ : x₁.regs b1 = x.regs pgp := by subst hx₁; wram_simp
  have e₂ : x₁.regs b2 = x.regs peqs := by subst hx₁; wram_simp
  have e₃ : x₁.regs b3 = x.regs ptr := by subst hx₁; wram_simp
  have e₄ : x₁.regs b4 = d := by subst hx₁; wram_simp [hdd]
  have e₅ : x₁.regs b5 = radix w := by subst hx₁; wram_simp [hbeta]
  have e₆ : x₁.regs b6 = w / 2 := by subst hx₁; wram_simp [hhalf]
  have e₇ : x₁.regs b7 = f := by subst hx₁; wram_simp [hf]
  obtain ⟨y₁, hy₁, ⟨o₁, o₂, o₃⟩, hlo₁, hhi₁, hm₁, -, hframe₁⟩ :=
    (TC.exec (x₁.comap (bank SC TC (hTC SC TC))) (D := D) (tr := tr) hw
      (show x₁.regs b5 = radix w from e₅) (show x₁.regs b6 = w / 2 from e₆)
      (show x₁.regs b7 = f from e₇) (show x₁.regs b4 = d from e₄)
      (show GLListAt w x₁.mem (x₁.regs b0) D.gens f by rw [e₀, em₁]; exact hgl)
      (show TupleTransporterW.GLPairListAt w x₁.mem (x₁.regs b1) D.gens f by
        rw [e₁, em₁]; exact hgp)
      (show VecListAt w x₁.mem (x₁.regs b2) D.eqs.get f by rw [e₂, em₁]; exact heqs)
      (show TupleTransporterW.GLPairListAt w x₁.mem (x₁.regs b3) tr f by
        rw [e₃, em₁]; exact htr)
      hv hfit).rename (bank_injective SC TC (hTC SC TC))
  have o₁' : GLListAt w y₁.mem (y₁.regs b8) (termOut M D tr).1 (y₁.regs b7) := o₁
  have o₂' : TupleTransporterW.GLPairListAt w y₁.mem (y₁.regs b9) (termOut M D tr).2.1
      (y₁.regs b7) := o₂
  have o₃' : VecListAt w y₁.mem (y₁.regs b10) (termOut M D tr).2.2.get (y₁.regs b7) := o₃
  have hlo₁' : f ≤ y₁.regs b7 := hlo₁
  have hhi₁' : y₁.regs b7 ≤ f + TC.time w Q S D tr := hhi₁
  have k₁ : ∀ r : Fin (32 + bkSize SC TC), r.val < 32 → y₁.regs r = x₁.regs r :=
    fun r hr => hframe₁ r fun q => bank_ne SC TC (hTC SC TC) q r hr
  refine WP.of_execWithin hy₁ ?_
  obtain ⟨F₁, hF₁⟩ : ∃ v, y₁.regs b7 = v := ⟨_, rfl⟩
  obtain ⟨H₁, hH₁⟩ : ∃ v, y₁.regs b8 = v := ⟨_, rfl⟩
  obtain ⟨T₁, hT₁⟩ : ∃ v, y₁.regs b9 = v := ⟨_, rfl⟩
  obtain ⟨S₁, hS₁⟩ : ∃ v, y₁.regs b10 = v := ⟨_, rfl⟩
  rw [hF₁, hH₁] at o₁'
  rw [hF₁, hT₁] at o₂'
  rw [hF₁, hS₁] at o₃'
  rw [hF₁] at hlo₁' hhi₁'
  wram_exec [hF₁, hH₁, hT₁, hS₁]
  refine ⟨by wram_simp; exact o₁', by wram_simp; exact o₂', by wram_simp; exact o₃',
    by wram_simp; exact hlo₁', by wram_simp; exact hhi₁', fun a ha => ?_, fun i hi hW => ?_⟩
  · wram_simp
    rw [hm₁ a ha, em₁]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hW
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hW
    wram_simp
    rw [k₁ i hi, g₁ i hi]

set_option maxHeartbeats 8000000 in
/-- **The step call.** -/
theorem stepCall_exec (SC : StepCode M FO P16 O15 O11 O6 OL) (TC : TermCode M) {w : ℕ}
    (hw : 2 ≤ w) (x : Data (32 + bkSize SC TC)) {d f : ℕ} {Q : Matrix (Fin d) (Fin d) ℚ}
    {S : List (GL (Fin d) ℤ)} {D : HData d}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hdd : x.regs dd = d)
    (hst : StateAt w x.mem (rho0 M P16 O15 O11 O6 OL S) D (x.regs m) (x.regs pgl) (x.regs pgp)
      (x.regs pperm) (x.regs pbits) (x.regs nbits) (x.regs peqs) f)
    (hρ : RhoDataAt M P16 O15 O11 O6 OL w x.mem S (x.regs pT) (x.regs pR) (x.regs pB)
      (x.regs nB) f)
    (hv : StepValid (rho0 M P16 O15 O11 O6 OL S) Q S D) (hfit : Fits w (f + SC.time w Q S D)) :
    ∃ y, ExecWithin w (stepCall SC TC) x y (SC.time w Q S D + 30) ∧
      StepOutAt w y.mem (rho0 M P16 O15 O11 O6 OL S)
        (halvingStepD M FO (rho0 M P16 O15 O11 O6 OL S) D) (y.regs tag) (y.regs resH)
        (y.regs oT) (y.regs resS) (y.regs m) (y.regs pgl) (y.regs pgp) (y.regs pperm)
        (y.regs pbits) (y.regs nbits) (y.regs peqs) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + SC.time w Q S D ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      Keeps SC TC x y [m, pgl, pgp, pperm, pbits, nbits, peqs, frontier, tag, resH, oT, resS] := by
  unfold stepCall
  wram_exec
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have g₁ : ∀ r : Fin (32 + bkSize SC TC), r.val < 32 → x₁.regs r = x.regs r := by
    intro r hr
    have n₀ : r ≠ b0 := Fin.ne_of_val_ne (by show r.val ≠ 32; omega)
    have n₁ : r ≠ b1 := Fin.ne_of_val_ne (by show r.val ≠ 33; omega)
    have n₂ : r ≠ b2 := Fin.ne_of_val_ne (by show r.val ≠ 34; omega)
    have n₃ : r ≠ b3 := Fin.ne_of_val_ne (by show r.val ≠ 35; omega)
    have n₄ : r ≠ b4 := Fin.ne_of_val_ne (by show r.val ≠ 36; omega)
    have n₅ : r ≠ b5 := Fin.ne_of_val_ne (by show r.val ≠ 37; omega)
    have n₆ : r ≠ b6 := Fin.ne_of_val_ne (by show r.val ≠ 38; omega)
    have n₇ : r ≠ b7 := Fin.ne_of_val_ne (by show r.val ≠ 39; omega)
    have n₈ : r ≠ b8 := Fin.ne_of_val_ne (by show r.val ≠ 40; omega)
    have n₉ : r ≠ b9 := Fin.ne_of_val_ne (by show r.val ≠ 41; omega)
    have n₁₀ : r ≠ b10 := Fin.ne_of_val_ne (by show r.val ≠ 42; omega)
    have n₁₁ : r ≠ b11 := Fin.ne_of_val_ne (by show r.val ≠ 43; omega)
    have n₁₂ : r ≠ b12 := Fin.ne_of_val_ne (by show r.val ≠ 44; omega)
    have n₁₃ : r ≠ b13 := Fin.ne_of_val_ne (by show r.val ≠ 45; omega)
    have n₁₄ : r ≠ b14 := Fin.ne_of_val_ne (by show r.val ≠ 46; omega)
    subst hx₁
    wram_simp
  have e₀ : x₁.regs b0 = x.regs m := by subst hx₁; wram_simp
  have e₁ : x₁.regs b1 = x.regs pgl := by subst hx₁; wram_simp
  have e₂ : x₁.regs b2 = x.regs pgp := by subst hx₁; wram_simp
  have e₃ : x₁.regs b3 = x.regs pperm := by subst hx₁; wram_simp
  have e₄ : x₁.regs b4 = x.regs pbits := by subst hx₁; wram_simp
  have e₅ : x₁.regs b5 = x.regs nbits := by subst hx₁; wram_simp
  have e₆ : x₁.regs b6 = x.regs peqs := by subst hx₁; wram_simp
  have e₇ : x₁.regs b7 = x.regs pT := by subst hx₁; wram_simp
  have e₈ : x₁.regs b8 = x.regs pR := by subst hx₁; wram_simp
  have e₉ : x₁.regs b9 = x.regs pB := by subst hx₁; wram_simp
  have e₁₀ : x₁.regs b10 = x.regs nB := by subst hx₁; wram_simp
  have e₁₁ : x₁.regs b11 = d := by subst hx₁; wram_simp [hdd]
  have e₁₂ : x₁.regs b12 = radix w := by subst hx₁; wram_simp [hbeta]
  have e₁₃ : x₁.regs b13 = w / 2 := by subst hx₁; wram_simp [hhalf]
  have e₁₄ : x₁.regs b14 = f := by subst hx₁; wram_simp [hf]
  have hst₁ : StateAt w x₁.mem (rho0 M P16 O15 O11 O6 OL S) D (x₁.regs b0) (x₁.regs b1)
      (x₁.regs b2) (x₁.regs b3) (x₁.regs b4) (x₁.regs b5) (x₁.regs b6) f := by
    rw [e₀, e₁, e₂, e₃, e₄, e₅, e₆, em₁]; exact hst
  have hρ₁ : RhoDataAt M P16 O15 O11 O6 OL w x₁.mem S (x₁.regs b7) (x₁.regs b8) (x₁.regs b9)
      (x₁.regs b10) f := by
    rw [e₇, e₈, e₉, e₁₀, em₁]; exact hρ
  obtain ⟨y₁, hy₁, o₁, hlo₁, hhi₁, hm₁, -, hframe₁⟩ :=
    (SC.exec (x₁.comap (bank SC TC (hSC SC TC))) (D := D) (Q := Q) hw
      (show x₁.regs b12 = radix w from e₁₂) (show x₁.regs b13 = w / 2 from e₁₃)
      (show x₁.regs b14 = f from e₁₄) (show x₁.regs b11 = d from e₁₁) hst₁ hρ₁ hv
      hfit).rename (bank_injective SC TC (hSC SC TC))
  have o₁' : StepOutAt w y₁.mem (rho0 M P16 O15 O11 O6 OL S)
      (halvingStepD M FO (rho0 M P16 O15 O11 O6 OL S) D) (y₁.regs b15) (y₁.regs b16)
      (y₁.regs b17) (y₁.regs b18) (y₁.regs b0) (y₁.regs b1) (y₁.regs b2) (y₁.regs b3)
      (y₁.regs b4) (y₁.regs b5) (y₁.regs b6) (y₁.regs b14) := o₁
  have hlo₁' : f ≤ y₁.regs b14 := hlo₁
  have hhi₁' : y₁.regs b14 ≤ f + SC.time w Q S D := hhi₁
  have k₁ : ∀ r : Fin (32 + bkSize SC TC), r.val < 32 → y₁.regs r = x₁.regs r :=
    fun r hr => hframe₁ r fun q => bank_ne SC TC (hSC SC TC) q r hr
  refine WP.of_execWithin hy₁ ?_
  obtain ⟨V₀, h₀⟩ : ∃ v, y₁.regs b0 = v := ⟨_, rfl⟩
  obtain ⟨V₁, h₁⟩ : ∃ v, y₁.regs b1 = v := ⟨_, rfl⟩
  obtain ⟨V₂, h₂⟩ : ∃ v, y₁.regs b2 = v := ⟨_, rfl⟩
  obtain ⟨V₃, h₃⟩ : ∃ v, y₁.regs b3 = v := ⟨_, rfl⟩
  obtain ⟨V₄, h₄⟩ : ∃ v, y₁.regs b4 = v := ⟨_, rfl⟩
  obtain ⟨V₅, h₅⟩ : ∃ v, y₁.regs b5 = v := ⟨_, rfl⟩
  obtain ⟨V₆, h₆⟩ : ∃ v, y₁.regs b6 = v := ⟨_, rfl⟩
  obtain ⟨V₁₄, h₁₄⟩ : ∃ v, y₁.regs b14 = v := ⟨_, rfl⟩
  obtain ⟨V₁₅, h₁₅⟩ : ∃ v, y₁.regs b15 = v := ⟨_, rfl⟩
  obtain ⟨V₁₆, h₁₆⟩ : ∃ v, y₁.regs b16 = v := ⟨_, rfl⟩
  obtain ⟨V₁₇, h₁₇⟩ : ∃ v, y₁.regs b17 = v := ⟨_, rfl⟩
  obtain ⟨V₁₈, h₁₈⟩ : ∃ v, y₁.regs b18 = v := ⟨_, rfl⟩
  rw [h₀, h₁, h₂, h₃, h₄, h₅, h₆, h₁₄, h₁₅, h₁₆, h₁₇, h₁₈] at o₁'
  rw [h₁₄] at hlo₁' hhi₁'
  wram_exec [h₀, h₁, h₂, h₃, h₄, h₅, h₆, h₁₄, h₁₅, h₁₆, h₁₇, h₁₈]
  refine ⟨by wram_simp; exact o₁', by wram_simp; exact hlo₁', by wram_simp; exact hhi₁',
    fun a ha => ?_, fun i hi hW => ?_⟩
  · wram_simp
    rw [hm₁ a ha, em₁]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hW
    obtain ⟨c₁, c₂, c₃, c₄, c₅, c₆, c₇, c₈, c₉, c₁₀, c₁₁, c₁₂⟩ := hW
    wram_simp
    rw [k₁ i hi, g₁ i hi]

set_option maxHeartbeats 4000000 in
/-- **The product call.** -/
theorem prodCall_exec (SC : StepCode M FO P16 O15 O11 O6 OL) (TC : TermCode M) {w : ℕ}
    (hw : 2 ≤ w) (x : Data (32 + bkSize SC TC)) {d L f : ℕ} {T₁ T₂ : List (GL (Fin d) ℤ)}
    (hbeta : x.regs beta = radix w) (hf : x.regs frontier = f)
    (hT₁ : TupleTransporterW.GLPairListAt w x.mem (x.regs ptr) T₁ f)
    (hT₂ : TupleTransporterW.GLPairListAt w x.mem (x.regs oT) T₂ f)
    (hL₁ : ∀ t ∈ T₁, ∀ r c, digitLen w (t.1 r c).natAbs ≤ L ∧ digitLen w (t⁻¹.1 r c).natAbs ≤ L)
    (hL₂ : ∀ t ∈ T₂, ∀ r c, digitLen w (t.1 r c).natAbs ≤ L ∧ digitLen w (t⁻¹.1 r c).natAbs ≤ L)
    (hfit : Fits w (f + RemoveRadicalW.ProdTransW.alloc T₁.length T₂.length d L)) :
    ∃ y, ExecWithin w (prodCall SC TC) x y
        (RemoveRadicalW.ProdTransW.time T₁.length T₂.length d L + 8) ∧
      TupleTransporterW.GLPairListAt w y.mem (y.regs ptr) (prodTransversal T₁ T₂)
        (y.regs frontier) ∧
      f ≤ y.regs frontier ∧
      y.regs frontier ≤ f + RemoveRadicalW.ProdTransW.alloc T₁.length T₂.length d L ∧
      (∀ a < f, y.mem a = x.mem a) ∧ Keeps SC TC x y [ptr, frontier] := by
  unfold prodCall
  wram_exec
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have g₁ : ∀ r : Fin (32 + bkSize SC TC), r.val < 32 → x₁.regs r = x.regs r := by
    intro r hr
    have n₀ : r ≠ q1 := Fin.ne_of_val_ne (by show r.val ≠ 116; omega)
    have n₁ : r ≠ q2 := Fin.ne_of_val_ne (by show r.val ≠ 117; omega)
    have n₂ : r ≠ qBeta := Fin.ne_of_val_ne (by show r.val ≠ 118; omega)
    have n₃ : r ≠ qFr := Fin.ne_of_val_ne (by show r.val ≠ 119; omega)
    subst hx₁
    wram_simp
  have e₀ : x₁.regs q1 = x.regs ptr := by subst hx₁; wram_simp
  have e₁ : x₁.regs q2 = x.regs oT := by subst hx₁; wram_simp
  have e₂ : x₁.regs qBeta = radix w := by subst hx₁; wram_simp [hbeta]
  have e₃ : x₁.regs qFr = f := by subst hx₁; wram_simp [hf]
  obtain ⟨y₁, hy₁, hres₁, hP₁, hhi₁, hm₁, -, -, -, hframe₁⟩ :=
    RemoveRadicalW.ProdTransW.exec_rename (bank SC TC (hPT SC TC))
      (bank_injective SC TC (hPT SC TC)) hw x₁ (L := L)
      (show x₁.regs qFr = f from e₃) (show x₁.regs qBeta = radix w from e₂)
      (show TupleTransporterW.GLPairListAt w x₁.mem (x₁.regs q1) T₁ f by rw [e₀, em₁]; exact hT₁)
      (show TupleTransporterW.GLPairListAt w x₁.mem (x₁.regs q2) T₂ f by rw [e₁, em₁]; exact hT₂)
      hL₁ hL₂ hfit
  have hres₁' : y₁.regs qRes = f := hres₁
  obtain ⟨F₁, hF₁⟩ : ∃ v, y₁.regs qFr = v := ⟨_, rfl⟩
  have hP₁' : TupleTransporterW.GLPairListAt w y₁.mem f (prodTransversal T₁ T₂) F₁ := by
    rw [← hF₁]; exact hP₁
  have hhi₁' : F₁ ≤ f + RemoveRadicalW.ProdTransW.alloc T₁.length T₂.length d L := by
    rw [← hF₁]; exact hhi₁
  have hlo₁' : f ≤ F₁ := by have := hP₁'.1; omega
  have k₁ : ∀ r : Fin (32 + bkSize SC TC), r.val < 32 → y₁.regs r = x₁.regs r :=
    fun r hr => hframe₁ r fun q => bank_ne SC TC (hPT SC TC) q r hr
  refine WP.of_execWithin hy₁ ?_
  wram_exec [hres₁', hF₁]
  refine ⟨by wram_simp; exact hP₁', by wram_simp; exact hlo₁', by wram_simp; exact hhi₁',
    fun a ha => ?_, fun i hi hW => ?_⟩
  · wram_simp
    rw [hm₁ a ha, em₁]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hW
    obtain ⟨c₁, c₂⟩ := hW
    wram_simp
    rw [k₁ i hi, g₁ i hi]

/-! ### The cost of the loop -/

/-- The cost charged to a terminal iteration. -/
def termCost (TC : TermCode M) (w : ℕ) {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℚ)
    (S : List (GL (Fin d) ℤ)) (D : HData d) (tr : List (GL (Fin d) ℤ)) : ℕ :=
  TC.time w Q S D tr + 30

/-- The cost charged to a halving iteration: the step, and the product of the transversals
(instructions and cells). -/
def stepCost (SC : StepCode M FO P16 O15 O11 O6 OL) (w : ℕ) {d : ℕ}
    (Q : Matrix (Fin d) (Fin d) ℚ) (S : List (GL (Fin d) ℤ)) (D : HData d)
    (tr tr' : List (GL (Fin d) ℤ)) (L : ℕ) : ℕ :=
  SC.time w Q S D + RemoveRadicalW.ProdTransW.time tr.length tr'.length d L +
    RemoveRadicalW.ProdTransW.alloc tr.length tr'.length d L + 60

/-- **The cost of the loop** from the fuel `n`, the state `D` and the transversal `tr`, by the
recursion of `loopD` (the contract bounds and `ProdTransW`'s bounds at the actual lengths, with a
digit bound `L` for the entries of the transversals). -/
def loopTime (SC : StepCode M FO P16 O15 O11 O6 OL) (TC : TermCode M) (w : ℕ) {d : ℕ}
    (Q : Matrix (Fin d) (Fin d) ℚ) (S : List (GL (Fin d) ℤ)) (L : ℕ) :
    ℕ → HData d → List (GL (Fin d) ℤ) → ℕ
  | 0, D, tr => termCost TC w Q S D tr
  | n + 1, D, tr =>
    if (symChain (rho0 M P16 O15 O11 O6 OL S) D.bits).1 ≤ 1 then termCost TC w Q S D tr
    else
      match halvingStepD M FO (rho0 M P16 O15 O11 O6 OL S) D with
      | .balanced _ tr' _ => stepCost SC w Q S D tr tr' L
      | .next D' tr' => stepCost SC w Q S D tr tr' L + loopTime SC TC w Q S L n D'
          (prodTransversal tr tr')

/-! ### The invariant -/

/-- **The loop invariant at a running state** `(n, D, tr)`, from the initial data `x₀` with
frontier `f₀`, budget `T₀` and final result `R`. -/
structure RunInv (SC : StepCode M FO P16 O15 O11 O6 OL) (TC : TermCode M) (w : ℕ)
    (x₀ : Data (32 + bkSize SC TC)) {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℚ)
    (S : List (GL (Fin d) ℤ)) (L f₀ T₀ : ℕ)
    (R : List (GL (Fin d) ℤ) × List (GL (Fin d) ℤ) × List (Vec d)) (n : ℕ) (D : HData d)
    (tr : List (GL (Fin d) ℤ)) (y : Data (32 + bkSize SC TC)) : Prop where
  done_eq : y.regs done = 0
  fuel_eq : y.regs fuel = n
  fuel_fit : Fits w n
  st : StateAt w y.mem (rho0 M P16 O15 O11 O6 OL S) D (y.regs m) (y.regs pgl) (y.regs pgp)
    (y.regs pperm) (y.regs pbits) (y.regs nbits) (y.regs peqs) (y.regs frontier)
  rho : RhoDataAt M P16 O15 O11 O6 OL w y.mem S (y.regs pT) (y.regs pR) (y.regs pB) (y.regs nB)
    (y.regs frontier)
  trAt : TupleTransporterW.GLPairListAt w y.mem (y.regs ptr) tr (y.regs frontier)
  one_eq : y.regs one = 1
  zero_eq : y.regs zero = 0
  two_eq : y.regs two = 2
  keep : ∀ i ∈ [pT, pR, pB, nB, dd, beta, half], y.regs i = x₀.regs i
  inv : StateInv Q (D.toHState (rho0 M P16 O15 O11 O6 OL S))
  le : closureList D.gens ≤ closureList S
  tr_mem : ∀ t ∈ tr, t ∈ closureList S
  res : loopD M FO (rho0 M P16 O15 O11 O6 OL S) n D tr = R
  lo : f₀ ≤ y.regs frontier
  hi : y.regs frontier + loopTime SC TC w Q S L n D tr ≤ f₀ + T₀
  mem_lt : ∀ a < f₀, y.mem a = x₀.mem a

/-- **The loop invariant once done**: the result `R` in `resH`, `ptr`, `resS`. -/
structure DoneInv (SC : StepCode M FO P16 O15 O11 O6 OL) (TC : TermCode M) (w : ℕ)
    (x₀ : Data (32 + bkSize SC TC)) {d : ℕ} (f₀ T₀ : ℕ)
    (R : List (GL (Fin d) ℤ) × List (GL (Fin d) ℤ) × List (Vec d))
    (y : Data (32 + bkSize SC TC)) : Prop where
  done_eq : y.regs done = 1
  zero_eq : y.regs zero = 0
  outH : GLListAt w y.mem (y.regs resH) R.1 (y.regs frontier)
  outT : TupleTransporterW.GLPairListAt w y.mem (y.regs ptr) R.2.1 (y.regs frontier)
  outS : VecListAt w y.mem (y.regs resS) R.2.2.get (y.regs frontier)
  keep : ∀ i ∈ [pT, pR, pB, nB, dd, beta, half], y.regs i = x₀.regs i
  lo : f₀ ≤ y.regs frontier
  hi : y.regs frontier ≤ f₀ + T₀
  mem_lt : ∀ a < f₀, y.mem a = x₀.mem a

/-- The invariant of the loop on the proof state (`none` once done). -/
def LInv (SC : StepCode M FO P16 O15 O11 O6 OL) (TC : TermCode M) (w : ℕ)
    (x₀ : Data (32 + bkSize SC TC)) {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℚ)
    (S : List (GL (Fin d) ℤ)) (L f₀ T₀ : ℕ)
    (R : List (GL (Fin d) ℤ) × List (GL (Fin d) ℤ) × List (Vec d)) :
    Option (ℕ × HData d × List (GL (Fin d) ℤ)) → Data (32 + bkSize SC TC) → Prop
  | none, y => DoneInv SC TC w x₀ f₀ T₀ R y
  | some (n, D, tr), y => RunInv SC TC w x₀ Q S L f₀ T₀ R n D tr y

/-- The potential of the loop on the proof state. -/
def LPot (SC : StepCode M FO P16 O15 O11 O6 OL) (TC : TermCode M) (w : ℕ) {d : ℕ}
    (Q : Matrix (Fin d) (Fin d) ℚ) (S : List (GL (Fin d) ℤ)) (L : ℕ) :
    Option (ℕ × HData d × List (GL (Fin d) ℤ)) → ℕ
  | none => 0
  | some (n, D, tr) => loopTime SC TC w Q S L n D tr

/-- The products of two lists of elements of a subgroup lie in it. -/
theorem mem_of_mem_prodTransversal {Γ : Type*} [Group Γ] {G : Subgroup Γ} {T₁ T₂ : List Γ}
    (h₁ : ∀ t ∈ T₁, t ∈ G) (h₂ : ∀ t ∈ T₂, t ∈ G) : ∀ t ∈ prodTransversal T₁ T₂, t ∈ G := by
  intro t ht
  unfold prodTransversal at ht
  obtain ⟨t₁, ht₁, ht'⟩ := List.mem_flatMap.1 ht
  obtain ⟨t₂, ht₂, rfl⟩ := List.mem_map.1 ht'
  exact mul_mem (h₁ t₁ ht₁) (h₂ t₂ ht₂)

/-! ### One iteration -/

/-- The loop's cost in the terminal cases. -/
theorem loopTime_zero (SC : StepCode M FO P16 O15 O11 O6 OL) (TC : TermCode M) (w : ℕ) {d : ℕ}
    (Q : Matrix (Fin d) (Fin d) ℚ) (S : List (GL (Fin d) ℤ)) (L : ℕ) (D : HData d)
    (tr : List (GL (Fin d) ℤ)) : loopTime SC TC w Q S L 0 D tr = termCost TC w Q S D tr :=
  rfl

/-- The loop's cost with at most one symbol. -/
theorem loopTime_succ_of_le (SC : StepCode M FO P16 O15 O11 O6 OL) (TC : TermCode M) (w : ℕ)
    {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℚ) (S : List (GL (Fin d) ℤ)) (L k : ℕ) (D : HData d)
    (tr : List (GL (Fin d) ℤ)) (h : (symChain (rho0 M P16 O15 O11 O6 OL S) D.bits).1 ≤ 1) :
    loopTime SC TC w Q S L (k + 1) D tr = termCost TC w Q S D tr := by
  simp only [loopTime]
  rw [ite_eq_left h]

/-- The loop's cost after a balanced step. -/
theorem loopTime_succ_balanced (SC : StepCode M FO P16 O15 O11 O6 OL) (TC : TermCode M)
    (w : ℕ) {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℚ) (S : List (GL (Fin d) ℤ)) (L k : ℕ)
    (D : HData d) (tr : List (GL (Fin d) ℤ))
    (h : ¬(symChain (rho0 M P16 O15 O11 O6 OL S) D.bits).1 ≤ 1) {H tr' : List (GL (Fin d) ℤ)}
    {S' : List (Vec d)}
    (hout : halvingStepD M FO (rho0 M P16 O15 O11 O6 OL S) D = .balanced H tr' S') :
    loopTime SC TC w Q S L (k + 1) D tr = stepCost SC w Q S D tr tr' L := by
  simp only [loopTime]
  rw [ite_eq_right h, hout]

/-- The loop's cost after a step to a new state. -/
theorem loopTime_succ_next (SC : StepCode M FO P16 O15 O11 O6 OL) (TC : TermCode M)
    (w : ℕ) {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℚ) (S : List (GL (Fin d) ℤ)) (L k : ℕ)
    (D : HData d) (tr : List (GL (Fin d) ℤ))
    (h : ¬(symChain (rho0 M P16 O15 O11 O6 OL S) D.bits).1 ≤ 1) {D' : HData d}
    {tr' : List (GL (Fin d) ℤ)}
    (hout : halvingStepD M FO (rho0 M P16 O15 O11 O6 OL S) D = .next D' tr') :
    loopTime SC TC w Q S L (k + 1) D tr =
      stepCost SC w Q S D tr tr' L + loopTime SC TC w Q S L k D' (prodTransversal tr tr') := by
  simp only [loopTime]
  rw [ite_eq_right h, hout]

/-- `loopD` with at most one symbol. -/
theorem loopD_succ_of_le (s₀ : SymAct d) (k : ℕ) (D : HData d) (tr : List (GL (Fin d) ℤ))
    (h : (symChain s₀ D.bits).1 ≤ 1) : loopD M FO s₀ (k + 1) D tr = termOut M D tr := by
  simp only [loopD]
  rw [ite_eq_left h]
  rfl

/-- `loopD` after a balanced step. -/
theorem loopD_succ_balanced (s₀ : SymAct d) (k : ℕ) (D : HData d) (tr : List (GL (Fin d) ℤ))
    (h : ¬(symChain s₀ D.bits).1 ≤ 1) {H tr' : List (GL (Fin d) ℤ)} {S' : List (Vec d)}
    (hout : halvingStepD M FO s₀ D = .balanced H tr' S') :
    loopD M FO s₀ (k + 1) D tr = (H, prodTransversal tr tr', S') := by
  simp only [loopD]
  rw [ite_eq_right h, hout]

/-- `loopD` after a step to a new state. -/
theorem loopD_succ_next (s₀ : SymAct d) (k : ℕ) (D : HData d) (tr : List (GL (Fin d) ℤ))
    (h : ¬(symChain s₀ D.bits).1 ≤ 1) {D' : HData d} {tr' : List (GL (Fin d) ℤ)}
    (hout : halvingStepD M FO s₀ D = .next D' tr') :
    loopD M FO s₀ (k + 1) D tr = loopD M FO s₀ k D' (prodTransversal tr tr') := by
  simp only [loopD]
  rw [ite_eq_right h, hout]

set_option maxHeartbeats 8000000 in
/-- **A terminal iteration** (the terminal call, then done). -/
theorem term_iter (SC : StepCode M FO P16 O15 O11 O6 OL) (TC : TermCode M) {w : ℕ} (hw : 2 ≤ w)
    {x₀ : Data (32 + bkSize SC TC)} {d L f₀ T₀ : ℕ} {Q : Matrix (Fin d) (Fin d) ℚ}
    {S : List (GL (Fin d) ℤ)} {R : List (GL (Fin d) ℤ) × List (GL (Fin d) ℤ) × List (Vec d)}
    (hbeta₀ : x₀.regs beta = radix w) (hhalf₀ : x₀.regs half = w / 2) (hdd₀ : x₀.regs dd = d)
    (hQ : Q.PosDef) (hS : ∀ g ∈ S, IsQIsometry Q g) (hfit : Fits w (f₀ + T₀)) {n : ℕ}
    {D : HData d} {tr : List (GL (Fin d) ℤ)} {y : Data (32 + bkSize SC TC)}
    (hI : RunInv SC TC w x₀ Q S L f₀ T₀ R n D tr y) (hR : termOut M D tr = R)
    (hcost : termCost TC w Q S D tr ≤ loopTime SC TC w Q S L n D tr) :
    WP w ram[ ⟪termCall SC TC⟫; done ← one ] y fun z t =>
      t ≤ TC.time w Q S D tr + 13 ∧ DoneInv SC TC w x₀ f₀ T₀ R z := by
  have hbeta : y.regs beta = radix w := by rw [hI.keep beta (by simp), hbeta₀]
  have hhalf : y.regs half = w / 2 := by rw [hI.keep half (by simp), hhalf₀]
  have hdd : y.regs dd = d := by rw [hI.keep dd (by simp), hdd₀]
  have hct : termCost TC w Q S D tr = TC.time w Q S D tr + 30 := rfl
  have hhi := hI.hi
  have hlo := hI.lo
  obtain ⟨z, hz, o₁, o₂, o₃, hlo', hhi', hm, hk⟩ :=
    termCall_exec SC TC hw y (Q := Q) (S := S) (D := D) (tr := tr) hbeta hhalf rfl hdd
      hI.st.gl hI.st.gp hI.st.eqs hI.trAt ⟨hQ, hS, hI.le, hI.tr_mem⟩ (hfit.of_le (by omega))
  have zone : z.regs one = 1 := by rw [hk one (by simp) (by simp), hI.one_eq]
  have zzero : z.regs zero = 0 := by rw [hk zero (by simp) (by simp), hI.zero_eq]
  rw [hR] at o₁ o₂ o₃
  refine WP.seq ?_
  refine WP.of_execWithin hz ?_
  wram_exec [zone]
  refine ⟨by wram_simp, by wram_simp [zzero], by wram_simp; exact o₁,
    by wram_simp; exact o₂, by wram_simp; exact o₃, fun i hi => ?_, by wram_simp; omega,
    by wram_simp; omega, fun a ha => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    · wram_simp
      rw [hk _ (by simp) (by simp)]
      exact hI.keep _ (by simp)
  · wram_simp
    rw [hm a (by omega)]
    exact hI.mem_lt a ha

set_option maxHeartbeats 16000000 in
/-- **A halving iteration** (the step call, the product of the transversals, then done on a
balanced outcome and one unit of fuel less on a new state). -/
theorem step_iter (SC : StepCode M FO P16 O15 O11 O6 OL) (TC : TermCode M) (hKP : KovacsPraeger)
    {C : ℕ} (hC : JordanSectionBound.{0} C) {w : ℕ} (hw : 2 ≤ w)
    {x₀ : Data (32 + bkSize SC TC)} {d L f₀ T₀ : ℕ} {Q : Matrix (Fin d) (Fin d) ℚ}
    {S : List (GL (Fin d) ℤ)} {R : List (GL (Fin d) ℤ) × List (GL (Fin d) ℤ) × List (Vec d)}
    (hbeta₀ : x₀.regs beta = radix w) (hhalf₀ : x₀.regs half = w / 2) (hdd₀ : x₀.regs dd = d)
    (hQ : Q.PosDef) (hS : ∀ g ∈ S, IsQIsometry Q g) (hd : 2 ≤ d)
    (hL : ∀ g ∈ closureList S, ∀ r c, digitLen w (g.1 r c).natAbs ≤ L)
    (hfit : Fits w (f₀ + T₀)) {k : ℕ} {D : HData d} {tr : List (GL (Fin d) ℤ)}
    {y : Data (32 + bkSize SC TC)} (hI : RunInv SC TC w x₀ Q S L f₀ T₀ R (k + 1) D tr y)
    (hm1 : ¬(symChain (rho0 M P16 O15 O11 O6 OL S) D.bits).1 ≤ 1) :
    WP w ram[ ⟪stepCall SC TC⟫; ⟪prodCall SC TC⟫;
        if tag = zero then [ done ← one ] else [ fuel ← fuel - one ] ] y fun z t =>
      ∃ s', LInv SC TC w x₀ Q S L f₀ T₀ R s' z ∧
        t + 6 + LPot SC TC w Q S L s' ≤ loopTime SC TC w Q S L (k + 1) D tr := by
  have hbeta : y.regs beta = radix w := by rw [hI.keep beta (by simp), hbeta₀]
  have hhalf : y.regs half = w / 2 := by rw [hI.keep half (by simp), hhalf₀]
  have hdd : y.regs dd = d := by rw [hI.keep dd (by simp), hdd₀]
  have hv : StepValid (rho0 M P16 O15 O11 O6 OL S) Q S D :=
    ⟨hQ, hS, hd, hI.inv, hI.le, by omega⟩
  have hspec := halvingStepF_spec hKP hC M FO hQ hI.inv
  rw [halvingStepF_eq] at hspec
  have hhi := hI.hi
  have hlo := hI.lo
  have hL₁ : ∀ t ∈ tr, ∀ r c, digitLen w (t.1 r c).natAbs ≤ L ∧
      digitLen w (t⁻¹.1 r c).natAbs ≤ L := fun t ht r c =>
    ⟨hL t (hI.tr_mem t ht) r c, hL _ (inv_mem (hI.tr_mem t ht)) r c⟩
  rcases hout : halvingStepD M FO (rho0 M P16 O15 O11 O6 OL S) D with ⟨H, tr', S'⟩ | ⟨D', tr'⟩
  · -- a balanced outcome
    have hlt := loopTime_succ_balanced SC TC w Q S L k D tr hm1 hout
    have hres := loopD_succ_balanced (M := M) (FO := FO) _ k D tr hm1 hout
    rw [hout] at hspec
    obtain ⟨-, -, ⟨htrΓ, -, -⟩, -⟩ := hspec
    have hsc : stepCost SC w Q S D tr tr' L = SC.time w Q S D +
        RemoveRadicalW.ProdTransW.time tr.length tr'.length d L +
        RemoveRadicalW.ProdTransW.alloc tr.length tr'.length d L + 60 := rfl
    obtain ⟨z₁, hz₁, o₁, hlo₁, hhi₁, hm₁, hk₁⟩ :=
      stepCall_exec SC TC hw y (Q := Q) (D := D) hbeta hhalf rfl hdd hI.st hI.rho hv
        (hfit.of_le (by omega))
    rw [hout] at o₁
    obtain ⟨htag, oH, oT, oS⟩ := o₁
    have hL₂ : ∀ t ∈ tr', ∀ r c, digitLen w (t.1 r c).natAbs ≤ L ∧
        digitLen w (t⁻¹.1 r c).natAbs ≤ L := fun t ht r c =>
      ⟨hL t (hI.le (htrΓ t ht)) r c, hL _ (inv_mem (hI.le (htrΓ t ht))) r c⟩
    have htr₁ : TupleTransporterW.GLPairListAt w z₁.mem (z₁.regs ptr) tr (z₁.regs frontier) := by
      rw [hk₁ ptr (by simp) (by simp)]
      exact (hI.trAt.mono_mem hm₁).mono hlo₁
    have hbeta₁ : z₁.regs beta = radix w := by rw [hk₁ beta (by simp) (by simp), hbeta]
    obtain ⟨z₂, hz₂, hP, hlo₂, hhi₂, hm₂, hk₂⟩ :=
      prodCall_exec SC TC hw z₁ (L := L) hbeta₁ rfl htr₁ oT hL₁ hL₂ (hfit.of_le (by omega))
    have ztag : z₂.regs tag = 0 := by rw [hk₂ tag (by simp) (by simp), htag]
    have zzero : z₂.regs zero = 0 := by
      rw [hk₂ zero (by simp) (by simp), hk₁ zero (by simp) (by simp), hI.zero_eq]
    have zone : z₂.regs one = 1 := by
      rw [hk₂ one (by simp) (by simp), hk₁ one (by simp) (by simp), hI.one_eq]
    obtain rfl : R = (H, prodTransversal tr tr', S') := hI.res.symm.trans hres
    refine WP.seq ?_
    refine WP.of_execWithin hz₁ ?_
    refine WP.seq ?_
    refine WP.of_execWithin hz₂ ?_
    wram_exec [ztag, zzero, zone]
    refine ⟨none, ⟨by wram_simp, by wram_simp [zzero], ?_, ?_, ?_, fun i hi => ?_,
      by wram_simp; omega, by wram_simp; omega, fun a ha => ?_⟩, ?_⟩
    · wram_simp
      rw [hk₂ resH (by simp) (by simp)]
      exact (oH.mono_mem hm₂).mono hlo₂
    · wram_simp
      exact hP
    · wram_simp
      rw [hk₂ resS (by simp) (by simp)]
      exact Proj.vecListAt_mono (oS.mono_mem hm₂) hlo₂
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      · wram_simp
        rw [hk₂ _ (by simp) (by simp), hk₁ _ (by simp) (by simp)]
        exact hI.keep _ (by simp)
    · wram_simp
      rw [hm₂ a (by omega), hm₁ a (by omega)]
      exact hI.mem_lt a ha
    · show _ ≤ loopTime SC TC w Q S L (k + 1) D tr
      rw [hlt, hsc]
      simp only [LPot]
      omega
  · -- a new state
    have hlt := loopTime_succ_next SC TC w Q S L k D tr hm1 hout
    have hres := loopD_succ_next (M := M) (FO := FO) _ k D tr hm1 hout
    rw [hout] at hspec
    obtain ⟨hinv', -, hle', ⟨htrΓ, -, -⟩, -⟩ := hspec
    have hsc : stepCost SC w Q S D tr tr' L = SC.time w Q S D +
        RemoveRadicalW.ProdTransW.time tr.length tr'.length d L +
        RemoveRadicalW.ProdTransW.alloc tr.length tr'.length d L + 60 := rfl
    obtain ⟨z₁, hz₁, o₁, hlo₁, hhi₁, hm₁, hk₁⟩ :=
      stepCall_exec SC TC hw y (Q := Q) (D := D) hbeta hhalf rfl hdd hI.st hI.rho hv
        (hfit.of_le (by omega))
    rw [hout] at o₁
    obtain ⟨htag, oSt, oT⟩ := o₁
    have hL₂ : ∀ t ∈ tr', ∀ r c, digitLen w (t.1 r c).natAbs ≤ L ∧
        digitLen w (t⁻¹.1 r c).natAbs ≤ L := fun t ht r c =>
      ⟨hL t (hI.le (htrΓ t ht)) r c, hL _ (inv_mem (hI.le (htrΓ t ht))) r c⟩
    have htr₁ : TupleTransporterW.GLPairListAt w z₁.mem (z₁.regs ptr) tr (z₁.regs frontier) := by
      rw [hk₁ ptr (by simp) (by simp)]
      exact (hI.trAt.mono_mem hm₁).mono hlo₁
    have hbeta₁ : z₁.regs beta = radix w := by rw [hk₁ beta (by simp) (by simp), hbeta]
    obtain ⟨z₂, hz₂, hP, hlo₂, hhi₂, hm₂, hk₂⟩ :=
      prodCall_exec SC TC hw z₁ (L := L) hbeta₁ rfl htr₁ oT hL₁ hL₂ (hfit.of_le (by omega))
    have ztag : z₂.regs tag = 1 := by rw [hk₂ tag (by simp) (by simp), htag]
    have zzero : z₂.regs zero = 0 := by
      rw [hk₂ zero (by simp) (by simp), hk₁ zero (by simp) (by simp), hI.zero_eq]
    have zone : z₂.regs one = 1 := by
      rw [hk₂ one (by simp) (by simp), hk₁ one (by simp) (by simp), hI.one_eq]
    have zfuel : z₂.regs fuel = k + 1 := by
      rw [hk₂ fuel (by simp) (by simp), hk₁ fuel (by simp) (by simp), hI.fuel_eq]
    have zdone : z₂.regs done = 0 := by
      rw [hk₂ done (by simp) (by simp), hk₁ done (by simp) (by simp), hI.done_eq]
    have ztwo : z₂.regs two = 2 := by
      rw [hk₂ two (by simp) (by simp), hk₁ two (by simp) (by simp), hI.two_eq]
    have hst₂ : StateAt w z₂.mem (rho0 M P16 O15 O11 O6 OL S) D' (z₂.regs m) (z₂.regs pgl)
        (z₂.regs pgp) (z₂.regs pperm) (z₂.regs pbits) (z₂.regs nbits) (z₂.regs peqs)
        (z₂.regs frontier) := by
      rw [hk₂ m (by simp) (by simp), hk₂ pgl (by simp) (by simp), hk₂ pgp (by simp) (by simp),
        hk₂ pperm (by simp) (by simp), hk₂ pbits (by simp) (by simp),
        hk₂ nbits (by simp) (by simp), hk₂ peqs (by simp) (by simp)]
      exact (oSt.mono_mem hm₂).mono hlo₂
    have hρ₂ : RhoDataAt M P16 O15 O11 O6 OL w z₂.mem S (z₂.regs pT) (z₂.regs pR) (z₂.regs pB)
        (z₂.regs nB) (z₂.regs frontier) := by
      rw [hk₂ pT (by simp) (by simp), hk₂ pR (by simp) (by simp), hk₂ pB (by simp) (by simp),
        hk₂ nB (by simp) (by simp), hk₁ pT (by simp) (by simp), hk₁ pR (by simp) (by simp),
        hk₁ pB (by simp) (by simp), hk₁ nB (by simp) (by simp)]
      exact ((hI.rho.mono_mem fun a ha => by rw [hm₂ a (by omega), hm₁ a ha]).mono
        (by omega))
    have fk : Fits w k := hI.fuel_fit.of_le (by omega)
    refine WP.seq ?_
    refine WP.of_execWithin hz₁ ?_
    refine WP.seq ?_
    refine WP.of_execWithin hz₂ ?_
    wram_exec [ztag, zzero, zone, zfuel]
    refine ⟨some (k, D', prodTransversal tr tr'), ⟨by wram_simp [zdone], by wram_simp, fk,
      by wram_simp; exact hst₂, by wram_simp; exact hρ₂, by wram_simp; exact hP,
      by wram_simp [zone], by wram_simp [zzero], by wram_simp [ztwo], fun i hi => ?_, hinv',
      hle'.trans hI.le, mem_of_mem_prodTransversal hI.tr_mem fun t ht => hI.le (htrΓ t ht),
      hres ▸ hI.res, by wram_simp; omega, ?_, fun a ha => ?_⟩, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      · wram_simp
        rw [hk₂ _ (by simp) (by simp), hk₁ _ (by simp) (by simp)]
        exact hI.keep _ (by simp)
    · wram_simp
      rw [hlt, hsc] at hhi
      omega
    · wram_simp
      rw [hm₂ a (by omega), hm₁ a (by omega)]
      exact hI.mem_lt a ha
    · show _ ≤ loopTime SC TC w Q S L (k + 1) D tr
      rw [hlt, hsc]
      simp only [LPot]
      omega

set_option maxHeartbeats 8000000 in
/-- **One iteration of the loop** from a running state. -/
theorem body_exec (SC : StepCode M FO P16 O15 O11 O6 OL) (TC : TermCode M) (hKP : KovacsPraeger)
    {C : ℕ} (hC : JordanSectionBound.{0} C) {w : ℕ} (hw : 2 ≤ w)
    {x₀ : Data (32 + bkSize SC TC)} {d L f₀ T₀ : ℕ} {Q : Matrix (Fin d) (Fin d) ℚ}
    {S : List (GL (Fin d) ℤ)} {R : List (GL (Fin d) ℤ) × List (GL (Fin d) ℤ) × List (Vec d)}
    (hbeta₀ : x₀.regs beta = radix w) (hhalf₀ : x₀.regs half = w / 2) (hdd₀ : x₀.regs dd = d)
    (hQ : Q.PosDef) (hS : ∀ g ∈ S, IsQIsometry Q g) (hd : 2 ≤ d)
    (hL : ∀ g ∈ closureList S, ∀ r c, digitLen w (g.1 r c).natAbs ≤ L)
    (hfit : Fits w (f₀ + T₀)) {n : ℕ} {D : HData d} {tr : List (GL (Fin d) ℤ)}
    {y : Data (32 + bkSize SC TC)} (hI : RunInv SC TC w x₀ Q S L f₀ T₀ R n D tr y) :
    ∃ s' z t, ExecWithin w (body SC TC) y z t ∧ LInv SC TC w x₀ Q S L f₀ T₀ R s' z ∧
      t + 2 + LPot SC TC w Q S L s' ≤ loopTime SC TC w Q S L n D tr := by
  suffices h : WP w (body SC TC) y fun z t => ∃ s', LInv SC TC w x₀ Q S L f₀ T₀ R s' z ∧
      t + 2 + LPot SC TC w Q S L s' ≤ loopTime SC TC w Q S L n D tr by
    obtain ⟨z, t, hz, s', hI', hle⟩ := h
    exact ⟨s', z, t, hz, hI', hle⟩
  unfold body
  rcases n with _ | k
  · refine WP.branch_eq (a := 0) (b := 0) hI.fuel_eq hI.zero_eq (fun _ => ?_)
      (fun h => absurd rfl h)
    refine (term_iter SC TC hw hbeta₀ hhalf₀ hdd₀ hQ hS hfit hI hI.res le_rfl).mono ?_
    rintro z t ⟨ht, hD⟩
    refine ⟨none, hD, ?_⟩
    simp only [LPot, loopTime_zero, termCost]
    omega
  · refine WP.branch_eq (a := k + 1) (b := 0) hI.fuel_eq hI.zero_eq
      (fun h => absurd h (by omega)) (fun _ => ?_)
    by_cases hm1 : (symChain (rho0 M P16 O15 O11 O6 OL S) D.bits).1 ≤ 1
    · refine WP.branch_lt (a := (symChain (rho0 M P16 O15 O11 O6 OL S) D.bits).1) (b := 2)
        hI.st.m_eq hI.two_eq (fun _ => ?_) (fun h => absurd (by omega) h)
      have hR : termOut M D tr = R :=
        (loopD_succ_of_le (M := M) (FO := FO) _ k D tr hm1).symm.trans hI.res
      have hc : loopTime SC TC w Q S L (k + 1) D tr = termCost TC w Q S D tr :=
        loopTime_succ_of_le SC TC w Q S L k D tr hm1
      refine (term_iter SC TC hw hbeta₀ hhalf₀ hdd₀ hQ hS hfit hI hR hc.ge).mono ?_
      rintro z t ⟨ht, hD⟩
      refine ⟨none, hD, ?_⟩
      simp only [LPot]
      rw [hc]
      unfold termCost
      omega
    · refine WP.branch_lt (a := (symChain (rho0 M P16 O15 O11 O6 OL S) D.bits).1) (b := 2)
        hI.st.m_eq hI.two_eq (fun h => absurd (by omega) hm1) (fun _ => ?_)
      refine (step_iter SC TC hKP hC hw hbeta₀ hhalf₀ hdd₀ hQ hS hd hL hfit hI hm1).mono ?_
      rintro z t ⟨s', hI', hle⟩
      exact ⟨s', hI', by omega⟩

set_option maxHeartbeats 8000000 in
/-- **Lemma 16's loop on the word RAM** (refines `loopD` exactly). From a first-order state `D`
(`StateAt`) with the data of Lemma 10's action (`RhoDataAt`) for the generators `S` of `G`, the
transversal `tr` at `ptr` (`GLPairListAt`), the fuel in `fuel` and `done = 0`, under the validity
of Lemma 16's construction (`Q` positive definite, isometric `S`, `d ≥ 2`, the invariant (21),
`Γ ≤ G`, `tr ⊆ G`, and a digit bound `L` for the entries of the elements of `G`), and
`f + loopTime …` fitting a word, the loop leaves `loopD M FO s₀ fuel D tr` in `resH`
(`GLListAt`), `ptr` (`GLPairListAt`) and `resS` (`VecListAt`), within `loopTime … + 2`
instructions (which also bound the cells used). Memory below `f` and the data of `ρ`, `d`, the
radix and `w / 2` are unchanged. Lemma 14 at Level F (`halvingStepF_spec`, assuming [KP89] and a
Jordan constant `C`) keeps the validity along the loop. -/
theorem loop_exec (SC : StepCode M FO P16 O15 O11 O6 OL) (TC : TermCode M) (hKP : KovacsPraeger)
    {C : ℕ} (hC : JordanSectionBound.{0} C) {w : ℕ} (hw : 2 ≤ w) (x : Data (32 + bkSize SC TC))
    {d L f fuel₀ : ℕ} {Q : Matrix (Fin d) (Fin d) ℚ} {S : List (GL (Fin d) ℤ)} {D : HData d}
    {tr : List (GL (Fin d) ℤ)}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hdd : x.regs dd = d)
    (hf : x.regs frontier = f) (hQ : Q.PosDef) (hS : ∀ g ∈ S, IsQIsometry Q g) (hd : 2 ≤ d)
    (hL : ∀ g ∈ closureList S, ∀ r c, digitLen w (g.1 r c).natAbs ≤ L)
    (hst : StateAt w x.mem (rho0 M P16 O15 O11 O6 OL S) D (x.regs m) (x.regs pgl) (x.regs pgp)
      (x.regs pperm) (x.regs pbits) (x.regs nbits) (x.regs peqs) f)
    (hρ : RhoDataAt M P16 O15 O11 O6 OL w x.mem S (x.regs pT) (x.regs pR) (x.regs pB)
      (x.regs nB) f)
    (htr : TupleTransporterW.GLPairListAt w x.mem (x.regs ptr) tr f)
    (hfuel : x.regs fuel = fuel₀) (hfuelfit : Fits w fuel₀) (hdone : x.regs done = 0)
    (hone : x.regs one = 1) (hzero : x.regs zero = 0) (htwo : x.regs two = 2)
    (hinv : StateInv Q (D.toHState (rho0 M P16 O15 O11 O6 OL S)))
    (hle : closureList D.gens ≤ closureList S) (htrS : ∀ t ∈ tr, t ∈ closureList S)
    (hfit : Fits w (f + loopTime SC TC w Q S L fuel₀ D tr)) :
    ∃ y, ExecWithin w (loop SC TC) x y (loopTime SC TC w Q S L fuel₀ D tr + 2) ∧
      DoneInv SC TC w x f (loopTime SC TC w Q S L fuel₀ D tr)
        (loopD M FO (rho0 M P16 O15 O11 O6 OL S) fuel₀ D tr) y := by
  set T₀ := loopTime SC TC w Q S L fuel₀ D tr with hT₀
  set R := loopD M FO (rho0 M P16 O15 O11 O6 OL S) fuel₀ D tr with hR
  have hx : LInv SC TC w x Q S L f T₀ R (some (fuel₀, D, tr)) x := by
    show RunInv SC TC w x Q S L f T₀ R fuel₀ D tr x
    exact ⟨hdone, hfuel, hfuelfit, hf ▸ hst, hf ▸ hρ, hf ▸ htr, hone, hzero, htwo,
      fun _ _ => rfl, hinv, hle, htrS, rfl, by omega, by omega, fun _ _ => rfl⟩
  obtain ⟨s', y, hy, hIy, hexit⟩ := ExecWithin.loop_potential_state
    (LInv SC TC w x Q S L f T₀ R) (LPot SC TC w Q S L) (cond := .eq done zero)
    (body := body SC TC) (w := w) (fun s z hI hc => by
      rcases s with _ | ⟨n, D', tr'⟩
      · exact absurd hc (by
          show ¬z.regs done = z.regs zero
          rw [hI.done_eq, hI.zero_eq]; omega)
      · exact body_exec SC TC hKP hC hw hbeta hhalf hdd hQ hS hd hL hfit hI) hx
  rcases s' with _ | ⟨n, D', tr'⟩
  · exact ⟨y, hy, hIy⟩
  · exact absurd (show y.regs done = y.regs zero from by
      rw [hIy.done_eq, hIy.zero_eq]) hexit

end LoopW

end SingleExponentialLIP.WordRAM.Lemma16W
