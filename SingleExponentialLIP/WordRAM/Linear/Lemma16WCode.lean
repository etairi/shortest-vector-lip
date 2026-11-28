import SingleExponentialLIP.WordRAM.Linear.Lemma16WLoop
import SingleExponentialLIP.WordRAM.Linear.Lemma16WGuard2
import SingleExponentialLIP.WordRAM.Linear.Lemma16WSym
import SingleExponentialLIP.WordRAM.Machine.AsmCoW

/-!
# Lemma 16 on the word RAM: the program, relative to the step and terminal contracts

Lemma 16 of *Lattice Isomorphism in Single-Exponential Time via the Geometry of Shortest Vectors*
(*A balanced subspace with a small orbit*, Section 5.1) is used in guarded form
(`guardedBS (balancedSplitOf …)`, `Final.lean`): its `run Q S` is
`if bsGuard Q S then balancedSplitF M P16 O15 O11 O6 OL FO Q S else ([], [], [])`. This file gives
the word-RAM program of that function and its contract `BalancedSplitCode`
(`WordRAM/Machine/AsmCoW.lean`), relative to the two contracts of `WordRAM/Linear/Lemma16WLoop.lean`
(one halving step `StepCode`, the terminal case `TermCode`).

## The program `Lemma16CodeW.program K SC TC`

1. The guard (`GuardW`, `WordRAM/Linear/Lemma16WGuard2.lean`): `2 ≤ d`, `posDefTest Q`, and the
   isometry test of every generator; exact on every input.
2. Off the guard: the record `[→[], →[], →[]]` (`emptyOut`).
3. Under the guard: Lemma 10 (`Lemma10W.program K`: the degree, the generators of `J` with and
   without inverses, their images under `ρ`, the transversal of `G/J`) and, in the same bank, the
   data of `ρ` (`RhoDataW.program K`); the first-order initial state `initData` (no equations, the
   empty chain); the loop (`LoopW.loop SC TC`, fuel `m₀ + 1`); the transversal by its matrices
   (`RemoveRadicalW.PairFstListW`); the output record `[→H, →R, →S]` (`BSOutAt`).

The program depends only on the cited codes `K` and the two codes `SC`, `TC` (`program_eq`, `rfl`
form `codeOf_code`).

## Main results

* **`Lemma16CodeW.exec`**: the program computes `(guardedBS (balancedSplitOf …)).run Q S` on every
  input, within `time K SC TC w Q S` instructions (the guard, and under the guard Lemma 10, the
  data of `ρ`, the loop at its cost `loopTime`, and the conversion, all at the bit lengths of `Q`
  (`matBits Q`) and the actual counts).
* **`balancedSplitCodeOf`**: a `BalancedSplitCode (guardedBS (balancedSplitOf hKP C hC hHM hGK hRob
  M P16 O15 O11 O6 OL FO))`, and `balancedSplitCodeOf_code` (`rfl`).

The validity used inside the loop (`StepValid`) comes from the guard (`posDef_of_bsGuard`,
`isQIsometry_of_bsGuard`) and from Lemma 10 at Level F (`lemma10F_spec`, assuming [HM16], [GK00],
[Rob24]); Lemma 14 (`halvingStepF_spec`) assumes [KP89] and the Jordan constant `C`.
-/

namespace SingleExponentialLIP.WordRAM.Lemma16W

open Cslib.WordRAM Cslib.WordRAM.Multiword
open Algorithm Algorithm.BalancedSplitF Algorithm.PairStabilizer

namespace Lemma16CodeW

variable {M : MembershipOracle} {FO : FactorOracle} {P16 : QuotientSolvableRadicalOracle}
  {O15 : QuotientSocleOracle} {O11 : QuotientChiefSeriesOracle} {O6 : QuotientCentralizerOracle}
  {OL : SimpleQuotientRepOracle}

/-- The size of the shared bank (guard, Lemma 10, the loop, `PairFstListW`). -/
def tbk (K : Lemma10W.Codes M P16 O15 O11 O6 OL) (SC : StepCode M FO P16 O15 O11 O6 OL)
    (TC : TermCode M) : ℕ :=
  200 + Lemma10W.bkSize K + LoopW.bkSize SC TC

/-- The bank: register `j` of a called program is register `48 + j`. -/
def bank (K : Lemma10W.Codes M P16 O15 O11 O6 OL) (SC : StepCode M FO P16 O15 O11 O6 OL)
    (TC : TermCode M) {k : ℕ} (h : k ≤ tbk K SC TC) (j : Fin k) : Fin (48 + tbk K SC TC) :=
  ⟨48 + j.val, by have := j.2; omega⟩

/-- The bank is injective. -/
theorem bank_injective (K : Lemma10W.Codes M P16 O15 O11 O6 OL)
    (SC : StepCode M FO P16 O15 O11 O6 OL) (TC : TermCode M) {k : ℕ} (h : k ≤ tbk K SC TC) :
    (bank K SC TC h).Injective := by
  intro a b e
  have := congrArg Fin.val e
  simp only [bank] at this
  exact Fin.ext (by omega)

/-- The bank avoids the own registers `0, …, 47`. -/
theorem bank_ne (K : Lemma10W.Codes M P16 O15 O11 O6 OL) (SC : StepCode M FO P16 O15 O11 O6 OL)
    (TC : TermCode M) {k : ℕ} (h : k ≤ tbk K SC TC) (j : Fin k) (i : Fin (48 + tbk K SC TC))
    (hi : i.val < 48) : bank K SC TC h j ≠ i := by
  intro e
  have := congrArg Fin.val e
  simp only [bank] at this
  omega

/-- The guard fits the bank. -/
theorem hG (K : Lemma10W.Codes M P16 O15 O11 O6 OL) (SC : StepCode M FO P16 O15 O11 O6 OL)
    (TC : TermCode M) : 159 ≤ tbk K SC TC := by unfold tbk; omega

/-- Lemma 10 fits the bank. -/
theorem hL (K : Lemma10W.Codes M P16 O15 O11 O6 OL) (SC : StepCode M FO P16 O15 O11 O6 OL)
    (TC : TermCode M) : 64 + Lemma10W.bkSize K ≤ tbk K SC TC := by unfold tbk; omega

/-- The loop fits the bank. -/
theorem hP (K : Lemma10W.Codes M P16 O15 O11 O6 OL) (SC : StepCode M FO P16 O15 O11 O6 OL)
    (TC : TermCode M) : 32 + LoopW.bkSize SC TC ≤ tbk K SC TC := by unfold tbk; omega

/-- `PairFstListW` fits the bank. -/
theorem hF (K : Lemma10W.Codes M P16 O15 O11 O6 OL) (SC : StepCode M FO P16 O15 O11 O6 OL)
    (TC : TermCode M) : 10 ≤ tbk K SC TC := by unfold tbk; omega

section Regs

variable {K : Lemma10W.Codes M P16 O15 O11 O6 OL} {SC : StepCode M FO P16 O15 O11 O6 OL}
  {TC : TermCode M}

/-- Input: the Gram matrix `Q` (`MatAt`; preserved). -/
abbrev pq : Fin (48 + tbk K SC TC) := ⟨0, by omega⟩
/-- Input: the generators `S` (`GLListAt`; preserved). -/
abbrev ps : Fin (48 + tbk K SC TC) := ⟨1, by omega⟩
/-- `radix w` (preserved). -/
abbrev beta : Fin (48 + tbk K SC TC) := ⟨2, by omega⟩
/-- `w / 2` (preserved). -/
abbrev half : Fin (48 + tbk K SC TC) := ⟨3, by omega⟩
/-- The frontier. -/
abbrev frontier : Fin (48 + tbk K SC TC) := ⟨4, by omega⟩
/-- Output: the address of the record `[→H, →R, →S]` (`BSOutAt`). -/
abbrev res : Fin (48 + tbk K SC TC) := ⟨5, by omega⟩
/-- The flag of the guard. -/
abbrev flag : Fin (48 + tbk K SC TC) := ⟨6, by omega⟩
/-- The dimension `d`. -/
abbrev kdim : Fin (48 + tbk K SC TC) := ⟨7, by omega⟩
/-- Scratch. -/
abbrev t : Fin (48 + tbk K SC TC) := ⟨8, by omega⟩
/-- Constant one. -/
abbrev one : Fin (48 + tbk K SC TC) := ⟨9, by omega⟩
/-- Constant zero. -/
abbrev zero : Fin (48 + tbk K SC TC) := ⟨10, by omega⟩
/-- Constant two. -/
abbrev two : Fin (48 + tbk K SC TC) := ⟨11, by omega⟩
/-- Constant three. -/
abbrev three : Fin (48 + tbk K SC TC) := ⟨12, by omega⟩
/-- The empty equations (`VecListAt`). -/
abbrev eqsP : Fin (48 + tbk K SC TC) := ⟨13, by omega⟩
/-- The output transversal by its matrices (`GLListAt`). -/
abbrev rT : Fin (48 + tbk K SC TC) := ⟨14, by omega⟩
/-- The base of the empty output. -/
abbrev e : Fin (48 + tbk K SC TC) := ⟨15, by omega⟩
/-- Scratch. -/
abbrev u : Fin (48 + tbk K SC TC) := ⟨16, by omega⟩
/-- The fuel `m₀ + 1`. -/
abbrev fz : Fin (48 + tbk K SC TC) := ⟨17, by omega⟩
/-- Lemma 10: the degree `m₀`. -/
abbrev om : Fin (48 + tbk K SC TC) := ⟨18, by omega⟩
/-- Lemma 10: the generators of `J` (`GLListAt`). -/
abbrev ogl : Fin (48 + tbk K SC TC) := ⟨19, by omega⟩
/-- Lemma 10: the generators of `J` with inverses (`GLPairListAt`). -/
abbrev ogp : Fin (48 + tbk K SC TC) := ⟨20, by omega⟩
/-- Lemma 10: their images under `ρ` (`PermListAt`). -/
abbrev operm : Fin (48 + tbk K SC TC) := ⟨21, by omega⟩
/-- Lemma 10: the transversal of `G/J` (`GLPairListAt`). -/
abbrev oT : Fin (48 + tbk K SC TC) := ⟨22, by omega⟩
/-- The socle factors (data of `ρ`). -/
abbrev opT : Fin (48 + tbk K SC TC) := ⟨23, by omega⟩
/-- The radical generators (data of `ρ`). -/
abbrev opR : Fin (48 + tbk K SC TC) := ⟨24, by omega⟩
/-- The indices `I_B` (data of `ρ`). -/
abbrev opB : Fin (48 + tbk K SC TC) := ⟨25, by omega⟩
/-- The number of indices `I_B` (data of `ρ`). -/
abbrev onB : Fin (48 + tbk K SC TC) := ⟨26, by omega⟩
/-- The loop's generators of `H` (`GLListAt`). -/
abbrev oH : Fin (48 + tbk K SC TC) := ⟨27, by omega⟩
/-- The loop's basis of `S` (`VecListAt`). -/
abbrev oS : Fin (48 + tbk K SC TC) := ⟨28, by omega⟩
/-- The loop's transversal (`GLPairListAt`). -/
abbrev optr : Fin (48 + tbk K SC TC) := ⟨29, by omega⟩

/-- Bank register `GuardW.pq`. -/
abbrev gq : Fin (48 + tbk K SC TC) := ⟨195, by unfold tbk; omega⟩
/-- Bank register `GuardW.ps`. -/
abbrev gs : Fin (48 + tbk K SC TC) := ⟨196, by unfold tbk; omega⟩
/-- Bank register `GuardW.beta`. -/
abbrev gBeta : Fin (48 + tbk K SC TC) := ⟨197, by unfold tbk; omega⟩
/-- Bank register `GuardW.half`. -/
abbrev gHalf : Fin (48 + tbk K SC TC) := ⟨198, by unfold tbk; omega⟩
/-- Bank register `GuardW.frontier`. -/
abbrev gFr : Fin (48 + tbk K SC TC) := ⟨199, by unfold tbk; omega⟩
/-- Bank register `GuardW.flag`. -/
abbrev gFlag : Fin (48 + tbk K SC TC) := ⟨200, by unfold tbk; omega⟩

/-- Bank register `Lemma10W.pS`. -/
abbrev lS : Fin (48 + tbk K SC TC) := ⟨48, by unfold tbk; omega⟩
/-- Bank register `Lemma10W.dd`. -/
abbrev lDd : Fin (48 + tbk K SC TC) := ⟨49, by unfold tbk; omega⟩
/-- Bank register `Lemma10W.beta`. -/
abbrev lBeta : Fin (48 + tbk K SC TC) := ⟨50, by unfold tbk; omega⟩
/-- Bank register `Lemma10W.half`. -/
abbrev lHalf : Fin (48 + tbk K SC TC) := ⟨51, by unfold tbk; omega⟩
/-- Bank register `Lemma10W.frontier`. -/
abbrev lFr : Fin (48 + tbk K SC TC) := ⟨52, by unfold tbk; omega⟩
/-- Bank register `Lemma10W.resM`. -/
abbrev lM : Fin (48 + tbk K SC TC) := ⟨53, by unfold tbk; omega⟩
/-- Bank register `Lemma10W.resG`. -/
abbrev lG : Fin (48 + tbk K SC TC) := ⟨54, by unfold tbk; omega⟩
/-- Bank register `Lemma10W.resGP`. -/
abbrev lGP : Fin (48 + tbk K SC TC) := ⟨55, by unfold tbk; omega⟩
/-- Bank register `Lemma10W.resP`. -/
abbrev lP : Fin (48 + tbk K SC TC) := ⟨56, by unfold tbk; omega⟩
/-- Bank register `Lemma10W.resT`. -/
abbrev lT : Fin (48 + tbk K SC TC) := ⟨57, by unfold tbk; omega⟩
/-- Bank register `Lemma10W.pR`. -/
abbrev lR : Fin (48 + tbk K SC TC) := ⟨69, by unfold tbk; omega⟩
/-- Bank register `Lemma10W.pTs`. -/
abbrev lTs : Fin (48 + tbk K SC TC) := ⟨70, by unfold tbk; omega⟩
/-- Bank register `Lemma10W.pB`. -/
abbrev lB : Fin (48 + tbk K SC TC) := ⟨71, by unfold tbk; omega⟩
/-- Bank register `Lemma10W.nB`. -/
abbrev lNB : Fin (48 + tbk K SC TC) := ⟨72, by unfold tbk; omega⟩

/-- Bank register `LoopW.m`. -/
abbrev p0 : Fin (48 + tbk K SC TC) := ⟨48, by unfold tbk; omega⟩
/-- Bank register `LoopW.pgl`. -/
abbrev p1 : Fin (48 + tbk K SC TC) := ⟨49, by unfold tbk; omega⟩
/-- Bank register `LoopW.pgp`. -/
abbrev p2 : Fin (48 + tbk K SC TC) := ⟨50, by unfold tbk; omega⟩
/-- Bank register `LoopW.pperm`. -/
abbrev p3 : Fin (48 + tbk K SC TC) := ⟨51, by unfold tbk; omega⟩
/-- Bank register `LoopW.pbits`. -/
abbrev p4 : Fin (48 + tbk K SC TC) := ⟨52, by unfold tbk; omega⟩
/-- Bank register `LoopW.nbits`. -/
abbrev p5 : Fin (48 + tbk K SC TC) := ⟨53, by unfold tbk; omega⟩
/-- Bank register `LoopW.peqs`. -/
abbrev p6 : Fin (48 + tbk K SC TC) := ⟨54, by unfold tbk; omega⟩
/-- Bank register `LoopW.pT`. -/
abbrev p7 : Fin (48 + tbk K SC TC) := ⟨55, by unfold tbk; omega⟩
/-- Bank register `LoopW.pR`. -/
abbrev p8 : Fin (48 + tbk K SC TC) := ⟨56, by unfold tbk; omega⟩
/-- Bank register `LoopW.pB`. -/
abbrev p9 : Fin (48 + tbk K SC TC) := ⟨57, by unfold tbk; omega⟩
/-- Bank register `LoopW.nB`. -/
abbrev p10 : Fin (48 + tbk K SC TC) := ⟨58, by unfold tbk; omega⟩
/-- Bank register `LoopW.dd`. -/
abbrev p11 : Fin (48 + tbk K SC TC) := ⟨59, by unfold tbk; omega⟩
/-- Bank register `LoopW.beta`. -/
abbrev p12 : Fin (48 + tbk K SC TC) := ⟨60, by unfold tbk; omega⟩
/-- Bank register `LoopW.half`. -/
abbrev p13 : Fin (48 + tbk K SC TC) := ⟨61, by unfold tbk; omega⟩
/-- Bank register `LoopW.frontier`. -/
abbrev p14 : Fin (48 + tbk K SC TC) := ⟨62, by unfold tbk; omega⟩
/-- Bank register `LoopW.resH`. -/
abbrev p16 : Fin (48 + tbk K SC TC) := ⟨64, by unfold tbk; omega⟩
/-- Bank register `LoopW.resS`. -/
abbrev p18 : Fin (48 + tbk K SC TC) := ⟨66, by unfold tbk; omega⟩
/-- Bank register `LoopW.ptr`. -/
abbrev p19 : Fin (48 + tbk K SC TC) := ⟨67, by unfold tbk; omega⟩
/-- Bank register `LoopW.fuel`. -/
abbrev p20 : Fin (48 + tbk K SC TC) := ⟨68, by unfold tbk; omega⟩
/-- Bank register `LoopW.done`. -/
abbrev p21 : Fin (48 + tbk K SC TC) := ⟨69, by unfold tbk; omega⟩
/-- Bank register `LoopW.one`. -/
abbrev p22 : Fin (48 + tbk K SC TC) := ⟨70, by unfold tbk; omega⟩
/-- Bank register `LoopW.zero`. -/
abbrev p23 : Fin (48 + tbk K SC TC) := ⟨71, by unfold tbk; omega⟩
/-- Bank register `LoopW.two`. -/
abbrev p24 : Fin (48 + tbk K SC TC) := ⟨72, by unfold tbk; omega⟩

/-- Bank register `PairFstListW.pl`. -/
abbrev f0 : Fin (48 + tbk K SC TC) := ⟨48, by unfold tbk; omega⟩
/-- Bank register `PairFstListW.frontier`. -/
abbrev f1 : Fin (48 + tbk K SC TC) := ⟨49, by unfold tbk; omega⟩
/-- Bank register `PairFstListW.res`. -/
abbrev f2 : Fin (48 + tbk K SC TC) := ⟨50, by unfold tbk; omega⟩

end Regs

/-- **Lemma 10 and the data of `ρ`** (in the same bank), and their outputs into own registers. -/
def mainA (K : Lemma10W.Codes M P16 O15 O11 O6 OL) (SC : StepCode M FO P16 O15 O11 O6 OL)
    (TC : TermCode M) : Code .standard (48 + tbk K SC TC) := ram[
  lS ← ps; lDd ← kdim; lBeta ← beta; lHalf ← half; lFr ← frontier;
  ⟪(Lemma10W.program K).rename (bank K SC TC (hL K SC TC))⟫;
  ⟪(RhoDataW.program K).rename (bank K SC TC (hL K SC TC))⟫;
  frontier ← lFr; om ← lM; ogl ← lG; ogp ← lGP; operm ← lP; oT ← lT; opT ← lTs; opR ← lR;
  opB ← lB; onB ← lNB ]

/-- **The empty equations** `[0, d]` (a `VecListAt` of no vectors of length `d`) and the fuel. -/
def mainB (K : Lemma10W.Codes M P16 O15 O11 O6 OL) (SC : StepCode M FO P16 O15 O11 O6 OL)
    (TC : TermCode M) : Code .standard (48 + tbk K SC TC) := ram[
  eqsP ← frontier; *eqsP ← zero; t ← eqsP + one; *t ← kdim; frontier ← eqsP + two;
  fz ← om + one ]

/-- **The loop** from the first-order initial state. -/
def mainC (K : Lemma10W.Codes M P16 O15 O11 O6 OL) (SC : StepCode M FO P16 O15 O11 O6 OL)
    (TC : TermCode M) : Code .standard (48 + tbk K SC TC) := ram[
  p0 ← om; p1 ← ogl; p2 ← ogp; p3 ← operm; p4 ← frontier; p5 ← zero; p6 ← eqsP; p7 ← opT;
  p8 ← opR; p9 ← opB; p10 ← onB; p11 ← kdim; p12 ← beta; p13 ← half; p14 ← frontier;
  p19 ← oT; p20 ← fz; p21 ← zero; p22 ← one; p23 ← zero; p24 ← two;
  ⟪(LoopW.loop SC TC).rename (bank K SC TC (hP K SC TC))⟫;
  frontier ← p14; oH ← p16; oS ← p18; optr ← p19 ]

/-- **The output**: the transversal by its matrices, then the record `[→H, →R, →S]`. -/
def mainD (K : Lemma10W.Codes M P16 O15 O11 O6 OL) (SC : StepCode M FO P16 O15 O11 O6 OL)
    (TC : TermCode M) : Code .standard (48 + tbk K SC TC) := ram[
  f0 ← optr; f1 ← frontier;
  ⟪RemoveRadicalW.PairFstListW.program.rename (bank K SC TC (hF K SC TC))⟫;
  rT ← f2; frontier ← f1;
  res ← frontier; *res ← oH; t ← res + one; *t ← rT; t ← res + two; *t ← oS;
  frontier ← res + three ]

/-- **The empty output** `([], [], [])`: the cells `[0, 0, d]` (an empty `GLListAt` and an empty
`VecListAt` of vectors of length `d`), then the record `[e, e, e + 1]`. -/
def emptyOut (K : Lemma10W.Codes M P16 O15 O11 O6 OL) (SC : StepCode M FO P16 O15 O11 O6 OL)
    (TC : TermCode M) : Code .standard (48 + tbk K SC TC) := ram[
  e ← frontier; *e ← zero; t ← e + one; *t ← zero; t ← e + two; *t ← kdim;
  res ← e + three; *res ← e; t ← res + one; *t ← e; t ← res + two; u ← e + one; *t ← u;
  frontier ← res + three ]

/-- **Lemma 16 on the word RAM** (the guarded balanced split): the guard, then the main part or
the empty output. -/
def program (K : Lemma10W.Codes M P16 O15 O11 O6 OL) (SC : StepCode M FO P16 O15 O11 O6 OL)
    (TC : TermCode M) : Code .standard (48 + tbk K SC TC) := ram[
  one ← #1; zero ← #0; two ← #2; three ← #3; kdim ← *pq;
  gq ← pq; gs ← ps; gBeta ← beta; gHalf ← half; gFr ← frontier;
  ⟪GuardW.program.rename (bank K SC TC (hG K SC TC))⟫; flag ← gFlag; frontier ← gFr;
  if flag = one then [ ⟪mainA K SC TC⟫; ⟪mainB K SC TC⟫; ⟪mainC K SC TC⟫; ⟪mainD K SC TC⟫ ]
    else [ ⟪emptyOut K SC TC⟫ ] ]

/-! ### The phases -/

/-- The own registers outside `W` keep their values. -/
def Keeps (K : Lemma10W.Codes M P16 O15 O11 O6 OL) (SC : StepCode M FO P16 O15 O11 O6 OL)
    (TC : TermCode M) (x y : Data (48 + tbk K SC TC)) (W : List (Fin (48 + tbk K SC TC))) :
    Prop :=
  ∀ i : Fin (48 + tbk K SC TC), i.val < 48 → i ∉ W → y.regs i = x.regs i

/-- **The empty output** `([], [], [])`. -/
theorem emptyOut_exec (K : Lemma10W.Codes M P16 O15 O11 O6 OL)
    (SC : StepCode M FO P16 O15 O11 O6 OL) (TC : TermCode M) {w : ℕ}
    (x : Data (48 + tbk K SC TC)) {d f : ℕ} (hf : x.regs frontier = f)
    (hzero : x.regs zero = 0) (hone : x.regs one = 1) (htwo : x.regs two = 2)
    (hthree : x.regs three = 3) (hk : x.regs kdim = d) (hfit : Fits w (f + 6)) :
    ∃ y, ExecWithin w (emptyOut K SC TC) x y 14 ∧
      BSOutAt w y.mem (y.regs res)
        (([], [], []) : List (GL (Fin d) ℤ) × List (GL (Fin d) ℤ) × List (Vec d))
        (y.regs frontier) ∧
      y.regs frontier = f + 6 ∧ (∀ a < f, y.mem a = x.mem a) ∧
      Keeps K SC TC x y [e, t, u, res, frontier] := by
  have f₁ : Fits w (f + 1) := hfit.of_le (by omega)
  have f₂ : Fits w (f + 2) := hfit.of_le (by omega)
  have f₃ : Fits w (f + 3) := hfit.of_le (by omega)
  have f₄ : Fits w (f + 3 + 1) := hfit.of_le (by omega)
  have f₅ : Fits w (f + 3 + 2) := hfit.of_le (by omega)
  have f₆ : Fits w (f + 3 + 3) := hfit.of_le (by omega)
  unfold emptyOut
  wram_exec [hf, hzero, hone, htwo, hthree, hk]
  refine ⟨⟨?_, ⟨?_, ?_, fun k hk => absurd hk (by simp)⟩, ⟨?_, ?_, fun k hk => absurd hk (by simp)⟩,
    ⟨?_, ?_, ?_, fun j => j.elim0⟩⟩, ?_, fun a ha => ?_, fun i hi hW => ?_⟩
  all_goals try wram_simp
  all_goals simp
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hW
    obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := hW
    simp only [Function.update_of_ne h₁, Function.update_of_ne h₂, Function.update_of_ne h₃,
      Function.update_of_ne h₄, Function.update_of_ne h₅]

/-- **The empty equations and the fuel.** -/
theorem mainB_exec (K : Lemma10W.Codes M P16 O15 O11 O6 OL)
    (SC : StepCode M FO P16 O15 O11 O6 OL) (TC : TermCode M) {w : ℕ}
    (x : Data (48 + tbk K SC TC)) {d f m₀ : ℕ} (hf : x.regs frontier = f)
    (hzero : x.regs zero = 0) (hone : x.regs one = 1) (htwo : x.regs two = 2)
    (hk : x.regs kdim = d) (hm : x.regs om = m₀) (hfit : Fits w (f + 2))
    (hfm : Fits w (m₀ + 1)) :
    ∃ y, ExecWithin w (mainB K SC TC) x y 6 ∧ y.regs eqsP = f ∧
      VecListAt w y.mem f ([] : List (Vec d)).get (f + 2) ∧ y.regs frontier = f + 2 ∧
      y.regs fz = m₀ + 1 ∧ (∀ a < f, y.mem a = x.mem a) ∧
      Keeps K SC TC x y [eqsP, t, frontier, fz] := by
  have f₁ : Fits w (f + 1) := hfit.of_le (by omega)
  unfold mainB
  wram_exec [hf, hzero, hone, htwo, hk, hm]
  refine ⟨?_, ⟨?_, ?_, ?_, fun j => j.elim0⟩, ?_, ?_, fun a ha => ?_, fun i hi hW => ?_⟩
  all_goals try wram_simp
  all_goals simp
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hW
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hW
    simp only [Function.update_of_ne h₁, Function.update_of_ne h₂, Function.update_of_ne h₃,
      Function.update_of_ne h₄]

/-- The digit bound for the entries of the isometries of `Q` (Lemma 8, Eq. (20)), at the bit
lengths of `Q`. -/
abbrev isoLQ {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℚ) : ℕ :=
  Lemma10W.isoL d (PointFilterW.Heights.matBits Q)

/-- The bit bound for the entries of the isometries of `Q`, at the bit lengths of `Q`. -/
abbrev isoBQ {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℚ) : ℕ :=
  Lemma10W.isoB d (PointFilterW.Heights.matBits Q)

/-- Every element of `⟨S⟩` has entries of at most `isoLQ Q` digits, for isometries `S` of a
positive definite `Q`. -/
theorem digitLen_le_isoLQ {w d : ℕ} (hw : 2 ≤ w) {Q : Matrix (Fin d) (Fin d) ℚ} (hQ : Q.PosDef)
    {S : List (GL (Fin d) ℤ)} (hSQ : ∀ s ∈ S, IsQIsometry Q s) :
    ∀ g ∈ closureList S, ∀ r c, digitLen w (g.1 r c).natAbs ≤ isoLQ Q :=
  fun g hg r c => VecTransporterW.digitLen_le_isoL hw hQ (PointFilterClosed.le_matBits Q) g
    (closure_le_aut hSQ hg) r c

set_option maxHeartbeats 16000000 in
/-- **Lemma 10 and the data of `ρ`.** -/
theorem mainA_exec (K : Lemma10W.Codes M P16 O15 O11 O6 OL)
    (SC : StepCode M FO P16 O15 O11 O6 OL) (TC : TermCode M) {w : ℕ} (hw : 2 ≤ w)
    (x : Data (48 + tbk K SC TC)) {d f : ℕ} {Q : Matrix (Fin d) (Fin d) ℚ}
    {S : List (GL (Fin d) ℤ)}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hk : x.regs kdim = d) (hS : GLListAt w x.mem (x.regs ps) S f) (hQ : Q.PosDef)
    (hSQ : ∀ s ∈ S, IsQIsometry Q s)
    (hfit : Fits w (f + (Lemma10W.alloc K S (isoLQ Q) (isoBQ Q) + RhoDataW.alloc K S))) :
    ∃ y, ExecWithin w (mainA K SC TC) x y
        (Lemma10W.time K S (isoLQ Q) (isoBQ Q) + RhoDataW.time K S (isoLQ Q) + 20) ∧
      y.regs om = (Lemma10.lemma10F M P16 O15 O11 O6 OL S).m ∧
      GLListAt w y.mem (y.regs ogl) (Lemma10.lemma10F M P16 O15 O11 O6 OL S).gens
        (y.regs frontier) ∧
      TupleTransporterW.GLPairListAt w y.mem (y.regs ogp)
        (Lemma10.lemma10F M P16 O15 O11 O6 OL S).gens (y.regs frontier) ∧
      PermListAt w y.mem (y.regs operm) (Lemma10.lemma10F M P16 O15 O11 O6 OL S).perms
        (y.regs frontier) ∧
      TupleTransporterW.GLPairListAt w y.mem (y.regs oT) (Lemma10.lemma10F M P16 O15 O11 O6 OL S).T
        (y.regs frontier) ∧
      RhoDataAt M P16 O15 O11 O6 OL w y.mem S (y.regs opT) (y.regs opR) (y.regs opB) (y.regs onB)
        (y.regs frontier) ∧
      f ≤ y.regs frontier ∧
      y.regs frontier ≤ f + (Lemma10W.alloc K S (isoLQ Q) (isoBQ Q) + RhoDataW.alloc K S) ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      Keeps K SC TC x y [frontier, om, ogl, ogp, operm, oT, opT, opR, opB, onB] := by
  have hbQ := PointFilterClosed.le_matBits Q
  have hLS := digitLen_le_isoLQ hw hQ hSQ
  unfold mainA
  wram_exec
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have g₁ : ∀ r : Fin (48 + tbk K SC TC), r.val < 48 → x₁.regs r = x.regs r := by
    intro r hr
    have n₀ : r ≠ lS := Fin.ne_of_val_ne (by show r.val ≠ 48; omega)
    have n₁ : r ≠ lDd := Fin.ne_of_val_ne (by show r.val ≠ 49; omega)
    have n₂ : r ≠ lBeta := Fin.ne_of_val_ne (by show r.val ≠ 50; omega)
    have n₃ : r ≠ lHalf := Fin.ne_of_val_ne (by show r.val ≠ 51; omega)
    have n₄ : r ≠ lFr := Fin.ne_of_val_ne (by show r.val ≠ 52; omega)
    subst hx₁
    wram_simp
  have e₀ : x₁.regs lS = x.regs ps := by subst hx₁; wram_simp
  have e₁ : x₁.regs lDd = d := by subst hx₁; wram_simp [hk]
  have e₂ : x₁.regs lBeta = radix w := by subst hx₁; wram_simp [hbeta]
  have e₃ : x₁.regs lHalf = w / 2 := by subst hx₁; wram_simp [hhalf]
  have e₄ : x₁.regs lFr = f := by subst hx₁; wram_simp [hf]
  obtain ⟨y₁, hy₁, a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈, a₉, a₁₀, a₁₁, a₁₂, -, -, aframe⟩ :=
    Lemma10W.exec_rename K (bank K SC TC (hL K SC TC)) (bank_injective K SC TC (hL K SC TC)) hw
      x₁ (S := S) (L := isoLQ Q) (b := isoBQ Q) e₄ e₁ e₂ e₃
      (show GLListAt w x₁.mem (x₁.regs lS) S f by rw [e₀, em₁]; exact hS)
      (fun g hg i j => IntBoundW.natAbs_entry_le_of_isQIsometry hQ hbQ (hSQ g hg) i j)
      hLS (hfit.of_le (by omega))
  have k₁ : ∀ r : Fin (48 + tbk K SC TC), r.val < 48 → y₁.regs r = x₁.regs r :=
    fun r hr => aframe r fun q => bank_ne K SC TC (hL K SC TC) q r hr
  obtain ⟨F₁, hF₁⟩ : ∃ v, y₁.regs lFr = v := ⟨_, rfl⟩
  have a₂' : GLListAt w y₁.mem (y₁.regs lG) (Lemma10.lemma10F M P16 O15 O11 O6 OL S).gens F₁ := by
    rw [← hF₁]; exact a₂
  have a₃' : TupleTransporterW.GLPairListAt w y₁.mem (y₁.regs lGP)
      (Lemma10.lemma10F M P16 O15 O11 O6 OL S).gens F₁ := by rw [← hF₁]; exact a₃
  have a₄' : PermListAt w y₁.mem (y₁.regs lP) (Lemma10.lemma10F M P16 O15 O11 O6 OL S).perms F₁ := by
    rw [← hF₁]; exact a₄
  have a₅' : TupleTransporterW.GLPairListAt w y₁.mem (y₁.regs lT)
      (Lemma10.lemma10F M P16 O15 O11 O6 OL S).T F₁ := by rw [← hF₁]; exact a₅
  have a₆' : f ≤ F₁ := by rw [← hF₁]; exact a₆
  have a₇' : F₁ ≤ f + Lemma10W.alloc K S (isoLQ Q) (isoBQ Q) := by rw [← hF₁]; exact a₇
  have a₉' : y₁.regs lS = x₁.regs lS := a₉
  refine WP.of_execWithin hy₁ ?_
  obtain ⟨y₂, hy₂, ⟨b₁, b₂, b₃, b₄, b₅⟩, bframe⟩ :=
    ExecWithin.rename_post (bank_injective K SC TC (hL K SC TC))
      (RhoDataW.exec K hw (y₁.comap (bank K SC TC (hL K SC TC))) (S := S) (L := isoLQ Q)
        (F := F₁) (show y₁.regs lFr = F₁ from hF₁) (show y₁.regs lDd = d from a₁₀)
        (show y₁.regs lBeta = radix w from a₁₁) (show y₁.regs lHalf = w / 2 from a₁₂)
        (show GLListAt w y₁.mem (y₁.regs lS) S F₁ by
          rw [a₉', e₀]
          exact (hS.mono_mem fun c hc => by rw [a₈ c (by omega), em₁]).mono a₆')
        (fun g hg i j => hLS g (Subgroup.subset_closure hg) i j)
        (hfit.of_le (by omega)))
  have kr := RhoDataW.keep_regs b₅
  have c₁ : y₂.regs lM = y₁.regs lM := kr Lemma10W.resM (by simp)
  have c₂ : y₂.regs lG = y₁.regs lG := kr Lemma10W.resG (by simp)
  have c₃ : y₂.regs lGP = y₁.regs lGP := kr Lemma10W.resGP (by simp)
  have c₄ : y₂.regs lP = y₁.regs lP := kr Lemma10W.resP (by simp)
  have c₅ : y₂.regs lT = y₁.regs lT := kr Lemma10W.resT (by simp)
  have k₂ : ∀ r : Fin (48 + tbk K SC TC), r.val < 48 → y₂.regs r = y₁.regs r :=
    fun r hr => bframe r fun q => bank_ne K SC TC (hL K SC TC) q r hr
  obtain ⟨F₂, hF₂⟩ : ∃ v, y₂.regs lFr = v := ⟨_, rfl⟩
  have b₂' : F₁ ≤ F₂ := by rw [← hF₂]; exact b₂
  have b₃' : F₂ ≤ F₁ + RhoDataW.alloc K S := by rw [← hF₂]; exact b₃
  have hm₂ : ∀ c < F₁, y₂.mem c = y₁.mem c := b₄
  have b₁' : RhoDataAt M P16 O15 O11 O6 OL w y₂.mem S (y₂.regs lTs) (y₂.regs lR) (y₂.regs lB)
      (y₂.regs lNB) F₂ := by rw [← hF₂]; exact b₁
  have r₁ : y₂.regs lM = (Lemma10.lemma10F M P16 O15 O11 O6 OL S).m := by rw [c₁]; exact a₁
  have r₂ : GLListAt w y₂.mem (y₂.regs lG) (Lemma10.lemma10F M P16 O15 O11 O6 OL S).gens F₂ := by
    rw [c₂]; exact (a₂'.mono_mem hm₂).mono b₂'
  have r₃ : TupleTransporterW.GLPairListAt w y₂.mem (y₂.regs lGP)
      (Lemma10.lemma10F M P16 O15 O11 O6 OL S).gens F₂ := by
    rw [c₃]; exact (a₃'.mono_mem hm₂).mono b₂'
  have r₄ : PermListAt w y₂.mem (y₂.regs lP) (Lemma10.lemma10F M P16 O15 O11 O6 OL S).perms F₂ := by
    rw [c₄]; exact (a₄'.mono_mem hm₂).mono b₂'
  have r₅ : TupleTransporterW.GLPairListAt w y₂.mem (y₂.regs lT)
      (Lemma10.lemma10F M P16 O15 O11 O6 OL S).T F₂ := by
    rw [c₅]; exact (a₅'.mono_mem hm₂).mono b₂'
  refine WP.seq ?_
  refine WP.of_execWithin hy₂ ?_
  obtain ⟨V₁, hV₁⟩ : ∃ v, y₂.regs lM = v := ⟨_, rfl⟩
  obtain ⟨V₂, hV₂⟩ : ∃ v, y₂.regs lG = v := ⟨_, rfl⟩
  obtain ⟨V₃, hV₃⟩ : ∃ v, y₂.regs lGP = v := ⟨_, rfl⟩
  obtain ⟨V₄, hV₄⟩ : ∃ v, y₂.regs lP = v := ⟨_, rfl⟩
  obtain ⟨V₅, hV₅⟩ : ∃ v, y₂.regs lT = v := ⟨_, rfl⟩
  obtain ⟨V₆, hV₆⟩ : ∃ v, y₂.regs lTs = v := ⟨_, rfl⟩
  obtain ⟨V₇, hV₇⟩ : ∃ v, y₂.regs lR = v := ⟨_, rfl⟩
  obtain ⟨V₈, hV₈⟩ : ∃ v, y₂.regs lB = v := ⟨_, rfl⟩
  obtain ⟨V₉, hV₉⟩ : ∃ v, y₂.regs lNB = v := ⟨_, rfl⟩
  rw [hV₁] at r₁
  rw [hV₂] at r₂
  rw [hV₃] at r₃
  rw [hV₄] at r₄
  rw [hV₅] at r₅
  rw [hV₆, hV₇, hV₈, hV₉] at b₁'
  wram_exec [hF₂, hV₁, hV₂, hV₃, hV₄, hV₅, hV₆, hV₇, hV₈, hV₉]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun a ha => ?_, fun i hi hW => ?_⟩
  all_goals try wram_simp
  · exact r₁
  · exact r₂
  · exact r₃
  · exact r₄
  · exact r₅
  · exact b₁'
  · omega
  · omega
  · rw [hm₂ a (by omega), a₈ a ha, em₁]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hW
    obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀⟩ := hW
    simp only [Data.set_regs, Function.update_of_ne h₁, Function.update_of_ne h₂,
      Function.update_of_ne h₃,
      Function.update_of_ne h₄, Function.update_of_ne h₅, Function.update_of_ne h₆,
      Function.update_of_ne h₇, Function.update_of_ne h₈, Function.update_of_ne h₉,
      Function.update_of_ne h₁₀]
    rw [k₂ i hi, k₁ i hi, g₁ i hi]

set_option maxHeartbeats 16000000 in
/-- **The loop call.** -/
theorem mainC_exec (K : Lemma10W.Codes M P16 O15 O11 O6 OL)
    (SC : StepCode M FO P16 O15 O11 O6 OL) (TC : TermCode M) (hKP : KovacsPraeger) {C : ℕ}
    (hC : JordanSectionBound.{0} C) {w : ℕ} (hw : 2 ≤ w) (x : Data (48 + tbk K SC TC))
    {d L F fuel₀ : ℕ} {Q : Matrix (Fin d) (Fin d) ℚ} {S : List (GL (Fin d) ℤ)} {D : HData d}
    {tr : List (GL (Fin d) ℤ)}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hk : x.regs kdim = d)
    (hf : x.regs frontier = F) (hzero : x.regs zero = 0) (hone : x.regs one = 1)
    (htwo : x.regs two = 2) (hfz : x.regs fz = fuel₀) (hfuelfit : Fits w fuel₀)
    (hQ : Q.PosDef) (hS : ∀ g ∈ S, IsQIsometry Q g) (hd : 2 ≤ d)
    (hL : ∀ g ∈ closureList S, ∀ r c, digitLen w (g.1 r c).natAbs ≤ L)
    (hst : StateAt w x.mem (rho0 M P16 O15 O11 O6 OL S) D (x.regs om) (x.regs ogl) (x.regs ogp)
      (x.regs operm) F 0 (x.regs eqsP) F)
    (hρ : RhoDataAt M P16 O15 O11 O6 OL w x.mem S (x.regs opT) (x.regs opR) (x.regs opB)
      (x.regs onB) F)
    (htr : TupleTransporterW.GLPairListAt w x.mem (x.regs oT) tr F)
    (hinv : StateInv Q (D.toHState (rho0 M P16 O15 O11 O6 OL S)))
    (hle : closureList D.gens ≤ closureList S) (htrS : ∀ t ∈ tr, t ∈ closureList S)
    (hfit : Fits w (F + LoopW.loopTime SC TC w Q S L fuel₀ D tr)) :
    ∃ y, ExecWithin w (mainC K SC TC) x y (LoopW.loopTime SC TC w Q S L fuel₀ D tr + 30) ∧
      GLListAt w y.mem (y.regs oH) (loopD M FO (rho0 M P16 O15 O11 O6 OL S) fuel₀ D tr).1
        (y.regs frontier) ∧
      TupleTransporterW.GLPairListAt w y.mem (y.regs optr)
        (loopD M FO (rho0 M P16 O15 O11 O6 OL S) fuel₀ D tr).2.1 (y.regs frontier) ∧
      VecListAt w y.mem (y.regs oS) (loopD M FO (rho0 M P16 O15 O11 O6 OL S) fuel₀ D tr).2.2.get
        (y.regs frontier) ∧
      F ≤ y.regs frontier ∧ y.regs frontier ≤ F + LoopW.loopTime SC TC w Q S L fuel₀ D tr ∧
      (∀ a < F, y.mem a = x.mem a) ∧ Keeps K SC TC x y [frontier, oH, oS, optr] := by
  unfold mainC
  wram_exec
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have g₁ : ∀ r : Fin (48 + tbk K SC TC), r.val < 48 → x₁.regs r = x.regs r := by
    intro r hr
    have n₀ : r ≠ p0 := Fin.ne_of_val_ne (by show r.val ≠ 48; omega)
    have n₁ : r ≠ p1 := Fin.ne_of_val_ne (by show r.val ≠ 49; omega)
    have n₂ : r ≠ p2 := Fin.ne_of_val_ne (by show r.val ≠ 50; omega)
    have n₃ : r ≠ p3 := Fin.ne_of_val_ne (by show r.val ≠ 51; omega)
    have n₄ : r ≠ p4 := Fin.ne_of_val_ne (by show r.val ≠ 52; omega)
    have n₅ : r ≠ p5 := Fin.ne_of_val_ne (by show r.val ≠ 53; omega)
    have n₆ : r ≠ p6 := Fin.ne_of_val_ne (by show r.val ≠ 54; omega)
    have n₇ : r ≠ p7 := Fin.ne_of_val_ne (by show r.val ≠ 55; omega)
    have n₈ : r ≠ p8 := Fin.ne_of_val_ne (by show r.val ≠ 56; omega)
    have n₉ : r ≠ p9 := Fin.ne_of_val_ne (by show r.val ≠ 57; omega)
    have n₁₀ : r ≠ p10 := Fin.ne_of_val_ne (by show r.val ≠ 58; omega)
    have n₁₁ : r ≠ p11 := Fin.ne_of_val_ne (by show r.val ≠ 59; omega)
    have n₁₂ : r ≠ p12 := Fin.ne_of_val_ne (by show r.val ≠ 60; omega)
    have n₁₃ : r ≠ p13 := Fin.ne_of_val_ne (by show r.val ≠ 61; omega)
    have n₁₄ : r ≠ p14 := Fin.ne_of_val_ne (by show r.val ≠ 62; omega)
    have n₁₉ : r ≠ p19 := Fin.ne_of_val_ne (by show r.val ≠ 67; omega)
    have n₂₀ : r ≠ p20 := Fin.ne_of_val_ne (by show r.val ≠ 68; omega)
    have n₂₁ : r ≠ p21 := Fin.ne_of_val_ne (by show r.val ≠ 69; omega)
    have n₂₂ : r ≠ p22 := Fin.ne_of_val_ne (by show r.val ≠ 70; omega)
    have n₂₃ : r ≠ p23 := Fin.ne_of_val_ne (by show r.val ≠ 71; omega)
    have n₂₄ : r ≠ p24 := Fin.ne_of_val_ne (by show r.val ≠ 72; omega)
    subst hx₁
    wram_simp
  have e₀ : x₁.regs p0 = x.regs om := by subst hx₁; wram_simp
  have e₁ : x₁.regs p1 = x.regs ogl := by subst hx₁; wram_simp
  have e₂ : x₁.regs p2 = x.regs ogp := by subst hx₁; wram_simp
  have e₃ : x₁.regs p3 = x.regs operm := by subst hx₁; wram_simp
  have e₄ : x₁.regs p4 = F := by subst hx₁; wram_simp [hf]
  have e₅ : x₁.regs p5 = 0 := by subst hx₁; wram_simp [hzero]
  have e₆ : x₁.regs p6 = x.regs eqsP := by subst hx₁; wram_simp
  have e₇ : x₁.regs p7 = x.regs opT := by subst hx₁; wram_simp
  have e₈ : x₁.regs p8 = x.regs opR := by subst hx₁; wram_simp
  have e₉ : x₁.regs p9 = x.regs opB := by subst hx₁; wram_simp
  have e₁₀ : x₁.regs p10 = x.regs onB := by subst hx₁; wram_simp
  have e₁₁ : x₁.regs p11 = d := by subst hx₁; wram_simp [hk]
  have e₁₂ : x₁.regs p12 = radix w := by subst hx₁; wram_simp [hbeta]
  have e₁₃ : x₁.regs p13 = w / 2 := by subst hx₁; wram_simp [hhalf]
  have e₁₄ : x₁.regs p14 = F := by subst hx₁; wram_simp [hf]
  have e₁₉ : x₁.regs p19 = x.regs oT := by subst hx₁; wram_simp
  have e₂₀ : x₁.regs p20 = fuel₀ := by subst hx₁; wram_simp [hfz]
  have e₂₁ : x₁.regs p21 = 0 := by subst hx₁; wram_simp [hzero]
  have e₂₂ : x₁.regs p22 = 1 := by subst hx₁; wram_simp [hone]
  have e₂₃ : x₁.regs p23 = 0 := by subst hx₁; wram_simp [hzero]
  have e₂₄ : x₁.regs p24 = 2 := by subst hx₁; wram_simp [htwo]
  have hst₁ : StateAt w x₁.mem (rho0 M P16 O15 O11 O6 OL S) D (x₁.regs p0) (x₁.regs p1)
      (x₁.regs p2) (x₁.regs p3) (x₁.regs p4) (x₁.regs p5) (x₁.regs p6) F := by
    rw [e₀, e₁, e₂, e₃, e₄, e₅, e₆, em₁]; exact hst
  have hρ₁ : RhoDataAt M P16 O15 O11 O6 OL w x₁.mem S (x₁.regs p7) (x₁.regs p8) (x₁.regs p9)
      (x₁.regs p10) F := by
    rw [e₇, e₈, e₉, e₁₀, em₁]; exact hρ
  have htr₁ : TupleTransporterW.GLPairListAt w x₁.mem (x₁.regs p19) tr F := by
    rw [e₁₉, em₁]; exact htr
  obtain ⟨y₁, hy₁, hD, hframe⟩ := ExecWithin.rename_post (bank_injective K SC TC (hP K SC TC))
    (LoopW.loop_exec SC TC hKP hC hw (x₁.comap (bank K SC TC (hP K SC TC))) (L := L) (Q := Q)
      (S := S) (D := D) (tr := tr) (fuel₀ := fuel₀) (show x₁.regs p12 = radix w from e₁₂)
      (show x₁.regs p13 = w / 2 from e₁₃) (show x₁.regs p11 = d from e₁₁)
      (show x₁.regs p14 = F from e₁₄) hQ hS hd hL hst₁ hρ₁ htr₁ (show x₁.regs p20 = fuel₀ from e₂₀)
      hfuelfit (show x₁.regs p21 = 0 from e₂₁) (show x₁.regs p22 = 1 from e₂₂)
      (show x₁.regs p23 = 0 from e₂₃) (show x₁.regs p24 = 2 from e₂₄) hinv hle htrS hfit)
  have k₁ : ∀ r : Fin (48 + tbk K SC TC), r.val < 48 → y₁.regs r = x₁.regs r :=
    fun r hr => hframe r fun q => bank_ne K SC TC (hP K SC TC) q r hr
  obtain ⟨F₁, hF₁⟩ : ∃ v, y₁.regs p14 = v := ⟨_, rfl⟩
  obtain ⟨H₁, hH₁⟩ : ∃ v, y₁.regs p16 = v := ⟨_, rfl⟩
  obtain ⟨S₁, hS₁⟩ : ∃ v, y₁.regs p18 = v := ⟨_, rfl⟩
  obtain ⟨T₁, hT₁⟩ : ∃ v, y₁.regs p19 = v := ⟨_, rfl⟩
  have o₁ : GLListAt w y₁.mem H₁ (loopD M FO (rho0 M P16 O15 O11 O6 OL S) fuel₀ D tr).1 F₁ := by
    rw [← hH₁, ← hF₁]; exact hD.outH
  have o₂ : TupleTransporterW.GLPairListAt w y₁.mem T₁
      (loopD M FO (rho0 M P16 O15 O11 O6 OL S) fuel₀ D tr).2.1 F₁ := by
    rw [← hT₁, ← hF₁]; exact hD.outT
  have o₃ : VecListAt w y₁.mem S₁ (loopD M FO (rho0 M P16 O15 O11 O6 OL S) fuel₀ D tr).2.2.get
      F₁ := by
    rw [← hS₁, ← hF₁]; exact hD.outS
  have o₄ : F ≤ F₁ := by rw [← hF₁]; exact hD.lo
  have o₅ : F₁ ≤ F + LoopW.loopTime SC TC w Q S L fuel₀ D tr := by rw [← hF₁]; exact hD.hi
  have o₆ : ∀ a < F, y₁.mem a = x₁.mem a := hD.mem_lt
  refine WP.of_execWithin hy₁ ?_
  wram_exec [hF₁, hH₁, hS₁, hT₁]
  refine ⟨?_, ?_, ?_, ?_, ?_, fun a ha => ?_, fun i hi hW => ?_⟩
  all_goals try wram_simp
  · exact o₁
  · exact o₂
  · exact o₃
  · exact o₄
  · exact o₅
  · rw [o₆ a ha, em₁]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hW
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hW
    simp only [Data.set_regs, Function.update_of_ne h₁, Function.update_of_ne h₂,
      Function.update_of_ne h₃, Function.update_of_ne h₄]
    rw [k₁ i hi, g₁ i hi]

set_option maxHeartbeats 8000000 in
/-- **The output record.** -/
theorem mainD_exec (K : Lemma10W.Codes M P16 O15 O11 O6 OL)
    (SC : StepCode M FO P16 O15 O11 O6 OL) (TC : TermCode M) {w : ℕ}
    (x : Data (48 + tbk K SC TC)) {d F : ℕ}
    {out : List (GL (Fin d) ℤ) × List (GL (Fin d) ℤ) × List (Vec d)}
    (hf : x.regs frontier = F) (hone : x.regs one = 1) (htwo : x.regs two = 2)
    (hthree : x.regs three = 3)
    (hH : GLListAt w x.mem (x.regs oH) out.1 F)
    (hT : TupleTransporterW.GLPairListAt w x.mem (x.regs optr) out.2.1 F)
    (hSv : VecListAt w x.mem (x.regs oS) out.2.2.get F)
    (hfit : Fits w (F + RemoveRadicalW.PairFstListW.alloc out.2.1.length + 3)) :
    ∃ y, ExecWithin w (mainD K SC TC) x y
        (RemoveRadicalW.PairFstListW.time out.2.1.length + 15) ∧
      BSOutAt w y.mem (y.regs res) out (y.regs frontier) ∧ F ≤ y.regs frontier ∧
      y.regs frontier = F + RemoveRadicalW.PairFstListW.alloc out.2.1.length + 3 ∧
      (∀ a < F, y.mem a = x.mem a) ∧ Keeps K SC TC x y [rT, frontier, res, t] := by
  have hal : RemoveRadicalW.PairFstListW.alloc out.2.1.length = 1 + out.2.1.length := rfl
  unfold mainD
  wram_exec
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have g₁ : ∀ r : Fin (48 + tbk K SC TC), r.val < 48 → x₁.regs r = x.regs r := by
    intro r hr
    have n₀ : r ≠ f0 := Fin.ne_of_val_ne (by show r.val ≠ 48; omega)
    have n₁ : r ≠ f1 := Fin.ne_of_val_ne (by show r.val ≠ 49; omega)
    subst hx₁
    wram_simp
  have e₀ : x₁.regs f0 = x.regs optr := by subst hx₁; wram_simp
  have e₁ : x₁.regs f1 = F := by subst hx₁; wram_simp [hf]
  obtain ⟨y₁, hy₁, ⟨c₁, c₂, c₃, c₄, -⟩, hframe⟩ :=
    ExecWithin.rename_post (bank_injective K SC TC (hF K SC TC))
      (RemoveRadicalW.PairFstListW.exec (x₁.comap (bank K SC TC (hF K SC TC))) (f := F)
        (show x₁.regs f1 = F from e₁)
        (show TupleTransporterW.GLPairListAt w x₁.mem (x₁.regs f0) out.2.1 F by
          rw [e₀, em₁]; exact hT)
        (hfit.of_le (by omega)))
  have k₁ : ∀ r : Fin (48 + tbk K SC TC), r.val < 48 → y₁.regs r = x₁.regs r :=
    fun r hr => hframe r fun q => bank_ne K SC TC (hF K SC TC) q r hr
  have c₁' : y₁.regs f2 = F := c₁
  have c₃' : y₁.regs f1 = F + 1 + out.2.1.length := c₃
  have c₂' : GLListAt w y₁.mem F out.2.1 (F + 1 + out.2.1.length) := by
    rw [← c₃']; exact c₂
  have c₄' : ∀ a < F, y₁.mem a = x.mem a := fun a ha => (c₄ a ha).trans (congrFun em₁ a)
  have yH : y₁.regs oH = x.regs oH := by rw [k₁ oH (by simp), g₁ oH (by simp)]
  have yS : y₁.regs oS = x.regs oS := by rw [k₁ oS (by simp), g₁ oS (by simp)]
  have yone : y₁.regs one = 1 := by rw [k₁ one (by simp), g₁ one (by simp), hone]
  have ytwo : y₁.regs two = 2 := by rw [k₁ two (by simp), g₁ two (by simp), htwo]
  have ythree : y₁.regs three = 3 := by rw [k₁ three (by simp), g₁ three (by simp), hthree]
  obtain ⟨VH, hVH⟩ : ∃ v, x.regs oH = v := ⟨_, rfl⟩
  obtain ⟨VS, hVS⟩ : ∃ v, x.regs oS = v := ⟨_, rfl⟩
  rw [hVH] at hH yH
  rw [hVS] at hSv yS
  have hH₀ := hH.1
  have hS₀ := hSv.1
  set G := F + 1 + out.2.1.length with hG
  have fG : Fits w (G + 3) := hfit.of_le (by omega)
  have fG₁ : Fits w (G + 1) := fG.of_le (by omega)
  have fG₂ : Fits w (G + 2) := fG.of_le (by omega)
  refine WP.of_execWithin hy₁ ?_
  wram_exec [c₁', c₃', yH, yS, yone, ytwo, ythree]
  refine ⟨?_, ?_, ?_, fun a ha => ?_, fun i hi hW => ?_⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · wram_simp
      omega
    · wram_simp
      refine (hH.mono_mem fun a ha => ?_).mono (by omega)
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega)]
      exact c₄' a ha
    · wram_simp
      refine (c₂'.mono_mem fun a ha => ?_).mono (by omega)
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega)]
    · wram_simp
      refine Proj.vecListAt_mono (hSv.mono_mem fun a ha => ?_) (by omega)
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega)]
      exact c₄' a ha
  · wram_simp
    omega
  · wram_simp
    omega
  · wram_simp
    exact c₄' a ha
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hW
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hW
    simp only [Data.set_regs, Data.write_regs, Function.update_of_ne h₁, Function.update_of_ne h₂,
      Function.update_of_ne h₃, Function.update_of_ne h₄]
    rw [k₁ i hi, g₁ i hi]

/-! ### The bound -/

/-- **The cost of the part under the guard**: Lemma 10 and the data of `ρ` (instructions and
cells, at the bit lengths of `Q`), the loop at its cost `loopTime` (fuel `m₀ + 1`, from the
first-order initial state and Lemma 10's transversal, digit bound `isoLQ Q`), the conversion of
the transversal and the record, and `17 d` (which bounds the fuel word, `m₀ ≤ 17 d`). -/
def mainTime (K : Lemma10W.Codes M P16 O15 O11 O6 OL) (SC : StepCode M FO P16 O15 O11 O6 OL)
    (TC : TermCode M) (w : ℕ) {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℚ)
    (S : List (GL (Fin d) ℤ)) : ℕ :=
  Lemma10W.time K S (isoLQ Q) (isoBQ Q) + Lemma10W.alloc K S (isoLQ Q) (isoBQ Q) +
    RhoDataW.time K S (isoLQ Q) + RhoDataW.alloc K S +
    LoopW.loopTime SC TC w Q S (isoLQ Q) ((Lemma10.lemma10F M P16 O15 O11 O6 OL S).m + 1)
      (initData M P16 O15 O11 O6 OL S) (Lemma10.lemma10F M P16 O15 O11 O6 OL S).T +
    RemoveRadicalW.PairFstListW.time (balancedSplitF M P16 O15 O11 O6 OL FO Q S).2.1.length +
    RemoveRadicalW.PairFstListW.alloc (balancedSplitF M P16 O15 O11 O6 OL FO Q S).2.1.length +
    17 * d + 200

/-- **The instruction bound of Lemma 16 on the word RAM** (it also bounds the cells used): the
guard, and the main part only on the branch that runs it. -/
def time (K : Lemma10W.Codes M P16 O15 O11 O6 OL) (SC : StepCode M FO P16 O15 O11 O6 OL)
    (TC : TermCode M) (w : ℕ) {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℚ)
    (S : List (GL (Fin d) ℤ)) : ℕ :=
  GuardW.time d (PointFilterW.Heights.matBits Q) (gensBits S) S.length +
    GuardW.alloc d (PointFilterW.Heights.matBits Q) (gensBits S) S.length +
    (if bsGuard Q S then mainTime K SC TC w Q S else 0) + 100

/-- **The first-order initial state satisfies the invariant (21)** (the state `hst₀` of the proof
of `balancedSplitF_spec`): for `Q` positive definite and isometric `S`, assuming [HM16], [GK00],
[Rob24]. -/
theorem stateInv_init (hHM : HalasiMaroti) (hGK : GuralnickKantor.{0}) (hRob : RobinsonBound)
    {d : ℕ} (hd : 1 ≤ d) {Q : Matrix (Fin d) (Fin d) ℚ} (hQ : Q.PosDef) {S : List (GL (Fin d) ℤ)}
    (hSQ : ∀ s ∈ S, IsQIsometry Q s) :
    StateInv Q ((initData M P16 O15 O11 O6 OL S).toHState (rho0 M P16 O15 O11 O6 OL S)) := by
  have hL := Lemma10.lemma10F_spec hHM hGK hRob M P16 O15 O11 O6 OL hQ hSQ
  exact
    { iso := fun g hg => closure_le_aut hSQ (hL.gens_mem g hg)
      mul := hL.map_mul
      inv := fun g _ v hv => by
        show _ ∈ eqsSub ([] : List (Vec d))
        rw [eqsSub_nil]
        exact Submodule.mem_top
      lt := by
        show 2 * d < 3 * Module.finrank ℚ ↥(eqsSub ([] : List (Vec d)))
        rw [eqsSub_nil, finrank_top, Module.finrank_fin_fun]
        omega
      field := isField_kerAlgT_init hL hd }

/-! ### The main theorem -/

set_option maxHeartbeats 64000000 in
/-- **Lemma 16 on the word RAM** (the guarded balanced split, relative to the step and terminal
contracts). For the Gram matrix `Q` at `pq` (`MatAt`) and generators `S` at `ps` (`GLListAt`),
below the frontier `f`, `radix w` in `beta`, `w / 2` in `half`, `w ≥ 2`, and `f + time …` fitting a
word, the program writes `if bsGuard Q S then balancedSplitF M P16 O15 O11 O6 OL FO Q S else
([], [], [])` as the record `BSOutAt` at `res`, within `time K SC TC w Q S` instructions (which
also bound the cells used); memory below `f`, `pq`, `ps`, `beta` and `half` are unchanged.
Assumes [KP89], a Jordan constant `C`, [HM16], [GK00] and [Rob24] (the validity of the states). -/
theorem exec (K : Lemma10W.Codes M P16 O15 O11 O6 OL) (SC : StepCode M FO P16 O15 O11 O6 OL)
    (TC : TermCode M) (hKP : KovacsPraeger) {C : ℕ} (hC : JordanSectionBound.{0} C)
    (hHM : HalasiMaroti) (hGK : GuralnickKantor.{0}) (hRob : RobinsonBound) {w : ℕ}
    (x : Data (48 + tbk K SC TC)) {k f : ℕ} {Q : Matrix (Fin k) (Fin k) ℚ}
    {S : List (GL (Fin k) ℤ)} (hw : 2 ≤ w) (hbeta : x.regs beta = radix w)
    (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hQ : MatAt w x.mem (x.regs pq) Q f) (hS : GLListAt w x.mem (x.regs ps) S f)
    (hfit : Fits w (f + time K SC TC w Q S)) :
    CitedRun w (program K SC TC) x frontier [pq, ps, beta, half] f (time K SC TC w Q S) fun y =>
      BSOutAt w y.mem (y.regs res)
        (if bsGuard Q S then balancedSplitF M P16 O15 O11 O6 OL FO Q S else ([], [], []))
        (y.regs frontier) := by
  have hk : x.mem (x.regs pq) = k := hQ.2.1
  have htime : time K SC TC w Q S =
      GuardW.time k (PointFilterW.Heights.matBits Q) (gensBits S) S.length +
        GuardW.alloc k (PointFilterW.Heights.matBits Q) (gensBits S) S.length +
        (if bsGuard Q S then mainTime K SC TC w Q S else 0) + 100 := rfl
  have f₃ : Fits w 3 := hfit.of_le (by omega)
  have f₂ : Fits w 2 := hfit.of_le (by omega)
  have f₁ : Fits w 1 := hfit.of_le (by omega)
  have f₀ : Fits w 0 := hfit.of_le (by omega)
  unfold CitedRun program
  wram_exec [hk]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have g₁ : ∀ r : Fin (48 + tbk K SC TC), r.val < 48 → r ≠ one → r ≠ zero → r ≠ two →
      r ≠ three → r ≠ kdim → x₁.regs r = x.regs r := by
    intro r hr c₁ c₂ c₃ c₄ c₅
    have n₀ : r ≠ gq := Fin.ne_of_val_ne (by show r.val ≠ 195; omega)
    have n₁ : r ≠ gs := Fin.ne_of_val_ne (by show r.val ≠ 196; omega)
    have n₂ : r ≠ gBeta := Fin.ne_of_val_ne (by show r.val ≠ 197; omega)
    have n₃ : r ≠ gHalf := Fin.ne_of_val_ne (by show r.val ≠ 198; omega)
    have n₄ : r ≠ gFr := Fin.ne_of_val_ne (by show r.val ≠ 199; omega)
    subst hx₁
    wram_simp
  have x₁one : x₁.regs one = 1 := by subst hx₁; wram_simp
  have x₁zero : x₁.regs zero = 0 := by subst hx₁; wram_simp
  have x₁two : x₁.regs two = 2 := by subst hx₁; wram_simp
  have x₁three : x₁.regs three = 3 := by subst hx₁; wram_simp
  have x₁k : x₁.regs kdim = k := by subst hx₁; wram_simp [hk]
  have x₁beta : x₁.regs beta = radix w := by rw [g₁ beta (by simp) (by simp) (by simp) (by simp)
    (by simp) (by simp), hbeta]
  have x₁half : x₁.regs half = w / 2 := by rw [g₁ half (by simp) (by simp) (by simp) (by simp)
    (by simp) (by simp), hhalf]
  have x₁ps : x₁.regs ps = x.regs ps := g₁ ps (by simp) (by simp) (by simp) (by simp) (by simp)
    (by simp)
  have x₁pq : x₁.regs pq = x.regs pq := g₁ pq (by simp) (by simp) (by simp) (by simp) (by simp)
    (by simp)
  obtain ⟨y₁, hy₁, hflag, hlo₁, hhi₁, hm₁, -, -, -, -, hframe₁⟩ :=
    GuardW.exec_rename (bank K SC TC (hG K SC TC)) (bank_injective K SC TC (hG K SC TC)) hw x₁
      (k := k) (Q := Q) (S := S) (f := f)
      (show x₁.regs gBeta = radix w by subst hx₁; wram_simp [hbeta])
      (show x₁.regs gHalf = w / 2 by subst hx₁; wram_simp [hhalf])
      (show x₁.regs gFr = f by subst hx₁; wram_simp [hf])
      (show MatAt w x₁.mem (x₁.regs gq) Q f by
        rw [show x₁.regs gq = x.regs pq by subst hx₁; wram_simp, em₁]; exact hQ)
      (show GLListAt w x₁.mem (x₁.regs gs) S f by
        rw [show x₁.regs gs = x.regs ps by subst hx₁; wram_simp, em₁]; exact hS)
      (hfit.of_le (by omega))
  have k₁ : ∀ r : Fin (48 + tbk K SC TC), r.val < 48 → y₁.regs r = x₁.regs r :=
    fun r hr => hframe₁ r fun q => bank_ne K SC TC (hG K SC TC) q r hr
  obtain ⟨F₁, hF₁⟩ : ∃ v, y₁.regs gFr = v := ⟨_, rfl⟩
  have hlo₁' : f ≤ F₁ := by rw [← hF₁]; exact hlo₁
  have hhi₁' : F₁ ≤ f + GuardW.alloc k (PointFilterW.Heights.matBits Q) (gensBits S) S.length := by
    rw [← hF₁]; exact hhi₁
  have hm₁' : ∀ c < f, y₁.mem c = x.mem c := fun c hc => (hm₁ c hc).trans (congrFun em₁ c)
  have y₁one : y₁.regs one = 1 := by rw [k₁ one (by simp), x₁one]
  have y₁zero : y₁.regs zero = 0 := by rw [k₁ zero (by simp), x₁zero]
  have y₁two : y₁.regs two = 2 := by rw [k₁ two (by simp), x₁two]
  have y₁three : y₁.regs three = 3 := by rw [k₁ three (by simp), x₁three]
  have y₁k : y₁.regs kdim = k := by rw [k₁ kdim (by simp), x₁k]
  have y₁beta : y₁.regs beta = radix w := by rw [k₁ beta (by simp), x₁beta]
  have y₁half : y₁.regs half = w / 2 := by rw [k₁ half (by simp), x₁half]
  have y₁ps : y₁.regs ps = x.regs ps := by rw [k₁ ps (by simp), x₁ps]
  have y₁pq : y₁.regs pq = x.regs pq := by rw [k₁ pq (by simp), x₁pq]
  refine WP.of_execWithin hy₁ ?_
  by_cases hg : bsGuard Q S
  · -- the guard holds: the main part
    have hflag' : y₁.regs gFlag = 1 := by
      have h := hflag
      rw [ite_eq_left hg] at h
      exact h
    have hQd : Q.PosDef := posDef_of_bsGuard hg
    have hSQ : ∀ s ∈ S, IsQIsometry Q s := isQIsometry_of_bsGuard hg
    have hd : 2 ≤ k := hg.1
    have hL10 := Lemma10.lemma10F_spec hHM hGK hRob M P16 O15 O11 O6 OL hQd hSQ
    have hite : (if bsGuard Q S then mainTime K SC TC w Q S else 0) =
        mainTime K SC TC w Q S := ite_eq_left hg
    have hmt : mainTime K SC TC w Q S =
        Lemma10W.time K S (isoLQ Q) (isoBQ Q) + Lemma10W.alloc K S (isoLQ Q) (isoBQ Q) +
        RhoDataW.time K S (isoLQ Q) + RhoDataW.alloc K S +
        LoopW.loopTime SC TC w Q S (isoLQ Q) ((Lemma10.lemma10F M P16 O15 O11 O6 OL S).m + 1)
          (initData M P16 O15 O11 O6 OL S) (Lemma10.lemma10F M P16 O15 O11 O6 OL S).T +
        RemoveRadicalW.PairFstListW.time
          (balancedSplitF M P16 O15 O11 O6 OL FO Q S).2.1.length +
        RemoveRadicalW.PairFstListW.alloc
          (balancedSplitF M P16 O15 O11 O6 OL FO Q S).2.1.length + 17 * k + 200 := rfl
    have hm₀ : (Lemma10.lemma10F M P16 O15 O11 O6 OL S).m ≤ 17 * k := hL10.m_le
    rw [htime, hite, hmt] at hfit
    refine WP.seq (WP.copy hflag' ?_)
    refine WP.seq (WP.copy (show (y₁.set flag 1).regs gFr = F₁ by wram_simp [hF₁]) ?_)
    refine WP.branch_eq (a := 1) (b := 1) (by wram_simp) (by wram_simp [y₁one]) (fun _ => ?_)
      (fun h => absurd rfl h)
    refine WP.name fun z₀ hz₀ => ?_
    have z₀mem : z₀.mem = y₁.mem := by subst hz₀; rfl
    have z₀f : z₀.regs frontier = F₁ := by subst hz₀; wram_simp
    have z₀o : ∀ r : Fin (48 + tbk K SC TC), r.val < 48 → r ≠ flag → r ≠ frontier →
        z₀.regs r = y₁.regs r := by
      intro r hr c₁ c₂; subst hz₀; wram_simp
    obtain ⟨z₁, hz₁, a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈, a₉, a₁₀⟩ :=
      mainA_exec K SC TC hw z₀ (d := k) (Q := Q) (S := S) (f := F₁)
        (by rw [z₀o beta (by simp) (by simp) (by simp), y₁beta])
        (by rw [z₀o half (by simp) (by simp) (by simp), y₁half]) z₀f
        (by rw [z₀o kdim (by simp) (by simp) (by simp), y₁k])
        (by
          rw [z₀o ps (by simp) (by simp) (by simp), y₁ps, z₀mem]
          exact (hS.mono_mem hm₁').mono hlo₁')
        hQd hSQ (hfit.of_le (by omega))
    obtain ⟨F₂, hF₂⟩ : ∃ v, z₁.regs frontier = v := ⟨_, rfl⟩
    rw [hF₂] at a₂ a₃ a₄ a₅ a₆ a₇ a₈
    refine WP.seq ?_
    refine WP.of_execWithin hz₁ ?_
    have z₁one : z₁.regs one = 1 := by
      rw [a₁₀ one (by simp) (by simp), z₀o one (by simp) (by simp) (by simp), y₁one]
    have z₁zero : z₁.regs zero = 0 := by
      rw [a₁₀ zero (by simp) (by simp), z₀o zero (by simp) (by simp) (by simp), y₁zero]
    have z₁two : z₁.regs two = 2 := by
      rw [a₁₀ two (by simp) (by simp), z₀o two (by simp) (by simp) (by simp), y₁two]
    have z₁k : z₁.regs kdim = k := by
      rw [a₁₀ kdim (by simp) (by simp), z₀o kdim (by simp) (by simp) (by simp), y₁k]
    have hfm : Fits w ((Lemma10.lemma10F M P16 O15 O11 O6 OL S).m + 1) :=
      hfit.of_le (by omega)
    obtain ⟨z₂, hz₂, b₁, b₂, b₃, b₄, b₅, b₆⟩ :=
      mainB_exec K SC TC z₁ (d := k) (f := F₂) hF₂ z₁zero z₁one z₁two z₁k a₁
        (hfit.of_le (by omega)) hfm
    refine WP.seq ?_
    refine WP.of_execWithin hz₂ ?_
    -- the initial state in memory
    have km : ∀ r ∈ [om, ogl, ogp, operm, oT, opT, opR, opB, onB, beta, half, kdim, zero, one, two,
        three, ps, pq], z₂.regs r = z₁.regs r := by
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl <;> exact b₆ _ (by simp) (by simp)
    have mono₂ : ∀ a < F₂, z₂.mem a = z₁.mem a := b₅
    have hst : StateAt w z₂.mem (rho0 M P16 O15 O11 O6 OL S) (initData M P16 O15 O11 O6 OL S)
        (z₂.regs om) (z₂.regs ogl) (z₂.regs ogp) (z₂.regs operm) (F₂ + 2) 0 (z₂.regs eqsP)
        (F₂ + 2) := by
      rw [km om (by simp), km ogl (by simp), km ogp (by simp), km operm (by simp), b₁]
      refine ⟨a₁, (a₂.mono_mem mono₂).mono (by omega), (a₃.mono_mem mono₂).mono (by omega),
        (a₄.mono_mem mono₂).mono (by omega),
        ⟨by simp [initData, chainWords], fun a ha => absurd ha (by simp [initData, chainWords])⟩,
        rfl, b₂⟩
    have hρ : RhoDataAt M P16 O15 O11 O6 OL w z₂.mem S (z₂.regs opT) (z₂.regs opR)
        (z₂.regs opB) (z₂.regs onB) (F₂ + 2) := by
      rw [km opT (by simp), km opR (by simp), km opB (by simp), km onB (by simp)]
      exact (a₆.mono_mem mono₂).mono (by omega)
    have htrA : TupleTransporterW.GLPairListAt w z₂.mem (z₂.regs oT)
        (Lemma10.lemma10F M P16 O15 O11 O6 OL S).T (F₂ + 2) := by
      rw [km oT (by simp)]
      exact (a₅.mono_mem mono₂).mono (by omega)
    have hle : closureList (initData M P16 O15 O11 O6 OL S).gens ≤ closureList S :=
      (Subgroup.closure_le _).2 fun g hg => hL10.gens_mem g hg
    obtain ⟨z₃, hz₃, c₁, c₂, c₃, c₄, c₅, c₆, c₇⟩ :=
      mainC_exec K SC TC hKP hC hw z₂ (L := isoLQ Q) (Q := Q) (S := S)
        (D := initData M P16 O15 O11 O6 OL S) (tr := (Lemma10.lemma10F M P16 O15 O11 O6 OL S).T)
        (by rw [km beta (by simp), a₁₀ beta (by simp) (by simp),
          z₀o beta (by simp) (by simp) (by simp), y₁beta])
        (by rw [km half (by simp), a₁₀ half (by simp) (by simp),
          z₀o half (by simp) (by simp) (by simp), y₁half])
        (by rw [km kdim (by simp), z₁k]) b₃ (by rw [km zero (by simp), z₁zero])
        (by rw [km one (by simp), z₁one]) (by rw [km two (by simp), z₁two]) b₄ hfm hQd hSQ hd
        (digitLen_le_isoLQ hw hQd hSQ) hst
        hρ htrA (stateInv_init hHM hGK hRob (by omega) hQd hSQ) hle hL10.T_mem
        (hfit.of_le (by omega))
    refine WP.seq ?_
    refine WP.of_execWithin hz₃ ?_
    rw [← balancedSplitF_eq_loopD] at c₁ c₂ c₃
    obtain ⟨F₃, hF₃⟩ : ∃ v, z₃.regs frontier = v := ⟨_, rfl⟩
    rw [hF₃] at c₁ c₂ c₃ c₄ c₅
    have z₃one : z₃.regs one = 1 := by rw [c₇ one (by simp) (by simp), km one (by simp), z₁one]
    have z₃two : z₃.regs two = 2 := by rw [c₇ two (by simp) (by simp), km two (by simp), z₁two]
    have z₃three : z₃.regs three = 3 := by
      rw [c₇ three (by simp) (by simp), km three (by simp), a₁₀ three (by simp) (by simp),
        z₀o three (by simp) (by simp) (by simp), y₁three]
    obtain ⟨z₄, hz₄, d₁, d₂, d₃, d₄, d₅⟩ :=
      mainD_exec K SC TC z₃ (F := F₃) (out := balancedSplitF M P16 O15 O11 O6 OL FO Q S) hF₃
        z₃one z₃two z₃three c₁ c₂ c₃ (hfit.of_le (by
          have := RemoveRadicalW.PairFstListW.alloc
            (balancedSplitF M P16 O15 O11 O6 OL FO Q S).2.1.length
          omega))
    refine WP.of_execWithin hz₄ ?_
    rw [ite_eq_left hg]
    refine ⟨by rw [htime, hite, hmt]; omega, d₁, by omega, by rw [htime, hite, hmt]; omega,
      fun a ha => ?_, fun i hi => ?_⟩
    · rw [d₄ a (by omega), c₆ a (by omega), mono₂ a (by omega), a₉ a (by omega), z₀mem,
        hm₁' a ha]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl
      · rw [d₅ pq (by simp) (by simp), c₇ pq (by simp) (by simp), km pq (by simp),
          a₁₀ pq (by simp) (by simp), z₀o pq (by simp) (by simp) (by simp), y₁pq]
      · rw [d₅ ps (by simp) (by simp), c₇ ps (by simp) (by simp), km ps (by simp),
          a₁₀ ps (by simp) (by simp), z₀o ps (by simp) (by simp) (by simp), y₁ps]
      · rw [d₅ beta (by simp) (by simp), c₇ beta (by simp) (by simp), km beta (by simp),
          a₁₀ beta (by simp) (by simp), z₀o beta (by simp) (by simp) (by simp), y₁beta, hbeta]
      · rw [d₅ half (by simp) (by simp), c₇ half (by simp) (by simp), km half (by simp),
          a₁₀ half (by simp) (by simp), z₀o half (by simp) (by simp) (by simp), y₁half, hhalf]
  · -- the guard fails: the empty output
    have hflag' : y₁.regs gFlag = 0 := by
      have h := hflag
      rw [ite_eq_right hg] at h
      exact h
    have hite : (if bsGuard Q S then mainTime K SC TC w Q S else 0) = 0 := ite_eq_right hg
    rw [htime, hite] at hfit
    refine WP.seq (WP.copy hflag' ?_)
    refine WP.seq (WP.copy (show (y₁.set flag 0).regs gFr = F₁ by wram_simp [hF₁]) ?_)
    refine WP.branch_eq (a := 0) (b := 1) (by wram_simp) (by wram_simp [y₁one])
      (fun h => absurd h (by omega)) (fun _ => ?_)
    refine WP.name fun z₀ hz₀ => ?_
    have z₀mem : z₀.mem = y₁.mem := by subst hz₀; rfl
    have z₀o : ∀ r : Fin (48 + tbk K SC TC), r.val < 48 → r ≠ flag → r ≠ frontier →
        z₀.regs r = y₁.regs r := by
      intro r hr c₁ c₂; subst hz₀; wram_simp
    obtain ⟨z₁, hz₁, e₁, e₂, e₃, e₄⟩ :=
      emptyOut_exec K SC TC z₀ (d := k) (f := F₁) (by subst hz₀; wram_simp)
        (by rw [z₀o zero (by simp) (by simp) (by simp), y₁zero])
        (by rw [z₀o one (by simp) (by simp) (by simp), y₁one])
        (by rw [z₀o two (by simp) (by simp) (by simp), y₁two])
        (by rw [z₀o three (by simp) (by simp) (by simp), y₁three])
        (by rw [z₀o kdim (by simp) (by simp) (by simp), y₁k]) (hfit.of_le (by omega))
    refine WP.of_execWithin hz₁ ?_
    rw [ite_eq_right hg]
    refine ⟨by rw [htime, hite]; omega, e₁, by omega, by rw [htime, hite]; omega,
      fun a ha => ?_, fun i hi => ?_⟩
    · rw [e₃ a (by omega), z₀mem, hm₁' a ha]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl
      · rw [e₄ pq (by simp) (by simp), z₀o pq (by simp) (by simp) (by simp), y₁pq]
      · rw [e₄ ps (by simp) (by simp), z₀o ps (by simp) (by simp) (by simp), y₁ps]
      · rw [e₄ beta (by simp) (by simp), z₀o beta (by simp) (by simp) (by simp), y₁beta, hbeta]
      · rw [e₄ half (by simp) (by simp), z₀o half (by simp) (by simp) (by simp), y₁half, hhalf]

/-! ### The contract of Lemma 16 -/

/-- **Lemma 16 on the word RAM** (`BalancedSplitCode`) for the guarded balanced split
`guardedBS (balancedSplitOf …)`, relative to a step code `SC` and a terminal code `TC`, from the
codes `K` of Lemma 10: the program `program K SC TC`, total (every input), within
`time K SC TC w Q S` instructions. Assumes [KP89], a Jordan constant `C`, [HM16], [GK00],
[Rob24]; the Jordan constant does not enter the program. -/
def balancedSplitCodeOf (K : Lemma10W.Codes M P16 O15 O11 O6 OL)
    (SC : StepCode M FO P16 O15 O11 O6 OL) (TC : TermCode M) (hKP : KovacsPraeger) (C : ℕ)
    (hC : JordanSectionBound.{0} C) (hHM : HalasiMaroti) (hGK : GuralnickKantor.{0})
    (hRob : RobinsonBound) :
    BalancedSplitCode (guardedBS (balancedSplitOf hKP C hC hHM hGK hRob M P16 O15 O11 O6 OL FO))
    where
  r := 48 + tbk K SC TC
  code := program K SC TC
  pq := pq
  ps := ps
  beta := beta
  half := half
  frontier := frontier
  res := res
  roles_nodup := by simp
  time := fun w {_} Q S => time K SC TC w Q S
  exec := fun {_} x {_ _ _ _} hw hbeta hhalf hf hQ hS hfit =>
    exec K SC TC hKP hC hHM hGK hRob x hw hbeta hhalf hf hQ hS hfit

/-- **The program of Lemma 16 does not depend on the instance** (nor on the Jordan constant): it
is `program K SC TC` (`rfl`). -/
theorem balancedSplitCodeOf_code (K : Lemma10W.Codes M P16 O15 O11 O6 OL)
    (SC : StepCode M FO P16 O15 O11 O6 OL) (TC : TermCode M) (hKP : KovacsPraeger) (C : ℕ)
    (hC : JordanSectionBound.{0} C) (hHM : HalasiMaroti) (hGK : GuralnickKantor.{0})
    (hRob : RobinsonBound) :
    (balancedSplitCodeOf K SC TC hKP C hC hHM hGK hRob).code = program K SC TC :=
  rfl

/-- The time of the contract (`rfl`). -/
theorem balancedSplitCodeOf_time (K : Lemma10W.Codes M P16 O15 O11 O6 OL)
    (SC : StepCode M FO P16 O15 O11 O6 OL) (TC : TermCode M) (hKP : KovacsPraeger) (C : ℕ)
    (hC : JordanSectionBound.{0} C) (hHM : HalasiMaroti) (hGK : GuralnickKantor.{0})
    (hRob : RobinsonBound) (w : ℕ) {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℚ)
    (S : List (GL (Fin d) ℤ)) :
    (balancedSplitCodeOf K SC TC hKP C hC hHM hGK hRob).time w Q S = time K SC TC w Q S :=
  rfl

end Lemma16CodeW

end SingleExponentialLIP.WordRAM.Lemma16W
