import SingleExponentialLIP.Cost.Lemma16Time
import SingleExponentialLIP.WordRAM.CostMono4.Lemma16
import SingleExponentialLIP.Cost.PointFilterClosedTailLemma10

/-!
# Lemma 16 on the word RAM: the instruction bound at uniform arguments

The instruction bound `Lemma16CodeW.time K SC TC w Q S` of the word-RAM code of Lemma 16 of
*Lattice Isomorphism in Single-Exponential Time via the Geometry of Shortest Vectors* (*A balanced
subspace with a small orbit*, Section 5.1; `WordRAM/Linear/Lemma16WCode.lean`) charges the guard,
and under the guard Lemma 10 with the data of its action `ρ`, the loop at `LoopW.loopTime`, the
conversion of the transversal and the fuel word. With the terminal code `termCode MC`
(`WordRAM/Linear/Lemma16WTerm2.lean`) and the halving-step code `SC` bounded by `BS` at the states
that occur (`StepTimeLe`, `Cost/Lemma16Time.lean`), this file bounds it by functions of the
dimension `d`, the number `|S|` of generators, the bits `matBits Q` of the Gram matrix and the bits
`gensBits S` of the generators only, plus `(17 d + 2) BS`. No numbered statement of the paper is
proved here.

## The bound

* The guard: `GuardW.time + GuardW.alloc` at `(d, matBits Q, gensBits S, |S|)`.
* Lemma 10 and the data of `ρ`: at most twice the repaired contract bound `ctimeBits K Q S`
  (the data of `ρ` are stages 2–4 of Lemma 10), at most twice `l10TimeB + l10AllocB`
  (`PointFilterClosed.ctimeBits_le`).
* The loop: at most `m₀ + 2 ≤ 17 d + 2` iterations, each at most
  `BS + prodB C d bq + termB MC C d bq` (`loopTime_le`): the product of the transversals `prodB`
  (both of at most `2^{cOf C · d}` elements, `LoopFacts.length_tr_le`, `length_stepTr_le`) and
  the terminal cost `termB` (equations of at most `2 d (17 d + 1)` rows of
  `2 bsR1 d (isoBits d bq)` bits, a kernel basis of at most `d` vectors of `2 bsS1 …` bits, at
  most `3^d · 3^d` generators, an orbit of at most `2 d²` points).
* The conversion of the final transversal (at most `2^{cOf C · d}` elements, `balancedSplitF_spec`),
  and `17 d + 300`.

## Main results

* `rowB`, `prodB`, **`termB`**, **`bsBound K MC C d s bq gb`** (the uniform bound).
* `termCost_le`, `stepCost_le`, **`loopTime_le`** (`≤ (n + 1) (BS + prodB + termB)` at a state that
  occurs with fuel `n`), `mainTime_le`.
* **`time_le_bsBound`**: `Lemma16CodeW.time K SC (termCode MC) w Q S ≤
  bsBound K MC C d |S| (matBits Q) (gensBits S) + (17 d + 2) BS` for every `Q`, `S` with
  `bsGuard Q S → StepTimeLe SC w Q S BS`; `time_of_not_guard` (only the guard when it fails).
-/

namespace SingleExponentialLIP.WordRAM.Lemma16Time

open Algorithm Algorithm.BalancedSplitF Algorithm.PairStabilizer Lemma16W PointFilterW.Heights

variable {M : MembershipOracle} {FO : FactorOracle} {P16 : QuotientSolvableRadicalOracle}
  {O15 : QuotientSocleOracle} {O11 : QuotientChiefSeriesOracle} {O6 : QuotientCentralizerOracle}
  {OL : SimpleQuotientRepOracle} {d : ℕ}

/-! ### The uniform bounds -/

/-- The height bound of the equations of `T` at the states that occur, for Gram entries of at most
`bq` bits: `bsR1 d (isoBits d bq)` (`Cost/BSBounds2.lean`). -/
abbrev rowB (d bq : ℕ) : ℕ := BSBounds.bsR1 d (IntBoundW.isoBits d bq)

/-- **The product of the transversals in one halving iteration**, at uniform arguments:
`ProdTransW` (instructions and cells) at two transversals of at most `2^{cOf C · d}` elements and
the digit bound `isoL d bq`, plus the `60` of `LoopW.stepCost`. -/
def prodB (C d bq : ℕ) : ℕ :=
  RemoveRadicalW.ProdTransW.time (2 ^ (cOf C * d)) (2 ^ (cOf C * d)) d
      (VecTransporterW.isoL d bq) +
    RemoveRadicalW.ProdTransW.alloc (2 ^ (cOf C * d)) (2 ^ (cOf C * d)) d
      (VecTransporterW.isoL d bq) + 60

/-- **The terminal iteration**, at uniform arguments (`TermW.time` plus the `30` of
`LoopW.termCost`): the kernel basis of at most `2 d (17 d + 1)` equations of at most
`2 rowB d bq` bits, the orbit search on a basis of at most `d` vectors of at most
`2 bsS1 d (rowB d bq)` bits with at most `3^d · 3^d` generators and an orbit of at most `2 d²`
points, the inverses of a transversal of at most `2 d²` elements, its product with a transversal of
at most `2^{cOf C · d}` elements, and the first `⌈d/3⌉` basis vectors. -/
def termB (MC : MembershipCode M) (C d bq : ℕ) : ℕ :=
  (HalvingToolsW.EqsBasisW.time (2 * d * (17 * d + 1)) d (2 * rowB d bq) +
      HalvingToolsW.EqsBasisW.alloc (2 * d * (17 * d + 1)) d (2 * rowB d bq)) +
    (HalvingToolsW.StabVecEqW.time MC d (termBeta d bq (2 * BSBounds.bsS1 d (rowB d bq)))
        (VecTransporterW.isoL d bq) (3 ^ d * 3 ^ d) d (2 * d ^ 2) +
      HalvingToolsW.StabVecEqW.alloc MC d (termBeta d bq (2 * BSBounds.bsS1 d (rowB d bq)))
        (VecTransporterW.isoL d bq) (3 ^ d * 3 ^ d) d (2 * d ^ 2)) +
    (RadicalRemovalW.GLPairsOfW.time (2 * d ^ 2) d (IntBoundW.isoBits d bq) +
      RadicalRemovalW.GLPairsOfW.alloc (2 * d ^ 2) d (IntBoundW.isoBits d bq)) +
    (RemoveRadicalW.ProdTransW.time (2 ^ (cOf C * d)) (2 * d ^ 2) d (VecTransporterW.isoL d bq) +
      RemoveRadicalW.ProdTransW.alloc (2 ^ (cOf C * d)) (2 * d ^ 2) d
        (VecTransporterW.isoL d bq)) +
    TermW.kCost d + 130

/-- **The uniform bound of Lemma 16 on the word RAM besides the step code**, for dimension `d`,
`s` generators, Gram entries of at most `bq` bits and generator entries of at most `gb` bits: the
guard, twice Lemma 10's uniform bound (Lemma 10 and the data of `ρ`), `17 d + 2` iterations of the
product of the transversals and of the terminal case, the conversion of a transversal of at most
`2^{cOf C · d}` elements, and `17 d + 300`. -/
def bsBound (K : Lemma10W.Codes M P16 O15 O11 O6 OL) (MC : MembershipCode M)
    (C d s bq gb : ℕ) : ℕ :=
  (GuardW.time d bq gb s + GuardW.alloc d bq gb s) +
    2 * (PointFilterClosed.l10TimeB K d s bq + PointFilterClosed.l10AllocB K d s bq) +
    (17 * d + 2) * (prodB C d bq + termB MC C d bq) +
    (RemoveRadicalW.PairFstListW.time (2 ^ (cOf C * d)) +
      RemoveRadicalW.PairFstListW.alloc (2 ^ (cOf C * d))) + 17 * d + 300

/-! ### One iteration -/

/-- **A terminal iteration** at a state that occurs (at most one symbol) costs at most
`termB MC C d (matBits Q)`. -/
theorem termCost_le (MC : MembershipCode M) {C : ℕ} {Q : Matrix (Fin d) (Fin d) ℚ}
    (hQ : Q.PosDef) (hd : 2 ≤ d) {S : List (GL (Fin d) ℤ)} {n : ℕ} {D : HData d}
    {tr : List (GL (Fin d) ℤ)} (hf : LoopFacts M P16 O15 O11 O6 OL C Q S n D tr)
    (hm : (symChain (rho0 M P16 O15 O11 O6 OL S) D.bits).1 ≤ 1) (w : ℕ) :
    LoopW.termCost (termCode MC) w Q S D tr ≤ termB MC C d (matBits Q) := by
  have hr : (TermW.rr M D).2.length ≤ 2 * d ^ 2 := length_stabF_terminal_le hQ hd hf.st.inv hm
  have ho : TermW.orbLen D ≤ 2 * d ^ 2 := by rw [orbLen_eq M D]; exact hr
  have he1 : D.eqs.length ≤ 2 * d * (17 * d + 1) :=
    hf.st.eqs_le.trans
      (Nat.mul_le_mul_left _ (by have := hf.st.bits_le; have := hf.st.m₀_le; omega))
  have he2 : vecsBits D.eqs ≤ 2 * rowB d (matBits Q) := vecsBits_le_of_rowsLe hf.st.rows
  have hβ : TermW.tBeta Q D ≤ termBeta d (matBits Q) (2 * BSBounds.bsS1 d (rowB d (matBits Q))) :=
    Lemma16W.termBeta_mono le_rfl le_rfl (vecsBits_eqsBasis_le hf.st.rows)
  have hT : (eqsBasis D.eqs).length ≤ d := length_eqsBasis_le D.eqs
  have hg : D.gens.length ≤ 3 ^ d * 3 ^ d := hf.st.gens_le
  have htr : tr.length ≤ 2 ^ (cOf C * d) := hf.length_tr_le (by omega)
  have a1 := HalvingToolsW.EqsBasisW.time_mono he1 (le_refl d) he2
  have a2 := HalvingToolsW.EqsBasisW.alloc_mono he1 (le_refl d) he2
  have a3 := HalvingToolsW.StabVecEqW.time_mono (C := MC) (le_refl d) hβ
    (le_refl (VecTransporterW.isoL d (matBits Q))) hg hT ho
  have a4 := HalvingToolsW.StabVecEqW.alloc_mono (C := MC) (le_refl d) hβ
    (le_refl (VecTransporterW.isoL d (matBits Q))) hg hT ho
  have a5 := RadicalRemovalW.GLPairsOfW.time_mono hr (le_refl d)
    (le_refl (IntBoundW.isoBits d (matBits Q)))
  have a6 := RadicalRemovalW.GLPairsOfW.alloc_mono hr (le_refl d)
    (le_refl (IntBoundW.isoBits d (matBits Q)))
  have a7 := RemoveRadicalW.ProdTransW.time_mono htr hr (le_refl d)
    (le_refl (VecTransporterW.isoL d (matBits Q)))
  have a8 := RemoveRadicalW.ProdTransW.alloc_mono htr hr (le_refl d)
    (le_refl (VecTransporterW.isoL d (matBits Q)))
  show TermW.time MC w Q S D tr + 30 ≤ termB MC C d (matBits Q)
  unfold TermW.time TermW.eCost TermW.sCost TermW.gCost TermW.pCost termB
  omega

/-- **A halving iteration** costs at most the bound of the step code plus `prodB C d (matBits Q)`,
for transversals of at most `2^{cOf C · d}` elements. -/
theorem stepCost_le {SC : StepCode M FO P16 O15 O11 O6 OL} {w C : ℕ}
    {Q : Matrix (Fin d) (Fin d) ℚ} {S : List (GL (Fin d) ℤ)} {D : HData d}
    {tr tr' : List (GL (Fin d) ℤ)} {BS : ℕ} (hSC : SC.time w Q S D ≤ BS)
    (htr : tr.length ≤ 2 ^ (cOf C * d)) (htr' : tr'.length ≤ 2 ^ (cOf C * d)) :
    LoopW.stepCost SC w Q S D tr tr' (VecTransporterW.isoL d (matBits Q)) ≤
      BS + prodB C d (matBits Q) := by
  have a1 := RemoveRadicalW.ProdTransW.time_mono htr htr' (le_refl d)
    (le_refl (VecTransporterW.isoL d (matBits Q)))
  have a2 := RemoveRadicalW.ProdTransW.alloc_mono htr htr' (le_refl d)
    (le_refl (VecTransporterW.isoL d (matBits Q)))
  unfold LoopW.stepCost prodB
  omega

/-! ### The loop -/

section Loop

variable (hKP : KovacsPraeger) {C : ℕ} (hC : JordanSectionBound.{0} C) (hHM : HalasiMaroti)
  (hGK : GuralnickKantor.{0}) (hRob : RobinsonBound) {Q : Matrix (Fin d) (Fin d) ℚ}
  (hQ : Q.PosDef) {S : List (GL (Fin d) ℤ)} (hS : ∀ s ∈ S, IsQIsometry Q s) (hd : 2 ≤ d)

include hKP hC hHM hGK hRob hQ hS hd in
/-- **The loop from a state that occurs with fuel `n`** costs at most
`(n + 1) (BS + prodB C d (matBits Q) + termB MC C d (matBits Q))`, for a step code bounded by `BS`
at the states that occur (`StepTimeLe`), by induction on the fuel. -/
theorem loopTime_le (SC : StepCode M FO P16 O15 O11 O6 OL) (MC : MembershipCode M) {w BS : ℕ}
    (hBS : StepTimeLe SC w Q S BS) :
    ∀ (n : ℕ) (D : HData d) (tr : List (GL (Fin d) ℤ)),
      LoopOcc M FO P16 O15 O11 O6 OL S n D tr →
      LoopW.loopTime SC (termCode MC) w Q S (VecTransporterW.isoL d (matBits Q)) n D tr ≤
        (n + 1) * (BS + prodB C d (matBits Q) + termB MC C d (matBits Q)) := by
  intro n
  induction n with
  | zero =>
    intro D tr hocc
    have hf := hocc.facts hKP hC hHM hGK hRob hQ hS hd
    rw [LoopW.loopTime_zero]
    have h1 := termCost_le MC hQ hd hf (by have := hf.m_le_fuel; omega) w
    rw [zero_add, one_mul]
    omega
  | succ k ih =>
    intro D tr hocc
    have hf := hocc.facts hKP hC hHM hGK hRob hQ hS hd
    set X := BS + prodB C d (matBits Q) + termB MC C d (matBits Q) with hX
    have e : (k + 1 + 1) * X = (k + 1) * X + X := by ring
    by_cases hm : (symChain (rho0 M P16 O15 O11 O6 OL S) D.bits).1 ≤ 1
    · rw [LoopW.loopTime_succ_of_le SC (termCode MC) w Q S _ k D tr hm]
      have h1 := termCost_le MC hQ hd hf hm w
      omega
    · have hm2 : 2 ≤ (symChain (rho0 M P16 O15 O11 O6 OL S) D.bits).1 := by omega
      have hSC := hBS k D tr hocc hm2
      have htr := hf.length_tr_le (by omega)
      have hst := length_stepTr_le (M := M) (FO := FO) hKP hC hQ (by omega) hf.st.inv
        (hf.st.m_le.trans hf.st.m₀_le)
      cases hout : halvingStepD M FO (rho0 M P16 O15 O11 O6 OL S) D with
      | balanced H tr' S' =>
        rw [hout] at hst
        have hst' : tr'.length ≤ 2 ^ (cOf C * d) := hst
        rw [LoopW.loopTime_succ_balanced SC (termCode MC) w Q S _ k D tr hm hout]
        have h1 := stepCost_le hSC htr hst'
        omega
      | next D' tr' =>
        rw [hout] at hst
        have hst' : tr'.length ≤ 2 ^ (cOf C * d) := hst
        rw [LoopW.loopTime_succ_next SC (termCode MC) w Q S _ k D tr hm hout]
        have h1 := stepCost_le hSC htr hst'
        have h2 := ih D' (prodTransversal tr tr') (LoopOcc.step hocc hm2 hout)
        omega

include hKP hC hHM hGK hRob hQ hS hd in
/-- **The part under the guard**: Lemma 10 and the data of `ρ` (at most `2 ctimeBits K Q S`), the
loop (at most `17 d + 2` iterations, `loopTime_le` from the initial state), the conversion of the
final transversal (at most `2^{cOf C · d}` elements, `balancedSplitF_spec`) and `17 d + 200`. -/
theorem mainTime_le (K : Lemma10W.Codes M P16 O15 O11 O6 OL) (SC : StepCode M FO P16 O15 O11 O6 OL)
    (MC : MembershipCode M) {w BS : ℕ} (hBS : StepTimeLe SC w Q S BS) :
    Lemma16CodeW.mainTime K SC (termCode MC) w Q S ≤
      2 * PointFilterClosed.ctimeBits K Q S +
        (17 * d + 2) * (BS + prodB C d (matBits Q) + termB MC C d (matBits Q)) +
        (RemoveRadicalW.PairFstListW.time (2 ^ (cOf C * d)) +
          RemoveRadicalW.PairFstListW.alloc (2 ^ (cOf C * d))) + 17 * d + 200 := by
  have hL := Lemma10.lemma10F_spec hHM hGK hRob M P16 O15 O11 O6 OL hQ hS
  have hc : PointFilterClosed.ctimeBits K Q S =
      Lemma10W.time K S (Lemma16CodeW.isoLQ Q) (Lemma16CodeW.isoBQ Q) +
        Lemma10W.alloc K S (Lemma16CodeW.isoLQ Q) (Lemma16CodeW.isoBQ Q) := by
    unfold PointFilterClosed.ctimeBits
    rfl
  have hr1 : RhoDataW.time K S (Lemma16CodeW.isoLQ Q) ≤
      Lemma10W.time K S (Lemma16CodeW.isoLQ Q) (Lemma16CodeW.isoBQ Q) := by
    unfold RhoDataW.time Lemma10W.time Lemma10W.time1
    omega
  have hr2 : RhoDataW.alloc K S ≤
      Lemma10W.alloc K S (Lemma16CodeW.isoLQ Q) (Lemma16CodeW.isoBQ Q) := by
    unfold RhoDataW.alloc Lemma10W.alloc Lemma10W.alloc1
    omega
  set X := BS + prodB C d (matBits Q) + termB MC C d (matBits Q) with hX
  have hloop : LoopW.loopTime SC (termCode MC) w Q S (Lemma16CodeW.isoLQ Q)
      ((Lemma10.lemma10F M P16 O15 O11 O6 OL S).m + 1) (initData M P16 O15 O11 O6 OL S)
      (Lemma10.lemma10F M P16 O15 O11 O6 OL S).T ≤
      ((Lemma10.lemma10F M P16 O15 O11 O6 OL S).m + 1 + 1) * X :=
    loopTime_le hKP hC hHM hGK hRob hQ hS hd SC MC hBS _ _ _ LoopOcc.init
  have hm := hL.m_le
  have hX' : ((Lemma10.lemma10F M P16 O15 O11 O6 OL S).m + 1 + 1) * X ≤ (17 * d + 2) * X :=
    Nat.mul_le_mul_right _ (by omega)
  obtain ⟨-, -, -, hfin, -⟩ :=
    balancedSplitF_spec hKP hC hHM hGK hRob M P16 O15 O11 O6 OL FO Q S hQ hS hd
  have p1 := RemoveRadicalW.PairFstListW.time_mono hfin
  have p2 := RemoveRadicalW.PairFstListW.alloc_mono hfin
  unfold Lemma16CodeW.mainTime
  omega

end Loop

/-! ### The whole bound -/

/-- **When the guard fails**, Lemma 16 on the word RAM costs only the guard (and `100`). -/
theorem time_of_not_guard (K : Lemma10W.Codes M P16 O15 O11 O6 OL)
    (SC : StepCode M FO P16 O15 O11 O6 OL) (TC : TermCode M) (w : ℕ) {Q : Matrix (Fin d) (Fin d) ℚ}
    {S : List (GL (Fin d) ℤ)} (hg : ¬bsGuard Q S) :
    Lemma16CodeW.time K SC TC w Q S =
      GuardW.time d (matBits Q) (Lemma16W.gensBits S) S.length +
        GuardW.alloc d (matBits Q) (Lemma16W.gensBits S) S.length + 100 := by
  unfold Lemma16CodeW.time
  rw [ite_eq_right hg]

/-- **Lemma 16 on the word RAM at uniform arguments, linear in the bound of the step code**: for
every `Q`, `S` and `BS` with `bsGuard Q S → StepTimeLe SC w Q S BS` (the step code at most `BS` at
the states that occur, needed only under the guard),
`Lemma16CodeW.time K SC (termCode MC) w Q S ≤ bsBound K MC C d |S| (matBits Q) (gensBits S) +
(17 d + 2) BS`. Assumes [KP89], a Jordan constant `C`, [HM16], [GK00], [Rob24]. -/
theorem time_le_bsBound (hKP : KovacsPraeger) {C : ℕ} (hC : JordanSectionBound.{0} C)
    (hHM : HalasiMaroti) (hGK : GuralnickKantor.{0}) (hRob : RobinsonBound)
    (K : Lemma10W.Codes M P16 O15 O11 O6 OL) (SC : StepCode M FO P16 O15 O11 O6 OL)
    (MC : MembershipCode M) (w : ℕ) (Q : Matrix (Fin d) (Fin d) ℚ) (S : List (GL (Fin d) ℤ))
    {BS : ℕ} (hBS : bsGuard Q S → StepTimeLe SC w Q S BS) :
    Lemma16CodeW.time K SC (termCode MC) w Q S ≤
      bsBound K MC C d S.length (matBits Q) (Lemma16W.gensBits S) + (17 * d + 2) * BS := by
  by_cases hg : bsGuard Q S
  · have hQ := posDef_of_bsGuard hg
    have hS := isQIsometry_of_bsGuard hg
    have hd : 2 ≤ d := hg.1
    have h1 := mainTime_le hKP hC hHM hGK hRob hQ hS hd K SC MC (hBS hg)
    have h2 := PointFilterClosed.ctimeBits_le K hQ hS hGK hRob
    have e : (17 * d + 2) * (BS + prodB C d (matBits Q) + termB MC C d (matBits Q)) =
        (17 * d + 2) * BS + (17 * d + 2) * (prodB C d (matBits Q) + termB MC C d (matBits Q)) := by
      ring
    have ht : Lemma16CodeW.time K SC (termCode MC) w Q S =
        GuardW.time d (matBits Q) (Lemma16W.gensBits S) S.length +
          GuardW.alloc d (matBits Q) (Lemma16W.gensBits S) S.length +
          Lemma16CodeW.mainTime K SC (termCode MC) w Q S + 100 := by
      unfold Lemma16CodeW.time
      rw [ite_eq_left hg]
    rw [ht]
    unfold bsBound
    omega
  · rw [time_of_not_guard K SC (termCode MC) w hg]
    unfold bsBound
    omega

end SingleExponentialLIP.WordRAM.Lemma16Time
