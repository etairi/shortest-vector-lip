import SingleExponentialLIP.WordRAM.Linear.Lemma16W

/-!
# Lemma 16 on the word RAM: the halving step and the loop on first-order states

Lemma 16 of *Lattice Isomorphism in Single-Exponential Time via the Geometry of Shortest Vectors*
(*A balanced subspace with a small orbit*, Section 5.1) at Level F is the loop `loopF` of the
halving steps `halvingStepF` (Lemma 14, with `homStepF`) of `Algorithm/BalancedSplitF.lean`, on
states `HState` whose symbol action is a function. This file restates the step and the loop on the
first-order states `HData` of `WordRAM/Linear/Lemma16W.lean` (the action is `symChain s₀ bits`):
the definitions follow the Level-F ones line by line, every new state extends the chain by one
bit, and the restatements are equal to the originals. No numbered statement of the paper is proved
here.

## Main definitions and results

* `StepOutD` (outcomes with first-order states), `StepOutD.toStepOut`.
* `homStepD`, `halvingStepD`, `loopD`: `homStepF`, `halvingStepF`, `loopF` on `HData` (the
  restricted actions are `(halfSym (symChain s₀ D.bits) b).2`, written out as `restrictSym`).
* **`homStepF_eq`**, **`halvingStepF_eq`**, **`loopF_eq`**: the Level-F functions on
  `D.toHState s₀` are the first-order ones; **`balancedSplitF_eq_loopD`**.
* `terminalF_eq`: the terminal case reads only the generators and the equations.
-/

namespace SingleExponentialLIP.WordRAM.Lemma16W

open Algorithm Algorithm.BalancedSplitF Algorithm.PairStabilizer

variable {d : ℕ}

/-- **The outcome of a halving step with a first-order state**: a balanced subspace (generators
of `H`, a transversal, a basis of `S`), or a new first-order state with a transversal. -/
inductive StepOutD (d : ℕ) where
  | balanced (H tr : List (GL (Fin d) ℤ)) (S : List (Vec d))
  | next (D : HData d) (tr : List (GL (Fin d) ℤ))

/-- The Level-F outcome of a first-order outcome. -/
def StepOutD.toStepOut (s₀ : SymAct d) : StepOutD d → StepOut d
  | .balanced H tr S => .balanced H tr S
  | .next D tr => .next (D.toHState s₀) tr

section Defs

variable (M : MembershipOracle) (FO : FactorOracle) (s₀ : SymAct d)

/-- **The homogeneous part of the halving step on first-order states** (`homStepF`): the new
states extend the chain by `true` (`Ω₁`) or `false` (`Ω₂`). -/
def homStepD (D : HData d) (g₀ : List (GL (Fin d) ℤ)) (mats₁ : List (Isotypic.Mat d))
    (eqs' : List (Vec d)) (tr : List (GL (Fin d) ℤ)) : StepOutD d :=
  let Tb' := eqsBasis eqs'
  let Bb := centBasis eqs' Tb' mats₁
  if resRank Tb' (Isotypic.algBasis mats₁) ≤ resRank Tb' Bb then
    let r₃ := stabF M g₀ conjAct (agreeB Tb') mats₁
    .next ⟨r₃.1, D.bits ++ [true], eqs'⟩ (prodTransversal tr r₃.2)
  else
    let r₃ := stabF M g₀ conjAct (agreeB Tb') Bb
    let n₂ := kerGensF M r₃.1
      (restrictSym (highList (symChain s₀ D.bits).1) (nodup_highList _) (symChain s₀ D.bits).2)
    let r₄ := stabF M r₃.1 conjAct (agreeB Tb') (n₂.map rm)
    let n₂' := kerGensF M r₄.1
      (restrictSym (highList (symChain s₀ D.bits).1) (nodup_highList _) (symChain s₀ D.bits).2)
    let mats₂ := n₂'.map rm
    let tr' := prodTransversal tr (prodTransversal r₃.2 r₄.2)
    match pickF d (dimsF FO mats₂ eqs') with
    | .balanced I => .balanced r₄.1 tr' (eqsBasis (eqs' ++ rowsOf (sumMat FO mats₂ I)))
    | .large j => .next ⟨r₄.1, D.bits ++ [false], eqs' ++ rowsOf (sumMat FO mats₂ [j])⟩ tr'

/-- **The halving step on first-order states** (`halvingStepF`). -/
def halvingStepD (D : HData d) : StepOutD d :=
  let r₁ := stabF M D.gens (finsetAct (symChain s₀ D.bits).2) (fun a b => decide (a = b))
    (lowList (symChain s₀ D.bits).1).toFinset
  let kg := kerGensF M D.gens (symChain s₀ D.bits).2
  let r₂ := stabF M r₁.1 conjAct (agreeB (eqsBasis D.eqs)) (kg.map rm)
  let n₁ := kerGensF M r₂.1
    (restrictSym (lowList (symChain s₀ D.bits).1) (nodup_lowList _) (symChain s₀ D.bits).2)
  let mats₁ := n₁.map rm
  match pickF d (dimsF FO mats₁ D.eqs) with
  | .balanced I =>
    let Sb := eqsBasis (D.eqs ++ rowsOf (sumMat FO mats₁ I))
    let r₃ := stabF M r₂.1 vecAct spanEqB Sb
    .balanced r₃.1 (prodTransversal r₁.2 (prodTransversal r₂.2 r₃.2)) Sb
  | .large i =>
    homStepD M FO s₀ D r₂.1 mats₁ (D.eqs ++ rowsOf (sumMat FO mats₁ [i]))
      (prodTransversal r₁.2 r₂.2)

/-- **Lemma 16's loop on first-order states** (`loopF`). -/
def loopD : ℕ → HData d → List (GL (Fin d) ℤ) →
    List (GL (Fin d) ℤ) × List (GL (Fin d) ℤ) × List (Vec d)
  | 0, D, tr => terminalF M (D.toHState s₀) tr
  | fuel + 1, D, tr =>
    if (symChain s₀ D.bits).1 ≤ 1 then terminalF M (D.toHState s₀) tr
    else
      match halvingStepD M FO s₀ D with
      | .balanced H tr' S => (H, prodTransversal tr tr', S)
      | .next D' tr' => loopD fuel D' (prodTransversal tr tr')

end Defs

section Eq

variable (M : MembershipOracle) (FO : FactorOracle) (s₀ : SymAct d)

/-- **`homStepF` on a first-order state is `homStepD`.** -/
theorem homStepF_eq (D : HData d) (g₀ : List (GL (Fin d) ℤ)) (mats₁ : List (Isotypic.Mat d))
    (eqs' : List (Vec d)) (tr : List (GL (Fin d) ℤ)) :
    homStepF M FO (D.toHState s₀).m (D.toHState s₀).sym g₀ mats₁ eqs' tr =
      (homStepD M FO s₀ D g₀ mats₁ eqs' tr).toStepOut s₀ := by
  show homStepF M FO (symChain s₀ D.bits).1 (symChain s₀ D.bits).2 g₀ mats₁ eqs' tr = _
  unfold homStepF homStepD
  dsimp only
  by_cases h : resRank (eqsBasis eqs') (Isotypic.algBasis mats₁) ≤
      resRank (eqsBasis eqs') (centBasis eqs' (eqsBasis eqs') mats₁)
  · rw [ite_eq_left h, ite_eq_left h]
    exact congrArg (fun st => StepOut.next st _) (toHState_low s₀ D _ _)
  · rw [ite_eq_right h, ite_eq_right h]
    split
    · next I heq =>
      rw [heq]
      rfl
    · next j heq =>
      rw [heq]
      exact congrArg (fun st => StepOut.next st _) (toHState_high s₀ D _ _)

/-- **`halvingStepF` on a first-order state is `halvingStepD`.** -/
theorem halvingStepF_eq (D : HData d) :
    halvingStepF M FO (D.toHState s₀) = (halvingStepD M FO s₀ D).toStepOut s₀ := by
  show halvingStepF M FO ⟨(symChain s₀ D.bits).1, D.gens, (symChain s₀ D.bits).2, D.eqs⟩ = _
  unfold halvingStepF halvingStepD
  dsimp only
  split
  · next I heq =>
    rw [heq]
    rfl
  · next i heq =>
    rw [heq]
    exact homStepF_eq M FO s₀ D _ _ _ _

/-- **`loopF` on a first-order state is `loopD`.** -/
theorem loopF_eq : ∀ (fuel : ℕ) (D : HData d) (tr : List (GL (Fin d) ℤ)),
    loopF M FO fuel (D.toHState s₀) tr = loopD M FO s₀ fuel D tr
  | 0, _, _ => rfl
  | fuel + 1, D, tr => by
    simp only [loopF, loopD]
    by_cases h : (symChain s₀ D.bits).1 ≤ 1
    · rw [ite_eq_left (show (D.toHState s₀).m ≤ 1 from h), ite_eq_left h]
    · rw [ite_eq_right (show ¬(D.toHState s₀).m ≤ 1 from h), ite_eq_right h, halvingStepF_eq]
      cases halvingStepD M FO s₀ D with
      | balanced H tr' S => rfl
      | next D' tr' => exact loopF_eq fuel D' _

/-- **`balancedSplitF` is `loopD`** from Lemma 10's first-order state. -/
theorem balancedSplitF_eq_loopD (P16 : QuotientSolvableRadicalOracle) (O15 : QuotientSocleOracle)
    (O11 : QuotientChiefSeriesOracle) (O6 : QuotientCentralizerOracle)
    (OL : SimpleQuotientRepOracle) (Q : Matrix (Fin d) (Fin d) ℚ) (S : List (GL (Fin d) ℤ)) :
    balancedSplitF M P16 O15 O11 O6 OL FO Q S =
      loopD M FO (rho0 M P16 O15 O11 O6 OL S)
        ((Lemma10.lemma10F M P16 O15 O11 O6 OL S).m + 1) (initData M P16 O15 O11 O6 OL S)
        (Lemma10.lemma10F M P16 O15 O11 O6 OL S).T := by
  rw [balancedSplitF_eq_loopF, loopF_eq]

/-- **The terminal case reads only the generators and the equations.** -/
theorem terminalF_eq (D : HData d) (tr : List (GL (Fin d) ℤ)) :
    terminalF M (D.toHState s₀) tr =
      ((stabF M D.gens vecAct (fun a b => decide (a = b)) (eqsBasis D.eqs)).1,
        prodTransversal tr (stabF M D.gens vecAct (fun a b => decide (a = b)) (eqsBasis D.eqs)).2,
        (eqsBasis D.eqs).take ((d + 2) / 3)) :=
  rfl

end Eq

end SingleExponentialLIP.WordRAM.Lemma16W
