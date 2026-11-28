import SingleExponentialLIP.WordRAM.Linear.Lemma16WLoop

/-!
# Lemma 16 on the word RAM: the halving step decomposed (Level F)

The halving step `halvingStepD M FO s₀ D` (Lemma 14 on first-order states,
`WordRAM/Linear/Lemma16WF.lean`; *Lattice Isomorphism in Single-Exponential Time via the Geometry of
Shortest Vectors*, Section 5.1) splits into

* the **front** `frontF M s₀ D`: `r₁ = P_s` (setwise stabilizer of `Ω₁`), `r₂ = P₀` (centralizer
  of `F` in `P_s`, compared on `T`), and the matrices `mats₁` of the generators of
  `N₁ = ker(P₀ → Sym(Ω₁))`;
* the dichotomy on the dimensions (`pickF`, `dimsF`; the summand part);
* the **balanced tail** `balTailF M g₂ Sb t₁ t₂`: the stabilizer of the balanced sum `Sb` in `P₀` and
  the product of the three transversals;
* or the homogeneous part `homStepD`.

`halvingStepD_eq_front` restates `halvingStepD` through these (by definition). The second part
gives the facts the word-RAM routines need about the intermediate values, under the validity of
the step (`StepValid`): all generators and transversals are `Q`-isometries, `⟨r₁⟩ ≤ ⟨D.gens⟩`,
`⟨r₂⟩ ≤ ⟨r₁⟩`, and `⟨r₁⟩`, `⟨r₂⟩` preserve `T = eqsSub D.eqs` (the span of `eqsBasis D.eqs`). No
numbered statement of the paper is proved here.
-/

namespace SingleExponentialLIP.WordRAM.Lemma16W

open Algorithm Algorithm.BalancedSplitF Algorithm.PairStabilizer
open scoped Matrix

variable {d : ℕ}

section Defs

variable (M : MembershipOracle)

/-- **The front of the halving step**: `r₁` (the setwise stabilizer of `Ω₁`), `r₂` (the
centralizer of `F = ℚ[ρ(ker σ)]` in it, compared on `T`), and the matrices of the generators of
`N₁ = ker(P₀ → Sym(Ω₁))`. -/
def frontF (s₀ : SymAct d) (D : HData d) :
    (List (GL (Fin d) ℤ) × List (GL (Fin d) ℤ)) × (List (GL (Fin d) ℤ) × List (GL (Fin d) ℤ)) ×
      List (Isotypic.Mat d) :=
  let r₁ := stabF M D.gens (finsetAct (symChain s₀ D.bits).2) (fun a b => decide (a = b))
    (lowList (symChain s₀ D.bits).1).toFinset
  let kg := kerGensF M D.gens (symChain s₀ D.bits).2
  let r₂ := stabF M r₁.1 conjAct (agreeB (eqsBasis D.eqs)) (kg.map rm)
  let n₁ := kerGensF M r₂.1
    (restrictSym (lowList (symChain s₀ D.bits).1) (nodup_lowList _) (symChain s₀ D.bits).2)
  (r₁, r₂, n₁.map rm)

/-- **The balanced tail of the halving step**: the stabilizer `r₃` of the balanced sum `Sb` in `P₀`
(generators `g₂`), and the product of the transversals `t₁`, `t₂` and `r₃.2`. -/
def balTailF (g₂ : List (GL (Fin d) ℤ)) (Sb : List (Vec d)) (t₁ t₂ : List (GL (Fin d) ℤ)) :
    StepOutD d :=
  .balanced (stabF M g₂ vecAct spanEqB Sb).1
    (prodTransversal t₁ (prodTransversal t₂ (stabF M g₂ vecAct spanEqB Sb).2)) Sb

end Defs

/-- **The halving step through its front** (by definition). -/
theorem halvingStepD_eq_front (M : MembershipOracle) (FO : FactorOracle) (s₀ : SymAct d)
    (D : HData d) :
    halvingStepD M FO s₀ D =
      match pickF d (dimsF FO (frontF M s₀ D).2.2 D.eqs) with
      | .balanced I => balTailF M (frontF M s₀ D).2.1.1
          (eqsBasis (D.eqs ++ rowsOf (sumMat FO (frontF M s₀ D).2.2 I)))
          (frontF M s₀ D).1.2 (frontF M s₀ D).2.1.2
      | .large i => homStepD M FO s₀ D (frontF M s₀ D).2.1.1 (frontF M s₀ D).2.2
          (D.eqs ++ rowsOf (sumMat FO (frontF M s₀ D).2.2 [i]))
          (prodTransversal (frontF M s₀ D).1.2 (frontF M s₀ D).2.1.2) :=
  rfl

/-! ### The intermediate values under the validity of the step -/

section Facts

variable (M : MembershipOracle) {s₀ : SymAct d} {Q : Matrix (Fin d) (Fin d) ℚ} {D : HData d}

/-- `r₁`: membership, transversal and isometries. -/
theorem front_r₁_spec (hQ : Q.PosDef) (hinv : StateInv Q (D.toHState s₀)) :
    (∀ g, g ∈ closureList (frontF M s₀ D).1.1 ↔ g ∈ closureList D.gens ∧
      finsetAct (symChain s₀ D.bits).2 g (lowList (symChain s₀ D.bits).1).toFinset =
        (lowList (symChain s₀ D.bits).1).toFinset) ∧
    IsLeftTransversal (closureList D.gens) (closureList (frontF M s₀ D).1.1) (frontF M s₀ D).1.2 ∧
    (∀ g ∈ (frontF M s₀ D).1.1, IsQIsometry Q g) := by
  obtain ⟨h₁, h₂, -⟩ := stabF_isLeftTransversal M hQ hinv.iso
    (x₀ := (lowList (symChain s₀ D.bits).1).toFinset)
    (actSpec_finset D.gens (symChain s₀ D.bits).2 hinv.mul)
  exact ⟨h₁, h₂, stabF_iso M hQ hinv.iso _ _ _⟩

/-- `⟨r₁⟩ ≤ ⟨D.gens⟩`. -/
theorem front_r₁_le (hQ : Q.PosDef) (hinv : StateInv Q (D.toHState s₀)) :
    closureList (frontF M s₀ D).1.1 ≤ closureList D.gens :=
  fun g hg => (((front_r₁_spec M hQ hinv).1 g).1 hg).1

/-- `T = eqsSub D.eqs` is invariant under `⟨D.gens⟩`. -/
theorem front_preservesT (hinv : StateInv Q (D.toHState s₀)) :
    ∀ g ∈ closureList D.gens, ∀ v ∈ eqsSub D.eqs, rm g *ᵥ v ∈ eqsSub D.eqs :=
  invariant_closure hinv.inv

/-- The generators of `r₁` preserve the span of `eqsBasis D.eqs`. -/
theorem front_r₁_inv (hQ : Q.PosDef) (hinv : StateInv Q (D.toHState s₀)) :
    ∀ g ∈ (frontF M s₀ D).1.1, ∀ v ∈ Submodule.span ℚ {x | x ∈ eqsBasis D.eqs},
      rm g *ᵥ v ∈ Submodule.span ℚ {x | x ∈ eqsBasis D.eqs} := by
  intro g hg v hv
  rw [span_eqsBasis] at hv ⊢
  exact front_preservesT hinv g (front_r₁_le M hQ hinv (Subgroup.subset_closure hg)) v hv

/-- The generators of the kernel `ker σ` are isometries. -/
theorem front_kg_iso (hQ : Q.PosDef) (hinv : StateInv Q (D.toHState s₀)) :
    ∀ g ∈ kerGensF M D.gens (symChain s₀ D.bits).2, IsQIsometry Q g :=
  kerGensF_iso M hQ hinv.iso _

/-- `r₂`: membership, transversal and isometries. -/
theorem front_r₂_spec (hQ : Q.PosDef) (hinv : StateInv Q (D.toHState s₀)) :
    IsLeftTransversal (closureList (frontF M s₀ D).1.1) (closureList (frontF M s₀ D).2.1.1)
      (frontF M s₀ D).2.1.2 ∧
    closureList (frontF M s₀ D).2.1.1 ≤ closureList (frontF M s₀ D).1.1 ∧
    (∀ g ∈ (frontF M s₀ D).2.1.1, IsQIsometry Q g) := by
  have hiso₁ := (front_r₁_spec M hQ hinv).2.2
  obtain ⟨h₁, h₂, -⟩ := stabF_isLeftTransversal M hQ hiso₁
    (x₀ := (kerGensF M D.gens (symChain s₀ D.bits).2).map rm)
    (actSpec_conj (frontF M s₀ D).1.1 (eqsBasis D.eqs) (front_r₁_inv M hQ hinv))
  exact ⟨h₂, fun g hg => ((h₁ g).1 hg).1, stabF_iso M hQ hiso₁ _ _ _⟩

/-- The generators of `r₂` preserve the span of `eqsBasis D.eqs`. -/
theorem front_r₂_inv (hQ : Q.PosDef) (hinv : StateInv Q (D.toHState s₀)) :
    ∀ g ∈ (frontF M s₀ D).2.1.1, ∀ v ∈ Submodule.span ℚ {x | x ∈ eqsBasis D.eqs},
      rm g *ᵥ v ∈ Submodule.span ℚ {x | x ∈ eqsBasis D.eqs} := by
  intro g hg v hv
  rw [span_eqsBasis] at hv ⊢
  exact front_preservesT hinv g (front_r₁_le M hQ hinv
    ((front_r₂_spec M hQ hinv).2.1 (Subgroup.subset_closure hg))) v hv

/-- The generators of `N₁` are isometries. -/
theorem front_n₁_iso (hQ : Q.PosDef) (hinv : StateInv Q (D.toHState s₀)) :
    ∀ g ∈ kerGensF M (frontF M s₀ D).2.1.1
      (restrictSym (lowList (symChain s₀ D.bits).1) (nodup_lowList _) (symChain s₀ D.bits).2),
      IsQIsometry Q g :=
  kerGensF_iso M hQ (front_r₂_spec M hQ hinv).2.2 _

/-- The transversals of `r₁` and `r₂` are isometries. -/
theorem front_tr_iso (hQ : Q.PosDef) (hinv : StateInv Q (D.toHState s₀)) :
    (∀ t ∈ (frontF M s₀ D).1.2, IsQIsometry Q t) ∧ (∀ t ∈ (frontF M s₀ D).2.1.2, IsQIsometry Q t) := by
  obtain ⟨-, ⟨h₁, -, -⟩, -⟩ := front_r₁_spec M hQ hinv
  obtain ⟨⟨h₂, -, -⟩, -, -⟩ := front_r₂_spec M hQ hinv
  refine ⟨fun t ht => closure_le_aut hinv.iso (h₁ t ht), fun t ht => ?_⟩
  exact closure_le_aut (front_r₁_spec M hQ hinv).2.2 (h₂ t ht)

end Facts

end SingleExponentialLIP.WordRAM.Lemma16W
