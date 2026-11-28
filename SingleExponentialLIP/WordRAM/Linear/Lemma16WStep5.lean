import SingleExponentialLIP.WordRAM.Linear.Lemma16WStep4

/-!
# Lemma 16 on the word RAM: the homogeneous part of the halving step (definitions)

The homogeneous part `homStepD M FO s₀ D g₀ mats₁ eqs' tr` of the halving step (Lemma 14 of
*Lattice Isomorphism in Single-Exponential Time via the Geometry of Shortest Vectors*, Section 5.1,
after the restriction to the large `N₁`-summand `T' = eqsSub eqs'`; `WordRAM/Linear/Lemma16WF.lean`)
on the register file `StepW.nn MC CQ CF + 19`. This file fixes the program, its cost and the
Level-F facts its routines need; the contracts are in `Lemma16WStep6.lean` (the front and the case
`J = A`) and `Lemma16WStep7.lean` (the case `J = B`). No numbered statement of the paper is proved
here.

## Level F

* `homR3A`, `homR3B` (`r₃` in the cases `J = A` and `J = B`), `homN2` (`N₂`), `homR4` (`r₄`),
  `homN2b` (`N₂ ∩ P₂`), `homMats2` (`mats₂`): the values of `homStepD`, by name.
* `homStepD_le`, `homStepD_gt_bal`, `homStepD_gt_large`: the three outcomes of `homStepD`, the last
  two through the flag and the list of `summandF` (by `cases` on `pickF`, so the matcher of
  `homStepD` is never compared with another one).
* `HomValid Q g₀ mats₁ eqs' tr` (positive definite `Q`, isometric `g₀` preserving `T'`, integral
  isometric `mats₁`, isometric `tr`) and its consequences for the intermediate values.

## The program `StepW.hom MC CQ CF`

* `homF`: the basis `Tb'` of `T'` (`EqsBasisW`), `B = End_A(T')` (`CentBasisW`), the algebra `A`
  (`IsoAlgBasisW`), the two dimensions (`ResRankW`).
* `homLe` (case `J = A`): `r₃` (`StabConjW`), its generators with inverses (`GLPairsOfW`), their
  permutations on `Ω₁` (`SymListW`), the transversal with inverses and its product with `tr`
  (`ProdTransW`), then the new state on `Ω₁`.
* `homGt = homG1; homG2; homG3; homG4` (case `J = B`): `r₃` on `B`, the chain extended by `false`,
  `m - m / 2`, the permutations of `r₃.1` on `Ω₂`, `N₂` and its matrices, `r₃.1` with inverses
  (`homG1`); `r₄`, the permutations of `r₄.1` on `Ω₂`, `N₂ ∩ P₂` and `mats₂` (`homG2`); the
  transversals with inverses, their products, the summand of `mats₂` (`homG3`); the two outcomes
  (`homG4`).
* `hom = homF; if rk₂ < rk₁ then homGt else homLe`.
-/

namespace SingleExponentialLIP.WordRAM.Lemma16W

open Cslib.WordRAM Cslib.WordRAM.Multiword
open Algorithm Algorithm.Isotypic Algorithm.BalancedSplitF Algorithm.PairStabilizer
open scoped Matrix

namespace StepW

variable {M : MembershipOracle} {OL : SimpleQuotientRepOracle} {FO : FactorOracle}

/-! ### Level F: the values of the homogeneous part -/

section HomValues

variable (M) {d : ℕ}

/-- `r₃` in the case `J = A`: the centralizer of `A` in `P₀`. -/
def homR3A (g₀ : List (GL (Fin d) ℤ)) (mats₁ : List (Mat d)) (eqs' : List (Vec d)) :
    List (GL (Fin d) ℤ) × List (GL (Fin d) ℤ) :=
  stabF M g₀ conjAct (agreeB (eqsBasis eqs')) mats₁

/-- `r₃` in the case `J = B`: the centralizer of `B` in `P₀`. -/
def homR3B (g₀ : List (GL (Fin d) ℤ)) (mats₁ : List (Mat d)) (eqs' : List (Vec d)) :
    List (GL (Fin d) ℤ) × List (GL (Fin d) ℤ) :=
  stabF M g₀ conjAct (agreeB (eqsBasis eqs')) (centBasis eqs' (eqsBasis eqs') mats₁)

/-- `N₂`: the kernel of the action of `P₁` on `Ω₂`. -/
def homN2 (s₀ : SymAct d) (D : HData d) (g₀ : List (GL (Fin d) ℤ)) (mats₁ : List (Mat d))
    (eqs' : List (Vec d)) : List (GL (Fin d) ℤ) :=
  kerGensF M (homR3B M g₀ mats₁ eqs').1
    (restrictSym (highList (symChain s₀ D.bits).1) (nodup_highList _) (symChain s₀ D.bits).2)

/-- `r₄`: the centralizer of `ρ(N₂ ∩ P₁)` in `P₁`. -/
def homR4 (s₀ : SymAct d) (D : HData d) (g₀ : List (GL (Fin d) ℤ)) (mats₁ : List (Mat d))
    (eqs' : List (Vec d)) : List (GL (Fin d) ℤ) × List (GL (Fin d) ℤ) :=
  stabF M (homR3B M g₀ mats₁ eqs').1 conjAct (agreeB (eqsBasis eqs'))
    ((homN2 M s₀ D g₀ mats₁ eqs').map rm)

/-- `N₂ ∩ P₂`: the kernel of the action of `P₂` on `Ω₂`. -/
def homN2b (s₀ : SymAct d) (D : HData d) (g₀ : List (GL (Fin d) ℤ)) (mats₁ : List (Mat d))
    (eqs' : List (Vec d)) : List (GL (Fin d) ℤ) :=
  kerGensF M (homR4 M s₀ D g₀ mats₁ eqs').1
    (restrictSym (highList (symChain s₀ D.bits).1) (nodup_highList _) (symChain s₀ D.bits).2)

/-- `mats₂`: the matrices of the generators of `N₂ ∩ P₂`. -/
def homMats2 (s₀ : SymAct d) (D : HData d) (g₀ : List (GL (Fin d) ℤ)) (mats₁ : List (Mat d))
    (eqs' : List (Vec d)) : List (Mat d) :=
  (homN2b M s₀ D g₀ mats₁ eqs').map rm

variable (FO)

/-- **The case `J = A`**: the new state on `Ω₁`. -/
theorem homStepD_le (s₀ : SymAct d) (D : HData d) (g₀ : List (GL (Fin d) ℤ))
    (mats₁ : List (Mat d)) (eqs' : List (Vec d)) (tr : List (GL (Fin d) ℤ))
    (h : resRank (eqsBasis eqs') (algBasis mats₁) ≤
      resRank (eqsBasis eqs') (centBasis eqs' (eqsBasis eqs') mats₁)) :
    homStepD M FO s₀ D g₀ mats₁ eqs' tr =
      .next ⟨(homR3A M g₀ mats₁ eqs').1, D.bits ++ [true], eqs'⟩
        (prodTransversal tr (homR3A M g₀ mats₁ eqs').2) := by
  unfold homStepD
  dsimp only
  rw [ite_eq_left h]
  rfl

/-- **The case `J = B`, balanced sum.** -/
theorem homStepD_gt_bal (s₀ : SymAct d) (D : HData d) (g₀ : List (GL (Fin d) ℤ))
    (mats₁ : List (Mat d)) (eqs' : List (Vec d)) (tr : List (GL (Fin d) ℤ))
    (h : ¬resRank (eqsBasis eqs') (algBasis mats₁) ≤
      resRank (eqsBasis eqs') (centBasis eqs' (eqsBasis eqs') mats₁))
    (hs : (summandF FO d (homMats2 M s₀ D g₀ mats₁ eqs') eqs').1 = true) :
    homStepD M FO s₀ D g₀ mats₁ eqs' tr =
      .balanced (homR4 M s₀ D g₀ mats₁ eqs').1
        (prodTransversal tr (prodTransversal (homR3B M g₀ mats₁ eqs').2
          (homR4 M s₀ D g₀ mats₁ eqs').2))
        (summandF FO d (homMats2 M s₀ D g₀ mats₁ eqs') eqs').2 := by
  rcases hp : pickF d (dimsF FO (homMats2 M s₀ D g₀ mats₁ eqs') eqs') with j | I
  · rw [summandF_of_large hp] at hs
    exact absurd hs (by simp)
  · rw [summandF_of_balanced hp]
    unfold homMats2 homN2b homR4 homN2 homR3B at hp
    unfold homStepD
    dsimp only
    rw [ite_eq_right h, hp]
    rfl

/-- **The case `J = B`, large summand**: the new state on `Ω₂`. -/
theorem homStepD_gt_large (s₀ : SymAct d) (D : HData d) (g₀ : List (GL (Fin d) ℤ))
    (mats₁ : List (Mat d)) (eqs' : List (Vec d)) (tr : List (GL (Fin d) ℤ))
    (h : ¬resRank (eqsBasis eqs') (algBasis mats₁) ≤
      resRank (eqsBasis eqs') (centBasis eqs' (eqsBasis eqs') mats₁))
    (hs : (summandF FO d (homMats2 M s₀ D g₀ mats₁ eqs') eqs').1 = false) :
    homStepD M FO s₀ D g₀ mats₁ eqs' tr =
      .next ⟨(homR4 M s₀ D g₀ mats₁ eqs').1, D.bits ++ [false],
          (summandF FO d (homMats2 M s₀ D g₀ mats₁ eqs') eqs').2⟩
        (prodTransversal tr (prodTransversal (homR3B M g₀ mats₁ eqs').2
          (homR4 M s₀ D g₀ mats₁ eqs').2)) := by
  rcases hp : pickF d (dimsF FO (homMats2 M s₀ D g₀ mats₁ eqs') eqs') with j | I
  · rw [summandF_of_large hp]
    unfold homMats2 homN2b homR4 homN2 homR3B at hp
    unfold homStepD
    dsimp only
    rw [ite_eq_right h, hp]
    rfl
  · rw [summandF_of_balanced hp] at hs
    exact absurd hs (by simp)

end HomValues

/-! ### Level F: the validity of the homogeneous part -/

section HomValidity

variable {d : ℕ}

/-- **The validity of the homogeneous part** (from the large case of the halving step): `Q`
positive definite, isometric generators `g₀` of `P₀` preserving `T' = eqsSub eqs'`, integral
matrices `mats₁` of isometries, and an isometric transversal `tr`. -/
structure HomValid (Q : Mat d) (g₀ : List (GL (Fin d) ℤ)) (mats₁ : List (Mat d))
    (eqs' : List (Vec d)) (tr : List (GL (Fin d) ℤ)) : Prop where
  /-- `Q` is positive definite. -/
  posDef : Q.PosDef
  /-- The generators of `P₀` are isometries. -/
  iso₀ : ∀ g ∈ g₀, IsQIsometry Q g
  /-- The generators of `P₀` preserve `T'`. -/
  inv : ∀ g ∈ g₀, PreservesT (eqsSub eqs') (rm g)
  /-- The entries of the matrices of `N₁` have at most `2 (isoB + 1)` bits. -/
  matsB : ∀ X ∈ mats₁, ∀ i j, ratBits (X i j) ≤ 2 * (stepIsoB Q + 1)
  /-- The matrices of `N₁` are integral with entries at most `2 ^ isoB`. -/
  matsI : ∀ X ∈ mats₁, IsoAlg.Scaled X 1 (2 ^ stepIsoB Q)
  /-- The transversal consists of isometries. -/
  trIso : ∀ t ∈ tr, IsQIsometry Q t

variable {Q : Mat d} {g₀ : List (GL (Fin d) ℤ)} {mats₁ : List (Mat d)} {eqs' : List (Vec d)}
  {tr : List (GL (Fin d) ℤ)}

/-- The generators of `P₀` preserve the span of `Tb'`. -/
theorem HomValid.span (hv : HomValid Q g₀ mats₁ eqs' tr) :
    ∀ g ∈ g₀, ∀ v ∈ Submodule.span ℚ {x | x ∈ eqsBasis eqs'},
      rm g *ᵥ v ∈ Submodule.span ℚ {x | x ∈ eqsBasis eqs'} := by
  intro g hg v hv'
  rw [span_eqsBasis] at hv' ⊢
  exact hv.inv g hg v hv'

variable (M)

/-- `r₃.1` (case `J = A`) consists of isometries. -/
theorem HomValid.r3A_iso (hv : HomValid Q g₀ mats₁ eqs' tr) :
    ∀ g ∈ (homR3A M g₀ mats₁ eqs').1, IsQIsometry Q g :=
  stabF_iso M hv.posDef hv.iso₀ _ _ _

/-- `r₃.2` (case `J = A`) consists of isometries. -/
theorem HomValid.r3A_snd (hv : HomValid Q g₀ mats₁ eqs' tr) :
    ∀ t ∈ (homR3A M g₀ mats₁ eqs').2, IsQIsometry Q t := fun t ht =>
  closure_le_aut hv.iso₀ (stabF_snd_mem_closure M g₀ conjAct _ _ t ht)

/-- `r₃.1` (case `J = B`) consists of isometries. -/
theorem HomValid.r3B_iso (hv : HomValid Q g₀ mats₁ eqs' tr) :
    ∀ g ∈ (homR3B M g₀ mats₁ eqs').1, IsQIsometry Q g :=
  stabF_iso M hv.posDef hv.iso₀ _ _ _

/-- `r₃.2` (case `J = B`) consists of isometries. -/
theorem HomValid.r3B_snd (hv : HomValid Q g₀ mats₁ eqs' tr) :
    ∀ t ∈ (homR3B M g₀ mats₁ eqs').2, IsQIsometry Q t := fun t ht =>
  closure_le_aut hv.iso₀ (stabF_snd_mem_closure M g₀ conjAct _ _ t ht)

/-- `r₃.1` (case `J = B`) preserves the span of `Tb'`. -/
theorem HomValid.r3B_span (hv : HomValid Q g₀ mats₁ eqs' tr) :
    ∀ g ∈ (homR3B M g₀ mats₁ eqs').1, ∀ v ∈ Submodule.span ℚ {x | x ∈ eqsBasis eqs'},
      rm g *ᵥ v ∈ Submodule.span ℚ {x | x ∈ eqsBasis eqs'} := by
  intro g hg v hv'
  have hle := stabF_conj_le M hv.posDef hv.iso₀ hv.span (centBasis eqs' (eqsBasis eqs') mats₁)
  rw [span_eqsBasis] at hv' ⊢
  exact invariant_closure hv.inv g (hle (Subgroup.subset_closure hg)) v hv'

variable (s₀ : SymAct d) (D : HData d)

/-- `N₂` consists of isometries. -/
theorem HomValid.n2_iso (hv : HomValid Q g₀ mats₁ eqs' tr) :
    ∀ g ∈ homN2 M s₀ D g₀ mats₁ eqs', IsQIsometry Q g :=
  kerGensF_iso M hv.posDef (hv.r3B_iso M) _

/-- `r₄.1` consists of isometries. -/
theorem HomValid.r4_iso (hv : HomValid Q g₀ mats₁ eqs' tr) :
    ∀ g ∈ (homR4 M s₀ D g₀ mats₁ eqs').1, IsQIsometry Q g :=
  stabF_iso M hv.posDef (hv.r3B_iso M) _ _ _

/-- `r₄.2` consists of isometries. -/
theorem HomValid.r4_snd (hv : HomValid Q g₀ mats₁ eqs' tr) :
    ∀ t ∈ (homR4 M s₀ D g₀ mats₁ eqs').2, IsQIsometry Q t := fun t ht =>
  closure_le_aut (hv.r3B_iso M) (stabF_snd_mem_closure M _ conjAct _ _ t ht)

/-- `N₂ ∩ P₂` consists of isometries. -/
theorem HomValid.n2b_iso (hv : HomValid Q g₀ mats₁ eqs' tr) :
    ∀ g ∈ homN2b M s₀ D g₀ mats₁ eqs', IsQIsometry Q g :=
  kerGensF_iso M hv.posDef (hv.r4_iso M s₀ D) _

/-- `mats₂` is integral with entries at most `2 ^ isoB`. -/
theorem HomValid.mats2_int (hv : HomValid Q g₀ mats₁ eqs' tr) :
    ∀ X ∈ homMats2 M s₀ D g₀ mats₁ eqs', IsoAlg.Scaled X 1 (2 ^ stepIsoB Q) := by
  intro X hX
  obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hX
  exact scaled_rm (iso_entries hv.posDef (hv.n2b_iso M s₀ D g hg))

end HomValidity

/-! ### Costs -/

section Costs

variable {d : ℕ}

/-- The cost of `EqsBasisW` (instructions and cells, with the wrapper). -/
def eqsC (n d b : ℕ) : ℕ :=
  HalvingToolsW.EqsBasisW.time n d b + HalvingToolsW.EqsBasisW.alloc n d b + 20

/-- The cost of `CentBasisW`. -/
def centC (d ne nt nm β : ℕ) : ℕ :=
  HalvingToolsW.CentBasisW.time d ne nt nm β + HalvingToolsW.CentBasisW.alloc d ne nt nm β + 20

/-- The cost of `IsoAlgBasisW`. -/
def algC (d n b : ℕ) : ℕ := IsoAlgBasisW.time d n b + IsoAlgBasisW.alloc d n b + 20

/-- The cost of `ResRankW`. -/
def rrC (n nT d β ℓ : ℕ) : ℕ :=
  HalvingToolsW.ResRankW.time n nT d β ℓ + HalvingToolsW.ResRankW.alloc n nT d β ℓ + 20

/-- The cost of `GLPairsOfW`. -/
def pairsC (s d b : ℕ) : ℕ :=
  RadicalRemovalW.GLPairsOfW.time s d b + RadicalRemovalW.GLPairsOfW.alloc s d b + 20

/-- The cost of `ProdTransW`. -/
def prodC (n₁ n₂ d L : ℕ) : ℕ :=
  RemoveRadicalW.ProdTransW.time n₁ n₂ d L + RemoveRadicalW.ProdTransW.alloc n₁ n₂ d L + 20

/-- The cost of `ChainExtW`. -/
def chainC (n : ℕ) : ℕ := ChainExtW.time n + n + 1 + 20

/-- The cost of `RmListW`. -/
def rmC (n d : ℕ) : ℕ := RmListW.time n d + RmListW.alloc n d + 20

/-- The cost of `StabConjW` for the generators `gens`, the basis `Tb`, the matrices `Xs` and the bit
bound `β`. -/
def conjC (MC : MembershipCode M) (Q : Mat d) (gens : List (GL (Fin d) ℤ)) (Tb : List (Vec d))
    (Xs : List (Mat d)) (β : ℕ) : ℕ :=
  HalvingToolsW.StabConjW.time MC d β (stepIsoL Q) gens.length Tb.length Xs.length
      (actOrbit (HalvingToolsW.encAct gens conjAct (N := gens.length)) (agreeB Tb)
        (HalvingToolsW.encGens gens.length) Xs (orbitFuel d)).length +
    HalvingToolsW.StabConjW.alloc MC d β (stepIsoL Q) gens.length Tb.length Xs.length
      (actOrbit (HalvingToolsW.encAct gens conjAct (N := gens.length)) (agreeB Tb)
        (HalvingToolsW.encGens gens.length) Xs (orbitFuel d)).length + 20

/-- The cost of `KerGensW` for the generators `gens` with the action `α`. -/
def kerC (MC : MembershipCode M) (Q : Mat d) {k : ℕ} (gens : List (GL (Fin d) ℤ))
    (α : GL (Fin d) ℤ → Equiv.Perm (Fin k)) : ℕ :=
  HalvingToolsW.KerGensW.time MC d k gens.length (stepIsoL Q) (stepIsoB Q)
      (RadicalRemoval.stabGensAt M gens (combinedPermFun α) (HalvingToolsW.kerPts d k)).length +
    HalvingToolsW.KerGensW.alloc MC d k gens.length (stepIsoL Q) (stepIsoB Q)
      (RadicalRemoval.stabGensAt M gens (combinedPermFun α) (HalvingToolsW.kerPts d k)).length + 20

/-- The cost of `SymListW` for the generators `gens` and the chain `bs`. -/
def symC (MC : MembershipCode M) (CQ : SimpleQuotientRepCode OL)
    (P16 : QuotientSolvableRadicalOracle) (O15 : QuotientSocleOracle)
    (O11 : QuotientChiefSeriesOracle) (O6 : QuotientCentralizerOracle) (Q : Mat d)
    (S : List (GL (Fin d) ℤ)) (gens : List (GL (Fin d) ℤ)) (bs : List Bool) : ℕ :=
  SymListW.time MC CQ d (Lemma10.factorsF P16 O15 O11 O6 S).length (stepIsoL Q)
      (factL P16 O15 O11 O6 S) (Lemma10.lemma10F M P16 O15 O11 O6 OL S).m bs.length gens.length +
    SymListW.alloc MC CQ d (Lemma10.factorsF P16 O15 O11 O6 S).length (factL P16 O15 O11 O6 S)
      (Lemma10.lemma10F M P16 O15 O11 O6 OL S).m bs.length gens.length + 20

/-- The cost of `SummandW` for the matrices `mats` and the equations `eqs` (integral matrices of
isometries; the bit length of the equations). -/
def sumC (CF : FactorCode FO) (Q : Mat d) (mats : List (Mat d)) (eqs : List (Vec d)) : ℕ :=
  SummandW.time CF mats eqs.length (2 ^ stepIsoB Q) (vecsBits eqs) +
    SummandW.alloc CF mats eqs.length (2 ^ stepIsoB Q) (vecsBits eqs) + 20

/-- **The cost of the front of the homogeneous part**: `Tb'`, `B`, `A` and the two dimensions. -/
def homFCost (Q : Mat d) (mats₁ : List (Mat d)) (eqs' : List (Vec d)) : ℕ :=
  eqsC eqs'.length d (vecsBits eqs') +
    centC d eqs'.length (eqsBasis eqs').length mats₁.length
      (vecsBits eqs' + vecsBits (eqsBasis eqs') + 2 * (stepIsoB Q + 1)) +
    algC d mats₁.length (IsoAlg.wordBits d 1 (2 ^ stepIsoB Q) (d * d + 1)) +
    rrC (algBasis mats₁).length (eqsBasis eqs').length d
      (vecsBits (eqsBasis eqs') + matsBits (algBasis mats₁))
      (vecsBits (eqsBasis eqs') + matsBits (algBasis mats₁)) +
    rrC (centBasis eqs' (eqsBasis eqs') mats₁).length (eqsBasis eqs').length d
      (vecsBits (eqsBasis eqs') + matsBits (centBasis eqs' (eqsBasis eqs') mats₁))
      (vecsBits (eqsBasis eqs') + matsBits (centBasis eqs' (eqsBasis eqs') mats₁))

/-- **The cost of the case `J = A`.** -/
def homLeCost (MC : MembershipCode M) (CQ : SimpleQuotientRepCode OL)
    (P16 : QuotientSolvableRadicalOracle) (O15 : QuotientSocleOracle)
    (O11 : QuotientChiefSeriesOracle) (O6 : QuotientCentralizerOracle) (Q : Mat d)
    (S : List (GL (Fin d) ℤ)) (D : HData d) (g₀ : List (GL (Fin d) ℤ)) (mats₁ : List (Mat d))
    (eqs' : List (Vec d)) (tr : List (GL (Fin d) ℤ)) : ℕ :=
  conjC MC Q g₀ (eqsBasis eqs') mats₁ (conjB Q (vecsBits (eqsBasis eqs'))) +
    pairsC (homR3A M g₀ mats₁ eqs').1.length d (stepIsoB Q) +
    symC MC CQ P16 O15 O11 O6 Q S (homR3A M g₀ mats₁ eqs').1 (D.bits ++ [true]) +
    pairsC (homR3A M g₀ mats₁ eqs').2.length d (stepIsoB Q) +
    prodC tr.length (homR3A M g₀ mats₁ eqs').2.length d (stepIsoL Q) + 8

/-- **The cost of `homG1`**: `r₃` on `B`, the chain extended by `false`, `m - m / 2`, the
permutations of `r₃.1` on `Ω₂`, `N₂`, its matrices and `r₃.1` with inverses (and the degree, for
`m - m / 2`). -/
def homG1Cost (MC : MembershipCode M) (CQ : SimpleQuotientRepCode OL)
    (P16 : QuotientSolvableRadicalOracle) (O15 : QuotientSocleOracle)
    (O11 : QuotientChiefSeriesOracle) (O6 : QuotientCentralizerOracle) (Q : Mat d)
    (S : List (GL (Fin d) ℤ)) (D : HData d) (g₀ : List (GL (Fin d) ℤ)) (mats₁ : List (Mat d))
    (eqs' : List (Vec d)) : ℕ :=
  conjC MC Q g₀ (eqsBasis eqs') (centBasis eqs' (eqsBasis eqs') mats₁)
      (conjB Q (vecsBits (eqsBasis eqs') + matsBits (centBasis eqs' (eqsBasis eqs') mats₁))) +
    chainC D.bits.length + 1 +
    symC MC CQ P16 O15 O11 O6 Q S (homR3B M g₀ mats₁ eqs').1 (D.bits ++ [false]) +
    kerC MC Q (homR3B M g₀ mats₁ eqs').1
      (symChain (rho0 M P16 O15 O11 O6 OL S) (D.bits ++ [false])).2 +
    rmC (homN2 M (rho0 M P16 O15 O11 O6 OL S) D g₀ mats₁ eqs').length d +
    pairsC (homR3B M g₀ mats₁ eqs').1.length d (stepIsoB Q) +
    (symChain (rho0 M P16 O15 O11 O6 OL S) D.bits).1

/-- **The cost of `homG2`**: `r₄`, the permutations of `r₄.1` on `Ω₂`, `N₂ ∩ P₂` and `mats₂`. -/
def homG2Cost (MC : MembershipCode M) (CQ : SimpleQuotientRepCode OL)
    (P16 : QuotientSolvableRadicalOracle) (O15 : QuotientSocleOracle)
    (O11 : QuotientChiefSeriesOracle) (O6 : QuotientCentralizerOracle) (Q : Mat d)
    (S : List (GL (Fin d) ℤ)) (D : HData d) (g₀ : List (GL (Fin d) ℤ)) (mats₁ : List (Mat d))
    (eqs' : List (Vec d)) : ℕ :=
  conjC MC Q (homR3B M g₀ mats₁ eqs').1 (eqsBasis eqs')
      ((homN2 M (rho0 M P16 O15 O11 O6 OL S) D g₀ mats₁ eqs').map rm)
      (conjB Q (vecsBits (eqsBasis eqs'))) +
    symC MC CQ P16 O15 O11 O6 Q S (homR4 M (rho0 M P16 O15 O11 O6 OL S) D g₀ mats₁ eqs').1
      (D.bits ++ [false]) +
    kerC MC Q (homR4 M (rho0 M P16 O15 O11 O6 OL S) D g₀ mats₁ eqs').1
      (symChain (rho0 M P16 O15 O11 O6 OL S) (D.bits ++ [false])).2 +
    rmC (homN2b M (rho0 M P16 O15 O11 O6 OL S) D g₀ mats₁ eqs').length d

/-- **The cost of `homG3`**: the transversals with inverses, their products and the summand of
`mats₂`. -/
def homG3Cost (CF : FactorCode FO) (Q : Mat d) (s₀ : SymAct d) (D : HData d)
    (g₀ : List (GL (Fin d) ℤ)) (mats₁ : List (Mat d)) (eqs' : List (Vec d))
    (tr : List (GL (Fin d) ℤ)) : ℕ :=
  pairsC (homR3B M g₀ mats₁ eqs').2.length d (stepIsoB Q) +
    pairsC (homR4 M s₀ D g₀ mats₁ eqs').2.length d (stepIsoB Q) +
    prodC (homR3B M g₀ mats₁ eqs').2.length (homR4 M s₀ D g₀ mats₁ eqs').2.length d
      (stepIsoL Q) +
    prodC tr.length (prodTransversal (homR3B M g₀ mats₁ eqs').2
      (homR4 M s₀ D g₀ mats₁ eqs').2).length d (stepIsoL Q) +
    sumC CF Q (homMats2 M s₀ D g₀ mats₁ eqs') eqs'

/-- **The cost of `homG4`**: the outcome (the generators of `r₄.1` with inverses only for a new
state). -/
def homG4Cost (Q : Mat d) (s₀ : SymAct d) (D : HData d) (g₀ : List (GL (Fin d) ℤ))
    (mats₁ : List (Mat d)) (eqs' : List (Vec d)) : ℕ :=
  if (summandF FO d (homMats2 M s₀ D g₀ mats₁ eqs') eqs').1 = true then 5
  else pairsC (homR4 M s₀ D g₀ mats₁ eqs').1.length d (stepIsoB Q) + 12

/-- **The cost of the case `J = B`.** -/
def homGtCost (MC : MembershipCode M) (CQ : SimpleQuotientRepCode OL) (CF : FactorCode FO)
    (P16 : QuotientSolvableRadicalOracle) (O15 : QuotientSocleOracle)
    (O11 : QuotientChiefSeriesOracle) (O6 : QuotientCentralizerOracle) (Q : Mat d)
    (S : List (GL (Fin d) ℤ)) (D : HData d) (g₀ : List (GL (Fin d) ℤ)) (mats₁ : List (Mat d))
    (eqs' : List (Vec d)) (tr : List (GL (Fin d) ℤ)) : ℕ :=
  homG1Cost MC CQ P16 O15 O11 O6 Q S D g₀ mats₁ eqs' +
    homG2Cost MC CQ P16 O15 O11 O6 Q S D g₀ mats₁ eqs' +
    homG3Cost (M := M) CF Q (rho0 M P16 O15 O11 O6 OL S) D g₀ mats₁ eqs' tr +
    homG4Cost (M := M) (FO := FO) Q (rho0 M P16 O15 O11 O6 OL S) D g₀ mats₁ eqs'

/-- **The cost of the homogeneous part** (the case not taken is not charged). -/
def homCost (MC : MembershipCode M) (CQ : SimpleQuotientRepCode OL) (CF : FactorCode FO)
    (P16 : QuotientSolvableRadicalOracle) (O15 : QuotientSocleOracle)
    (O11 : QuotientChiefSeriesOracle) (O6 : QuotientCentralizerOracle) (Q : Mat d)
    (S : List (GL (Fin d) ℤ)) (D : HData d) (g₀ : List (GL (Fin d) ℤ)) (mats₁ : List (Mat d))
    (eqs' : List (Vec d)) (tr : List (GL (Fin d) ℤ)) : ℕ :=
  homFCost Q mats₁ eqs' +
    (if resRank (eqsBasis eqs') (algBasis mats₁) ≤
        resRank (eqsBasis eqs') (centBasis eqs' (eqsBasis eqs') mats₁)
      then homLeCost MC CQ P16 O15 O11 O6 Q S D g₀ mats₁ eqs' tr
      else homGtCost MC CQ CF P16 O15 O11 O6 Q S D g₀ mats₁ eqs' tr) + 4

end Costs

/-! ### The program -/

section Codes

variable (MC : MembershipCode M) (CQ : SimpleQuotientRepCode OL) (CF : FactorCode FO)

/-- **The front of the homogeneous part**: `Tb'`, `B = End_A(T')`, `A`, and the dimensions of
their restrictions to `T'`. -/
def homF : Code .standard (nn MC CQ CF + 19) := ram[
  ⟪eqsCall MC CQ CF psum pTb2⟫; ⟪centCall MC CQ CF⟫; ⟪algCall MC CQ CF⟫;
  ⟪rrCall MC CQ CF pAb rk1⟫; ⟪rrCall MC CQ CF pBb rk2⟫ ]

/-- **The case `J = A`**: `r₃ = C(A)`, and the new state on `Ω₁`. -/
def homLe : Code .standard (nn MC CQ CF + 19) := ram[
  ⟪conjCall MC CQ CF pg2p pmats pTb2 pr3a pr3b⟫; ⟪pairsCall MC CQ CF pr3a pr3p⟫;
  ⟪symCall MC CQ CF pr3a pchT nb1 psym3⟫; ⟪pairsCall MC CQ CF pr3b pr3bp⟫;
  ⟪prodCall MC CQ CF ptr pr3bp oT⟫;
  m ← mh; pgl ← pr3a; pgp ← pr3p; pperm ← psym3; pbits ← pchT; nbits ← nb1; peqs ← psum;
  tag ← one ]

/-- **The case `J = B`, part 1**: `r₃ = C(B)`, the chain extended by `false`, `m - m / 2`, the
permutations of `r₃.1` on `Ω₂`, `N₂`, its matrices, `r₃.1` with inverses. -/
def homG1 : Code .standard (nn MC CQ CF + 19) := ram[
  ⟪conjCall MC CQ CF pg2p pBb pTb2 pr3a pr3b⟫; ⟪chainCall MC CQ CF zero pchF⟫;
  mh2 ← m - mh;
  ⟪symCall MC CQ CF pr3a pchF nb1 psym3⟫; ⟪kerCall MC CQ CF pr3a psym3 mh2 pn2⟫;
  ⟪rmCall MC CQ CF pn2 pn2m⟫; ⟪pairsCall MC CQ CF pr3a pr3p⟫ ]

/-- **The case `J = B`, part 2**: `r₄`, the permutations of `r₄.1` on `Ω₂`, `N₂ ∩ P₂` and
`mats₂`. -/
def homG2 : Code .standard (nn MC CQ CF + 19) := ram[
  ⟪conjCall MC CQ CF pr3p pn2m pTb2 pr4a pr4b⟫; ⟪symCall MC CQ CF pr4a pchF nb1 psym4⟫;
  ⟪kerCall MC CQ CF pr4a psym4 mh2 pn2b⟫; ⟪rmCall MC CQ CF pn2b pmats2⟫ ]

/-- **The case `J = B`, part 3**: the transversals with inverses, their products, and the summand
of `mats₂`. -/
def homG3 : Code .standard (nn MC CQ CF + 19) := ram[
  ⟪pairsCall MC CQ CF pr3b pr3bp⟫; ⟪pairsCall MC CQ CF pr4b pr4bp⟫;
  ⟪prodCall MC CQ CF pr3bp pr4bp pp⟫; ⟪prodCall MC CQ CF ptr pp oT⟫;
  ⟪sumCall MC CQ CF pmats2 psum stag2 psum2⟫ ]

/-- **The case `J = B`, part 4**: a balanced sum, or the new state on `Ω₂`. -/
def homG4 : Code .standard (nn MC CQ CF + 19) := ram[
  if stag2 = one then [ oH ← pr4a; oS ← psum2; tag ← zero ]
  else [ ⟪pairsCall MC CQ CF pr4a pr4p⟫; m ← mh2; pgl ← pr4a; pgp ← pr4p; pperm ← psym4;
    pbits ← pchF; nbits ← nb1; peqs ← psum2; tag ← one ] ]

/-- **The case `J = B`.** -/
def homGt : Code .standard (nn MC CQ CF + 19) := ram[
  ⟪homG1 MC CQ CF⟫; ⟪homG2 MC CQ CF⟫; ⟪homG3 MC CQ CF⟫; ⟪homG4 MC CQ CF⟫ ]

/-- **The homogeneous part of the halving step** (`homStepD`). -/
def hom : Code .standard (nn MC CQ CF + 19) := ram[
  ⟪homF MC CQ CF⟫; if rk2 < rk1 then [ ⟪homGt MC CQ CF⟫ ] else [ ⟪homLe MC CQ CF⟫ ] ]

end Codes

end StepW

end SingleExponentialLIP.WordRAM.Lemma16W
