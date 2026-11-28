import SingleExponentialLIP.Cost.Lemma16TimeStepF
import SingleExponentialLIP.Cost.Lemma16TimePolyB2

/-!
# Lemma 16 on the word RAM: the halving step at uniform arguments

The instruction bound `StepW.stepTime MC CQ CF P16 O15 O11 O6 w Q S D` of the halving-step code
`stepCode MC CQ CF` of Lemma 16 (Lemma 14 of *Lattice Isomorphism in Single-Exponential Time via the
Geometry of Shortest Vectors*, Section 5.1; `WordRAM/Linear/Lemma16WStep8.lean`) is the sum of the
front, the summand, and on a balanced selection the balanced tail, on a large summand the products
of the transversals and the homogeneous part. This file bounds it, at every state of Lemma 16's loop
that occurs (`StateFacts`, `Cost/Lemma16Time.lean`) with at least two symbols, by
`stepU MC CQ CF K C d (matBits Q) |S|`, a function of the dimension, the bits of the Gram matrix and
the number of generators only (`stepTime_le_stepU`); `Cost/Lemma16TimeStep2.lean` shows that `stepU`
is polynomial in `2^d (d + |S| + matBits Q + 1)` (`stepU_polyB`). No numbered statement of the paper
is proved here.

## The uniform arguments

At a state that occurs, for `Q` positive definite with isometric `S` (`Cost/Lemma16TimeStepF.lean`
for the general facts): every orbit list and transversal of the step has at most
`uT C d = 2^{cOf C · d}` elements (each is a factor of the step's transversal, which has at most
that many, `length_stepTr_le`); stabilizers and kernels of isometries have at most `uG d = 2 d²`
generators, the state at most `3^d · 3^d`; pointwise stabilizers in the combined action at most
`(3^d + 17 d)²`; at most `17 d` symbols and `17 d + 1` halvings; at most `uE d` equations of
`uEB d bq` bits, bases of `T` of at most `d` vectors of `uSB d bq` bits; the algebra basis and the
basis of `End_A(T)` at most `d²` matrices of `uAB d bq` and `uCB d bq` bits; Lemma 10's socle
factors at most `3^d · 3^d` lists of at most `facB K d s` generators; Lemma 15's summand
parameters as in `summandParams_le`.

## Main results

* The uniform bounds `costAU`, `costBU`, `costCU`, `sumU`, `conjU`, `symU`, `kerU`, `balU`, `homFU`,
  `homLeU`, `homG1U`, …, `homG4U`, `homU`, **`stepU`**.
* `costA_le`, `costB_le`, `costC_le`, `sumC_le`, `conjC_le`, `symC_le`, `kerC_le`, `homFCost_le`,
  `homLeCost_le`, `homG1Cost_le`, …, `homG4Cost_le`, `homCost_le`, `balTail_le`,
  **`stepTime_le_stepU`**.
* The transversal of the step: `stepTr_homStepD`, `length_le_stepTr_homStepD`, `front_orbits_le`.
-/

namespace SingleExponentialLIP.WordRAM.Lemma16Time

open Algorithm Algorithm.Isotypic Algorithm.BalancedSplitF Algorithm.PairStabilizer Lemma16W
  Lemma16W.StepW PointFilterW.Heights

variable {M : MembershipOracle} {FO : FactorOracle} {P16 : QuotientSolvableRadicalOracle}
  {O15 : QuotientSocleOracle} {O11 : QuotientChiefSeriesOracle} {O6 : QuotientCentralizerOracle}
  {OL : SimpleQuotientRepOracle} {d' : ℕ}

/-! ### The uniform arguments -/

/-- Orbit lists and transversals of a halving step: at most `2^{cOf C · d}`. -/
abbrev uT (C d : ℕ) : ℕ := 2 ^ (cOf C * d)

/-- Generators of a stabilizer or a kernel of isometries: at most `2 d²`. -/
abbrev uG (d : ℕ) : ℕ := 2 * (d * d)

/-- Generators of a state: at most `3^d · 3^d`. -/
abbrev uG0 (d : ℕ) : ℕ := 3 ^ d * 3 ^ d

/-- Generators of a pointwise stabilizer in the combined action: at most `(3^d + 17 d)²`. -/
abbrev uKS (d : ℕ) : ℕ := (3 ^ d + 17 * d) * (3 ^ d + 17 * d)

/-- Equations of `T` (and of the restricted `T'`): at most `2 d (17 d + 1) + d`. -/
abbrev uE (d : ℕ) : ℕ := 2 * d * (17 * d + 1) + d

/-- The bits of the entries of isometries. -/
abbrev uI (d bq : ℕ) : ℕ := IntBoundW.isoBits d bq

/-- The digits of the entries of isometries. -/
abbrev uL (d bq : ℕ) : ℕ := VecTransporterW.isoL d bq

/-- The bits of the equations. -/
abbrev uEB (d bq : ℕ) : ℕ := 2 * rowB d bq

/-- The bits of the bases of `T` and of the balanced subspaces. -/
abbrev uSB (d bq : ℕ) : ℕ := 2 * BSBounds.bsS1 d (rowB d bq)

/-- The bits of the algebra basis. -/
abbrev uAB (d bq : ℕ) : ℕ := IsoAlg.wordBits d 1 (2 ^ uI d bq) (d * d + 1) + 2

/-- The bits of the basis of `End_A(T)`. -/
abbrev uCB (d bq : ℕ) : ℕ :=
  2 * BSBounds.bsS1 (d * d) (HalvingToolsW.centBits d (uEB d bq + uSB d bq + 2 * (uI d bq + 1)))

/-- The orbit bit bound of a conjugation search (`StepW.conjB` at `I = stepIsoB Q`). -/
abbrev uConjB (d I β : ℕ) : ℕ :=
  HalvingToolsW.conjBits d (HalvingToolsW.conjBits d (2 * (I + 1) + β)) + (2 * (I + 1) + β)

/-- The orbit bit bound of the balanced tail (`BalTailW.betaO` at `bq = matBits Q`). -/
abbrev uBetaO (d bq βS : ℕ) : ℕ :=
  4 * (βS + 2 * (IntBoundW.isoBits d bq + 1)) * d + 2 * (IntBoundW.isoBits d bq + 1) + 3

/-! ### The front -/

/-- **Stage A of the front at uniform arguments.** -/
def costAU (MC : MembershipCode M) (C d bq : ℕ) : ℕ :=
  (FinsetLowW.time (17 * d) + FinsetLowW.alloc (17 * d) + 20) +
  (HalvingToolsW.StabFinsetW.time MC d (uL d bq) (uG0 d) (17 * d) (uT C d) +
    HalvingToolsW.StabFinsetW.alloc MC d (uL d bq) (uG0 d) (17 * d) (uT C d) + 20) +
  (HalvingToolsW.KerGensW.time MC d (17 * d) (uG0 d) (uL d bq) (uI d bq) (uKS d) +
    HalvingToolsW.KerGensW.alloc MC d (17 * d) (uG0 d) (uL d bq) (uI d bq) (uKS d) + 20) +
  (RmListW.time (uG d) d + RmListW.alloc (uG d) d + 20) + 3

/-- **Stage A of the front** at a state with at most `17 d` symbols, at most `3^d · 3^d`
generators, an orbit list of at most `2^{cOf C · d}` sets and isometric generators. -/
theorem costA_le (MC : MembershipCode M) {C d : ℕ} {Q : Matrix (Fin d) (Fin d) ℚ}
    (hQ : Q.PosDef) (s₀ : SymAct d) (D : HData d) (hiso : ∀ g ∈ D.gens, IsQIsometry Q g)
    (hm : (symChain s₀ D.bits).1 ≤ 17 * d) (hg : D.gens.length ≤ 3 ^ d * 3 ^ d)
    (horb : (stabF M D.gens (finsetAct (symChain s₀ D.bits).2) (fun a b => decide (a = b))
      (lowList (symChain s₀ D.bits).1).toFinset).2.length ≤ 2 ^ (cOf C * d)) :
    costA MC Q s₀ D ≤ costAU MC C d (matBits Q) := by
  have h₁ := length_orbit_eq_stabF M D.gens (finsetAct (symChain s₀ D.bits).2)
    (fun a b => decide (a = b)) (lowList (symChain s₀ D.bits).1).toFinset
  have h₂ := length_stabGensAt_combined_le M D.gens (symChain s₀ D.bits).2
    (HalvingToolsW.kerPts d (symChain s₀ D.bits).1) hm
  have h₃ := length_kerGensF_le M hQ hiso (symChain s₀ D.bits).2
  have h₄ := h₁.trans_le horb
  unfold costA costAU
  gcongr

/-! ### Monotonicity of the wrappers of the step -/

/-- `StepW.pairsC` is monotone. -/
@[gcongr] theorem pairsC_mono {s s' d d' b b' : ℕ} (hs : s ≤ s') (hd : d ≤ d') (hb : b ≤ b') :
    pairsC s d b ≤ pairsC s' d' b' := by
  unfold pairsC; gcongr

/-- `StepW.prodC` is monotone. -/
@[gcongr] theorem prodC_mono {n₁ n₁' n₂ n₂' d d' L L' : ℕ} (h₁ : n₁ ≤ n₁') (h₂ : n₂ ≤ n₂')
    (hd : d ≤ d') (hL : L ≤ L') : prodC n₁ n₂ d L ≤ prodC n₁' n₂' d' L' := by
  unfold prodC; gcongr

/-- `StepW.chainC` is monotone. -/
@[gcongr] theorem chainC_mono {n n' : ℕ} (hn : n ≤ n') : chainC n ≤ chainC n' := by
  unfold chainC; gcongr

/-- `StepW.rmC` is monotone. -/
@[gcongr] theorem rmC_mono {n n' d d' : ℕ} (hn : n ≤ n') (hd : d ≤ d') : rmC n d ≤ rmC n' d' := by
  unfold rmC; gcongr

/-- `StepW.eqsC` is monotone. -/
@[gcongr] theorem eqsC_mono {n n' d d' b b' : ℕ} (hn : n ≤ n') (hd : d ≤ d') (hb : b ≤ b') :
    eqsC n d b ≤ eqsC n' d' b' := by
  unfold eqsC; gcongr

/-- `StepW.centC` is monotone. -/
@[gcongr] theorem centC_mono {d d' ne ne' nt nt' nm nm' β β' : ℕ} (hd : d ≤ d') (he : ne ≤ ne')
    (ht : nt ≤ nt') (hm : nm ≤ nm') (hβ : β ≤ β') :
    centC d ne nt nm β ≤ centC d' ne' nt' nm' β' := by
  unfold centC; gcongr

/-- `StepW.algC` is monotone. -/
@[gcongr] theorem algC_mono {d d' n n' b b' : ℕ} (hd : d ≤ d') (hn : n ≤ n') (hb : b ≤ b') :
    algC d n b ≤ algC d' n' b' := by
  unfold algC; gcongr

/-- `StepW.rrC` is monotone. -/
@[gcongr] theorem rrC_mono {n n' nT nT' d d' β β' ℓ ℓ' : ℕ} (hn : n ≤ n') (hT : nT ≤ nT')
    (hd : d ≤ d') (hβ : β ≤ β') (hℓ : ℓ ≤ ℓ') : rrC n nT d β ℓ ≤ rrC n' nT' d' β' ℓ' := by
  unfold rrC; gcongr

/-- **Stage B of the front at uniform arguments.** -/
def costBU (MC : MembershipCode M) (C d bq : ℕ) : ℕ :=
  (HalvingToolsW.EqsBasisW.time (uE d) d (uEB d bq) +
    HalvingToolsW.EqsBasisW.alloc (uE d) d (uEB d bq) + 20) +
  (RadicalRemovalW.GLPairsOfW.time (uG d) d (uI d bq) +
    RadicalRemovalW.GLPairsOfW.alloc (uG d) d (uI d bq) + 20) +
  (HalvingToolsW.StabConjW.time MC d (uConjB d (uI d bq) (uSB d bq)) (uL d bq) (uG d) d (uG d)
      (uT C d) +
    HalvingToolsW.StabConjW.alloc MC d (uConjB d (uI d bq) (uSB d bq)) (uL d bq) (uG d) d (uG d)
      (uT C d) + 20)

/-- **Stage C of the front at uniform arguments.** -/
def costCU (MC : MembershipCode M) (CQ : SimpleQuotientRepCode OL)
    (K : Lemma10W.Codes M P16 O15 O11 O6 OL) (d bq s : ℕ) : ℕ :=
  (ChainExtW.time (17 * d + 1) + (17 * d + 1) + 1 + 20) + 2 +
  (SymListW.time MC CQ d (uG0 d) (uL d bq) (PointFilterClosed.facB K d s) (17 * d) (17 * d + 2)
      (uG d) +
    SymListW.alloc MC CQ d (uG0 d) (PointFilterClosed.facB K d s) (17 * d) (17 * d + 2) (uG d) +
      20) +
  (HalvingToolsW.KerGensW.time MC d (17 * d) (uG d) (uL d bq) (uI d bq) (uKS d) +
    HalvingToolsW.KerGensW.alloc MC d (17 * d) (uG d) (uL d bq) (uI d bq) (uKS d) + 20) +
  (RmListW.time (uG d) d + RmListW.alloc (uG d) d + 20) +
  (RadicalRemovalW.GLPairsOfW.time (uG d) d (uI d bq) +
    RadicalRemovalW.GLPairsOfW.alloc (uG d) d (uI d bq) + 20) +
  17 * d

/-- **The summand at uniform arguments** (`sumC`, Lemma 15's isotypic summands and the dichotomy
of the dimensions), for integral matrices of isometries: the parameters of `summandParams_le`. -/
def sumU (CF : FactorCode FO) (d bq : ℕ) : ℕ :=
  (IsoCenterGenW.time d (uG d) (d * d) (d * d) (2 ^ BSBounds.bsK1 d (uI d bq)) 1 (2 ^ uI d bq) +
      IsoMinpolyZW.time d (IsoAlg.wordBits d (2 ^ BSBounds.bsK1 d (uI d bq))
        (2 ^ BSBounds.bsZ1 d (uI d bq)) d) +
      citedPolyBound CF.c (facSize d (uI d bq)) + 40) +
    DimsW.time d (uE d) d (citedPolyBound CF.c (facSize d (uI d bq)))
      (IsoSum.sumBits d (2 ^ BSBounds.bsK1 d (uI d bq)) (2 ^ BSBounds.bsZ1 d (uI d bq))
        (citedPolyBound CF.c (facSize d (uI d bq))))
      (uEB d bq)
      (IsoAlg.wordBits d
        ((2 ^ BSBounds.bsK1 d (uI d bq)) ^ citedPolyBound CF.c (facSize d (uI d bq)))
        (IsoSum.evalNum d (2 ^ BSBounds.bsK1 d (uI d bq)) (2 ^ BSBounds.bsZ1 d (uI d bq))
          (citedPolyBound CF.c (facSize d (uI d bq)))) d) +
    PickW.time d + FlagsW.time d +
    HalvingToolsW.SumEqsBasisW.time d (uE d) d (citedPolyBound CF.c (facSize d (uI d bq)))
      (IsoSum.sumBits d (2 ^ BSBounds.bsK1 d (uI d bq)) (2 ^ BSBounds.bsZ1 d (uI d bq))
        (citedPolyBound CF.c (facSize d (uI d bq))))
      (uEB d bq)
      (IsoAlg.wordBits d
        ((2 ^ BSBounds.bsK1 d (uI d bq)) ^ citedPolyBound CF.c (facSize d (uI d bq)))
        (IsoSum.evalNum d (2 ^ BSBounds.bsK1 d (uI d bq)) (2 ^ BSBounds.bsZ1 d (uI d bq))
          (citedPolyBound CF.c (facSize d (uI d bq)))) d) +
    HalvingToolsW.IsoSumMatW.time d d (citedPolyBound CF.c (facSize d (uI d bq)))
      (IsoSum.sumBits d (2 ^ BSBounds.bsK1 d (uI d bq)) (2 ^ BSBounds.bsZ1 d (uI d bq))
        (citedPolyBound CF.c (facSize d (uI d bq))))
      (IsoAlg.wordBits d
        ((2 ^ BSBounds.bsK1 d (uI d bq)) ^ citedPolyBound CF.c (facSize d (uI d bq)))
        (IsoSum.evalNum d (2 ^ BSBounds.bsK1 d (uI d bq)) (2 ^ BSBounds.bsZ1 d (uI d bq))
          (citedPolyBound CF.c (facSize d (uI d bq)))) d) +
    HalvingToolsW.AppendRowsW.time (uE d) d + 120 +
  ((IsoCenterGenW.alloc d (uG d) (d * d) (d * d) (2 ^ BSBounds.bsK1 d (uI d bq)) 1 (2 ^ uI d bq) +
      IsoMinpolyZW.alloc d (IsoAlg.wordBits d (2 ^ BSBounds.bsK1 d (uI d bq))
        (2 ^ BSBounds.bsZ1 d (uI d bq)) d) +
      citedPolyBound CF.c (facSize d (uI d bq))) +
    DimsW.alloc d (uE d) d (citedPolyBound CF.c (facSize d (uI d bq)))
      (IsoSum.sumBits d (2 ^ BSBounds.bsK1 d (uI d bq)) (2 ^ BSBounds.bsZ1 d (uI d bq))
        (citedPolyBound CF.c (facSize d (uI d bq))))
      (uEB d bq)
      (IsoAlg.wordBits d
        ((2 ^ BSBounds.bsK1 d (uI d bq)) ^ citedPolyBound CF.c (facSize d (uI d bq)))
        (IsoSum.evalNum d (2 ^ BSBounds.bsK1 d (uI d bq)) (2 ^ BSBounds.bsZ1 d (uI d bq))
          (citedPolyBound CF.c (facSize d (uI d bq)))) d) +
    3 * ((d + 1) * (d + 1)) + d +
    HalvingToolsW.SumEqsBasisW.alloc d (uE d) d (citedPolyBound CF.c (facSize d (uI d bq)))
      (IsoSum.sumBits d (2 ^ BSBounds.bsK1 d (uI d bq)) (2 ^ BSBounds.bsZ1 d (uI d bq))
        (citedPolyBound CF.c (facSize d (uI d bq))))
      (uEB d bq)
      (IsoAlg.wordBits d
        ((2 ^ BSBounds.bsK1 d (uI d bq)) ^ citedPolyBound CF.c (facSize d (uI d bq)))
        (IsoSum.evalNum d (2 ^ BSBounds.bsK1 d (uI d bq)) (2 ^ BSBounds.bsZ1 d (uI d bq))
          (citedPolyBound CF.c (facSize d (uI d bq)))) d) +
    HalvingToolsW.IsoSumMatW.alloc d d (citedPolyBound CF.c (facSize d (uI d bq)))
      (IsoSum.sumBits d (2 ^ BSBounds.bsK1 d (uI d bq)) (2 ^ BSBounds.bsZ1 d (uI d bq))
        (citedPolyBound CF.c (facSize d (uI d bq))))
      (IsoAlg.wordBits d
        ((2 ^ BSBounds.bsK1 d (uI d bq)) ^ citedPolyBound CF.c (facSize d (uI d bq)))
        (IsoSum.evalNum d (2 ^ BSBounds.bsK1 d (uI d bq)) (2 ^ BSBounds.bsZ1 d (uI d bq))
          (citedPolyBound CF.c (facSize d (uI d bq)))) d) +
    HalvingToolsW.AppendRowsW.alloc (uE d) d) + 20

/-- **The summand** of integral matrices of isometries (entries at most `2^{isoB}`), with at most
`2 d²` matrices and at most `uE d` equations of at most `uEB d bq` bits. -/
theorem sumC_le (CF : FactorCode FO) {d : ℕ} {Q : Matrix (Fin d) (Fin d) ℚ}
    {mats : List (Mat d)} {eqs : List (Vec d)}
    (hint : ∀ X ∈ mats, IsoAlg.Scaled X 1 (2 ^ stepIsoB Q)) (hlen : mats.length ≤ uG d)
    (hE : eqs.length ≤ uE d) (hEB : vecsBits eqs ≤ uEB d (matBits Q)) :
    sumC CF Q mats eqs ≤ sumU CF d (matBits Q) := by
  obtain ⟨hcb, hcd, hzn, hnf, hfb⟩ := summandParams_le FO CF hint
  have hab := length_algBasis_le mats
  unfold sumC sumU SummandW.time SummandW.alloc IsotypicW.frontTime IsotypicW.frontAlloc
    Lemma16W.nFac Lemma16W.nSum Lemma16W.bSum1 Lemma16W.bpSum Lemma16W.deSum Lemma16W.neSum
    Lemma16W.nFac IsotypicW.bz IsotypicW.bSum
  generalize IsoSum.cenDen mats 1 = Dc at hcd ⊢
  generalize IsoSum.zNum mats 1 (2 ^ stepIsoB Q) = Zn at hzn ⊢
  generalize IsotypicW.facBound CF mats = Fb at hfb ⊢
  generalize (minpolyFactors FO (centerGen mats)).length = nf at hnf ⊢
  generalize (algBasis mats).length = na at hab ⊢
  generalize (centerBasis mats).length = nc at hcb ⊢
  generalize mats.length = nm at hlen ⊢
  generalize eqs.length = ne at hE ⊢
  generalize vecsBits eqs = be at hEB ⊢
  have h2 : 1 ≤ 2 ^ BSBounds.bsK1 d (uI d (matBits Q)) := Nat.one_le_two_pow
  gcongr

/-! ### Helpers -/

/-- `bsS1` is monotone. -/
@[gcongr] theorem bsS1_le_bsS1 {w w' R R' : ℕ} (hw : w ≤ w') (hR : R ≤ R') :
    BSBounds.bsS1 w R ≤ BSBounds.bsS1 w' R' := by
  unfold BSBounds.bsS1
  gcongr
  exact BSBounds.sebExp_mono hw (Nat.mul_le_mul (Nat.succ_le_succ hw) hR)

/-- The orbit bit bound of a conjugation search at uniform arguments. -/
theorem conjB_le {d : ℕ} (Q : Mat d) {β β' : ℕ} (h : β ≤ β') :
    conjB Q β ≤ uConjB d (uI d (matBits Q)) β' := by
  unfold conjB uConjB
  gcongr

/-- The orbit bit bound of the balanced tail at uniform arguments. -/
theorem betaO_le {d : ℕ} (Q : Mat d) {β β' : ℕ} (h : β ≤ β') :
    BalTailW.betaO Q β ≤ uBetaO d (matBits Q) β' := by
  unfold BalTailW.betaO uBetaO
  gcongr

/-- The matrices of isometries are integral with entries at most `2^{isoB}`. -/
theorem scaled_map_rm {d : ℕ} {Q : Mat d} (hQ : Q.PosDef) {gens : List (GL (Fin d) ℤ)}
    (h : ∀ g ∈ gens, IsQIsometry Q g) : ∀ X ∈ gens.map rm, IsoAlg.Scaled X 1 (2 ^ stepIsoB Q) := by
  intro X hX
  obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hX
  exact scaled_rm (iso_entries hQ (h g hg))

/-- The entries of integral matrices with entries at most `2^I` have at most `2 (I + 1)` bits. -/
theorem ratBits_le_of_scaled {d : ℕ} {mats : List (Mat d)} {I : ℕ}
    (h : ∀ X ∈ mats, IsoAlg.Scaled X 1 (2 ^ I)) :
    ∀ X ∈ mats, ∀ i j, ratBits (X i j) ≤ 2 * (I + 1) := by
  intro X hX i j
  obtain ⟨z, hz, hzN⟩ := h X hX i j
  have hz' : X i j = (z : ℚ) := by
    rw [← hz]
    push_cast
    ring
  rw [hz']
  have := ratBits_intCast_le_of_le_two_pow hzN
  omega

/-- The components of the front (by definition). -/
theorem frontF_fst_eq (s₀ : SymAct d') (D : HData d') :
    (frontF M s₀ D).1 = stabF M D.gens (finsetAct (symChain s₀ D.bits).2)
      (fun a b => decide (a = b)) (lowList (symChain s₀ D.bits).1).toFinset :=
  rfl

/-- The components of the front (by definition). -/
theorem frontF_snd_fst_eq (s₀ : SymAct d') (D : HData d') :
    (frontF M s₀ D).2.1 = stabF M (frontF M s₀ D).1.1 conjAct (agreeB (eqsBasis D.eqs))
      ((kerGensF M D.gens (symChain s₀ D.bits).2).map rm) :=
  rfl

/-- The components of the front (by definition). -/
theorem frontF_snd_snd_eq (s₀ : SymAct d') (D : HData d') :
    (frontF M s₀ D).2.2 = (kerGensF M (frontF M s₀ D).2.1.1
      (restrictSym (lowList (symChain s₀ D.bits).1) (nodup_lowList _) (symChain s₀ D.bits).2)).map
        rm :=
  rfl

/-! ### Stages B and C of the front -/

/-- **Stage B of the front** at a state with isometric generators, at most `uE d` equations of
heights at most `rowB d (matBits Q)` and an orbit list of `r₂` of at most `2^{cOf C · d}`
elements. -/
theorem costB_le (MC : MembershipCode M) {C d : ℕ} {Q : Mat d} (hQ : Q.PosDef) (s₀ : SymAct d)
    (D : HData d) (hiso : ∀ g ∈ D.gens, IsQIsometry Q g) (hE : D.eqs.length ≤ uE d)
    (hR : BSBounds.RowsLe (rowB d (matBits Q)) D.eqs)
    (horb : (frontF M s₀ D).2.1.2.length ≤ uT C d) :
    costB MC Q s₀ D ≤ costBU MC C d (matBits Q) := by
  have hEB := vecsBits_le_of_rowsLe hR
  have hSB := vecsBits_eqsBasis_le hR
  have hTb := length_eqsBasis_le D.eqs
  have h₁ : (frontF M s₀ D).1.1.length ≤ uG d := by
    rw [frontF_fst_eq]
    exact length_stabF_fst_le M hQ hiso _ _ _
  have h₂ : ((kerGensF M D.gens (symChain s₀ D.bits).2).map rm).length ≤ uG d := by
    rw [List.length_map]
    exact length_kerGensF_le M hQ hiso _
  have h₃ : (actOrbit (HalvingToolsW.encAct (frontF M s₀ D).1.1 conjAct
      (N := (frontF M s₀ D).1.1.length)) (agreeB (eqsBasis D.eqs))
      (HalvingToolsW.encGens (frontF M s₀ D).1.1.length)
      ((kerGensF M D.gens (symChain s₀ D.bits).2).map rm) (orbitFuel d)).length ≤ uT C d := by
    rw [length_orbit_eq_stabF M, ← frontF_snd_fst_eq]
    exact horb
  have h₄ := conjB_le Q hSB
  unfold costB costBU
  gcongr

/-- **Stage C of the front** at a state meeting `StateFacts`. -/
theorem costC_le (MC : MembershipCode M) (CQ : SimpleQuotientRepCode OL)
    (K : Lemma10W.Codes M P16 O15 O11 O6 OL) {d : ℕ} {Q : Mat d} (hQ : Q.PosDef)
    {S : List (GL (Fin d) ℤ)} {D : HData d} (st : StateFacts M P16 O15 O11 O6 OL Q S D) :
    costC MC CQ P16 O15 O11 O6 Q S D ≤ costCU MC CQ K d (matBits Q) S.length := by
  have hiso₀ : ∀ g ∈ D.gens, IsQIsometry Q g := st.inv.iso
  have hiso₁ : ∀ g ∈ (frontF M (rho0 M P16 O15 O11 O6 OL S) D).1.1, IsQIsometry Q g := by
    rw [frontF_fst_eq]
    exact stabF_iso M hQ hiso₀ _ _ _
  have hiso₂ : ∀ g ∈ (frontF M (rho0 M P16 O15 O11 O6 OL S) D).2.1.1, IsQIsometry Q g := by
    rw [frontF_snd_fst_eq]
    exact stabF_iso M hQ hiso₁ _ _ _
  have h₁ : (frontF M (rho0 M P16 O15 O11 O6 OL S) D).2.1.1.length ≤ uG d := by
    rw [frontF_snd_fst_eq]
    exact length_stabF_fst_le M hQ hiso₁ _ _ _
  have hm := st.m_le_mul
  have hm₀ := st.m₀_le
  have hb := st.bits_le
  have hbl : D.bits.length ≤ 17 * d + 1 := by omega
  have hbl' : (D.bits ++ [true]).length ≤ 17 * d + 2 := by
    rw [List.length_append, List.length_singleton]
    omega
  have hmt : (symChain (rho0 M P16 O15 O11 O6 OL S) (D.bits ++ [true])).1 ≤ 17 * d := by
    rw [symChain_true_fst]
    omega
  have hks := length_stabGensAt_combined_le M (frontF M (rho0 M P16 O15 O11 O6 OL S) D).2.1.1
    (symChain (rho0 M P16 O15 O11 O6 OL S) (D.bits ++ [true])).2
    (HalvingToolsW.kerPts d (symChain (rho0 M P16 O15 O11 O6 OL S) (D.bits ++ [true])).1) hmt
  have hkg := length_kerGensF_le M hQ hiso₂
    (symChain (rho0 M P16 O15 O11 O6 OL S) (D.bits ++ [true])).2
  have hfac : (Lemma10.factorsF P16 O15 O11 O6 S).length ≤ uG0 d := Lemma10W.length_TsF_le S
  have hfl : factL P16 O15 O11 O6 S ≤ PointFilterClosed.facB K d S.length :=
    PointFilterClosed.facL_le K S
  unfold costC costCU
  gcongr

/-! ### The calls of the homogeneous part -/

/-- `conjC` at uniform arguments. -/
def conjU (MC : MembershipCode M) (d bq β n nT nX ℓ : ℕ) : ℕ :=
  HalvingToolsW.StabConjW.time MC d (uConjB d (uI d bq) β) (uL d bq) n nT nX ℓ +
    HalvingToolsW.StabConjW.alloc MC d (uConjB d (uI d bq) β) (uL d bq) n nT nX ℓ + 20

/-- **A conjugation search** at uniform arguments. -/
theorem conjC_le (MC : MembershipCode M) {d : ℕ} (Q : Mat d) (gens : List (GL (Fin d) ℤ))
    (Tb : List (Vec d)) (Xs : List (Mat d)) {β β' n nT nX ℓ : ℕ} (hβ : β ≤ β')
    (hn : gens.length ≤ n) (hT : Tb.length ≤ nT) (hX : Xs.length ≤ nX)
    (horb : (stabF M gens conjAct (agreeB Tb) Xs).2.length ≤ ℓ) :
    conjC MC Q gens Tb Xs (conjB Q β) ≤ conjU MC d (matBits Q) β' n nT nX ℓ := by
  have h₁ := (length_orbit_eq_stabF M gens conjAct (agreeB Tb) Xs).trans_le horb
  have h₂ := conjB_le Q hβ
  unfold conjC conjU
  gcongr

/-- `symC` at uniform arguments. -/
def symU (MC : MembershipCode M) (CQ : SimpleQuotientRepCode OL)
    (K : Lemma10W.Codes M P16 O15 O11 O6 OL) (d bq s nb n : ℕ) : ℕ :=
  SymListW.time MC CQ d (uG0 d) (uL d bq) (PointFilterClosed.facB K d s) (17 * d) nb n +
    SymListW.alloc MC CQ d (uG0 d) (PointFilterClosed.facB K d s) (17 * d) nb n + 20

/-- **The permutations of a list on the symbols** at uniform arguments (Lemma 10's data). -/
theorem symC_le (MC : MembershipCode M) (CQ : SimpleQuotientRepCode OL)
    (K : Lemma10W.Codes M P16 O15 O11 O6 OL) {d : ℕ} (Q : Mat d) (S : List (GL (Fin d) ℤ))
    (gens : List (GL (Fin d) ℤ)) (bs : List Bool) {nb n : ℕ}
    (hm₀ : (Lemma10.lemma10F M P16 O15 O11 O6 OL S).m ≤ 17 * d) (hb : bs.length ≤ nb)
    (hn : gens.length ≤ n) :
    symC MC CQ P16 O15 O11 O6 Q S gens bs ≤ symU MC CQ K d (matBits Q) S.length nb n := by
  have hfac : (Lemma10.factorsF P16 O15 O11 O6 S).length ≤ uG0 d := Lemma10W.length_TsF_le S
  have hfl : factL P16 O15 O11 O6 S ≤ PointFilterClosed.facB K d S.length :=
    PointFilterClosed.facL_le K S
  unfold symC symU
  gcongr

/-- `kerC` at uniform arguments. -/
def kerU (MC : MembershipCode M) (d bq k n : ℕ) : ℕ :=
  HalvingToolsW.KerGensW.time MC d k n (uL d bq) (uI d bq) (uKS d) +
    HalvingToolsW.KerGensW.alloc MC d k n (uL d bq) (uI d bq) (uKS d) + 20

/-- **A kernel of the action on at most `17 d` symbols** at uniform arguments. -/
theorem kerC_le (MC : MembershipCode M) {d : ℕ} (Q : Mat d) (gens : List (GL (Fin d) ℤ)) {k : ℕ}
    (α : GL (Fin d) ℤ → Equiv.Perm (Fin k)) {n : ℕ} (hk : k ≤ 17 * d) (hn : gens.length ≤ n) :
    kerC MC Q gens α ≤ kerU MC d (matBits Q) (17 * d) n := by
  have hs := length_stabGensAt_combined_le M gens α (HalvingToolsW.kerPts d k) hk
  unfold kerC kerU
  gcongr

/-! ### The front of the homogeneous part -/

/-- **The front of the homogeneous part at uniform arguments.** -/
def homFU (d bq : ℕ) : ℕ :=
  eqsC (uE d) d (uEB d bq) +
    centC d (uE d) d (uG d) (uEB d bq + uSB d bq + 2 * (uI d bq + 1)) +
    algC d (uG d) (IsoAlg.wordBits d 1 (2 ^ uI d bq) (d * d + 1)) +
    rrC (d * d) d d (uSB d bq + uAB d bq) (uSB d bq + uAB d bq) +
    rrC (d * d) d d (uSB d bq + uCB d bq) (uSB d bq + uCB d bq)

/-- **The basis of `End_A(T')` at uniform arguments**: for equations of heights at most
`rowB d (matBits Q)` and integral matrices with entries at most `2^{isoB}`. -/
theorem matsBits_centBasis_le_uCB {d : ℕ} {Q : Mat d} {eqs' : List (Vec d)} {mats : List (Mat d)}
    (hR : BSBounds.RowsLe (rowB d (matBits Q)) eqs')
    (hint : ∀ X ∈ mats, IsoAlg.Scaled X 1 (2 ^ stepIsoB Q)) :
    Lemma16W.matsBits (centBasis eqs' (eqsBasis eqs') mats) ≤ uCB d (matBits Q) := by
  have hEB : vecsBits eqs' ≤ uEB d (matBits Q) := vecsBits_le_of_rowsLe hR
  have hSB : vecsBits (eqsBasis eqs') ≤ uSB d (matBits Q) := vecsBits_eqsBasis_le hR
  refine matsBits_centBasis_le (fun r hr j => ?_) (fun t ht j => ?_) (fun X hX i j => ?_)
  · have := ratBits_le_vecsBits hr j
    omega
  · have := ratBits_le_vecsBits ht j
    omega
  · have : ratBits (X i j) ≤ 2 * (uI d (matBits Q) + 1) := ratBits_le_of_scaled hint X hX i j
    omega

/-- **The front of the homogeneous part**, for equations `eqs'` (at most `uE d`, of heights at most
`rowB d (matBits Q)`) and at most `2 d²` integral matrices of isometries. -/
theorem homFCost_le {d : ℕ} {Q : Mat d} {mats₁ : List (Mat d)} {eqs' : List (Vec d)}
    (hint : ∀ X ∈ mats₁, IsoAlg.Scaled X 1 (2 ^ stepIsoB Q)) (hlen : mats₁.length ≤ uG d)
    (hE : eqs'.length ≤ uE d) (hR : BSBounds.RowsLe (rowB d (matBits Q)) eqs') :
    homFCost Q mats₁ eqs' ≤ homFU d (matBits Q) := by
  have hEB := vecsBits_le_of_rowsLe hR
  have hSB := vecsBits_eqsBasis_le hR
  have hTb := length_eqsBasis_le eqs'
  have hAl := length_algBasis_le mats₁
  have hAb := matsBits_algBasis_le hint
  have hCl := length_centBasis_le eqs' (eqsBasis eqs') mats₁
  have hCb := matsBits_centBasis_le_uCB hR hint
  unfold homFCost homFU
  gcongr

/-! ### The cases `J = A` and `J = B` -/

/-- **The case `J = A` at uniform arguments.** -/
def homLeU (MC : MembershipCode M) (CQ : SimpleQuotientRepCode OL)
    (K : Lemma10W.Codes M P16 O15 O11 O6 OL) (C d bq s : ℕ) : ℕ :=
  conjU MC d bq (uSB d bq) (uG d) d (uG d) (uT C d) + pairsC (uG d) d (uI d bq) +
    symU MC CQ K d bq s (17 * d + 2) (uG d) + pairsC (uT C d) d (uI d bq) +
    prodC (uT C d) (uT C d) d (uL d bq) + 8

/-- **The case `J = A`**, for isometric generators `g₀` of `P₀` (at most `2 d²`), at most `2 d²`
matrices, equations of heights at most `rowB d (matBits Q)`, and transversals of at most
`2^{cOf C · d}` elements. -/
theorem homLeCost_le (MC : MembershipCode M) (CQ : SimpleQuotientRepCode OL)
    (K : Lemma10W.Codes M P16 O15 O11 O6 OL) {C d : ℕ} {Q : Mat d} (hQ : Q.PosDef)
    {S : List (GL (Fin d) ℤ)} {D : HData d} {g₀ : List (GL (Fin d) ℤ)} {mats₁ : List (Mat d)}
    {eqs' : List (Vec d)} {tr : List (GL (Fin d) ℤ)}
    (hm₀ : (Lemma10.lemma10F M P16 O15 O11 O6 OL S).m ≤ 17 * d)
    (hbl : D.bits.length ≤ 17 * d + 1) (hg₀ : ∀ g ∈ g₀, IsQIsometry Q g)
    (hg₀l : g₀.length ≤ uG d) (hml : mats₁.length ≤ uG d)
    (hR : BSBounds.RowsLe (rowB d (matBits Q)) eqs')
    (horb : (homR3A M g₀ mats₁ eqs').2.length ≤ uT C d) (htr : tr.length ≤ uT C d) :
    homLeCost MC CQ P16 O15 O11 O6 Q S D g₀ mats₁ eqs' tr ≤
      homLeU MC CQ K C d (matBits Q) S.length := by
  have hSB : vecsBits (eqsBasis eqs') ≤ uSB d (matBits Q) := vecsBits_eqsBasis_le hR
  have hTb := length_eqsBasis_le eqs'
  have h₁ := conjC_le MC Q g₀ (eqsBasis eqs') mats₁ hSB hg₀l hTb hml horb
  have h₂ : (homR3A M g₀ mats₁ eqs').1.length ≤ uG d := length_stabF_fst_le M hQ hg₀ _ _ _
  have hbl' : (D.bits ++ [true]).length ≤ 17 * d + 2 := by
    rw [List.length_append, List.length_singleton]
    omega
  have h₃ := symC_le MC CQ K Q S (homR3A M g₀ mats₁ eqs').1 (D.bits ++ [true]) hm₀ hbl' h₂
  unfold homLeCost homLeU
  gcongr

/-- **`homG1` at uniform arguments.** -/
def homG1U (MC : MembershipCode M) (CQ : SimpleQuotientRepCode OL)
    (K : Lemma10W.Codes M P16 O15 O11 O6 OL) (C d bq s : ℕ) : ℕ :=
  conjU MC d bq (uSB d bq + uCB d bq) (uG d) d (d * d) (uT C d) + chainC (17 * d + 1) + 1 +
    symU MC CQ K d bq s (17 * d + 2) (uG d) + kerU MC d bq (17 * d) (uG d) + rmC (uG d) d +
    pairsC (uG d) d (uI d bq) + 17 * d

/-- **`homG2` at uniform arguments.** -/
def homG2U (MC : MembershipCode M) (CQ : SimpleQuotientRepCode OL)
    (K : Lemma10W.Codes M P16 O15 O11 O6 OL) (C d bq s : ℕ) : ℕ :=
  conjU MC d bq (uSB d bq) (uG d) d (uG d) (uT C d) + symU MC CQ K d bq s (17 * d + 2) (uG d) +
    kerU MC d bq (17 * d) (uG d) + rmC (uG d) d

/-- **`homG3` at uniform arguments.** -/
def homG3U (CF : FactorCode FO) (C d bq : ℕ) : ℕ :=
  pairsC (uT C d) d (uI d bq) + pairsC (uT C d) d (uI d bq) +
    prodC (uT C d) (uT C d) d (uL d bq) + prodC (uT C d) (uT C d) d (uL d bq) + sumU CF d bq

/-- **`homG4` at uniform arguments.** -/
def homG4U (d bq : ℕ) : ℕ := 5 + pairsC (uG d) d (uI d bq) + 12

/-- **`homG1`**, under the hypotheses of `homLeCost_le` and integral matrices with entries at most
`2^{isoB}`, for an orbit of `B` of at most `2^{cOf C · d}` elements. -/
theorem homG1Cost_le (MC : MembershipCode M) (CQ : SimpleQuotientRepCode OL)
    (K : Lemma10W.Codes M P16 O15 O11 O6 OL) {C d : ℕ} {Q : Mat d} (hQ : Q.PosDef)
    {S : List (GL (Fin d) ℤ)} {D : HData d} {g₀ : List (GL (Fin d) ℤ)} {mats₁ : List (Mat d)}
    {eqs' : List (Vec d)}
    (hm : (symChain (rho0 M P16 O15 O11 O6 OL S) D.bits).1 ≤ 17 * d)
    (hm₀ : (Lemma10.lemma10F M P16 O15 O11 O6 OL S).m ≤ 17 * d)
    (hbl : D.bits.length ≤ 17 * d + 1) (hg₀ : ∀ g ∈ g₀, IsQIsometry Q g)
    (hg₀l : g₀.length ≤ uG d) (hint : ∀ X ∈ mats₁, IsoAlg.Scaled X 1 (2 ^ stepIsoB Q))
    (hR : BSBounds.RowsLe (rowB d (matBits Q)) eqs')
    (horb : (homR3B M g₀ mats₁ eqs').2.length ≤ uT C d) :
    homG1Cost MC CQ P16 O15 O11 O6 Q S D g₀ mats₁ eqs' ≤
      homG1U MC CQ K C d (matBits Q) S.length := by
  have hSB : vecsBits (eqsBasis eqs') ≤ uSB d (matBits Q) := vecsBits_eqsBasis_le hR
  have hCb := matsBits_centBasis_le_uCB hR hint
  have hTb := length_eqsBasis_le eqs'
  have hCl := length_centBasis_le eqs' (eqsBasis eqs') mats₁
  have hβ : vecsBits (eqsBasis eqs') + Lemma16W.matsBits (centBasis eqs' (eqsBasis eqs') mats₁) ≤
      uSB d (matBits Q) + uCB d (matBits Q) := by omega
  have h₁ := conjC_le MC Q g₀ (eqsBasis eqs') (centBasis eqs' (eqsBasis eqs') mats₁) hβ hg₀l hTb
    hCl horb
  have hiso₃ : ∀ g ∈ (homR3B M g₀ mats₁ eqs').1, IsQIsometry Q g := stabF_iso M hQ hg₀ _ _ _
  have h₂ : (homR3B M g₀ mats₁ eqs').1.length ≤ uG d := length_stabF_fst_le M hQ hg₀ _ _ _
  have hbl' : (D.bits ++ [false]).length ≤ 17 * d + 2 := by
    rw [List.length_append, List.length_singleton]
    omega
  have h₃ := symC_le MC CQ K Q S (homR3B M g₀ mats₁ eqs').1 (D.bits ++ [false]) hm₀ hbl' h₂
  have hk : (symChain (rho0 M P16 O15 O11 O6 OL S) (D.bits ++ [false])).1 ≤ 17 * d := by
    rw [symChain_false_fst]
    omega
  have h₄ := kerC_le MC Q (homR3B M g₀ mats₁ eqs').1
    (symChain (rho0 M P16 O15 O11 O6 OL S) (D.bits ++ [false])).2 hk h₂
  have h₅ : (homN2 M (rho0 M P16 O15 O11 O6 OL S) D g₀ mats₁ eqs').length ≤ uG d :=
    length_kerGensF_le M hQ hiso₃ _
  unfold homG1Cost homG1U
  gcongr

/-- **`homG2`**, for orbits of `ρ(N₂)` of at most `2^{cOf C · d}` elements. -/
theorem homG2Cost_le (MC : MembershipCode M) (CQ : SimpleQuotientRepCode OL)
    (K : Lemma10W.Codes M P16 O15 O11 O6 OL) {C d : ℕ} {Q : Mat d} (hQ : Q.PosDef)
    {S : List (GL (Fin d) ℤ)} {D : HData d} {g₀ : List (GL (Fin d) ℤ)} {mats₁ : List (Mat d)}
    {eqs' : List (Vec d)}
    (hm : (symChain (rho0 M P16 O15 O11 O6 OL S) D.bits).1 ≤ 17 * d)
    (hm₀ : (Lemma10.lemma10F M P16 O15 O11 O6 OL S).m ≤ 17 * d)
    (hbl : D.bits.length ≤ 17 * d + 1) (hg₀ : ∀ g ∈ g₀, IsQIsometry Q g)
    (hR : BSBounds.RowsLe (rowB d (matBits Q)) eqs')
    (horb : (homR4 M (rho0 M P16 O15 O11 O6 OL S) D g₀ mats₁ eqs').2.length ≤ uT C d) :
    homG2Cost MC CQ P16 O15 O11 O6 Q S D g₀ mats₁ eqs' ≤
      homG2U MC CQ K C d (matBits Q) S.length := by
  have hSB : vecsBits (eqsBasis eqs') ≤ uSB d (matBits Q) := vecsBits_eqsBasis_le hR
  have hTb := length_eqsBasis_le eqs'
  have hiso₃ : ∀ g ∈ (homR3B M g₀ mats₁ eqs').1, IsQIsometry Q g := stabF_iso M hQ hg₀ _ _ _
  have h₂ : (homR3B M g₀ mats₁ eqs').1.length ≤ uG d := length_stabF_fst_le M hQ hg₀ _ _ _
  have hN : ((homN2 M (rho0 M P16 O15 O11 O6 OL S) D g₀ mats₁ eqs').map rm).length ≤ uG d := by
    rw [List.length_map]
    exact length_kerGensF_le M hQ hiso₃ _
  have h₁ := conjC_le MC Q (homR3B M g₀ mats₁ eqs').1 (eqsBasis eqs')
    ((homN2 M (rho0 M P16 O15 O11 O6 OL S) D g₀ mats₁ eqs').map rm) hSB h₂ hTb hN horb
  have hiso₄ : ∀ g ∈ (homR4 M (rho0 M P16 O15 O11 O6 OL S) D g₀ mats₁ eqs').1, IsQIsometry Q g :=
    stabF_iso M hQ hiso₃ _ _ _
  have h₆ : (homR4 M (rho0 M P16 O15 O11 O6 OL S) D g₀ mats₁ eqs').1.length ≤ uG d :=
    length_stabF_fst_le M hQ hiso₃ _ _ _
  have hbl' : (D.bits ++ [false]).length ≤ 17 * d + 2 := by
    rw [List.length_append, List.length_singleton]
    omega
  have h₃ := symC_le MC CQ K Q S (homR4 M (rho0 M P16 O15 O11 O6 OL S) D g₀ mats₁ eqs').1
    (D.bits ++ [false]) hm₀ hbl' h₆
  have hk : (symChain (rho0 M P16 O15 O11 O6 OL S) (D.bits ++ [false])).1 ≤ 17 * d := by
    rw [symChain_false_fst]
    omega
  have h₄ := kerC_le MC Q (homR4 M (rho0 M P16 O15 O11 O6 OL S) D g₀ mats₁ eqs').1
    (symChain (rho0 M P16 O15 O11 O6 OL S) (D.bits ++ [false])).2 hk h₆
  have h₇ : (homN2b M (rho0 M P16 O15 O11 O6 OL S) D g₀ mats₁ eqs').length ≤ uG d :=
    length_kerGensF_le M hQ hiso₄ _
  unfold homG2Cost homG2U
  gcongr

/-- **`homG3`**, for transversals of at most `2^{cOf C · d}` elements and at most `uE d`
equations. -/
theorem homG3Cost_le (CF : FactorCode FO) {C d : ℕ} {Q : Mat d} (hQ : Q.PosDef) (s₀ : SymAct d)
    {D : HData d} {g₀ : List (GL (Fin d) ℤ)} {mats₁ : List (Mat d)} {eqs' : List (Vec d)}
    {tr : List (GL (Fin d) ℤ)} (hg₀ : ∀ g ∈ g₀, IsQIsometry Q g) (hE : eqs'.length ≤ uE d)
    (hR : BSBounds.RowsLe (rowB d (matBits Q)) eqs')
    (horb₃ : (homR3B M g₀ mats₁ eqs').2.length ≤ uT C d)
    (horb₄ : (homR4 M s₀ D g₀ mats₁ eqs').2.length ≤ uT C d)
    (h₃₄ : (prodTransversal (homR3B M g₀ mats₁ eqs').2 (homR4 M s₀ D g₀ mats₁ eqs').2).length ≤
      uT C d) (htr : tr.length ≤ uT C d) :
    homG3Cost (M := M) CF Q s₀ D g₀ mats₁ eqs' tr ≤ homG3U CF C d (matBits Q) := by
  have hEB : vecsBits eqs' ≤ uEB d (matBits Q) := vecsBits_le_of_rowsLe hR
  have hiso₃ : ∀ g ∈ (homR3B M g₀ mats₁ eqs').1, IsQIsometry Q g := stabF_iso M hQ hg₀ _ _ _
  have hiso₄ : ∀ g ∈ (homR4 M s₀ D g₀ mats₁ eqs').1, IsQIsometry Q g := stabF_iso M hQ hiso₃ _ _ _
  have hint₂ : ∀ X ∈ homMats2 M s₀ D g₀ mats₁ eqs', IsoAlg.Scaled X 1 (2 ^ stepIsoB Q) :=
    scaled_map_rm (gens := homN2b M s₀ D g₀ mats₁ eqs') hQ (kerGensF_iso M hQ hiso₄ _)
  have hlen₂ : (homMats2 M s₀ D g₀ mats₁ eqs').length ≤ uG d := by
    unfold homMats2
    rw [List.length_map]
    exact length_kerGensF_le M hQ hiso₄ _
  have h₈ := sumC_le CF hint₂ hlen₂ hE hEB
  unfold homG3Cost homG3U
  gcongr

/-- **`homG4`.** -/
theorem homG4Cost_le {d : ℕ} {Q : Mat d} (hQ : Q.PosDef) (s₀ : SymAct d) {D : HData d}
    {g₀ : List (GL (Fin d) ℤ)} {mats₁ : List (Mat d)} {eqs' : List (Vec d)}
    (hg₀ : ∀ g ∈ g₀, IsQIsometry Q g) :
    homG4Cost (M := M) (FO := FO) Q s₀ D g₀ mats₁ eqs' ≤ homG4U d (matBits Q) := by
  have hiso₃ : ∀ g ∈ (homR3B M g₀ mats₁ eqs').1, IsQIsometry Q g := stabF_iso M hQ hg₀ _ _ _
  have h₆ : (homR4 M s₀ D g₀ mats₁ eqs').1.length ≤ uG d := length_stabF_fst_le M hQ hiso₃ _ _ _
  have h₇ : pairsC (homR4 M s₀ D g₀ mats₁ eqs').1.length d (stepIsoB Q) ≤
      pairsC (uG d) d (uI d (matBits Q)) := pairsC_mono h₆ le_rfl le_rfl
  unfold homG4Cost homG4U
  split_ifs <;> omega

/-! ### The transversals of the step -/

/-- **The transversal of the homogeneous part** (by definition). -/
theorem stepTr_homStepD (s₀ : SymAct d') (D : HData d') (g₀ : List (GL (Fin d') ℤ))
    (mats₁ : List (Mat d')) (eqs' : List (Vec d')) (tr : List (GL (Fin d') ℤ)) :
    stepTr (homStepD M FO s₀ D g₀ mats₁ eqs' tr) =
      if resRank (eqsBasis eqs') (algBasis mats₁) ≤
          resRank (eqsBasis eqs') (centBasis eqs' (eqsBasis eqs') mats₁) then
        prodTransversal tr (homR3A M g₀ mats₁ eqs').2
      else prodTransversal tr (prodTransversal (homR3B M g₀ mats₁ eqs').2
        (homR4 M s₀ D g₀ mats₁ eqs').2) := by
  unfold homStepD
  dsimp only
  split_ifs
  · rfl
  · split <;> rfl

/-- The transversal of the homogeneous part contains the input transversal as a factor. -/
theorem length_le_stepTr_homStepD (s₀ : SymAct d') (D : HData d') (g₀ : List (GL (Fin d') ℤ))
    (mats₁ : List (Mat d')) (eqs' : List (Vec d')) (tr : List (GL (Fin d') ℤ)) :
    tr.length ≤ (stepTr (homStepD M FO s₀ D g₀ mats₁ eqs' tr)).length := by
  rw [stepTr_homStepD]
  split_ifs
  · rw [length_prodTransversal]
    exact Nat.le_mul_of_pos_right _ (one_le_length_stabF_snd M _ _ _ _)
  · rw [length_prodTransversal, length_prodTransversal]
    exact Nat.le_mul_of_pos_right _
      (Nat.mul_pos (one_le_length_stabF_snd M _ _ _ _) (one_le_length_stabF_snd M _ _ _ _))

/-- **The transversals of the front are factors of the transversal of the step.** -/
theorem front_orbits_le (s₀ : SymAct d') (D : HData d') :
    (frontF M s₀ D).1.2.length * (frontF M s₀ D).2.1.2.length ≤
      (stepTr (halvingStepD M FO s₀ D)).length := by
  rw [halvingStepD_eq_front]
  split
  · dsimp only [balTailF, stepTr]
    rw [length_prodTransversal, length_prodTransversal, ← Nat.mul_assoc]
    exact Nat.le_mul_of_pos_right _ (one_le_length_stabF_snd M _ _ _ _)
  · refine le_trans ?_ (length_le_stepTr_homStepD (FO := FO) _ _ _ _ _ _)
    rw [length_prodTransversal]

/-! ### The homogeneous part and the balanced tail -/

/-- **The homogeneous part at uniform arguments** (both cases charged). -/
def homU (MC : MembershipCode M) (CQ : SimpleQuotientRepCode OL) (CF : FactorCode FO)
    (K : Lemma10W.Codes M P16 O15 O11 O6 OL) (C d bq s : ℕ) : ℕ :=
  homFU d bq + homLeU MC CQ K C d bq s +
    (homG1U MC CQ K C d bq s + homG2U MC CQ K C d bq s + homG3U CF C d bq + homG4U d bq) + 4

/-- **The homogeneous part** of a halving step, for isometric generators `g₀` of `P₀` (at most
`2 d²`), at most `2 d²` integral matrices of isometries, at most `uE d` equations of heights at most
`rowB d (matBits Q)`, a nonempty transversal `tr` and an outcome whose transversal has at most
`2^{cOf C · d}` elements. -/
theorem homCost_le (MC : MembershipCode M) (CQ : SimpleQuotientRepCode OL) (CF : FactorCode FO)
    (K : Lemma10W.Codes M P16 O15 O11 O6 OL) {C d : ℕ} {Q : Mat d} (hQ : Q.PosDef)
    {S : List (GL (Fin d) ℤ)} {D : HData d} {g₀ : List (GL (Fin d) ℤ)} {mats₁ : List (Mat d)}
    {eqs' : List (Vec d)} {tr : List (GL (Fin d) ℤ)}
    (hm : (symChain (rho0 M P16 O15 O11 O6 OL S) D.bits).1 ≤ 17 * d)
    (hm₀ : (Lemma10.lemma10F M P16 O15 O11 O6 OL S).m ≤ 17 * d)
    (hbl : D.bits.length ≤ 17 * d + 1) (hg₀ : ∀ g ∈ g₀, IsQIsometry Q g)
    (hg₀l : g₀.length ≤ uG d) (hint : ∀ X ∈ mats₁, IsoAlg.Scaled X 1 (2 ^ stepIsoB Q))
    (hml : mats₁.length ≤ uG d) (hE : eqs'.length ≤ uE d)
    (hR : BSBounds.RowsLe (rowB d (matBits Q)) eqs') (htr₁ : 1 ≤ tr.length)
    (hT : (stepTr (homStepD M FO (rho0 M P16 O15 O11 O6 OL S) D g₀ mats₁ eqs' tr)).length ≤
      uT C d) :
    homCost MC CQ CF P16 O15 O11 O6 Q S D g₀ mats₁ eqs' tr ≤
      homU MC CQ CF K C d (matBits Q) S.length := by
  have hF := homFCost_le hint hml hE hR
  have hG₄ := homG4Cost_le (M := M) (FO := FO) hQ (rho0 M P16 O15 O11 O6 OL S) (D := D)
    (mats₁ := mats₁) (eqs' := eqs') hg₀
  rw [stepTr_homStepD] at hT
  unfold homCost homU
  split_ifs at hT ⊢ with hJ
  · rw [length_prodTransversal] at hT
    have h₃ : 1 ≤ (homR3A M g₀ mats₁ eqs').2.length := one_le_length_stabF_snd M _ _ _ _
    have hLe := homLeCost_le MC CQ K hQ (S := S) (D := D) hm₀ hbl hg₀ hg₀l hml hR
      (right_le_of_mul_le htr₁ hT) (left_le_of_mul_le h₃ hT)
    omega
  · rw [length_prodTransversal, length_prodTransversal] at hT
    have h₃ : 1 ≤ (homR3B M g₀ mats₁ eqs').2.length := one_le_length_stabF_snd M _ _ _ _
    have h₄ : 1 ≤ (homR4 M (rho0 M P16 O15 O11 O6 OL S) D g₀ mats₁ eqs').2.length :=
      one_le_length_stabF_snd M _ _ _ _
    have h₃₄ := right_le_of_mul_le htr₁ hT
    have htr := left_le_of_mul_le (Nat.mul_pos h₃ h₄) hT
    have horb₃ := left_le_of_mul_le h₄ h₃₄
    have horb₄ := right_le_of_mul_le h₃ h₃₄
    have hp : (prodTransversal (homR3B M g₀ mats₁ eqs').2
        (homR4 M (rho0 M P16 O15 O11 O6 OL S) D g₀ mats₁ eqs').2).length ≤ uT C d := by
      rw [length_prodTransversal]
      exact h₃₄
    have hG₁ := homG1Cost_le MC CQ K hQ hm hm₀ hbl hg₀ hg₀l hint hR horb₃
    have hG₂ := homG2Cost_le MC CQ K hQ hm hm₀ hbl hg₀ hR horb₄
    have hG₃ := homG3Cost_le CF hQ (rho0 M P16 O15 O11 O6 OL S) hg₀ hE hR horb₃ horb₄ hp htr
    unfold homGtCost
    omega

/-- **The balanced tail at uniform arguments.** -/
def balU (MC : MembershipCode M) (C d bq : ℕ) : ℕ :=
  HalvingToolsW.StabVecSpanW.time MC d (uBetaO d bq (uSB d bq)) (uL d bq) (uG d) d (uT C d) +
    HalvingToolsW.StabVecSpanW.alloc MC d (uBetaO d bq (uSB d bq)) (uL d bq) (uG d) d (uT C d) +
    RadicalRemovalW.GLPairsOfW.time (uT C d) d (uI d bq) +
    RadicalRemovalW.GLPairsOfW.alloc (uT C d) d (uI d bq) +
    RadicalRemovalW.GLPairsOfW.time (uT C d) d (uI d bq) +
    RadicalRemovalW.GLPairsOfW.alloc (uT C d) d (uI d bq) +
    RadicalRemovalW.GLPairsOfW.time (uT C d) d (uI d bq) +
    RadicalRemovalW.GLPairsOfW.alloc (uT C d) d (uI d bq) +
    RemoveRadicalW.ProdTransW.time (uT C d) (uT C d) d (uL d bq) +
    RemoveRadicalW.ProdTransW.alloc (uT C d) (uT C d) d (uL d bq) +
    RemoveRadicalW.ProdTransW.time (uT C d) (uT C d) d (uL d bq) +
    RemoveRadicalW.ProdTransW.alloc (uT C d) (uT C d) d (uL d bq) + 100

/-- **The balanced tail**, for at most `2 d²` generators, a basis of at most `d` vectors of at most
`uSB d (matBits Q)` bits, nonempty transversals and a product transversal of at most
`2^{cOf C · d}` elements. -/
theorem balTail_le (MC : MembershipCode M) {C d : ℕ} {Q : Mat d} {g₂ : List (GL (Fin d) ℤ)}
    {Sb : List (Vec d)} {t₁ t₂ : List (GL (Fin d) ℤ)} (hg : g₂.length ≤ uG d)
    (hSl : Sb.length ≤ d) (hSB : vecsBits Sb ≤ uSB d (matBits Q)) (h₁ : 1 ≤ t₁.length)
    (h₂ : 1 ≤ t₂.length)
    (hT : (prodTransversal t₁ (prodTransversal t₂ (stabF M g₂ vecAct spanEqB Sb).2)).length ≤
      uT C d) :
    BalTailW.cost MC Q g₂ Sb t₁ t₂ (vecsBits Sb) ≤ balU MC C d (matBits Q) := by
  rw [length_prodTransversal, length_prodTransversal] at hT
  have h₃ := one_le_length_stabF_snd M g₂ vecAct spanEqB Sb
  have h₂₃ := right_le_of_mul_le h₁ hT
  have ht₁ := left_le_of_mul_le (Nat.mul_pos h₂ h₃) hT
  have ht₂ := left_le_of_mul_le h₃ h₂₃
  have hr₃ := right_le_of_mul_le h₂ h₂₃
  have hp : (prodTransversal t₂ (stabF M g₂ vecAct spanEqB Sb).2).length ≤ uT C d := by
    rw [length_prodTransversal]
    exact h₂₃
  have ho : BalTailW.orbLen g₂ Sb ≤ uT C d :=
    (length_orbit_eq_stabF M g₂ vecAct spanEqB Sb).trans_le hr₃
  have hβ := betaO_le Q hSB
  unfold BalTailW.cost balU
  gcongr

/-! ### The halving step -/

/-- **The halving step at uniform arguments**: the front, the summand, and both branches (the
balanced tail; the products of the transversals and the homogeneous part). -/
def stepU (MC : MembershipCode M) (CQ : SimpleQuotientRepCode OL) (CF : FactorCode FO)
    (K : Lemma10W.Codes M P16 O15 O11 O6 OL) (C d bq s : ℕ) : ℕ :=
  costAU MC C d bq + costBU MC C d bq + costCU MC CQ K d bq s + sumU CF d bq +
    (balU MC C d bq + 22 + (pairsC (uT C d) d (uI d bq) + pairsC (uT C d) d (uI d bq) +
      prodC (uT C d) (uT C d) d (uL d bq) + homU MC CQ CF K C d bq s)) + 10

/-- **The halving step code at a state that occurs** (Level F: `StateFacts`, for `Q` positive
definite and `d ≥ 1`; [KP89] and a Jordan constant `C` for the transversal, Lemma 14): its
instruction bound `StepW.stepTime MC CQ CF P16 O15 O11 O6 w Q S D` is at most
`stepU MC CQ CF K C d (matBits Q) |S|`, for every word size `w` and all Lemma 10 codes `K`
(through `facB K`). -/
theorem stepTime_le_stepU (hKP : KovacsPraeger) {C : ℕ} (hC : JordanSectionBound.{0} C)
    (MC : MembershipCode M) (CQ : SimpleQuotientRepCode OL) (CF : FactorCode FO)
    (K : Lemma10W.Codes M P16 O15 O11 O6 OL) (w : ℕ) {d : ℕ} (hd : 1 ≤ d) {Q : Mat d}
    (hQ : Q.PosDef) {S : List (GL (Fin d) ℤ)} {D : HData d}
    (st : StateFacts M P16 O15 O11 O6 OL Q S D) :
    StepW.stepTime MC CQ CF P16 O15 O11 O6 w Q S D ≤
      stepU MC CQ CF K C d (matBits Q) S.length := by
  -- the state
  have hiso₀ : ∀ g ∈ D.gens, IsQIsometry Q g := st.inv.iso
  have hm := st.m_le_mul
  have hm₀ := st.m₀_le
  have hbl : D.bits.length ≤ 17 * d + 1 := by
    have := st.bits_le
    omega
  have hE₀ : D.eqs.length ≤ 2 * d * (17 * d + 1) := by
    have h₁ := st.eqs_le
    have h₂ : 2 * d * D.bits.length ≤ 2 * d * (17 * d + 1) := Nat.mul_le_mul_left _ hbl
    omega
  have hE : D.eqs.length ≤ uE d := by
    show D.eqs.length ≤ 2 * d * (17 * d + 1) + d
    omega
  have hR := st.rows
  have hEB : vecsBits D.eqs ≤ uEB d (matBits Q) := vecsBits_le_of_rowsLe hR
  -- the front
  have hiso₁ : ∀ g ∈ (frontF M (rho0 M P16 O15 O11 O6 OL S) D).1.1, IsQIsometry Q g := by
    rw [frontF_fst_eq]
    exact stabF_iso M hQ hiso₀ _ _ _
  have hiso₂ : ∀ g ∈ (frontF M (rho0 M P16 O15 O11 O6 OL S) D).2.1.1, IsQIsometry Q g := by
    rw [frontF_snd_fst_eq]
    exact stabF_iso M hQ hiso₁ _ _ _
  have hg₂ : (frontF M (rho0 M P16 O15 O11 O6 OL S) D).2.1.1.length ≤ uG d := by
    rw [frontF_snd_fst_eq]
    exact length_stabF_fst_le M hQ hiso₁ _ _ _
  have hisoN : ∀ g ∈ kerGensF M (frontF M (rho0 M P16 O15 O11 O6 OL S) D).2.1.1
      (restrictSym (lowList (symChain (rho0 M P16 O15 O11 O6 OL S) D.bits).1) (nodup_lowList _)
        (symChain (rho0 M P16 O15 O11 O6 OL S) D.bits).2), IsQIsometry Q g :=
    kerGensF_iso M hQ hiso₂ _
  have hint₁ : ∀ X ∈ (frontF M (rho0 M P16 O15 O11 O6 OL S) D).2.2,
      IsoAlg.Scaled X 1 (2 ^ stepIsoB Q) := by
    rw [frontF_snd_snd_eq]
    exact scaled_map_rm hQ hisoN
  have hlen₁ : (frontF M (rho0 M P16 O15 O11 O6 OL S) D).2.2.length ≤ uG d := by
    rw [frontF_snd_snd_eq, List.length_map]
    exact length_kerGensF_le M hQ hiso₂ _
  have hrows : ∀ I, BSBounds.RowsLe (rowB d (matBits Q))
      (D.eqs ++ rowsOf (sumMat FO (frontF M (rho0 M P16 O15 O11 O6 OL S) D).2.2 I)) := by
    intro I
    rw [frontF_snd_snd_eq]
    exact hR.append (BSBounds.ht_rowsOf_sumMat_le FO hQ (Lemma16W.ht_le_matBits Q) hisoN I)
  -- the transversals
  have hT := length_stepTr_le (M := M) (FO := FO) hKP hC hQ hd st.inv hm
  have h₁ : 1 ≤ (frontF M (rho0 M P16 O15 O11 O6 OL S) D).1.2.length := by
    rw [frontF_fst_eq]
    exact one_le_length_stabF_snd M _ _ _ _
  have h₂ : 1 ≤ (frontF M (rho0 M P16 O15 O11 O6 OL S) D).2.1.2.length := by
    rw [frontF_snd_fst_eq]
    exact one_le_length_stabF_snd M _ _ _ _
  have h₁₂ := (front_orbits_le (FO := FO) (rho0 M P16 O15 O11 O6 OL S) D).trans hT
  have ht₁ := left_le_of_mul_le h₂ h₁₂
  have ht₂ := right_le_of_mul_le h₁ h₁₂
  -- the front and the summand
  have hA := costA_le MC hQ (rho0 M P16 O15 O11 O6 OL S) D hiso₀ hm st.gens_le ht₁
  have hB := costB_le MC hQ (rho0 M P16 O15 O11 O6 OL S) D hiso₀ hE hR ht₂
  have hCc := costC_le MC CQ K hQ st
  have hS := sumC_le CF hint₁ hlen₁ hE hEB
  unfold StepW.stepTime frontCost stepU
  gcongr
  -- the two branches
  split_ifs with hb
  · obtain ⟨I, hp⟩ := (summandF_fst_iff _ _).1 hb
    have hSbEq : (summandF FO d (frontF M (rho0 M P16 O15 O11 O6 OL S) D).2.2 D.eqs).2 =
        eqsBasis (D.eqs ++ rowsOf (sumMat FO (frontF M (rho0 M P16 O15 O11 O6 OL S) D).2.2 I)) := by
      rw [summandF_of_balanced hp]
    rw [halvingStepD_bal M FO _ D hp, ← hSbEq] at hT
    have hT' : (prodTransversal (frontF M (rho0 M P16 O15 O11 O6 OL S) D).1.2
        (prodTransversal (frontF M (rho0 M P16 O15 O11 O6 OL S) D).2.1.2
          (stabF M (frontF M (rho0 M P16 O15 O11 O6 OL S) D).2.1.1 vecAct spanEqB
            (summandF FO d (frontF M (rho0 M P16 O15 O11 O6 OL S) D).2.2 D.eqs).2).2)).length ≤
        uT C d := hT
    have hSl :
        (summandF FO d (frontF M (rho0 M P16 O15 O11 O6 OL S) D).2.2 D.eqs).2.length ≤ d := by
      rw [hSbEq]
      exact length_eqsBasis_le _
    have hSB : vecsBits (summandF FO d (frontF M (rho0 M P16 O15 O11 O6 OL S) D).2.2 D.eqs).2 ≤
        uSB d (matBits Q) := by
      rw [hSbEq]
      exact vecsBits_eqsBasis_le (hrows I)
    have := balTail_le MC hg₂ hSl hSB h₁ h₂ hT'
    omega
  · rcases hp : pickF d (dimsF FO (frontF M (rho0 M P16 O15 O11 O6 OL S) D).2.2 D.eqs) with i | I
    · have heqs : (summandF FO d (frontF M (rho0 M P16 O15 O11 O6 OL S) D).2.2 D.eqs).2 =
          D.eqs ++ rowsOf (sumMat FO (frontF M (rho0 M P16 O15 O11 O6 OL S) D).2.2 [i]) := by
        rw [summandF_of_large hp]
      rw [halvingStepD_large M FO _ D hp, ← heqs] at hT
      have hE' : (summandF FO d (frontF M (rho0 M P16 O15 O11 O6 OL S) D).2.2 D.eqs).2.length ≤
          uE d := by
        rw [heqs, List.length_append, HalvingToolsW.length_rowsOf]
        show D.eqs.length + d ≤ 2 * d * (17 * d + 1) + d
        omega
      have hR' : BSBounds.RowsLe (rowB d (matBits Q))
          (summandF FO d (frontF M (rho0 M P16 O15 O11 O6 OL S) D).2.2 D.eqs).2 := by
        rw [heqs]
        exact hrows [i]
      have htr₁ : 1 ≤ (prodTransversal (frontF M (rho0 M P16 O15 O11 O6 OL S) D).1.2
          (frontF M (rho0 M P16 O15 O11 O6 OL S) D).2.1.2).length := by
        rw [length_prodTransversal]
        exact Nat.mul_pos h₁ h₂
      have hH := homCost_le MC CQ CF K hQ hm hm₀ hbl hiso₂ hg₂ hint₁ hlen₁ hE' hR' htr₁ hT
      have hp₁ : pairsC (frontF M (rho0 M P16 O15 O11 O6 OL S) D).1.2.length d (stepIsoB Q) ≤
          pairsC (uT C d) d (uI d (matBits Q)) := pairsC_mono ht₁ le_rfl le_rfl
      have hp₂ : pairsC (frontF M (rho0 M P16 O15 O11 O6 OL S) D).2.1.2.length d (stepIsoB Q) ≤
          pairsC (uT C d) d (uI d (matBits Q)) := pairsC_mono ht₂ le_rfl le_rfl
      have hp₃ : prodC (frontF M (rho0 M P16 O15 O11 O6 OL S) D).1.2.length
          (frontF M (rho0 M P16 O15 O11 O6 OL S) D).2.1.2.length d (stepIsoL Q) ≤
          prodC (uT C d) (uT C d) d (uL d (matBits Q)) := prodC_mono ht₁ ht₂ le_rfl le_rfl
      omega
    · exact absurd ((summandF_fst_iff _ _).2 ⟨I, hp⟩) hb

end SingleExponentialLIP.WordRAM.Lemma16Time
