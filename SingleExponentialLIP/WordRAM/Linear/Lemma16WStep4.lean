import SingleExponentialLIP.WordRAM.Linear.Lemma16WStep3

/-!
# Lemma 16 on the word RAM: the front of the halving step

The front `frontF M s₀ D` of the halving step (Lemma 14 of *Lattice Isomorphism in
Single-Exponential Time via the Geometry of Shortest Vectors*, Section 5.1;
`WordRAM/Linear/Lemma16WStepF.lean`) on the register file `StepW.nn MC CQ CF + 19` of
`WordRAM/Linear/Lemma16WStep.lean`, from the wrappers of `Lemma16WStep2.lean` and
`Lemma16WStep3.lean`. No numbered statement of the paper is proved here.

## The program `StepW.front MC CQ CF`

* Stage A (`frontA`): the constants `1, 2, 0`, the set `Ω₁` (`FinsetLowW`), its setwise
  stabilizer `r₁` (`StabFinsetW`, with the multiplicativity `StateInv.mul`), the generators of
  `ker σ` (`KerGensW`) and their matrices (`RmListW`).
* Stage B (`frontB`): the basis `Tb` of `T` (`EqsBasisW`), `r₁.1` with inverses (`GLPairsOfW`), and
  the centralizer `r₂` of `F` in `P_s` (`StabConjW`, compared on `Tb`; the orbit heights from
  `ratBits_conjAct_isometry`).
* Stage C (`frontC`): the chain extended by `true` (`ChainExtW`), `nbits + 1` and `m / 2`, the
  permutations of `r₂.1` on `Ω₁` (`SymListW`), the generators of `N₁` (`KerGensW`), their
  matrices `mats₁` (`RmListW`), and `r₂.1` with inverses (`GLPairsOfW`).

**`front_exec`**: from a state `D` (`StateAt`), the data of `ρ` (`RhoDataAt`), `Q` positive
definite and the invariant (21), the program writes `r₁.2` (`pt1`), `r₂.1` (`pg2`, and with
inverses `pg2p`), `r₂.2` (`pt2`), `mats₁ = (frontF M s₀ D).2.2` (`pmats`), the chain extended by
`true` (`pchT`), `nbits + 1` (`nb1`) and `m / 2` (`mh`), within `frontCost` instructions (the
wrappers' bounds at the actual lengths and at the bit lengths of `Q`, of the equations and of the
basis of `T`).
-/

namespace SingleExponentialLIP.WordRAM.Lemma16W

open Cslib.WordRAM Cslib.WordRAM.Multiword
open Algorithm Algorithm.Isotypic Algorithm.BalancedSplitF Algorithm.PairStabilizer
open scoped Matrix

namespace StepW

variable {M : MembershipOracle} {OL : SimpleQuotientRepOracle} {FO : FactorOracle}

/-- The register `nbits + 1`. -/
abbrev nb1 {MC : MembershipCode M} {CQ : SimpleQuotientRepCode OL} {CF : FactorCode FO} :
    Fin (nn MC CQ CF + 19) := ⟨37, by unfold nn; omega⟩

/-! ### Composing the frame conditions -/

section Keep

variable {MC : MembershipCode M} {CQ : SimpleQuotientRepCode OL} {CF : FactorCode FO}

/-- Composition of frame conditions. -/
theorem Keeps.trans {x y z : Data (nn MC CQ CF + 19)} {W₁ W₂ : List (Fin (nn MC CQ CF + 19))}
    (h₁ : Keeps MC CQ CF x y W₁) (h₂ : Keeps MC CQ CF y z W₂) : Keeps MC CQ CF x z (W₁ ++ W₂) :=
  fun i hi hW => by
    rw [List.mem_append, not_or] at hW
    rw [h₂ i hi hW.2, h₁ i hi hW.1]

/-- Enlarging the list of written registers. -/
theorem Keeps.mono {x y : Data (nn MC CQ CF + 19)} {W W' : List (Fin (nn MC CQ CF + 19))}
    (h : Keeps MC CQ CF x y W) (hW : ∀ i ∈ W, i ∈ W') : Keeps MC CQ CF x y W' :=
  fun i hi hi' => h i hi fun hiW => hi' (hW i hiW)

end Keep

/-! ### Bounds for isometries -/

section Bounds

variable {d : ℕ}

/-- The bit bound of the entries of the isometries of `Q`. -/
abbrev stepIsoB (Q : Mat d) : ℕ := IntBoundW.isoBits d (PointFilterW.Heights.matBits Q)

/-- The digit bound of the entries of the isometries of `Q`. -/
abbrev stepIsoL (Q : Mat d) : ℕ := VecTransporterW.isoL d (PointFilterW.Heights.matBits Q)

/-- The entries of an isometry (Eq. (20)). -/
theorem iso_entries {Q : Mat d} (hQ : Q.PosDef) {g : GL (Fin d) ℤ} (hg : IsQIsometry Q g) :
    ∀ i j, (g.1 i j).natAbs ≤ 2 ^ stepIsoB Q :=
  fun i j => IntBoundW.natAbs_entry_le_of_isQIsometry hQ (PointFilterClosed.le_matBits Q) hg i j

/-- The digits of the entries of an isometry. -/
theorem iso_digits {w : ℕ} (hw : 2 ≤ w) {Q : Mat d} (hQ : Q.PosDef) {g : GL (Fin d) ℤ}
    (hg : IsQIsometry Q g) : ∀ i j, digitLen w (g.1 i j).natAbs ≤ stepIsoL Q :=
  fun i j => VecTransporterW.digitLen_le_isoL hw hQ (PointFilterClosed.le_matBits Q) g hg i j

/-- The digits of the elements of a group of isometries. -/
theorem closure_digits {w : ℕ} (hw : 2 ≤ w) {Q : Mat d} (hQ : Q.PosDef)
    {gens : List (GL (Fin d) ℤ)} (hgens : ∀ g ∈ gens, IsQIsometry Q g) :
    ∀ g ∈ Subgroup.closure {u | u ∈ gens}, ∀ r c, digitLen w (g.1 r c).natAbs ≤ stepIsoL Q :=
  fun _ hg => iso_digits hw hQ (closure_le_aut hgens hg)

/-- The digits of a list of isometries and of their inverses. -/
theorem iso_pair_digits {w : ℕ} (hw : 2 ≤ w) {Q : Mat d} (hQ : Q.PosDef)
    {T : List (GL (Fin d) ℤ)} (hT : ∀ t ∈ T, IsQIsometry Q t) :
    ∀ t ∈ T, ∀ r c, digitLen w (t.1 r c).natAbs ≤ stepIsoL Q ∧
      digitLen w (t⁻¹.1 r c).natAbs ≤ stepIsoL Q :=
  fun t ht r c => ⟨iso_digits hw hQ (hT t ht) r c,
    iso_digits hw hQ (isQIsometry_iff_mem_aut.2 ((aut Q).inv_mem (isQIsometry_iff_mem_aut.1
      (hT t ht)))) r c⟩

/-- The inverse of an isometry is an isometry. -/
theorem iso_inv {Q : Mat d} {g : GL (Fin d) ℤ} (hg : IsQIsometry Q g) : IsQIsometry Q g⁻¹ :=
  isQIsometry_iff_mem_aut.2 ((aut Q).inv_mem (isQIsometry_iff_mem_aut.1 hg))

/-- The orbit bit bound of a conjugation search, for initial matrices with entries of at most
`2 (isoB + 1) + β₁` bits and a basis with entries of at most `β₁` bits
(`ratBits_conjAct_isometry`). -/
def conjB (Q : Mat d) (β₁ : ℕ) : ℕ :=
  HalvingToolsW.conjBits d (HalvingToolsW.conjBits d (2 * (stepIsoB Q + 1) + β₁)) +
    (2 * (stepIsoB Q + 1) + β₁)

/-- **The heights of a conjugation search** (the hypotheses `hOb`, `hgb`, `hTb` of
`StabConjW`). -/
theorem conj_bounds {Q : Mat d} (hQ : Q.PosDef) {gens : List (GL (Fin d) ℤ)}
    (hgens : ∀ g ∈ gens, IsQIsometry Q g) {Xs₀ : List (Mat d)} {Tb : List (Vec d)} {β₁ : ℕ}
    (hX : ∀ X ∈ Xs₀, ∀ i j, ratBits (X i j) ≤ 2 * (stepIsoB Q + 1) + β₁)
    (hT : ∀ t ∈ Tb, ∀ j, ratBits (t j) ≤ β₁) :
    (∀ g ∈ closureList gens, ∀ X ∈ conjAct g Xs₀, ∀ i j, ratBits (X i j) ≤ conjB Q β₁) ∧
    (∀ g ∈ gens, (∀ i j, ratBits (rm g i j) ≤ conjB Q β₁) ∧
      ∀ i j, ratBits (rm g⁻¹ i j) ≤ conjB Q β₁) ∧
    (∀ t ∈ Tb, ∀ j, ratBits (t j) ≤ conjB Q β₁) := by
  refine ⟨fun g hg X hXm i j => ?_, fun g hg => ⟨fun i j => ?_, fun i j => ?_⟩, fun t ht j => ?_⟩
  · have h := HalvingToolsW.ratBits_conjAct_isometry hQ (PointFilterClosed.le_matBits Q) hgens hX
      (by show 2 * (stepIsoB Q + 1) ≤ 2 * (stepIsoB Q + 1) + β₁; omega) hg X hXm i j
    unfold conjB
    omega
  · have h := HalvingToolsW.ratBits_rm_le (iso_entries hQ (hgens g hg)) i j
    unfold conjB
    omega
  · have h := HalvingToolsW.ratBits_rm_le (iso_entries hQ (iso_inv (hgens g hg))) i j
    unfold conjB
    omega
  · have h := hT t ht j
    unfold conjB
    omega

/-- The entries of the matrices of isometries have at most `2 (isoB + 1)` bits. -/
theorem rm_bits {Q : Mat d} (hQ : Q.PosDef) {gens : List (GL (Fin d) ℤ)}
    (hgens : ∀ g ∈ gens, IsQIsometry Q g) (β₁ : ℕ) :
    ∀ X ∈ gens.map rm, ∀ i j, ratBits (X i j) ≤ 2 * (stepIsoB Q + 1) + β₁ := by
  intro X hX i j
  obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hX
  have := HalvingToolsW.ratBits_rm_le (iso_entries hQ (hgens g hg)) i j
  omega

/-- A list of equations has numerators and denominators at most `2 ^ vecsBits`. -/
theorem num_den_le_vecsBits (eqs : List (Vec d)) :
    ∀ v ∈ eqs, ∀ j, (v j).num.natAbs ≤ 2 ^ vecsBits eqs ∧ (v j).den ≤ 2 ^ vecsBits eqs :=
  fun _ hv j => PointFilterW.Heights.num_den_le_of_ratBits_le (ratBits_le_vecsBits hv j)

end Bounds

/-! ### The costs of the front -/

section Costs

variable {d : ℕ}

/-- **The cost of stage A** (instructions and cells): `Ω₁`, its setwise stabilizer, the kernel of
`σ` and its matrices. -/
def costA (MC : MembershipCode M) (Q : Mat d) (s₀ : SymAct d) (D : HData d) : ℕ :=
  (FinsetLowW.time (symChain s₀ D.bits).1 + FinsetLowW.alloc (symChain s₀ D.bits).1 + 20) +
  (HalvingToolsW.StabFinsetW.time MC d (stepIsoL Q) D.gens.length (symChain s₀ D.bits).1
      (actOrbit (HalvingToolsW.encAct D.gens (finsetAct (symChain s₀ D.bits).2)
        (N := D.gens.length)) (fun a b => decide (a = b)) (HalvingToolsW.encGens D.gens.length)
        (lowList (symChain s₀ D.bits).1).toFinset (orbitFuel d)).length +
    HalvingToolsW.StabFinsetW.alloc MC d (stepIsoL Q) D.gens.length (symChain s₀ D.bits).1
      (actOrbit (HalvingToolsW.encAct D.gens (finsetAct (symChain s₀ D.bits).2)
        (N := D.gens.length)) (fun a b => decide (a = b)) (HalvingToolsW.encGens D.gens.length)
        (lowList (symChain s₀ D.bits).1).toFinset (orbitFuel d)).length + 20) +
  (HalvingToolsW.KerGensW.time MC d (symChain s₀ D.bits).1 D.gens.length (stepIsoL Q)
      (stepIsoB Q) (RadicalRemoval.stabGensAt M D.gens (combinedPermFun (symChain s₀ D.bits).2)
        (HalvingToolsW.kerPts d (symChain s₀ D.bits).1)).length +
    HalvingToolsW.KerGensW.alloc MC d (symChain s₀ D.bits).1 D.gens.length (stepIsoL Q)
      (stepIsoB Q) (RadicalRemoval.stabGensAt M D.gens (combinedPermFun (symChain s₀ D.bits).2)
        (HalvingToolsW.kerPts d (symChain s₀ D.bits).1)).length + 20) +
  (RmListW.time (kerGensF M D.gens (symChain s₀ D.bits).2).length d +
    RmListW.alloc (kerGensF M D.gens (symChain s₀ D.bits).2).length d + 20) + 3

/-- **The cost of stage B**: the basis of `T`, `r₁.1` with inverses and the centralizer `r₂`. -/
def costB (MC : MembershipCode M) (Q : Mat d) (s₀ : SymAct d) (D : HData d) : ℕ :=
  (HalvingToolsW.EqsBasisW.time D.eqs.length d (vecsBits D.eqs) +
    HalvingToolsW.EqsBasisW.alloc D.eqs.length d (vecsBits D.eqs) + 20) +
  (RadicalRemovalW.GLPairsOfW.time (frontF M s₀ D).1.1.length d (stepIsoB Q) +
    RadicalRemovalW.GLPairsOfW.alloc (frontF M s₀ D).1.1.length d (stepIsoB Q) + 20) +
  (HalvingToolsW.StabConjW.time MC d (conjB Q (vecsBits (eqsBasis D.eqs))) (stepIsoL Q)
      (frontF M s₀ D).1.1.length (eqsBasis D.eqs).length
      ((kerGensF M D.gens (symChain s₀ D.bits).2).map rm).length
      (actOrbit (HalvingToolsW.encAct (frontF M s₀ D).1.1 conjAct
        (N := (frontF M s₀ D).1.1.length)) (agreeB (eqsBasis D.eqs))
        (HalvingToolsW.encGens (frontF M s₀ D).1.1.length)
        ((kerGensF M D.gens (symChain s₀ D.bits).2).map rm) (orbitFuel d)).length +
    HalvingToolsW.StabConjW.alloc MC d (conjB Q (vecsBits (eqsBasis D.eqs))) (stepIsoL Q)
      (frontF M s₀ D).1.1.length (eqsBasis D.eqs).length
      ((kerGensF M D.gens (symChain s₀ D.bits).2).map rm).length
      (actOrbit (HalvingToolsW.encAct (frontF M s₀ D).1.1 conjAct
        (N := (frontF M s₀ D).1.1.length)) (agreeB (eqsBasis D.eqs))
        (HalvingToolsW.encGens (frontF M s₀ D).1.1.length)
        ((kerGensF M D.gens (symChain s₀ D.bits).2).map rm) (orbitFuel d)).length + 20)

/-- **The cost of stage C**: the extended chain, the permutations of `r₂.1` on `Ω₁`, the
generators of `N₁`, their matrices and `r₂.1` with inverses (and the degree, for `m / 2`). -/
def costC (MC : MembershipCode M) (CQ : SimpleQuotientRepCode OL)
    (P16 : QuotientSolvableRadicalOracle) (O15 : QuotientSocleOracle)
    (O11 : QuotientChiefSeriesOracle) (O6 : QuotientCentralizerOracle) (Q : Mat d)
    (S : List (GL (Fin d) ℤ)) (D : HData d) : ℕ :=
  (ChainExtW.time D.bits.length + D.bits.length + 1 + 20) + 2 +
  (SymListW.time MC CQ d (Lemma10.factorsF P16 O15 O11 O6 S).length (stepIsoL Q)
      (factL P16 O15 O11 O6 S) (Lemma10.lemma10F M P16 O15 O11 O6 OL S).m (D.bits ++ [true]).length
      (frontF M (rho0 M P16 O15 O11 O6 OL S) D).2.1.1.length +
    SymListW.alloc MC CQ d (Lemma10.factorsF P16 O15 O11 O6 S).length (factL P16 O15 O11 O6 S)
      (Lemma10.lemma10F M P16 O15 O11 O6 OL S).m (D.bits ++ [true]).length
      (frontF M (rho0 M P16 O15 O11 O6 OL S) D).2.1.1.length + 20) +
  (HalvingToolsW.KerGensW.time MC d (symChain (rho0 M P16 O15 O11 O6 OL S) (D.bits ++ [true])).1
      (frontF M (rho0 M P16 O15 O11 O6 OL S) D).2.1.1.length (stepIsoL Q) (stepIsoB Q)
      (RadicalRemoval.stabGensAt M (frontF M (rho0 M P16 O15 O11 O6 OL S) D).2.1.1
        (combinedPermFun (symChain (rho0 M P16 O15 O11 O6 OL S) (D.bits ++ [true])).2)
        (HalvingToolsW.kerPts d
          (symChain (rho0 M P16 O15 O11 O6 OL S) (D.bits ++ [true])).1)).length +
    HalvingToolsW.KerGensW.alloc MC d (symChain (rho0 M P16 O15 O11 O6 OL S) (D.bits ++ [true])).1
      (frontF M (rho0 M P16 O15 O11 O6 OL S) D).2.1.1.length (stepIsoL Q) (stepIsoB Q)
      (RadicalRemoval.stabGensAt M (frontF M (rho0 M P16 O15 O11 O6 OL S) D).2.1.1
        (combinedPermFun (symChain (rho0 M P16 O15 O11 O6 OL S) (D.bits ++ [true])).2)
        (HalvingToolsW.kerPts d
          (symChain (rho0 M P16 O15 O11 O6 OL S) (D.bits ++ [true])).1)).length + 20) +
  (RmListW.time (kerGensF M (frontF M (rho0 M P16 O15 O11 O6 OL S) D).2.1.1
      (symChain (rho0 M P16 O15 O11 O6 OL S) (D.bits ++ [true])).2).length d +
    RmListW.alloc (kerGensF M (frontF M (rho0 M P16 O15 O11 O6 OL S) D).2.1.1
      (symChain (rho0 M P16 O15 O11 O6 OL S) (D.bits ++ [true])).2).length d + 20) +
  (RadicalRemovalW.GLPairsOfW.time (frontF M (rho0 M P16 O15 O11 O6 OL S) D).2.1.1.length d
      (stepIsoB Q) +
    RadicalRemovalW.GLPairsOfW.alloc (frontF M (rho0 M P16 O15 O11 O6 OL S) D).2.1.1.length d
      (stepIsoB Q) + 20) +
  (symChain (rho0 M P16 O15 O11 O6 OL S) D.bits).1

/-- **The cost of the front** (instructions and cells). -/
def frontCost (MC : MembershipCode M) (CQ : SimpleQuotientRepCode OL)
    (P16 : QuotientSolvableRadicalOracle) (O15 : QuotientSocleOracle)
    (O11 : QuotientChiefSeriesOracle) (O6 : QuotientCentralizerOracle) (Q : Mat d)
    (S : List (GL (Fin d) ℤ)) (D : HData d) : ℕ :=
  costA MC Q (rho0 M P16 O15 O11 O6 OL S) D + costB MC Q (rho0 M P16 O15 O11 O6 OL S) D +
    costC MC CQ P16 O15 O11 O6 Q S D

end Costs

/-! ### The program -/

section Codes

variable (MC : MembershipCode M) (CQ : SimpleQuotientRepCode OL) (CF : FactorCode FO)

/-- **Stage A of the front**: the constants, `Ω₁`, its setwise stabilizer `r₁`, the generators
of `ker σ` and their matrices. -/
def frontA : Code .standard (nn MC CQ CF + 19) := ram[
  one ← #1; two ← #2; zero ← #0;
  ⟪finsetCall MC CQ CF⟫; ⟪stabFinsetCall MC CQ CF⟫;
  ⟪kerCall MC CQ CF pgl pperm m pkg⟫; ⟪rmCall MC CQ CF pkg pkgm⟫ ]

/-- **Stage B of the front**: the basis of `T`, `r₁.1` with inverses, and the centralizer `r₂`
of `F` in `P_s`. -/
def frontB : Code .standard (nn MC CQ CF + 19) := ram[
  ⟪eqsCall MC CQ CF peqs pTb⟫; ⟪pairsCall MC CQ CF pr1a pr1p⟫;
  ⟪conjCall MC CQ CF pr1p pkgm pTb pg2 pt2⟫ ]

/-- **Stage C of the front**: the chain extended by `true`, `nbits + 1`, `m / 2`, the
permutations of `r₂.1` on `Ω₁`, the generators of `N₁`, their matrices, `r₂.1` with inverses. -/
def frontC : Code .standard (nn MC CQ CF + 19) := ram[
  ⟪chainCall MC CQ CF one pchT⟫; nb1 ← nbits + one; mh ← m / two;
  ⟪symCall MC CQ CF pg2 pchT nb1 psymT⟫; ⟪kerCall MC CQ CF pg2 psymT mh pn1⟫;
  ⟪rmCall MC CQ CF pn1 pmats⟫; ⟪pairsCall MC CQ CF pg2 pg2p⟫ ]

/-- **The front of the halving step** (`frontF`). -/
def front : Code .standard (nn MC CQ CF + 19) := ram[
  ⟪frontA MC CQ CF⟫; ⟪frontB MC CQ CF⟫; ⟪frontC MC CQ CF⟫ ]

end Codes

/-! ### The stages -/

section Stages

variable (MC : MembershipCode M) (CQ : SimpleQuotientRepCode OL) (CF : FactorCode FO)

set_option maxHeartbeats 32000000 in
/-- **Stage A of the front.** -/
theorem frontA_exec {w : ℕ} (hw : 2 ≤ w) (x : Data (nn MC CQ CF + 19)) {d f : ℕ}
    {Q : Mat d} {s₀ : SymAct d} {D : HData d}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hdd : x.regs dd = d)
    (hst : StateAt w x.mem s₀ D (x.regs m) (x.regs pgl) (x.regs pgp) (x.regs pperm)
      (x.regs pbits) (x.regs nbits) (x.regs peqs) f)
    (hQ : Q.PosDef) (hinv : StateInv Q (D.toHState s₀))
    (hfit : Fits w (f + costA MC Q s₀ D)) :
    ∃ y, ExecWithin w (frontA MC CQ CF) x y (costA MC Q s₀ D) ∧
      y.regs one = 1 ∧ y.regs two = 2 ∧ y.regs zero = 0 ∧
      GLListAt w y.mem (y.regs pr1a) (frontF M s₀ D).1.1 (y.regs frontier) ∧
      GLListAt w y.mem (y.regs pt1) (frontF M s₀ D).1.2 (y.regs frontier) ∧
      IsoMat.MatListAt w y.mem (y.regs pkgm)
        ((kerGensF M D.gens (symChain s₀ D.bits).2).map rm) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + costA MC Q s₀ D ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      Keeps MC CQ CF x y [one, two, zero, pS1, pr1a, pt1, pkg, pkgm, frontier] := by
  have hisoG : ∀ g ∈ D.gens, IsQIsometry Q g := hinv.iso
  have hmul : ∀ g ∈ closureList D.gens, ∀ h ∈ closureList D.gens,
      (symChain s₀ D.bits).2 (g * h) = (symChain s₀ D.bits).2 g * (symChain s₀ D.bits).2 h :=
    hinv.mul
  have f0 : Fits w 0 := (fits_self w).of_le (by omega)
  have f1 : Fits w 1 := (fits_self w).of_le (by omega)
  have f2 : Fits w 2 := (fits_self w).of_le hw
  unfold costA at hfit ⊢
  unfold frontA
  wram_exec
  refine WP.name fun x₀ hx₀ => ?_
  have em₀ : x₀.mem = x.mem := by subst hx₀; rfl
  have k₀ : Keeps MC CQ CF x x₀ [one, two, zero] := by
    intro i hi hW
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hW
    obtain ⟨h₁, h₂, h₃⟩ := hW
    subst hx₀
    simp only [Data.set_regs, Function.update_of_ne h₁, Function.update_of_ne h₂,
      Function.update_of_ne h₃]
  have x₀one : x₀.regs one = 1 := by subst hx₀; wram_simp
  have x₀two : x₀.regs two = 2 := by subst hx₀; wram_simp
  have x₀zero : x₀.regs zero = 0 := by subst hx₀; wram_simp
  have x₀m : x₀.regs m = (symChain s₀ D.bits).1 := by
    rw [k₀ m (by simp) (by simp)]; exact hst.m_eq
  have x₀f : x₀.regs frontier = f := by rw [k₀ frontier (by simp) (by simp)]; exact hf
  -- `Ω₁`
  obtain ⟨y₁, hy₁, o₁, lo₁, hi₁, m₁, k₁⟩ := finsetCall_exec MC CQ CF hw x₀
    (Mm := (symChain s₀ D.bits).1) (f := f) x₀m x₀f (hfit.of_le (by omega))
  refine WP.of_execWithin hy₁ ?_
  have K₁ := k₀.trans k₁
  have m₁' : ∀ a < f, y₁.mem a = x.mem a := fun a ha => by rw [m₁ a ha, em₀]
  obtain ⟨F₁, hF₁⟩ : ∃ v, y₁.regs frontier = v := ⟨_, rfl⟩
  rw [hF₁] at o₁ lo₁ hi₁
  -- the setwise stabilizer `r₁`
  have hgp₁ : TupleTransporterW.GLPairListAt w y₁.mem (y₁.regs pgp) D.gens F₁ := by
    rw [K₁ pgp (by simp) (by simp)]; exact (hst.gp.mono_mem m₁').mono lo₁
  have hpp₁ : PermListAt w y₁.mem (y₁.regs pperm) (D.gens.map (symChain s₀ D.bits).2) F₁ := by
    rw [K₁ pperm (by simp) (by simp)]; exact (hst.perm.mono_mem m₁').mono lo₁
  obtain ⟨y₂, hy₂, o₂a, o₂b, lo₂, hi₂, m₂, k₂⟩ := stabFinsetCall_exec MC CQ CF hw y₁
    (gens := D.gens) (sym := (symChain s₀ D.bits).2)
    (s₀ := (lowList (symChain s₀ D.bits).1).toFinset) hQ hisoG hmul (closure_digits hw hQ hisoG)
    hF₁ (by rw [K₁ dd (by simp) (by simp)]; exact hdd)
    (by rw [K₁ beta (by simp) (by simp)]; exact hbeta)
    (by rw [K₁ half (by simp) (by simp)]; exact hhalf) hgp₁ o₁ hpp₁ (hfit.of_le (by omega))
  refine WP.seq (WP.of_execWithin hy₂ ?_)
  have K₂ := K₁.trans k₂
  have m₂' : ∀ a < f, y₂.mem a = x.mem a := fun a ha => by rw [m₂ a (by omega), m₁' a ha]
  obtain ⟨F₂, hF₂⟩ : ∃ v, y₂.regs frontier = v := ⟨_, rfl⟩
  rw [hF₂] at o₂a o₂b lo₂ hi₂
  -- the kernel of `σ`
  obtain ⟨y₃, hy₃, o₃, lo₃, hi₃, m₃, k₃⟩ := kerCall_exec MC CQ CF hw y₂
    (α := (symChain s₀ D.bits).2) (L := stepIsoL Q) (b := stepIsoB Q) pgl pperm m pkg
    (by simp) (by simp) (by simp) (by simp) hF₂
    (by rw [K₂ m (by simp) (by simp)]; exact hst.m_eq)
    (by rw [K₂ dd (by simp) (by simp)]; exact hdd)
    (by rw [K₂ beta (by simp) (by simp)]; exact hbeta)
    (by rw [K₂ half (by simp) (by simp)]; exact hhalf)
    (by rw [K₂ pgl (by simp) (by simp)]; exact (hst.gl.mono_mem m₂').mono (by omega))
    (by rw [K₂ pperm (by simp) (by simp)]; exact (hst.perm.mono_mem m₂').mono (by omega))
    (fun g hg => iso_entries hQ (hisoG g hg)) (closure_digits hw hQ hisoG)
    (hfit.of_le (by omega))
  refine WP.seq (WP.of_execWithin hy₃ ?_)
  have K₃ := K₂.trans k₃
  have m₃' : ∀ a < f, y₃.mem a = x.mem a := fun a ha => by rw [m₃ a (by omega), m₂' a ha]
  obtain ⟨F₃, hF₃⟩ : ∃ v, y₃.regs frontier = v := ⟨_, rfl⟩
  rw [hF₃] at o₃ lo₃ hi₃
  -- its matrices
  obtain ⟨y₄, hy₄, o₄, lo₄, hi₄, m₄, k₄⟩ := rmCall_exec MC CQ CF hw y₃ pkg pkgm
    (by simp) (by simp) hF₃ (by rw [K₃ dd (by simp) (by simp)]; exact hdd) o₃
    (hfit.of_le (by omega))
  refine WP.of_execWithin hy₄ ?_
  have K₄ := K₃.trans k₄
  have J₄ := ((k₁.trans k₂).trans k₃).trans k₄
  have L₄ := k₃.trans k₄
  have m₄₂ : ∀ a < F₂, y₄.mem a = y₂.mem a := fun a ha => by rw [m₄ a (by omega), m₃ a ha]
  refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, o₄, by omega, by omega, fun a ha => ?_, ?_⟩
  · rw [J₄ one (by simp) (by simp)]; exact x₀one
  · rw [J₄ two (by simp) (by simp)]; exact x₀two
  · rw [J₄ zero (by simp) (by simp)]; exact x₀zero
  · rw [L₄ pr1a (by simp) (by simp)]
    exact (o₂a.mono_mem m₄₂).mono (by omega)
  · rw [L₄ pt1 (by simp) (by simp)]
    exact (o₂b.mono_mem m₄₂).mono (by omega)
  · rw [m₄ a (by omega), m₃' a ha]
  · exact K₄.mono (by simp)

set_option maxHeartbeats 32000000 in
/-- **Stage B of the front.** -/
theorem frontB_exec {w : ℕ} (hw : 2 ≤ w) (x : Data (nn MC CQ CF + 19)) {d f : ℕ}
    {Q : Mat d} {s₀ : SymAct d} {D : HData d}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hdd : x.regs dd = d)
    (heqs : VecListAt w x.mem (x.regs peqs) D.eqs.get f)
    (hr1 : GLListAt w x.mem (x.regs pr1a) (frontF M s₀ D).1.1 f)
    (hkgm : IsoMat.MatListAt w x.mem (x.regs pkgm)
      ((kerGensF M D.gens (symChain s₀ D.bits).2).map rm) f)
    (hQ : Q.PosDef) (hinv : StateInv Q (D.toHState s₀))
    (hfit : Fits w (f + costB MC Q s₀ D)) :
    ∃ y, ExecWithin w (frontB MC CQ CF) x y (costB MC Q s₀ D) ∧
      GLListAt w y.mem (y.regs pg2) (frontF M s₀ D).2.1.1 (y.regs frontier) ∧
      GLListAt w y.mem (y.regs pt2) (frontF M s₀ D).2.1.2 (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + costB MC Q s₀ D ∧
      (∀ a < f, y.mem a = x.mem a) ∧ Keeps MC CQ CF x y [pTb, pr1p, pg2, pt2, frontier] := by
  have hiso₁ : ∀ g ∈ (frontF M s₀ D).1.1, IsQIsometry Q g := (front_r₁_spec M hQ hinv).2.2
  have hinv₁ := front_r₁_inv M hQ hinv
  have hkgiso := front_kg_iso M hQ hinv
  obtain ⟨hOb, hgb, hTb⟩ := conj_bounds hQ hiso₁
    (Xs₀ := (kerGensF M D.gens (symChain s₀ D.bits).2).map rm) (Tb := eqsBasis D.eqs)
    (β₁ := vecsBits (eqsBasis D.eqs)) (rm_bits hQ hkgiso _)
    (fun t ht j => ratBits_le_vecsBits ht j)
  unfold costB at hfit ⊢
  unfold frontB
  refine WP.exists_execWithin ?_
  -- the basis of `T`
  obtain ⟨y₁, hy₁, o₁, lo₁, hi₁, m₁, k₁⟩ := eqsCall_exec MC CQ CF hw x (b := vecsBits D.eqs)
    peqs pTb (by simp) (by simp) hbeta hhalf hf heqs (num_den_le_vecsBits D.eqs)
    (hfit.of_le (by omega))
  refine WP.seq (WP.of_execWithin hy₁ ?_)
  obtain ⟨F₁, hF₁⟩ : ∃ v, y₁.regs frontier = v := ⟨_, rfl⟩
  rw [hF₁] at o₁ lo₁ hi₁
  -- `r₁.1` with inverses
  obtain ⟨y₂, hy₂, o₂, lo₂, hi₂, m₂, k₂⟩ := pairsCall_exec MC CQ CF hw y₁ (b := stepIsoB Q)
    pr1a pr1p (by simp) (by simp) (by rw [k₁ beta (by simp) (by simp)]; exact hbeta)
    (by rw [k₁ half (by simp) (by simp)]; exact hhalf) hF₁
    (by rw [k₁ pr1a (by simp) (by simp)]; exact (hr1.mono_mem m₁).mono lo₁)
    (fun g hg => iso_entries hQ (hiso₁ g hg)) (hfit.of_le (by omega))
  refine WP.seq (WP.of_execWithin hy₂ ?_)
  have K₂ := k₁.trans k₂
  obtain ⟨F₂, hF₂⟩ : ∃ v, y₂.regs frontier = v := ⟨_, rfl⟩
  rw [hF₂] at o₂ lo₂ hi₂
  have m₂' : ∀ a < f, y₂.mem a = x.mem a := fun a ha => by rw [m₂ a (by omega), m₁ a ha]
  -- the centralizer `r₂`
  obtain ⟨y₃, hy₃, o₃a, o₃b, lo₃, hi₃, m₃, k₃⟩ := conjCall_exec MC CQ CF hw y₂ (L := stepIsoL Q)
    pr1p pkgm pTb pg2 pt2 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    hQ hiso₁ hinv₁ hOb hgb (closure_digits hw hQ hiso₁) hF₂
    (by rw [K₂ dd (by simp) (by simp)]; exact hdd)
    (by rw [K₂ beta (by simp) (by simp)]; exact hbeta)
    (by rw [K₂ half (by simp) (by simp)]; exact hhalf) o₂
    (by rw [K₂ pkgm (by simp) (by simp)]; exact IsoRoundW.matListAt_mono hkgm m₂' (by omega))
    (by rw [k₂ pTb (by simp) (by simp)]; exact Proj.vecListAt_mono (o₁.mono_mem m₂) lo₂)
    hTb (hfit.of_le (by omega))
  refine WP.of_execWithin hy₃ ?_
  have K₃ := K₂.trans k₃
  refine ⟨by omega, o₃a, o₃b, by omega, by omega, fun a ha => ?_, K₃.mono (by simp)⟩
  rw [m₃ a (by omega), m₂' a ha]

set_option maxHeartbeats 32000000 in
/-- **Stage C of the front.** -/
theorem frontC_exec {w : ℕ} (hw : 2 ≤ w) (x : Data (nn MC CQ CF + 19))
    {P16 : QuotientSolvableRadicalOracle} {O15 : QuotientSocleOracle}
    {O11 : QuotientChiefSeriesOracle} {O6 : QuotientCentralizerOracle} {d f : ℕ}
    {Q : Mat d} {S : List (GL (Fin d) ℤ)} {D : HData d}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hdd : x.regs dd = d) (hone : x.regs one = 1) (htwo : x.regs two = 2)
    (hm : x.regs m = (symChain (rho0 M P16 O15 O11 O6 OL S) D.bits).1)
    (hbits : WordsAt x.mem (x.regs pbits) (chainWords D.bits) f)
    (hnb : x.regs nbits = D.bits.length)
    (hρ : RhoDataAt M P16 O15 O11 O6 OL w x.mem S (x.regs pT) (x.regs pR) (x.regs pB)
      (x.regs nB) f)
    (hg2 : GLListAt w x.mem (x.regs pg2) (frontF M (rho0 M P16 O15 O11 O6 OL S) D).2.1.1 f)
    (hQ : Q.PosDef) (hinv : StateInv Q (D.toHState (rho0 M P16 O15 O11 O6 OL S)))
    (hfit : Fits w (f + costC MC CQ P16 O15 O11 O6 Q S D)) :
    ∃ y, ExecWithin w (frontC MC CQ CF) x y (costC MC CQ P16 O15 O11 O6 Q S D) ∧
      WordsAt y.mem (y.regs pchT) (chainWords (D.bits ++ [true])) (y.regs frontier) ∧
      y.regs nb1 = D.bits.length + 1 ∧
      y.regs mh = (symChain (rho0 M P16 O15 O11 O6 OL S) D.bits).1 / 2 ∧
      IsoMat.MatListAt w y.mem (y.regs pmats) (frontF M (rho0 M P16 O15 O11 O6 OL S) D).2.2
        (y.regs frontier) ∧
      TupleTransporterW.GLPairListAt w y.mem (y.regs pg2p)
        (frontF M (rho0 M P16 O15 O11 O6 OL S) D).2.1.1 (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + costC MC CQ P16 O15 O11 O6 Q S D ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      Keeps MC CQ CF x y [pchT, nb1, mh, psymT, pn1, pmats, pg2p, frontier] := by
  have hiso₂ : ∀ g ∈ (frontF M (rho0 M P16 O15 O11 O6 OL S) D).2.1.1, IsQIsometry Q g :=
    (front_r₂_spec M hQ hinv).2.2
  have hbl : D.bits.length ≤ f := by
    have := hbits.1
    rw [length_chainWords] at this
    omega
  unfold costC at hfit ⊢
  have hfb : Fits w (D.bits.length + 1) := hfit.of_le (by omega)
  have hfm : Fits w ((symChain (rho0 M P16 O15 O11 O6 OL S) D.bits).1 / 2) :=
    hfit.of_le (by omega)
  unfold frontC
  refine WP.exists_execWithin ?_
  -- the chain extended by `true`
  obtain ⟨y₁, hy₁, o₁, fr₁, m₁, k₁⟩ := chainCall_exec MC CQ CF (w := w) x (bs := D.bits)
    (b := true) (f := f) one pchT (by simp) (by simp) (by simp) hf hnb (by rw [hone]; rfl) hbits
    (hfit.of_le (by omega))
  refine WP.seq (WP.of_execWithin hy₁ ?_)
  rw [fr₁] at o₁
  have y₁nbits : y₁.regs nbits = D.bits.length := by rw [k₁ nbits (by simp) (by simp), hnb]
  have y₁one : y₁.regs one = 1 := by rw [k₁ one (by simp) (by simp), hone]
  have y₁m : y₁.regs m = (symChain (rho0 M P16 O15 O11 O6 OL S) D.bits).1 := by
    rw [k₁ m (by simp) (by simp), hm]
  have y₁two : y₁.regs two = 2 := by rw [k₁ two (by simp) (by simp), htwo]
  -- `nbits + 1` and `m / 2`
  wram_exec [y₁nbits, y₁one, y₁m, y₁two]
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
  have k₂ : Keeps MC CQ CF y₁ x₂ [nb1, mh] := by
    intro i hi hW
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hW
    obtain ⟨h₁, h₂⟩ := hW
    subst hx₂
    simp only [Data.set_regs, Function.update_of_ne h₁, Function.update_of_ne h₂]
  have x₂nb1 : x₂.regs nb1 = D.bits.length + 1 := by subst hx₂; wram_simp
  have x₂mh : x₂.regs mh = (symChain (rho0 M P16 O15 O11 O6 OL S) D.bits).1 / 2 := by
    subst hx₂; wram_simp
  have K₂ := k₁.trans k₂
  have x₂f : x₂.regs frontier = f + D.bits.length + 1 := by
    rw [k₂ frontier (by simp) (by simp)]; exact fr₁
  have m₂' : ∀ a < f, x₂.mem a = x.mem a := fun a ha => by rw [em₂, m₁ a ha]
  -- the permutations of `r₂.1` on `Ω₁`
  obtain ⟨y₃, hy₃, o₃, lo₃, hi₃, m₃, k₃⟩ := symCall_exec MC CQ CF hw x₂
    (gens := (frontF M (rho0 M P16 O15 O11 O6 OL S) D).2.1.1) (bs := D.bits ++ [true])
    (Lg := stepIsoL Q) (L := factL P16 O15 O11 O6 S) pg2 pchT nb1 psymT
    (by simp) (by simp) (by simp) (by simp) x₂f
    (by rw [K₂ beta (by simp) (by simp)]; exact hbeta)
    (by rw [K₂ half (by simp) (by simp)]; exact hhalf)
    (by rw [K₂ pg2 (by simp) (by simp)]; exact (hg2.mono_mem m₂').mono (by omega))
    (fun g hg => iso_digits hw hQ (hiso₂ g hg))
    (by rw [K₂ pT (by simp) (by simp), K₂ pR (by simp) (by simp), K₂ pB (by simp) (by simp),
          K₂ nB (by simp) (by simp)]
        exact (hρ.mono_mem m₂').mono (by omega))
    (le_factL P16 O15 O11 O6 S)
    (by rw [k₂ pchT (by simp) (by simp), em₂]; exact o₁)
    (by rw [x₂nb1]; simp) (hfit.of_le (by omega))
  refine WP.of_execWithin hy₃ ?_
  have K₃ := K₂.trans k₃
  obtain ⟨F₃, hF₃⟩ : ∃ v, y₃.regs frontier = v := ⟨_, rfl⟩
  rw [hF₃] at o₃ lo₃ hi₃
  -- the generators of `N₁`
  obtain ⟨y₄, hy₄, o₄, lo₄, hi₄, m₄, k₄⟩ := kerCall_exec MC CQ CF hw y₃
    (α := (symChain (rho0 M P16 O15 O11 O6 OL S) (D.bits ++ [true])).2) (L := stepIsoL Q)
    (b := stepIsoB Q) pg2 psymT mh pn1 (by simp) (by simp) (by simp) (by simp) hF₃
    (by rw [k₃ mh (by simp) (by simp), x₂mh, symChain_true_fst])
    (by rw [K₃ dd (by simp) (by simp)]; exact hdd)
    (by rw [K₃ beta (by simp) (by simp)]; exact hbeta)
    (by rw [K₃ half (by simp) (by simp)]; exact hhalf)
    (by rw [K₃ pg2 (by simp) (by simp)]
        exact (hg2.mono_mem fun a ha => by rw [m₃ a (by omega), m₂' a ha]).mono (by omega))
    o₃ (fun g hg => iso_entries hQ (hiso₂ g hg)) (closure_digits hw hQ hiso₂)
    (hfit.of_le (by omega))
  refine WP.seq (WP.of_execWithin hy₄ ?_)
  have K₄ := K₃.trans k₄
  obtain ⟨F₄, hF₄⟩ : ∃ v, y₄.regs frontier = v := ⟨_, rfl⟩
  rw [hF₄] at o₄ lo₄ hi₄
  -- their matrices
  obtain ⟨y₅, hy₅, o₅, lo₅, hi₅, m₅, k₅⟩ := rmCall_exec MC CQ CF hw y₄ pn1 pmats
    (by simp) (by simp) hF₄ (by rw [K₄ dd (by simp) (by simp)]; exact hdd) o₄
    (hfit.of_le (by omega))
  refine WP.seq (WP.of_execWithin hy₅ ?_)
  have K₅ := K₄.trans k₅
  obtain ⟨F₅, hF₅⟩ : ∃ v, y₅.regs frontier = v := ⟨_, rfl⟩
  rw [hF₅] at o₅ lo₅ hi₅
  rw [kerGensF_chain_true] at o₅
  -- `r₂.1` with inverses
  have m₅' : ∀ a < f, y₅.mem a = x.mem a := fun a ha => by
    rw [m₅ a (by omega), m₄ a (by omega), m₃ a (by omega), m₂' a ha]
  obtain ⟨y₆, hy₆, o₆, lo₆, hi₆, m₆, k₆⟩ := pairsCall_exec MC CQ CF hw y₅ (b := stepIsoB Q)
    pg2 pg2p (by simp) (by simp) (by rw [K₅ beta (by simp) (by simp)]; exact hbeta)
    (by rw [K₅ half (by simp) (by simp)]; exact hhalf) hF₅
    (by rw [K₅ pg2 (by simp) (by simp)]; exact (hg2.mono_mem m₅').mono (by omega))
    (fun g hg => iso_entries hQ (hiso₂ g hg)) (hfit.of_le (by omega))
  refine WP.of_execWithin hy₆ ?_
  have K₆ := K₅.trans k₆
  have L₆ := ((k₃.trans k₄).trans k₅).trans k₆
  have m₆₁ : ∀ a < f + D.bits.length + 1, y₆.mem a = y₁.mem a := fun a ha => by
    rw [m₆ a (by omega), m₅ a (by omega), m₄ a (by omega), m₃ a (by omega), em₂]
  refine ⟨by omega, ?_, ?_, ?_, ?_, o₆, by omega, by omega, fun a ha => ?_, K₆.mono (by simp)⟩
  · rw [L₆ pchT (by simp) (by simp), k₂ pchT (by simp) (by simp)]
    exact (o₁.mono_mem m₆₁).mono (by omega)
  · rw [L₆ nb1 (by simp) (by simp)]; exact x₂nb1
  · rw [L₆ mh (by simp) (by simp)]; exact x₂mh
  · rw [k₆ pmats (by simp) (by simp)]
    exact IsoRoundW.matListAt_mono o₅ m₆ lo₆
  · rw [m₆ a (by omega), m₅' a ha]

set_option maxHeartbeats 32000000 in
/-- **The front of the halving step on the word RAM** (refines `frontF M s₀ D` for
`s₀ = rho0 …`): from a state `D` (`StateAt`), the data of `ρ` (`RhoDataAt`), `Q` positive
definite and the invariant (21), within `frontCost` instructions (which also bound the cells
used). -/
theorem front_exec {w : ℕ} (hw : 2 ≤ w) (x : Data (nn MC CQ CF + 19))
    {P16 : QuotientSolvableRadicalOracle} {O15 : QuotientSocleOracle}
    {O11 : QuotientChiefSeriesOracle} {O6 : QuotientCentralizerOracle} {d f : ℕ}
    {Q : Mat d} {S : List (GL (Fin d) ℤ)} {D : HData d}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hdd : x.regs dd = d)
    (hst : StateAt w x.mem (rho0 M P16 O15 O11 O6 OL S) D (x.regs m) (x.regs pgl) (x.regs pgp)
      (x.regs pperm) (x.regs pbits) (x.regs nbits) (x.regs peqs) f)
    (hρ : RhoDataAt M P16 O15 O11 O6 OL w x.mem S (x.regs pT) (x.regs pR) (x.regs pB)
      (x.regs nB) f)
    (hQ : Q.PosDef) (hinv : StateInv Q (D.toHState (rho0 M P16 O15 O11 O6 OL S)))
    (hfit : Fits w (f + frontCost MC CQ P16 O15 O11 O6 Q S D)) :
    ∃ y, ExecWithin w (front MC CQ CF) x y (frontCost MC CQ P16 O15 O11 O6 Q S D) ∧
      y.regs one = 1 ∧ y.regs two = 2 ∧ y.regs zero = 0 ∧
      GLListAt w y.mem (y.regs pt1) (frontF M (rho0 M P16 O15 O11 O6 OL S) D).1.2
        (y.regs frontier) ∧
      GLListAt w y.mem (y.regs pg2) (frontF M (rho0 M P16 O15 O11 O6 OL S) D).2.1.1
        (y.regs frontier) ∧
      TupleTransporterW.GLPairListAt w y.mem (y.regs pg2p)
        (frontF M (rho0 M P16 O15 O11 O6 OL S) D).2.1.1 (y.regs frontier) ∧
      GLListAt w y.mem (y.regs pt2) (frontF M (rho0 M P16 O15 O11 O6 OL S) D).2.1.2
        (y.regs frontier) ∧
      IsoMat.MatListAt w y.mem (y.regs pmats) (frontF M (rho0 M P16 O15 O11 O6 OL S) D).2.2
        (y.regs frontier) ∧
      WordsAt y.mem (y.regs pchT) (chainWords (D.bits ++ [true])) (y.regs frontier) ∧
      y.regs nb1 = D.bits.length + 1 ∧
      y.regs mh = (symChain (rho0 M P16 O15 O11 O6 OL S) D.bits).1 / 2 ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + frontCost MC CQ P16 O15 O11 O6 Q S D ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      Keeps MC CQ CF x y [one, two, zero, pS1, pr1a, pt1, pkg, pkgm, pTb, pr1p, pg2, pt2, pchT,
        nb1, mh, psymT, pn1, pmats, pg2p, frontier] := by
  obtain ⟨CA, hCA⟩ : ∃ v, costA MC Q (rho0 M P16 O15 O11 O6 OL S) D = v := ⟨_, rfl⟩
  obtain ⟨CB, hCB⟩ : ∃ v, costB MC Q (rho0 M P16 O15 O11 O6 OL S) D = v := ⟨_, rfl⟩
  obtain ⟨CC, hCC⟩ : ∃ v, costC MC CQ P16 O15 O11 O6 Q S D = v := ⟨_, rfl⟩
  have hc : frontCost MC CQ P16 O15 O11 O6 Q S D = CA + CB + CC := by
    unfold frontCost; rw [hCA, hCB, hCC]
  rw [hc] at hfit ⊢
  -- stage A
  obtain ⟨y₁, hy₁, y₁one, y₁two, y₁zero, o₁a, o₁b, o₁c, lo₁, hi₁, m₁, k₁⟩ :=
    frontA_exec MC CQ CF hw x hbeta hhalf hf hdd hst hQ hinv
      (hfit.of_le (by rw [hCA]; omega))
  rw [hCA] at hi₁
  obtain ⟨F₁, hF₁⟩ : ∃ v, y₁.regs frontier = v := ⟨_, rfl⟩
  rw [hF₁] at o₁a o₁b o₁c lo₁ hi₁
  -- stage B
  obtain ⟨y₂, hy₂, o₂a, o₂b, lo₂, hi₂, m₂, k₂⟩ :=
    frontB_exec MC CQ CF hw y₁ (Q := Q) (s₀ := rho0 M P16 O15 O11 O6 OL S) (D := D)
      (by rw [k₁ beta (by simp) (by simp)]; exact hbeta)
      (by rw [k₁ half (by simp) (by simp)]; exact hhalf) hF₁
      (by rw [k₁ dd (by simp) (by simp)]; exact hdd)
      (by rw [k₁ peqs (by simp) (by simp)]; exact Proj.vecListAt_mono (hst.eqs.mono_mem m₁) lo₁)
      o₁a o₁c hQ hinv (hfit.of_le (by rw [hCB]; omega))
  rw [hCB] at hi₂
  obtain ⟨F₂, hF₂⟩ : ∃ v, y₂.regs frontier = v := ⟨_, rfl⟩
  rw [hF₂] at o₂a o₂b lo₂ hi₂
  have K₂ := k₁.trans k₂
  have m₂' : ∀ a < f, y₂.mem a = x.mem a := fun a ha => by rw [m₂ a (by omega), m₁ a ha]
  -- stage C
  obtain ⟨y₃, hy₃, o₃a, o₃b, o₃c, o₃d, o₃e, lo₃, hi₃, m₃, k₃⟩ :=
    frontC_exec MC CQ CF hw y₂ (Q := Q) (S := S) (D := D)
      (by rw [K₂ beta (by simp) (by simp)]; exact hbeta)
      (by rw [K₂ half (by simp) (by simp)]; exact hhalf) hF₂
      (by rw [K₂ dd (by simp) (by simp)]; exact hdd)
      (by rw [k₂ one (by simp) (by simp)]; exact y₁one)
      (by rw [k₂ two (by simp) (by simp)]; exact y₁two)
      (by rw [K₂ m (by simp) (by simp)]; exact hst.m_eq)
      (by rw [K₂ pbits (by simp) (by simp)]; exact (hst.bits.mono_mem m₂').mono (by omega))
      (by rw [K₂ nbits (by simp) (by simp)]; exact hst.nbits_eq)
      (by rw [K₂ pT (by simp) (by simp), K₂ pR (by simp) (by simp), K₂ pB (by simp) (by simp),
            K₂ nB (by simp) (by simp)]
          exact (hρ.mono_mem m₂').mono (by omega))
      o₂a hQ hinv (hfit.of_le (by rw [hCC]; omega))
  rw [hCC] at hi₃
  have K₃ := K₂.trans k₃
  have L₃ := k₂.trans k₃
  have m₃₁ : ∀ a < F₁, y₃.mem a = y₁.mem a := fun a ha => by rw [m₃ a (by omega), m₂ a ha]
  have m₃₂ : ∀ a < F₂, y₃.mem a = y₂.mem a := m₃
  unfold front
  refine WP.exists_execWithin ?_
  refine WP.seq (WP.of_execWithin hy₁ ?_)
  refine WP.seq (WP.of_execWithin hy₂ ?_)
  refine WP.of_execWithin hy₃ ⟨by omega, ?_, ?_, ?_, ?_, ?_, o₃e, ?_, o₃d, o₃a, o₃b, o₃c,
    by omega, by omega, fun a ha => ?_, K₃.mono (by simp)⟩
  · rw [L₃ one (by simp) (by simp)]; exact y₁one
  · rw [L₃ two (by simp) (by simp)]; exact y₁two
  · rw [L₃ zero (by simp) (by simp)]; exact y₁zero
  · rw [L₃ pt1 (by simp) (by simp)]; exact (o₁b.mono_mem m₃₁).mono (by omega)
  · rw [k₃ pg2 (by simp) (by simp)]; exact (o₂a.mono_mem m₃₂).mono (by omega)
  · rw [k₃ pt2 (by simp) (by simp)]; exact (o₂b.mono_mem m₃₂).mono (by omega)
  · rw [m₃ a (by omega), m₂' a ha]

end Stages

end StepW

end SingleExponentialLIP.WordRAM.Lemma16W
