import SingleExponentialLIP.WordRAM.Linear.Lemma16WStep6
import SingleExponentialLIP.WordRAM.Linear.Lemma16WStep7

/-!
# Lemma 16 on the word RAM: the halving step as a `StepCode`

The halving step `halvingStepD M FO s₀ D` (Lemma 14 of *Lattice Isomorphism in Single-Exponential
Time via the Geometry of Shortest Vectors*, Section 5.1, on first-order states;
`WordRAM/Linear/Lemma16WF.lean`) on the word RAM, as an instance of the contract `StepCode` of
`WordRAM/Linear/Lemma16WLoop.lean`, from the codes of constructive membership `MC`, of [LST26]
`CQ` (through Lemma 10's action `ρ`, `SymListW`) and of [LLL82] `CF` (`SummandW`). No numbered
statement of the paper is proved here.

## The program `StepW.step MC CQ CF`

`halvingStepD M FO s₀ D` is `halvingStepD_eq_front`: the front `frontF` (`StepW.front`,
`Lemma16WStep4.lean`), the summand `summandF FO d mats₁ D.eqs` (`SummandW`), then on a balanced
selection the balanced tail `balTailF` (`BalTailW`) and on a large summand the product of the
transversals `prodTransversal r₁.2 r₂.2` (`GLPairsOfW` twice, `ProdTransW`) and the homogeneous
part `homStepD` (`StepW.hom`, `Lemma16WStep5.lean`–`Lemma16WStep7.lean`). The validity of the
homogeneous part (`HomValid`) comes from Lemma 14's argument at Level F (`large_inv`, the
transversals and generators being isometries).

## Main results

* `StepW.hom_exec`: the homogeneous part (`homStepD`) in `StepOutAt` form.
* `StepW.stepTime`: the instruction bound, the sum of the routines' bounds at the bit lengths of
  `Q`, of the equations and of the intermediate bases, and at the actual lengths; the expensive
  parts are charged only on the branch that runs them.
* **`StepW.step_exec`**: the `StepCode` contract, and **`stepCode MC CQ CF : StepCode M FO P16 O15
  O11 O6 OL`**, whose program `StepW.step MC CQ CF` depends only on the three codes
  (`stepCode_code`, `rfl`).
-/

namespace SingleExponentialLIP.WordRAM.Lemma16W

open Cslib.WordRAM Cslib.WordRAM.Multiword
open Algorithm Algorithm.Isotypic Algorithm.BalancedSplitF Algorithm.PairStabilizer
open scoped Matrix

namespace StepW

variable {M : MembershipOracle} {OL : SimpleQuotientRepOracle} {FO : FactorOracle}

section Execs

variable (MC : MembershipCode M) (CQ : SimpleQuotientRepCode OL) (CF : FactorCode FO)

set_option maxHeartbeats 64000000 in
/-- **The homogeneous part of the halving step on the word RAM** (refines `homStepD`): under
`HomValid`, from the front of the step in the scratch registers, the outcome in `StepOutAt` form,
within `homCost …` instructions (which also bound the cells used). -/
theorem hom_exec {w : ℕ} (hw : 2 ≤ w) (x : Data (nn MC CQ CF + 19))
    {P16 : QuotientSolvableRadicalOracle} {O15 : QuotientSocleOracle}
    {O11 : QuotientChiefSeriesOracle} {O6 : QuotientCentralizerOracle} {d f : ℕ}
    {Q : Mat d} {S : List (GL (Fin d) ℤ)} {D : HData d} {g₀ : List (GL (Fin d) ℤ)}
    {mats₁ : List (Mat d)} {eqs' : List (Vec d)} {tr : List (GL (Fin d) ℤ)}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hdd : x.regs dd = d) (hone : x.regs one = 1) (hzero : x.regs zero = 0)
    (hm : x.regs m = (symChain (rho0 M P16 O15 O11 O6 OL S) D.bits).1)
    (hbits : WordsAt x.mem (x.regs pbits) (chainWords D.bits) f)
    (hnb : x.regs nbits = D.bits.length)
    (hρ : RhoDataAt M P16 O15 O11 O6 OL w x.mem S (x.regs pT) (x.regs pR) (x.regs pB)
      (x.regs nB) f)
    (hchT : WordsAt x.mem (x.regs pchT) (chainWords (D.bits ++ [true])) f)
    (hnb1 : x.regs nb1 = D.bits.length + 1)
    (hmh : x.regs mh = (symChain (rho0 M P16 O15 O11 O6 OL S) D.bits).1 / 2)
    (hg0p : TupleTransporterW.GLPairListAt w x.mem (x.regs pg2p) g₀ f)
    (hmats : IsoMat.MatListAt w x.mem (x.regs pmats) mats₁ f)
    (heqs : VecListAt w x.mem (x.regs psum) eqs'.get f)
    (htr : TupleTransporterW.GLPairListAt w x.mem (x.regs ptr) tr f)
    (hv : HomValid Q g₀ mats₁ eqs' tr)
    (hfit : Fits w (f + homCost MC CQ CF P16 O15 O11 O6 Q S D g₀ mats₁ eqs' tr)) :
    ∃ y, ExecWithin w (hom MC CQ CF) x y (homCost MC CQ CF P16 O15 O11 O6 Q S D g₀ mats₁ eqs' tr) ∧
      StepOutAt w y.mem (rho0 M P16 O15 O11 O6 OL S)
        (homStepD M FO (rho0 M P16 O15 O11 O6 OL S) D g₀ mats₁ eqs' tr)
        (y.regs tag) (y.regs oH) (y.regs oT) (y.regs oS) (y.regs m) (y.regs pgl) (y.regs pgp)
        (y.regs pperm) (y.regs pbits) (y.regs nbits) (y.regs peqs) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧
      y.regs frontier ≤ f + homCost MC CQ CF P16 O15 O11 O6 Q S D g₀ mats₁ eqs' tr ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      Keeps MC CQ CF x y [pTb2, pBb, pAb, rk1, rk2, m, pgl, pgp, pperm, pbits, nbits, peqs, tag,
        oH, oT, oS, pr3a, pr3b, pchF, mh2, psym3, pn2, pn2m, pr3p, pr4a, pr4b, psym4, pn2b,
        pmats2, pr3bp, pr4bp, pp, stag2, psum2, pr4p, frontier] := by
  obtain ⟨CH, hCH⟩ : ∃ v, homFCost Q mats₁ eqs' = v := ⟨_, rfl⟩
  obtain ⟨CL, hCL⟩ : ∃ v, homLeCost MC CQ P16 O15 O11 O6 Q S D g₀ mats₁ eqs' tr = v := ⟨_, rfl⟩
  obtain ⟨CG, hCG⟩ : ∃ v, homGtCost MC CQ CF P16 O15 O11 O6 Q S D g₀ mats₁ eqs' tr = v :=
    ⟨_, rfl⟩
  have hc : homCost MC CQ CF P16 O15 O11 O6 Q S D g₀ mats₁ eqs' tr =
      CH + (if resRank (eqsBasis eqs') (algBasis mats₁) ≤
        resRank (eqsBasis eqs') (centBasis eqs' (eqsBasis eqs') mats₁) then CL else CG) + 4 := by
    unfold homCost; rw [hCH, hCL, hCG]
  rw [hc] at hfit ⊢
  have hfit₀ : Fits w (f + CH) := hfit.of_le (by omega)
  -- the front of the homogeneous part
  obtain ⟨y₁, hy₁, o₁a, o₁b, r₁, r₂, lo₁, hi₁, m₁, k₁⟩ := homF_exec MC CQ CF hw x (Q := Q)
    hbeta hhalf hf hdd heqs hmats hv.matsB hv.matsI (by rw [hCH]; exact hfit₀)
  rw [hCH] at hi₁
  obtain ⟨F₁, hF₁⟩ : ∃ v, y₁.regs frontier = v := ⟨_, rfl⟩
  rw [hF₁] at o₁a o₁b lo₁ hi₁
  have m₁f : ∀ a < f, y₁.mem a = x.mem a := m₁
  unfold hom
  refine WP.exists_execWithin ?_
  refine WP.seq (WP.of_execWithin hy₁ ?_)
  refine WP.branch_lt r₂ r₁ (fun hlt => ?_) (fun hnlt => ?_)
  · -- the case `J = B`
    have hgt : ¬resRank (eqsBasis eqs') (algBasis mats₁) ≤
        resRank (eqsBasis eqs') (centBasis eqs' (eqsBasis eqs') mats₁) := by omega
    rw [ite_eq_right hgt] at hfit ⊢
    obtain ⟨y₂, hy₂, o₂, lo₂, hi₂, m₂, k₂⟩ := homGt_exec MC CQ CF hw y₁ (Q := Q) (S := S)
      (D := D) (g₀ := g₀) (mats₁ := mats₁) (eqs' := eqs') (tr := tr)
      (by rw [k₁ beta (by simp) (by simp)]; exact hbeta)
      (by rw [k₁ half (by simp) (by simp)]; exact hhalf) hF₁
      (by rw [k₁ dd (by simp) (by simp)]; exact hdd)
      (by rw [k₁ one (by simp) (by simp)]; exact hone)
      (by rw [k₁ zero (by simp) (by simp)]; exact hzero)
      (by rw [k₁ m (by simp) (by simp)]; exact hm)
      (by rw [k₁ pbits (by simp) (by simp)]; exact (hbits.mono_mem m₁f).mono lo₁)
      (by rw [k₁ nbits (by simp) (by simp)]; exact hnb)
      (by rw [k₁ pT (by simp) (by simp), k₁ pR (by simp) (by simp), k₁ pB (by simp) (by simp),
            k₁ nB (by simp) (by simp)]
          exact (hρ.mono_mem m₁f).mono lo₁)
      (by rw [k₁ nb1 (by simp) (by simp)]; exact hnb1)
      (by rw [k₁ mh (by simp) (by simp)]; exact hmh)
      (by rw [k₁ pg2p (by simp) (by simp)]; exact (hg0p.mono_mem m₁f).mono lo₁)
      (by rw [k₁ psum (by simp) (by simp)]; exact Proj.vecListAt_mono (heqs.mono_mem m₁f) lo₁)
      (by rw [k₁ ptr (by simp) (by simp)]; exact (htr.mono_mem m₁f).mono lo₁)
      o₁a o₁b hv hgt (by rw [hCG]; exact hfit.of_le (by omega))
    rw [hCG] at hy₂ hi₂
    refine WP.of_execWithin hy₂ ⟨by omega, o₂, by omega, by omega, fun a ha => ?_,
      (k₁.trans k₂).mono (by simp)⟩
    rw [m₂ a (by omega), m₁ a ha]
  · -- the case `J = A`
    have hle : resRank (eqsBasis eqs') (algBasis mats₁) ≤
        resRank (eqsBasis eqs') (centBasis eqs' (eqsBasis eqs') mats₁) := by omega
    rw [ite_eq_left hle] at hfit ⊢
    obtain ⟨y₂, hy₂, o₂, lo₂, hi₂, m₂, k₂⟩ := homLe_exec MC CQ CF hw y₁ (Q := Q) (S := S)
      (D := D) (g₀ := g₀) (mats₁ := mats₁) (eqs' := eqs') (tr := tr)
      (by rw [k₁ beta (by simp) (by simp)]; exact hbeta)
      (by rw [k₁ half (by simp) (by simp)]; exact hhalf) hF₁
      (by rw [k₁ dd (by simp) (by simp)]; exact hdd)
      (by rw [k₁ one (by simp) (by simp)]; exact hone)
      (by rw [k₁ pT (by simp) (by simp), k₁ pR (by simp) (by simp), k₁ pB (by simp) (by simp),
            k₁ nB (by simp) (by simp)]
          exact (hρ.mono_mem m₁f).mono lo₁)
      (by rw [k₁ pchT (by simp) (by simp)]; exact (hchT.mono_mem m₁f).mono lo₁)
      (by rw [k₁ nb1 (by simp) (by simp)]; exact hnb1)
      (by rw [k₁ mh (by simp) (by simp)]; exact hmh)
      (by rw [k₁ pg2p (by simp) (by simp)]; exact (hg0p.mono_mem m₁f).mono lo₁)
      (by rw [k₁ pmats (by simp) (by simp)]; exact IsoRoundW.matListAt_mono hmats m₁f lo₁)
      (by rw [k₁ psum (by simp) (by simp)]; exact Proj.vecListAt_mono (heqs.mono_mem m₁f) lo₁)
      (by rw [k₁ ptr (by simp) (by simp)]; exact (htr.mono_mem m₁f).mono lo₁)
      o₁a hv hle (by rw [hCL]; exact hfit.of_le (by omega))
    rw [hCL] at hy₂ hi₂
    refine WP.of_execWithin hy₂ ⟨by omega, o₂, by omega, by omega, fun a ha => ?_,
      (k₁.trans k₂).mono (by simp)⟩
    rw [m₂ a (by omega), m₁ a ha]

end Execs

/-! ### The halving step -/

section Step

variable {d : ℕ}

/-- The halving step through its front, for a balanced selection. -/
theorem halvingStepD_bal (M : MembershipOracle) (FO : FactorOracle) (s₀ : SymAct d)
    (D : HData d) {I : List ℕ} (hp : pickF d (dimsF FO (frontF M s₀ D).2.2 D.eqs) = .balanced I) :
    halvingStepD M FO s₀ D = balTailF M (frontF M s₀ D).2.1.1
      (eqsBasis (D.eqs ++ rowsOf (sumMat FO (frontF M s₀ D).2.2 I))) (frontF M s₀ D).1.2
      (frontF M s₀ D).2.1.2 := by
  rw [halvingStepD_eq_front, hp]

/-- The halving step through its front, for a large summand. -/
theorem halvingStepD_large (M : MembershipOracle) (FO : FactorOracle) (s₀ : SymAct d)
    (D : HData d) {i : ℕ} (hp : pickF d (dimsF FO (frontF M s₀ D).2.2 D.eqs) = .large i) :
    halvingStepD M FO s₀ D = homStepD M FO s₀ D (frontF M s₀ D).2.1.1 (frontF M s₀ D).2.2
      (D.eqs ++ rowsOf (sumMat FO (frontF M s₀ D).2.2 [i]))
      (prodTransversal (frontF M s₀ D).1.2 (frontF M s₀ D).2.1.2) := by
  rw [halvingStepD_eq_front, hp]

variable (MC : MembershipCode M) (CQ : SimpleQuotientRepCode OL) (CF : FactorCode FO)

/-- **The halving step on the word RAM**: the front, the summand, then the balanced tail or the
product of the transversals and the homogeneous part. The program depends only on `MC`, `CQ`,
`CF`. -/
def step : Code .standard (nn MC CQ CF + 19) := ram[
  ⟪front MC CQ CF⟫; ⟪sumCall MC CQ CF pmats peqs stag psum⟫;
  if stag = one then [ ⟪balCall MC CQ CF⟫; oS ← psum; tag ← zero ]
  else [ ⟪pairsCall MC CQ CF pt1 pt1p⟫; ⟪pairsCall MC CQ CF pt2 pt2p⟫;
    ⟪prodCall MC CQ CF pt1p pt2p ptr⟫; ⟪hom MC CQ CF⟫ ] ]

variable (P16 : QuotientSolvableRadicalOracle) (O15 : QuotientSocleOracle)
  (O11 : QuotientChiefSeriesOracle) (O6 : QuotientCentralizerOracle)

/-- **The instruction bound of the halving step** (it also bounds the cells used): the front, the
summand, and on a balanced selection the balanced tail, on a large summand the product of the
transversals and the homogeneous part; all at the bit lengths of `Q`, of the equations and of the
intermediate bases, and at the actual lengths. -/
def stepTime (_w : ℕ) {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℚ) (S : List (GL (Fin d) ℤ))
    (D : HData d) : ℕ :=
  frontCost MC CQ P16 O15 O11 O6 Q S D +
    sumC CF Q (frontF M (rho0 M P16 O15 O11 O6 OL S) D).2.2 D.eqs +
    (if (summandF FO d (frontF M (rho0 M P16 O15 O11 O6 OL S) D).2.2 D.eqs).1 = true then
      BalTailW.cost MC Q (frontF M (rho0 M P16 O15 O11 O6 OL S) D).2.1.1
        (summandF FO d (frontF M (rho0 M P16 O15 O11 O6 OL S) D).2.2 D.eqs).2
        (frontF M (rho0 M P16 O15 O11 O6 OL S) D).1.2
        (frontF M (rho0 M P16 O15 O11 O6 OL S) D).2.1.2
        (vecsBits (summandF FO d (frontF M (rho0 M P16 O15 O11 O6 OL S) D).2.2 D.eqs).2) + 22
    else
      pairsC (frontF M (rho0 M P16 O15 O11 O6 OL S) D).1.2.length d (stepIsoB Q) +
        pairsC (frontF M (rho0 M P16 O15 O11 O6 OL S) D).2.1.2.length d (stepIsoB Q) +
        prodC (frontF M (rho0 M P16 O15 O11 O6 OL S) D).1.2.length
          (frontF M (rho0 M P16 O15 O11 O6 OL S) D).2.1.2.length d (stepIsoL Q) +
        homCost MC CQ CF P16 O15 O11 O6 Q S D (frontF M (rho0 M P16 O15 O11 O6 OL S) D).2.1.1
          (frontF M (rho0 M P16 O15 O11 O6 OL S) D).2.2
          (summandF FO d (frontF M (rho0 M P16 O15 O11 O6 OL S) D).2.2 D.eqs).2
          (prodTransversal (frontF M (rho0 M P16 O15 O11 O6 OL S) D).1.2
            (frontF M (rho0 M P16 O15 O11 O6 OL S) D).2.1.2)) + 10

set_option maxHeartbeats 64000000 in
/-- **The halving step on the word RAM** (refines `halvingStepD M FO (rho0 …) D` exactly), in the
shape of the contract `StepCode`: from the state `D` (`StateAt`) and the data of Lemma 10's action
(`RhoDataAt`) in the role registers, under `StepValid` and with `f + stepTime …` fitting a word,
the program writes the outcome `StepOutAt` within `stepTime MC CQ CF P16 O15 O11 O6 w Q S D`
instructions (which also bound the cells used); memory below `f`, the data of `ρ`, `d`, `radix w`
and `w / 2` are unchanged. -/
theorem step_exec {w : ℕ} (x : Data (nn MC CQ CF + 19)) {d f : ℕ}
    {Q : Matrix (Fin d) (Fin d) ℚ} {S : List (GL (Fin d) ℤ)} {D : HData d} (hw : 2 ≤ w)
    (hbeta : x.regs (SR.beta (nn MC CQ CF)) = radix w)
    (hhalf : x.regs (SR.half (nn MC CQ CF)) = w / 2)
    (hf : x.regs (SR.frontier (nn MC CQ CF)) = f) (hdd : x.regs (SR.dd (nn MC CQ CF)) = d)
    (hst : StateAt w x.mem (rho0 M P16 O15 O11 O6 OL S) D (x.regs (SR.m (nn MC CQ CF)))
      (x.regs (SR.pgl (nn MC CQ CF))) (x.regs (SR.pgp (nn MC CQ CF)))
      (x.regs (SR.pperm (nn MC CQ CF))) (x.regs (SR.pbits (nn MC CQ CF)))
      (x.regs (SR.nbits (nn MC CQ CF))) (x.regs (SR.peqs (nn MC CQ CF))) f)
    (hρ : RhoDataAt M P16 O15 O11 O6 OL w x.mem S (x.regs (SR.pT (nn MC CQ CF)))
      (x.regs (SR.pR (nn MC CQ CF))) (x.regs (SR.pB (nn MC CQ CF))) (x.regs (SR.nB (nn MC CQ CF)))
      f)
    (hv : StepValid (rho0 M P16 O15 O11 O6 OL S) Q S D)
    (hfit : Fits w (f + stepTime MC CQ CF P16 O15 O11 O6 w Q S D)) :
    CitedRun w (step MC CQ CF) x (SR.frontier (nn MC CQ CF))
      [SR.pT (nn MC CQ CF), SR.pR (nn MC CQ CF), SR.pB (nn MC CQ CF), SR.nB (nn MC CQ CF),
        SR.dd (nn MC CQ CF), SR.beta (nn MC CQ CF), SR.half (nn MC CQ CF)] f
      (stepTime MC CQ CF P16 O15 O11 O6 w Q S D) fun y =>
        StepOutAt w y.mem (rho0 M P16 O15 O11 O6 OL S)
          (halvingStepD M FO (rho0 M P16 O15 O11 O6 OL S) D)
          (y.regs (SR.tag (nn MC CQ CF))) (y.regs (SR.oH (nn MC CQ CF)))
          (y.regs (SR.oT (nn MC CQ CF))) (y.regs (SR.oS (nn MC CQ CF)))
          (y.regs (SR.m (nn MC CQ CF))) (y.regs (SR.pgl (nn MC CQ CF)))
          (y.regs (SR.pgp (nn MC CQ CF))) (y.regs (SR.pperm (nn MC CQ CF)))
          (y.regs (SR.pbits (nn MC CQ CF))) (y.regs (SR.nbits (nn MC CQ CF)))
          (y.regs (SR.peqs (nn MC CQ CF))) (y.regs (SR.frontier (nn MC CQ CF))) := by
  obtain ⟨hQ, -, -, hinv, -, -⟩ := hv
  show CitedRun w (step MC CQ CF) x frontier [pT, pR, pB, nB, dd, beta, half] f
      (stepTime MC CQ CF P16 O15 O11 O6 w Q S D) fun y =>
        StepOutAt w y.mem (rho0 M P16 O15 O11 O6 OL S)
          (halvingStepD M FO (rho0 M P16 O15 O11 O6 OL S) D)
          (y.regs tag) (y.regs oH) (y.regs oT) (y.regs oS) (y.regs m) (y.regs pgl) (y.regs pgp)
          (y.regs pperm) (y.regs pbits) (y.regs nbits) (y.regs peqs) (y.regs frontier)
  have hbeta' : x.regs beta = radix w := hbeta
  have hhalf' : x.regs half = w / 2 := hhalf
  have hf' : x.regs frontier = f := hf
  have hdd' : x.regs dd = d := hdd
  have hst' : StateAt w x.mem (rho0 M P16 O15 O11 O6 OL S) D (x.regs m) (x.regs pgl) (x.regs pgp)
      (x.regs pperm) (x.regs pbits) (x.regs nbits) (x.regs peqs) f := hst
  have hρ' : RhoDataAt M P16 O15 O11 O6 OL w x.mem S (x.regs pT) (x.regs pR) (x.regs pB)
      (x.regs nB) f := hρ
  -- Level F
  have hiso₁ := (front_tr_iso M hQ hinv).1
  have hiso₂ := (front_tr_iso M hQ hinv).2
  have hisoG₂ := (front_r₂_spec M hQ hinv).2.2
  have hisoN₁ := front_n₁_iso M hQ hinv
  have hmatsI : ∀ X ∈ (frontF M (rho0 M P16 O15 O11 O6 OL S) D).2.2,
      IsoAlg.Scaled X 1 (2 ^ stepIsoB Q) := fun X hX => by
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hX
    exact scaled_rm (iso_entries hQ (hisoN₁ g hg))
  have hmatsB : ∀ X ∈ (frontF M (rho0 M P16 O15 O11 O6 OL S) D).2.2, ∀ i j,
      ratBits (X i j) ≤ 2 * (stepIsoB Q + 1) := fun X hX i j => by
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hX
    exact HalvingToolsW.ratBits_rm_le (iso_entries hQ (hisoN₁ g hg)) i j
  -- the costs
  obtain ⟨CFr, hCFr⟩ : ∃ v, frontCost MC CQ P16 O15 O11 O6 Q S D = v := ⟨_, rfl⟩
  obtain ⟨CS, hCS⟩ : ∃ v, sumC CF Q (frontF M (rho0 M P16 O15 O11 O6 OL S) D).2.2 D.eqs = v :=
    ⟨_, rfl⟩
  have hc : stepTime MC CQ CF P16 O15 O11 O6 w Q S D = CFr + CS +
      (if (summandF FO d (frontF M (rho0 M P16 O15 O11 O6 OL S) D).2.2 D.eqs).1 = true then
        BalTailW.cost MC Q (frontF M (rho0 M P16 O15 O11 O6 OL S) D).2.1.1
          (summandF FO d (frontF M (rho0 M P16 O15 O11 O6 OL S) D).2.2 D.eqs).2
          (frontF M (rho0 M P16 O15 O11 O6 OL S) D).1.2
          (frontF M (rho0 M P16 O15 O11 O6 OL S) D).2.1.2
          (vecsBits (summandF FO d (frontF M (rho0 M P16 O15 O11 O6 OL S) D).2.2 D.eqs).2) + 22
      else
        pairsC (frontF M (rho0 M P16 O15 O11 O6 OL S) D).1.2.length d (stepIsoB Q) +
          pairsC (frontF M (rho0 M P16 O15 O11 O6 OL S) D).2.1.2.length d (stepIsoB Q) +
          prodC (frontF M (rho0 M P16 O15 O11 O6 OL S) D).1.2.length
            (frontF M (rho0 M P16 O15 O11 O6 OL S) D).2.1.2.length d (stepIsoL Q) +
          homCost MC CQ CF P16 O15 O11 O6 Q S D (frontF M (rho0 M P16 O15 O11 O6 OL S) D).2.1.1
            (frontF M (rho0 M P16 O15 O11 O6 OL S) D).2.2
            (summandF FO d (frontF M (rho0 M P16 O15 O11 O6 OL S) D).2.2 D.eqs).2
            (prodTransversal (frontF M (rho0 M P16 O15 O11 O6 OL S) D).1.2
              (frontF M (rho0 M P16 O15 O11 O6 OL S) D).2.1.2)) + 10 := by
    unfold stepTime; rw [hCFr, hCS]
  rw [hc] at hfit ⊢
  -- the front
  obtain ⟨y₁, hy₁, y₁one, -, y₁zero, ot1, og2, og2p, ot2, omats, ochT, onb1, omh, lo₁, hi₁, m₁,
    k₁⟩ := front_exec MC CQ CF hw x hbeta' hhalf' hf' hdd' hst' hρ' hQ hinv
      (by rw [hCFr]; exact hfit.of_le (by omega))
  rw [hCFr] at hi₁
  obtain ⟨F₁, hF₁⟩ : ∃ v, y₁.regs frontier = v := ⟨_, rfl⟩
  rw [hF₁] at ot1 og2 og2p ot2 omats ochT lo₁ hi₁
  have hm₁ : ∀ a < f, y₁.mem a = x.mem a := m₁
  -- the summand
  have hS₂ : SummandW.alloc CF (frontF M (rho0 M P16 O15 O11 O6 OL S) D).2.2 D.eqs.length
      (2 ^ stepIsoB Q) (vecsBits D.eqs) + 20 ≤ CS := by rw [← hCS]; unfold sumC; omega
  have hT₂ : SummandW.time CF (frontF M (rho0 M P16 O15 O11 O6 OL S) D).2.2 D.eqs.length
      (2 ^ stepIsoB Q) (vecsBits D.eqs) + 20 ≤ CS := by rw [← hCS]; unfold sumC; omega
  obtain ⟨y₂, hy₂, otag, osum, lo₂, hi₂, m₂, k₂⟩ := sumCall_exec MC CQ CF hw y₁
    (mats := (frontF M (rho0 M P16 O15 O11 O6 OL S) D).2.2) (eqs := D.eqs) (N := 2 ^ stepIsoB Q)
    (be := vecsBits D.eqs) pmats peqs stag psum (by simp) (by simp) (by simp) (by simp)
    (by simp) (by simp) (by rw [k₁ beta (by simp) (by simp)]; exact hbeta')
    (by rw [k₁ half (by simp) (by simp)]; exact hhalf') hF₁
    (by rw [k₁ dd (by simp) (by simp)]; exact hdd') omats
    (by rw [k₁ peqs (by simp) (by simp)]; exact Proj.vecListAt_mono (hst'.eqs.mono_mem hm₁) lo₁)
    hmatsI (fun v hv j => ratBits_le_vecsBits hv j)
    (hfit.of_le (by omega))
  have K₂ := k₁.trans k₂
  obtain ⟨F₂, hF₂⟩ : ∃ v, y₂.regs frontier = v := ⟨_, rfl⟩
  rw [hF₂] at osum lo₂ hi₂
  have m₂₁ : ∀ a < F₁, y₂.mem a = y₁.mem a := m₂
  have m₂' : ∀ a < f, y₂.mem a = x.mem a := fun a ha => by rw [m₂ a (by omega), hm₁ a ha]
  have y₂one : y₂.regs one = 1 := by rw [k₂ one (by simp) (by simp), y₁one]
  unfold CitedRun step
  refine WP.exists_execWithin ?_
  refine WP.seq (WP.of_execWithin hy₁ ?_)
  refine WP.seq (WP.of_execWithin hy₂ ?_)
  by_cases hsf : (summandF FO d (frontF M (rho0 M P16 O15 O11 O6 OL S) D).2.2 D.eqs).1 = true
  · -- a balanced selection: the balanced tail
    obtain ⟨I, hp⟩ := (summandF_fst_iff _ _).1 hsf
    rw [ite_eq_left hsf] at hfit ⊢
    rw [ite_eq_left hsf] at otag
    rw [halvingStepD_bal M FO _ D hp]
    have hSb := summandF_of_balanced hp
    refine WP.branch_eq otag y₂one (fun _ => ?_) (fun h => absurd rfl h)
    obtain ⟨y₃, hy₃, o₃H, o₃T, lo₃, hi₃, m₃, k₃⟩ := balCall_exec MC CQ CF hw y₂ (Q := Q)
      (g₂ := (frontF M (rho0 M P16 O15 O11 O6 OL S) D).2.1.1)
      (t₁ := (frontF M (rho0 M P16 O15 O11 O6 OL S) D).1.2)
      (t₂ := (frontF M (rho0 M P16 O15 O11 O6 OL S) D).2.1.2)
      (Sb := (summandF FO d (frontF M (rho0 M P16 O15 O11 O6 OL S) D).2.2 D.eqs).2)
      (βS := vecsBits (summandF FO d (frontF M (rho0 M P16 O15 O11 O6 OL S) D).2.2 D.eqs).2)
      (by rw [K₂ beta (by simp) (by simp)]; exact hbeta')
      (by rw [K₂ half (by simp) (by simp)]; exact hhalf') hF₂
      (by rw [K₂ dd (by simp) (by simp)]; exact hdd')
      (by rw [k₂ pg2p (by simp) (by simp)]; exact (og2p.mono_mem m₂₁).mono lo₂) osum
      (by rw [k₂ pt1 (by simp) (by simp)]; exact (ot1.mono_mem m₂₁).mono lo₂)
      (by rw [k₂ pt2 (by simp) (by simp)]; exact (ot2.mono_mem m₂₁).mono lo₂)
      hQ hisoG₂ hiso₁ hiso₂ (fun v hv j => ratBits_le_vecsBits hv j) (hfit.of_le (by omega))
    refine WP.seq (WP.of_execWithin hy₃ ?_)
    have K₃ := K₂.trans k₃
    obtain ⟨F₃, hF₃⟩ : ∃ v, y₃.regs frontier = v := ⟨_, rfl⟩
    rw [hF₃] at o₃H o₃T lo₃ hi₃
    have y₃psum : y₃.regs psum = y₂.regs psum := k₃ psum (by simp) (by simp)
    have y₃zero : y₃.regs zero = 0 := by rw [(k₂.trans k₃) zero (by simp) (by simp), y₁zero]
    obtain ⟨P₂, hP₂⟩ : ∃ v, y₂.regs psum = v := ⟨_, rfl⟩
    rw [hP₂] at osum y₃psum
    wram_exec [y₃psum, y₃zero, hF₃]
    have hSb2 : (summandF FO d (frontF M (rho0 M P16 O15 O11 O6 OL S) D).2.2 D.eqs).2 =
        eqsBasis (D.eqs ++ rowsOf (sumMat FO (frontF M (rho0 M P16 O15 O11 O6 OL S) D).2.2 I)) := by
      rw [hSb]
    rw [hSb2] at osum o₃H o₃T
    refine ⟨?_, by wram_simp [hF₃]; omega, by wram_simp [hF₃]; omega, fun a ha => ?_,
      fun i hi => ?_⟩
    · beta_reduce
      refine ⟨?_, ?_, ?_, ?_⟩
      · wram_simp
      · wram_simp [hF₃]; exact o₃H
      · wram_simp [hF₃]; exact o₃T
      · wram_simp [hF₃]
        exact Proj.vecListAt_mono (osum.mono_mem m₃) lo₃
    · wram_simp
      rw [m₃ a (by omega), m₂' a ha]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        · wram_simp; exact K₃ _ (by simp) (by simp)
  · -- a large summand: the product of the transversals and the homogeneous part
    obtain ⟨i, hp⟩ : ∃ i, pickF d (dimsF FO (frontF M (rho0 M P16 O15 O11 O6 OL S) D).2.2
        D.eqs) = .large i := by
      rcases h : pickF d (dimsF FO (frontF M (rho0 M P16 O15 O11 O6 OL S) D).2.2 D.eqs) with
        i | I
      · exact ⟨i, rfl⟩
      · rw [summandF_of_balanced h] at hsf
        exact absurd rfl hsf
    have hne := hsf
    rw [ite_eq_right hne] at hfit ⊢
    rw [ite_eq_right hne] at otag
    have hE : (summandF FO d (frontF M (rho0 M P16 O15 O11 O6 OL S) D).2.2 D.eqs).2 =
        D.eqs ++ rowsOf (sumMat FO (frontF M (rho0 M P16 O15 O11 O6 OL S) D).2.2 [i]) := by
      rw [summandF_of_large hp]
    rw [halvingStepD_large M FO _ D hp, ← hE]
    refine WP.branch_eq otag y₂one (fun h => absurd h (by simp)) (fun _ => ?_)
    obtain ⟨CP₁, hCP₁⟩ : ∃ v, pairsC (frontF M (rho0 M P16 O15 O11 O6 OL S) D).1.2.length d
        (stepIsoB Q) = v := ⟨_, rfl⟩
    obtain ⟨CP₂, hCP₂⟩ : ∃ v, pairsC (frontF M (rho0 M P16 O15 O11 O6 OL S) D).2.1.2.length d
        (stepIsoB Q) = v := ⟨_, rfl⟩
    obtain ⟨CPr, hCPr⟩ : ∃ v, prodC (frontF M (rho0 M P16 O15 O11 O6 OL S) D).1.2.length
        (frontF M (rho0 M P16 O15 O11 O6 OL S) D).2.1.2.length d (stepIsoL Q) = v := ⟨_, rfl⟩
    obtain ⟨CH, hCH⟩ : ∃ v, homCost MC CQ CF P16 O15 O11 O6 Q S D
        (frontF M (rho0 M P16 O15 O11 O6 OL S) D).2.1.1
        (frontF M (rho0 M P16 O15 O11 O6 OL S) D).2.2
        (summandF FO d (frontF M (rho0 M P16 O15 O11 O6 OL S) D).2.2 D.eqs).2
        (prodTransversal (frontF M (rho0 M P16 O15 O11 O6 OL S) D).1.2
          (frontF M (rho0 M P16 O15 O11 O6 OL S) D).2.1.2) = v := ⟨_, rfl⟩
    rw [hCP₁, hCP₂, hCPr, hCH] at hfit ⊢
    -- `r₁.2` with inverses
    obtain ⟨y₃, hy₃, o₃, lo₃, hi₃, m₃, k₃⟩ := pairsCall_exec MC CQ CF hw y₂ (b := stepIsoB Q)
      pt1 pt1p (by simp) (by simp) (by rw [K₂ beta (by simp) (by simp)]; exact hbeta')
      (by rw [K₂ half (by simp) (by simp)]; exact hhalf') hF₂
      (by rw [k₂ pt1 (by simp) (by simp)]; exact (ot1.mono_mem m₂₁).mono lo₂)
      (fun g hg => iso_entries hQ (hiso₁ g hg))
      (by have := hCP₁; unfold pairsC at this; exact hfit.of_le (by omega))
    refine WP.seq (WP.of_execWithin hy₃ ?_)
    have K₃ := K₂.trans k₃
    obtain ⟨F₃, hF₃⟩ : ∃ v, y₃.regs frontier = v := ⟨_, rfl⟩
    rw [hF₃] at o₃ lo₃ hi₃
    have hP₁ := hCP₁
    unfold pairsC at hP₁
    -- `r₂.2` with inverses
    obtain ⟨y₄, hy₄, o₄, lo₄, hi₄, m₄, k₄⟩ := pairsCall_exec MC CQ CF hw y₃ (b := stepIsoB Q)
      pt2 pt2p (by simp) (by simp) (by rw [K₃ beta (by simp) (by simp)]; exact hbeta')
      (by rw [K₃ half (by simp) (by simp)]; exact hhalf') hF₃
      (by rw [k₃ pt2 (by simp) (by simp), k₂ pt2 (by simp) (by simp)]
          exact (ot2.mono_mem fun a ha => by rw [m₃ a (by omega), m₂ a ha]).mono (by omega))
      (fun g hg => iso_entries hQ (hiso₂ g hg))
      (by have := hCP₂; unfold pairsC at this; exact hfit.of_le (by omega))
    refine WP.seq (WP.of_execWithin hy₄ ?_)
    have K₄ := K₃.trans k₄
    obtain ⟨F₄, hF₄⟩ : ∃ v, y₄.regs frontier = v := ⟨_, rfl⟩
    rw [hF₄] at o₄ lo₄ hi₄
    have hP₂ := hCP₂
    unfold pairsC at hP₂
    -- their product `tr = prodTransversal r₁.2 r₂.2`
    obtain ⟨y₅, hy₅, o₅, lo₅, hi₅, m₅, k₅⟩ := prodCall_exec MC CQ CF hw y₄ (L := stepIsoL Q)
      pt1p pt2p ptr (by simp) (by simp) (by simp)
      (by rw [K₄ beta (by simp) (by simp)]; exact hbeta') hF₄
      (by rw [k₄ pt1p (by simp) (by simp)]; exact (o₃.mono_mem m₄).mono lo₄) o₄
      (iso_pair_digits hw hQ hiso₁) (iso_pair_digits hw hQ hiso₂)
      (by have := hCPr; unfold prodC at this; exact hfit.of_le (by omega))
    refine WP.seq (WP.of_execWithin hy₅ ?_)
    have K₅ := K₄.trans k₅
    obtain ⟨F₅, hF₅⟩ : ∃ v, y₅.regs frontier = v := ⟨_, rfl⟩
    rw [hF₅] at o₅ lo₅ hi₅
    have hPr := hCPr
    unfold prodC at hPr
    have m₅₂ : ∀ a < F₂, y₅.mem a = y₂.mem a := fun a ha => by
      rw [m₅ a (by omega), m₄ a (by omega), m₃ a ha]
    have m₅₁ : ∀ a < F₁, y₅.mem a = y₁.mem a := fun a ha => by rw [m₅₂ a (by omega), m₂ a ha]
    have m₅' : ∀ a < f, y₅.mem a = x.mem a := fun a ha => by rw [m₅₁ a (by omega), hm₁ a ha]
    have L₅ := (k₃.trans k₄).trans k₅
    -- the validity of the homogeneous part
    have hvH : HomValid Q (frontF M (rho0 M P16 O15 O11 O6 OL S) D).2.1.1
        (frontF M (rho0 M P16 O15 O11 O6 OL S) D).2.2
        (summandF FO d (frontF M (rho0 M P16 O15 O11 O6 OL S) D).2.2 D.eqs).2
        (prodTransversal (frontF M (rho0 M P16 O15 O11 O6 OL S) D).1.2
          (frontF M (rho0 M P16 O15 O11 O6 OL S) D).2.1.2) :=
      { posDef := hQ
        iso₀ := hisoG₂
        inv := by rw [summandF_of_large hp]; exact large_inv M FO hQ hinv hp
        matsB := hmatsB
        matsI := hmatsI
        trIso := LoopW.mem_of_mem_prodTransversal (G := aut Q) hiso₁ hiso₂ }
    -- the homogeneous part
    obtain ⟨y₆, hy₆, o₆, lo₆, hi₆, m₆, k₆⟩ := hom_exec MC CQ CF hw y₅ (Q := Q) (S := S) (D := D)
      (by rw [K₅ beta (by simp) (by simp)]; exact hbeta')
      (by rw [K₅ half (by simp) (by simp)]; exact hhalf') hF₅
      (by rw [K₅ dd (by simp) (by simp)]; exact hdd')
      (by rw [L₅ one (by simp) (by simp)]; exact y₂one)
      (by rw [L₅ zero (by simp) (by simp), k₂ zero (by simp) (by simp)]; exact y₁zero)
      (by rw [K₅ m (by simp) (by simp)]; exact hst'.m_eq)
      (by rw [K₅ pbits (by simp) (by simp)]; exact (hst'.bits.mono_mem m₅').mono (by omega))
      (by rw [K₅ nbits (by simp) (by simp)]; exact hst'.nbits_eq)
      (by rw [K₅ pT (by simp) (by simp), K₅ pR (by simp) (by simp), K₅ pB (by simp) (by simp),
            K₅ nB (by simp) (by simp)]
          exact (hρ'.mono_mem m₅').mono (by omega))
      (by rw [L₅ pchT (by simp) (by simp), k₂ pchT (by simp) (by simp)]
          exact (ochT.mono_mem m₅₁).mono (by omega))
      (by rw [L₅ nb1 (by simp) (by simp), k₂ nb1 (by simp) (by simp)]; exact onb1)
      (by rw [L₅ mh (by simp) (by simp), k₂ mh (by simp) (by simp)]; exact omh)
      (by rw [L₅ pg2p (by simp) (by simp), k₂ pg2p (by simp) (by simp)]
          exact (og2p.mono_mem m₅₁).mono (by omega))
      (by rw [L₅ pmats (by simp) (by simp), k₂ pmats (by simp) (by simp)]
          exact IsoRoundW.matListAt_mono omats m₅₁ (by omega))
      (by rw [L₅ psum (by simp) (by simp)]; exact Proj.vecListAt_mono (osum.mono_mem m₅₂) (by omega))
      o₅ hvH (by rw [hCH]; exact hfit.of_le (by omega))
    rw [hCH] at hy₆ hi₆
    refine WP.of_execWithin hy₆ ⟨by omega, o₆, by omega, by omega, fun a ha => ?_, fun i hi => ?_⟩
    · rw [m₆ a (by omega), m₅' a ha]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact (K₅.trans k₆) _ (by simp) (by simp)

end Step

end StepW

/-- **The halving step of Lemma 16 as a `StepCode`** (`halvingStepD`, Lemma 14 on first-order
states), from the codes of constructive membership `MC`, of [LST26] `CQ` and of [LLL82] `CF`: the
program `StepW.step MC CQ CF`, the bound `StepW.stepTime`, the contract `StepW.step_exec`. -/
def stepCode {M : MembershipOracle} {FO : FactorOracle} {P16 : QuotientSolvableRadicalOracle}
    {O15 : QuotientSocleOracle} {O11 : QuotientChiefSeriesOracle} {O6 : QuotientCentralizerOracle}
    {OL : SimpleQuotientRepOracle} (MC : MembershipCode M) (CQ : SimpleQuotientRepCode OL)
    (CF : FactorCode FO) : StepCode M FO P16 O15 O11 O6 OL where
  n := StepW.nn MC CQ CF
  code := StepW.step MC CQ CF
  time := StepW.stepTime MC CQ CF P16 O15 O11 O6
  exec := StepW.step_exec MC CQ CF P16 O15 O11 O6

/-- **The program of the step code depends only on the three codes** (`rfl`). -/
theorem stepCode_code {M : MembershipOracle} {FO : FactorOracle}
    {P16 : QuotientSolvableRadicalOracle} {O15 : QuotientSocleOracle}
    {O11 : QuotientChiefSeriesOracle} {O6 : QuotientCentralizerOracle}
    {OL : SimpleQuotientRepOracle} (MC : MembershipCode M) (CQ : SimpleQuotientRepCode OL)
    (CF : FactorCode FO) :
    (stepCode (P16 := P16) (O15 := O15) (O11 := O11) (O6 := O6) MC CQ CF).code =
      StepW.step MC CQ CF :=
  rfl

/-- The bound of the step code. -/
theorem stepCode_time {M : MembershipOracle} {FO : FactorOracle}
    {P16 : QuotientSolvableRadicalOracle} {O15 : QuotientSocleOracle}
    {O11 : QuotientChiefSeriesOracle} {O6 : QuotientCentralizerOracle}
    {OL : SimpleQuotientRepOracle} (MC : MembershipCode M) (CQ : SimpleQuotientRepCode OL)
    (CF : FactorCode FO) :
    (stepCode (P16 := P16) (O15 := O15) (O11 := O11) (O6 := O6) MC CQ CF).time =
      StepW.stepTime MC CQ CF P16 O15 O11 O6 :=
  rfl

end SingleExponentialLIP.WordRAM.Lemma16W
