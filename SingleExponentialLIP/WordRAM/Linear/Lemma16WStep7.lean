import SingleExponentialLIP.WordRAM.Linear.Lemma16WStep5

/-!
# Lemma 16 on the word RAM: the case `J = B` of the homogeneous part

The case `J = B` of the homogeneous part `homStepD` of the halving step (Lemma 14 of *Lattice
Isomorphism in Single-Exponential Time via the Geometry of Shortest Vectors*, Section 5.1: "In
case `J = B`, also centralize `D = ρ(N₂ ∩ P₁)` and split along the `ρ(N₂ ∩ P₂)`-isotypic
summands") on the register file `StepW.nn MC CQ CF + 19`: the contracts of the four parts
`homG1`, …, `homG4` of `StepW.homGt` (`WordRAM/Linear/Lemma16WStep5.lean`) and of `homGt` itself.
No numbered statement of the paper is proved here.

* `homG1_exec`: `r₃ = C(B)` (`StabConjW`, orbit heights by `conj_bounds`), the chain extended by
  `false` (`ChainExtW`), `m - m / 2`, the permutations of `r₃.1` on `Ω₂` (`SymListW`), the
  generators of `N₂` (`KerGensW`, read as `homN2` through `kerGensF_chain_false`), their matrices
  (`RmListW`) and `r₃.1` with inverses (`GLPairsOfW`).
* `homG2_exec`: `r₄`, the permutations of `r₄.1` on `Ω₂`, the generators of `N₂ ∩ P₂` (`homN2b`)
  and `mats₂ = homMats2 …`.
* `homG3_exec`: the transversals `r₃.2`, `r₄.2` with inverses, their products with `tr`
  (`ProdTransW` twice), and the summand of `mats₂` (`SummandW`).
* `homG4_exec`: by the flag of the summand, the balanced outcome (`homStepD_gt_bal`) or the new
  state on `Ω₂` (`homStepD_gt_large`, with `r₄.1` with inverses).
* **`homGt_exec`**: `homStepD` in the case `J = B` within `homGtCost`.
-/

namespace SingleExponentialLIP.WordRAM.Lemma16W

open Cslib.WordRAM Cslib.WordRAM.Multiword
open Algorithm Algorithm.Isotypic Algorithm.BalancedSplitF Algorithm.PairStabilizer
open scoped Matrix

namespace StepW

variable {M : MembershipOracle} {OL : SimpleQuotientRepOracle} {FO : FactorOracle}

section Stages

variable (MC : MembershipCode M) (CQ : SimpleQuotientRepCode OL) (CF : FactorCode FO)

set_option maxHeartbeats 32000000 in
/-- **The case `J = B`, part 1**: `r₃ = C(B)`, the chain extended by `false`, `m - m / 2`, the
permutations of `r₃.1` on `Ω₂`, the generators of `N₂` and their matrices, `r₃.1` with
inverses. -/
theorem homG1_exec {w : ℕ} (hw : 2 ≤ w) (x : Data (nn MC CQ CF + 19))
    {P16 : QuotientSolvableRadicalOracle} {O15 : QuotientSocleOracle}
    {O11 : QuotientChiefSeriesOracle} {O6 : QuotientCentralizerOracle} {d f : ℕ}
    {Q : Mat d} {S : List (GL (Fin d) ℤ)} {D : HData d} {g₀ : List (GL (Fin d) ℤ)}
    {mats₁ : List (Mat d)} {eqs' : List (Vec d)} {tr : List (GL (Fin d) ℤ)}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hdd : x.regs dd = d) (hzero : x.regs zero = 0)
    (hm : x.regs m = (symChain (rho0 M P16 O15 O11 O6 OL S) D.bits).1)
    (hmh : x.regs mh = (symChain (rho0 M P16 O15 O11 O6 OL S) D.bits).1 / 2)
    (hbits : WordsAt x.mem (x.regs pbits) (chainWords D.bits) f)
    (hnb : x.regs nbits = D.bits.length)
    (hρ : RhoDataAt M P16 O15 O11 O6 OL w x.mem S (x.regs pT) (x.regs pR) (x.regs pB)
      (x.regs nB) f)
    (hnb1 : x.regs nb1 = D.bits.length + 1)
    (hg0p : TupleTransporterW.GLPairListAt w x.mem (x.regs pg2p) g₀ f)
    (hTb : VecListAt w x.mem (x.regs pTb2) (eqsBasis eqs').get f)
    (hBb : IsoMat.MatListAt w x.mem (x.regs pBb) (centBasis eqs' (eqsBasis eqs') mats₁) f)
    (hv : HomValid Q g₀ mats₁ eqs' tr)
    (hfit : Fits w (f + homG1Cost MC CQ P16 O15 O11 O6 Q S D g₀ mats₁ eqs')) :
    ∃ y, ExecWithin w (homG1 MC CQ CF) x y (homG1Cost MC CQ P16 O15 O11 O6 Q S D g₀ mats₁ eqs') ∧
      GLListAt w y.mem (y.regs pr3a) (homR3B M g₀ mats₁ eqs').1 (y.regs frontier) ∧
      GLListAt w y.mem (y.regs pr3b) (homR3B M g₀ mats₁ eqs').2 (y.regs frontier) ∧
      TupleTransporterW.GLPairListAt w y.mem (y.regs pr3p) (homR3B M g₀ mats₁ eqs').1
        (y.regs frontier) ∧
      WordsAt y.mem (y.regs pchF) (chainWords (D.bits ++ [false])) (y.regs frontier) ∧
      y.regs mh2 = (symChain (rho0 M P16 O15 O11 O6 OL S) (D.bits ++ [false])).1 ∧
      IsoMat.MatListAt w y.mem (y.regs pn2m)
        ((homN2 M (rho0 M P16 O15 O11 O6 OL S) D g₀ mats₁ eqs').map rm) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧
      y.regs frontier ≤ f + homG1Cost MC CQ P16 O15 O11 O6 Q S D g₀ mats₁ eqs' ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      Keeps MC CQ CF x y [pr3a, pr3b, pchF, mh2, psym3, pn2, pn2m, pr3p, frontier] := by
  have hQ : Q.PosDef := hv.posDef
  have hiso₀ : ∀ g ∈ g₀, IsQIsometry Q g := hv.iso₀
  have hiso₃ : ∀ g ∈ (homR3B M g₀ mats₁ eqs').1, IsQIsometry Q g := hv.r3B_iso M
  have hbl : D.bits.length ≤ f := by
    have := hbits.1
    rw [length_chainWords] at this
    omega
  obtain ⟨hOb, hgb, hTbb⟩ := conj_bounds hQ hiso₀
    (Xs₀ := centBasis eqs' (eqsBasis eqs') mats₁) (Tb := eqsBasis eqs')
    (β₁ := vecsBits (eqsBasis eqs') + matsBits (centBasis eqs' (eqsBasis eqs') mats₁))
    (fun X hX i j => by have := ratBits_le_matsBits hX i j; omega)
    (fun t ht j => by have := ratBits_le_vecsBits ht j; omega)
  unfold homG1Cost conjC chainC symC kerC rmC pairsC at hfit ⊢
  have hfm : Fits w ((symChain (rho0 M P16 O15 O11 O6 OL S) D.bits).1 -
      (symChain (rho0 M P16 O15 O11 O6 OL S) D.bits).1 / 2) := hfit.of_le (by omega)
  unfold homG1
  refine WP.exists_execWithin ?_
  -- `r₃ = C(B)`
  obtain ⟨y₁, hy₁, o₁a, o₁b, lo₁, hi₁, m₁, k₁⟩ := conjCall_exec MC CQ CF hw x (L := stepIsoL Q)
    pg2p pBb pTb2 pr3a pr3b (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    (by simp) hQ hiso₀ hv.span hOb hgb (closure_digits hw hQ hiso₀) hf hdd hbeta hhalf hg0p hBb
    hTb hTbb (hfit.of_le (by omega))
  refine WP.seq (WP.of_execWithin hy₁ ?_)
  obtain ⟨F₁, hF₁⟩ : ∃ v, y₁.regs frontier = v := ⟨_, rfl⟩
  rw [hF₁] at o₁a o₁b lo₁ hi₁
  have o₁a' : GLListAt w y₁.mem (y₁.regs pr3a) (homR3B M g₀ mats₁ eqs').1 F₁ := o₁a
  have o₁b' : GLListAt w y₁.mem (y₁.regs pr3b) (homR3B M g₀ mats₁ eqs').2 F₁ := o₁b
  -- the chain extended by `false`
  obtain ⟨y₂, hy₂, o₂, fr₂, m₂, k₂⟩ := chainCall_exec MC CQ CF (w := w) y₁ (bs := D.bits)
    (b := false) (f := F₁) zero pchF (by simp) (by simp) (by simp) hF₁
    (by rw [k₁ nbits (by simp) (by simp)]; exact hnb)
    (by rw [k₁ zero (by simp) (by simp), hzero]; rfl)
    (by rw [k₁ pbits (by simp) (by simp)]; exact (hbits.mono_mem m₁).mono lo₁)
    (hfit.of_le (by omega))
  refine WP.seq (WP.of_execWithin hy₂ ?_)
  rw [fr₂] at o₂
  have K₂ := k₁.trans k₂
  have y₂m : y₂.regs m = (symChain (rho0 M P16 O15 O11 O6 OL S) D.bits).1 := by
    rw [K₂ m (by simp) (by simp), hm]
  have y₂mh : y₂.regs mh = (symChain (rho0 M P16 O15 O11 O6 OL S) D.bits).1 / 2 := by
    rw [K₂ mh (by simp) (by simp), hmh]
  -- `m - m / 2`
  wram_exec [y₂m, y₂mh]
  refine WP.name fun x₃ hx₃ => ?_
  have em₃ : x₃.mem = y₂.mem := by subst hx₃; rfl
  have k₃ : Keeps MC CQ CF y₂ x₃ [mh2] := by
    intro i hi hW
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hW
    subst hx₃
    simp only [Data.set_regs, Function.update_of_ne hW]
  have x₃mh2 : x₃.regs mh2 = (symChain (rho0 M P16 O15 O11 O6 OL S) (D.bits ++ [false])).1 := by
    rw [symChain_false_fst]
    subst hx₃
    wram_simp
  have K₃ := K₂.trans k₃
  have x₃f : x₃.regs frontier = F₁ + D.bits.length + 1 := by
    rw [k₃ frontier (by simp) (by simp)]; exact fr₂
  have m₃₁ : ∀ a < F₁, x₃.mem a = y₁.mem a := fun a ha => by rw [em₃, m₂ a ha]
  have m₃₀ : ∀ a < f, x₃.mem a = x.mem a := fun a ha => by rw [m₃₁ a (by omega), m₁ a ha]
  -- the permutations of `r₃.1` on `Ω₂`
  obtain ⟨y₄, hy₄, o₄, lo₄, hi₄, m₄, k₄⟩ := symCall_exec MC CQ CF hw x₃
    (gens := (homR3B M g₀ mats₁ eqs').1) (bs := D.bits ++ [false]) (Lg := stepIsoL Q)
    (L := factL P16 O15 O11 O6 S) pr3a pchF nb1 psym3 (by simp) (by simp) (by simp) (by simp)
    x₃f (by rw [K₃ beta (by simp) (by simp)]; exact hbeta)
    (by rw [K₃ half (by simp) (by simp)]; exact hhalf)
    (by rw [k₃ pr3a (by simp) (by simp), k₂ pr3a (by simp) (by simp)]
        exact (o₁a'.mono_mem m₃₁).mono (by omega))
    (fun g hg => iso_digits hw hQ (hiso₃ g hg))
    (by rw [K₃ pT (by simp) (by simp), K₃ pR (by simp) (by simp), K₃ pB (by simp) (by simp),
          K₃ nB (by simp) (by simp)]
        exact (hρ.mono_mem m₃₀).mono (by omega))
    (le_factL P16 O15 O11 O6 S)
    (by rw [k₃ pchF (by simp) (by simp), em₃]; exact o₂)
    (by rw [K₃ nb1 (by simp) (by simp), hnb1]; simp) (hfit.of_le (by omega))
  refine WP.of_execWithin hy₄ ?_
  have K₄ := K₃.trans k₄
  obtain ⟨F₄, hF₄⟩ : ∃ v, y₄.regs frontier = v := ⟨_, rfl⟩
  rw [hF₄] at o₄ lo₄ hi₄
  have m₄₁ : ∀ a < F₁, y₄.mem a = y₁.mem a := fun a ha => by
    rw [m₄ a (by omega), m₃₁ a ha]
  -- the generators of `N₂`
  obtain ⟨y₅, hy₅, o₅, lo₅, hi₅, m₅, k₅⟩ := kerCall_exec MC CQ CF hw y₄
    (gens := (homR3B M g₀ mats₁ eqs').1)
    (α := (symChain (rho0 M P16 O15 O11 O6 OL S) (D.bits ++ [false])).2) (L := stepIsoL Q)
    (b := stepIsoB Q) pr3a psym3 mh2 pn2 (by simp) (by simp) (by simp) (by simp) hF₄
    (by rw [k₄ mh2 (by simp) (by simp), x₃mh2])
    (by rw [K₄ dd (by simp) (by simp)]; exact hdd)
    (by rw [K₄ beta (by simp) (by simp)]; exact hbeta)
    (by rw [K₄ half (by simp) (by simp)]; exact hhalf)
    (by rw [k₄ pr3a (by simp) (by simp), k₃ pr3a (by simp) (by simp),
          k₂ pr3a (by simp) (by simp)]
        exact (o₁a'.mono_mem m₄₁).mono (by omega))
    o₄ (fun g hg => iso_entries hQ (hiso₃ g hg)) (closure_digits hw hQ hiso₃)
    (hfit.of_le (by omega))
  refine WP.seq (WP.of_execWithin hy₅ ?_)
  have K₅ := K₄.trans k₅
  obtain ⟨F₅, hF₅⟩ : ∃ v, y₅.regs frontier = v := ⟨_, rfl⟩
  rw [hF₅] at o₅ lo₅ hi₅
  rw [kerGensF_chain_false] at o₅
  have o₅' : GLListAt w y₅.mem (y₅.regs pn2)
      (homN2 M (rho0 M P16 O15 O11 O6 OL S) D g₀ mats₁ eqs') F₅ := o₅
  -- their matrices
  obtain ⟨y₆, hy₆, o₆, lo₆, hi₆, m₆, k₆⟩ := rmCall_exec MC CQ CF hw y₅ pn2 pn2m (by simp)
    (by simp) hF₅ (by rw [K₅ dd (by simp) (by simp)]; exact hdd) o₅' (hfit.of_le (by omega))
  refine WP.seq (WP.of_execWithin hy₆ ?_)
  have K₆ := K₅.trans k₆
  obtain ⟨F₆, hF₆⟩ : ∃ v, y₆.regs frontier = v := ⟨_, rfl⟩
  rw [hF₆] at o₆ lo₆ hi₆
  have m₆₁ : ∀ a < F₁, y₆.mem a = y₁.mem a := fun a ha => by
    rw [m₆ a (by omega), m₅ a (by omega), m₄₁ a ha]
  -- `r₃.1` with inverses
  obtain ⟨y₇, hy₇, o₇, lo₇, hi₇, m₇, k₇⟩ := pairsCall_exec MC CQ CF hw y₆ (b := stepIsoB Q)
    pr3a pr3p (by simp) (by simp) (by rw [K₆ beta (by simp) (by simp)]; exact hbeta)
    (by rw [K₆ half (by simp) (by simp)]; exact hhalf) hF₆
    (by rw [k₆ pr3a (by simp) (by simp), k₅ pr3a (by simp) (by simp),
          k₄ pr3a (by simp) (by simp), k₃ pr3a (by simp) (by simp), k₂ pr3a (by simp) (by simp)]
        exact (o₁a'.mono_mem m₆₁).mono (by omega))
    (fun g hg => iso_entries hQ (hiso₃ g hg)) (hfit.of_le (by omega))
  refine WP.of_execWithin hy₇ ?_
  have K₇ := K₆.trans k₇
  have L₇ := ((((k₂.trans k₃).trans k₄).trans k₅).trans k₆).trans k₇
  have m₇₁ : ∀ a < F₁, y₇.mem a = y₁.mem a := fun a ha => by rw [m₇ a (by omega), m₆₁ a ha]
  have m₇₂ : ∀ a < F₁ + D.bits.length + 1, y₇.mem a = y₂.mem a := fun a ha => by
    rw [m₇ a (by omega), m₆ a (by omega), m₅ a (by omega), m₄ a (by omega), em₃]
  refine ⟨by omega, ?_, ?_, o₇, ?_, ?_, ?_, by omega, by omega, fun a ha => ?_,
    K₇.mono (by simp)⟩
  · rw [L₇ pr3a (by simp) (by simp)]; exact (o₁a'.mono_mem m₇₁).mono (by omega)
  · rw [L₇ pr3b (by simp) (by simp)]; exact (o₁b'.mono_mem m₇₁).mono (by omega)
  · rw [((((k₃.trans k₄).trans k₅).trans k₆).trans k₇) pchF (by simp) (by simp)]
    exact (o₂.mono_mem m₇₂).mono (by omega)
  · rw [(((k₄.trans k₅).trans k₆).trans k₇) mh2 (by simp) (by simp)]; exact x₃mh2
  · rw [k₇ pn2m (by simp) (by simp)]; exact IsoRoundW.matListAt_mono o₆ m₇ lo₇
  · rw [m₇ a (by omega), m₆₁ a (by omega), m₁ a ha]

set_option maxHeartbeats 32000000 in
/-- **The case `J = B`, part 2**: `r₄`, the permutations of `r₄.1` on `Ω₂`, the generators of
`N₂ ∩ P₂` and `mats₂`. -/
theorem homG2_exec {w : ℕ} (hw : 2 ≤ w) (x : Data (nn MC CQ CF + 19))
    {P16 : QuotientSolvableRadicalOracle} {O15 : QuotientSocleOracle}
    {O11 : QuotientChiefSeriesOracle} {O6 : QuotientCentralizerOracle} {d f : ℕ}
    {Q : Mat d} {S : List (GL (Fin d) ℤ)} {D : HData d} {g₀ : List (GL (Fin d) ℤ)}
    {mats₁ : List (Mat d)} {eqs' : List (Vec d)} {tr : List (GL (Fin d) ℤ)}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hdd : x.regs dd = d)
    (hρ : RhoDataAt M P16 O15 O11 O6 OL w x.mem S (x.regs pT) (x.regs pR) (x.regs pB)
      (x.regs nB) f)
    (hnb1 : x.regs nb1 = D.bits.length + 1)
    (hmh2 : x.regs mh2 = (symChain (rho0 M P16 O15 O11 O6 OL S) (D.bits ++ [false])).1)
    (hchF : WordsAt x.mem (x.regs pchF) (chainWords (D.bits ++ [false])) f)
    (hr3p : TupleTransporterW.GLPairListAt w x.mem (x.regs pr3p) (homR3B M g₀ mats₁ eqs').1 f)
    (hn2m : IsoMat.MatListAt w x.mem (x.regs pn2m)
      ((homN2 M (rho0 M P16 O15 O11 O6 OL S) D g₀ mats₁ eqs').map rm) f)
    (hTb : VecListAt w x.mem (x.regs pTb2) (eqsBasis eqs').get f)
    (hv : HomValid Q g₀ mats₁ eqs' tr)
    (hfit : Fits w (f + homG2Cost MC CQ P16 O15 O11 O6 Q S D g₀ mats₁ eqs')) :
    ∃ y, ExecWithin w (homG2 MC CQ CF) x y (homG2Cost MC CQ P16 O15 O11 O6 Q S D g₀ mats₁ eqs') ∧
      GLListAt w y.mem (y.regs pr4a) (homR4 M (rho0 M P16 O15 O11 O6 OL S) D g₀ mats₁ eqs').1
        (y.regs frontier) ∧
      GLListAt w y.mem (y.regs pr4b) (homR4 M (rho0 M P16 O15 O11 O6 OL S) D g₀ mats₁ eqs').2
        (y.regs frontier) ∧
      PermListAt w y.mem (y.regs psym4)
        ((homR4 M (rho0 M P16 O15 O11 O6 OL S) D g₀ mats₁ eqs').1.map
          (symChain (rho0 M P16 O15 O11 O6 OL S) (D.bits ++ [false])).2) (y.regs frontier) ∧
      IsoMat.MatListAt w y.mem (y.regs pmats2)
        (homMats2 M (rho0 M P16 O15 O11 O6 OL S) D g₀ mats₁ eqs') (y.regs frontier) ∧
      f ≤ y.regs frontier ∧
      y.regs frontier ≤ f + homG2Cost MC CQ P16 O15 O11 O6 Q S D g₀ mats₁ eqs' ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      Keeps MC CQ CF x y [pr4a, pr4b, psym4, pn2b, pmats2, frontier] := by
  have hQ : Q.PosDef := hv.posDef
  have hiso₃ : ∀ g ∈ (homR3B M g₀ mats₁ eqs').1, IsQIsometry Q g := hv.r3B_iso M
  have hiso₄ : ∀ g ∈ (homR4 M (rho0 M P16 O15 O11 O6 OL S) D g₀ mats₁ eqs').1,
      IsQIsometry Q g := hv.r4_iso M _ D
  have hison : ∀ g ∈ homN2 M (rho0 M P16 O15 O11 O6 OL S) D g₀ mats₁ eqs', IsQIsometry Q g :=
    hv.n2_iso M _ D
  obtain ⟨hOb, hgb, hTbb⟩ := conj_bounds hQ hiso₃
    (Xs₀ := (homN2 M (rho0 M P16 O15 O11 O6 OL S) D g₀ mats₁ eqs').map rm)
    (Tb := eqsBasis eqs') (β₁ := vecsBits (eqsBasis eqs')) (rm_bits hQ hison _)
    (fun t ht j => ratBits_le_vecsBits ht j)
  unfold homG2Cost conjC symC kerC rmC at hfit ⊢
  unfold homG2
  refine WP.exists_execWithin ?_
  -- `r₄`
  obtain ⟨y₁, hy₁, o₁a, o₁b, lo₁, hi₁, m₁, k₁⟩ := conjCall_exec MC CQ CF hw x (L := stepIsoL Q)
    pr3p pn2m pTb2 pr4a pr4b (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    (by simp) hQ hiso₃ (hv.r3B_span M) hOb hgb (closure_digits hw hQ hiso₃) hf hdd hbeta hhalf
    hr3p hn2m hTb hTbb (hfit.of_le (by omega))
  refine WP.seq (WP.of_execWithin hy₁ ?_)
  obtain ⟨F₁, hF₁⟩ : ∃ v, y₁.regs frontier = v := ⟨_, rfl⟩
  rw [hF₁] at o₁a o₁b lo₁ hi₁
  have o₁a' : GLListAt w y₁.mem (y₁.regs pr4a)
      (homR4 M (rho0 M P16 O15 O11 O6 OL S) D g₀ mats₁ eqs').1 F₁ := o₁a
  have o₁b' : GLListAt w y₁.mem (y₁.regs pr4b)
      (homR4 M (rho0 M P16 O15 O11 O6 OL S) D g₀ mats₁ eqs').2 F₁ := o₁b
  -- the permutations of `r₄.1` on `Ω₂`
  obtain ⟨y₂, hy₂, o₂, lo₂, hi₂, m₂, k₂⟩ := symCall_exec MC CQ CF hw y₁
    (gens := (homR4 M (rho0 M P16 O15 O11 O6 OL S) D g₀ mats₁ eqs').1) (bs := D.bits ++ [false])
    (Lg := stepIsoL Q) (L := factL P16 O15 O11 O6 S) pr4a pchF nb1 psym4 (by simp) (by simp)
    (by simp) (by simp) hF₁ (by rw [k₁ beta (by simp) (by simp)]; exact hbeta)
    (by rw [k₁ half (by simp) (by simp)]; exact hhalf) o₁a'
    (fun g hg => iso_digits hw hQ (hiso₄ g hg))
    (by rw [k₁ pT (by simp) (by simp), k₁ pR (by simp) (by simp), k₁ pB (by simp) (by simp),
          k₁ nB (by simp) (by simp)]
        exact (hρ.mono_mem m₁).mono lo₁)
    (le_factL P16 O15 O11 O6 S)
    (by rw [k₁ pchF (by simp) (by simp)]; exact (hchF.mono_mem m₁).mono lo₁)
    (by rw [k₁ nb1 (by simp) (by simp), hnb1]; simp) (hfit.of_le (by omega))
  refine WP.seq (WP.of_execWithin hy₂ ?_)
  have K₂ := k₁.trans k₂
  obtain ⟨F₂, hF₂⟩ : ∃ v, y₂.regs frontier = v := ⟨_, rfl⟩
  rw [hF₂] at o₂ lo₂ hi₂
  -- the generators of `N₂ ∩ P₂`
  obtain ⟨y₃, hy₃, o₃, lo₃, hi₃, m₃, k₃⟩ := kerCall_exec MC CQ CF hw y₂
    (gens := (homR4 M (rho0 M P16 O15 O11 O6 OL S) D g₀ mats₁ eqs').1)
    (α := (symChain (rho0 M P16 O15 O11 O6 OL S) (D.bits ++ [false])).2) (L := stepIsoL Q)
    (b := stepIsoB Q) pr4a psym4 mh2 pn2b (by simp) (by simp) (by simp) (by simp) hF₂
    (by rw [K₂ mh2 (by simp) (by simp)]; exact hmh2)
    (by rw [K₂ dd (by simp) (by simp)]; exact hdd)
    (by rw [K₂ beta (by simp) (by simp)]; exact hbeta)
    (by rw [K₂ half (by simp) (by simp)]; exact hhalf)
    (by rw [k₂ pr4a (by simp) (by simp)]; exact (o₁a'.mono_mem m₂).mono lo₂)
    o₂ (fun g hg => iso_entries hQ (hiso₄ g hg)) (closure_digits hw hQ hiso₄)
    (hfit.of_le (by omega))
  refine WP.seq (WP.of_execWithin hy₃ ?_)
  have K₃ := K₂.trans k₃
  obtain ⟨F₃, hF₃⟩ : ∃ v, y₃.regs frontier = v := ⟨_, rfl⟩
  rw [hF₃] at o₃ lo₃ hi₃
  rw [kerGensF_chain_false] at o₃
  have o₃' : GLListAt w y₃.mem (y₃.regs pn2b)
      (homN2b M (rho0 M P16 O15 O11 O6 OL S) D g₀ mats₁ eqs') F₃ := o₃
  -- `mats₂`
  obtain ⟨y₄, hy₄, o₄, lo₄, hi₄, m₄, k₄⟩ := rmCall_exec MC CQ CF hw y₃ pn2b pmats2 (by simp)
    (by simp) hF₃ (by rw [K₃ dd (by simp) (by simp)]; exact hdd) o₃' (hfit.of_le (by omega))
  refine WP.of_execWithin hy₄ ?_
  have K₄ := K₃.trans k₄
  have m₄₁ : ∀ a < F₁, y₄.mem a = y₁.mem a := fun a ha => by
    rw [m₄ a (by omega), m₃ a (by omega), m₂ a ha]
  have m₄₂ : ∀ a < F₂, y₄.mem a = y₂.mem a := fun a ha => by
    rw [m₄ a (by omega), m₃ a ha]
  refine ⟨by omega, ?_, ?_, ?_, o₄, by omega, by omega, fun a ha => ?_, K₄.mono (by simp)⟩
  · rw [((k₂.trans k₃).trans k₄) pr4a (by simp) (by simp)]
    exact (o₁a'.mono_mem m₄₁).mono (by omega)
  · rw [((k₂.trans k₃).trans k₄) pr4b (by simp) (by simp)]
    exact (o₁b'.mono_mem m₄₁).mono (by omega)
  · rw [(k₃.trans k₄) psym4 (by simp) (by simp)]
    exact (o₂.mono_mem m₄₂).mono (by omega)
  · rw [m₄ a (by omega), m₃ a (by omega), m₂ a (by omega), m₁ a ha]

set_option maxHeartbeats 32000000 in
/-- **The case `J = B`, part 3**: the transversals with inverses, their products with `tr`, and
the summand of `mats₂`. -/
theorem homG3_exec {w : ℕ} (hw : 2 ≤ w) (x : Data (nn MC CQ CF + 19)) {d f : ℕ}
    {Q : Mat d} {s₀ : SymAct d} {D : HData d} {g₀ : List (GL (Fin d) ℤ)}
    {mats₁ : List (Mat d)} {eqs' : List (Vec d)} {tr : List (GL (Fin d) ℤ)}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hdd : x.regs dd = d)
    (hr3b : GLListAt w x.mem (x.regs pr3b) (homR3B M g₀ mats₁ eqs').2 f)
    (hr4b : GLListAt w x.mem (x.regs pr4b) (homR4 M s₀ D g₀ mats₁ eqs').2 f)
    (htr : TupleTransporterW.GLPairListAt w x.mem (x.regs ptr) tr f)
    (hmats2 : IsoMat.MatListAt w x.mem (x.regs pmats2) (homMats2 M s₀ D g₀ mats₁ eqs') f)
    (heqs : VecListAt w x.mem (x.regs psum) eqs'.get f)
    (hv : HomValid Q g₀ mats₁ eqs' tr)
    (hfit : Fits w (f + homG3Cost (M := M) CF Q s₀ D g₀ mats₁ eqs' tr)) :
    ∃ y, ExecWithin w (homG3 MC CQ CF) x y (homG3Cost (M := M) CF Q s₀ D g₀ mats₁ eqs' tr) ∧
      TupleTransporterW.GLPairListAt w y.mem (y.regs oT)
        (prodTransversal tr (prodTransversal (homR3B M g₀ mats₁ eqs').2
          (homR4 M s₀ D g₀ mats₁ eqs').2)) (y.regs frontier) ∧
      y.regs stag2 =
        (if (summandF FO d (homMats2 M s₀ D g₀ mats₁ eqs') eqs').1 = true then 1 else 0) ∧
      VecListAt w y.mem (y.regs psum2) (summandF FO d (homMats2 M s₀ D g₀ mats₁ eqs') eqs').2.get
        (y.regs frontier) ∧
      f ≤ y.regs frontier ∧
      y.regs frontier ≤ f + homG3Cost (M := M) CF Q s₀ D g₀ mats₁ eqs' tr ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      Keeps MC CQ CF x y [pr3bp, pr4bp, pp, oT, stag2, psum2, frontier] := by
  have hQ : Q.PosDef := hv.posDef
  have hs3 : ∀ t ∈ (homR3B M g₀ mats₁ eqs').2, IsQIsometry Q t := hv.r3B_snd M
  have hs4 : ∀ t ∈ (homR4 M s₀ D g₀ mats₁ eqs').2, IsQIsometry Q t := hv.r4_snd M s₀ D
  have hprod : ∀ t ∈ prodTransversal (homR3B M g₀ mats₁ eqs').2 (homR4 M s₀ D g₀ mats₁ eqs').2,
      IsQIsometry Q t := fun t ht =>
    isQIsometry_iff_mem_aut.2 (LoopW.mem_of_mem_prodTransversal (G := aut Q)
      (fun t ht => isQIsometry_iff_mem_aut.1 (hs3 t ht))
      (fun t ht => isQIsometry_iff_mem_aut.1 (hs4 t ht)) t ht)
  unfold homG3Cost pairsC prodC sumC at hfit ⊢
  unfold homG3
  refine WP.exists_execWithin ?_
  -- `r₃.2` with inverses
  obtain ⟨y₁, hy₁, o₁, lo₁, hi₁, m₁, k₁⟩ := pairsCall_exec MC CQ CF hw x (b := stepIsoB Q)
    pr3b pr3bp (by simp) (by simp) hbeta hhalf hf hr3b (fun g hg => iso_entries hQ (hs3 g hg))
    (hfit.of_le (by omega))
  refine WP.seq (WP.of_execWithin hy₁ ?_)
  obtain ⟨F₁, hF₁⟩ : ∃ v, y₁.regs frontier = v := ⟨_, rfl⟩
  rw [hF₁] at o₁ lo₁ hi₁
  -- `r₄.2` with inverses
  obtain ⟨y₂, hy₂, o₂, lo₂, hi₂, m₂, k₂⟩ := pairsCall_exec MC CQ CF hw y₁ (b := stepIsoB Q)
    pr4b pr4bp (by simp) (by simp) (by rw [k₁ beta (by simp) (by simp)]; exact hbeta)
    (by rw [k₁ half (by simp) (by simp)]; exact hhalf) hF₁
    (by rw [k₁ pr4b (by simp) (by simp)]; exact (hr4b.mono_mem m₁).mono lo₁)
    (fun g hg => iso_entries hQ (hs4 g hg)) (hfit.of_le (by omega))
  refine WP.seq (WP.of_execWithin hy₂ ?_)
  have K₂ := k₁.trans k₂
  obtain ⟨F₂, hF₂⟩ : ∃ v, y₂.regs frontier = v := ⟨_, rfl⟩
  rw [hF₂] at o₂ lo₂ hi₂
  -- the product `prodTransversal r₃.2 r₄.2`
  obtain ⟨y₃, hy₃, o₃, lo₃, hi₃, m₃, k₃⟩ := prodCall_exec MC CQ CF hw y₂ (L := stepIsoL Q)
    pr3bp pr4bp pp (by simp) (by simp) (by simp)
    (by rw [K₂ beta (by simp) (by simp)]; exact hbeta) hF₂
    (by rw [k₂ pr3bp (by simp) (by simp)]; exact (o₁.mono_mem m₂).mono lo₂) o₂
    (iso_pair_digits hw hQ hs3) (iso_pair_digits hw hQ hs4) (hfit.of_le (by omega))
  refine WP.seq (WP.of_execWithin hy₃ ?_)
  have K₃ := K₂.trans k₃
  obtain ⟨F₃, hF₃⟩ : ∃ v, y₃.regs frontier = v := ⟨_, rfl⟩
  rw [hF₃] at o₃ lo₃ hi₃
  have m₃₀ : ∀ a < f, y₃.mem a = x.mem a := fun a ha => by
    rw [m₃ a (by omega), m₂ a (by omega), m₁ a ha]
  -- the product with `tr`
  obtain ⟨y₄, hy₄, o₄, lo₄, hi₄, m₄, k₄⟩ := prodCall_exec MC CQ CF hw y₃ (L := stepIsoL Q)
    ptr pp oT (by simp) (by simp) (by simp)
    (by rw [K₃ beta (by simp) (by simp)]; exact hbeta) hF₃
    (by rw [K₃ ptr (by simp) (by simp)]; exact (htr.mono_mem m₃₀).mono (by omega)) o₃
    (iso_pair_digits hw hQ hv.trIso) (iso_pair_digits hw hQ hprod) (hfit.of_le (by omega))
  refine WP.seq (WP.of_execWithin hy₄ ?_)
  have K₄ := K₃.trans k₄
  obtain ⟨F₄, hF₄⟩ : ∃ v, y₄.regs frontier = v := ⟨_, rfl⟩
  rw [hF₄] at o₄ lo₄ hi₄
  have m₄₀ : ∀ a < f, y₄.mem a = x.mem a := fun a ha => by rw [m₄ a (by omega), m₃₀ a ha]
  -- the summand of `mats₂`
  obtain ⟨y₅, hy₅, o₅t, o₅s, lo₅, hi₅, m₅, k₅⟩ := sumCall_exec MC CQ CF hw y₄
    (mats := homMats2 M s₀ D g₀ mats₁ eqs') (eqs := eqs') (N := 2 ^ stepIsoB Q)
    (be := vecsBits eqs') pmats2 psum stag2 psum2 (by simp) (by simp) (by simp) (by simp)
    (by simp) (by simp) (by rw [K₄ beta (by simp) (by simp)]; exact hbeta)
    (by rw [K₄ half (by simp) (by simp)]; exact hhalf) hF₄
    (by rw [K₄ dd (by simp) (by simp)]; exact hdd)
    (by rw [K₄ pmats2 (by simp) (by simp)]; exact IsoRoundW.matListAt_mono hmats2 m₄₀ (by omega))
    (by rw [K₄ psum (by simp) (by simp)]; exact Proj.vecListAt_mono (heqs.mono_mem m₄₀) (by omega))
    (hv.mats2_int M s₀ D) (fun v hv' j => ratBits_le_vecsBits hv' j) (hfit.of_le (by omega))
  refine WP.of_execWithin hy₅ ?_
  have K₅ := K₄.trans k₅
  refine ⟨by omega, ?_, o₅t, o₅s, by omega, by omega, fun a ha => ?_, K₅.mono (by simp)⟩
  · rw [k₅ oT (by simp) (by simp)]; exact (o₄.mono_mem m₅).mono lo₅
  · rw [m₅ a (by omega), m₄₀ a ha]

set_option maxHeartbeats 32000000 in
/-- **The case `J = B`, part 4**: by the flag of the summand, the balanced outcome (`oH`, `oS`,
the tag `0`) or the new state on `Ω₂` (with `r₄.1` with inverses, the tag `1`). -/
theorem homG4_exec {w : ℕ} (hw : 2 ≤ w) (x : Data (nn MC CQ CF + 19)) {d f : ℕ}
    {Q : Mat d} {s₀ : SymAct d} {D : HData d} {g₀ : List (GL (Fin d) ℤ)}
    {mats₁ : List (Mat d)} {eqs' : List (Vec d)} {tr : List (GL (Fin d) ℤ)}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hone : x.regs one = 1) (hzero : x.regs zero = 0)
    (hstag : x.regs stag2 =
      (if (summandF FO d (homMats2 M s₀ D g₀ mats₁ eqs') eqs').1 = true then 1 else 0))
    (hr4a : GLListAt w x.mem (x.regs pr4a) (homR4 M s₀ D g₀ mats₁ eqs').1 f)
    (hsum2 : VecListAt w x.mem (x.regs psum2)
      (summandF FO d (homMats2 M s₀ D g₀ mats₁ eqs') eqs').2.get f)
    (hmh2 : x.regs mh2 = (symChain s₀ (D.bits ++ [false])).1)
    (hsym4 : PermListAt w x.mem (x.regs psym4)
      ((homR4 M s₀ D g₀ mats₁ eqs').1.map (symChain s₀ (D.bits ++ [false])).2) f)
    (hchF : WordsAt x.mem (x.regs pchF) (chainWords (D.bits ++ [false])) f)
    (hnb1 : x.regs nb1 = D.bits.length + 1)
    (hoT : TupleTransporterW.GLPairListAt w x.mem (x.regs oT)
      (prodTransversal tr (prodTransversal (homR3B M g₀ mats₁ eqs').2
        (homR4 M s₀ D g₀ mats₁ eqs').2)) f)
    (hv : HomValid Q g₀ mats₁ eqs' tr)
    (hgt : ¬resRank (eqsBasis eqs') (algBasis mats₁) ≤
      resRank (eqsBasis eqs') (centBasis eqs' (eqsBasis eqs') mats₁))
    (hfit : Fits w (f + homG4Cost (M := M) (FO := FO) Q s₀ D g₀ mats₁ eqs')) :
    ∃ y, ExecWithin w (homG4 MC CQ CF) x y (homG4Cost (M := M) (FO := FO) Q s₀ D g₀ mats₁ eqs') ∧
      StepOutAt w y.mem s₀ (homStepD M FO s₀ D g₀ mats₁ eqs' tr)
        (y.regs tag) (y.regs oH) (y.regs oT) (y.regs oS) (y.regs m) (y.regs pgl) (y.regs pgp)
        (y.regs pperm) (y.regs pbits) (y.regs nbits) (y.regs peqs) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧
      y.regs frontier ≤ f + homG4Cost (M := M) (FO := FO) Q s₀ D g₀ mats₁ eqs' ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      Keeps MC CQ CF x y [m, pgl, pgp, pperm, pbits, nbits, peqs, tag, oH, oS, pr4p, frontier] := by
  have hQ : Q.PosDef := hv.posDef
  have hiso₄ : ∀ g ∈ (homR4 M s₀ D g₀ mats₁ eqs').1, IsQIsometry Q g := hv.r4_iso M s₀ D
  unfold homG4
  cases hs : (summandF FO d (homMats2 M s₀ D g₀ mats₁ eqs') eqs').1 with
  | false =>
    -- a large summand: the new state on `Ω₂`
    have hst0 : x.regs stag2 = 0 := by rw [hstag, hs]; rfl
    have hc : homG4Cost (M := M) (FO := FO) Q s₀ D g₀ mats₁ eqs' =
        pairsC (homR4 M s₀ D g₀ mats₁ eqs').1.length d (stepIsoB Q) + 12 := by
      unfold homG4Cost
      rw [hs]
      rfl
    rw [hc] at hfit ⊢
    unfold pairsC at hfit ⊢
    refine WP.exists_execWithin ?_
    refine WP.branch_eq hst0 hone (fun h => absurd h (by omega)) (fun _ => ?_)
    obtain ⟨y₁, hy₁, o₁, lo₁, hi₁, m₁, k₁⟩ := pairsCall_exec MC CQ CF hw x (b := stepIsoB Q)
      pr4a pr4p (by simp) (by simp) hbeta hhalf hf hr4a (fun g hg => iso_entries hQ (hiso₄ g hg))
      (hfit.of_le (by omega))
    refine WP.seq (WP.of_execWithin hy₁ ?_)
    obtain ⟨F₁, hF₁⟩ : ∃ v, y₁.regs frontier = v := ⟨_, rfl⟩
    rw [hF₁] at o₁ lo₁ hi₁
    have y₁mh2 : y₁.regs mh2 = (symChain s₀ (D.bits ++ [false])).1 := by
      rw [k₁ mh2 (by simp) (by simp), hmh2]
    have y₁nb1 : y₁.regs nb1 = D.bits.length + 1 := by rw [k₁ nb1 (by simp) (by simp), hnb1]
    have y₁one : y₁.regs one = 1 := by rw [k₁ one (by simp) (by simp), hone]
    wram_exec [y₁mh2, y₁nb1, y₁one, hF₁]
    refine ⟨?_, by wram_simp [hF₁]; omega, by wram_simp [hF₁]; omega,
      fun a ha => by wram_simp; exact m₁ a ha, fun i hi hW => ?_⟩
    · wram_simp [hF₁]
      rw [homStepD_gt_large M FO s₀ D g₀ mats₁ eqs' tr hgt hs]
      show (1 : ℕ) = 1 ∧ _ ∧ _
      refine ⟨rfl, ⟨rfl, ?_, o₁, ?_, ?_, by simp, ?_⟩, ?_⟩
      · rw [k₁ pr4a (by simp) (by simp)]; exact (hr4a.mono_mem m₁).mono lo₁
      · rw [k₁ psym4 (by simp) (by simp)]; exact (hsym4.mono_mem m₁).mono lo₁
      · rw [k₁ pchF (by simp) (by simp)]; exact (hchF.mono_mem m₁).mono lo₁
      · rw [k₁ psum2 (by simp) (by simp)]; exact Proj.vecListAt_mono (hsum2.mono_mem m₁) lo₁
      · rw [k₁ oT (by simp) (by simp)]; exact (hoT.mono_mem m₁).mono lo₁
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hW
      obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, -, -, h₁₁, h₁₂⟩ := hW
      simp only [Data.set_regs, Function.update_of_ne h₁, Function.update_of_ne h₂,
        Function.update_of_ne h₃, Function.update_of_ne h₄, Function.update_of_ne h₅,
        Function.update_of_ne h₆, Function.update_of_ne h₇, Function.update_of_ne h₈]
      exact k₁ i hi (by simp [h₁₁, h₁₂])
  | true =>
    -- a balanced sum
    have hst1 : x.regs stag2 = 1 := by rw [hstag, hs]; rfl
    have hc : homG4Cost (M := M) (FO := FO) Q s₀ D g₀ mats₁ eqs' = 5 := by
      unfold homG4Cost
      rw [hs]
      rfl
    rw [hc] at hfit ⊢
    refine WP.exists_execWithin ?_
    refine WP.branch_eq hst1 hone (fun _ => ?_) (fun h => absurd rfl h)
    wram_exec [hzero, hf]
    refine ⟨?_, by wram_simp [hf]; omega, by wram_simp [hf]; omega, fun a _ => by wram_simp,
      fun i hi hW => ?_⟩
    · wram_simp [hf]
      rw [homStepD_gt_bal M FO s₀ D g₀ mats₁ eqs' tr hgt hs]
      show (0 : ℕ) = 0 ∧ _ ∧ _ ∧ _
      exact ⟨rfl, hr4a, hoT, hsum2⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hW
      obtain ⟨-, -, -, -, -, -, -, h₈, h₉, h₁₀, -, -⟩ := hW
      simp only [Data.set_regs, Function.update_of_ne h₈, Function.update_of_ne h₉,
        Function.update_of_ne h₁₀]

set_option maxHeartbeats 32000000 in
/-- **The case `J = B` of the homogeneous part on the word RAM** (refines `homStepD` when
`resRank Tb' A > resRank Tb' B`): from the state's chain and degree, the data of `ρ`, the
generators of `P₀` with inverses, the equations `eqs'` of `T'`, the transversal `tr`, the basis of
`T'` and `B = End_A(T')`, under `HomValid`, the program writes the outcome `StepOutAt` within
`homGtCost` instructions (which also bound the cells used). -/
theorem homGt_exec {w : ℕ} (hw : 2 ≤ w) (x : Data (nn MC CQ CF + 19))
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
    (hnb1 : x.regs nb1 = D.bits.length + 1)
    (hmh : x.regs mh = (symChain (rho0 M P16 O15 O11 O6 OL S) D.bits).1 / 2)
    (hg0p : TupleTransporterW.GLPairListAt w x.mem (x.regs pg2p) g₀ f)
    (heqs : VecListAt w x.mem (x.regs psum) eqs'.get f)
    (htr : TupleTransporterW.GLPairListAt w x.mem (x.regs ptr) tr f)
    (hTb : VecListAt w x.mem (x.regs pTb2) (eqsBasis eqs').get f)
    (hBb : IsoMat.MatListAt w x.mem (x.regs pBb) (centBasis eqs' (eqsBasis eqs') mats₁) f)
    (hv : HomValid Q g₀ mats₁ eqs' tr)
    (hgt : ¬resRank (eqsBasis eqs') (algBasis mats₁) ≤
      resRank (eqsBasis eqs') (centBasis eqs' (eqsBasis eqs') mats₁))
    (hfit : Fits w (f + homGtCost MC CQ CF P16 O15 O11 O6 Q S D g₀ mats₁ eqs' tr)) :
    ∃ y, ExecWithin w (homGt MC CQ CF) x y
        (homGtCost MC CQ CF P16 O15 O11 O6 Q S D g₀ mats₁ eqs' tr) ∧
      StepOutAt w y.mem (rho0 M P16 O15 O11 O6 OL S)
        (homStepD M FO (rho0 M P16 O15 O11 O6 OL S) D g₀ mats₁ eqs' tr)
        (y.regs tag) (y.regs oH) (y.regs oT) (y.regs oS) (y.regs m) (y.regs pgl) (y.regs pgp)
        (y.regs pperm) (y.regs pbits) (y.regs nbits) (y.regs peqs) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧
      y.regs frontier ≤ f + homGtCost MC CQ CF P16 O15 O11 O6 Q S D g₀ mats₁ eqs' tr ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      Keeps MC CQ CF x y [m, pgl, pgp, pperm, pbits, nbits, peqs, tag, oH, oT, oS, pr3a, pr3b,
        pchF, mh2, psym3, pn2, pn2m, pr3p, pr4a, pr4b, psym4, pn2b, pmats2, pr3bp, pr4bp, pp,
        stag2, psum2, pr4p, frontier] := by
  obtain ⟨C1, hC1⟩ : ∃ v, homG1Cost MC CQ P16 O15 O11 O6 Q S D g₀ mats₁ eqs' = v := ⟨_, rfl⟩
  obtain ⟨C2, hC2⟩ : ∃ v, homG2Cost MC CQ P16 O15 O11 O6 Q S D g₀ mats₁ eqs' = v := ⟨_, rfl⟩
  obtain ⟨C3, hC3⟩ : ∃ v, homG3Cost (M := M) CF Q (rho0 M P16 O15 O11 O6 OL S) D g₀ mats₁ eqs'
      tr = v := ⟨_, rfl⟩
  obtain ⟨C4, hC4⟩ : ∃ v, homG4Cost (M := M) (FO := FO) Q (rho0 M P16 O15 O11 O6 OL S) D g₀
      mats₁ eqs' = v := ⟨_, rfl⟩
  have hc : homGtCost MC CQ CF P16 O15 O11 O6 Q S D g₀ mats₁ eqs' tr = C1 + C2 + C3 + C4 := by
    unfold homGtCost
    rw [hC1, hC2, hC3, hC4]
  rw [hc] at hfit ⊢
  -- part 1
  obtain ⟨y₁, hy₁, o₁a, o₁b, o₁p, o₁ch, o₁mh2, o₁n2m, lo₁, hi₁, m₁, k₁⟩ :=
    homG1_exec MC CQ CF hw x (Q := Q) (S := S) (D := D) (g₀ := g₀) (mats₁ := mats₁)
      (eqs' := eqs') (tr := tr) hbeta hhalf hf hdd hzero hm hmh hbits hnb hρ hnb1 hg0p hTb hBb hv
      (hfit.of_le (by rw [hC1]; omega))
  rw [hC1] at hi₁
  obtain ⟨F₁, hF₁⟩ : ∃ v, y₁.regs frontier = v := ⟨_, rfl⟩
  rw [hF₁] at o₁a o₁b o₁p o₁ch o₁n2m lo₁ hi₁
  -- part 2
  obtain ⟨y₂, hy₂, o₂a, o₂b, o₂s, o₂m, lo₂, hi₂, m₂, k₂⟩ :=
    homG2_exec MC CQ CF hw y₁ (Q := Q) (S := S) (D := D) (g₀ := g₀) (mats₁ := mats₁)
      (eqs' := eqs') (tr := tr)
      (by rw [k₁ beta (by simp) (by simp)]; exact hbeta)
      (by rw [k₁ half (by simp) (by simp)]; exact hhalf) hF₁
      (by rw [k₁ dd (by simp) (by simp)]; exact hdd)
      (by rw [k₁ pT (by simp) (by simp), k₁ pR (by simp) (by simp), k₁ pB (by simp) (by simp),
            k₁ nB (by simp) (by simp)]
          exact (hρ.mono_mem m₁).mono lo₁)
      (by rw [k₁ nb1 (by simp) (by simp)]; exact hnb1) o₁mh2 o₁ch o₁p o₁n2m
      (by rw [k₁ pTb2 (by simp) (by simp)]; exact Proj.vecListAt_mono (hTb.mono_mem m₁) lo₁) hv
      (hfit.of_le (by rw [hC2]; omega))
  rw [hC2] at hi₂
  obtain ⟨F₂, hF₂⟩ : ∃ v, y₂.regs frontier = v := ⟨_, rfl⟩
  rw [hF₂] at o₂a o₂b o₂s o₂m lo₂ hi₂
  have K₂ := k₁.trans k₂
  have m₂₀ : ∀ a < f, y₂.mem a = x.mem a := fun a ha => by rw [m₂ a (by omega), m₁ a ha]
  -- part 3
  obtain ⟨y₃, hy₃, o₃t, o₃s, o₃v, lo₃, hi₃, m₃, k₃⟩ :=
    homG3_exec MC CQ CF hw y₂ (Q := Q) (s₀ := rho0 M P16 O15 O11 O6 OL S) (D := D) (g₀ := g₀)
      (mats₁ := mats₁) (eqs' := eqs') (tr := tr)
      (by rw [K₂ beta (by simp) (by simp)]; exact hbeta)
      (by rw [K₂ half (by simp) (by simp)]; exact hhalf) hF₂
      (by rw [K₂ dd (by simp) (by simp)]; exact hdd)
      (by rw [k₂ pr3b (by simp) (by simp)]; exact (o₁b.mono_mem m₂).mono lo₂) o₂b
      (by rw [K₂ ptr (by simp) (by simp)]; exact (htr.mono_mem m₂₀).mono (by omega)) o₂m
      (by rw [K₂ psum (by simp) (by simp)]; exact Proj.vecListAt_mono (heqs.mono_mem m₂₀) (by omega))
      hv (hfit.of_le (by rw [hC3]; omega))
  rw [hC3] at hi₃
  obtain ⟨F₃, hF₃⟩ : ∃ v, y₃.regs frontier = v := ⟨_, rfl⟩
  rw [hF₃] at o₃t o₃v lo₃ hi₃
  have K₃ := K₂.trans k₃
  have m₃₁ : ∀ a < F₁, y₃.mem a = y₁.mem a := fun a ha => by rw [m₃ a (by omega), m₂ a ha]
  -- part 4
  obtain ⟨y₄, hy₄, o₄, lo₄, hi₄, m₄, k₄⟩ :=
    homG4_exec MC CQ CF hw y₃ (Q := Q) (s₀ := rho0 M P16 O15 O11 O6 OL S) (D := D) (g₀ := g₀)
      (mats₁ := mats₁) (eqs' := eqs') (tr := tr)
      (by rw [K₃ beta (by simp) (by simp)]; exact hbeta)
      (by rw [K₃ half (by simp) (by simp)]; exact hhalf) hF₃
      (by rw [K₃ one (by simp) (by simp)]; exact hone)
      (by rw [K₃ zero (by simp) (by simp)]; exact hzero) o₃s
      (by rw [k₃ pr4a (by simp) (by simp)]; exact (o₂a.mono_mem m₃).mono lo₃) o₃v
      (by rw [(k₂.trans k₃) mh2 (by simp) (by simp)]; exact o₁mh2)
      (by rw [k₃ psym4 (by simp) (by simp)]; exact (o₂s.mono_mem m₃).mono lo₃)
      (by rw [(k₂.trans k₃) pchF (by simp) (by simp)]; exact (o₁ch.mono_mem m₃₁).mono (by omega))
      (by rw [K₃ nb1 (by simp) (by simp)]; exact hnb1) o₃t hv hgt
      (hfit.of_le (by rw [hC4]; omega))
  rw [hC4] at hi₄
  unfold homGt
  refine WP.exists_execWithin ?_
  refine WP.seq (WP.of_execWithin hy₁ ?_)
  refine WP.seq (WP.of_execWithin hy₂ ?_)
  refine WP.seq (WP.of_execWithin hy₃ ?_)
  refine WP.of_execWithin hy₄ ⟨by omega, o₄, by omega, by omega, fun a ha => ?_,
    (K₃.trans k₄).mono (by simp)⟩
  rw [m₄ a (by omega), m₃ a (by omega), m₂₀ a ha]

end Stages

end StepW

end SingleExponentialLIP.WordRAM.Lemma16W
