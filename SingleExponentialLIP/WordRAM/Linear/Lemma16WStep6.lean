import SingleExponentialLIP.WordRAM.Linear.Lemma16WStep5

/-!
# Lemma 16 on the word RAM: the homogeneous part, its front and the case `J = A`

Contracts of the parts `homF` and `homLe` of the homogeneous part `StepW.hom MC CQ CF`
(`WordRAM/Linear/Lemma16WStep5.lean`) of the halving step (Lemma 14 of *Lattice Isomorphism in
Single-Exponential Time via the Geometry of Shortest Vectors*, Section 5.1). No numbered statement
of the paper is proved here.

* **`homF_exec`**: from the equations `eqs'` of `T'` (`psum`) and the integral matrices `mats₁`
  (`pmats`), the basis `Tb' = eqsBasis eqs'` (`pTb2`), `B = centBasis eqs' Tb' mats₁` (`pBb`), and
  the dimensions `resRank Tb' (algBasis mats₁)` (`rk1`) and `resRank Tb' B` (`rk2`), within
  `homFCost Q mats₁ eqs'`.
* **`homLe_exec`**: in the case `resRank Tb' (algBasis mats₁) ≤ resRank Tb' B`, the outcome
  `homStepD …` (the new state on `Ω₁`, `homStepD_le`) in the role registers (`StepOutAt`), within
  `homLeCost …`.
-/

namespace SingleExponentialLIP.WordRAM.Lemma16W

open Cslib.WordRAM Cslib.WordRAM.Multiword
open Algorithm Algorithm.Isotypic Algorithm.BalancedSplitF Algorithm.PairStabilizer
open scoped Matrix

namespace StepW

variable {M : MembershipOracle} {OL : SimpleQuotientRepOracle} {FO : FactorOracle}

section Execs

variable (MC : MembershipCode M) (CQ : SimpleQuotientRepCode OL) (CF : FactorCode FO)

set_option maxHeartbeats 32000000 in
/-- **The front of the homogeneous part on the word RAM.** -/
theorem homF_exec {w : ℕ} (hw : 2 ≤ w) (x : Data (nn MC CQ CF + 19)) {d f : ℕ} {Q : Mat d}
    {mats₁ : List (Mat d)} {eqs' : List (Vec d)}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hdd : x.regs dd = d)
    (heqs : VecListAt w x.mem (x.regs psum) eqs'.get f)
    (hmats : IsoMat.MatListAt w x.mem (x.regs pmats) mats₁ f)
    (hmB : ∀ X ∈ mats₁, ∀ i j, ratBits (X i j) ≤ 2 * (stepIsoB Q + 1))
    (hmI : ∀ X ∈ mats₁, IsoAlg.Scaled X 1 (2 ^ stepIsoB Q))
    (hfit : Fits w (f + homFCost Q mats₁ eqs')) :
    ∃ y, ExecWithin w (homF MC CQ CF) x y (homFCost Q mats₁ eqs') ∧
      VecListAt w y.mem (y.regs pTb2) (eqsBasis eqs').get (y.regs frontier) ∧
      IsoMat.MatListAt w y.mem (y.regs pBb) (centBasis eqs' (eqsBasis eqs') mats₁)
        (y.regs frontier) ∧
      y.regs rk1 = resRank (eqsBasis eqs') (algBasis mats₁) ∧
      y.regs rk2 = resRank (eqsBasis eqs') (centBasis eqs' (eqsBasis eqs') mats₁) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + homFCost Q mats₁ eqs' ∧
      (∀ a < f, y.mem a = x.mem a) ∧ Keeps MC CQ CF x y [pTb2, pBb, pAb, rk1, rk2, frontier] := by
  unfold homFCost eqsC centC algC rrC at hfit ⊢
  unfold homF
  refine WP.exists_execWithin ?_
  -- the basis `Tb'`
  obtain ⟨y₁, hy₁, o₁, lo₁, hi₁, m₁, k₁⟩ := eqsCall_exec MC CQ CF hw x (b := vecsBits eqs')
    psum pTb2 (by simp) (by simp) hbeta hhalf hf heqs (num_den_le_vecsBits eqs')
    (hfit.of_le (by omega))
  refine WP.seq (WP.of_execWithin hy₁ ?_)
  obtain ⟨F₁, hF₁⟩ : ∃ v, y₁.regs frontier = v := ⟨_, rfl⟩
  rw [hF₁] at o₁ lo₁ hi₁
  -- `B = End_A(T')`
  obtain ⟨y₂, hy₂, o₂, lo₂, hi₂, m₂, k₂⟩ := centCall_exec MC CQ CF hw y₁ (eqs := eqs')
    (Tb := eqsBasis eqs') (mats := mats₁)
    (β := vecsBits eqs' + vecsBits (eqsBasis eqs') + 2 * (stepIsoB Q + 1))
    (by rw [k₁ beta (by simp) (by simp)]; exact hbeta)
    (by rw [k₁ half (by simp) (by simp)]; exact hhalf) hF₁
    (by rw [k₁ dd (by simp) (by simp)]; exact hdd)
    (by rw [k₁ psum (by simp) (by simp)]; exact Proj.vecListAt_mono (heqs.mono_mem m₁) lo₁) o₁
    (by rw [k₁ pmats (by simp) (by simp)]; exact IsoRoundW.matListAt_mono hmats m₁ lo₁)
    (fun r hr j => by have := ratBits_le_vecsBits hr j; omega)
    (fun t ht j => by have := ratBits_le_vecsBits ht j; omega)
    (fun n hn i j => by have := hmB n hn i j; omega) (hfit.of_le (by omega))
  refine WP.seq (WP.of_execWithin hy₂ ?_)
  have K₂ := k₁.trans k₂
  obtain ⟨F₂, hF₂⟩ : ∃ v, y₂.regs frontier = v := ⟨_, rfl⟩
  rw [hF₂] at o₂ lo₂ hi₂
  have m₂' : ∀ a < f, y₂.mem a = x.mem a := fun a ha => by rw [m₂ a (by omega), m₁ a ha]
  -- the algebra `A`
  obtain ⟨y₃, hy₃, o₃, lo₃, hi₃, m₃, k₃⟩ := algCall_exec MC CQ CF hw y₂ (gens := mats₁)
    (N := 2 ^ stepIsoB Q) (by rw [K₂ beta (by simp) (by simp)]; exact hbeta)
    (by rw [K₂ half (by simp) (by simp)]; exact hhalf) hF₂
    (by rw [K₂ dd (by simp) (by simp)]; exact hdd)
    (by rw [K₂ pmats (by simp) (by simp)]; exact IsoRoundW.matListAt_mono hmats m₂' (by omega))
    hmI (hfit.of_le (by omega))
  refine WP.seq (WP.of_execWithin hy₃ ?_)
  have K₃ := K₂.trans k₃
  obtain ⟨F₃, hF₃⟩ : ∃ v, y₃.regs frontier = v := ⟨_, rfl⟩
  rw [hF₃] at o₃ lo₃ hi₃
  have m₃₁ : ∀ a < F₁, y₃.mem a = y₁.mem a := fun a ha => by rw [m₃ a (by omega), m₂ a ha]
  have hTb₃ : VecListAt w y₃.mem (y₃.regs pTb2) (eqsBasis eqs').get F₃ := by
    rw [k₃ pTb2 (by simp) (by simp), k₂ pTb2 (by simp) (by simp)]
    exact Proj.vecListAt_mono (o₁.mono_mem m₃₁) (by omega)
  -- `resRank Tb' (algBasis mats₁)`
  obtain ⟨y₄, hy₄, o₄, lo₄, hi₄, m₄, k₄⟩ := rrCall_exec MC CQ CF hw y₃ (Tb := eqsBasis eqs')
    (Xs := algBasis mats₁) (β := vecsBits (eqsBasis eqs') + matsBits (algBasis mats₁))
    (ℓ := vecsBits (eqsBasis eqs') + matsBits (algBasis mats₁)) pAb rk1 (by simp) (by simp)
    (by rw [K₃ beta (by simp) (by simp)]; exact hbeta)
    (by rw [K₃ half (by simp) (by simp)]; exact hhalf) hF₃
    (by rw [K₃ dd (by simp) (by simp)]; exact hdd) o₃ hTb₃
    (fun X hX i j => by have := ratBits_le_matsBits hX i j; omega)
    (fun X hX i j => by
      have := ratBits_le_matsBits hX i j
      have := GramMatW.ratDigits_le_ratBits hw (X i j)
      omega)
    (fun t ht j => by have := ratBits_le_vecsBits ht j; omega)
    (fun t ht j => by
      have := ratBits_le_vecsBits ht j
      have := GramMatW.ratDigits_le_ratBits hw (t j)
      omega)
    (hfit.of_le (by omega))
  refine WP.seq (WP.of_execWithin hy₄ ?_)
  have K₄ := K₃.trans k₄
  obtain ⟨F₄, hF₄⟩ : ∃ v, y₄.regs frontier = v := ⟨_, rfl⟩
  rw [hF₄] at lo₄ hi₄
  have m₄₂ : ∀ a < F₂, y₄.mem a = y₂.mem a := fun a ha => by rw [m₄ a (by omega), m₃ a ha]
  have m₄₁ : ∀ a < F₁, y₄.mem a = y₁.mem a := fun a ha => by
    rw [m₄ a (by omega), m₃ a (by omega), m₂ a ha]
  have hTb₄ : VecListAt w y₄.mem (y₄.regs pTb2) (eqsBasis eqs').get F₄ := by
    rw [k₄ pTb2 (by simp) (by simp), k₃ pTb2 (by simp) (by simp), k₂ pTb2 (by simp) (by simp)]
    exact Proj.vecListAt_mono (o₁.mono_mem m₄₁) (by omega)
  have hBb₄ : IsoMat.MatListAt w y₄.mem (y₄.regs pBb) (centBasis eqs' (eqsBasis eqs') mats₁)
      F₄ := by
    rw [k₄ pBb (by simp) (by simp), k₃ pBb (by simp) (by simp)]
    exact IsoRoundW.matListAt_mono o₂ m₄₂ (by omega)
  -- `resRank Tb' B`
  obtain ⟨y₅, hy₅, o₅, lo₅, hi₅, m₅, k₅⟩ := rrCall_exec MC CQ CF hw y₄ (Tb := eqsBasis eqs')
    (Xs := centBasis eqs' (eqsBasis eqs') mats₁)
    (β := vecsBits (eqsBasis eqs') + matsBits (centBasis eqs' (eqsBasis eqs') mats₁))
    (ℓ := vecsBits (eqsBasis eqs') + matsBits (centBasis eqs' (eqsBasis eqs') mats₁)) pBb rk2
    (by simp) (by simp) (by rw [K₄ beta (by simp) (by simp)]; exact hbeta)
    (by rw [K₄ half (by simp) (by simp)]; exact hhalf) hF₄
    (by rw [K₄ dd (by simp) (by simp)]; exact hdd) hBb₄ hTb₄
    (fun X hX i j => by have := ratBits_le_matsBits hX i j; omega)
    (fun X hX i j => by
      have := ratBits_le_matsBits hX i j
      have := GramMatW.ratDigits_le_ratBits hw (X i j)
      omega)
    (fun t ht j => by have := ratBits_le_vecsBits ht j; omega)
    (fun t ht j => by
      have := ratBits_le_vecsBits ht j
      have := GramMatW.ratDigits_le_ratBits hw (t j)
      omega)
    (hfit.of_le (by omega))
  refine WP.of_execWithin hy₅ ?_
  have K₅ := K₄.trans k₅
  have m₅₄ : ∀ a < F₄, y₅.mem a = y₄.mem a := m₅
  refine ⟨by omega, ?_, ?_, ?_, o₅, by omega, by omega, fun a ha => ?_, K₅.mono (by simp)⟩
  · rw [k₅ pTb2 (by simp) (by simp)]; exact Proj.vecListAt_mono (hTb₄.mono_mem m₅₄) lo₅
  · rw [k₅ pBb (by simp) (by simp)]; exact IsoRoundW.matListAt_mono hBb₄ m₅₄ lo₅
  · rw [k₅ rk1 (by simp) (by simp)]; exact o₄
  · rw [m₅ a (by omega), m₄ a (by omega), m₃ a (by omega), m₂ a (by omega), m₁ a ha]

set_option maxHeartbeats 32000000 in
/-- **The case `J = A` of the homogeneous part on the word RAM**: `r₃ = C(A)` and the new state
on `Ω₁` (`homStepD_le`). -/
theorem homLe_exec {w : ℕ} (hw : 2 ≤ w) (x : Data (nn MC CQ CF + 19))
    {P16 : QuotientSolvableRadicalOracle} {O15 : QuotientSocleOracle}
    {O11 : QuotientChiefSeriesOracle} {O6 : QuotientCentralizerOracle} {d f : ℕ}
    {Q : Mat d} {S : List (GL (Fin d) ℤ)} {D : HData d} {g₀ : List (GL (Fin d) ℤ)}
    {mats₁ : List (Mat d)} {eqs' : List (Vec d)} {tr : List (GL (Fin d) ℤ)}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hdd : x.regs dd = d) (hone : x.regs one = 1)
    (hρ : RhoDataAt M P16 O15 O11 O6 OL w x.mem S (x.regs pT) (x.regs pR) (x.regs pB)
      (x.regs nB) f)
    (hchT : WordsAt x.mem (x.regs pchT) (chainWords (D.bits ++ [true])) f)
    (hnb1 : x.regs nb1 = D.bits.length + 1)
    (hmh : x.regs mh = (symChain (rho0 M P16 O15 O11 O6 OL S) D.bits).1 / 2)
    (hg0p : TupleTransporterW.GLPairListAt w x.mem (x.regs pg2p) g₀ f)
    (hmats : IsoMat.MatListAt w x.mem (x.regs pmats) mats₁ f)
    (heqs : VecListAt w x.mem (x.regs psum) eqs'.get f)
    (htr : TupleTransporterW.GLPairListAt w x.mem (x.regs ptr) tr f)
    (hTb : VecListAt w x.mem (x.regs pTb2) (eqsBasis eqs').get f)
    (hv : HomValid Q g₀ mats₁ eqs' tr)
    (hle : resRank (eqsBasis eqs') (algBasis mats₁) ≤
      resRank (eqsBasis eqs') (centBasis eqs' (eqsBasis eqs') mats₁))
    (hfit : Fits w (f + homLeCost MC CQ P16 O15 O11 O6 Q S D g₀ mats₁ eqs' tr)) :
    ∃ y, ExecWithin w (homLe MC CQ CF) x y (homLeCost MC CQ P16 O15 O11 O6 Q S D g₀ mats₁ eqs' tr) ∧
      StepOutAt w y.mem (rho0 M P16 O15 O11 O6 OL S)
        (homStepD M FO (rho0 M P16 O15 O11 O6 OL S) D g₀ mats₁ eqs' tr)
        (y.regs tag) (y.regs oH) (y.regs oT) (y.regs oS) (y.regs m) (y.regs pgl) (y.regs pgp)
        (y.regs pperm) (y.regs pbits) (y.regs nbits) (y.regs peqs) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧
      y.regs frontier ≤ f + homLeCost MC CQ P16 O15 O11 O6 Q S D g₀ mats₁ eqs' tr ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      Keeps MC CQ CF x y [m, pgl, pgp, pperm, pbits, nbits, peqs, tag, oT, pr3a, pr3b, pr3p,
        psym3, pr3bp, frontier] := by
  have hQ := hv.posDef
  obtain ⟨hOb, hgb, hTbb⟩ := conj_bounds hQ hv.iso₀ (Xs₀ := mats₁) (Tb := eqsBasis eqs')
    (β₁ := vecsBits (eqsBasis eqs')) (fun X hX i j => by have := hv.matsB X hX i j; omega)
    (fun t ht j => ratBits_le_vecsBits ht j)
  have hiso₃ := hv.r3A_iso M
  have hsnd₃ := hv.r3A_snd M
  rw [homStepD_le M FO _ D g₀ mats₁ eqs' tr hle]
  unfold homLeCost conjC pairsC symC prodC at hfit ⊢
  unfold homLe
  refine WP.exists_execWithin ?_
  -- `r₃ = C(A)`
  obtain ⟨y₁, hy₁, o₁a, o₁b, lo₁, hi₁, m₁, k₁⟩ := conjCall_exec MC CQ CF hw x (L := stepIsoL Q)
    pg2p pmats pTb2 pr3a pr3b (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    (by simp) hQ hv.iso₀ hv.span hOb hgb (closure_digits hw hQ hv.iso₀) hf hdd hbeta hhalf hg0p
    hmats hTb hTbb (hfit.of_le (by omega))
  refine WP.seq (WP.of_execWithin hy₁ ?_)
  obtain ⟨F₁, hF₁⟩ : ∃ v, y₁.regs frontier = v := ⟨_, rfl⟩
  rw [hF₁] at o₁a o₁b lo₁ hi₁
  have o₁a' : GLListAt w y₁.mem (y₁.regs pr3a) (homR3A M g₀ mats₁ eqs').1 F₁ := o₁a
  have o₁b' : GLListAt w y₁.mem (y₁.regs pr3b) (homR3A M g₀ mats₁ eqs').2 F₁ := o₁b
  -- `r₃.1` with inverses
  obtain ⟨y₂, hy₂, o₂, lo₂, hi₂, m₂, k₂⟩ := pairsCall_exec MC CQ CF hw y₁ (b := stepIsoB Q)
    pr3a pr3p (by simp) (by simp) (by rw [k₁ beta (by simp) (by simp)]; exact hbeta)
    (by rw [k₁ half (by simp) (by simp)]; exact hhalf) hF₁ o₁a'
    (fun g hg => iso_entries hQ (hiso₃ g hg)) (hfit.of_le (by omega))
  refine WP.seq (WP.of_execWithin hy₂ ?_)
  have K₂ := k₁.trans k₂
  obtain ⟨F₂, hF₂⟩ : ∃ v, y₂.regs frontier = v := ⟨_, rfl⟩
  rw [hF₂] at o₂ lo₂ hi₂
  have m₂' : ∀ a < f, y₂.mem a = x.mem a := fun a ha => by rw [m₂ a (by omega), m₁ a ha]
  -- the permutations of `r₃.1` on `Ω₁`
  obtain ⟨y₃, hy₃, o₃, lo₃, hi₃, m₃, k₃⟩ := symCall_exec MC CQ CF hw y₂
    (gens := (homR3A M g₀ mats₁ eqs').1) (bs := D.bits ++ [true]) (Lg := stepIsoL Q)
    (L := factL P16 O15 O11 O6 S) pr3a pchT nb1 psym3 (by simp) (by simp) (by simp) (by simp)
    hF₂ (by rw [K₂ beta (by simp) (by simp)]; exact hbeta)
    (by rw [K₂ half (by simp) (by simp)]; exact hhalf)
    (by rw [k₂ pr3a (by simp) (by simp)]; exact (o₁a'.mono_mem m₂).mono lo₂)
    (fun g hg => iso_digits hw hQ (hiso₃ g hg))
    (by rw [K₂ pT (by simp) (by simp), K₂ pR (by simp) (by simp), K₂ pB (by simp) (by simp),
          K₂ nB (by simp) (by simp)]
        exact (hρ.mono_mem m₂').mono (by omega))
    (le_factL P16 O15 O11 O6 S)
    (by rw [K₂ pchT (by simp) (by simp)]; exact (hchT.mono_mem m₂').mono (by omega))
    (by rw [K₂ nb1 (by simp) (by simp), hnb1]; simp) (hfit.of_le (by omega))
  refine WP.seq (WP.of_execWithin hy₃ ?_)
  have K₃ := K₂.trans k₃
  obtain ⟨F₃, hF₃⟩ : ∃ v, y₃.regs frontier = v := ⟨_, rfl⟩
  rw [hF₃] at o₃ lo₃ hi₃
  have m₃₁ : ∀ a < F₁, y₃.mem a = y₁.mem a := fun a ha => by rw [m₃ a (by omega), m₂ a ha]
  -- `r₃.2` with inverses
  obtain ⟨y₄, hy₄, o₄, lo₄, hi₄, m₄, k₄⟩ := pairsCall_exec MC CQ CF hw y₃ (b := stepIsoB Q)
    pr3b pr3bp (by simp) (by simp) (by rw [K₃ beta (by simp) (by simp)]; exact hbeta)
    (by rw [K₃ half (by simp) (by simp)]; exact hhalf) hF₃
    (by rw [k₃ pr3b (by simp) (by simp), k₂ pr3b (by simp) (by simp)]
        exact (o₁b'.mono_mem m₃₁).mono (by omega))
    (fun g hg => iso_entries hQ (hsnd₃ g hg)) (hfit.of_le (by omega))
  refine WP.seq (WP.of_execWithin hy₄ ?_)
  have K₄ := K₃.trans k₄
  obtain ⟨F₄, hF₄⟩ : ∃ v, y₄.regs frontier = v := ⟨_, rfl⟩
  rw [hF₄] at o₄ lo₄ hi₄
  have m₄' : ∀ a < f, y₄.mem a = x.mem a := fun a ha => by
    rw [m₄ a (by omega), m₃ a (by omega), m₂' a ha]
  -- the product of the transversals
  obtain ⟨y₅, hy₅, o₅, lo₅, hi₅, m₅, k₅⟩ := prodCall_exec MC CQ CF hw y₄ (L := stepIsoL Q)
    (T₁ := tr) (T₂ := (homR3A M g₀ mats₁ eqs').2) ptr pr3bp oT (by simp) (by simp) (by simp)
    (by rw [K₄ beta (by simp) (by simp)]; exact hbeta) hF₄
    (by rw [K₄ ptr (by simp) (by simp)]; exact (htr.mono_mem m₄').mono (by omega)) o₄
    (iso_pair_digits hw hQ hv.trIso) (iso_pair_digits hw hQ hsnd₃) (hfit.of_le (by omega))
  refine WP.seq (WP.of_execWithin hy₅ ?_)
  have K₅ := K₄.trans k₅
  obtain ⟨F₅, hF₅⟩ : ∃ v, y₅.regs frontier = v := ⟨_, rfl⟩
  rw [hF₅] at o₅ lo₅ hi₅
  have m₅₃ : ∀ a < F₃, y₅.mem a = y₃.mem a := fun a ha => by rw [m₅ a (by omega), m₄ a ha]
  have m₅₂ : ∀ a < F₂, y₅.mem a = y₂.mem a := fun a ha => by
    rw [m₅ a (by omega), m₄ a (by omega), m₃ a ha]
  have m₅' : ∀ a < f, y₅.mem a = x.mem a := fun a ha => by rw [m₅ a (by omega), m₄' a ha]
  -- the values of the new state
  have v₁ : y₅.regs pr3a = y₁.regs pr3a := by
    rw [k₅ pr3a (by simp) (by simp), k₄ pr3a (by simp) (by simp), k₃ pr3a (by simp) (by simp),
      k₂ pr3a (by simp) (by simp)]
  have v₂ : y₅.regs pr3p = y₂.regs pr3p := by
    rw [k₅ pr3p (by simp) (by simp), k₄ pr3p (by simp) (by simp), k₃ pr3p (by simp) (by simp)]
  have v₃ : y₅.regs psym3 = y₃.regs psym3 := by
    rw [k₅ psym3 (by simp) (by simp), k₄ psym3 (by simp) (by simp)]
  have v₄ : y₅.regs pchT = x.regs pchT := K₅ pchT (by simp) (by simp)
  have v₅ : y₅.regs nb1 = D.bits.length + 1 := by rw [K₅ nb1 (by simp) (by simp), hnb1]
  have v₆ : y₅.regs psum = x.regs psum := K₅ psum (by simp) (by simp)
  have v₇ : y₅.regs mh = (symChain (rho0 M P16 O15 O11 O6 OL S) D.bits).1 / 2 := by
    rw [K₅ mh (by simp) (by simp), hmh]
  have v₈ : y₅.regs one = 1 := by rw [K₅ one (by simp) (by simp), hone]
  obtain ⟨A₁, hA₁⟩ : ∃ v, y₁.regs pr3a = v := ⟨_, rfl⟩
  obtain ⟨A₂, hA₂⟩ : ∃ v, y₂.regs pr3p = v := ⟨_, rfl⟩
  obtain ⟨A₃, hA₃⟩ : ∃ v, y₃.regs psym3 = v := ⟨_, rfl⟩
  obtain ⟨A₄, hA₄⟩ : ∃ v, x.regs pchT = v := ⟨_, rfl⟩
  obtain ⟨A₆, hA₆⟩ : ∃ v, x.regs psum = v := ⟨_, rfl⟩
  rw [hA₁] at o₁a'
  rw [hA₂] at o₂
  rw [hA₃] at o₃
  rw [hA₄] at hchT
  rw [hA₆] at heqs
  rw [hA₁] at v₁
  rw [hA₂] at v₂
  rw [hA₃] at v₃
  rw [hA₄] at v₄
  rw [hA₆] at v₆
  -- the moves
  wram_exec [v₁, v₂, v₃, v₄, v₅, v₆, v₇, v₈]
  refine ⟨⟨?_, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩, by wram_simp; omega, by wram_simp; omega,
    fun a ha => ?_, fun i hi hW => ?_⟩
  · wram_simp
  · wram_simp
    rw [symChain_true_fst]
  · wram_simp
    exact (o₁a'.mono_mem fun a ha => by rw [m₅ a (by omega), m₄ a (by omega), m₃ a (by omega),
      m₂ a (by omega)]).mono (by omega)
  · wram_simp
    exact (o₂.mono_mem m₅₂).mono (by omega)
  · wram_simp
    exact (o₃.mono_mem m₅₃).mono (by omega)
  · wram_simp
    exact (hchT.mono_mem m₅').mono (by omega)
  · wram_simp
    simp
  · wram_simp
    exact Proj.vecListAt_mono (heqs.mono_mem m₅') (by omega)
  · wram_simp
    rw [hF₅]
    exact o₅
  · wram_simp
    exact m₅' a ha
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hW
    obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, h₁₃, h₁₄, h₁₅⟩ := hW
    simp only [Data.set_regs, Function.update_of_ne h₁, Function.update_of_ne h₂,
      Function.update_of_ne h₃, Function.update_of_ne h₄, Function.update_of_ne h₅,
      Function.update_of_ne h₆, Function.update_of_ne h₇, Function.update_of_ne h₈]
    exact K₅ i hi (by simp [h₉, h₁₀, h₁₁, h₁₂, h₁₃, h₁₄, h₁₅])

end Execs

end StepW

end SingleExponentialLIP.WordRAM.Lemma16W
