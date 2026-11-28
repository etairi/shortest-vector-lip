import SingleExponentialLIP.Cost.BSBounds2
import SingleExponentialLIP.Cost.AsmBounds3
import SingleExponentialLIP.Cost.AnswerHeights

/-!
# Lemma 16's heights, part 3: the outputs of the balanced split

Lemma 16 of *Lattice Isomorphism in Single-Exponential Time via the Geometry of Shortest Vectors*
(*A balanced subspace with a small orbit*, Section 5.1) returns generators of a subgroup `H`, a
transversal, and a basis of a balanced `H`-invariant subspace `S`; its last sentence states the
height bound "A basis of `S` in the original lattice coordinates has height `w^{O(1)} (B* + 1)` for
input Gram height `B*`". The interface `BalancedSplit` does not record this bound nor the number of
generators of `H`; the assembly of Lemma 18 needs both (`AsmBounds.BSBounded`). This file proves
them for the Level-F implementation `balancedSplitOf` (`Algorithm/BalancedSplitF.lean`).

## The argument

* **Generators.** Every return path of `loopF` (`halvingStepF`, `homStepF`, `terminalF`) returns the
  generators of a stabilizer computed by `stabF`, which are an output of `matPrune M []`
  (`stepOK_halvingStepF`, `loopF_ok`). A pruned list of integral isometries of a positive definite
  form is strictly enlarging, so it has at most `⌊log₂ 3^{w²}⌋ ≤ 2 w²` elements
  (`answerHt_length_matPrune_le`, Lemma 8).
* **The subspace.** The returned basis is `eqsBasis E` (or a prefix of it, in the terminal case),
  where `E` is the list of equations accumulated along the halving steps: the equations of `T`
  start empty (`T = E = ℚ^w` after Lemma 10), and every step appends the rows of a matrix
  `sumMat FO (gens.map rm) I` for a list `gens` of generators of a subgroup, all integral
  isometries of the same `Q` (`stabF_iso`, `kerGensF_iso`). The heights of these rows are bounded
  through `Q` alone (`ht_rowsOf_sumMat_le`), so they do not compound along the steps; the kernel
  basis of any number of such rows has heights `bsS1 w R` (`ht_eqsBasis_le`).

## Main results

* `stepOK_homStepF`, `stepOK_halvingStepF`, `loopF_ok`, `balancedSplitF_ok`.
* `bsBounded_balancedSplitOf_of_le`: `BSBounded (balancedSplitOf …) c` for every `c ≥ 2` with
  `bsS1 w (bsR1 w (isoBits w h)) ≤ c (w + 1)^c (h + 1)`.
* **`bsBounded_balancedSplitOf`**: `∃ c, BSBounded (balancedSplitOf hKP C hC hHM hGK hRob M P16 O15
  O11 O6 OL FO) c`, with the paper's `w^{O(1)} (B* + 1)` as `c (w + 1)^c (h + 1)`;
  `exists_bsBounded_balancedSplitOf_uniform` (one `c` for all hypotheses and oracles). The guarded
  forms are in `Cost/BSBounds4.lean`.
-/

namespace SingleExponentialLIP.BSBounds

open Algorithm Algorithm.BalancedSplitF WordRAM

variable {w : ℕ}

/-! ### Rows of bounded height -/

/-- Every entry of every equation has height at most `R`. -/
def RowsLe (R : ℕ) (eqs : List (Vec w)) : Prop := ∀ v ∈ eqs, ∀ i, ht (v i) ≤ R

/-- No equations. -/
theorem rowsLe_nil (R : ℕ) : RowsLe R ([] : List (Vec w)) := fun _ h => absurd h List.not_mem_nil

/-- Concatenation. -/
theorem RowsLe.append {R : ℕ} {eqs eqs' : List (Vec w)} (h : RowsLe R eqs) (h' : RowsLe R eqs') :
    RowsLe R (eqs ++ eqs') := by
  intro v hv
  rcases List.mem_append.1 hv with hv | hv
  · exact h v hv
  · exact h' v hv

/-- **The outcome of a halving step is admissible**: a balanced outcome has pruned generators and
the kernel basis of bounded equations; a new state has isometric generators and bounded equations. -/
def StepOK (Q : Matrix (Fin w) (Fin w) ℚ) (M : MembershipOracle) (R : ℕ) : StepOut w → Prop
  | .balanced H _ S => (∃ xs, H = matPrune M [] xs) ∧ ∃ E, RowsLe R E ∧ S = eqsBasis E
  | .next st _ => (∀ g ∈ st.gens, IsQIsometry Q g) ∧ RowsLe R st.eqs

section Steps

variable (M : MembershipOracle) (FO : FactorOracle) {Q : Matrix (Fin w) (Fin w) ℚ}
  (hQ : Q.PosDef) {R : ℕ}
  (hrow : ∀ gens : List (GL (Fin w) ℤ), (∀ g ∈ gens, IsQIsometry Q g) →
    ∀ I, RowsLe R (rowsOf (sumMat FO (gens.map rm) I)))

include hQ hrow

/-- **The homogeneous part of the halving step is admissible** (`homStepF`): all generators are
outputs of `stabF` or `kerGensF` on isometries, and the new equations are rows of `sumMat`. -/
theorem stepOK_homStepF (m : ℕ) (sym : GL (Fin w) ℤ → Equiv.Perm (Fin m))
    {g₀ : List (GL (Fin w) ℤ)} (hg₀ : ∀ g ∈ g₀, IsQIsometry Q g) (mats₁ : List (Isotypic.Mat w))
    {eqs' : List (Vec w)} (heqs : RowsLe R eqs') (tr : List (GL (Fin w) ℤ)) :
    StepOK Q M R (homStepF M FO m sym g₀ mats₁ eqs' tr) := by
  unfold homStepF
  dsimp only
  split_ifs with hc
  · exact ⟨stabF_iso M hQ hg₀ _ _ _, heqs⟩
  · have h₃ := stabF_iso M hQ hg₀ conjAct (agreeB (eqsBasis eqs'))
      (centBasis eqs' (eqsBasis eqs') mats₁)
    have h₄ := stabF_iso M hQ h₃ conjAct (agreeB (eqsBasis eqs'))
      ((kerGensF M (stabF M g₀ conjAct (agreeB (eqsBasis eqs'))
        (centBasis eqs' (eqsBasis eqs') mats₁)).1
        (restrictSym (highList m) (nodup_highList m) sym)).map rm)
    have h₅ := kerGensF_iso M hQ h₄ (restrictSym (highList m) (nodup_highList m) sym)
    split
    · exact ⟨⟨_, rfl⟩, _, heqs.append (hrow _ h₅ _), rfl⟩
    · exact ⟨h₄, heqs.append (hrow _ h₅ _)⟩

/-- **The halving step is admissible** (`halvingStepF`, Lemma 14). -/
theorem stepOK_halvingStepF {st : HState w} (hst : ∀ g ∈ st.gens, IsQIsometry Q g)
    (heqs : RowsLe R st.eqs) : StepOK Q M R (halvingStepF M FO st) := by
  unfold halvingStepF
  dsimp only
  have h₁ := stabF_iso M hQ hst (finsetAct st.sym) (fun a b => decide (a = b))
    (lowList st.m).toFinset
  have h₂ := stabF_iso M hQ h₁ conjAct (agreeB (eqsBasis st.eqs)) ((kerGensF M st.gens st.sym).map rm)
  have hn₁ := kerGensF_iso M hQ h₂ (restrictSym (lowList st.m) (nodup_lowList st.m) st.sym)
  split
  · exact ⟨⟨_, rfl⟩, _, heqs.append (hrow _ hn₁ _), rfl⟩
  · exact stepOK_homStepF M FO hQ hrow _ _ h₂ _ (heqs.append (hrow _ hn₁ _)) _

/-- **The loop is admissible** (`loopF`, Lemma 16): its generators are an output of `matPrune M []`,
and its basis lies in the kernel basis of a list of bounded equations. -/
theorem loopF_ok : ∀ (fuel : ℕ) (st : HState w) (tr : List (GL (Fin w) ℤ)),
    (∀ g ∈ st.gens, IsQIsometry Q g) → RowsLe R st.eqs →
      (∃ xs, (loopF M FO fuel st tr).1 = matPrune M [] xs) ∧
        ∃ E, RowsLe R E ∧ ∀ s ∈ (loopF M FO fuel st tr).2.2, s ∈ eqsBasis E := by
  intro fuel
  induction fuel with
  | zero =>
    intro st tr _ heqs
    exact ⟨⟨_, rfl⟩, st.eqs, heqs, fun s hs => List.mem_of_mem_take hs⟩
  | succ fuel ih =>
    intro st tr hst heqs
    simp only [loopF]
    split_ifs with hm
    · exact ⟨⟨_, rfl⟩, st.eqs, heqs, fun s hs => List.mem_of_mem_take hs⟩
    · have hstep := stepOK_halvingStepF M FO hQ hrow hst heqs
      cases hout : halvingStepF M FO st with
      | balanced H tr' S =>
        rw [hout] at hstep
        obtain ⟨hH, E, hE, rfl⟩ := hstep
        exact ⟨hH, E, hE, fun s hs => hs⟩
      | next st' tr' =>
        rw [hout] at hstep
        exact ih st' _ hstep.1 hstep.2

end Steps

/-- **The balanced split is admissible** (`balancedSplitF`): Lemma 10's generators are isometries
(`lemma10F_spec`, under [HM16], [GK00], [Rob24]), the initial state has no equations, and the loop
is admissible. -/
theorem balancedSplitF_ok (hHM : HalasiMaroti) (hGK : GuralnickKantor.{0}) (hRob : RobinsonBound)
    (M : MembershipOracle) (P16 : QuotientSolvableRadicalOracle) (O15 : QuotientSocleOracle)
    (O11 : QuotientChiefSeriesOracle) (O6 : QuotientCentralizerOracle)
    (OL : SimpleQuotientRepOracle) (FO : FactorOracle) {Q : Matrix (Fin w) (Fin w) ℚ}
    (hQ : Q.PosDef) {S : List (GL (Fin w) ℤ)} (hS : ∀ g ∈ S, IsQIsometry Q g) {R : ℕ}
    (hrow : ∀ gens : List (GL (Fin w) ℤ), (∀ g ∈ gens, IsQIsometry Q g) →
      ∀ I, RowsLe R (rowsOf (sumMat FO (gens.map rm) I))) :
    (∃ xs, (balancedSplitF M P16 O15 O11 O6 OL FO Q S).1 = matPrune M [] xs) ∧
      ∃ E, RowsLe R E ∧ ∀ s ∈ (balancedSplitF M P16 O15 O11 O6 OL FO Q S).2.2, s ∈ eqsBasis E := by
  have hL := Lemma10.lemma10F_spec hHM hGK hRob M P16 O15 O11 O6 OL hQ hS
  exact loopF_ok M FO hQ hrow _ _ _ (fun g hg => closure_le_aut hS (hL.gens_mem g hg))
    (rowsLe_nil R)

/-! ### `BSBounded` -/

/-- `⌊log₂ 3^{w²}⌋ ≤ c (w + 1)^c` for `c ≥ 2`. -/
theorem log_three_pow_le {c : ℕ} (hc : 2 ≤ c) (w : ℕ) :
    Nat.log 2 (3 ^ (w * w)) ≤ c * (w + 1) ^ c := by
  have h₁ : Nat.log 2 (3 ^ (w * w)) ≤ 2 * (w * w) := by
    have h : 3 ^ (w * w) ≤ 2 ^ (2 * (w * w)) :=
      calc 3 ^ (w * w) ≤ 4 ^ (w * w) := Nat.pow_le_pow_left (by norm_num) _
        _ = 2 ^ (2 * (w * w)) := by rw [pow_mul 2 2 (w * w)]; norm_num
    calc Nat.log 2 (3 ^ (w * w)) ≤ Nat.log 2 (2 ^ (2 * (w * w))) := Nat.log_mono_right h
      _ = 2 * (w * w) := Nat.log_pow (by norm_num) _
  have h₂ : w * w ≤ (w + 1) ^ c :=
    calc w * w ≤ (w + 1) ^ 2 := by nlinarith
      _ ≤ (w + 1) ^ c := pow_succ_le_pow_succ w hc
  exact h₁.trans (Nat.mul_le_mul hc h₂)

/-- The `run` of `balancedSplitOf` is `balancedSplitF` (by definition). -/
theorem run_balancedSplitOf (hKP : KovacsPraeger) (C : ℕ) (hC : JordanSectionBound.{0} C)
    (hHM : HalasiMaroti) (hGK : GuralnickKantor.{0}) (hRob : RobinsonBound)
    (M : MembershipOracle) (P16 : QuotientSolvableRadicalOracle) (O15 : QuotientSocleOracle)
    (O11 : QuotientChiefSeriesOracle) (O6 : QuotientCentralizerOracle)
    (OL : SimpleQuotientRepOracle) (FO : FactorOracle) (Q : Matrix (Fin w) (Fin w) ℚ)
    (S : List (GL (Fin w) ℤ)) :
    (balancedSplitOf hKP C hC hHM hGK hRob M P16 O15 O11 O6 OL FO).run Q S =
      balancedSplitF M P16 O15 O11 O6 OL FO Q S :=
  rfl

/-- **Lemma 16's outputs are bounded, for an explicit constant**: every `c ≥ 2` dominating the
height bound `bsS1 w (bsR1 w (isoBits w h))` of the kernel bases of the summand equations works
for `balancedSplitOf` (at most `⌊log₂ 3^{w²}⌋ ≤ c (w + 1)^c` generators of `H`, a basis of `S` of
height at most `c (w + 1)^c (h + 1)`). -/
theorem bsBounded_balancedSplitOf_of_le (hKP : KovacsPraeger) (C : ℕ)
    (hC : JordanSectionBound.{0} C) (hHM : HalasiMaroti) (hGK : GuralnickKantor.{0})
    (hRob : RobinsonBound) (M : MembershipOracle) (P16 : QuotientSolvableRadicalOracle)
    (O15 : QuotientSocleOracle) (O11 : QuotientChiefSeriesOracle) (O6 : QuotientCentralizerOracle)
    (OL : SimpleQuotientRepOracle) (FO : FactorOracle) {c : ℕ} (hc2 : 2 ≤ c)
    (hc : ∀ w h, bsS1 w (bsR1 w (IntBoundW.isoBits w h)) ≤ c * (w + 1) ^ c * (h + 1)) :
    AsmBounds.BSBounded (balancedSplitOf hKP C hC hHM hGK hRob M P16 O15 O11 O6 OL FO) c := by
  have key : ∀ {w : ℕ} (Q : Matrix (Fin w) (Fin w) ℚ) (S : List (GL (Fin w) ℤ)) {h : ℕ},
      Q.PosDef → (∀ g ∈ S, IsQIsometry Q g) → (∀ i j, ht (Q i j) ≤ h) →
      (∃ xs, (balancedSplitF M P16 O15 O11 O6 OL FO Q S).1 = matPrune M [] xs) ∧
        ∃ E, RowsLe (bsR1 w (IntBoundW.isoBits w h)) E ∧
          ∀ s ∈ (balancedSplitF M P16 O15 O11 O6 OL FO Q S).2.2, s ∈ eqsBasis E := by
    intro w Q S h hQ hS hQh
    exact balancedSplitF_ok hHM hGK hRob M P16 O15 O11 O6 OL FO hQ hS
      (fun _ hgens I => ht_rowsOf_sumMat_le FO hQ hQh hgens I)
  refine ⟨fun {w} Q S hQ hS hw => ?_, fun {w} Q S {h} hQ hS _ hQh => ?_⟩
  · obtain ⟨⟨xs, hxs⟩, -⟩ := key Q S (h := Finset.univ.sup fun p : Fin w × Fin w => ht (Q p.1 p.2))
      hQ hS (fun i j => Finset.le_sup (f := fun p : Fin w × Fin w => ht (Q p.1 p.2))
        (Finset.mem_univ (i, j)))
    have hmem := (balancedSplitF_spec hKP hC hHM hGK hRob M P16 O15 O11 O6 OL FO Q S hQ hS hw).1
    have hiso : ∀ x ∈ matPrune M [] xs, IsQIsometry Q x := by
      rw [← hxs]
      exact fun x hx => closure_le_aut hS (hmem x hx)
    rw [run_balancedSplitOf, hxs]
    exact (answerHt_length_matPrune_le M hQ xs hiso).trans (log_three_pow_le hc2 w)
  · obtain ⟨-, E, hE, hsub⟩ := key Q S hQ hS hQh
    rw [run_balancedSplitOf]
    intro s hs i
    exact (ht_eqsBasis_le hE s (hsub s hs) i).trans (hc w h)

/-- **Lemma 16's outputs are bounded** (the last sentence of Lemma 16): the balanced split
`balancedSplitOf` satisfies `BSBounded` — at most `c (w + 1)^c` generators of `H`, and a basis of
`S` of height at most `c (w + 1)^c (h + 1)` for Gram entries of height at most `h`. Hypotheses: those
of `balancedSplitOf` ([KP89], a Jordan constant `C`, [HM16], [GK00], [Rob24]); the oracles carry
their specifications ([LLL82] for `FO`; Mignotte's bound needs only that the factors divide). -/
theorem bsBounded_balancedSplitOf (hKP : KovacsPraeger) (C : ℕ) (hC : JordanSectionBound.{0} C)
    (hHM : HalasiMaroti) (hGK : GuralnickKantor.{0}) (hRob : RobinsonBound)
    (M : MembershipOracle) (P16 : QuotientSolvableRadicalOracle) (O15 : QuotientSocleOracle)
    (O11 : QuotientChiefSeriesOracle) (O6 : QuotientCentralizerOracle)
    (OL : SimpleQuotientRepOracle) (FO : FactorOracle) :
    ∃ c, AsmBounds.BSBounded (balancedSplitOf hKP C hC hHM hGK hRob M P16 O15 O11 O6 OL FO) c := by
  obtain ⟨c, hc2, hc⟩ := linPoly_bsSHt.exists_bound
  exact ⟨c, bsBounded_balancedSplitOf_of_le hKP C hC hHM hGK hRob M P16 O15 O11 O6 OL FO hc2 hc⟩

/-- **The constant is uniform**: one `c` serves every choice of the cited hypotheses and oracles
(it depends on nothing but the shape of the height bound). -/
theorem exists_bsBounded_balancedSplitOf_uniform :
    ∃ c, ∀ (hKP : KovacsPraeger) (C : ℕ) (hC : JordanSectionBound.{0} C) (hHM : HalasiMaroti)
      (hGK : GuralnickKantor.{0}) (hRob : RobinsonBound) (M : MembershipOracle)
      (P16 : QuotientSolvableRadicalOracle) (O15 : QuotientSocleOracle)
      (O11 : QuotientChiefSeriesOracle) (O6 : QuotientCentralizerOracle)
      (OL : SimpleQuotientRepOracle) (FO : FactorOracle),
      AsmBounds.BSBounded (balancedSplitOf hKP C hC hHM hGK hRob M P16 O15 O11 O6 OL FO) c := by
  obtain ⟨c, hc2, hc⟩ := linPoly_bsSHt.exists_bound
  exact ⟨c, fun hKP C hC hHM hGK hRob M P16 O15 O11 O6 OL FO =>
    bsBounded_balancedSplitOf_of_le hKP C hC hHM hGK hRob M P16 O15 O11 O6 OL FO hc2 hc⟩

end SingleExponentialLIP.BSBounds
