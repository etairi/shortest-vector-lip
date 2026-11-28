import SingleExponentialLIP.Cost.BSBounds3
import SingleExponentialLIP.Final

/-!
# Lemma 16's heights, part 4: the guarded balanced split of the final theorem

The final theorem uses Lemma 16 of *Lattice Isomorphism in Single-Exponential Time via the Geometry
of Shortest Vectors* in guarded form (`Algorithm.guardedBS`, `Final.lean`): `run Q S` is
`BS.run Q S` when `bsGuard Q S` holds and `([], [], [])` otherwise. The hypotheses of
`AsmBounds.BSBounded` (positive definite `Q`, isometric generators, `w ≥ 2`) imply the guard
(`bsGuard_of_posDef`), so the bounds pass to the guarded form unchanged (`bsBounded_guardedBS_of`);
off the guard the output `([], [], [])` is trivially bounded but never reached by `BSBounded`.

## Main results

* `bsBounded_guardedBS_of`: `BSBounded BS c → BSBounded (guardedBS BS) c`.
* **`bsBounded_guardedBS`**: `∃ c, BSBounded (guardedBS (balancedSplitOf hKP C hC hHM hGK hRob M
  P16 O15 O11 O6 OL FO)) c` (Lemma 16's last sentence, with `bsBounded_balancedSplitOf`).
* **`CitedResults.bsBounded_BS`**: `∃ c, BSBounded h.BS c` for the balanced split of the final
  theorem, as needed by `AsmBounds.asmTimeLe_of_phases` (`Cost/AsmBounds7.lean`).
-/

namespace SingleExponentialLIP

open Algorithm

namespace BSBounds

/-- **The guard keeps the bounds**: under the hypotheses of `BSBounded` the guard holds, so the
guarded balanced split runs `BS`. -/
theorem bsBounded_guardedBS_of {BS : BalancedSplit} {c : ℕ} (hBS : AsmBounds.BSBounded BS c) :
    AsmBounds.BSBounded (guardedBS BS) c := by
  refine ⟨?_, ?_⟩
  · intro w Q S hQ hS hw
    rw [guardedBS_run_of_guard BS (bsGuard_of_posDef hQ hS hw)]
    exact hBS.gens_le Q S hQ hS hw
  · intro w Q S h hQ hS hw hQh
    rw [guardedBS_run_of_guard BS (bsGuard_of_posDef hQ hS hw)]
    exact hBS.ht_le Q S hQ hS hw hQh

/-- **Lemma 16's outputs are bounded, guarded form** (the last sentence of Lemma 16: "A basis of
`S` in the original lattice coordinates has height `w^{O(1)} (B* + 1)` for input Gram height `B*`";
and the generators of `H` are pruned): the guarded balanced split satisfies `BSBounded` for some
constant `c`. -/
theorem bsBounded_guardedBS (hKP : KovacsPraeger) (C : ℕ) (hC : JordanSectionBound.{0} C)
    (hHM : HalasiMaroti) (hGK : GuralnickKantor.{0}) (hRob : RobinsonBound)
    (M : MembershipOracle) (P16 : QuotientSolvableRadicalOracle) (O15 : QuotientSocleOracle)
    (O11 : QuotientChiefSeriesOracle) (O6 : QuotientCentralizerOracle)
    (OL : SimpleQuotientRepOracle) (FO : FactorOracle) :
    ∃ c, AsmBounds.BSBounded
      (guardedBS (balancedSplitOf hKP C hC hHM hGK hRob M P16 O15 O11 O6 OL FO)) c := by
  obtain ⟨c, hc⟩ := bsBounded_balancedSplitOf hKP C hC hHM hGK hRob M P16 O15 O11 O6 OL FO
  exact ⟨c, bsBounded_guardedBS_of hc⟩

end BSBounds

namespace CitedResults

/-- **The balanced split of the final theorem is bounded**: `h.BS` (`guardedBS (balancedSplitOf …)`
at the chosen Jordan constant) satisfies `BSBounded` for some constant `c`. -/
theorem bsBounded_BS (h : CitedResults) : ∃ c, AsmBounds.BSBounded h.BS c :=
  BSBounds.bsBounded_guardedBS h.kovacsPraeger h.jordanConst h.jordanConst_spec h.halasiMaroti
    h.guralnickKantor h.robinson h.MO h.P16 h.O15 h.O11 h.O6 h.OL h.FO

end CitedResults

end SingleExponentialLIP
