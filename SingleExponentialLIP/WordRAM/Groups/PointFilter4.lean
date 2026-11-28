import SingleExponentialLIP.WordRAM.Groups.PointFilter
import SingleExponentialLIP.Cost.AnswerHeights

/-!
# Corollary 1 on the word RAM, part 4: the guarded point filter is pruned

`guardedPF_pruned`: the guarded point filter `guardedPF PF` (part 1) is pruned
(`Algorithm.PointFilter.Pruned` of `Cost/AnswerHeights.lean`: outputs with isometric generators
of a positive definite Gram matrix have at most `⌊log₂ 3^{d²}⌋` generators) when `PF` is, since it
returns either `PF.run` or `none`; with `pruned_pointFilterOf`, the point filter used by the
word-RAM code is pruned (`pruned_guardedPF_pointFilterOf`).
-/

namespace SingleExponentialLIP

namespace Algorithm

/-- **The guarded point filter is pruned when the point filter is** (`PointFilter.Pruned`): it
returns either `PF.run` or `none`. -/
theorem guardedPF_pruned {PF : PointFilter} (h : PF.Pruned) : (guardedPF PF).Pruned := by
  intro n n' G G' C X Y r gs hrun hQ hiso
  by_cases hg : pfGuard G C
  · rw [guardedPF_run_of_guard PF hg] at hrun
    exact h G G' C X Y r gs hrun hQ hiso
  · rw [guardedPF_run_of_not_guard PF hg] at hrun
    exact absurd hrun (by simp)

/-- **The guarded point filter of Corollary 1 is pruned** (`guardedPF_pruned` and
`pruned_pointFilterOf`). -/
theorem pruned_guardedPF_pointFilterOf (hHM : HalasiMaroti) (hGK : GuralnickKantor.{0})
    (hRob : RobinsonBound) (CL : CanonLabelingOracle) (M : MembershipOracle)
    (P16 : QuotientSolvableRadicalOracle) (O15 : QuotientSocleOracle)
    (O11 : QuotientChiefSeriesOracle) (O6 : QuotientCentralizerOracle)
    (OL : SimpleQuotientRepOracle) :
    (guardedPF (pointFilterOf hHM hGK hRob CL M P16 O15 O11 O6 OL)).Pruned :=
  guardedPF_pruned (pruned_pointFilterOf hHM hGK hRob CL M P16 O15 O11 O6 OL)

end Algorithm

end SingleExponentialLIP
