import SingleExponentialLIP.WordRAM.CostMono2.Groups
import SingleExponentialLIP.WordRAM.Groups.RadicalRemoval
import SingleExponentialLIP.WordRAM.Groups.RadicalRemoval2
import SingleExponentialLIP.WordRAM.Groups.RadicalRemoval3
import SingleExponentialLIP.WordRAM.Groups.RadicalRemoval4
import SingleExponentialLIP.WordRAM.Groups.RadicalRemoval5
import SingleExponentialLIP.WordRAM.Groups.RemoveRadical
import SingleExponentialLIP.WordRAM.Groups.RemoveRadical2
import SingleExponentialLIP.WordRAM.Groups.PairStabilizer
import SingleExponentialLIP.WordRAM.Groups.PairStabilizer2
import SingleExponentialLIP.WordRAM.Groups.PairStabilizer3
import SingleExponentialLIP.WordRAM.Groups.Lemma10
import SingleExponentialLIP.WordRAM.Groups.Lemma10Exec
import SingleExponentialLIP.WordRAM.Groups.PointFilter
import SingleExponentialLIP.WordRAM.Groups.PointFilter2
import SingleExponentialLIP.WordRAM.Groups.PointFilter3
import SingleExponentialLIP.WordRAM.Groups.PointFilter4

/-!
# Monotonicity of the word-RAM cost functions, III: radical removal and Lemma 10

Continuation of `WordRAM/CostMono2/Groups.lean` (see `WordRAM/CostMono2.lean` for the overview):
`@[gcongr]` lemmas for the cost functions of `Groups/RadicalRemoval`, …, `RadicalRemoval5`,
`RemoveRadical`, `RemoveRadical2` (Lemma 9 and pieces of Lemma 10), `PairStabilizer`,
`PairStabilizer2`, `PairStabilizer3`, `Lemma10` (Lemma 10), `PointFilter`, `PointFilter2`,
`PointFilter3` (Corollary 1).

## Special cases

* `RadicalRemovalW.ResPermW.time D B = B ^ D (MatVecBW.time D + 11) + 4 D + 10` is not monotone in
  the dimension `D` at `B = 0` (`ResPermW.time_not_mono_dim`). `ResPermW.time_mono` varies the base
  `B` only; `ResPermW.time_mono'` varies both under the side condition `0 < B'`, which `gcongr`
  discharges at the uses (`B = 2` in `Mat3OfPermW`, `PermOf2W`, `B = 3` in `CombElemW`).
* `ChainRepsW.levelTime`/`levelAlloc`: the side goal `1 ≤ N + 1` of a power is closed by `omega`.
* `PairStabW.ActOrbitW` (the generic orbit search) is parametrized by an action code
  `Ca : ActCode R act` and an equivalence code `Ce : EqvCode R RC rel` whose instruction bounds
  `Ca.time`, `Ce.time` are abstract fields (nothing is assumed about them). Its costs are monotone
  in the arguments `N`, `cs`, `s` passed to these fields only for monotone fields, so the generic
  lemmas keep `N`, `cs`, `s` fixed (some existing lemmas of this shape are only tagged `@[gcongr]`).
  For the codes of the library, `conjPairsCode` and `pairSetEqvCode C`, the fields are monotone
  (`PairStabW.conjPairsCode_time_mono`, `PairStabW.pairSetEqvCode_time_mono`, `@[gcongr]` lemmas on
  the projections at these codes), and `ActOrbitW.F_mono_conjPairs` varies all arguments of every
  ActOrbitW cost `F` at these codes; through them `gcongr` goes through `PairTransversalW`,
  `PairStabGensW`, `GenPairW`, `Lemma10W` and the other uses.
* `PointFilterW.HitsW.iterMax` (the largest of the per-element costs of a list, `Heights.lmax`) is
  proved by induction on the list. `PointFilterW.tailCost`, `vtime`, `ttime` depend on the word size
  `w` only through the abstract bound `Lemma10Code.time` and have no other natural-number argument:
  no lemma.
-/

namespace SingleExponentialLIP.WordRAM

/-! ### `WordRAM/Groups/RadicalRemoval.lean` -/

/-- `RadicalRemovalW.PermOf2W.alloc` is monotone in `dim`. -/
@[gcongr] theorem RadicalRemovalW.PermOf2W.alloc_mono {dim dim' : ℕ} (hdim : dim ≤ dim') :
    RadicalRemovalW.PermOf2W.alloc dim ≤ RadicalRemovalW.PermOf2W.alloc dim' := by
  unfold RadicalRemovalW.PermOf2W.alloc; gcongr

/-- `RadicalRemovalW.MatVecBW.time` is monotone in `D`. -/
@[gcongr] theorem RadicalRemovalW.MatVecBW.time_mono {D D' : ℕ} (hD : D ≤ D') :
    RadicalRemovalW.MatVecBW.time D ≤ RadicalRemovalW.MatVecBW.time D' := by
  unfold RadicalRemovalW.MatVecBW.time; gcongr

/-- `RadicalRemovalW.ResPermW.time D B = B ^ D (MatVecBW.time D + 11) + 4 D + 10` is monotone in
the base `B` (for a fixed dimension `D`). -/
@[gcongr] theorem RadicalRemovalW.ResPermW.time_mono {D : ℕ} {B B' : ℕ} (hB : B ≤ B') :
    RadicalRemovalW.ResPermW.time D B ≤ RadicalRemovalW.ResPermW.time D B' := by
  unfold RadicalRemovalW.ResPermW.time
  gcongr

/-- `RadicalRemovalW.ResPermW.time` is monotone in both arguments when `0 < B'` (all uses have
`B = 2` or `B = 3`). It is not monotone in `D` without this side condition: at `B = 0` the factor
`0 ^ D` drops from `1` to `0`, and `ResPermW.time 0 0 = MatVecBW.time 0 + 21 > 14 =
ResPermW.time 1 0`. -/
@[gcongr] theorem RadicalRemovalW.ResPermW.time_mono' {D D' B B' : ℕ} (hD : D ≤ D') (hB : B ≤ B')
    (hB' : 0 < B') :
    RadicalRemovalW.ResPermW.time D B ≤ RadicalRemovalW.ResPermW.time D' B' := by
  unfold RadicalRemovalW.ResPermW.time
  have h1 : 1 ≤ B' := hB'
  gcongr

/-- `RadicalRemovalW.ResPermW.time` is not monotone in the dimension `D` without the side
condition `0 < B'` of `RadicalRemovalW.ResPermW.time_mono'`. -/
theorem RadicalRemovalW.ResPermW.time_not_mono_dim :
    RadicalRemovalW.ResPermW.time 1 0 < RadicalRemovalW.ResPermW.time 0 0 := by
  simp only [RadicalRemovalW.ResPermW.time, pow_zero, pow_one, zero_mul, one_mul]
  omega

/-- `RadicalRemovalW.PermOf2W.time` is monotone in `dim`. -/
@[gcongr] theorem RadicalRemovalW.PermOf2W.time_mono {dim dim' : ℕ} (hdim : dim ≤ dim') :
    RadicalRemovalW.PermOf2W.time dim ≤ RadicalRemovalW.PermOf2W.time dim' := by
  unfold RadicalRemovalW.PermOf2W.time; gcongr

/-- `RadicalRemovalW.Mat3OfPermW.time` is monotone in `D`. -/
@[gcongr] theorem RadicalRemovalW.Mat3OfPermW.time_mono {D D' : ℕ} (hD : D ≤ D') :
    RadicalRemovalW.Mat3OfPermW.time D ≤ RadicalRemovalW.Mat3OfPermW.time D' := by
  unfold RadicalRemovalW.Mat3OfPermW.time; gcongr

/-- `RadicalRemovalW.Mat3MulOneW.time` is monotone in `D`. -/
@[gcongr] theorem RadicalRemovalW.Mat3MulOneW.time_mono {D D' : ℕ} (hD : D ≤ D') :
    RadicalRemovalW.Mat3MulOneW.time D ≤ RadicalRemovalW.Mat3MulOneW.time D' := by
  unfold RadicalRemovalW.Mat3MulOneW.time; gcongr

/-- `RadicalRemovalW.IdFillW.time` is monotone in `n`. -/
@[gcongr] theorem RadicalRemovalW.IdFillW.time_mono {n n' : ℕ} (hn : n ≤ n') :
    RadicalRemovalW.IdFillW.time n ≤ RadicalRemovalW.IdFillW.time n' := by
  unfold RadicalRemovalW.IdFillW.time; gcongr

/-- `RadicalRemovalW.OffsetCopyW.time` is monotone in `n`. -/
@[gcongr] theorem RadicalRemovalW.OffsetCopyW.time_mono {n n' : ℕ} (hn : n ≤ n') :
    RadicalRemovalW.OffsetCopyW.time n ≤ RadicalRemovalW.OffsetCopyW.time n' := by
  unfold RadicalRemovalW.OffsetCopyW.time; gcongr

/-! ### `WordRAM/Groups/RadicalRemoval2.lean` -/

/-- `RadicalRemovalW.PermOf2ListW.alloc` is monotone in `m`, `d`. -/
@[gcongr] theorem RadicalRemovalW.PermOf2ListW.alloc_mono {m m' d d' : ℕ} (hm : m ≤ m')
    (hd : d ≤ d') :
    RadicalRemovalW.PermOf2ListW.alloc m d ≤ RadicalRemovalW.PermOf2ListW.alloc m' d' := by
  unfold RadicalRemovalW.PermOf2ListW.alloc; gcongr

/-- `RadicalRemovalW.Mat3ListW.alloc` is monotone in `m`, `D`. -/
@[gcongr] theorem RadicalRemovalW.Mat3ListW.alloc_mono {m m' D D' : ℕ} (hm : m ≤ m') (hD : D ≤ D') :
    RadicalRemovalW.Mat3ListW.alloc m D ≤ RadicalRemovalW.Mat3ListW.alloc m' D' := by
  unfold RadicalRemovalW.Mat3ListW.alloc; gcongr

/-- `RadicalRemovalW.CombElemW.deg` is monotone in `D`. -/
@[gcongr] theorem RadicalRemovalW.CombElemW.deg_mono {D D' : ℕ} (hD : D ≤ D') :
    RadicalRemovalW.CombElemW.deg D ≤ RadicalRemovalW.CombElemW.deg D' := by
  unfold RadicalRemovalW.CombElemW.deg; gcongr

/-- `RadicalRemovalW.CombElemW.alloc` is monotone in `D`. -/
@[gcongr] theorem RadicalRemovalW.CombElemW.alloc_mono {D D' : ℕ} (hD : D ≤ D') :
    RadicalRemovalW.CombElemW.alloc D ≤ RadicalRemovalW.CombElemW.alloc D' := by
  unfold RadicalRemovalW.CombElemW.alloc; gcongr

/-- `RadicalRemovalW.CombListW.alloc` is monotone in `m`, `D`. -/
@[gcongr] theorem RadicalRemovalW.CombListW.alloc_mono {m m' D D' : ℕ} (hm : m ≤ m') (hD : D ≤ D') :
    RadicalRemovalW.CombListW.alloc m D ≤ RadicalRemovalW.CombListW.alloc m' D' := by
  unfold RadicalRemovalW.CombListW.alloc; gcongr

/-- `RadicalRemovalW.PermOf2ListW.time` is monotone in `m`, `d`. -/
@[gcongr] theorem RadicalRemovalW.PermOf2ListW.time_mono {m m' d d' : ℕ} (hm : m ≤ m')
    (hd : d ≤ d') :
    RadicalRemovalW.PermOf2ListW.time m d ≤ RadicalRemovalW.PermOf2ListW.time m' d' := by
  unfold RadicalRemovalW.PermOf2ListW.time; gcongr

/-- `RadicalRemovalW.Mat3ListW.time` is monotone in `m`, `D`. -/
@[gcongr] theorem RadicalRemovalW.Mat3ListW.time_mono {m m' D D' : ℕ} (hm : m ≤ m') (hD : D ≤ D') :
    RadicalRemovalW.Mat3ListW.time m D ≤ RadicalRemovalW.Mat3ListW.time m' D' := by
  unfold RadicalRemovalW.Mat3ListW.time; gcongr

/-- `RadicalRemovalW.CombElemW.front1Time` is monotone in `D`. -/
@[gcongr] theorem RadicalRemovalW.CombElemW.front1Time_mono {D D' : ℕ} (hD : D ≤ D') :
    RadicalRemovalW.CombElemW.front1Time D ≤ RadicalRemovalW.CombElemW.front1Time D' := by
  unfold RadicalRemovalW.CombElemW.front1Time; gcongr

/-- `RadicalRemovalW.CombElemW.front2Time` is monotone in `D`. -/
@[gcongr] theorem RadicalRemovalW.CombElemW.front2Time_mono {D D' : ℕ} (hD : D ≤ D') :
    RadicalRemovalW.CombElemW.front2Time D ≤ RadicalRemovalW.CombElemW.front2Time D' := by
  unfold RadicalRemovalW.CombElemW.front2Time; gcongr

/-- `RadicalRemovalW.CombElemW.frontTime` is monotone in `D`. -/
@[gcongr] theorem RadicalRemovalW.CombElemW.frontTime_mono {D D' : ℕ} (hD : D ≤ D') :
    RadicalRemovalW.CombElemW.frontTime D ≤ RadicalRemovalW.CombElemW.frontTime D' := by
  unfold RadicalRemovalW.CombElemW.frontTime; gcongr

/-- `RadicalRemovalW.CombElemW.time` is monotone in `D`. -/
@[gcongr] theorem RadicalRemovalW.CombElemW.time_mono {D D' : ℕ} (hD : D ≤ D') :
    RadicalRemovalW.CombElemW.time D ≤ RadicalRemovalW.CombElemW.time D' := by
  unfold RadicalRemovalW.CombElemW.time; gcongr

/-- `RadicalRemovalW.CombListW.time` is monotone in `m`, `D`. -/
@[gcongr] theorem RadicalRemovalW.CombListW.time_mono {m m' D D' : ℕ} (hm : m ≤ m') (hD : D ≤ D') :
    RadicalRemovalW.CombListW.time m D ≤ RadicalRemovalW.CombListW.time m' D' := by
  unfold RadicalRemovalW.CombListW.time; gcongr

/-! ### `WordRAM/Groups/RadicalRemoval3.lean` -/

/-- `RadicalRemovalW.SearchW.count` is monotone in `D`. -/
@[gcongr] theorem RadicalRemovalW.SearchW.count_mono {D D' : ℕ} (hD : D ≤ D') :
    RadicalRemovalW.SearchW.count D ≤ RadicalRemovalW.SearchW.count D' := by
  unfold RadicalRemovalW.SearchW.count; gcongr

/-- `RadicalRemovalW.SearchW.deg` is monotone in `D`. -/
@[gcongr] theorem RadicalRemovalW.SearchW.deg_mono {D D' : ℕ} (hD : D ≤ D') :
    RadicalRemovalW.SearchW.deg D ≤ RadicalRemovalW.SearchW.deg D' := by
  unfold RadicalRemovalW.SearchW.deg; gcongr

/-- `RadicalRemovalW.StabTestW.stepAlloc` is monotone in `N`. -/
@[gcongr] theorem RadicalRemovalW.StabTestW.stepAlloc_mono {O : Algorithm.MembershipOracle}
    {C : MembershipCode O} {N N' : ℕ} (hN : N ≤ N') :
    RadicalRemovalW.StabTestW.stepAlloc C N ≤ RadicalRemovalW.StabTestW.stepAlloc C N' := by
  unfold RadicalRemovalW.StabTestW.stepAlloc; gcongr

/-- `RadicalRemovalW.StabTestW.alloc` is monotone in `N`, `s`, `np`. -/
@[gcongr] theorem RadicalRemovalW.StabTestW.alloc_mono {O : Algorithm.MembershipOracle}
    {C : MembershipCode O} {N N' s s' np np' : ℕ} (hN : N ≤ N') (hs : s ≤ s') (hnp : np ≤ np') :
    RadicalRemovalW.StabTestW.alloc C N s np ≤ RadicalRemovalW.StabTestW.alloc C N' s' np' := by
  unfold RadicalRemovalW.StabTestW.alloc; gcongr

/-- `RadicalRemovalW.SearchW.alloc` is monotone in `D`, `s`. -/
@[gcongr] theorem RadicalRemovalW.SearchW.alloc_mono {O : Algorithm.MembershipOracle}
    {C : MembershipCode O} {D D' s s' : ℕ} (hD : D ≤ D') (hs : s ≤ s') :
    RadicalRemovalW.SearchW.alloc C D s ≤ RadicalRemovalW.SearchW.alloc C D' s' := by
  unfold RadicalRemovalW.SearchW.alloc; gcongr

/-- `RadicalRemovalW.StabTestW.stepTime` is monotone in `N`. -/
@[gcongr] theorem RadicalRemovalW.StabTestW.stepTime_mono {O : Algorithm.MembershipOracle}
    {C : MembershipCode O} {N N' : ℕ} (hN : N ≤ N') :
    RadicalRemovalW.StabTestW.stepTime C N ≤ RadicalRemovalW.StabTestW.stepTime C N' := by
  unfold RadicalRemovalW.StabTestW.stepTime; gcongr

/-- `RadicalRemovalW.StabTestW.time` is monotone in `N`, `s`, `np`. -/
@[gcongr] theorem RadicalRemovalW.StabTestW.time_mono {O : Algorithm.MembershipOracle}
    {C : MembershipCode O} {N N' s s' np np' : ℕ} (hN : N ≤ N') (hs : s ≤ s') (hnp : np ≤ np') :
    RadicalRemovalW.StabTestW.time C N s np ≤ RadicalRemovalW.StabTestW.time C N' s' np' := by
  unfold RadicalRemovalW.StabTestW.time; gcongr

/-- `RadicalRemovalW.SearchW.bodyTime` is monotone in `D`, `s`. -/
@[gcongr] theorem RadicalRemovalW.SearchW.bodyTime_mono {O : Algorithm.MembershipOracle}
    {C : MembershipCode O} {D D' s s' : ℕ} (hD : D ≤ D') (hs : s ≤ s') :
    RadicalRemovalW.SearchW.bodyTime C D s ≤ RadicalRemovalW.SearchW.bodyTime C D' s' := by
  unfold RadicalRemovalW.SearchW.bodyTime; gcongr

/-- `RadicalRemovalW.SearchW.time` is monotone in `D`, `s`. -/
@[gcongr] theorem RadicalRemovalW.SearchW.time_mono {O : Algorithm.MembershipOracle}
    {C : MembershipCode O} {D D' s s' : ℕ} (hD : D ≤ D') (hs : s ≤ s') :
    RadicalRemovalW.SearchW.time C D s ≤ RadicalRemovalW.SearchW.time C D' s' := by
  unfold RadicalRemovalW.SearchW.time; gcongr

/-! ### `WordRAM/Groups/RadicalRemoval4.lean` -/

/-- `RadicalRemovalW.RadicalGensW.T16` is monotone in `D`, `s`. -/
@[gcongr] theorem RadicalRemovalW.RadicalGensW.T16_mono
    {P16 : Algorithm.QuotientSolvableRadicalOracle} {CP : QuotientSolvableRadicalCode P16}
    {D D' s s' : ℕ} (hD : D ≤ D') (hs : s ≤ s') :
    RadicalRemovalW.RadicalGensW.T16 CP D s ≤ RadicalRemovalW.RadicalGensW.T16 CP D' s' := by
  unfold RadicalRemovalW.RadicalGensW.T16; gcongr

/-- `RadicalRemovalW.RadicalGensW.Tm` is monotone in `D`, `s`. -/
@[gcongr] theorem RadicalRemovalW.RadicalGensW.Tm_mono {O : Algorithm.MembershipOracle}
    {CM : MembershipCode O} {D D' s s' : ℕ} (hD : D ≤ D') (hs : s ≤ s') :
    RadicalRemovalW.RadicalGensW.Tm CM D s ≤ RadicalRemovalW.RadicalGensW.Tm CM D' s' := by
  unfold RadicalRemovalW.RadicalGensW.Tm; gcongr

/-- `RadicalRemovalW.RadicalGensW.iterAlloc` is monotone in `D`, `s`. -/
@[gcongr] theorem RadicalRemovalW.RadicalGensW.iterAlloc_mono {O : Algorithm.MembershipOracle}
    {CM : MembershipCode O} {D D' s s' : ℕ} (hD : D ≤ D') (hs : s ≤ s') :
    RadicalRemovalW.RadicalGensW.iterAlloc CM D s ≤
      RadicalRemovalW.RadicalGensW.iterAlloc CM D' s' := by
  unfold RadicalRemovalW.RadicalGensW.iterAlloc; gcongr

/-- `RadicalRemovalW.RadicalGensW.alloc` is monotone in `D`, `s`. -/
@[gcongr] theorem RadicalRemovalW.RadicalGensW.alloc_mono {O : Algorithm.MembershipOracle}
    {P16 : Algorithm.QuotientSolvableRadicalOracle} {CP : QuotientSolvableRadicalCode P16}
    {CM : MembershipCode O} {D D' s s' : ℕ} (hD : D ≤ D') (hs : s ≤ s') :
    RadicalRemovalW.RadicalGensW.alloc CP CM D s ≤
      RadicalRemovalW.RadicalGensW.alloc CP CM D' s' := by
  unfold RadicalRemovalW.RadicalGensW.alloc; gcongr

/-- `RadicalRemovalW.RadicalGensW.iterTime` is monotone in `D`, `s`. -/
@[gcongr] theorem RadicalRemovalW.RadicalGensW.iterTime_mono {O : Algorithm.MembershipOracle}
    {CM : MembershipCode O} {D D' s s' : ℕ} (hD : D ≤ D') (hs : s ≤ s') :
    RadicalRemovalW.RadicalGensW.iterTime CM D s ≤
      RadicalRemovalW.RadicalGensW.iterTime CM D' s' := by
  unfold RadicalRemovalW.RadicalGensW.iterTime; gcongr

/-- `RadicalRemovalW.RadicalGensW.time` is monotone in `D`, `s`. -/
@[gcongr] theorem RadicalRemovalW.RadicalGensW.time_mono {O : Algorithm.MembershipOracle}
    {P16 : Algorithm.QuotientSolvableRadicalOracle} {CP : QuotientSolvableRadicalCode P16}
    {CM : MembershipCode O} {D D' s s' : ℕ} (hD : D ≤ D') (hs : s ≤ s') :
    RadicalRemovalW.RadicalGensW.time CP CM D s ≤
      RadicalRemovalW.RadicalGensW.time CP CM D' s' := by
  unfold RadicalRemovalW.RadicalGensW.time; gcongr

/-! ### `WordRAM/Groups/RadicalRemoval5.lean` -/

/-- `RadicalRemovalW.PStabInitW.alloc` is monotone in `N`, `s`. -/
@[gcongr] theorem RadicalRemovalW.PStabInitW.alloc_mono {O : Algorithm.MembershipOracle}
    {C : MembershipCode O} {N N' s s' : ℕ} (hN : N ≤ N') (hs : s ≤ s') :
    RadicalRemovalW.PStabInitW.alloc C N s ≤ RadicalRemovalW.PStabInitW.alloc C N' s' := by
  unfold RadicalRemovalW.PStabInitW.alloc; gcongr

/-- `RadicalRemovalW.PStabStepW.alloc` is monotone in `N`, `s`, `W`. -/
@[gcongr] theorem RadicalRemovalW.PStabStepW.alloc_mono' {O : Algorithm.MembershipOracle}
    {C : MembershipCode O} {N N' s s' W W' : ℕ} (hN : N ≤ N') (hs : s ≤ s') (hW : W ≤ W') :
    RadicalRemovalW.PStabStepW.alloc C N s W ≤ RadicalRemovalW.PStabStepW.alloc C N' s' W' := by
  unfold RadicalRemovalW.PStabStepW.alloc; gcongr

/-- `RadicalRemovalW.PStabW.wordBound` is monotone in `N`, `s`, `np`. -/
@[gcongr] theorem RadicalRemovalW.PStabW.wordBound_mono' {N N' s s' np np' : ℕ} (hN : N ≤ N')
    (hs : s ≤ s') (hnp : np ≤ np') :
    RadicalRemovalW.PStabW.wordBound N s np ≤ RadicalRemovalW.PStabW.wordBound N' s' np' := by
  unfold RadicalRemovalW.PStabW.wordBound; gcongr

/-- `RadicalRemovalW.PStabW.alloc` is monotone in `N`, `s`, `np`. -/
@[gcongr] theorem RadicalRemovalW.PStabW.alloc_mono' {O : Algorithm.MembershipOracle}
    {C : MembershipCode O} {N N' s s' np np' : ℕ} (hN : N ≤ N') (hs : s ≤ s') (hnp : np ≤ np') :
    RadicalRemovalW.PStabW.alloc C N s np ≤ RadicalRemovalW.PStabW.alloc C N' s' np' := by
  unfold RadicalRemovalW.PStabW.alloc; gcongr

/-- `RadicalRemovalW.GLInvW.alloc` is monotone in `d`, `b`. -/
@[gcongr] theorem RadicalRemovalW.GLInvW.alloc_mono {d d' b b' : ℕ} (hd : d ≤ d') (hb : b ≤ b') :
    RadicalRemovalW.GLInvW.alloc d b ≤ RadicalRemovalW.GLInvW.alloc d' b' := by
  unfold RadicalRemovalW.GLInvW.alloc; gcongr

/-- `RadicalRemovalW.GLPairsOfW.alloc` is monotone in `s`, `d`, `b`. -/
@[gcongr] theorem RadicalRemovalW.GLPairsOfW.alloc_mono {s s' d d' b b' : ℕ} (hs : s ≤ s')
    (hd : d ≤ d') (hb : b ≤ b') :
    RadicalRemovalW.GLPairsOfW.alloc s d b ≤ RadicalRemovalW.GLPairsOfW.alloc s' d' b' := by
  unfold RadicalRemovalW.GLPairsOfW.alloc; gcongr

/-- `RadicalRemovalW.ChainRepsW.frontAlloc` is monotone in `N`, `d`, `L`, `b`, `s`, `np`. -/
@[gcongr] theorem RadicalRemovalW.ChainRepsW.frontAlloc_mono {O : Algorithm.MembershipOracle}
    {C : MembershipCode O} {N N' d d' L L' b b' s s' np np' : ℕ} (hN : N ≤ N') (hd : d ≤ d')
    (hL : L ≤ L') (hb : b ≤ b') (hs : s ≤ s') (hnp : np ≤ np') :
    RadicalRemovalW.ChainRepsW.frontAlloc C N d L b s np ≤
      RadicalRemovalW.ChainRepsW.frontAlloc C N' d' L' b' s' np' := by
  unfold RadicalRemovalW.ChainRepsW.frontAlloc; gcongr

/-- `RadicalRemovalW.PStabInitW.time` is monotone in `N`, `s`. -/
@[gcongr] theorem RadicalRemovalW.PStabInitW.time_mono {O : Algorithm.MembershipOracle}
    {C : MembershipCode O} {N N' s s' : ℕ} (hN : N ≤ N') (hs : s ≤ s') :
    RadicalRemovalW.PStabInitW.time C N s ≤ RadicalRemovalW.PStabInitW.time C N' s' := by
  unfold RadicalRemovalW.PStabInitW.time; gcongr

/-- `RadicalRemovalW.PStabStepW.frontTime` is monotone in `N`, `s`. -/
@[gcongr] theorem RadicalRemovalW.PStabStepW.frontTime_mono {N N' s s' : ℕ} (hN : N ≤ N')
    (hs : s ≤ s') :
    RadicalRemovalW.PStabStepW.frontTime N s ≤ RadicalRemovalW.PStabStepW.frontTime N' s' := by
  unfold RadicalRemovalW.PStabStepW.frontTime; gcongr

/-- `RadicalRemovalW.PStabStepW.prepTime` is monotone in `W`. -/
@[gcongr] theorem RadicalRemovalW.PStabStepW.prepTime_mono {W W' : ℕ} (hW : W ≤ W') :
    RadicalRemovalW.PStabStepW.prepTime W ≤ RadicalRemovalW.PStabStepW.prepTime W' := by
  unfold RadicalRemovalW.PStabStepW.prepTime; gcongr

/-- `RadicalRemovalW.SubstW.time` is monotone in `n`. -/
@[gcongr] theorem RadicalRemovalW.SubstW.time_mono {n n' : ℕ} (hn : n ≤ n') :
    RadicalRemovalW.SubstW.time n ≤ RadicalRemovalW.SubstW.time n' := by
  unfold RadicalRemovalW.SubstW.time; gcongr

/-- `RadicalRemovalW.PStabStepW.appTime` is monotone in `N`. -/
@[gcongr] theorem RadicalRemovalW.PStabStepW.appTime_mono {N N' : ℕ} (hN : N ≤ N') :
    RadicalRemovalW.PStabStepW.appTime N ≤ RadicalRemovalW.PStabStepW.appTime N' := by
  unfold RadicalRemovalW.PStabStepW.appTime; gcongr

/-- `RadicalRemovalW.PStabStepW.time` is monotone in `N`, `s`, `W`. -/
@[gcongr] theorem RadicalRemovalW.PStabStepW.time_mono' {O : Algorithm.MembershipOracle}
    {C : MembershipCode O} {N N' s s' W W' : ℕ} (hN : N ≤ N') (hs : s ≤ s') (hW : W ≤ W') :
    RadicalRemovalW.PStabStepW.time C N s W ≤ RadicalRemovalW.PStabStepW.time C N' s' W' := by
  unfold RadicalRemovalW.PStabStepW.time; gcongr

/-- `RadicalRemovalW.PStabW.stepTime` is monotone in `N`, `s`, `np`. -/
@[gcongr] theorem RadicalRemovalW.PStabW.stepTime_mono {O : Algorithm.MembershipOracle}
    {C : MembershipCode O} {N N' s s' np np' : ℕ} (hN : N ≤ N') (hs : s ≤ s') (hnp : np ≤ np') :
    RadicalRemovalW.PStabW.stepTime C N s np ≤ RadicalRemovalW.PStabW.stepTime C N' s' np' := by
  unfold RadicalRemovalW.PStabW.stepTime; gcongr

/-- `RadicalRemovalW.PStabW.time` is monotone in `N`, `s`, `np`. -/
@[gcongr] theorem RadicalRemovalW.PStabW.time_mono' {O : Algorithm.MembershipOracle}
    {C : MembershipCode O} {N N' s s' np np' : ℕ} (hN : N ≤ N') (hs : s ≤ s') (hnp : np ≤ np') :
    RadicalRemovalW.PStabW.time C N s np ≤ RadicalRemovalW.PStabW.time C N' s' np' := by
  unfold RadicalRemovalW.PStabW.time; gcongr

/-- `RadicalRemovalW.GLInvW.time` is monotone in `d`, `b`. -/
@[gcongr] theorem RadicalRemovalW.GLInvW.time_mono {d d' b b' : ℕ} (hd : d ≤ d') (hb : b ≤ b') :
    RadicalRemovalW.GLInvW.time d b ≤ RadicalRemovalW.GLInvW.time d' b' := by
  unfold RadicalRemovalW.GLInvW.time; gcongr

/-- `RadicalRemovalW.GLPairsOfW.bodyTime` is monotone in `d`, `b`. -/
@[gcongr] theorem RadicalRemovalW.GLPairsOfW.bodyTime_mono {d d' b b' : ℕ} (hd : d ≤ d')
    (hb : b ≤ b') :
    RadicalRemovalW.GLPairsOfW.bodyTime d b ≤ RadicalRemovalW.GLPairsOfW.bodyTime d' b' := by
  unfold RadicalRemovalW.GLPairsOfW.bodyTime; gcongr

/-- `RadicalRemovalW.GLPairsOfW.time` is monotone in `s`, `d`, `b`. -/
@[gcongr] theorem RadicalRemovalW.GLPairsOfW.time_mono {s s' d d' b b' : ℕ} (hs : s ≤ s')
    (hd : d ≤ d') (hb : b ≤ b') :
    RadicalRemovalW.GLPairsOfW.time s d b ≤ RadicalRemovalW.GLPairsOfW.time s' d' b' := by
  unfold RadicalRemovalW.GLPairsOfW.time; gcongr

/-- `RadicalRemovalW.GatherW.time` is monotone in `n`. -/
@[gcongr] theorem RadicalRemovalW.GatherW.time_mono {n n' : ℕ} (hn : n ≤ n') :
    RadicalRemovalW.GatherW.time n ≤ RadicalRemovalW.GatherW.time n' := by
  unfold RadicalRemovalW.GatherW.time; gcongr

/-- `RadicalRemovalW.MulRowW.alloc` is monotone in `n`, `d`, `L`. -/
@[gcongr] theorem RadicalRemovalW.MulRowW.alloc_mono {n n' d d' L L' : ℕ} (hn : n ≤ n')
    (hd : d ≤ d') (hL : L ≤ L') :
    RadicalRemovalW.MulRowW.alloc n d L ≤ RadicalRemovalW.MulRowW.alloc n' d' L' := by
  unfold RadicalRemovalW.MulRowW.alloc; gcongr

/-- `RadicalRemovalW.TransLevelW.entryAlloc` is monotone in `N`, `d`, `L`, `n`. -/
@[gcongr] theorem RadicalRemovalW.TransLevelW.entryAlloc_mono {N N' d d' L L' n n' : ℕ}
    (hN : N ≤ N') (hd : d ≤ d') (hL : L ≤ L') (hn : n ≤ n') :
    RadicalRemovalW.TransLevelW.entryAlloc N d L n ≤
      RadicalRemovalW.TransLevelW.entryAlloc N' d' L' n' := by
  unfold RadicalRemovalW.TransLevelW.entryAlloc; gcongr

/-- `RadicalRemovalW.TransLevelW.alloc` is monotone in `N`, `d`, `L`, `n`. -/
@[gcongr] theorem RadicalRemovalW.TransLevelW.alloc_mono' {N N' d d' L L' n n' : ℕ} (hN : N ≤ N')
    (hd : d ≤ d') (hL : L ≤ L') (hn : n ≤ n') :
    RadicalRemovalW.TransLevelW.alloc N d L n ≤ RadicalRemovalW.TransLevelW.alloc N' d' L' n' := by
  unfold RadicalRemovalW.TransLevelW.alloc; gcongr

/-- `RadicalRemovalW.ChainRepsW.levelAlloc` is monotone in `N`, `d`, `L`, `s`, `np`. The side goal
`1 ≤ _ + 1` of a power is closed by `omega`. -/
@[gcongr] theorem RadicalRemovalW.ChainRepsW.levelAlloc_mono {O : Algorithm.MembershipOracle}
    {C : MembershipCode O} {N N' d d' L L' s s' np np' : ℕ} (hN : N ≤ N') (hd : d ≤ d')
    (hL : L ≤ L') (hs : s ≤ s') (hnp : np ≤ np') :
    RadicalRemovalW.ChainRepsW.levelAlloc C N d L s np ≤
      RadicalRemovalW.ChainRepsW.levelAlloc C N' d' L' s' np' := by
  unfold RadicalRemovalW.ChainRepsW.levelAlloc
  gcongr
  omega

/-- `RadicalRemovalW.ChainRepsW.alloc` is monotone in `N`, `d`, `L`, `b`, `s`, `np`. -/
@[gcongr] theorem RadicalRemovalW.ChainRepsW.alloc_mono {O : Algorithm.MembershipOracle}
    {C : MembershipCode O} {N N' d d' L L' b b' s s' np np' : ℕ} (hN : N ≤ N') (hd : d ≤ d')
    (hL : L ≤ L') (hb : b ≤ b') (hs : s ≤ s') (hnp : np ≤ np') :
    RadicalRemovalW.ChainRepsW.alloc C N d L b s np ≤
      RadicalRemovalW.ChainRepsW.alloc C N' d' L' b' s' np' := by
  unfold RadicalRemovalW.ChainRepsW.alloc; gcongr

/-- `RadicalRemovalW.MulRowW.bodyTime` is monotone in `d`, `L`. -/
@[gcongr] theorem RadicalRemovalW.MulRowW.bodyTime_mono {d d' L L' : ℕ} (hd : d ≤ d')
    (hL : L ≤ L') :
    RadicalRemovalW.MulRowW.bodyTime d L ≤ RadicalRemovalW.MulRowW.bodyTime d' L' := by
  unfold RadicalRemovalW.MulRowW.bodyTime; gcongr

/-- `RadicalRemovalW.MulRowW.time` is monotone in `n`, `d`, `L`. -/
@[gcongr] theorem RadicalRemovalW.MulRowW.time_mono {n n' d d' L L' : ℕ} (hn : n ≤ n') (hd : d ≤ d')
    (hL : L ≤ L') :
    RadicalRemovalW.MulRowW.time n d L ≤ RadicalRemovalW.MulRowW.time n' d' L' := by
  unfold RadicalRemovalW.MulRowW.time; gcongr

/-- `RadicalRemovalW.TransLevelW.entryTime` is monotone in `N`, `d`, `L`, `n`. -/
@[gcongr] theorem RadicalRemovalW.TransLevelW.entryTime_mono {N N' d d' L L' n n' : ℕ} (hN : N ≤ N')
    (hd : d ≤ d') (hL : L ≤ L') (hn : n ≤ n') :
    RadicalRemovalW.TransLevelW.entryTime N d L n ≤
      RadicalRemovalW.TransLevelW.entryTime N' d' L' n' := by
  unfold RadicalRemovalW.TransLevelW.entryTime; gcongr

/-- `RadicalRemovalW.TransLevelW.time` is monotone in `N`, `s`, `d`, `L`, `n`. -/
@[gcongr] theorem RadicalRemovalW.TransLevelW.time_mono' {N N' s s' d d' L L' n n' : ℕ}
    (hN : N ≤ N') (hs : s ≤ s') (hd : d ≤ d') (hL : L ≤ L') (hn : n ≤ n') :
    RadicalRemovalW.TransLevelW.time N s d L n ≤
      RadicalRemovalW.TransLevelW.time N' s' d' L' n' := by
  unfold RadicalRemovalW.TransLevelW.time; gcongr

/-- `RadicalRemovalW.ChainRepsW.levelTime` is monotone in `N`, `d`, `L`, `s`, `np`. The side goal `1
≤ _ + 1` of a power is closed by `omega`. -/
@[gcongr] theorem RadicalRemovalW.ChainRepsW.levelTime_mono {O : Algorithm.MembershipOracle}
    {C : MembershipCode O} {N N' d d' L L' s s' np np' : ℕ} (hN : N ≤ N') (hd : d ≤ d')
    (hL : L ≤ L') (hs : s ≤ s') (hnp : np ≤ np') :
    RadicalRemovalW.ChainRepsW.levelTime C N d L s np ≤
      RadicalRemovalW.ChainRepsW.levelTime C N' d' L' s' np' := by
  unfold RadicalRemovalW.ChainRepsW.levelTime
  gcongr
  omega

/-- `RadicalRemovalW.ChainRepsW.time` is monotone in `N`, `d`, `L`, `b`, `s`, `np`. -/
@[gcongr] theorem RadicalRemovalW.ChainRepsW.time_mono {O : Algorithm.MembershipOracle}
    {C : MembershipCode O} {N N' d d' L L' b b' s s' np np' : ℕ} (hN : N ≤ N') (hd : d ≤ d')
    (hL : L ≤ L') (hb : b ≤ b') (hs : s ≤ s') (hnp : np ≤ np') :
    RadicalRemovalW.ChainRepsW.time C N d L b s np ≤
      RadicalRemovalW.ChainRepsW.time C N' d' L' b' s' np' := by
  unfold RadicalRemovalW.ChainRepsW.time; gcongr

/-! ### `WordRAM/Groups/RemoveRadical.lean` -/

/-- `RemoveRadicalW.s1Alloc` is monotone in `d`, `s`. -/
@[gcongr] theorem RemoveRadicalW.s1Alloc_mono {d d' s s' : ℕ} (hd : d ≤ d') (hs : s ≤ s') :
    RemoveRadicalW.s1Alloc d s ≤ RemoveRadicalW.s1Alloc d' s' := by
  unfold RemoveRadicalW.s1Alloc; gcongr

/-- `RemoveRadicalW.s3aAlloc` is monotone in `d`, `r`. -/
@[gcongr] theorem RemoveRadicalW.s3aAlloc_mono {d d' r r' : ℕ} (hd : d ≤ d') (hr : r ≤ r') :
    RemoveRadicalW.s3aAlloc d r ≤ RemoveRadicalW.s3aAlloc d' r' := by
  unfold RemoveRadicalW.s3aAlloc; gcongr

/-- `RemoveRadicalW.rBound` is monotone in `d`, `s`. -/
@[gcongr] theorem RemoveRadicalW.rBound_mono {P16 : Algorithm.QuotientSolvableRadicalOracle}
    {CP : QuotientSolvableRadicalCode P16} {d d' s s' : ℕ} (hd : d ≤ d') (hs : s ≤ s') :
    RemoveRadicalW.rBound CP d s ≤ RemoveRadicalW.rBound CP d' s' := by
  unfold RemoveRadicalW.rBound; gcongr

/-- `RemoveRadicalW.s3bAlloc` is monotone in `d`, `s`, `r`. -/
@[gcongr] theorem RemoveRadicalW.s3bAlloc_mono {d d' s s' r r' : ℕ} (hd : d ≤ d') (hs : s ≤ s')
    (hr : r ≤ r') :
    RemoveRadicalW.s3bAlloc d s r ≤ RemoveRadicalW.s3bAlloc d' s' r' := by
  unfold RemoveRadicalW.s3bAlloc; gcongr

/-- `RemoveRadicalW.degC` is monotone in `d`. -/
@[gcongr] theorem RemoveRadicalW.degC_mono {d d' : ℕ} (hd : d ≤ d') :
    RemoveRadicalW.degC d ≤ RemoveRadicalW.degC d' := by
  unfold RemoveRadicalW.degC; gcongr

/-- `RemoveRadicalW.s5aAlloc` is monotone in `d`, `s`, `L`, `b`. -/
@[gcongr] theorem RemoveRadicalW.s5aAlloc_mono {O : Algorithm.MembershipOracle}
    {CM : MembershipCode O} {d d' s s' L L' b b' : ℕ} (hd : d ≤ d') (hs : s ≤ s') (hL : L ≤ L')
    (hb : b ≤ b') :
    RemoveRadicalW.s5aAlloc CM d s L b ≤ RemoveRadicalW.s5aAlloc CM d' s' L' b' := by
  unfold RemoveRadicalW.s5aAlloc; gcongr

/-- `RemoveRadicalW.s5bAlloc` is monotone in `nH`, `nT`. -/
@[gcongr] theorem RemoveRadicalW.s5bAlloc_mono {nH nH' nT nT' : ℕ} (hnH : nH ≤ nH')
    (hnT : nT ≤ nT') :
    RemoveRadicalW.s5bAlloc nH nT ≤ RemoveRadicalW.s5bAlloc nH' nT' := by
  unfold RemoveRadicalW.s5bAlloc; gcongr

/-- `RemoveRadicalW.alloc` is monotone in `d`, `s`, `L`, `b`. -/
@[gcongr] theorem RemoveRadicalW.alloc_mono {O : Algorithm.MembershipOracle}
    {P16 : Algorithm.QuotientSolvableRadicalOracle} {CP : QuotientSolvableRadicalCode P16}
    {CM : MembershipCode O} {d d' s s' L L' b b' : ℕ} (hd : d ≤ d') (hs : s ≤ s') (hL : L ≤ L')
    (hb : b ≤ b') :
    RemoveRadicalW.alloc CP CM d s L b ≤ RemoveRadicalW.alloc CP CM d' s' L' b' := by
  unfold RemoveRadicalW.alloc; gcongr

/-- `RemoveRadicalW.PairFstListW.alloc` is monotone in `n`. -/
@[gcongr] theorem RemoveRadicalW.PairFstListW.alloc_mono {n n' : ℕ} (hn : n ≤ n') :
    RemoveRadicalW.PairFstListW.alloc n ≤ RemoveRadicalW.PairFstListW.alloc n' := by
  unfold RemoveRadicalW.PairFstListW.alloc; gcongr

/-- `RemoveRadicalW.PowsW.time` is monotone in `d`. -/
@[gcongr] theorem RemoveRadicalW.PowsW.time_mono {d d' : ℕ} (hd : d ≤ d') :
    RemoveRadicalW.PowsW.time d ≤ RemoveRadicalW.PowsW.time d' := by
  unfold RemoveRadicalW.PowsW.time; gcongr

/-- `RemoveRadicalW.s1Time` is monotone in `d`, `s`, `L`. -/
@[gcongr] theorem RemoveRadicalW.s1Time_mono {d d' s s' L L' : ℕ} (hd : d ≤ d') (hs : s ≤ s')
    (hL : L ≤ L') :
    RemoveRadicalW.s1Time d s L ≤ RemoveRadicalW.s1Time d' s' L' := by
  unfold RemoveRadicalW.s1Time; gcongr

/-- `RemoveRadicalW.s3aTime` is monotone in `d`, `r`. -/
@[gcongr] theorem RemoveRadicalW.s3aTime_mono {d d' r r' : ℕ} (hd : d ≤ d') (hr : r ≤ r') :
    RemoveRadicalW.s3aTime d r ≤ RemoveRadicalW.s3aTime d' r' := by
  unfold RemoveRadicalW.s3aTime; gcongr

/-- `RemoveRadicalW.s3bTime` is monotone in `d`, `s`, `r`. -/
@[gcongr] theorem RemoveRadicalW.s3bTime_mono {d d' s s' r r' : ℕ} (hd : d ≤ d') (hs : s ≤ s')
    (hr : r ≤ r') :
    RemoveRadicalW.s3bTime d s r ≤ RemoveRadicalW.s3bTime d' s' r' := by
  unfold RemoveRadicalW.s3bTime; gcongr

/-- `RemoveRadicalW.s5aTime` is monotone in `d`, `s`, `L`, `b`. -/
@[gcongr] theorem RemoveRadicalW.s5aTime_mono {O : Algorithm.MembershipOracle}
    {CM : MembershipCode O} {d d' s s' L L' b b' : ℕ} (hd : d ≤ d') (hs : s ≤ s') (hL : L ≤ L')
    (hb : b ≤ b') :
    RemoveRadicalW.s5aTime CM d s L b ≤ RemoveRadicalW.s5aTime CM d' s' L' b' := by
  unfold RemoveRadicalW.s5aTime; gcongr

/-- `RemoveRadicalW.PairFstListW.time` is monotone in `n`. -/
@[gcongr] theorem RemoveRadicalW.PairFstListW.time_mono {n n' : ℕ} (hn : n ≤ n') :
    RemoveRadicalW.PairFstListW.time n ≤ RemoveRadicalW.PairFstListW.time n' := by
  unfold RemoveRadicalW.PairFstListW.time; gcongr

-- `RemoveRadicalW.s5bTime`: an existing lemma of the `gcongr` form.
attribute [gcongr] RemoveRadicalW.s5bTime_le

/-- `RemoveRadicalW.time` is monotone in `d`, `s`, `L`, `b`. -/
@[gcongr] theorem RemoveRadicalW.time_mono {O : Algorithm.MembershipOracle}
    {P16 : Algorithm.QuotientSolvableRadicalOracle} {CP : QuotientSolvableRadicalCode P16}
    {CM : MembershipCode O} {d d' s s' L L' b b' : ℕ} (hd : d ≤ d') (hs : s ≤ s') (hL : L ≤ L')
    (hb : b ≤ b') :
    RemoveRadicalW.time CP CM d s L b ≤ RemoveRadicalW.time CP CM d' s' L' b' := by
  unfold RemoveRadicalW.time; gcongr

/-! ### `WordRAM/Groups/RemoveRadical2.lean` -/

/-- `RemoveRadicalW.RhoW.allocA` is monotone in `d`, `k`, `L`. -/
@[gcongr] theorem RemoveRadicalW.RhoW.allocA_mono {OM : Algorithm.MembershipOracle}
    {OQ : Algorithm.SimpleQuotientRepOracle} {CM : MembershipCode OM}
    {CQ : SimpleQuotientRepCode OQ} {d d' k k' L L' : ℕ} (hd : d ≤ d') (hk : k ≤ k') (hL : L ≤ L') :
    RemoveRadicalW.RhoW.allocA CM CQ d k L ≤ RemoveRadicalW.RhoW.allocA CM CQ d' k' L' := by
  unfold RemoveRadicalW.RhoW.allocA; gcongr

/-- `RemoveRadicalW.RestrictPermW.alloc` is monotone in `N`, `m`. -/
@[gcongr] theorem RemoveRadicalW.RestrictPermW.alloc_mono {N N' m m' : ℕ} (hN : N ≤ N')
    (hm : m ≤ m') :
    RemoveRadicalW.RestrictPermW.alloc N m ≤ RemoveRadicalW.RestrictPermW.alloc N' m' := by
  unfold RemoveRadicalW.RestrictPermW.alloc; gcongr

/-- `RemoveRadicalW.RhoW.qBound` is monotone in `N`, `L`. -/
@[gcongr] theorem RemoveRadicalW.RhoW.qBound_mono {OQ : Algorithm.SimpleQuotientRepOracle}
    {CQ : SimpleQuotientRepCode OQ} {N N' L L' : ℕ} (hN : N ≤ N') (hL : L ≤ L') :
    RemoveRadicalW.RhoW.qBound CQ N L ≤ RemoveRadicalW.RhoW.qBound CQ N' L' := by
  unfold RemoveRadicalW.RhoW.qBound; gcongr

/-- `RemoveRadicalW.RhoW.allocB` is monotone in `d`, `k`, `L`. -/
@[gcongr] theorem RemoveRadicalW.RhoW.allocB_mono {OM : Algorithm.MembershipOracle}
    {OQ : Algorithm.SimpleQuotientRepOracle} {CM : MembershipCode OM}
    {CQ : SimpleQuotientRepCode OQ} {d d' k k' L L' : ℕ} (hd : d ≤ d') (hk : k ≤ k') (hL : L ≤ L') :
    RemoveRadicalW.RhoW.allocB CM CQ d k L ≤ RemoveRadicalW.RhoW.allocB CM CQ d' k' L' := by
  unfold RemoveRadicalW.RhoW.allocB; gcongr

/-- `RemoveRadicalW.RhoW.alloc` is monotone in `d`, `k`, `L`. -/
@[gcongr] theorem RemoveRadicalW.RhoW.alloc_mono {OM : Algorithm.MembershipOracle}
    {OQ : Algorithm.SimpleQuotientRepOracle} {CM : MembershipCode OM}
    {CQ : SimpleQuotientRepCode OQ} {d d' k k' L L' : ℕ} (hd : d ≤ d') (hk : k ≤ k') (hL : L ≤ L') :
    RemoveRadicalW.RhoW.alloc CM CQ d k L ≤ RemoveRadicalW.RhoW.alloc CM CQ d' k' L' := by
  unfold RemoveRadicalW.RhoW.alloc; gcongr

/-- `RemoveRadicalW.RhoW.timeA` is monotone in `d`, `k`, `Lg`, `L`. -/
@[gcongr] theorem RemoveRadicalW.RhoW.timeA_mono {OM : Algorithm.MembershipOracle}
    {OQ : Algorithm.SimpleQuotientRepOracle} {CM : MembershipCode OM}
    {CQ : SimpleQuotientRepCode OQ} {d d' k k' Lg Lg' L L' : ℕ} (hd : d ≤ d') (hk : k ≤ k')
    (hLg : Lg ≤ Lg') (hL : L ≤ L') :
    RemoveRadicalW.RhoW.timeA CM CQ d k Lg L ≤ RemoveRadicalW.RhoW.timeA CM CQ d' k' Lg' L' := by
  unfold RemoveRadicalW.RhoW.timeA; gcongr

/-- `RemoveRadicalW.RestrictPermW.time` is monotone in `N`, `m`. -/
@[gcongr] theorem RemoveRadicalW.RestrictPermW.time_mono {N N' m m' : ℕ} (hN : N ≤ N')
    (hm : m ≤ m') :
    RemoveRadicalW.RestrictPermW.time N m ≤ RemoveRadicalW.RestrictPermW.time N' m' := by
  unfold RemoveRadicalW.RestrictPermW.time; gcongr

/-- `RemoveRadicalW.RhoW.timeB` is monotone in `d`, `k`, `L`. -/
@[gcongr] theorem RemoveRadicalW.RhoW.timeB_mono {OM : Algorithm.MembershipOracle}
    {OQ : Algorithm.SimpleQuotientRepOracle} {CM : MembershipCode OM}
    {CQ : SimpleQuotientRepCode OQ} {d d' k k' L L' : ℕ} (hd : d ≤ d') (hk : k ≤ k') (hL : L ≤ L') :
    RemoveRadicalW.RhoW.timeB CM CQ d k L ≤ RemoveRadicalW.RhoW.timeB CM CQ d' k' L' := by
  unfold RemoveRadicalW.RhoW.timeB; gcongr

/-- `RemoveRadicalW.RhoW.time` is monotone in `d`, `k`, `Lg`, `L`. -/
@[gcongr] theorem RemoveRadicalW.RhoW.time_mono {OM : Algorithm.MembershipOracle}
    {OQ : Algorithm.SimpleQuotientRepOracle} {CM : MembershipCode OM}
    {CQ : SimpleQuotientRepCode OQ} {d d' k k' Lg Lg' L L' : ℕ} (hd : d ≤ d') (hk : k ≤ k')
    (hLg : Lg ≤ Lg') (hL : L ≤ L') :
    RemoveRadicalW.RhoW.time CM CQ d k Lg L ≤ RemoveRadicalW.RhoW.time CM CQ d' k' Lg' L' := by
  unfold RemoveRadicalW.RhoW.time; gcongr

/-- `RemoveRadicalW.ProdTransW.alloc` is monotone in `n₁`, `n₂`, `d`, `L`. -/
@[gcongr] theorem RemoveRadicalW.ProdTransW.alloc_mono {n₁ n₁' n₂ n₂' d d' L L' : ℕ}
    (hn₁ : n₁ ≤ n₁') (hn₂ : n₂ ≤ n₂') (hd : d ≤ d') (hL : L ≤ L') :
    RemoveRadicalW.ProdTransW.alloc n₁ n₂ d L ≤ RemoveRadicalW.ProdTransW.alloc n₁' n₂' d' L' := by
  unfold RemoveRadicalW.ProdTransW.alloc; gcongr

/-- `RemoveRadicalW.ProdTransW.entryTime` is monotone in `n`, `d`, `L`. -/
@[gcongr] theorem RemoveRadicalW.ProdTransW.entryTime_mono {n n' d d' L L' : ℕ} (hn : n ≤ n')
    (hd : d ≤ d') (hL : L ≤ L') :
    RemoveRadicalW.ProdTransW.entryTime n d L ≤ RemoveRadicalW.ProdTransW.entryTime n' d' L' := by
  unfold RemoveRadicalW.ProdTransW.entryTime; gcongr

/-- `RemoveRadicalW.ProdTransW.time` is monotone in `n₁`, `n₂`, `d`, `L`. -/
@[gcongr] theorem RemoveRadicalW.ProdTransW.time_mono {n₁ n₁' n₂ n₂' d d' L L' : ℕ} (hn₁ : n₁ ≤ n₁')
    (hn₂ : n₂ ≤ n₂') (hd : d ≤ d') (hL : L ≤ L') :
    RemoveRadicalW.ProdTransW.time n₁ n₂ d L ≤ RemoveRadicalW.ProdTransW.time n₁' n₂' d' L' := by
  unfold RemoveRadicalW.ProdTransW.time; gcongr

/-- `RemoveRadicalW.IbIdxW.alloc` is monotone in `N`, `k`, `L`. -/
@[gcongr] theorem RemoveRadicalW.IbIdxW.alloc_mono {OM : Algorithm.MembershipOracle}
    {OQ : Algorithm.SimpleQuotientRepOracle} {CM : MembershipCode OM}
    {CQ : SimpleQuotientRepCode OQ} {N N' k k' L L' : ℕ} (hN : N ≤ N') (hk : k ≤ k') (hL : L ≤ L') :
    RemoveRadicalW.IbIdxW.alloc CM CQ N k L ≤ RemoveRadicalW.IbIdxW.alloc CM CQ N' k' L' := by
  unfold RemoveRadicalW.IbIdxW.alloc; gcongr

/-- `RemoveRadicalW.IbIdxW.time` is monotone in `N`, `k`, `L`. -/
@[gcongr] theorem RemoveRadicalW.IbIdxW.time_mono {OM : Algorithm.MembershipOracle}
    {OQ : Algorithm.SimpleQuotientRepOracle} {CM : MembershipCode OM}
    {CQ : SimpleQuotientRepCode OQ} {N N' k k' L L' : ℕ} (hN : N ≤ N') (hk : k ≤ k') (hL : L ≤ L') :
    RemoveRadicalW.IbIdxW.time CM CQ N k L ≤ RemoveRadicalW.IbIdxW.time CM CQ N' k' L' := by
  unfold RemoveRadicalW.IbIdxW.time; gcongr

/-! ### `WordRAM/Groups/PairStabilizer.lean` -/

/-- `PairStabW.ConjPairsW.time` is monotone in `N`, `s`. -/
@[gcongr] theorem PairStabW.ConjPairsW.time_mono {N N' s s' : ℕ} (hN : N ≤ N') (hs : s ≤ s') :
    PairStabW.ConjPairsW.time N s ≤ PairStabW.ConjPairsW.time N' s' := by
  unfold PairStabW.ConjPairsW.time; gcongr

/-- The instruction bound of `conjPairsCode` (the field `ActCode.time`, which is
`ConjPairsW.time`) is monotone, so `gcongr` goes through `ActOrbitW` costs at this code. -/
@[gcongr] theorem PairStabW.conjPairsCode_time_mono {N N' s s' : ℕ} (hN : N ≤ N') (hs : s ≤ s') :
    PairStabW.conjPairsCode.time N s ≤ PairStabW.conjPairsCode.time N' s' := by
  show PairStabW.ConjPairsW.time N s ≤ PairStabW.ConjPairsW.time N' s'
  gcongr

/-- `PairStabW.PairSetEqvW.congrTime` is monotone in `N`, `cs`. -/
@[gcongr] theorem PairStabW.PairSetEqvW.congrTime_mono {O : Algorithm.MembershipOracle}
    {C : MembershipCode O} {N N' cs cs' : ℕ} (hN : N ≤ N') (hcs : cs ≤ cs') :
    PairStabW.PairSetEqvW.congrTime C N cs ≤ PairStabW.PairSetEqvW.congrTime C N' cs' := by
  unfold PairStabW.PairSetEqvW.congrTime; gcongr

/-- `PairStabW.PairSetEqvW.innerTime` is monotone in `N`, `cs`. -/
@[gcongr] theorem PairStabW.PairSetEqvW.innerTime_mono {O : Algorithm.MembershipOracle}
    {C : MembershipCode O} {N N' cs cs' : ℕ} (hN : N ≤ N') (hcs : cs ≤ cs') :
    PairStabW.PairSetEqvW.innerTime C N cs ≤ PairStabW.PairSetEqvW.innerTime C N' cs' := by
  unfold PairStabW.PairSetEqvW.innerTime; gcongr

/-- `PairStabW.PairSetEqvW.outerTime` is monotone in `N`, `cs`, `nb`. -/
@[gcongr] theorem PairStabW.PairSetEqvW.outerTime_mono' {O : Algorithm.MembershipOracle}
    {C : MembershipCode O} {N N' cs cs' nb nb' : ℕ} (hN : N ≤ N') (hcs : cs ≤ cs')
    (hnb : nb ≤ nb') :
    PairStabW.PairSetEqvW.outerTime C N cs nb ≤ PairStabW.PairSetEqvW.outerTime C N' cs' nb' := by
  unfold PairStabW.PairSetEqvW.outerTime; gcongr

/-- `PairStabW.PairSetEqvW.time` is monotone in `N`, `cs`, `s`. -/
@[gcongr] theorem PairStabW.PairSetEqvW.time_mono {O : Algorithm.MembershipOracle}
    {C : MembershipCode O} {N N' cs cs' s s' : ℕ} (hN : N ≤ N') (hcs : cs ≤ cs') (hs : s ≤ s') :
    PairStabW.PairSetEqvW.time C N cs s ≤ PairStabW.PairSetEqvW.time C N' cs' s' := by
  unfold PairStabW.PairSetEqvW.time; gcongr

/-- The instruction bound of `pairSetEqvCode C` (the field `EqvCode.time`, which is
`PairSetEqvW.time C`) is monotone, so `gcongr` goes through `ActOrbitW` costs at this code. -/
@[gcongr] theorem PairStabW.pairSetEqvCode_time_mono {O : Algorithm.MembershipOracle}
    {C : MembershipCode O} {N N' cs cs' s s' : ℕ} (hN : N ≤ N') (hcs : cs ≤ cs') (hs : s ≤ s') :
    (PairStabW.pairSetEqvCode C).time N cs s ≤ (PairStabW.pairSetEqvCode C).time N' cs' s' := by
  show PairStabW.PairSetEqvW.time C N cs s ≤ PairStabW.PairSetEqvW.time C N' cs' s'
  gcongr

/-- `PairStabW.RecSnocW.alloc` is monotone in `n`. -/
@[gcongr] theorem PairStabW.RecSnocW.alloc_mono {n n' : ℕ} (hn : n ≤ n') :
    PairStabW.RecSnocW.alloc n ≤ PairStabW.RecSnocW.alloc n' := by
  unfold PairStabW.RecSnocW.alloc; gcongr

/-- `PairStabW.ActOrbitW.newAlloc` is monotone in `N`, `lq`, `n`. -/
@[gcongr] theorem PairStabW.ActOrbitW.newAlloc_mono' {N N' lq lq' n n' : ℕ} (hN : N ≤ N')
    (hlq : lq ≤ lq') (hn : n ≤ n') :
    PairStabW.ActOrbitW.newAlloc N lq n ≤ PairStabW.ActOrbitW.newAlloc N' lq' n' := by
  unfold PairStabW.ActOrbitW.newAlloc; gcongr

/-- `PairStabW.ActOrbitW.entryAlloc` is monotone in `ℓ`. Fixed: `N`, `s`, which enter the abstract
bounds `Ca.time` of the codes; at the library's codes all arguments vary
(`entryAlloc_mono_conjPairs`). -/
@[gcongr] theorem PairStabW.ActOrbitW.entryAlloc_mono {X : ℕ → Type} {R : PairStabW.PtRep X}
    {act : {N : ℕ} → Equiv.Perm (Fin N) → X N → X N} {Ca : PairStabW.ActCode R @act} {N s ℓ ℓ' : ℕ}
    (hℓ : ℓ ≤ ℓ') :
    PairStabW.ActOrbitW.entryAlloc Ca N s ℓ ≤ PairStabW.ActOrbitW.entryAlloc Ca N s ℓ' := by
  unfold PairStabW.ActOrbitW.entryAlloc; gcongr

-- `PairStabW.ActOrbitW.alloc`: an existing lemma of the `gcongr` form.
attribute [gcongr] PairStabW.ActOrbitW.alloc_mono

-- `PairStabW.ActOrbitW.progAlloc`: an existing lemma of the `gcongr` form.
attribute [gcongr] PairStabW.ActOrbitW.progAlloc_mono

/-- `PairStabW.ActOrbitW.schEntryAlloc` is monotone in `N`, `P`. -/
@[gcongr] theorem PairStabW.ActOrbitW.schEntryAlloc_mono {N N' P P' : ℕ} (hN : N ≤ N')
    (hP : P ≤ P') :
    PairStabW.ActOrbitW.schEntryAlloc N P ≤ PairStabW.ActOrbitW.schEntryAlloc N' P' := by
  unfold PairStabW.ActOrbitW.schEntryAlloc; gcongr

/-- `PairStabW.ActOrbitW.schAlloc` is monotone in `n`, `P`. Fixed: `N`, `cs`, `s`, which enter the
abstract bounds `Ca.time`, `Ce.time` of the codes; at the library's codes all arguments vary
(`schAlloc_mono_conjPairs`). -/
@[gcongr] theorem PairStabW.ActOrbitW.schAlloc_mono {X : ℕ → Type} {R : PairStabW.PtRep X}
    {act : {N : ℕ} → Equiv.Perm (Fin N) → X N → X N} {Cx : ℕ → Type} {RC : PairStabW.PtRep Cx}
    {rel : {N : ℕ} → Cx N → X N → X N → Bool} {Ca : PairStabW.ActCode R @act}
    {Ce : PairStabW.EqvCode R RC @rel} {N cs s n n' P P' : ℕ} (hn : n ≤ n') (hP : P ≤ P') :
    PairStabW.ActOrbitW.schAlloc Ca Ce N cs s n P ≤
      PairStabW.ActOrbitW.schAlloc Ca Ce N cs s n' P' := by
  unfold PairStabW.ActOrbitW.schAlloc; gcongr

/-- `PairStabW.ActOrbitW.stabAlloc` is monotone in `ns`, `ℓ`. Fixed: `N`, `cs`, `s`, which enter the
abstract bounds `Ca.time`, `Ce.time` of the codes; at the library's codes all arguments vary
(`stabAlloc_mono_conjPairs`). -/
@[gcongr] theorem PairStabW.ActOrbitW.stabAlloc_mono {X : ℕ → Type} {R : PairStabW.PtRep X}
    {act : {N : ℕ} → Equiv.Perm (Fin N) → X N → X N} {Cx : ℕ → Type} {RC : PairStabW.PtRep Cx}
    {rel : {N : ℕ} → Cx N → X N → X N → Bool} {Ca : PairStabW.ActCode R @act}
    {Ce : PairStabW.EqvCode R RC @rel} {N cs s ns ns' ℓ ℓ' : ℕ} (hns : ns ≤ ns') (hℓ : ℓ ≤ ℓ') :
    PairStabW.ActOrbitW.stabAlloc Ca Ce N ns cs s ℓ ≤
      PairStabW.ActOrbitW.stabAlloc Ca Ce N ns' cs s ℓ' := by
  unfold PairStabW.ActOrbitW.stabAlloc; gcongr

/-- `PairStabW.ActOrbitW.entryAlloc` at the code `conjPairsCode` of the pair action is monotone in
`N`, `s`, `ℓ`. -/
@[gcongr] theorem PairStabW.ActOrbitW.entryAlloc_mono_conjPairs {N N' s s' ℓ ℓ' : ℕ} (hN : N ≤ N')
    (hs : s ≤ s') (hℓ : ℓ ≤ ℓ') :
    PairStabW.ActOrbitW.entryAlloc PairStabW.conjPairsCode N s ℓ ≤
      PairStabW.ActOrbitW.entryAlloc PairStabW.conjPairsCode N' s' ℓ' := by
  unfold PairStabW.ActOrbitW.entryAlloc; gcongr

/-- `PairStabW.ActOrbitW.alloc` at the codes `conjPairsCode`, `pairSetEqvCode C` of the pair action
is monotone in `N`, `cs`, `s`, `ℓ`. -/
@[gcongr] theorem PairStabW.ActOrbitW.alloc_mono_conjPairs {O : Algorithm.MembershipOracle}
    {C : MembershipCode O} {N N' cs cs' s s' ℓ ℓ' : ℕ} (hN : N ≤ N') (hcs : cs ≤ cs') (hs : s ≤ s')
    (hℓ : ℓ ≤ ℓ') :
    PairStabW.ActOrbitW.alloc PairStabW.conjPairsCode (PairStabW.pairSetEqvCode C) N cs s ℓ ≤
      PairStabW.ActOrbitW.alloc PairStabW.conjPairsCode (PairStabW.pairSetEqvCode C) N' cs' s'
        ℓ' := by
  unfold PairStabW.ActOrbitW.alloc; gcongr

/-- `PairStabW.ActOrbitW.schAlloc` at the codes `conjPairsCode`, `pairSetEqvCode C` of the pair
action is monotone in `N`, `cs`, `s`, `n`, `P`. -/
@[gcongr] theorem PairStabW.ActOrbitW.schAlloc_mono_conjPairs {O : Algorithm.MembershipOracle}
    {C : MembershipCode O} {N N' cs cs' s s' n n' P P' : ℕ} (hN : N ≤ N') (hcs : cs ≤ cs')
    (hs : s ≤ s') (hn : n ≤ n') (hP : P ≤ P') :
    PairStabW.ActOrbitW.schAlloc PairStabW.conjPairsCode (PairStabW.pairSetEqvCode C) N cs s n P ≤
      PairStabW.ActOrbitW.schAlloc PairStabW.conjPairsCode (PairStabW.pairSetEqvCode C) N' cs' s' n'
        P' := by
  unfold PairStabW.ActOrbitW.schAlloc; gcongr

/-- `PairStabW.ActOrbitW.stabAlloc` at the codes `conjPairsCode`, `pairSetEqvCode C` of the pair
action is monotone in `N`, `ns`, `cs`, `s`, `ℓ`. -/
@[gcongr] theorem PairStabW.ActOrbitW.stabAlloc_mono_conjPairs {O : Algorithm.MembershipOracle}
    {C : MembershipCode O} {N N' ns ns' cs cs' s s' ℓ ℓ' : ℕ} (hN : N ≤ N') (hns : ns ≤ ns')
    (hcs : cs ≤ cs') (hs : s ≤ s') (hℓ : ℓ ≤ ℓ') :
    PairStabW.ActOrbitW.stabAlloc PairStabW.conjPairsCode (PairStabW.pairSetEqvCode C) N ns cs s ℓ ≤
      PairStabW.ActOrbitW.stabAlloc PairStabW.conjPairsCode (PairStabW.pairSetEqvCode C) N' ns' cs'
        s' ℓ' := by
  unfold PairStabW.ActOrbitW.stabAlloc; gcongr

/-- `PairStabW.ActOrbitW.initTime` is monotone in `N`. -/
@[gcongr] theorem PairStabW.ActOrbitW.initTime_mono {N N' : ℕ} (hN : N ≤ N') :
    PairStabW.ActOrbitW.initTime N ≤ PairStabW.ActOrbitW.initTime N' := by
  unfold PairStabW.ActOrbitW.initTime; gcongr

/-- `PairStabW.RecSnocW.time` is monotone in `n`. -/
@[gcongr] theorem PairStabW.RecSnocW.time_mono {n n' : ℕ} (hn : n ≤ n') :
    PairStabW.RecSnocW.time n ≤ PairStabW.RecSnocW.time n' := by
  unfold PairStabW.RecSnocW.time; gcongr

/-- `PairStabW.ActOrbitW.newTime` is monotone in `N`, `lq`, `n`. -/
@[gcongr] theorem PairStabW.ActOrbitW.newTime_mono' {N N' lq lq' n n' : ℕ} (hN : N ≤ N')
    (hlq : lq ≤ lq') (hn : n ≤ n') :
    PairStabW.ActOrbitW.newTime N lq n ≤ PairStabW.ActOrbitW.newTime N' lq' n' := by
  unfold PairStabW.ActOrbitW.newTime; gcongr

-- `PairStabW.ActOrbitW.taskTime`: an existing lemma of the `gcongr` form.
attribute [gcongr] PairStabW.ActOrbitW.taskTime_mono

/-- `PairStabW.ActOrbitW.entryTime` is monotone in `ns`, `ℓ`. Fixed: `N`, `cs`, `s`, which enter the
abstract bounds `Ca.time`, `Ce.time` of the codes; at the library's codes all arguments vary
(`entryTime_mono_conjPairs`). -/
@[gcongr] theorem PairStabW.ActOrbitW.entryTime_mono' {X : ℕ → Type} {R : PairStabW.PtRep X}
    {act : {N : ℕ} → Equiv.Perm (Fin N) → X N → X N} {Cx : ℕ → Type} {RC : PairStabW.PtRep Cx}
    {rel : {N : ℕ} → Cx N → X N → X N → Bool} {Ca : PairStabW.ActCode R @act}
    {Ce : PairStabW.EqvCode R RC @rel} {N cs s ns ns' ℓ ℓ' : ℕ} (hns : ns ≤ ns') (hℓ : ℓ ≤ ℓ') :
    PairStabW.ActOrbitW.entryTime Ca Ce N ns cs s ℓ ≤
      PairStabW.ActOrbitW.entryTime Ca Ce N ns' cs s ℓ' := by
  unfold PairStabW.ActOrbitW.entryTime; gcongr

/-- `PairStabW.ActOrbitW.roundTime` is monotone in `ns`, `ℓ`. Fixed: `N`, `cs`, `s`, which enter the
abstract bounds `Ca.time`, `Ce.time` of the codes; at the library's codes all arguments vary
(`roundTime_mono_conjPairs`). -/
@[gcongr] theorem PairStabW.ActOrbitW.roundTime_mono' {X : ℕ → Type} {R : PairStabW.PtRep X}
    {act : {N : ℕ} → Equiv.Perm (Fin N) → X N → X N} {Cx : ℕ → Type} {RC : PairStabW.PtRep Cx}
    {rel : {N : ℕ} → Cx N → X N → X N → Bool} {Ca : PairStabW.ActCode R @act}
    {Ce : PairStabW.EqvCode R RC @rel} {N cs s ns ns' ℓ ℓ' : ℕ} (hns : ns ≤ ns') (hℓ : ℓ ≤ ℓ') :
    PairStabW.ActOrbitW.roundTime Ca Ce N ns cs s ℓ ≤
      PairStabW.ActOrbitW.roundTime Ca Ce N ns' cs s ℓ' := by
  unfold PairStabW.ActOrbitW.roundTime; gcongr

/-- `PairStabW.ActOrbitW.time` is monotone in `ns`, `ℓ`. Fixed: `N`, `cs`, `s`, which enter the
abstract bounds `Ca.time`, `Ce.time` of the codes; at the library's codes all arguments vary
(`time_mono_conjPairs`). -/
@[gcongr] theorem PairStabW.ActOrbitW.time_mono' {X : ℕ → Type} {R : PairStabW.PtRep X}
    {act : {N : ℕ} → Equiv.Perm (Fin N) → X N → X N} {Cx : ℕ → Type} {RC : PairStabW.PtRep Cx}
    {rel : {N : ℕ} → Cx N → X N → X N → Bool} {Ca : PairStabW.ActCode R @act}
    {Ce : PairStabW.EqvCode R RC @rel} {N cs s ns ns' ℓ ℓ' : ℕ} (hns : ns ≤ ns') (hℓ : ℓ ≤ ℓ') :
    PairStabW.ActOrbitW.time Ca Ce N ns cs s ℓ ≤ PairStabW.ActOrbitW.time Ca Ce N ns' cs s ℓ' := by
  unfold PairStabW.ActOrbitW.time; gcongr

-- `PairStabW.ActOrbitW.progTime`: an existing lemma of the `gcongr` form.
attribute [gcongr] PairStabW.ActOrbitW.progTime_mono

/-- `PairStabW.ActOrbitW.permTime` is monotone in `N`. -/
@[gcongr] theorem PairStabW.ActOrbitW.permTime_mono {N N' : ℕ} (hN : N ≤ N') :
    PairStabW.ActOrbitW.permTime N ≤ PairStabW.ActOrbitW.permTime N' := by
  unfold PairStabW.ActOrbitW.permTime; gcongr

/-- `PairStabW.ActOrbitW.schTaskTime` is monotone in `ℓ`, `P`. Fixed: `N`, `cs`, `s`, which enter
the abstract bounds `Ca.time`, `Ce.time` of the codes; at the library's codes all arguments vary
(`schTaskTime_mono_conjPairs`). -/
@[gcongr] theorem PairStabW.ActOrbitW.schTaskTime_mono {X : ℕ → Type} {R : PairStabW.PtRep X}
    {act : {N : ℕ} → Equiv.Perm (Fin N) → X N → X N} {Cx : ℕ → Type} {RC : PairStabW.PtRep Cx}
    {rel : {N : ℕ} → Cx N → X N → X N → Bool} {Ca : PairStabW.ActCode R @act}
    {Ce : PairStabW.EqvCode R RC @rel} {N cs s ℓ ℓ' P P' : ℕ} (hℓ : ℓ ≤ ℓ') (hP : P ≤ P') :
    PairStabW.ActOrbitW.schTaskTime Ca Ce N cs s ℓ P ≤
      PairStabW.ActOrbitW.schTaskTime Ca Ce N cs s ℓ' P' := by
  unfold PairStabW.ActOrbitW.schTaskTime; gcongr

/-- `PairStabW.ActOrbitW.schEntryTime` is monotone in `ns`, `ℓ`, `P`. Fixed: `N`, `cs`, `s`, which
enter the abstract bounds `Ca.time`, `Ce.time` of the codes; at the library's codes all arguments
vary (`schEntryTime_mono_conjPairs`). -/
@[gcongr] theorem PairStabW.ActOrbitW.schEntryTime_mono {X : ℕ → Type} {R : PairStabW.PtRep X}
    {act : {N : ℕ} → Equiv.Perm (Fin N) → X N → X N} {Cx : ℕ → Type} {RC : PairStabW.PtRep Cx}
    {rel : {N : ℕ} → Cx N → X N → X N → Bool} {Ca : PairStabW.ActCode R @act}
    {Ce : PairStabW.EqvCode R RC @rel} {N cs s ns ns' ℓ ℓ' P P' : ℕ} (hns : ns ≤ ns') (hℓ : ℓ ≤ ℓ')
    (hP : P ≤ P') :
    PairStabW.ActOrbitW.schEntryTime Ca Ce N ns cs s ℓ P ≤
      PairStabW.ActOrbitW.schEntryTime Ca Ce N ns' cs s ℓ' P' := by
  unfold PairStabW.ActOrbitW.schEntryTime; gcongr

/-- `PairStabW.ActOrbitW.schTime` is monotone in `ns`, `ℓ`, `P`. Fixed: `N`, `cs`, `s`, which enter
the abstract bounds `Ca.time`, `Ce.time` of the codes; at the library's codes all arguments vary
(`schTime_mono_conjPairs`). -/
@[gcongr] theorem PairStabW.ActOrbitW.schTime_mono {X : ℕ → Type} {R : PairStabW.PtRep X}
    {act : {N : ℕ} → Equiv.Perm (Fin N) → X N → X N} {Cx : ℕ → Type} {RC : PairStabW.PtRep Cx}
    {rel : {N : ℕ} → Cx N → X N → X N → Bool} {Ca : PairStabW.ActCode R @act}
    {Ce : PairStabW.EqvCode R RC @rel} {N cs s ns ns' ℓ ℓ' P P' : ℕ} (hns : ns ≤ ns') (hℓ : ℓ ≤ ℓ')
    (hP : P ≤ P') :
    PairStabW.ActOrbitW.schTime Ca Ce N ns cs s ℓ P ≤
      PairStabW.ActOrbitW.schTime Ca Ce N ns' cs s ℓ' P' := by
  unfold PairStabW.ActOrbitW.schTime; gcongr

/-- `PairStabW.ActOrbitW.stabTime` is monotone in `ns`, `ℓ`. Fixed: `N`, `cs`, `s`, which enter the
abstract bounds `Ca.time`, `Ce.time` of the codes; at the library's codes all arguments vary
(`stabTime_mono_conjPairs`). -/
@[gcongr] theorem PairStabW.ActOrbitW.stabTime_mono {X : ℕ → Type} {R : PairStabW.PtRep X}
    {act : {N : ℕ} → Equiv.Perm (Fin N) → X N → X N} {Cx : ℕ → Type} {RC : PairStabW.PtRep Cx}
    {rel : {N : ℕ} → Cx N → X N → X N → Bool} {Ca : PairStabW.ActCode R @act}
    {Ce : PairStabW.EqvCode R RC @rel} {N cs s ns ns' ℓ ℓ' : ℕ} (hns : ns ≤ ns') (hℓ : ℓ ≤ ℓ') :
    PairStabW.ActOrbitW.stabTime Ca Ce N ns cs s ℓ ≤
      PairStabW.ActOrbitW.stabTime Ca Ce N ns' cs s ℓ' := by
  unfold PairStabW.ActOrbitW.stabTime; gcongr

/-- `PairStabW.ActOrbitW.taskTime` at the codes `conjPairsCode`, `pairSetEqvCode C` of the pair
action is monotone in `N`, `cs`, `s`, `ℓ`. -/
@[gcongr] theorem PairStabW.ActOrbitW.taskTime_mono_conjPairs {O : Algorithm.MembershipOracle}
    {C : MembershipCode O} {N N' cs cs' s s' ℓ ℓ' : ℕ} (hN : N ≤ N') (hcs : cs ≤ cs') (hs : s ≤ s')
    (hℓ : ℓ ≤ ℓ') :
    PairStabW.ActOrbitW.taskTime PairStabW.conjPairsCode (PairStabW.pairSetEqvCode C) N cs s ℓ ≤
      PairStabW.ActOrbitW.taskTime PairStabW.conjPairsCode (PairStabW.pairSetEqvCode C) N' cs' s'
        ℓ' := by
  unfold PairStabW.ActOrbitW.taskTime; gcongr

/-- `PairStabW.ActOrbitW.entryTime` at the codes `conjPairsCode`, `pairSetEqvCode C` of the pair
action is monotone in `N`, `ns`, `cs`, `s`, `ℓ`. -/
@[gcongr] theorem PairStabW.ActOrbitW.entryTime_mono_conjPairs {O : Algorithm.MembershipOracle}
    {C : MembershipCode O} {N N' ns ns' cs cs' s s' ℓ ℓ' : ℕ} (hN : N ≤ N') (hns : ns ≤ ns')
    (hcs : cs ≤ cs') (hs : s ≤ s') (hℓ : ℓ ≤ ℓ') :
    PairStabW.ActOrbitW.entryTime PairStabW.conjPairsCode (PairStabW.pairSetEqvCode C) N ns cs s ℓ ≤
      PairStabW.ActOrbitW.entryTime PairStabW.conjPairsCode (PairStabW.pairSetEqvCode C) N' ns' cs'
        s' ℓ' := by
  unfold PairStabW.ActOrbitW.entryTime; gcongr

/-- `PairStabW.ActOrbitW.roundTime` at the codes `conjPairsCode`, `pairSetEqvCode C` of the pair
action is monotone in `N`, `ns`, `cs`, `s`, `ℓ`. -/
@[gcongr] theorem PairStabW.ActOrbitW.roundTime_mono_conjPairs {O : Algorithm.MembershipOracle}
    {C : MembershipCode O} {N N' ns ns' cs cs' s s' ℓ ℓ' : ℕ} (hN : N ≤ N') (hns : ns ≤ ns')
    (hcs : cs ≤ cs') (hs : s ≤ s') (hℓ : ℓ ≤ ℓ') :
    PairStabW.ActOrbitW.roundTime PairStabW.conjPairsCode (PairStabW.pairSetEqvCode C) N ns cs s ℓ ≤
      PairStabW.ActOrbitW.roundTime PairStabW.conjPairsCode (PairStabW.pairSetEqvCode C) N' ns' cs'
        s' ℓ' := by
  unfold PairStabW.ActOrbitW.roundTime; gcongr

/-- `PairStabW.ActOrbitW.time` at the codes `conjPairsCode`, `pairSetEqvCode C` of the pair action
is monotone in `N`, `ns`, `cs`, `s`, `ℓ`. -/
@[gcongr] theorem PairStabW.ActOrbitW.time_mono_conjPairs {O : Algorithm.MembershipOracle}
    {C : MembershipCode O} {N N' ns ns' cs cs' s s' ℓ ℓ' : ℕ} (hN : N ≤ N') (hns : ns ≤ ns')
    (hcs : cs ≤ cs') (hs : s ≤ s') (hℓ : ℓ ≤ ℓ') :
    PairStabW.ActOrbitW.time PairStabW.conjPairsCode (PairStabW.pairSetEqvCode C) N ns cs s ℓ ≤
      PairStabW.ActOrbitW.time PairStabW.conjPairsCode (PairStabW.pairSetEqvCode C) N' ns' cs' s'
        ℓ' := by
  unfold PairStabW.ActOrbitW.time; gcongr

/-- `PairStabW.ActOrbitW.schTaskTime` at the codes `conjPairsCode`, `pairSetEqvCode C` of the pair
action is monotone in `N`, `cs`, `s`, `ℓ`, `P`. -/
@[gcongr] theorem PairStabW.ActOrbitW.schTaskTime_mono_conjPairs {O : Algorithm.MembershipOracle}
    {C : MembershipCode O} {N N' cs cs' s s' ℓ ℓ' P P' : ℕ} (hN : N ≤ N') (hcs : cs ≤ cs')
    (hs : s ≤ s') (hℓ : ℓ ≤ ℓ') (hP : P ≤ P') :
    PairStabW.ActOrbitW.schTaskTime PairStabW.conjPairsCode (PairStabW.pairSetEqvCode C) N cs s ℓ
      P ≤
      PairStabW.ActOrbitW.schTaskTime PairStabW.conjPairsCode (PairStabW.pairSetEqvCode C) N' cs' s'
        ℓ' P' := by
  unfold PairStabW.ActOrbitW.schTaskTime; gcongr

/-- `PairStabW.ActOrbitW.schEntryTime` at the codes `conjPairsCode`, `pairSetEqvCode C` of the pair
action is monotone in `N`, `ns`, `cs`, `s`, `ℓ`, `P`. -/
@[gcongr] theorem PairStabW.ActOrbitW.schEntryTime_mono_conjPairs {O : Algorithm.MembershipOracle}
    {C : MembershipCode O} {N N' ns ns' cs cs' s s' ℓ ℓ' P P' : ℕ} (hN : N ≤ N') (hns : ns ≤ ns')
    (hcs : cs ≤ cs') (hs : s ≤ s') (hℓ : ℓ ≤ ℓ') (hP : P ≤ P') :
    PairStabW.ActOrbitW.schEntryTime PairStabW.conjPairsCode (PairStabW.pairSetEqvCode C) N ns cs s
      ℓ P ≤
      PairStabW.ActOrbitW.schEntryTime PairStabW.conjPairsCode (PairStabW.pairSetEqvCode C) N' ns'
        cs' s' ℓ' P' := by
  unfold PairStabW.ActOrbitW.schEntryTime; gcongr

/-- `PairStabW.ActOrbitW.schTime` at the codes `conjPairsCode`, `pairSetEqvCode C` of the pair
action is monotone in `N`, `ns`, `cs`, `s`, `ℓ`, `P`. -/
@[gcongr] theorem PairStabW.ActOrbitW.schTime_mono_conjPairs {O : Algorithm.MembershipOracle}
    {C : MembershipCode O} {N N' ns ns' cs cs' s s' ℓ ℓ' P P' : ℕ} (hN : N ≤ N') (hns : ns ≤ ns')
    (hcs : cs ≤ cs') (hs : s ≤ s') (hℓ : ℓ ≤ ℓ') (hP : P ≤ P') :
    PairStabW.ActOrbitW.schTime PairStabW.conjPairsCode (PairStabW.pairSetEqvCode C) N ns cs s ℓ P ≤
      PairStabW.ActOrbitW.schTime PairStabW.conjPairsCode (PairStabW.pairSetEqvCode C) N' ns' cs' s'
        ℓ' P' := by
  unfold PairStabW.ActOrbitW.schTime; gcongr

/-- `PairStabW.ActOrbitW.stabTime` at the codes `conjPairsCode`, `pairSetEqvCode C` of the pair
action is monotone in `N`, `ns`, `cs`, `s`, `ℓ`. -/
@[gcongr] theorem PairStabW.ActOrbitW.stabTime_mono_conjPairs {O : Algorithm.MembershipOracle}
    {C : MembershipCode O} {N N' ns ns' cs cs' s s' ℓ ℓ' : ℕ} (hN : N ≤ N') (hns : ns ≤ ns')
    (hcs : cs ≤ cs') (hs : s ≤ s') (hℓ : ℓ ≤ ℓ') :
    PairStabW.ActOrbitW.stabTime PairStabW.conjPairsCode (PairStabW.pairSetEqvCode C) N ns cs s ℓ ≤
      PairStabW.ActOrbitW.stabTime PairStabW.conjPairsCode (PairStabW.pairSetEqvCode C) N' ns' cs'
        s' ℓ' := by
  unfold PairStabW.ActOrbitW.stabTime; gcongr

/-- `PairStabW.ActOrbitW.convTime` is monotone in `n`. -/
@[gcongr] theorem PairStabW.ActOrbitW.convTime_mono {n n' : ℕ} (hn : n ≤ n') :
    PairStabW.ActOrbitW.convTime n ≤ PairStabW.ActOrbitW.convTime n' := by
  unfold PairStabW.ActOrbitW.convTime; gcongr

-- `PairStabW.ActOrbitW.transAlloc`: an existing lemma of the `gcongr` form.
attribute [gcongr] PairStabW.ActOrbitW.transAlloc_mono

/-- `PairStabW.ActOrbitW.transAlloc` at the codes `conjPairsCode`, `pairSetEqvCode C` of the pair
action is monotone in `N`, `cs`, `s`, `ℓ`. -/
@[gcongr] theorem PairStabW.ActOrbitW.transAlloc_mono_conjPairs {O : Algorithm.MembershipOracle}
    {C : MembershipCode O} {N N' cs cs' s s' ℓ ℓ' : ℕ} (hN : N ≤ N') (hcs : cs ≤ cs') (hs : s ≤ s')
    (hℓ : ℓ ≤ ℓ') :
    PairStabW.ActOrbitW.transAlloc PairStabW.conjPairsCode (PairStabW.pairSetEqvCode C) N cs s ℓ ≤
      PairStabW.ActOrbitW.transAlloc PairStabW.conjPairsCode (PairStabW.pairSetEqvCode C) N' cs' s'
        ℓ' := by
  unfold PairStabW.ActOrbitW.transAlloc; gcongr

/-- `PairStabW.ActOrbitW.transTime` is monotone in `ns`, `ℓ`. Fixed: `N`, `cs`, `s`, which enter the
abstract bounds `Ca.time`, `Ce.time` of the codes; at the library's codes all arguments vary
(`transTime_mono_conjPairs`). -/
@[gcongr] theorem PairStabW.ActOrbitW.transTime_mono' {X : ℕ → Type} {R : PairStabW.PtRep X}
    {act : {N : ℕ} → Equiv.Perm (Fin N) → X N → X N} {Cx : ℕ → Type} {RC : PairStabW.PtRep Cx}
    {rel : {N : ℕ} → Cx N → X N → X N → Bool} {Ca : PairStabW.ActCode R @act}
    {Ce : PairStabW.EqvCode R RC @rel} {N cs s ns ns' ℓ ℓ' : ℕ} (hns : ns ≤ ns') (hℓ : ℓ ≤ ℓ') :
    PairStabW.ActOrbitW.transTime Ca Ce N ns cs s ℓ ≤
      PairStabW.ActOrbitW.transTime Ca Ce N ns' cs s ℓ' := by
  unfold PairStabW.ActOrbitW.transTime; gcongr

/-- `PairStabW.ActOrbitW.transTime` at the codes `conjPairsCode`, `pairSetEqvCode C` of the pair
action is monotone in `N`, `ns`, `cs`, `s`, `ℓ`. -/
@[gcongr] theorem PairStabW.ActOrbitW.transTime_mono_conjPairs {O : Algorithm.MembershipOracle}
    {C : MembershipCode O} {N N' ns ns' cs cs' s s' ℓ ℓ' : ℕ} (hN : N ≤ N') (hns : ns ≤ ns')
    (hcs : cs ≤ cs') (hs : s ≤ s') (hℓ : ℓ ≤ ℓ') :
    PairStabW.ActOrbitW.transTime PairStabW.conjPairsCode (PairStabW.pairSetEqvCode C) N ns cs s ℓ ≤
      PairStabW.ActOrbitW.transTime PairStabW.conjPairsCode (PairStabW.pairSetEqvCode C) N' ns' cs'
        s' ℓ' := by
  unfold PairStabW.ActOrbitW.transTime; gcongr

/-- `PairStabW.ConjPairsW.bodyTime` is monotone in `N`. -/
@[gcongr] theorem PairStabW.ConjPairsW.bodyTime_mono {N N' : ℕ} (hN : N ≤ N') :
    PairStabW.ConjPairsW.bodyTime N ≤ PairStabW.ConjPairsW.bodyTime N' := by
  unfold PairStabW.ConjPairsW.bodyTime; gcongr

/-- `PairStabW.PairTransversalW.alloc` is monotone in `N`, `nr`, `s`, `ℓ`. -/
@[gcongr] theorem PairStabW.PairTransversalW.alloc_mono {O : Algorithm.MembershipOracle}
    {C : MembershipCode O} {N N' nr nr' s s' ℓ ℓ' : ℕ} (hN : N ≤ N') (hnr : nr ≤ nr') (hs : s ≤ s')
    (hℓ : ℓ ≤ ℓ') :
    PairStabW.PairTransversalW.alloc C N nr s ℓ ≤
      PairStabW.PairTransversalW.alloc C N' nr' s' ℓ' := by
  unfold PairStabW.PairTransversalW.alloc; gcongr

/-- `PairStabW.PairTransversalW.time` is monotone in `N`, `nh`, `nr`, `s`, `ℓ`. -/
@[gcongr] theorem PairStabW.PairTransversalW.time_mono {O : Algorithm.MembershipOracle}
    {C : MembershipCode O} {N N' nh nh' nr nr' s s' ℓ ℓ' : ℕ} (hN : N ≤ N') (hnh : nh ≤ nh')
    (hnr : nr ≤ nr') (hs : s ≤ s') (hℓ : ℓ ≤ ℓ') :
    PairStabW.PairTransversalW.time C N nh nr s ℓ ≤
      PairStabW.PairTransversalW.time C N' nh' nr' s' ℓ' := by
  unfold PairStabW.PairTransversalW.time; gcongr

/-! ### `WordRAM/Groups/PairStabilizer2.lean` -/

/-- `PairStabW.ValsW.frontAlloc` is monotone in `m`, `s`, `n`, `np`. -/
@[gcongr] theorem PairStabW.ValsW.frontAlloc_mono {O : Algorithm.MembershipOracle}
    {C : MembershipCode O} {m m' s s' n n' np np' : ℕ} (hm : m ≤ m') (hs : s ≤ s') (hn : n ≤ n')
    (hnp : np ≤ np') :
    PairStabW.ValsW.frontAlloc C m s n np ≤ PairStabW.ValsW.frontAlloc C m' s' n' np' := by
  unfold PairStabW.ValsW.frontAlloc; gcongr

/-- `PairStabW.PermRowW.alloc` is monotone in `k`, `n`. -/
@[gcongr] theorem PairStabW.PermRowW.alloc_mono {k k' n n' : ℕ} (hk : k ≤ k') (hn : n ≤ n') :
    PairStabW.PermRowW.alloc k n ≤ PairStabW.PermRowW.alloc k' n' := by
  unfold PairStabW.PermRowW.alloc; gcongr

/-- `PairStabW.PermLevelW.entryAlloc` is monotone in `m`, `n`, `k`. -/
@[gcongr] theorem PairStabW.PermLevelW.entryAlloc_mono {m m' n n' k k' : ℕ} (hm : m ≤ m')
    (hn : n ≤ n') (hk : k ≤ k') :
    PairStabW.PermLevelW.entryAlloc m n k ≤ PairStabW.PermLevelW.entryAlloc m' n' k' := by
  unfold PairStabW.PermLevelW.entryAlloc; gcongr

/-- `PairStabW.PermLevelW.alloc` is monotone in `m`, `n`, `k`. -/
@[gcongr] theorem PairStabW.PermLevelW.alloc_mono {m m' n n' k k' : ℕ} (hm : m ≤ m') (hn : n ≤ n')
    (hk : k ≤ k') :
    PairStabW.PermLevelW.alloc m n k ≤ PairStabW.PermLevelW.alloc m' n' k' := by
  unfold PairStabW.PermLevelW.alloc; gcongr

/-- `PairStabW.ValsW.levelAlloc` is monotone in `m`, `s`, `n`, `M`, `np`. -/
@[gcongr] theorem PairStabW.ValsW.levelAlloc_mono {O : Algorithm.MembershipOracle}
    {C : MembershipCode O} {m m' s s' n n' M M' np np' : ℕ} (hm : m ≤ m') (hs : s ≤ s')
    (hn : n ≤ n') (hM : M ≤ M') (hnp : np ≤ np') :
    PairStabW.ValsW.levelAlloc C m s n M np ≤ PairStabW.ValsW.levelAlloc C m' s' n' M' np' := by
  unfold PairStabW.ValsW.levelAlloc; gcongr

/-- `PairStabW.ValsW.alloc` is monotone in `m`, `s`, `n`, `M`, `np`. -/
@[gcongr] theorem PairStabW.ValsW.alloc_mono {O : Algorithm.MembershipOracle} {C : MembershipCode O}
    {m m' s s' n n' M M' np np' : ℕ} (hm : m ≤ m') (hs : s ≤ s') (hn : n ≤ n') (hM : M ≤ M')
    (hnp : np ≤ np') :
    PairStabW.ValsW.alloc C m s n M np ≤ PairStabW.ValsW.alloc C m' s' n' M' np' := by
  unfold PairStabW.ValsW.alloc; gcongr

/-- `PairStabW.ValsW.frontTime` is monotone in `m`, `s`, `n`, `np`. -/
@[gcongr] theorem PairStabW.ValsW.frontTime_mono {O : Algorithm.MembershipOracle}
    {C : MembershipCode O} {m m' s s' n n' np np' : ℕ} (hm : m ≤ m') (hs : s ≤ s') (hn : n ≤ n')
    (hnp : np ≤ np') :
    PairStabW.ValsW.frontTime C m s n np ≤ PairStabW.ValsW.frontTime C m' s' n' np' := by
  unfold PairStabW.ValsW.frontTime; gcongr

/-- `PairStabW.PermRowW.bodyTime` is monotone in `n`. -/
@[gcongr] theorem PairStabW.PermRowW.bodyTime_mono {n n' : ℕ} (hn : n ≤ n') :
    PairStabW.PermRowW.bodyTime n ≤ PairStabW.PermRowW.bodyTime n' := by
  unfold PairStabW.PermRowW.bodyTime; gcongr

/-- `PairStabW.PermRowW.time` is monotone in `k`, `n`. -/
@[gcongr] theorem PairStabW.PermRowW.time_mono {k k' n n' : ℕ} (hk : k ≤ k') (hn : n ≤ n') :
    PairStabW.PermRowW.time k n ≤ PairStabW.PermRowW.time k' n' := by
  unfold PairStabW.PermRowW.time; gcongr

/-- `PairStabW.PermLevelW.entryTime` is monotone in `m`, `n`, `k`. -/
@[gcongr] theorem PairStabW.PermLevelW.entryTime_mono {m m' n n' k k' : ℕ} (hm : m ≤ m')
    (hn : n ≤ n') (hk : k ≤ k') :
    PairStabW.PermLevelW.entryTime m n k ≤ PairStabW.PermLevelW.entryTime m' n' k' := by
  unfold PairStabW.PermLevelW.entryTime; gcongr

/-- `PairStabW.PermLevelW.time` is monotone in `m`, `s`, `n`, `k`. -/
@[gcongr] theorem PairStabW.PermLevelW.time_mono {m m' s s' n n' k k' : ℕ} (hm : m ≤ m')
    (hs : s ≤ s') (hn : n ≤ n') (hk : k ≤ k') :
    PairStabW.PermLevelW.time m s n k ≤ PairStabW.PermLevelW.time m' s' n' k' := by
  unfold PairStabW.PermLevelW.time; gcongr

/-- `PairStabW.ValsW.levelTime` is monotone in `m`, `s`, `n`, `M`, `np`. -/
@[gcongr] theorem PairStabW.ValsW.levelTime_mono {O : Algorithm.MembershipOracle}
    {C : MembershipCode O} {m m' s s' n n' M M' np np' : ℕ} (hm : m ≤ m') (hs : s ≤ s')
    (hn : n ≤ n') (hM : M ≤ M') (hnp : np ≤ np') :
    PairStabW.ValsW.levelTime C m s n M np ≤ PairStabW.ValsW.levelTime C m' s' n' M' np' := by
  unfold PairStabW.ValsW.levelTime; gcongr

/-- `PairStabW.ValsW.time` is monotone in `m`, `s`, `n`, `M`, `np`. -/
@[gcongr] theorem PairStabW.ValsW.time_mono {O : Algorithm.MembershipOracle} {C : MembershipCode O}
    {m m' s s' n n' M M' np np' : ℕ} (hm : m ≤ m') (hs : s ≤ s') (hn : n ≤ n') (hM : M ≤ M')
    (hnp : np ≤ np') :
    PairStabW.ValsW.time C m s n M np ≤ PairStabW.ValsW.time C m' s' n' M' np' := by
  unfold PairStabW.ValsW.time; gcongr

/-- `PairStabW.PairStabGensW.alloc` is monotone in `N`, `nh`, `nr`, `s`, `ℓ`. -/
@[gcongr] theorem PairStabW.PairStabGensW.alloc_mono' {O : Algorithm.MembershipOracle}
    {C : MembershipCode O} {N N' nh nh' nr nr' s s' ℓ ℓ' : ℕ} (hN : N ≤ N') (hnh : nh ≤ nh')
    (hnr : nr ≤ nr') (hs : s ≤ s') (hℓ : ℓ ≤ ℓ') :
    PairStabW.PairStabGensW.alloc C N nh nr s ℓ ≤
      PairStabW.PairStabGensW.alloc C N' nh' nr' s' ℓ' := by
  unfold PairStabW.PairStabGensW.alloc; gcongr

/-- `PairStabW.PairStabGensW.time` is monotone in `N`, `nh`, `nr`, `s`, `ℓ`. -/
@[gcongr] theorem PairStabW.PairStabGensW.time_mono' {O : Algorithm.MembershipOracle}
    {C : MembershipCode O} {N N' nh nh' nr nr' s s' ℓ ℓ' : ℕ} (hN : N ≤ N') (hnh : nh ≤ nh')
    (hnr : nr ≤ nr') (hs : s ≤ s') (hℓ : ℓ ≤ ℓ') :
    PairStabW.PairStabGensW.time C N nh nr s ℓ ≤
      PairStabW.PairStabGensW.time C N' nh' nr' s' ℓ' := by
  unfold PairStabW.PairStabGensW.time; gcongr

/-! ### `WordRAM/Groups/PairStabilizer3.lean` -/

/-- `PairStabW.GenPairW.qBound` is monotone in `N`, `sT`, `sR`. -/
@[gcongr] theorem PairStabW.GenPairW.qBound_mono {OL : Algorithm.SimpleQuotientRepOracle}
    {CQ : SimpleQuotientRepCode OL} {N N' sT sT' sR sR' : ℕ} (hN : N ≤ N') (hsT : sT ≤ sT')
    (hsR : sR ≤ sR') :
    PairStabW.GenPairW.qBound CQ N sT sR ≤ PairStabW.GenPairW.qBound CQ N' sT' sR' := by
  unfold PairStabW.GenPairW.qBound; gcongr

/-- `PairStabW.GenPairW.bAlloc` is monotone in `m`, `s`, `N`, `M`. -/
@[gcongr] theorem PairStabW.GenPairW.bAlloc_mono {O : Algorithm.MembershipOracle}
    {C : MembershipCode O} {m m' s s' N N' M M' : ℕ} (hm : m ≤ m') (hs : s ≤ s') (hN : N ≤ N')
    (hM : M ≤ M') :
    PairStabW.GenPairW.bAlloc C m s N M ≤ PairStabW.GenPairW.bAlloc C m' s' N' M' := by
  unfold PairStabW.GenPairW.bAlloc; gcongr

/-- `PairStabW.PairSearchW.alloc` is monotone in `m`, `M`. -/
@[gcongr] theorem PairStabW.PairSearchW.alloc_mono {O : Algorithm.MembershipOracle}
    {C : MembershipCode O} {m m' M M' : ℕ} (hm : m ≤ m') (hM : M ≤ M') :
    PairStabW.PairSearchW.alloc C m M ≤ PairStabW.PairSearchW.alloc C m' M' := by
  unfold PairStabW.PairSearchW.alloc; gcongr

/-- `PairStabW.GenPairW.cAlloc` is monotone in `m`, `M`, `N`. -/
@[gcongr] theorem PairStabW.GenPairW.cAlloc_mono {O : Algorithm.MembershipOracle}
    {C : MembershipCode O} {m m' M M' N N' : ℕ} (hm : m ≤ m') (hM : M ≤ M') (hN : N ≤ N') :
    PairStabW.GenPairW.cAlloc C m M N ≤ PairStabW.GenPairW.cAlloc C m' M' N' := by
  unfold PairStabW.GenPairW.cAlloc; gcongr

/-- `PairStabW.GenPairW.alloc` is monotone in `N`, `sT`, `sR`, `m`, `s`, `M`. -/
@[gcongr] theorem PairStabW.GenPairW.alloc_mono {O : Algorithm.MembershipOracle}
    {OL : Algorithm.SimpleQuotientRepOracle} {C : MembershipCode O} {CQ : SimpleQuotientRepCode OL}
    {N N' sT sT' sR sR' m m' s s' M M' : ℕ} (hN : N ≤ N') (hsT : sT ≤ sT') (hsR : sR ≤ sR')
    (hm : m ≤ m') (hs : s ≤ s') (hM : M ≤ M') :
    PairStabW.GenPairW.alloc C CQ N sT sR m s M ≤
      PairStabW.GenPairW.alloc C CQ N' sT' sR' m' s' M' := by
  unfold PairStabW.GenPairW.alloc; gcongr

/-- `PairStabW.GenPairW.bTime` is monotone in `m`, `s`, `N`, `M`. -/
@[gcongr] theorem PairStabW.GenPairW.bTime_mono {O : Algorithm.MembershipOracle}
    {C : MembershipCode O} {m m' s s' N N' M M' : ℕ} (hm : m ≤ m') (hs : s ≤ s') (hN : N ≤ N')
    (hM : M ≤ M') :
    PairStabW.GenPairW.bTime C m s N M ≤ PairStabW.GenPairW.bTime C m' s' N' M' := by
  unfold PairStabW.GenPairW.bTime; gcongr

/-- `PairStabW.PairSearchW.testTime` is monotone in `m`. -/
@[gcongr] theorem PairStabW.PairSearchW.testTime_mono {O : Algorithm.MembershipOracle}
    {C : MembershipCode O} {m m' : ℕ} (hm : m ≤ m') :
    PairStabW.PairSearchW.testTime C m ≤ PairStabW.PairSearchW.testTime C m' := by
  unfold PairStabW.PairSearchW.testTime; gcongr

/-- `PairStabW.PairSearchW.bodyTime` is monotone in `m`. -/
@[gcongr] theorem PairStabW.PairSearchW.bodyTime_mono {O : Algorithm.MembershipOracle}
    {C : MembershipCode O} {m m' : ℕ} (hm : m ≤ m') :
    PairStabW.PairSearchW.bodyTime C m ≤ PairStabW.PairSearchW.bodyTime C m' := by
  unfold PairStabW.PairSearchW.bodyTime; gcongr

/-- `PairStabW.PairSearchW.time` is monotone in `m`, `M`. -/
@[gcongr] theorem PairStabW.PairSearchW.time_mono {O : Algorithm.MembershipOracle}
    {C : MembershipCode O} {m m' M M' : ℕ} (hm : m ≤ m') (hM : M ≤ M') :
    PairStabW.PairSearchW.time C m M ≤ PairStabW.PairSearchW.time C m' M' := by
  unfold PairStabW.PairSearchW.time; gcongr

/-- `PairStabW.GenPairW.cTime` is monotone in `m`, `M`, `N`. -/
@[gcongr] theorem PairStabW.GenPairW.cTime_mono {O : Algorithm.MembershipOracle}
    {C : MembershipCode O} {m m' M M' N N' : ℕ} (hm : m ≤ m') (hM : M ≤ M') (hN : N ≤ N') :
    PairStabW.GenPairW.cTime C m M N ≤ PairStabW.GenPairW.cTime C m' M' N' := by
  unfold PairStabW.GenPairW.cTime; gcongr

/-- `PairStabW.GenPairW.time` is monotone in `N`, `sT`, `sR`, `m`, `s`, `M`. -/
@[gcongr] theorem PairStabW.GenPairW.time_mono {O : Algorithm.MembershipOracle}
    {OL : Algorithm.SimpleQuotientRepOracle} {C : MembershipCode O} {CQ : SimpleQuotientRepCode OL}
    {N N' sT sT' sR sR' m m' s s' M M' : ℕ} (hN : N ≤ N') (hsT : sT ≤ sT') (hsR : sR ≤ sR')
    (hm : m ≤ m') (hs : s ≤ s') (hM : M ≤ M') :
    PairStabW.GenPairW.time C CQ N sT sR m s M ≤
      PairStabW.GenPairW.time C CQ N' sT' sR' m' s' M' := by
  unfold PairStabW.GenPairW.time; gcongr

/-- `PairStabW.TransGJW.alloc` is monotone in `N`, `k₁`, `k₂`. -/
@[gcongr] theorem PairStabW.TransGJW.alloc_mono {N N' k₁ k₁' k₂ k₂' : ℕ} (hN : N ≤ N')
    (hk₁ : k₁ ≤ k₁') (hk₂ : k₂ ≤ k₂') :
    PairStabW.TransGJW.alloc N k₁ k₂ ≤ PairStabW.TransGJW.alloc N' k₁' k₂' := by
  unfold PairStabW.TransGJW.alloc; gcongr

/-- `PairStabW.TransGJW.time` is monotone in `N`, `k₁`, `k₂`. -/
@[gcongr] theorem PairStabW.TransGJW.time_mono {N N' k₁ k₁' k₂ k₂' : ℕ} (hN : N ≤ N')
    (hk₁ : k₁ ≤ k₁') (hk₂ : k₂ ≤ k₂') :
    PairStabW.TransGJW.time N k₁ k₂ ≤ PairStabW.TransGJW.time N' k₁' k₂' := by
  unfold PairStabW.TransGJW.time; gcongr

/-! ### `WordRAM/Groups/Lemma10.lean` -/

/-- `Lemma10W.EvalProgsW.alloc` is monotone in `d`, `L`, `k`, `B`. -/
@[gcongr] theorem Lemma10W.EvalProgsW.alloc_mono {d d' L L' k k' B B' : ℕ} (hd : d ≤ d')
    (hL : L ≤ L') (hk : k ≤ k') (hB : B ≤ B') :
    Lemma10W.EvalProgsW.alloc d L k B ≤ Lemma10W.EvalProgsW.alloc d' L' k' B' := by
  unfold Lemma10W.EvalProgsW.alloc; gcongr

/-- `Lemma10W.EvalProgsW.bodyTime` is monotone in `d`, `L`, `B`. -/
@[gcongr] theorem Lemma10W.EvalProgsW.bodyTime_mono {d d' L L' B B' : ℕ} (hd : d ≤ d') (hL : L ≤ L')
    (hB : B ≤ B') :
    Lemma10W.EvalProgsW.bodyTime d L B ≤ Lemma10W.EvalProgsW.bodyTime d' L' B' := by
  unfold Lemma10W.EvalProgsW.bodyTime; gcongr

/-- `Lemma10W.EvalProgsW.time` is monotone in `d`, `L`, `k`, `B`. -/
@[gcongr] theorem Lemma10W.EvalProgsW.time_mono {d d' L L' k k' B B' : ℕ} (hd : d ≤ d')
    (hL : L ≤ L') (hk : k ≤ k') (hB : B ≤ B') :
    Lemma10W.EvalProgsW.time d L k B ≤ Lemma10W.EvalProgsW.time d' L' k' B' := by
  unfold Lemma10W.EvalProgsW.time; gcongr

/-- `Lemma10W.PermsW.alloc` is monotone in `d`, `k`, `L`, `m`. -/
@[gcongr] theorem Lemma10W.PermsW.alloc_mono {OM : Algorithm.MembershipOracle}
    {OQ : Algorithm.SimpleQuotientRepOracle} {CM : MembershipCode OM}
    {CQ : SimpleQuotientRepCode OQ} {d d' k k' L L' m m' : ℕ} (hd : d ≤ d') (hk : k ≤ k')
    (hL : L ≤ L') (hm : m ≤ m') :
    Lemma10W.PermsW.alloc CM CQ d k L m ≤ Lemma10W.PermsW.alloc CM CQ d' k' L' m' := by
  unfold Lemma10W.PermsW.alloc; gcongr

/-- `Lemma10W.PermsW.bodyTime` is monotone in `d`, `k`, `Lg`, `L`. -/
@[gcongr] theorem Lemma10W.PermsW.bodyTime_mono {OM : Algorithm.MembershipOracle}
    {OQ : Algorithm.SimpleQuotientRepOracle} {CM : MembershipCode OM}
    {CQ : SimpleQuotientRepCode OQ} {d d' k k' Lg Lg' L L' : ℕ} (hd : d ≤ d') (hk : k ≤ k')
    (hLg : Lg ≤ Lg') (hL : L ≤ L') :
    Lemma10W.PermsW.bodyTime CM CQ d k Lg L ≤ Lemma10W.PermsW.bodyTime CM CQ d' k' Lg' L' := by
  unfold Lemma10W.PermsW.bodyTime; gcongr

/-- `Lemma10W.PermsW.time` is monotone in `d`, `k`, `Lg`, `L`, `m`. -/
@[gcongr] theorem Lemma10W.PermsW.time_mono {OM : Algorithm.MembershipOracle}
    {OQ : Algorithm.SimpleQuotientRepOracle} {CM : MembershipCode OM}
    {CQ : SimpleQuotientRepCode OQ} {d d' k k' Lg Lg' L L' m m' : ℕ} (hd : d ≤ d') (hk : k ≤ k')
    (hLg : Lg ≤ Lg') (hL : L ≤ L') (hm : m ≤ m') :
    Lemma10W.PermsW.time CM CQ d k Lg L m ≤ Lemma10W.PermsW.time CM CQ d' k' Lg' L' m' := by
  unfold Lemma10W.PermsW.time; gcongr

/-- `Lemma10W.alloc1` is monotone in `d`, `s`, `L`, `b`. -/
@[gcongr] theorem Lemma10W.alloc1_mono {M : Algorithm.MembershipOracle}
    {P16 : Algorithm.QuotientSolvableRadicalOracle} {O15 : Algorithm.QuotientSocleOracle}
    {O11 : Algorithm.QuotientChiefSeriesOracle} {O6 : Algorithm.QuotientCentralizerOracle}
    {OL : Algorithm.SimpleQuotientRepOracle} {K : Lemma10W.Codes M P16 O15 O11 O6 OL}
    {d d' s s' L L' b b' : ℕ} (hd : d ≤ d') (hs : s ≤ s') (hL : L ≤ L') (hb : b ≤ b') :
    Lemma10W.alloc1 K d s L b ≤ Lemma10W.alloc1 K d' s' L' b' := by
  unfold Lemma10W.alloc1; gcongr

/-- `Lemma10W.alloc2` is monotone in `d`, `s`. -/
@[gcongr] theorem Lemma10W.alloc2_mono {M : Algorithm.MembershipOracle}
    {P16 : Algorithm.QuotientSolvableRadicalOracle} {O15 : Algorithm.QuotientSocleOracle}
    {O11 : Algorithm.QuotientChiefSeriesOracle} {O6 : Algorithm.QuotientCentralizerOracle}
    {OL : Algorithm.SimpleQuotientRepOracle} {K : Lemma10W.Codes M P16 O15 O11 O6 OL}
    {d d' s s' : ℕ} (hd : d ≤ d') (hs : s ≤ s') :
    Lemma10W.alloc2 K d s ≤ Lemma10W.alloc2 K d' s' := by
  unfold Lemma10W.alloc2; gcongr

/-- `Lemma10W.alloc7a` is monotone in `L`. -/
@[gcongr] theorem Lemma10W.alloc7a_mono {M : Algorithm.MembershipOracle}
    {P16 : Algorithm.QuotientSolvableRadicalOracle} {O15 : Algorithm.QuotientSocleOracle}
    {O11 : Algorithm.QuotientChiefSeriesOracle} {O6 : Algorithm.QuotientCentralizerOracle}
    {OL : Algorithm.SimpleQuotientRepOracle} {K : Lemma10W.Codes M P16 O15 O11 O6 OL} {d : ℕ}
    {S : List (GL (Fin d) ℤ)} {L L' : ℕ} (hL : L ≤ L') :
    Lemma10W.alloc7a K S L ≤ Lemma10W.alloc7a K S L' := by
  unfold Lemma10W.alloc7a; gcongr

/-- `Lemma10W.alloc7b` is monotone in `L`. -/
@[gcongr] theorem Lemma10W.alloc7b_mono {M : Algorithm.MembershipOracle}
    {P16 : Algorithm.QuotientSolvableRadicalOracle} {O15 : Algorithm.QuotientSocleOracle}
    {O11 : Algorithm.QuotientChiefSeriesOracle} {O6 : Algorithm.QuotientCentralizerOracle}
    {OL : Algorithm.SimpleQuotientRepOracle} {K : Lemma10W.Codes M P16 O15 O11 O6 OL} {d : ℕ}
    {S : List (GL (Fin d) ℤ)} {L L' : ℕ} (hL : L ≤ L') :
    Lemma10W.alloc7b K S L ≤ Lemma10W.alloc7b K S L' := by
  unfold Lemma10W.alloc7b; gcongr

/-- `Lemma10W.alloc` is monotone in `L`, `b`. -/
@[gcongr] theorem Lemma10W.alloc_mono {M : Algorithm.MembershipOracle}
    {P16 : Algorithm.QuotientSolvableRadicalOracle} {O15 : Algorithm.QuotientSocleOracle}
    {O11 : Algorithm.QuotientChiefSeriesOracle} {O6 : Algorithm.QuotientCentralizerOracle}
    {OL : Algorithm.SimpleQuotientRepOracle} {K : Lemma10W.Codes M P16 O15 O11 O6 OL} {d : ℕ}
    {S : List (GL (Fin d) ℤ)} {L L' b b' : ℕ} (hL : L ≤ L') (hb : b ≤ b') :
    Lemma10W.alloc K S L b ≤ Lemma10W.alloc K S L' b' := by
  unfold Lemma10W.alloc; gcongr

/-- `Lemma10W.time1` is monotone in `d`, `s`, `L`, `b`. -/
@[gcongr] theorem Lemma10W.time1_mono {M : Algorithm.MembershipOracle}
    {P16 : Algorithm.QuotientSolvableRadicalOracle} {O15 : Algorithm.QuotientSocleOracle}
    {O11 : Algorithm.QuotientChiefSeriesOracle} {O6 : Algorithm.QuotientCentralizerOracle}
    {OL : Algorithm.SimpleQuotientRepOracle} {K : Lemma10W.Codes M P16 O15 O11 O6 OL}
    {d d' s s' L L' b b' : ℕ} (hd : d ≤ d') (hs : s ≤ s') (hL : L ≤ L') (hb : b ≤ b') :
    Lemma10W.time1 K d s L b ≤ Lemma10W.time1 K d' s' L' b' := by
  unfold Lemma10W.time1; gcongr

/-- `Lemma10W.time2` is monotone in `d`, `s`, `L`. -/
@[gcongr] theorem Lemma10W.time2_mono {M : Algorithm.MembershipOracle}
    {P16 : Algorithm.QuotientSolvableRadicalOracle} {O15 : Algorithm.QuotientSocleOracle}
    {O11 : Algorithm.QuotientChiefSeriesOracle} {O6 : Algorithm.QuotientCentralizerOracle}
    {OL : Algorithm.SimpleQuotientRepOracle} {K : Lemma10W.Codes M P16 O15 O11 O6 OL}
    {d d' s s' L L' : ℕ} (hd : d ≤ d') (hs : s ≤ s') (hL : L ≤ L') :
    Lemma10W.time2 K d s L ≤ Lemma10W.time2 K d' s' L' := by
  unfold Lemma10W.time2; gcongr

/-- `Lemma10W.time5` is monotone in `L`. -/
@[gcongr] theorem Lemma10W.time5_mono {M : Algorithm.MembershipOracle}
    {P16 : Algorithm.QuotientSolvableRadicalOracle} {O15 : Algorithm.QuotientSocleOracle}
    {O11 : Algorithm.QuotientChiefSeriesOracle} {O6 : Algorithm.QuotientCentralizerOracle}
    {OL : Algorithm.SimpleQuotientRepOracle} {K : Lemma10W.Codes M P16 O15 O11 O6 OL} {d : ℕ}
    {S : List (GL (Fin d) ℤ)} {L L' : ℕ} (hL : L ≤ L') :
    Lemma10W.time5 K S L ≤ Lemma10W.time5 K S L' := by
  unfold Lemma10W.time5; gcongr

/-- `Lemma10W.time7a` is monotone in `L`. -/
@[gcongr] theorem Lemma10W.time7a_mono {M : Algorithm.MembershipOracle}
    {P16 : Algorithm.QuotientSolvableRadicalOracle} {O15 : Algorithm.QuotientSocleOracle}
    {O11 : Algorithm.QuotientChiefSeriesOracle} {O6 : Algorithm.QuotientCentralizerOracle}
    {OL : Algorithm.SimpleQuotientRepOracle} {K : Lemma10W.Codes M P16 O15 O11 O6 OL} {d : ℕ}
    {S : List (GL (Fin d) ℤ)} {L L' : ℕ} (hL : L ≤ L') :
    Lemma10W.time7a K S L ≤ Lemma10W.time7a K S L' := by
  unfold Lemma10W.time7a; gcongr

/-- `Lemma10W.time7b` is monotone in `L`. -/
@[gcongr] theorem Lemma10W.time7b_mono {M : Algorithm.MembershipOracle}
    {P16 : Algorithm.QuotientSolvableRadicalOracle} {O15 : Algorithm.QuotientSocleOracle}
    {O11 : Algorithm.QuotientChiefSeriesOracle} {O6 : Algorithm.QuotientCentralizerOracle}
    {OL : Algorithm.SimpleQuotientRepOracle} {K : Lemma10W.Codes M P16 O15 O11 O6 OL} {d : ℕ}
    {S : List (GL (Fin d) ℤ)} {L L' : ℕ} (hL : L ≤ L') :
    Lemma10W.time7b K S L ≤ Lemma10W.time7b K S L' := by
  unfold Lemma10W.time7b; gcongr

/-- `Lemma10W.time8a` is monotone in `L`. -/
@[gcongr] theorem Lemma10W.time8a_mono {M : Algorithm.MembershipOracle}
    {P16 : Algorithm.QuotientSolvableRadicalOracle} {O15 : Algorithm.QuotientSocleOracle}
    {O11 : Algorithm.QuotientChiefSeriesOracle} {O6 : Algorithm.QuotientCentralizerOracle}
    {OL : Algorithm.SimpleQuotientRepOracle} {K : Lemma10W.Codes M P16 O15 O11 O6 OL} {d : ℕ}
    {S : List (GL (Fin d) ℤ)} {L L' : ℕ} (hL : L ≤ L') :
    Lemma10W.time8a K S L ≤ Lemma10W.time8a K S L' := by
  unfold Lemma10W.time8a; gcongr

/-- `Lemma10W.time8b` is monotone in `L`. -/
@[gcongr] theorem Lemma10W.time8b_mono {M : Algorithm.MembershipOracle}
    {P16 : Algorithm.QuotientSolvableRadicalOracle} {O15 : Algorithm.QuotientSocleOracle}
    {O11 : Algorithm.QuotientChiefSeriesOracle} {O6 : Algorithm.QuotientCentralizerOracle}
    {OL : Algorithm.SimpleQuotientRepOracle} {K : Lemma10W.Codes M P16 O15 O11 O6 OL} {d : ℕ}
    {S : List (GL (Fin d) ℤ)} {L L' : ℕ} (hL : L ≤ L') :
    Lemma10W.time8b K S L ≤ Lemma10W.time8b K S L' := by
  unfold Lemma10W.time8b; gcongr

/-- `Lemma10W.time` is monotone in `L`, `b`. -/
@[gcongr] theorem Lemma10W.time_mono {M : Algorithm.MembershipOracle}
    {P16 : Algorithm.QuotientSolvableRadicalOracle} {O15 : Algorithm.QuotientSocleOracle}
    {O11 : Algorithm.QuotientChiefSeriesOracle} {O6 : Algorithm.QuotientCentralizerOracle}
    {OL : Algorithm.SimpleQuotientRepOracle} {K : Lemma10W.Codes M P16 O15 O11 O6 OL} {d : ℕ}
    {S : List (GL (Fin d) ℤ)} {L L' b b' : ℕ} (hL : L ≤ L') (hb : b ≤ b') :
    Lemma10W.time K S L b ≤ Lemma10W.time K S L' b' := by
  unfold Lemma10W.time; gcongr

/-! ### `WordRAM/Groups/PointFilter.lean` -/

/-- `PointFilterW.CoordRecsW.solveAlloc` is monotone in `n`, `d`, `b`. -/
@[gcongr] theorem PointFilterW.CoordRecsW.solveAlloc_mono {n n' d d' b b' : ℕ} (hn : n ≤ n')
    (hd : d ≤ d') (hb : b ≤ b') :
    PointFilterW.CoordRecsW.solveAlloc n d b ≤ PointFilterW.CoordRecsW.solveAlloc n' d' b' := by
  unfold PointFilterW.CoordRecsW.solveAlloc; gcongr

/-- `PointFilterW.CoordRecsW.recAlloc` is monotone in `n`, `d`, `b`, `K`. -/
@[gcongr] theorem PointFilterW.CoordRecsW.recAlloc_mono {n n' d d' b b' K K' : ℕ} (hn : n ≤ n')
    (hd : d ≤ d') (hb : b ≤ b') (hK : K ≤ K') :
    PointFilterW.CoordRecsW.recAlloc n d b K ≤ PointFilterW.CoordRecsW.recAlloc n' d' b' K' := by
  unfold PointFilterW.CoordRecsW.recAlloc; gcongr

/-- `PointFilterW.CoordRecsW.alloc` is monotone in `n`, `d`, `b`, `N`, `K`. -/
@[gcongr] theorem PointFilterW.CoordRecsW.alloc_mono {n n' d d' b b' N N' K K' : ℕ} (hn : n ≤ n')
    (hd : d ≤ d') (hb : b ≤ b') (hN : N ≤ N') (hK : K ≤ K') :
    PointFilterW.CoordRecsW.alloc n d b N K ≤ PointFilterW.CoordRecsW.alloc n' d' b' N' K' := by
  unfold PointFilterW.CoordRecsW.alloc; gcongr

/-- `PointFilterW.CoordRecsW.solveTime` is monotone in `n`, `d`, `b`. -/
@[gcongr] theorem PointFilterW.CoordRecsW.solveTime_mono {n n' d d' b b' : ℕ} (hn : n ≤ n')
    (hd : d ≤ d') (hb : b ≤ b') :
    PointFilterW.CoordRecsW.solveTime n d b ≤ PointFilterW.CoordRecsW.solveTime n' d' b' := by
  unfold PointFilterW.CoordRecsW.solveTime; gcongr

/-- `PointFilterW.CoordRecsW.vecTime` is monotone in `n`, `d`, `b`. -/
@[gcongr] theorem PointFilterW.CoordRecsW.vecTime_mono {n n' d d' b b' : ℕ} (hn : n ≤ n')
    (hd : d ≤ d') (hb : b ≤ b') :
    PointFilterW.CoordRecsW.vecTime n d b ≤ PointFilterW.CoordRecsW.vecTime n' d' b' := by
  unfold PointFilterW.CoordRecsW.vecTime; gcongr

/-- `PointFilterW.CoordRecsW.recTime` is monotone in `n`, `d`, `b`, `K`. -/
@[gcongr] theorem PointFilterW.CoordRecsW.recTime_mono {n n' d d' b b' K K' : ℕ} (hn : n ≤ n')
    (hd : d ≤ d') (hb : b ≤ b') (hK : K ≤ K') :
    PointFilterW.CoordRecsW.recTime n d b K ≤ PointFilterW.CoordRecsW.recTime n' d' b' K' := by
  unfold PointFilterW.CoordRecsW.recTime; gcongr

/-- `PointFilterW.CoordRecsW.time` is monotone in `n`, `d`, `b`, `N`, `K`. -/
@[gcongr] theorem PointFilterW.CoordRecsW.time_mono {n n' d d' b b' N N' K K' : ℕ} (hn : n ≤ n')
    (hd : d ≤ d') (hb : b ≤ b') (hN : N ≤ N') (hK : K ≤ K') :
    PointFilterW.CoordRecsW.time n d b N K ≤ PointFilterW.CoordRecsW.time n' d' b' N' K' := by
  unfold PointFilterW.CoordRecsW.time; gcongr

/-- `PointFilterW.RecMapW.recTime` is monotone in `d`, `β`, `K`. -/
@[gcongr] theorem PointFilterW.RecMapW.recTime_mono {d d' β β' K K' : ℕ} (hd : d ≤ d') (hβ : β ≤ β')
    (hK : K ≤ K') :
    PointFilterW.RecMapW.recTime d β K ≤ PointFilterW.RecMapW.recTime d' β' K' := by
  unfold PointFilterW.RecMapW.recTime; gcongr

/-- `PointFilterW.RecMapW.time` is monotone in `d`, `β`, `N`, `K`. -/
@[gcongr] theorem PointFilterW.RecMapW.time_mono {d d' β β' N N' K K' : ℕ} (hd : d ≤ d')
    (hβ : β ≤ β') (hN : N ≤ N') (hK : K ≤ K') :
    PointFilterW.RecMapW.time d β N K ≤ PointFilterW.RecMapW.time d' β' N' K' := by
  unfold PointFilterW.RecMapW.time; gcongr

/-- `PointFilterW.RecMapW.recAlloc` is monotone in `d`, `β`, `K`. -/
@[gcongr] theorem PointFilterW.RecMapW.recAlloc_mono {d d' β β' K K' : ℕ} (hd : d ≤ d')
    (hβ : β ≤ β') (hK : K ≤ K') :
    PointFilterW.RecMapW.recAlloc d β K ≤ PointFilterW.RecMapW.recAlloc d' β' K' := by
  unfold PointFilterW.RecMapW.recAlloc; gcongr

/-- `PointFilterW.RecMapW.alloc` is monotone in `d`, `β`, `N`, `K`. -/
@[gcongr] theorem PointFilterW.RecMapW.alloc_mono {d d' β β' N N' K K' : ℕ} (hd : d ≤ d')
    (hβ : β ≤ β') (hN : N ≤ N') (hK : K ≤ K') :
    PointFilterW.RecMapW.alloc d β N K ≤ PointFilterW.RecMapW.alloc d' β' N' K' := by
  unfold PointFilterW.RecMapW.alloc; gcongr

/-- `PointFilterW.RowsW.alloc` is monotone in `k`, `l`. -/
@[gcongr] theorem PointFilterW.RowsW.alloc_mono {k k' l l' : ℕ} (hk : k ≤ k') (hl : l ≤ l') :
    PointFilterW.RowsW.alloc k l ≤ PointFilterW.RowsW.alloc k' l' := by
  unfold PointFilterW.RowsW.alloc; gcongr

/-- `PointFilterW.RowsW.time` is monotone in `k`, `l`. -/
@[gcongr] theorem PointFilterW.RowsW.time_mono {k k' l l' : ℕ} (hk : k ≤ k') (hl : l ≤ l') :
    PointFilterW.RowsW.time k l ≤ PointFilterW.RowsW.time k' l' := by
  unfold PointFilterW.RowsW.time; gcongr

/-! ### `WordRAM/Groups/PointFilter2.lean` -/

/-- `PointFilterW.AsmW.someCost` is monotone in `L`, `β`, `nHv`, `nhv`. -/
@[gcongr] theorem PointFilterW.AsmW.someCost_mono {M : Algorithm.MembershipOracle}
    {MC : MembershipCode M} {n n' : ℕ} {C : Algorithm.CosetF n n'} {L L₂ β β₂ nHv nHv₂ nhv nhv₂ : ℕ}
    (hL : L ≤ L₂) (hβ : β ≤ β₂) (hnHv : nHv ≤ nHv₂) (hnhv : nhv ≤ nhv₂) :
    PointFilterW.AsmW.someCost MC C L β nHv nhv ≤
      PointFilterW.AsmW.someCost MC C L₂ β₂ nHv₂ nhv₂ := by
  unfold PointFilterW.AsmW.someCost; gcongr

/-- `PointFilterW.HitsW.iterCost` is monotone in `m`, `s`, `np`. -/
@[gcongr] theorem PointFilterW.HitsW.iterCost_mono {M : Algorithm.MembershipOracle}
    {CL : Algorithm.CanonLabelingOracle} {MC : MembershipCode M} {CLC : CanonLabelingCode CL}
    {d : ℕ} {Q : Matrix (Fin d) (Fin d) ℚ} {X Y : List (Algorithm.Record d)} {t : GL (Fin d) ℤ}
    {m m' s s' np np' : ℕ} (hm : m ≤ m') (hs : s ≤ s') (hnp : np ≤ np') :
    PointFilterW.HitsW.iterCost MC CLC m s np Q X Y t ≤
      PointFilterW.HitsW.iterCost MC CLC m' s' np' Q X Y t := by
  unfold PointFilterW.HitsW.iterCost; gcongr

/-- `PointFilterW.HitsW.iterMax` is monotone in `m`, `s`, `np`. By induction on the list (a maximum
of monotone costs). -/
@[gcongr] theorem PointFilterW.HitsW.iterMax_mono {M : Algorithm.MembershipOracle}
    {CL : Algorithm.CanonLabelingOracle} {MC : MembershipCode M} {CLC : CanonLabelingCode CL}
    {d : ℕ} {Q : Matrix (Fin d) (Fin d) ℚ} {T : List (GL (Fin d) ℤ)}
    {X Y : List (Algorithm.Record d)} {m m' s s' np np' : ℕ} (hm : m ≤ m') (hs : s ≤ s')
    (hnp : np ≤ np') :
    PointFilterW.HitsW.iterMax MC CLC m s np Q T X Y ≤
      PointFilterW.HitsW.iterMax MC CLC m' s' np' Q T X Y := by
  unfold PointFilterW.HitsW.iterMax
  have key : ∀ (l : List (GL (Fin d) ℤ)) (f g : GL (Fin d) ℤ → ℕ), (∀ t, f t ≤ g t) →
      PointFilterW.Heights.lmax (l.map f) ≤ PointFilterW.Heights.lmax (l.map g) := by
    intro l f g h
    induction l with
    | nil => exact le_rfl
    | cons t l ih => exact max_le_max (h t) ih
  exact key T _ _ fun t => by gcongr

/-- `PointFilterW.HitsW.alloc` is monotone in `m`, `s`, `np`. -/
@[gcongr] theorem PointFilterW.HitsW.alloc_mono {M : Algorithm.MembershipOracle}
    {CL : Algorithm.CanonLabelingOracle} {MC : MembershipCode M} {CLC : CanonLabelingCode CL}
    {d : ℕ} {Q : Matrix (Fin d) (Fin d) ℚ} {T : List (GL (Fin d) ℤ)}
    {X Y : List (Algorithm.Record d)} {m m' s s' np np' : ℕ} (hm : m ≤ m') (hs : s ≤ s')
    (hnp : np ≤ np') :
    PointFilterW.HitsW.alloc MC CLC m s np Q T X Y ≤
      PointFilterW.HitsW.alloc MC CLC m' s' np' Q T X Y := by
  unfold PointFilterW.HitsW.alloc; gcongr

/-- `PointFilterW.HitsW.time` is monotone in `m`, `s`, `np`. -/
@[gcongr] theorem PointFilterW.HitsW.time_mono {M : Algorithm.MembershipOracle}
    {CL : Algorithm.CanonLabelingOracle} {MC : MembershipCode M} {CLC : CanonLabelingCode CL}
    {d : ℕ} {Q : Matrix (Fin d) (Fin d) ℚ} {T : List (GL (Fin d) ℤ)}
    {X Y : List (Algorithm.Record d)} {m m' s s' np np' : ℕ} (hm : m ≤ m') (hs : s ≤ s')
    (hnp : np ≤ np') :
    PointFilterW.HitsW.time MC CLC m s np Q T X Y ≤
      PointFilterW.HitsW.time MC CLC m' s' np' Q T X Y := by
  unfold PointFilterW.HitsW.time; gcongr

/-! ### `WordRAM/Groups/PointFilter3.lean` -/

/-- `PointFilterW.IsoTestW.alloc` is monotone in `d`, `β`. -/
@[gcongr] theorem PointFilterW.IsoTestW.alloc_mono {d d' β β' : ℕ} (hd : d ≤ d') (hβ : β ≤ β') :
    PointFilterW.IsoTestW.alloc d β ≤ PointFilterW.IsoTestW.alloc d' β' := by
  unfold PointFilterW.IsoTestW.alloc; gcongr

/-- `PointFilterW.GensTestW.alloc` is monotone in `k`, `d`, `β`. -/
@[gcongr] theorem PointFilterW.GensTestW.alloc_mono {k k' d d' β β' : ℕ} (hk : k ≤ k') (hd : d ≤ d')
    (hβ : β ≤ β') :
    PointFilterW.GensTestW.alloc k d β ≤ PointFilterW.GensTestW.alloc k' d' β' := by
  unfold PointFilterW.GensTestW.alloc; gcongr

/-- `PointFilterW.MatEqW.time` is monotone in `d`, `ℓ₁`, `ℓ₂`. -/
@[gcongr] theorem PointFilterW.MatEqW.time_mono {d d' ℓ₁ ℓ₁' ℓ₂ ℓ₂' : ℕ} (hd : d ≤ d')
    (hℓ₁ : ℓ₁ ≤ ℓ₁') (hℓ₂ : ℓ₂ ≤ ℓ₂') :
    PointFilterW.MatEqW.time d ℓ₁ ℓ₂ ≤ PointFilterW.MatEqW.time d' ℓ₁' ℓ₂' := by
  unfold PointFilterW.MatEqW.time; gcongr

/-- `PointFilterW.IsoTestW.time` is monotone in `d`, `β`. -/
@[gcongr] theorem PointFilterW.IsoTestW.time_mono {d d' β β' : ℕ} (hd : d ≤ d') (hβ : β ≤ β') :
    PointFilterW.IsoTestW.time d β ≤ PointFilterW.IsoTestW.time d' β' := by
  unfold PointFilterW.IsoTestW.time; gcongr

/-- `PointFilterW.GensTestW.time` is monotone in `k`, `d`, `β`. -/
@[gcongr] theorem PointFilterW.GensTestW.time_mono {k k' d d' β β' : ℕ} (hk : k ≤ k') (hd : d ≤ d')
    (hβ : β ≤ β') :
    PointFilterW.GensTestW.time k d β ≤ PointFilterW.GensTestW.time k' d' β' := by
  unfold PointFilterW.GensTestW.time; gcongr

/-- `PointFilterW.GuardRankW.alloc` is monotone in `n`, `N`, `β`. -/
@[gcongr] theorem PointFilterW.GuardRankW.alloc_mono {n n' N N' β β' : ℕ} (hn : n ≤ n')
    (hN : N ≤ N') (hβ : β ≤ β') :
    PointFilterW.GuardRankW.alloc n N β ≤ PointFilterW.GuardRankW.alloc n' N' β' := by
  unfold PointFilterW.GuardRankW.alloc; gcongr

/-- `PointFilterW.GuardRankW.time` is monotone in `n`, `N`, `β`. -/
@[gcongr] theorem PointFilterW.GuardRankW.time_mono {n n' N N' β β' : ℕ} (hn : n ≤ n') (hN : N ≤ N')
    (hβ : β ≤ β') :
    PointFilterW.GuardRankW.time n N β ≤ PointFilterW.GuardRankW.time n' N' β' := by
  unfold PointFilterW.GuardRankW.time; gcongr

end SingleExponentialLIP.WordRAM
