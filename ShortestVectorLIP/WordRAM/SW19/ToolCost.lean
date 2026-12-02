import ShortestVectorLIP.WordRAM.SW19.ToolBranch
import ShortestVectorLIP.WordRAM.SW19.ToolDouble
import ShortestVectorLIP.WordRAM.SW19.ToolMerge
import ShortestVectorLIP.WordRAM.SW19.ToolMinOrbit
import ShortestVectorLIP.WordRAM.SW19.ToolRestrEq
import ShortestVectorLIP.WordRAM.SW19.ToolHalf
import ShortestVectorLIP.Cost.PointFilterClosedTailPolyB
import ShortestVectorLIP.WordRAM.Linear.HalvingTools2
import ShortestVectorLIP.Cost.PolyB.LinAlg
import ShortestVectorLIP.WordRAM.CostMono2.Groups2
import ShortestVectorLIP.WordRAM.CostMono2.Linear

/-!
# [SW19] on the word RAM: monotonicity and closed forms of the coset toolkit (M9, W1)

The programs of `WordRAM/SW19/Tool*.lean` refine the Level-F coset toolkit of
`Algorithm/SW19/Toolkit.lean` (`merge`, `branches`, `half`, `minOrbit`, `liftLabel`, `liftRestr`,
`restrEqTest`, `double`); their cost functions are explicit compositions of the library's cost
functions. This file adds the monotonicity of the cost functions of `BranchesW` (the other programs
prove theirs in place) and puts every cost function in closed form in the growth class `PolyB` of
`Cost/PolyB.lean` (`f a ≤ A (sz a + 1)^e` for constants `A`, `e`), by the `fun_prop` automation and
the existing `PolyB` lemmas of the library (`Cost/PolyB/Step5Groups.lean`,
`Cost/PointFilterClosedTailPolyB.lean`), plus three lemmas for `HalvingToolsW.FinsetEqW` and
`HalvingToolsW.FinsetActW` restated here (`finsetEq_time_polyB`, `finsetAct_time_polyB`,
`finsetAct_alloc_polyB`: the copies in `Cost/Lemma16TimePolyB2.lean` sit above `Final.lean` in the
import graph, which imports this file). For a fixed membership code
`C`, every bound is polynomial in the degree `N`, the numbers of generators and the list lengths:
the permutation entries are single words, so no bit length enters. With `ℓ ≤ 2^N` for the orbit
length of `branches` (`length_subsetOrbit_le_two_pow`), its cost is `2^{O(N)}` times a polynomial
(`branches_time_closed_exp`). It proves no numbered statement of [SW19] or of the paper.

## Main results

* `BranchesW.time_mono`, `BranchesW.alloc_mono`: the costs of `branches` are monotone in the
  degree, the number of generators and the orbit length;
* compositional `PolyB` lemmas (`@[fun_prop]`) for every cost function of the toolkit;
* closed forms `∃ A e, ∀ …, cost ≤ A (size + 1)^e` for the eight programs
  (`merge_time_closed`, `branches_time_closed`, `half_time_closed`, `minOrbit_time_closed`,
  `liftLabel_time_closed`, `liftRestr_time_closed`, `restrEqTest_time_closed`,
  `double_time_closed`, and the same for the cells);
* `branches_time_closed_exp`, `branches_alloc_closed_exp`: for `ℓ ≤ 2^N`, the costs of `branches`
  are at most `A 2^{e N} (N + s + 1)^e`.
-/

namespace ShortestVectorLIP.WordRAM.SW19W

open ShortestVectorLIP.WordRAM
open Algorithm

variable {O : MembershipOracle}

/-! ### The codes of the orbit search -/

/-- The instruction bound of the action code is that of `FinsetActW`. -/
theorem subsetActCode_time (N s : ℕ) :
    subsetActCode.time N s = HalvingToolsW.FinsetActW.time N := rfl

/-- The instruction bound of the test code is that of `FinsetEqW`. -/
theorem subsetEqCode_time (N cs s : ℕ) :
    subsetEqCode.time N cs s = HalvingToolsW.FinsetEqW.time N := rfl

/-! ### Monotonicity of the costs of `BranchesW` -/

namespace BranchesW

/-- **The instruction bound of `branches` is monotone** in the degree `N`, the number `s` of
generators of `D` and the orbit length `ℓ`. -/
theorem time_mono (C : MembershipCode O) {N N' s s' ℓ ℓ' : ℕ} (hN : N ≤ N') (hs : s ≤ s')
    (hℓ : ℓ ≤ ℓ') : time C N s ℓ ≤ time C N' s' ℓ' := by
  unfold time frontTime backTime bodyTime PairStabW.ActOrbitW.time PairStabW.ActOrbitW.roundTime
    PairStabW.ActOrbitW.entryTime PairStabW.ActOrbitW.taskTime PairStabW.ActOrbitW.schTime
    PairStabW.ActOrbitW.schEntryTime PairStabW.ActOrbitW.schTaskTime
  simp only [subsetActCode_time, subsetEqCode_time]
  gcongr

/-- **The cells of `branches` are monotone** in the degree `N`, the number `s` of generators of `D`
and the orbit length `ℓ`. -/
theorem alloc_mono (C : MembershipCode O) {N N' s s' ℓ ℓ' : ℕ} (hN : N ≤ N') (hs : s ≤ s')
    (hℓ : ℓ ≤ ℓ') : alloc C N s ℓ ≤ alloc C N' s' ℓ' := by
  unfold alloc frontAlloc backAlloc elemAlloc PairStabW.ActOrbitW.alloc
    PairStabW.ActOrbitW.entryAlloc PairStabW.ActOrbitW.schAlloc
  simp only [subsetActCode_time, subsetEqCode_time]
  gcongr

end BranchesW

namespace ToolClosed

variable {α : Type*} {sz : SizeFun α}

/-! ### `PolyB` lemmas for `HalvingToolsW.FinsetEqW` and `HalvingToolsW.FinsetActW`

The same statements as `Lemma16TimePolyB2.HalvingToolsW.FinsetEqW.time_polyB`,
`FinsetActW.time_polyB` and `FinsetActW.alloc_polyB`; that file imports `Final.lean` transitively,
and `Final.lean` imports the SW19 code. -/

/-- `HalvingToolsW.FinsetEqW.time` is `PolyB` for `PolyB` `M`. -/
@[fun_prop]
theorem finsetEq_time_polyB {M : α → ℕ} (hM : PolyB sz M) :
    PolyB sz (fun x => @ShortestVectorLIP.WordRAM.HalvingToolsW.FinsetEqW.time (M x)) := by
  unfold ShortestVectorLIP.WordRAM.HalvingToolsW.FinsetEqW.time; fun_prop

/-- `HalvingToolsW.FinsetActW.time` is `PolyB` for `PolyB` `M`. -/
@[fun_prop]
theorem finsetAct_time_polyB {M : α → ℕ} (hM : PolyB sz M) :
    PolyB sz (fun x => @ShortestVectorLIP.WordRAM.HalvingToolsW.FinsetActW.time (M x)) := by
  unfold ShortestVectorLIP.WordRAM.HalvingToolsW.FinsetActW.time; fun_prop

/-- `HalvingToolsW.FinsetActW.alloc` is `PolyB` for `PolyB` `M`. -/
@[fun_prop]
theorem finsetAct_alloc_polyB {M : α → ℕ} (hM : PolyB sz M) :
    PolyB sz (fun x => @ShortestVectorLIP.WordRAM.HalvingToolsW.FinsetActW.alloc (M x)) := by
  unfold ShortestVectorLIP.WordRAM.HalvingToolsW.FinsetActW.alloc; fun_prop

/-! ### `PolyB` lemmas: the pruned node, the swaps, the lifts -/

/-- `PruneNodeW.time` is `PolyB`. -/
@[fun_prop]
theorem pruneNode_time_polyB (C : MembershipCode O) {N m : α → ℕ} (hN : PolyB sz N)
    (hm : PolyB sz m) : PolyB sz (fun a => PruneNodeW.time C (N a) (m a)) := by
  unfold PruneNodeW.time; fun_prop

/-- `PruneNodeW.alloc` is `PolyB`. -/
@[fun_prop]
theorem pruneNode_alloc_polyB (C : MembershipCode O) {N m : α → ℕ} (hN : PolyB sz N)
    (hm : PolyB sz m) : PolyB sz (fun a => PruneNodeW.alloc C (N a) (m a)) := by
  unfold PruneNodeW.alloc; fun_prop

/-- `SwapsW.time` is `PolyB`. -/
@[fun_prop]
theorem swaps_time_polyB {N : α → ℕ} (hN : PolyB sz N) :
    PolyB sz (fun a => SwapsW.time (N a)) := by
  unfold SwapsW.time SwapsW.outerTime SwapsW.innerTime; fun_prop

/-- `SwapsW.alloc` is `PolyB`. -/
@[fun_prop]
theorem swaps_alloc_polyB {N : α → ℕ} (hN : PolyB sz N) :
    PolyB sz (fun a => SwapsW.alloc (N a)) := by
  unfold SwapsW.alloc; fun_prop

/-- `LiftRepW.time` is `PolyB`. -/
@[fun_prop]
theorem liftRep_time_polyB {N : α → ℕ} (hN : PolyB sz N) :
    PolyB sz (fun a => LiftRepW.time (N a)) := by
  unfold LiftRepW.time; fun_prop

/-- `LiftRepW.alloc` is `PolyB`. -/
@[fun_prop]
theorem liftRep_alloc_polyB {N : α → ℕ} (hN : PolyB sz N) :
    PolyB sz (fun a => LiftRepW.alloc (N a)) := by
  unfold LiftRepW.alloc; fun_prop

/-- `KeyW.time` is `PolyB`. -/
@[fun_prop]
theorem key_time_polyB {N : α → ℕ} (hN : PolyB sz N) : PolyB sz (fun a => KeyW.time (N a)) := by
  unfold KeyW.time; fun_prop

/-- `KeyW.alloc` is `PolyB`. -/
@[fun_prop]
theorem key_alloc_polyB {N : α → ℕ} (hN : PolyB sz N) :
    PolyB sz (fun a => KeyW.alloc (N a)) := by
  unfold KeyW.alloc; fun_prop

/-- `LiftLabelW.time` is `PolyB`. -/
@[fun_prop]
theorem liftLabel_time_polyB (C : MembershipCode O) {N : α → ℕ} (hN : PolyB sz N) :
    PolyB sz (fun a => LiftLabelW.time C (N a)) := by
  unfold LiftLabelW.time; fun_prop

/-- `LiftLabelW.alloc` is `PolyB`. -/
@[fun_prop]
theorem liftLabel_alloc_polyB (C : MembershipCode O) {N : α → ℕ} (hN : PolyB sz N) :
    PolyB sz (fun a => LiftLabelW.alloc C (N a)) := by
  unfold LiftLabelW.alloc; fun_prop

/-- `LiftRestrW.time` is `PolyB`. -/
@[fun_prop]
theorem liftRestr_time_polyB (C : MembershipCode O) {N s : α → ℕ} (hN : PolyB sz N)
    (hs : PolyB sz s) : PolyB sz (fun a => LiftRestrW.time C (N a) (s a)) := by
  unfold LiftRestrW.time; fun_prop

/-- `LiftRestrW.alloc` is `PolyB`. -/
@[fun_prop]
theorem liftRestr_alloc_polyB (C : MembershipCode O) {N s : α → ℕ} (hN : PolyB sz N)
    (hs : PolyB sz s) : PolyB sz (fun a => LiftRestrW.alloc C (N a) (s a)) := by
  unfold LiftRestrW.alloc; fun_prop

/-- `RestrEqTestW.time` is `PolyB`. -/
@[fun_prop]
theorem restrEqTest_time_polyB (C : MembershipCode O) {N s : α → ℕ} (hN : PolyB sz N)
    (hs : PolyB sz s) : PolyB sz (fun a => RestrEqTestW.time C (N a) (s a)) := by
  unfold RestrEqTestW.time; fun_prop

/-- `RestrEqTestW.alloc` is `PolyB`. -/
@[fun_prop]
theorem restrEqTest_alloc_polyB (C : MembershipCode O) {N s : α → ℕ} (hN : PolyB sz N)
    (hs : PolyB sz s) : PolyB sz (fun a => RestrEqTestW.alloc C (N a) (s a)) := by
  unfold RestrEqTestW.alloc; fun_prop

/-! ### `PolyB` lemmas: the half, the least orbit -/

/-- `HalfW.time` is `PolyB`. -/
@[fun_prop]
theorem half_time_polyB {N : α → ℕ} (hN : PolyB sz N) : PolyB sz (fun a => HalfW.time (N a)) := by
  unfold HalfW.time; fun_prop

/-- `HalfW.alloc` is `PolyB`. -/
@[fun_prop]
theorem half_alloc_polyB {N : α → ℕ} (hN : PolyB sz N) :
    PolyB sz (fun a => HalfW.alloc (N a)) := by
  unfold HalfW.alloc; fun_prop

/-- `OrbFillW.time` is `PolyB`. -/
@[fun_prop]
theorem orbFill_time_polyB {N s : α → ℕ} (hN : PolyB sz N) (hs : PolyB sz s) :
    PolyB sz (fun a => OrbFillW.time (N a) (s a)) := by
  unfold OrbFillW.time; fun_prop

/-- `OrbFillW.alloc` is `PolyB`. -/
@[fun_prop]
theorem orbFill_alloc_polyB {N : α → ℕ} (hN : PolyB sz N) :
    PolyB sz (fun a => OrbFillW.alloc (N a)) := by
  unfold OrbFillW.alloc; fun_prop

/-- `MinOrbitW.time` is `PolyB`. -/
@[fun_prop]
theorem minOrbit_time_polyB {N s : α → ℕ} (hN : PolyB sz N) (hs : PolyB sz s) :
    PolyB sz (fun a => MinOrbitW.time (N a) (s a)) := by
  unfold MinOrbitW.time; fun_prop

/-- `MinOrbitW.alloc` is `PolyB`. -/
@[fun_prop]
theorem minOrbit_alloc_polyB {N : α → ℕ} (hN : PolyB sz N) :
    PolyB sz (fun a => MinOrbitW.alloc (N a)) := by
  unfold MinOrbitW.alloc; fun_prop

/-! ### `PolyB` lemmas: the doubled coset -/

/-- `SumMapW.time` is `PolyB`. -/
@[fun_prop]
theorem sumMap_time_polyB {N n : α → ℕ} (hN : PolyB sz N) (hn : PolyB sz n) :
    PolyB sz (fun a => SumMapW.time (N a) (n a)) := by
  unfold SumMapW.time; fun_prop

/-- `SumMapW.alloc` is `PolyB`. -/
@[fun_prop]
theorem sumMap_alloc_polyB {N n : α → ℕ} (hN : PolyB sz N) (hn : PolyB sz n) :
    PolyB sz (fun a => SumMapW.alloc (N a) (n a)) := by
  unfold SumMapW.alloc; fun_prop

/-- `DoubleW.time` is `PolyB`. -/
@[fun_prop]
theorem double_time_polyB (C : MembershipCode O) {N s₁ s₂ : α → ℕ} (hN : PolyB sz N)
    (hs₁ : PolyB sz s₁) (hs₂ : PolyB sz s₂) :
    PolyB sz (fun a => DoubleW.time C (N a) (s₁ a) (s₂ a)) := by
  unfold DoubleW.time; fun_prop

/-- `DoubleW.alloc` is `PolyB`. -/
@[fun_prop]
theorem double_alloc_polyB (C : MembershipCode O) {N s₁ s₂ : α → ℕ} (hN : PolyB sz N)
    (hs₁ : PolyB sz s₁) (hs₂ : PolyB sz s₂) :
    PolyB sz (fun a => DoubleW.alloc C (N a) (s₁ a) (s₂ a)) := by
  unfold DoubleW.alloc; fun_prop

/-! ### `PolyB` lemmas: the merge -/

/-- `MergeNilW.time` is `PolyB`. -/
@[fun_prop]
theorem mergeNil_time_polyB {N : α → ℕ} (hN : PolyB sz N) :
    PolyB sz (fun a => MergeNilW.time (N a)) := by
  unfold MergeNilW.time; fun_prop

/-- `MergeNilW.alloc` is `PolyB`. -/
@[fun_prop]
theorem mergeNil_alloc_polyB {N : α → ℕ} (hN : PolyB sz N) :
    PolyB sz (fun a => MergeNilW.alloc (N a)) := by
  unfold MergeNilW.alloc; fun_prop

/-- `MergeConsW.time` is `PolyB`. -/
@[fun_prop]
theorem mergeCons_time_polyB (C : MembershipCode O) {N n T : α → ℕ} (hN : PolyB sz N)
    (hn : PolyB sz n) (hT : PolyB sz T) :
    PolyB sz (fun a => MergeConsW.time C (N a) (n a) (T a)) := by
  unfold MergeConsW.time MergeConsW.iterTime; fun_prop

/-- `MergeConsW.alloc` is `PolyB`. -/
@[fun_prop]
theorem mergeCons_alloc_polyB (C : MembershipCode O) {N n T : α → ℕ} (hN : PolyB sz N)
    (hn : PolyB sz n) (hT : PolyB sz T) :
    PolyB sz (fun a => MergeConsW.alloc C (N a) (n a) (T a)) := by
  unfold MergeConsW.alloc MergeConsW.iterAlloc; fun_prop

/-- `MergeW.time` is `PolyB`. -/
@[fun_prop]
theorem merge_time_polyB (C : MembershipCode O) {N n T : α → ℕ} (hN : PolyB sz N)
    (hn : PolyB sz n) (hT : PolyB sz T) :
    PolyB sz (fun a => MergeW.time C (N a) (n a) (T a)) := by
  unfold MergeW.time; fun_prop

/-- `MergeW.alloc` is `PolyB`. -/
@[fun_prop]
theorem merge_alloc_polyB (C : MembershipCode O) {N n T : α → ℕ} (hN : PolyB sz N)
    (hn : PolyB sz n) (hT : PolyB sz T) :
    PolyB sz (fun a => MergeW.alloc C (N a) (n a) (T a)) := by
  unfold MergeW.alloc; fun_prop

/-! ### `PolyB` lemmas: the branches -/

/-- The orbit search on sets of vertices: its instruction bound is `PolyB`. -/
theorem orbit_time_polyB {N ns ℓ : α → ℕ} (hN : PolyB sz N) (hns : PolyB sz ns)
    (hℓ : PolyB sz ℓ) :
    PolyB sz (fun a => PairStabW.ActOrbitW.time subsetActCode subsetEqCode (N a) (ns a) 0 0
      (ℓ a)) := by
  unfold PairStabW.ActOrbitW.time PairStabW.ActOrbitW.roundTime PairStabW.ActOrbitW.entryTime
    PairStabW.ActOrbitW.taskTime
  simp only [subsetActCode_time, subsetEqCode_time]
  fun_prop

/-- The Schreier phase on sets of vertices: its instruction bound is `PolyB`. -/
theorem orbitSch_time_polyB {N ns ℓ P : α → ℕ} (hN : PolyB sz N) (hns : PolyB sz ns)
    (hℓ : PolyB sz ℓ) (hP : PolyB sz P) :
    PolyB sz (fun a => PairStabW.ActOrbitW.schTime subsetActCode subsetEqCode (N a) (ns a) 0 0
      (ℓ a) (P a)) := by
  unfold PairStabW.ActOrbitW.schTime PairStabW.ActOrbitW.schEntryTime
    PairStabW.ActOrbitW.schTaskTime
  simp only [subsetActCode_time, subsetEqCode_time]
  fun_prop

/-- The orbit search on sets of vertices: its cells are `PolyB`. -/
theorem orbit_alloc_polyB {N ℓ : α → ℕ} (hN : PolyB sz N) (hℓ : PolyB sz ℓ) :
    PolyB sz (fun a => PairStabW.ActOrbitW.alloc subsetActCode subsetEqCode (N a) 0 0 (ℓ a)) := by
  unfold PairStabW.ActOrbitW.alloc PairStabW.ActOrbitW.entryAlloc
  simp only [subsetActCode_time, subsetEqCode_time]
  fun_prop

/-- The Schreier phase on sets of vertices: its cells are `PolyB`. -/
theorem orbitSch_alloc_polyB {N n P : α → ℕ} (hN : PolyB sz N) (hn : PolyB sz n)
    (hP : PolyB sz P) :
    PolyB sz (fun a => PairStabW.ActOrbitW.schAlloc subsetActCode subsetEqCode (N a) 0 0 (n a)
      (P a)) := by
  unfold PairStabW.ActOrbitW.schAlloc
  simp only [subsetActCode_time, subsetEqCode_time]
  fun_prop

/-- `BranchesW.time` is `PolyB`. -/
@[fun_prop]
theorem branches_time_polyB (C : MembershipCode O) {N s ℓ : α → ℕ} (hN : PolyB sz N)
    (hs : PolyB sz s) (hℓ : PolyB sz ℓ) :
    PolyB sz (fun a => BranchesW.time C (N a) (s a) (ℓ a)) := by
  have h₁ := orbit_time_polyB hN hs hℓ
  have h₂ := orbitSch_time_polyB hN hs hℓ (PolyB.mul (PolyB.const 2) hℓ)
  unfold BranchesW.time BranchesW.frontTime BranchesW.backTime BranchesW.bodyTime
  fun_prop

/-- `BranchesW.alloc` is `PolyB`. -/
@[fun_prop]
theorem branches_alloc_polyB (C : MembershipCode O) {N s ℓ : α → ℕ} (hN : PolyB sz N)
    (hs : PolyB sz s) (hℓ : PolyB sz ℓ) :
    PolyB sz (fun a => BranchesW.alloc C (N a) (s a) (ℓ a)) := by
  have h₁ := orbit_alloc_polyB hN hℓ
  have h₂ := orbitSch_alloc_polyB hN (PolyB.mul hℓ hs) (PolyB.mul (PolyB.const 2) hℓ)
  unfold BranchesW.alloc BranchesW.frontAlloc BranchesW.backAlloc BranchesW.elemAlloc
  fun_prop

/-! ### Coordinates -/

/-- The identity is bounded by itself. -/
theorem id_polyB : PolyB (fun N : ℕ => N) (fun N => N) := PolyB.of_le_size fun _ => le_rfl

/-- The first coordinate of a pair is bounded by the size `p.1 + p.2`. -/
theorem pair_fst_polyB : PolyB (fun p : ℕ × ℕ => p.1 + p.2) (fun p => p.1) :=
  PolyB.of_le_size fun _ => Nat.le_add_right _ _

/-- The second coordinate of a pair is bounded by the size `p.1 + p.2`. -/
theorem pair_snd_polyB : PolyB (fun p : ℕ × ℕ => p.1 + p.2) (fun p => p.2) :=
  PolyB.of_le_size fun _ => Nat.le_add_left _ _

/-- The first coordinate of a triple is bounded by the size `p.1 + p.2.1 + p.2.2`. -/
theorem triple_fst_polyB : PolyB (fun p : ℕ × ℕ × ℕ => p.1 + p.2.1 + p.2.2) (fun p => p.1) :=
  PolyB.of_le_size fun _ => by omega

/-- The second coordinate of a triple is bounded by the size `p.1 + p.2.1 + p.2.2`. -/
theorem triple_snd_polyB : PolyB (fun p : ℕ × ℕ × ℕ => p.1 + p.2.1 + p.2.2) (fun p => p.2.1) :=
  PolyB.of_le_size fun _ => by omega

/-- The third coordinate of a triple is bounded by the size `p.1 + p.2.1 + p.2.2`. -/
theorem triple_thd_polyB : PolyB (fun p : ℕ × ℕ × ℕ => p.1 + p.2.1 + p.2.2) (fun p => p.2.2) :=
  PolyB.of_le_size fun _ => by omega

/-! ### The closed forms -/

/-- **Closed form of the time of `merge`** (`MergeW C`): polynomial in the degree `N`, the bound
`n + 1` on the number of cosets and the bound `T` on the number of generators. -/
theorem merge_time_closed (C : MembershipCode O) :
    ∃ A e, ∀ N n T, MergeW.time C N n T ≤ A * (N + n + T + 1) ^ e := by
  obtain ⟨A, e, h⟩ : PolyB (fun p : ℕ × ℕ × ℕ => p.1 + p.2.1 + p.2.2)
      (fun p => MergeW.time C p.1 p.2.1 p.2.2) := by
    have := triple_fst_polyB; have := triple_snd_polyB; have := triple_thd_polyB; fun_prop
  exact ⟨A, e, fun N n T => h (N, n, T)⟩

/-- **Closed form of the cells of `merge`** (`MergeW C`). -/
theorem merge_alloc_closed (C : MembershipCode O) :
    ∃ A e, ∀ N n T, MergeW.alloc C N n T ≤ A * (N + n + T + 1) ^ e := by
  obtain ⟨A, e, h⟩ : PolyB (fun p : ℕ × ℕ × ℕ => p.1 + p.2.1 + p.2.2)
      (fun p => MergeW.alloc C p.1 p.2.1 p.2.2) := by
    have := triple_fst_polyB; have := triple_snd_polyB; have := triple_thd_polyB; fun_prop
  exact ⟨A, e, fun N n T => h (N, n, T)⟩

/-- **Closed form of the time of `branches`** (`BranchesW C`): polynomial in the degree `N`, the
number `s` of generators of `D` and the orbit length `ℓ`. -/
theorem branches_time_closed (C : MembershipCode O) :
    ∃ A e, ∀ N s ℓ, BranchesW.time C N s ℓ ≤ A * (N + s + ℓ + 1) ^ e := by
  obtain ⟨A, e, h⟩ : PolyB (fun p : ℕ × ℕ × ℕ => p.1 + p.2.1 + p.2.2)
      (fun p => BranchesW.time C p.1 p.2.1 p.2.2) := by
    have := triple_fst_polyB; have := triple_snd_polyB; have := triple_thd_polyB; fun_prop
  exact ⟨A, e, fun N s ℓ => h (N, s, ℓ)⟩

/-- **Closed form of the cells of `branches`** (`BranchesW C`). -/
theorem branches_alloc_closed (C : MembershipCode O) :
    ∃ A e, ∀ N s ℓ, BranchesW.alloc C N s ℓ ≤ A * (N + s + ℓ + 1) ^ e := by
  obtain ⟨A, e, h⟩ : PolyB (fun p : ℕ × ℕ × ℕ => p.1 + p.2.1 + p.2.2)
      (fun p => BranchesW.alloc C p.1 p.2.1 p.2.2) := by
    have := triple_fst_polyB; have := triple_snd_polyB; have := triple_thd_polyB; fun_prop
  exact ⟨A, e, fun N s ℓ => h (N, s, ℓ)⟩

/-- `(N + s + ℓ + 1)^e ≤ 2^e 2^{N e} (N + s + 1)^e` for `ℓ ≤ 2^N`. -/
theorem pow_le_of_le_two_pow {N s ℓ : ℕ} (hℓ : ℓ ≤ 2 ^ N) (e : ℕ) :
    (N + s + ℓ + 1) ^ e ≤ 2 ^ e * 2 ^ (N * e) * (N + s + 1) ^ e := by
  obtain ⟨P, hP⟩ : ∃ P, 2 ^ N = P := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, N + s + 1 = Q := ⟨_, rfl⟩
  have hP1 : 1 ≤ P := hP ▸ Nat.one_le_two_pow
  have hQ1 : 1 ≤ Q := by omega
  have h₁ : Q ≤ P * Q := Nat.le_mul_of_pos_left Q hP1
  have h₂ : P ≤ P * Q := Nat.le_mul_of_pos_right P hQ1
  have hb : N + s + ℓ + 1 ≤ 2 * (P * Q) := by omega
  calc (N + s + ℓ + 1) ^ e ≤ (2 * (P * Q)) ^ e := Nat.pow_le_pow_left hb e
    _ = 2 ^ e * 2 ^ (N * e) * (N + s + 1) ^ e := by
      rw [mul_pow, mul_pow, pow_mul, hP, hQ, mul_assoc]

/-- **The time of `branches` is single exponential in the degree**: for `ℓ ≤ 2^N` (the orbit
length, `length_subsetOrbit_le_two_pow`), at most `A 2^{N e} (N + s + 1)^e`. -/
theorem branches_time_closed_exp (C : MembershipCode O) :
    ∃ A e, ∀ N s ℓ, ℓ ≤ 2 ^ N → BranchesW.time C N s ℓ ≤ A * 2 ^ (N * e) * (N + s + 1) ^ e := by
  obtain ⟨A, e, h⟩ := branches_time_closed C
  refine ⟨A * 2 ^ e, e, fun N s ℓ hℓ => (h N s ℓ).trans ?_⟩
  calc A * (N + s + ℓ + 1) ^ e ≤ A * (2 ^ e * 2 ^ (N * e) * (N + s + 1) ^ e) :=
        Nat.mul_le_mul_left A (pow_le_of_le_two_pow hℓ e)
    _ = A * 2 ^ e * 2 ^ (N * e) * (N + s + 1) ^ e := by ring

/-- **The cells of `branches` are single exponential in the degree**: for `ℓ ≤ 2^N`, at most
`A 2^{N e} (N + s + 1)^e`. -/
theorem branches_alloc_closed_exp (C : MembershipCode O) :
    ∃ A e, ∀ N s ℓ, ℓ ≤ 2 ^ N → BranchesW.alloc C N s ℓ ≤ A * 2 ^ (N * e) * (N + s + 1) ^ e := by
  obtain ⟨A, e, h⟩ := branches_alloc_closed C
  refine ⟨A * 2 ^ e, e, fun N s ℓ hℓ => (h N s ℓ).trans ?_⟩
  calc A * (N + s + ℓ + 1) ^ e ≤ A * (2 ^ e * 2 ^ (N * e) * (N + s + 1) ^ e) :=
        Nat.mul_le_mul_left A (pow_le_of_le_two_pow hℓ e)
    _ = A * 2 ^ e * 2 ^ (N * e) * (N + s + 1) ^ e := by ring

/-- **Closed form of the time of `half`** (`HalfW`): polynomial in the degree. -/
theorem half_time_closed : ∃ A e, ∀ N, HalfW.time N ≤ A * (N + 1) ^ e := by
  obtain ⟨A, e, h⟩ := half_time_polyB id_polyB
  exact ⟨A, e, h⟩

/-- **Closed form of the cells of `half`** (`HalfW`). -/
theorem half_alloc_closed : ∃ A e, ∀ N, HalfW.alloc N ≤ A * (N + 1) ^ e := by
  obtain ⟨A, e, h⟩ := half_alloc_polyB id_polyB
  exact ⟨A, e, h⟩

/-- **Closed form of the time of `minOrbit`** (`MinOrbitW`): polynomial in the degree `N` and the
number `s` of generators. -/
theorem minOrbit_time_closed : ∃ A e, ∀ N s, MinOrbitW.time N s ≤ A * (N + s + 1) ^ e := by
  obtain ⟨A, e, h⟩ : PolyB (fun p : ℕ × ℕ => p.1 + p.2) (fun p => MinOrbitW.time p.1 p.2) := by
    have := pair_fst_polyB; have := pair_snd_polyB; fun_prop
  exact ⟨A, e, fun N s => h (N, s)⟩

/-- **Closed form of the cells of `minOrbit`** (`MinOrbitW`): polynomial in the degree. -/
theorem minOrbit_alloc_closed : ∃ A e, ∀ N, MinOrbitW.alloc N ≤ A * (N + 1) ^ e := by
  obtain ⟨A, e, h⟩ := minOrbit_alloc_polyB id_polyB
  exact ⟨A, e, h⟩

/-- **Closed form of the time of `liftLabel`** (`LiftLabelW C`): polynomial in the degree. -/
theorem liftLabel_time_closed (C : MembershipCode O) :
    ∃ A e, ∀ N, LiftLabelW.time C N ≤ A * (N + 1) ^ e := by
  obtain ⟨A, e, h⟩ := liftLabel_time_polyB C id_polyB
  exact ⟨A, e, h⟩

/-- **Closed form of the cells of `liftLabel`** (`LiftLabelW C`). -/
theorem liftLabel_alloc_closed (C : MembershipCode O) :
    ∃ A e, ∀ N, LiftLabelW.alloc C N ≤ A * (N + 1) ^ e := by
  obtain ⟨A, e, h⟩ := liftLabel_alloc_polyB C id_polyB
  exact ⟨A, e, h⟩

/-- **Closed form of the time of `liftRestr`** (`LiftRestrW C`): polynomial in the degree `N` and
the number `s` of generators. -/
theorem liftRestr_time_closed (C : MembershipCode O) :
    ∃ A e, ∀ N s, LiftRestrW.time C N s ≤ A * (N + s + 1) ^ e := by
  obtain ⟨A, e, h⟩ : PolyB (fun p : ℕ × ℕ => p.1 + p.2) (fun p => LiftRestrW.time C p.1 p.2) := by
    have := pair_fst_polyB; have := pair_snd_polyB; fun_prop
  exact ⟨A, e, fun N s => h (N, s)⟩

/-- **Closed form of the cells of `liftRestr`** (`LiftRestrW C`). -/
theorem liftRestr_alloc_closed (C : MembershipCode O) :
    ∃ A e, ∀ N s, LiftRestrW.alloc C N s ≤ A * (N + s + 1) ^ e := by
  obtain ⟨A, e, h⟩ : PolyB (fun p : ℕ × ℕ => p.1 + p.2)
      (fun p => LiftRestrW.alloc C p.1 p.2) := by
    have := pair_fst_polyB; have := pair_snd_polyB; fun_prop
  exact ⟨A, e, fun N s => h (N, s)⟩

/-- **Closed form of the time of `restrEqTest`** (`RestrEqTestW C`): polynomial in the degree `N`
and the number `s` of generators. -/
theorem restrEqTest_time_closed (C : MembershipCode O) :
    ∃ A e, ∀ N s, RestrEqTestW.time C N s ≤ A * (N + s + 1) ^ e := by
  obtain ⟨A, e, h⟩ : PolyB (fun p : ℕ × ℕ => p.1 + p.2)
      (fun p => RestrEqTestW.time C p.1 p.2) := by
    have := pair_fst_polyB; have := pair_snd_polyB; fun_prop
  exact ⟨A, e, fun N s => h (N, s)⟩

/-- **Closed form of the cells of `restrEqTest`** (`RestrEqTestW C`). -/
theorem restrEqTest_alloc_closed (C : MembershipCode O) :
    ∃ A e, ∀ N s, RestrEqTestW.alloc C N s ≤ A * (N + s + 1) ^ e := by
  obtain ⟨A, e, h⟩ : PolyB (fun p : ℕ × ℕ => p.1 + p.2)
      (fun p => RestrEqTestW.alloc C p.1 p.2) := by
    have := pair_fst_polyB; have := pair_snd_polyB; fun_prop
  exact ⟨A, e, fun N s => h (N, s)⟩

/-- **Closed form of the time of `double`** (`DoubleW C`): polynomial in the degree `N` and the
numbers `s₁`, `s₂` of generators of `D`, `T`. -/
theorem double_time_closed (C : MembershipCode O) :
    ∃ A e, ∀ N s₁ s₂, DoubleW.time C N s₁ s₂ ≤ A * (N + s₁ + s₂ + 1) ^ e := by
  obtain ⟨A, e, h⟩ : PolyB (fun p : ℕ × ℕ × ℕ => p.1 + p.2.1 + p.2.2)
      (fun p => DoubleW.time C p.1 p.2.1 p.2.2) := by
    have := triple_fst_polyB; have := triple_snd_polyB; have := triple_thd_polyB; fun_prop
  exact ⟨A, e, fun N s₁ s₂ => h (N, s₁, s₂)⟩

/-- **Closed form of the cells of `double`** (`DoubleW C`). -/
theorem double_alloc_closed (C : MembershipCode O) :
    ∃ A e, ∀ N s₁ s₂, DoubleW.alloc C N s₁ s₂ ≤ A * (N + s₁ + s₂ + 1) ^ e := by
  obtain ⟨A, e, h⟩ : PolyB (fun p : ℕ × ℕ × ℕ => p.1 + p.2.1 + p.2.2)
      (fun p => DoubleW.alloc C p.1 p.2.1 p.2.2) := by
    have := triple_fst_polyB; have := triple_snd_polyB; have := triple_thd_polyB; fun_prop
  exact ⟨A, e, fun N s₁ s₂ => h (N, s₁, s₂)⟩

end ToolClosed

end ShortestVectorLIP.WordRAM.SW19W
