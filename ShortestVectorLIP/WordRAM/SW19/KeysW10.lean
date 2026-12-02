import ShortestVectorLIP.WordRAM.SW19.KeysW9
import ShortestVectorLIP.Cost.PointFilterClosedTailPolyB

/-!
# [SW19] on the word RAM: closed forms of the costs of the keys (M9, W2, part 10)

The cost functions of `WordRAM/SW19/KeysW1.lean` … `KeysW9.lean` are explicit compositions of the
library's cost functions. This file puts them in closed form in the growth class `PolyB` of
`Cost/PolyB.lean` (`f a ≤ A (sz a + 1)^e` for constants `A`, `e`), by the `fun_prop` automation and
the existing `PolyB` lemmas of `RadicalRemovalW.PStabW`, `OrbitTransversalW` and `PruneW`
(`Cost/PointFilterClosedTailPolyB.lean`). For a fixed membership code `C`, every bound is
polynomial in the degree `N`, the number of generators `s` or the tree size `n` of the object; the
permutation entries are single words, so no bit length enters. It proves no numbered statement of
[SW19] or of the paper.

## Main results

* compositional `PolyB` lemmas (`@[fun_prop]`) for every cost function of the stage;
* **`cosetKey_time_closed`, `cosetKey_alloc_closed`**: `∃ A e, ∀ N s,
  CosetKeyW.time C N s ≤ A (N + s + 1)^e` (and the same for the cells);
* **`ser_time_closed`, `ser_alloc_closed`**: `∃ A e, ∀ N n, SerW.time C N n ≤ A (N + n + 1)^e`
  (and the same for the cells), for objects of tree size `n = Keys.objSize X`.
-/

namespace ShortestVectorLIP.WordRAM.SW19W

open ShortestVectorLIP.WordRAM ShortestVectorLIP.WordRAM.RadicalRemovalW

namespace KeysClosed

variable {α : Type*} {sz : SizeFun α}

/-! ### Word lists -/

/-- `LexCmpW.time` is `PolyB`. -/
@[fun_prop]
theorem lexCmp_time_polyB {n : α → ℕ} (hn : PolyB sz n) :
    PolyB sz (fun a => LexCmpW.time (n a)) := by
  unfold LexCmpW.time; fun_prop

/-- `InsertW.time` is `PolyB`. -/
@[fun_prop]
theorem insert_time_polyB {n c : α → ℕ} (hn : PolyB sz n) (hc : PolyB sz c) :
    PolyB sz (fun a => InsertW.time (n a) (c a)) := by
  unfold InsertW.time; fun_prop

/-- `SortDedupW.time` is `PolyB`. -/
@[fun_prop]
theorem sortDedup_time_polyB {n ℓ : α → ℕ} (hn : PolyB sz n) (hℓ : PolyB sz ℓ) :
    PolyB sz (fun a => SortDedupW.time (n a) (ℓ a)) := by
  unfold SortDedupW.time; fun_prop

/-- `SortDedupW.alloc` is `PolyB`. -/
@[fun_prop]
theorem sortDedup_alloc_polyB {n : α → ℕ} (hn : PolyB sz n) :
    PolyB sz (fun a => SortDedupW.alloc (n a)) := by
  unfold SortDedupW.alloc; fun_prop

/-- `ConcatW.time` is `PolyB`. -/
@[fun_prop]
theorem concat_time_polyB {n W : α → ℕ} (hn : PolyB sz n) (hW : PolyB sz W) :
    PolyB sz (fun a => ConcatW.time (n a) (W a)) := by
  unfold ConcatW.time; fun_prop

/-- `ConcatW.alloc` is `PolyB`. -/
@[fun_prop]
theorem concat_alloc_polyB {W : α → ℕ} (hW : PolyB sz W) :
    PolyB sz (fun a => ConcatW.alloc (W a)) := by
  unfold ConcatW.alloc; fun_prop

/-! ### The levels, the greedy search and the codes -/

variable {O : Algorithm.MembershipOracle}

/-- `LevelsW.stepTime` is `PolyB`. -/
@[fun_prop]
theorem levels_stepTime_polyB {C : MembershipCode O} {N s : α → ℕ} (hN : PolyB sz N)
    (hs : PolyB sz s) : PolyB sz (fun a => LevelsW.stepTime C (N a) (s a)) := by
  unfold LevelsW.stepTime; fun_prop

/-- `LevelsW.stepAlloc` is `PolyB`. -/
@[fun_prop]
theorem levels_stepAlloc_polyB {C : MembershipCode O} {N s : α → ℕ} (hN : PolyB sz N)
    (hs : PolyB sz s) : PolyB sz (fun a => LevelsW.stepAlloc C (N a) (s a)) := by
  unfold LevelsW.stepAlloc; fun_prop

/-- `LevelsW.time` is `PolyB`. -/
@[fun_prop]
theorem levels_time_polyB {C : MembershipCode O} {N s : α → ℕ} (hN : PolyB sz N)
    (hs : PolyB sz s) : PolyB sz (fun a => LevelsW.time C (N a) (s a)) := by
  unfold LevelsW.time; fun_prop

/-- `LevelsW.alloc` is `PolyB`. -/
@[fun_prop]
theorem levels_alloc_polyB {C : MembershipCode O} {N s : α → ℕ} (hN : PolyB sz N)
    (hs : PolyB sz s) : PolyB sz (fun a => LevelsW.alloc C (N a) (s a)) := by
  unfold LevelsW.alloc; fun_prop

/-- `FindPtW.time` is `PolyB`. -/
@[fun_prop]
theorem findPt_time_polyB {n : α → ℕ} (hn : PolyB sz n) :
    PolyB sz (fun a => FindPtW.time (n a)) := by
  unfold FindPtW.time; fun_prop

/-- `GreedyW.time` is `PolyB`. -/
@[fun_prop]
theorem greedy_time_polyB {N k : α → ℕ} (hN : PolyB sz N) :
    PolyB sz (fun a => GreedyW.time (N a) (k a)) := by
  unfold GreedyW.time; fun_prop

/-- `GreedyW.alloc` is `PolyB`. -/
@[fun_prop]
theorem greedy_alloc_polyB {N k : α → ℕ} (hN : PolyB sz N) :
    PolyB sz (fun a => GreedyW.alloc (N a) (k a)) := by
  unfold GreedyW.alloc; fun_prop

/-- `EmitLevelW.bodyTime` is `PolyB`. -/
@[fun_prop]
theorem emit_bodyTime_polyB {N : α → ℕ} (hN : PolyB sz N) :
    PolyB sz (fun a => EmitLevelW.bodyTime (N a)) := by
  unfold EmitLevelW.bodyTime; fun_prop

/-- `EmitLevelW.time` is `PolyB`. -/
@[fun_prop]
theorem emit_time_polyB {N : α → ℕ} (hN : PolyB sz N) :
    PolyB sz (fun a => EmitLevelW.time (N a)) := by
  unfold EmitLevelW.time; fun_prop

/-- `EmitLevelW.alloc` is `PolyB`. -/
@[fun_prop]
theorem emit_alloc_polyB {N : α → ℕ} (hN : PolyB sz N) :
    PolyB sz (fun a => EmitLevelW.alloc (N a)) := by
  unfold EmitLevelW.alloc; fun_prop

/-- `CosetKeyW.time` is `PolyB`. -/
@[fun_prop]
theorem cosetKey_time_polyB {C : MembershipCode O} {N s : α → ℕ} (hN : PolyB sz N)
    (hs : PolyB sz s) : PolyB sz (fun a => CosetKeyW.time C (N a) (s a)) := by
  unfold CosetKeyW.time; fun_prop

/-- `CosetKeyW.alloc` is `PolyB`. -/
@[fun_prop]
theorem cosetKey_alloc_polyB {C : MembershipCode O} {N s : α → ℕ} (hN : PolyB sz N)
    (hs : PolyB sz s) : PolyB sz (fun a => CosetKeyW.alloc C (N a) (s a)) := by
  unfold CosetKeyW.alloc; fun_prop

/-! ### The serialization -/

/-- `SerTrans.keyBound` is `PolyB`. -/
@[fun_prop]
theorem keyBound_polyB {N : α → ℕ} (hN : PolyB sz N) :
    PolyB sz (fun a => SerTrans.keyBound (N a)) := by
  unfold SerTrans.keyBound; fun_prop

/-- `SerW.serBound` is `PolyB`. -/
@[fun_prop]
theorem serBound_polyB {N n : α → ℕ} (hN : PolyB sz N) (hn : PolyB sz n) :
    PolyB sz (fun a => SerW.serBound (N a) (n a)) := by
  unfold SerW.serBound; fun_prop

/-- `SerW.startBound` is `PolyB`. -/
@[fun_prop]
theorem startBound_polyB {C : MembershipCode O} {N n : α → ℕ} (hN : PolyB sz N)
    (hn : PolyB sz n) : PolyB sz (fun a => SerW.startBound C (N a) (n a)) := by
  unfold SerW.startBound; fun_prop

/-- `SerW.resumeBound` is `PolyB`. -/
@[fun_prop]
theorem resumeBound_polyB {N n : α → ℕ} (hN : PolyB sz N) (hn : PolyB sz n) :
    PolyB sz (fun a => SerW.resumeBound (N a) (n a)) := by
  unfold SerW.resumeBound; fun_prop

/-- `SerW.transBound` is `PolyB`. -/
@[fun_prop]
theorem transBound_polyB {C : MembershipCode O} {N n : α → ℕ} (hN : PolyB sz N)
    (hn : PolyB sz n) : PolyB sz (fun a => SerW.transBound C (N a) (n a)) := by
  unfold SerW.transBound; fun_prop

/-- `SerW.time` is `PolyB`. -/
@[fun_prop]
theorem ser_time_polyB {C : MembershipCode O} {N n : α → ℕ} (hN : PolyB sz N)
    (hn : PolyB sz n) : PolyB sz (fun a => SerW.time C (N a) (n a)) := by
  unfold SerW.time; fun_prop

/-- `SerW.alloc` is `PolyB`. -/
@[fun_prop]
theorem ser_alloc_polyB {C : MembershipCode O} {N n : α → ℕ} (hN : PolyB sz N)
    (hn : PolyB sz n) : PolyB sz (fun a => SerW.alloc C (N a) (n a)) := by
  unfold SerW.alloc; fun_prop

/-! ### The closed forms -/

/-- The first coordinate is bounded by the size `p.1 + p.2`. -/
theorem fst_polyB : PolyB (fun p : ℕ × ℕ => p.1 + p.2) (fun p => p.1) :=
  PolyB.of_le_size fun _ => Nat.le_add_right _ _

/-- The second coordinate is bounded by the size `p.1 + p.2`. -/
theorem snd_polyB : PolyB (fun p : ℕ × ℕ => p.1 + p.2) (fun p => p.2) :=
  PolyB.of_le_size fun _ => Nat.le_add_left _ _

/-- **Closed form of the time of `CosetKeyW C`**: polynomial in the degree and the number of
generators. -/
theorem cosetKey_time_closed (C : MembershipCode O) :
    ∃ A e, ∀ N s, CosetKeyW.time C N s ≤ A * (N + s + 1) ^ e := by
  obtain ⟨A, e, h⟩ : PolyB (fun p : ℕ × ℕ => p.1 + p.2) (fun p => CosetKeyW.time C p.1 p.2) := by
    have := fst_polyB; have := snd_polyB; fun_prop
  exact ⟨A, e, fun N s => h (N, s)⟩

/-- **Closed form of the cells of `CosetKeyW C`**: polynomial in the degree and the number of
generators. -/
theorem cosetKey_alloc_closed (C : MembershipCode O) :
    ∃ A e, ∀ N s, CosetKeyW.alloc C N s ≤ A * (N + s + 1) ^ e := by
  obtain ⟨A, e, h⟩ : PolyB (fun p : ℕ × ℕ => p.1 + p.2) (fun p => CosetKeyW.alloc C p.1 p.2) := by
    have := fst_polyB; have := snd_polyB; fun_prop
  exact ⟨A, e, fun N s => h (N, s)⟩

/-- **Closed form of the time of `SerW C`**: polynomial in the degree and the tree size of the
object. -/
theorem ser_time_closed (C : MembershipCode O) :
    ∃ A e, ∀ N n, SerW.time C N n ≤ A * (N + n + 1) ^ e := by
  obtain ⟨A, e, h⟩ : PolyB (fun p : ℕ × ℕ => p.1 + p.2) (fun p => SerW.time C p.1 p.2) := by
    have := fst_polyB; have := snd_polyB; fun_prop
  exact ⟨A, e, fun N n => h (N, n)⟩

/-- **Closed form of the cells of `SerW C`**: polynomial in the degree and the tree size of the
object. -/
theorem ser_alloc_closed (C : MembershipCode O) :
    ∃ A e, ∀ N n, SerW.alloc C N n ≤ A * (N + n + 1) ^ e := by
  obtain ⟨A, e, h⟩ : PolyB (fun p : ℕ × ℕ => p.1 + p.2) (fun p => SerW.alloc C p.1 p.2) := by
    have := fst_polyB; have := snd_polyB; fun_prop
  exact ⟨A, e, fun N n => h (N, n)⟩

end KeysClosed

end ShortestVectorLIP.WordRAM.SW19W
