import ShortestVectorLIP.WordRAM.SW19.CoRelabel3
import ShortestVectorLIP.WordRAM.SW19.KeysW10

/-!
# [SW19] on the word RAM: closed forms of the relabeling (M9, W6)

The costs of `HyperRelCosetW` (the relabeled coset node) and of `RelabelObjW` (the relabeling of a
stored object, `WordRAM/SW19/CoRelabel3.lean`) in the growth class `PolyB` of `Cost/PolyB.lean`, by
the `fun_prop` automation. It proves no numbered statement of [SW19] or of the paper.

## Main results

* `@[fun_prop]` lemmas `relabel_relCoset_time_polyB`, `relabel_relCoset_alloc_polyB`,
  `relabel_time_polyB`, `relabel_alloc_polyB`;
* **`relabel_time_closed`, `relabel_alloc_closed`**: `∃ A e, ∀ N n, RelabelObjW.time N n ≤
  A (N + n + 1)^e` (and the same for the cells), for objects of tree size `n = Keys.objSize X`
  (which counts the generators of the cosets of `X`).
-/

namespace ShortestVectorLIP.WordRAM.SW19W

open ShortestVectorLIP.WordRAM ShortestVectorLIP.WordRAM.RadicalRemovalW

namespace RelabelClosed

variable {α : Type*} {sz : SizeFun α}

/-- `HyperRelCosetW.time` is `PolyB`. -/
@[fun_prop]
theorem relabel_relCoset_time_polyB {N s : α → ℕ} (hN : PolyB sz N) (hs : PolyB sz s) :
    PolyB sz (fun a => HyperRelCosetW.time (N a) (s a)) := by
  unfold HyperRelCosetW.time PermInv.time PermMul.time ConjGensW.time; fun_prop

/-- `HyperRelCosetW.alloc` is `PolyB`. -/
@[fun_prop]
theorem relabel_relCoset_alloc_polyB {N s : α → ℕ} (hN : PolyB sz N) (hs : PolyB sz s) :
    PolyB sz (fun a => HyperRelCosetW.alloc (N a) (s a)) := by
  unfold HyperRelCosetW.alloc PermInv.alloc PermMul.alloc ConjGensW.alloc; fun_prop

/-- `RelabelObjW.time` is `PolyB`. -/
@[fun_prop]
theorem relabel_time_polyB {N n : α → ℕ} (hN : PolyB sz N) (hn : PolyB sz n) :
    PolyB sz (fun a => RelabelObjW.time (N a) (n a)) := by
  unfold RelabelObjW.time RelabelObjW.transBound RelabelObjW.startBound RelabelObjW.resumeBound
  fun_prop

/-- `RelabelObjW.alloc` is `PolyB`. -/
@[fun_prop]
theorem relabel_alloc_polyB {N n : α → ℕ} (hN : PolyB sz N) (hn : PolyB sz n) :
    PolyB sz (fun a => RelabelObjW.alloc (N a) (n a)) := by
  unfold RelabelObjW.alloc RelabelObjW.transBound RelabelObjW.startBound RelabelObjW.resumeBound
  fun_prop

/-- **Closed form of the instructions of `RelabelObjW`**: polynomial in the degree and the tree
size of the object. -/
theorem relabel_time_closed : ∃ A e, ∀ N n, RelabelObjW.time N n ≤ A * (N + n + 1) ^ e := by
  obtain ⟨A, e, h⟩ : PolyB (fun p : ℕ × ℕ => p.1 + p.2) (fun p => RelabelObjW.time p.1 p.2) := by
    have := KeysClosed.fst_polyB; have := KeysClosed.snd_polyB; fun_prop
  exact ⟨A, e, fun N n => h (N, n)⟩

/-- **Closed form of the cells of `RelabelObjW`**: polynomial in the degree and the tree size of
the object. -/
theorem relabel_alloc_closed : ∃ A e, ∀ N n, RelabelObjW.alloc N n ≤ A * (N + n + 1) ^ e := by
  obtain ⟨A, e, h⟩ : PolyB (fun p : ℕ × ℕ => p.1 + p.2) (fun p => RelabelObjW.alloc p.1 p.2) := by
    have := KeysClosed.fst_polyB; have := KeysClosed.snd_polyB; fun_prop
  exact ⟨A, e, fun N n => h (N, n)⟩

end RelabelClosed

end ShortestVectorLIP.WordRAM.SW19W
