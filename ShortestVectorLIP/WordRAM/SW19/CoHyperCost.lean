import ShortestVectorLIP.WordRAM.SW19.CoHyperTrans
import ShortestVectorLIP.WordRAM.SW19.CoSetCostR
import ShortestVectorLIP.WordRAM.SW19.CoDiag6

/-!
# [SW19, Lemma 12] on the word RAM: closed forms of the costs of CL_Hyper (M9, W4)

The costs of the transitions of CL_Hyper (`HyperW.startCost`, `HyperW.hyperResumeTime`, the builder
`hyperObjW`) are explicit compositions of the library's cost functions. This file puts the first
transition, the resumptions of kinds `0`–`2`, and the builder in closed form in the growth class
`PolyB` (`Cost/PolyB.lean`), by `fun_prop`, in the style of `WordRAM/SW19/CoIntCost.lean`. The
resumption of kind `3` is one resumption of the branch loop (`hyperTrans_resumeTime_branch`,
bounded by `WordRAM/SW19/CoBranchCost.lean` with the closed form of the builder). It proves no
numbered statement of [SW19] or of the paper.

## Main results

* **`hyperStart_cost_closed`**: `∃ A e, ∀ N s t ℓ, startCost C N s t ℓ ≤ A (N + s + t + ℓ + 1)^e`
  (`s` generators of `Δρ`, `t = |K|`, `ℓ` branches);
* **`hyperResume_simple_closed`**: the resumptions of the kinds `0`, `1`, `2` are at most
  `A (N + 1)^e`;
* **`hyperObj_time_closed`**, **`hyperObj_alloc_closed`**: the builder of the branch loop on
  `(x, Δρ)` is at most `A (N + |K| + hyperGens K + |D.2| + 1)^e`.
-/

namespace ShortestVectorLIP.WordRAM.SW19W

open ShortestVectorLIP.WordRAM

namespace HyperClosed

variable {O : Algorithm.MembershipOracle} {α : Type*} {sz : SizeFun α}

/-! ### `PolyB` lemmas -/

@[fun_prop]
theorem hyperSplit_time_polyB {N : α → ℕ} (hN : PolyB sz N) :
    PolyB sz (fun a => HyperSplitW.time (N a)) := by
  unfold HyperSplitW.time; fun_prop

@[fun_prop]
theorem hyperSplit_alloc_polyB {N : α → ℕ} (hN : PolyB sz N) :
    PolyB sz (fun a => HyperSplitW.alloc (N a)) := by
  unfold HyperSplitW.alloc; fun_prop

@[fun_prop]
theorem hyperBundles_time_polyB {n ℓ : α → ℕ} (hn : PolyB sz n) (hℓ : PolyB sz ℓ) :
    PolyB sz (fun a => CoSet.BundlesW.time (n a) (ℓ a)) := by
  unfold CoSet.BundlesW.time CoSet.RepW.time CoSet.RepTestW.time; fun_prop

@[fun_prop]
theorem hyperBundles_alloc_polyB {n : α → ℕ} (hn : PolyB sz n) :
    PolyB sz (fun a => CoSet.BundlesW.alloc (n a)) := by
  unfold CoSet.BundlesW.alloc CoSet.RepW.alloc; fun_prop

@[fun_prop]
theorem hyperEmb_time_polyB {N t g : α → ℕ} (hN : PolyB sz N) (ht : PolyB sz t)
    (hg : PolyB sz g) : PolyB sz (fun a => HyperEmbW.time (N a) (t a) (g a)) := by
  unfold HyperEmbW.time HyperEmbW.edgeTime; fun_prop

@[fun_prop]
theorem hyperEmb_alloc_polyB {N t g : α → ℕ} (hN : PolyB sz N) (ht : PolyB sz t)
    (hg : PolyB sz g) : PolyB sz (fun a => HyperEmbW.alloc (N a) (t a) (g a)) := by
  unfold HyperEmbW.alloc HyperEmbW.edgeAlloc; fun_prop

@[fun_prop]
theorem hyperLoad_time_polyB {N : α → ℕ} (hN : PolyB sz N) :
    PolyB sz (fun a => HyperW.loadTime (N a)) := by
  unfold HyperW.loadTime; fun_prop

@[fun_prop]
theorem hyperLoad_alloc_polyB {N : α → ℕ} (hN : PolyB sz N) :
    PolyB sz (fun a => HyperW.loadAlloc (N a)) := by
  unfold HyperW.loadAlloc; fun_prop

/-- The cost (instructions plus cells) of `loadCode` is `PolyB`. Not a `fun_prop` lemma: its
conclusion is a sum, so `fun_prop` would try it on every sum (the two lemmas above cover it). -/
theorem hyperLoad_cost_polyB {N : α → ℕ} (hN : PolyB sz N) :
    PolyB sz (fun a => HyperW.loadTime (N a) + HyperW.loadAlloc (N a)) := by
  fun_prop

@[fun_prop]
theorem hyperBase_time_polyB (C : MembershipCode O) {N t : α → ℕ} (hN : PolyB sz N)
    (ht : PolyB sz t) : PolyB sz (fun a => HyperW.baseTime C (N a) (t a)) := by
  unfold HyperW.baseTime HyperW.baseStepTime; fun_prop

@[fun_prop]
theorem hyperBase_alloc_polyB (C : MembershipCode O) {N t : α → ℕ} (hN : PolyB sz N)
    (ht : PolyB sz t) : PolyB sz (fun a => HyperW.baseAlloc C (N a) (t a)) := by
  unfold HyperW.baseAlloc HyperW.baseStepAlloc; fun_prop

@[fun_prop]
theorem hyperBig_time_polyB (C : MembershipCode O) {N s t ℓ : α → ℕ} (hN : PolyB sz N)
    (hs : PolyB sz s) (ht : PolyB sz t) (hℓ : PolyB sz ℓ) :
    PolyB sz (fun a => HyperW.bigTime C (N a) (s a) (t a) (ℓ a)) := by
  unfold HyperW.bigTime HyperW.orbTime HyperW.transTime HyperW.intransTime HyperW.keysTime
  fun_prop

@[fun_prop]
theorem hyperBig_alloc_polyB (C : MembershipCode O) {N s t ℓ : α → ℕ} (hN : PolyB sz N)
    (hs : PolyB sz s) (ht : PolyB sz t) (hℓ : PolyB sz ℓ) :
    PolyB sz (fun a => HyperW.bigAlloc C (N a) (s a) (t a) (ℓ a)) := by
  unfold HyperW.bigAlloc HyperW.orbAlloc HyperW.transAlloc HyperW.intransAlloc HyperW.keysAlloc
  fun_prop

@[fun_prop]
theorem hyperStart_cost_polyB (C : MembershipCode O) {N s t ℓ : α → ℕ} (hN : PolyB sz N)
    (hs : PolyB sz s) (ht : PolyB sz t) (hℓ : PolyB sz ℓ) :
    PolyB sz (fun a => HyperW.startCost C (N a) (s a) (t a) (ℓ a)) := by
  unfold HyperW.startCost HyperW.startTimeOf HyperW.startAllocOf HyperW.loadTime
    HyperW.loadAlloc HyperW.emptyTime HyperW.emptyAlloc
  fun_prop

/-! ### Closed forms -/

/-- The first coordinate of a quadruple is bounded by its size. -/
theorem quad_fst_polyB :
    PolyB (fun p : ℕ × ℕ × ℕ × ℕ => p.1 + p.2.1 + p.2.2.1 + p.2.2.2) (fun p => p.1) :=
  PolyB.of_le_size fun _ => by omega

/-- The second coordinate of a quadruple is bounded by its size. -/
theorem quad_snd_polyB :
    PolyB (fun p : ℕ × ℕ × ℕ × ℕ => p.1 + p.2.1 + p.2.2.1 + p.2.2.2) (fun p => p.2.1) :=
  PolyB.of_le_size fun _ => by omega

/-- The third coordinate of a quadruple is bounded by its size. -/
theorem quad_thd_polyB :
    PolyB (fun p : ℕ × ℕ × ℕ × ℕ => p.1 + p.2.1 + p.2.2.1 + p.2.2.2) (fun p => p.2.2.1) :=
  PolyB.of_le_size fun _ => by omega

/-- The fourth coordinate of a quadruple is bounded by its size. -/
theorem quad_fth_polyB :
    PolyB (fun p : ℕ × ℕ × ℕ × ℕ => p.1 + p.2.1 + p.2.2.1 + p.2.2.2) (fun p => p.2.2.2) :=
  PolyB.of_le_size fun _ => by omega

/-- **Closed form of the first transition of CL_Hyper**: polynomial in the degree `N`, the number
`s` of generators of `Δρ`, the number `t` of hyperedges and the number `ℓ` of branches (for a fixed
membership code `C`). -/
theorem hyperStart_cost_closed (C : MembershipCode O) :
    ∃ A e, ∀ N s t ℓ, HyperW.startCost C N s t ℓ ≤ A * (N + s + t + ℓ + 1) ^ e := by
  obtain ⟨A, e, h⟩ : PolyB (fun p : ℕ × ℕ × ℕ × ℕ => p.1 + p.2.1 + p.2.2.1 + p.2.2.2)
      (fun p => HyperW.startCost C p.1 p.2.1 p.2.2.1 p.2.2.2) := by
    have := quad_fst_polyB; have := quad_snd_polyB; have := quad_thd_polyB
    have := quad_fth_polyB; fun_prop
  exact ⟨A, e, fun N s t ℓ => h (N, s, t, ℓ)⟩

/-- **Closed form of the resumptions of the kinds `0`, `1`, `2`**: polynomial in the degree. -/
theorem hyperResume_simple_closed (C : MembershipCode O) :
    ∃ A e, ∀ (N : ℕ) (rest : List (Algorithm.SW19.LCoset N))
      (rest' : List (Algorithm.SW19.HyperInst N)) (a : Algorithm.SW19.Ans),
      HyperW.hyperResumeTime C (.final N) a ≤ A * (N + 1) ^ e ∧
      HyperW.hyperResumeTime C (.iterInt N rest) a ≤ A * (N + 1) ^ e ∧
      HyperW.hyperResumeTime C (.iterHyp N rest') a ≤ A * (N + 1) ^ e := by
  obtain ⟨A, e, h⟩ : PolyB (fun p : ℕ × ℕ => p.1 + p.2) (fun p => HyperW.iterTime p.1 +
      HyperW.iterAlloc p.1 + (HyperW.finalTime p.1 + HyperW.finalAlloc p.1) + 20) := by
    have := ToolClosed.pair_fst_polyB
    unfold HyperW.iterTime HyperW.iterAlloc HyperW.finalTime HyperW.finalAlloc; fun_prop
  refine ⟨A, e, fun N rest rest' a => ⟨?_, ?_, ?_⟩⟩ <;>
  · refine le_trans ?_ (h (N, 0))
    simp only [HyperW.hyperResumeTime]
    omega

/-- **Closed form of the time of the builder** `hyperObjW` on `(x, Δρ)`. -/
theorem hyperObj_time_closed :
    ∃ A e, ∀ (N : ℕ) (x : Algorithm.SW19.HyperInst N) (D : Algorithm.SW19.LCoset N),
      hyperObjW.time (.hyper N x D) ≤
        A * (N + x.K.length + hyperGens x.K + D.2.length + 1) ^ e := by
  obtain ⟨A, e, h⟩ : PolyB (fun p : ℕ × ℕ × ℕ × ℕ => p.1 + p.2.1 + p.2.2.1 + p.2.2.2)
      (fun p => HyperEmbW.time p.1 p.2.1 p.2.2.1 + HyperRelCosetW.time p.1 p.2.2.2 + 40) := by
    have := quad_fst_polyB; have := quad_snd_polyB; have := quad_thd_polyB
    have := quad_fth_polyB; fun_prop
  exact ⟨A, e, fun N x D => h (N, x.K.length, hyperGens x.K, D.2.length)⟩

/-- **Closed form of the cells of the builder** `hyperObjW` on `(x, Δρ)`. -/
theorem hyperObj_alloc_closed :
    ∃ A e, ∀ (N : ℕ) (x : Algorithm.SW19.HyperInst N) (D : Algorithm.SW19.LCoset N),
      hyperObjW.alloc (.hyper N x D) ≤
        A * (N + x.K.length + hyperGens x.K + D.2.length + 1) ^ e := by
  obtain ⟨A, e, h⟩ : PolyB (fun p : ℕ × ℕ × ℕ × ℕ => p.1 + p.2.1 + p.2.2.1 + p.2.2.2)
      (fun p => HyperEmbW.alloc p.1 p.2.1 p.2.2.1 + HyperRelCosetW.alloc p.1 p.2.2.2 + 4) := by
    have := quad_fst_polyB; have := quad_snd_polyB; have := quad_thd_polyB
    have := quad_fth_polyB; fun_prop
  exact ⟨A, e, fun N x D => h (N, x.K.length, hyperGens x.K, D.2.length)⟩

end HyperClosed

end ShortestVectorLIP.WordRAM.SW19W
