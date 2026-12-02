import ShortestVectorLIP.WordRAM.SW19.CoSetResume
import ShortestVectorLIP.WordRAM.SW19.CoIntCost
import ShortestVectorLIP.WordRAM.SW19.CoRelabelCost
import ShortestVectorLIP.WordRAM.SW19.CoBranchCost

/-!
# [SW19, Lemma 15] on the word RAM: closed forms of the resumption of CL_Set (M9, W5)

The costs of the resumptions of the collections of CL_Set (`CollectResumeW.time4`, `alloc4`,
`time5`, `alloc5`; `WordRAM/SW19/CoSetCollect2.lean`) and of the iterated instances
(`IterResumeW.time`, `alloc`) are explicit compositions of library cost functions (`AnsGetW`,
`SetEmbW`, `SerW`, `SortDedupW`, `ClassBlocksW`, `IterStepW`). This file proves their `PolyB`
lemmas (`Cost/PolyB.lean`, by `fun_prop`, in the style of `WordRAM/SW19/CoIntCost.lean`) and closed
forms. For a fixed membership code `C`, the bounds are polynomial in the degree `N`, the number `n`
of bundles, and the largest number of pairs `tm`, of generators `gm` and object size `nm` of the
bundle instances; the permutation entries are single words, so no bit length enters. It proves no
numbered statement of [SW19] or of the paper.

## Main results

* `@[fun_prop]` `PolyB` lemmas for `HyperRelVSetW`, `SetEmbW`, `BlockW`, `ClassBlocksW`,
  `OrdClassesW`, `keyTime`, `keyAlloc`, `preTime`, `preAlloc`, `finTime4/5`, `finAlloc4/5`, `tR`,
  `IterResumeW`;
* `collectCostOf C N n tm gm nm` (instructions and cells of one resumption of kind `4` or `5`),
  `collectCostOf_mono`, **`collectCost_closed`**: `≤ A (N + n + tm + gm + nm + 1)^e`;
* **`resumeCost_eqMix_le`, `resumeCost_ne_le`**: `SetResumeW.resumeCost C s a` on the states of
  kinds `4`, `5` is at most `collectCostOf` of the parameters of the state;
* `instMax_le`, `sublist_of_mem_bundles`, `setGens_le_of_sublist`, **`bundle_params_le`**: the
  parameters `tm`, `gm`, `nm` of the bundle instances of a state are at most `|L|`, `setGens L` and any
  object-size bound for the instances `⟨b, A', C'⟩`, `b` a sublist of `L`;
* **`resumeCost_iter_le`**, `iterCost_closed`: on the iterated states it is at most
  `A (N + 1)^e`; `resumeCost_trans_eq`: on the transitive states it is the branch loop's
  `BranchCost.resumeTimeOf + resumeAllocOf` with the builder `setObjW` (for
  `BranchCost.resume_time_le`, `resume_alloc_le`), with `setObj_time_closed`, `setObj_alloc_closed`
  for the builder.
-/

namespace ShortestVectorLIP.WordRAM.SW19W

open ShortestVectorLIP.WordRAM ShortestVectorLIP.WordRAM.RadicalRemovalW Algorithm Algorithm.SW19

namespace CoSet

namespace SetCostR

variable {O : MembershipOracle} {α : Type*} {sz : SizeFun α}

/-! ### `PolyB` lemmas -/

/-- `HyperRelVSetW.time` is `PolyB`. -/
@[fun_prop]
theorem relVSet_time_polyB {N : α → ℕ} (hN : PolyB sz N) :
    PolyB sz (fun a => HyperRelVSetW.time (N a)) := by
  unfold HyperRelVSetW.time; fun_prop

/-- `HyperRelVSetW.alloc` is `PolyB`. -/
@[fun_prop]
theorem relVSet_alloc_polyB {N : α → ℕ} (hN : PolyB sz N) :
    PolyB sz (fun a => HyperRelVSetW.alloc (N a)) := by
  unfold HyperRelVSetW.alloc; fun_prop

/-- `SetEmbW.time` is `PolyB`. -/
@[fun_prop]
theorem setEmb_time_polyB {N t g : α → ℕ} (hN : PolyB sz N) (ht : PolyB sz t) (hg : PolyB sz g) :
    PolyB sz (fun a => SetEmbW.time (N a) (t a) (g a)) := by
  unfold SetEmbW.time SetEmbW.edgeTime; fun_prop

/-- `SetEmbW.alloc` is `PolyB`. -/
@[fun_prop]
theorem setEmb_alloc_polyB {N t g : α → ℕ} (hN : PolyB sz N) (ht : PolyB sz t)
    (hg : PolyB sz g) : PolyB sz (fun a => SetEmbW.alloc (N a) (t a) (g a)) := by
  unfold SetEmbW.alloc SetEmbW.edgeAlloc; fun_prop

/-- `BlockW.time` is `PolyB`. -/
@[fun_prop]
theorem block_time_polyB {n ℓ : α → ℕ} (hn : PolyB sz n) (hℓ : PolyB sz ℓ) :
    PolyB sz (fun a => BlockW.time (n a) (ℓ a)) := by
  unfold BlockW.time; fun_prop

/-- `ClassBlocksW.time` is `PolyB`. -/
@[fun_prop]
theorem classBlocks_time_polyB {c n ℓ : α → ℕ} (hc : PolyB sz c) (hn : PolyB sz n)
    (hℓ : PolyB sz ℓ) : PolyB sz (fun a => ClassBlocksW.time (c a) (n a) (ℓ a)) := by
  unfold ClassBlocksW.time; fun_prop

/-- `ClassBlocksW.alloc` is `PolyB`. -/
@[fun_prop]
theorem classBlocks_alloc_polyB {c n : α → ℕ} (hc : PolyB sz c) (hn : PolyB sz n) :
    PolyB sz (fun a => ClassBlocksW.alloc (c a) (n a)) := by
  unfold ClassBlocksW.alloc; fun_prop

/-- `OrdClassesW.time` is `PolyB`. -/
@[fun_prop]
theorem ordClasses_time_polyB {n ℓ : α → ℕ} (hn : PolyB sz n) (hℓ : PolyB sz ℓ) :
    PolyB sz (fun a => OrdClassesW.time (n a) (ℓ a)) := by
  unfold OrdClassesW.time; fun_prop

/-- `OrdClassesW.alloc` is `PolyB`. -/
@[fun_prop]
theorem ordClasses_alloc_polyB {n : α → ℕ} (hn : PolyB sz n) :
    PolyB sz (fun a => OrdClassesW.alloc (n a)) := by
  unfold OrdClassesW.alloc; fun_prop

/-- `CollectResumeW.keyTime` is `PolyB`. -/
@[fun_prop]
theorem keyTime_polyB (C : MembershipCode O) {N tm gm nm : α → ℕ} (hN : PolyB sz N)
    (h₁ : PolyB sz tm) (h₂ : PolyB sz gm) (h₃ : PolyB sz nm) :
    PolyB sz (fun a => CollectResumeW.keyTime C (N a) (tm a) (gm a) (nm a)) := by
  unfold CollectResumeW.keyTime; fun_prop

/-- `CollectResumeW.keyAlloc` is `PolyB`. -/
@[fun_prop]
theorem keyAlloc_polyB (C : MembershipCode O) {N tm gm nm : α → ℕ} (hN : PolyB sz N)
    (h₁ : PolyB sz tm) (h₂ : PolyB sz gm) (h₃ : PolyB sz nm) :
    PolyB sz (fun a => CollectResumeW.keyAlloc C (N a) (tm a) (gm a) (nm a)) := by
  unfold CollectResumeW.keyAlloc; fun_prop

/-- `CollectResumeW.preTime` is `PolyB`. -/
@[fun_prop]
theorem preTime_polyB (C : MembershipCode O) {N n tm gm nm : α → ℕ} (hN : PolyB sz N)
    (hn : PolyB sz n) (h₁ : PolyB sz tm) (h₂ : PolyB sz gm) (h₃ : PolyB sz nm) :
    PolyB sz (fun a => CollectResumeW.preTime C (N a) (n a) (tm a) (gm a) (nm a)) := by
  unfold CollectResumeW.preTime; fun_prop

/-- `CollectResumeW.preAlloc` is `PolyB`. -/
@[fun_prop]
theorem preAlloc_polyB (C : MembershipCode O) {N n tm gm nm : α → ℕ} (hN : PolyB sz N)
    (hn : PolyB sz n) (h₁ : PolyB sz tm) (h₂ : PolyB sz gm) (h₃ : PolyB sz nm) :
    PolyB sz (fun a => CollectResumeW.preAlloc C (N a) (n a) (tm a) (gm a) (nm a)) := by
  unfold CollectResumeW.preAlloc; fun_prop

/-- `CollectResumeW.finTime4` is `PolyB`. -/
@[fun_prop]
theorem finTime4_polyB (C : MembershipCode O) {N n tm gm nm : α → ℕ} (hN : PolyB sz N)
    (hn : PolyB sz n) (h₁ : PolyB sz tm) (h₂ : PolyB sz gm) (h₃ : PolyB sz nm) :
    PolyB sz (fun a => CollectResumeW.finTime4 C (N a) (n a) (tm a) (gm a) (nm a)) := by
  unfold CollectResumeW.finTime4 IterStepW.time; fun_prop

/-- `CollectResumeW.finAlloc4` is `PolyB`. -/
@[fun_prop]
theorem finAlloc4_polyB (C : MembershipCode O) {N n tm gm nm : α → ℕ} (hN : PolyB sz N)
    (hn : PolyB sz n) (h₁ : PolyB sz tm) (h₂ : PolyB sz gm) (h₃ : PolyB sz nm) :
    PolyB sz (fun a => CollectResumeW.finAlloc4 C (N a) (n a) (tm a) (gm a) (nm a)) := by
  unfold CollectResumeW.finAlloc4 IterStepW.alloc; fun_prop

/-- `CollectResumeW.finTime5` is `PolyB`. -/
@[fun_prop]
theorem finTime5_polyB (C : MembershipCode O) {N n tm gm nm : α → ℕ} (hN : PolyB sz N)
    (hn : PolyB sz n) (h₁ : PolyB sz tm) (h₂ : PolyB sz gm) (h₃ : PolyB sz nm) :
    PolyB sz (fun a => CollectResumeW.finTime5 C (N a) (n a) (tm a) (gm a) (nm a)) := by
  unfold CollectResumeW.finTime5 IterStepW.time; fun_prop

/-- `CollectResumeW.finAlloc5` is `PolyB`. -/
@[fun_prop]
theorem finAlloc5_polyB (C : MembershipCode O) {N n tm gm nm : α → ℕ} (hN : PolyB sz N)
    (hn : PolyB sz n) (h₁ : PolyB sz tm) (h₂ : PolyB sz gm) (h₃ : PolyB sz nm) :
    PolyB sz (fun a => CollectResumeW.finAlloc5 C (N a) (n a) (tm a) (gm a) (nm a)) := by
  unfold CollectResumeW.finAlloc5 IterStepW.alloc; fun_prop

/-- `CollectResumeW.tR` is `PolyB`. -/
@[fun_prop]
theorem tR_polyB {N : α → ℕ} (hN : PolyB sz N) : PolyB sz (fun a => CollectResumeW.tR (N a)) := by
  unfold CollectResumeW.tR; fun_prop

/-- `IterResumeW.time` is `PolyB`. -/
@[fun_prop]
theorem iterResume_time_polyB {N : α → ℕ} (hN : PolyB sz N) :
    PolyB sz (fun a => IterResumeW.time (N a)) := by
  unfold IterResumeW.time IterStepW.time; fun_prop

/-- `IterResumeW.alloc` is `PolyB`. -/
@[fun_prop]
theorem iterResume_alloc_polyB {N : α → ℕ} (hN : PolyB sz N) :
    PolyB sz (fun a => IterResumeW.alloc (N a)) := by
  unfold IterResumeW.alloc IterStepW.alloc; fun_prop

/-! ### The cost of a resumption of a collection -/

/-- **The bound on one resumption of a collection** (kinds `4` and `5`, instructions and cells): the
degree `N`, `n` bundles, at most `tm` pairs, `gm` generators and object size `nm` per bundle
instance. -/
def collectCostOf (C : MembershipCode O) (N n tm gm nm : ℕ) : ℕ :=
  (CollectResumeW.tR N + 10 + CollectResumeW.tNext + CollectResumeW.finTime5 C N n tm gm nm) +
    (AnsGetW.alloc N + 2 + 15 + CollectResumeW.finAlloc5 C N n tm gm nm) + 30

theorem collectCostOf_mono (C : MembershipCode O) (N : ℕ) {n n' tm tm' gm gm' nm nm' : ℕ}
    (h₀ : n ≤ n') (h₁ : tm ≤ tm') (h₂ : gm ≤ gm') (h₃ : nm ≤ nm') :
    collectCostOf C N n tm gm nm ≤ collectCostOf C N n' tm' gm' nm' := by
  unfold collectCostOf CollectResumeW.finTime5 CollectResumeW.finAlloc5
  have := CollectResumeW.preTime_mono C N h₀ h₁ h₂ h₃
  have := CollectResumeW.preAlloc_mono C N h₀ h₁ h₂ h₃
  omega

/-- The size of five parameters. -/
abbrev sz5 : SizeFun (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  fun p => p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2

theorem sz5_p1 : PolyB sz5 (fun p => p.1) := PolyB.of_le_size fun _ => by dsimp only [sz5]; omega
theorem sz5_p2 : PolyB sz5 (fun p => p.2.1) := PolyB.of_le_size fun _ => by dsimp only [sz5]; omega
theorem sz5_p3 : PolyB sz5 (fun p => p.2.2.1) := PolyB.of_le_size fun _ => by dsimp only [sz5]; omega
theorem sz5_p4 : PolyB sz5 (fun p => p.2.2.2.1) := PolyB.of_le_size fun _ => by dsimp only [sz5]; omega
theorem sz5_p5 : PolyB sz5 (fun p => p.2.2.2.2) := PolyB.of_le_size fun _ => by dsimp only [sz5]; omega

/-- **Closed form of a resumption of a collection**: polynomial in the degree, the number of
bundles and the sizes of the bundle instances (for a fixed membership code `C`). -/
theorem collectCost_closed (C : MembershipCode O) :
    ∃ A e, ∀ N n tm gm nm, collectCostOf C N n tm gm nm ≤ A * (N + n + tm + gm + nm + 1) ^ e := by
  obtain ⟨A, e, h⟩ : PolyB sz5
      (fun p => collectCostOf C p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) := by
    have := sz5_p1; have := sz5_p2; have := sz5_p3; have := sz5_p4; have := sz5_p5
    unfold collectCostOf CollectResumeW.tNext
    fun_prop
  exact ⟨A, e, fun N n tm gm nm => h (N, n, tm, gm, nm)⟩

/-- **The resumption of a state of kind `4`** costs at most `collectCostOf` of its parameters. -/
theorem resumeCost_eqMix_le (C : MembershipCode O) {N : ℕ} (x : SetInst N) (D : LCoset N)
    (bs : List (List (LCoset N × LCoset N))) (i : ℕ) (acc : List (LCoset N)) (a : Ans) :
    SetResumeW.resumeCost C (.eqMix N x D bs i acc) a ≤
      collectCostOf C N bs.length (CollectResumeW.tmOf (bs.map (CLSet.eqBundleInst minOrbit x)))
        (CollectResumeW.gmOf (bs.map (CLSet.eqBundleInst minOrbit x)))
        (CollectResumeW.nmOf (bs.map (CLSet.eqBundleInst minOrbit x))) := by
  have h₁ : CollectResumeW.time4 C (.eqMix N x D bs i acc) a = CollectResumeW.tR N + 10 +
      if i + 1 < bs.length then CollectResumeW.tNext else
        CollectResumeW.finTime4 C N bs.length
          (CollectResumeW.tmOf (bs.map (CLSet.eqBundleInst minOrbit x)))
          (CollectResumeW.gmOf (bs.map (CLSet.eqBundleInst minOrbit x)))
          (CollectResumeW.nmOf (bs.map (CLSet.eqBundleInst minOrbit x))) := rfl
  have h₂ : CollectResumeW.alloc4 C (.eqMix N x D bs i acc) a = AnsGetW.alloc N + 2 +
      if i + 1 < bs.length then 15 else
        CollectResumeW.finAlloc4 C N bs.length
          (CollectResumeW.tmOf (bs.map (CLSet.eqBundleInst minOrbit x)))
          (CollectResumeW.gmOf (bs.map (CLSet.eqBundleInst minOrbit x)))
          (CollectResumeW.nmOf (bs.map (CLSet.eqBundleInst minOrbit x))) := rfl
  show CollectResumeW.time4 C _ a + CollectResumeW.alloc4 C _ a + 30 ≤ _
  rw [h₁, h₂]
  unfold collectCostOf CollectResumeW.finTime4 CollectResumeW.finAlloc4 CollectResumeW.finTime5
    CollectResumeW.finAlloc5
  split_ifs <;> omega

/-- **The resumption of a state of kind `5`** costs at most `collectCostOf` of its parameters. -/
theorem resumeCost_ne_le (C : MembershipCode O) {N : ℕ} (x : SetInst N) (D : LCoset N)
    (bs : List (List (LCoset N × LCoset N))) (i : ℕ) (acc : List (LCoset N)) (a : Ans) :
    SetResumeW.resumeCost C (.ne N x D bs i acc) a ≤
      collectCostOf C N bs.length (CollectResumeW.tmOf (bs.map (CLSet.neInst x)))
        (CollectResumeW.gmOf (bs.map (CLSet.neInst x)))
        (CollectResumeW.nmOf (bs.map (CLSet.neInst x))) := by
  have h₁ : CollectResumeW.time5 C (.ne N x D bs i acc) a = CollectResumeW.tR N + 10 +
      if i + 1 < bs.length then CollectResumeW.tNext else
        CollectResumeW.finTime5 C N bs.length (CollectResumeW.tmOf (bs.map (CLSet.neInst x)))
          (CollectResumeW.gmOf (bs.map (CLSet.neInst x)))
          (CollectResumeW.nmOf (bs.map (CLSet.neInst x))) := rfl
  have h₂ : CollectResumeW.alloc5 C (.ne N x D bs i acc) a = AnsGetW.alloc N + 2 +
      if i + 1 < bs.length then 15 else
        CollectResumeW.finAlloc5 C N bs.length (CollectResumeW.tmOf (bs.map (CLSet.neInst x)))
          (CollectResumeW.gmOf (bs.map (CLSet.neInst x)))
          (CollectResumeW.nmOf (bs.map (CLSet.neInst x))) := rfl
  show CollectResumeW.time5 C _ a + CollectResumeW.alloc5 C _ a + 30 ≤ _
  rw [h₁, h₂]
  unfold collectCostOf
  split_ifs <;> omega

/-! ### The iterated instances and the transitive case -/

/-- The bound on one resumption of an iterated instance. -/
def iterCostOf (N : ℕ) : ℕ := IterResumeW.time N + IterResumeW.alloc N + 30

/-- **Closed form of a resumption of an iterated instance.** -/
theorem iterCost_closed : ∃ A e, ∀ N, iterCostOf N ≤ A * (N + 1) ^ e := by
  obtain ⟨A, e, h⟩ : PolyB (fun N : ℕ => N) (fun N => iterCostOf N) :=
    ((iterResume_time_polyB ToolClosed.id_polyB).add
      (iterResume_alloc_polyB ToolClosed.id_polyB)).add (PolyB.const 30)
  exact ⟨A, e, fun N => h N⟩

/-- **The resumptions of the iterated states** cost `iterCostOf N`. -/
theorem resumeCost_iter_le (C : MembershipCode O) (a : Ans) :
    (∀ {N : ℕ} (xs : List (LCoset N)) (i : ℕ),
      SetResumeW.resumeCost C (.iterInt N xs i) a = iterCostOf N) ∧
    (∀ {N : ℕ} (ys : List (SetInst N)) (i : ℕ),
      SetResumeW.resumeCost C (.iterSet N ys i) a = iterCostOf N) ∧
    (∀ {N : ℕ} (hs : List (HyperInst N)) (i : ℕ),
      SetResumeW.resumeCost C (.iterHyper N hs i) a = iterCostOf N) :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

/-- **The resumption of a transitive state** is that of the branch loop with the builder `setObjW`
(`BranchCost.resumeTimeOf`, `resumeAllocOf` at the request `.set N x D`, the key of the answer, and
the answers of least key). -/
theorem resumeCost_trans_eq (C : MembershipCode O) {N : ℕ} (x : SetInst N) (D : LCoset N)
    (ys : List (SetInst N)) (i : ℕ) (acc : List (LCoset N)) (a : Ans) :
    SetResumeW.resumeCost C (.trans N x D ys i acc) a =
      BranchCost.resumeTimeOf C (setObjW.time (.set N x D)) N (Keys.objSize (reqObj (.set N x D)))
          (brKey O (.set N x D) (a.get N)).length
          (minSel (brKey O (.set N x D)) (a.get N :: acc)).length
          (((minSel (brKey O (.set N x D)) (a.get N :: acc)).reverse.map
            fun c => c.2.length + 1).sum) +
        BranchCost.resumeAllocOf C (setObjW.alloc (.set N x D)) N
          (Keys.objSize (reqObj (.set N x D)))
          (minSel (brKey O (.set N x D)) (a.get N :: acc)).length
          (((minSel (brKey O (.set N x D)) (a.get N :: acc)).reverse.map
            fun c => c.2.length + 1).sum) + 30 := by
  show TransResumeW.time C _ a + TransResumeW.alloc C _ a + 30 = _
  unfold TransResumeW.time TransResumeW.alloc TransResumeW.timeA TransResumeW.allocA
    BranchCost.resumeTimeOf BranchCost.resumeAllocOf BranchResumeW.timeFinalOf
    BranchResumeW.allocFinalOf BranchResumeW.tB
  simp only [List.length_reverse]
  rfl



/-! ### The builder of the transitive case -/

/-- The size of four parameters. -/
abbrev sz4 : SizeFun (ℕ × ℕ × ℕ × ℕ) := fun p => p.1 + p.2.1 + p.2.2.1 + p.2.2.2

theorem sz4_p1 : PolyB sz4 (fun p => p.1) := PolyB.of_le_size fun _ => by dsimp only [sz4]; omega
theorem sz4_p2 : PolyB sz4 (fun p => p.2.1) := PolyB.of_le_size fun _ => by dsimp only [sz4]; omega
theorem sz4_p3 : PolyB sz4 (fun p => p.2.2.1) := PolyB.of_le_size fun _ => by dsimp only [sz4]; omega
theorem sz4_p4 : PolyB sz4 (fun p => p.2.2.2) := PolyB.of_le_size fun _ => by dsimp only [sz4]; omega

/-- **Closed form of the instruction bound of the builder `setObjW`** (`b` of
`BranchCost.resume_time_le` in the transitive case): polynomial in the degree, the number of pairs,
the generators of the pairs and of `Δρ`. -/
theorem setObj_time_closed : ∃ A e, ∀ (N : ℕ) (x : SetInst N) (D : LCoset N),
    setObjW.time (.set N x D) ≤ A * (N + x.L.length + setGens x.L + D.2.length + 1) ^ e := by
  obtain ⟨A, e, h⟩ : PolyB sz4 (fun p => SetEmbW.time p.1 p.2.1 p.2.2.1 +
      HyperRelCosetW.time p.1 p.2.2.2 + 40) := by
    have := sz4_p1; have := sz4_p2; have := sz4_p3; have := sz4_p4
    fun_prop
  exact ⟨A, e, fun N x D => h (N, x.L.length, setGens x.L, D.2.length)⟩

/-- **Closed form of the cells of the builder `setObjW`.** -/
theorem setObj_alloc_closed : ∃ A e, ∀ (N : ℕ) (x : SetInst N) (D : LCoset N),
    setObjW.alloc (.set N x D) ≤ A * (N + x.L.length + setGens x.L + D.2.length + 1) ^ e := by
  obtain ⟨A, e, h⟩ : PolyB sz4 (fun p => SetEmbW.alloc p.1 p.2.1 p.2.2.1 +
      HyperRelCosetW.alloc p.1 p.2.2.2 + 4) := by
    have := sz4_p1; have := sz4_p2; have := sz4_p3; have := sz4_p4
    fun_prop
  exact ⟨A, e, fun N x D => h (N, x.L.length, setGens x.L, D.2.length)⟩

/-! ### The parameters of the bundle instances -/

section Params

variable {N : ℕ}

/-- **A bound on every bundle instance bounds the largest value.** -/
theorem instMax_le {g : SetInst N → ℕ} {B : ℕ} :
    ∀ {ys : List (SetInst N)}, (∀ y ∈ ys, g y ≤ B) → instMax g ys ≤ B
  | [], _ => Nat.zero_le B
  | y :: ys, h => by
    rw [instMax, List.map_cons, List.foldr_cons]
    exact max_le (h y List.mem_cons_self)
      (instMax_le fun y' hy' => h y' (List.mem_cons_of_mem y hy'))

/-- **A bundle is a sublist of the list.** -/
theorem sublist_of_mem_bundles {β γ : Type*} [DecidableEq γ] {key : β → γ} {l b : List β}
    (hb : b ∈ bundles key l) : b.Sublist l := by
  obtain ⟨x, -, rfl⟩ := mem_bundles_iff.1 hb
  exact List.filter_sublist

/-- The generators of a sublist. -/
theorem setGens_le_of_sublist {b L : List (LCoset N × LCoset N)} (h : b.Sublist L) :
    setGens b ≤ setGens L :=
  (h.map _).sum_le_sum fun _ _ => Nat.zero_le _

/-- **The parameters of the bundle instances** `⟨b, A', C'⟩` of sublists `b` of `L`: at most `|L|`
pairs and `setGens L` generators each, and object size at most any bound `B` valid for all such
instances (for instance `SizeOK.objSize_setEmb_le`). -/
theorem bundle_params_le (x : SetInst N) (bs : List (List (LCoset N × LCoset N)))
    (hbs : ∀ b ∈ bs, b.Sublist x.L) (mk : List (LCoset N × LCoset N) → SetInst N)
    (hmk : ∀ b, (mk b).L = b) (B : ℕ) (hB : ∀ b, b.Sublist x.L → Keys.objSize (setEmb (mk b)) ≤ B) :
    CollectResumeW.tmOf (bs.map mk) ≤ x.L.length ∧ CollectResumeW.gmOf (bs.map mk) ≤ setGens x.L ∧
      CollectResumeW.nmOf (bs.map mk) ≤ B := by
  refine ⟨instMax_le fun y hy => ?_, instMax_le fun y hy => ?_, instMax_le fun y hy => ?_⟩ <;>
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hy
    first
      | (rw [hmk]; exact (hbs b hb).length_le)
      | (rw [hmk]; exact setGens_le_of_sublist (hbs b hb))
      | exact hB b (hbs b hb)

end Params

end SetCostR

end CoSet

end ShortestVectorLIP.WordRAM.SW19W
