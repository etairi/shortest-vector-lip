import ShortestVectorLIP.WordRAM.SW19.CoObjSetW
import ShortestVectorLIP.WordRAM.SW19.CoCostObj

/-!
# [SW19, Theorem 17] on the word RAM: the cost fact of the set case of CL_Object (M9, W6/W7)

The bound `objSetTime C N t n n'` of the set case of CL_Object after its entries
(`objSetFin C`, `WordRAM/SW19/CoObjSetW.lean`) is an explicit composition of the cost functions of
`RelabelObjW`, `SerW C`, `OrdClassesW` and of the helpers of `WordRAM/SW19/CoObjSet*.lean`. This
file puts it in the growth class `PolyB` (`objSetTime_closed`: `∃ A e, objSetTime C N t n n' ≤
A (N + t + n + n' + 1)^e`, polynomial for the fixed membership code `C`) and proves the cost fact
`CostSetFinOK (objSetFin C)` of stage W7 (`WordRAM/SW19/CoCostObj.lean`): for a set `l` of tree
size at most `s ≥ N` with answers of at most `sizeGens N s` generators, `t = |l| ≤ s`,
`n ≤ s` and `n' ≤ s + s · sizeGens N s + 2`, all shaped. Then `costProcOK_obj (objSetFin C) _`
applies (`costProcOK_objFull`). It proves no numbered statement of [SW19] or of the paper.
-/

namespace ShortestVectorLIP.WordRAM.SW19W

open ShortestVectorLIP.WordRAM Algorithm Algorithm.SW19 Algorithm.SW19.CLObj

namespace ObjSetClosed

variable {α : Type*} {sz : SizeFun α}

/-- `BlockW.time` is `PolyB`. -/
@[fun_prop]
theorem objSet_block_time_polyB {n ℓ : α → ℕ} (hn : PolyB sz n) (hℓ : PolyB sz ℓ) :
    PolyB sz (fun a => CoSet.BlockW.time (n a) (ℓ a)) := by
  unfold CoSet.BlockW.time; fun_prop

/-- `ClassBlocksW.time` is `PolyB`. -/
@[fun_prop]
theorem objSet_classBlocks_time_polyB {c n ℓ : α → ℕ} (hc : PolyB sz c) (hn : PolyB sz n)
    (hℓ : PolyB sz ℓ) : PolyB sz (fun a => CoSet.ClassBlocksW.time (c a) (n a) (ℓ a)) := by
  unfold CoSet.ClassBlocksW.time; fun_prop

/-- `ClassBlocksW.alloc` is `PolyB`. -/
@[fun_prop]
theorem objSet_classBlocks_alloc_polyB {c n : α → ℕ} (hc : PolyB sz c) (hn : PolyB sz n) :
    PolyB sz (fun a => CoSet.ClassBlocksW.alloc (c a) (n a)) := by
  unfold CoSet.ClassBlocksW.alloc; fun_prop

/-- `OrdClassesW.time` is `PolyB`. -/
@[fun_prop]
theorem objSet_ordClasses_time_polyB {n ℓ : α → ℕ} (hn : PolyB sz n) (hℓ : PolyB sz ℓ) :
    PolyB sz (fun a => CoSet.OrdClassesW.time (n a) (ℓ a)) := by
  unfold CoSet.OrdClassesW.time; fun_prop

/-- `OrdClassesW.alloc` is `PolyB`. -/
@[fun_prop]
theorem objSet_ordClasses_alloc_polyB {n : α → ℕ} (hn : PolyB sz n) :
    PolyB sz (fun a => CoSet.OrdClassesW.alloc (n a)) := by
  unfold CoSet.OrdClassesW.alloc; fun_prop

/-- `ObjSetCopyW.time` is `PolyB`. -/
@[fun_prop]
theorem objSet_copy_time_polyB {n : α → ℕ} (hn : PolyB sz n) :
    PolyB sz (fun a => ObjSetCopyW.time (n a)) := by
  unfold ObjSetCopyW.time; fun_prop

/-- `ObjSetLastW.time` is `PolyB`. -/
@[fun_prop]
theorem objSet_last_time_polyB {n : α → ℕ} (hn : PolyB sz n) :
    PolyB sz (fun a => ObjSetLastW.time (n a)) := by
  unfold ObjSetLastW.time; fun_prop

/-- `ObjSetLastW.alloc` is `PolyB`. -/
@[fun_prop]
theorem objSet_last_alloc_polyB {n : α → ℕ} (hn : PolyB sz n) :
    PolyB sz (fun a => ObjSetLastW.alloc (n a)) := by
  unfold ObjSetLastW.alloc; fun_prop

/-- `ObjSetFillW.time` is `PolyB`. -/
@[fun_prop]
theorem objSet_fill_time_polyB {n : α → ℕ} (hn : PolyB sz n) :
    PolyB sz (fun a => ObjSetFillW.time (n a)) := by
  unfold ObjSetFillW.time; fun_prop

/-- `ObjSetFillW.alloc` is `PolyB`. -/
@[fun_prop]
theorem objSet_fill_alloc_polyB {n : α → ℕ} (hn : PolyB sz n) :
    PolyB sz (fun a => ObjSetFillW.alloc (n a)) := by
  unfold ObjSetFillW.alloc; fun_prop

/-- `ObjSetRevW.time` is `PolyB`. -/
@[fun_prop]
theorem objSet_rev_time_polyB {n : α → ℕ} (hn : PolyB sz n) :
    PolyB sz (fun a => ObjSetRevW.time (n a)) := by
  unfold ObjSetRevW.time; fun_prop

/-- `ObjSetRevW.alloc` is `PolyB`. -/
@[fun_prop]
theorem objSet_rev_alloc_polyB {n : α → ℕ} (hn : PolyB sz n) :
    PolyB sz (fun a => ObjSetRevW.alloc (n a)) := by
  unfold ObjSetRevW.alloc; fun_prop

/-- `ObjSetClassW.bodyTime` is `PolyB`. -/
@[fun_prop]
theorem objSet_class_bodyTime_polyB {T ℓ : α → ℕ} (hT : PolyB sz T) (hℓ : PolyB sz ℓ) :
    PolyB sz (fun a => ObjSetClassW.bodyTime (T a) (ℓ a)) := by
  unfold ObjSetClassW.bodyTime; fun_prop

/-- `ObjSetClassW.bodyAlloc` is `PolyB`. -/
@[fun_prop]
theorem objSet_class_bodyAlloc_polyB {T : α → ℕ} (hT : PolyB sz T) :
    PolyB sz (fun a => ObjSetClassW.bodyAlloc (T a)) := by
  unfold ObjSetClassW.bodyAlloc; fun_prop

/-- `ObjSetClassW.time` is `PolyB`. -/
@[fun_prop]
theorem objSet_class_time_polyB {n T ℓ : α → ℕ} (hn : PolyB sz n) (hT : PolyB sz T)
    (hℓ : PolyB sz ℓ) : PolyB sz (fun a => ObjSetClassW.time (n a) (T a) (ℓ a)) := by
  unfold ObjSetClassW.time; fun_prop

/-- `ObjSetTailW.time` is `PolyB`. -/
@[fun_prop]
theorem objSet_tail_time_polyB {N t ℓ : α → ℕ} (hN : PolyB sz N) (ht : PolyB sz t)
    (hℓ : PolyB sz ℓ) : PolyB sz (fun a => ObjSetTailW.time (N a) (t a) (ℓ a)) := by
  unfold ObjSetTailW.time; fun_prop

/-- `ObjSetTailW.alloc` is `PolyB`. -/
@[fun_prop]
theorem objSet_tail_alloc_polyB {N t : α → ℕ} (hN : PolyB sz N) (ht : PolyB sz t) :
    PolyB sz (fun a => ObjSetTailW.alloc (N a) (t a)) := by
  unfold ObjSetTailW.alloc; fun_prop

variable {O : MembershipOracle}

/-- `ObjSetKeysW.bodyTime` is `PolyB`. -/
@[fun_prop]
theorem objSet_keys_bodyTime_polyB {C : MembershipCode O} {N n n' : α → ℕ} (hN : PolyB sz N)
    (hn : PolyB sz n) (hn' : PolyB sz n') :
    PolyB sz (fun a => ObjSetKeysW.bodyTime C (N a) (n a) (n' a)) := by
  unfold ObjSetKeysW.bodyTime; fun_prop

/-- `ObjSetKeysW.bodyAlloc` is `PolyB`. -/
@[fun_prop]
theorem objSet_keys_bodyAlloc_polyB {C : MembershipCode O} {N n n' : α → ℕ} (hN : PolyB sz N)
    (hn : PolyB sz n) (hn' : PolyB sz n') :
    PolyB sz (fun a => ObjSetKeysW.bodyAlloc C (N a) (n a) (n' a)) := by
  unfold ObjSetKeysW.bodyAlloc; fun_prop

/-- `ObjSetKeysW.time` is `PolyB`. -/
@[fun_prop]
theorem objSet_keys_time_polyB {C : MembershipCode O} {N t n n' : α → ℕ} (hN : PolyB sz N)
    (ht : PolyB sz t) (hn : PolyB sz n) (hn' : PolyB sz n') :
    PolyB sz (fun a => ObjSetKeysW.time C (N a) (t a) (n a) (n' a)) := by
  unfold ObjSetKeysW.time; fun_prop

/-- `objSetTime` is `PolyB`. -/
@[fun_prop]
theorem objSetTime_polyB {C : MembershipCode O} {N t n n' : α → ℕ} (hN : PolyB sz N)
    (ht : PolyB sz t) (hn : PolyB sz n) (hn' : PolyB sz n') :
    PolyB sz (fun a => objSetTime C (N a) (t a) (n a) (n' a)) := by
  unfold objSetTime; fun_prop

/-- **Closed form of the bound of the set case**: polynomial in the degree, the number of
entries, the tree size of the set and the bound `n'`. -/
theorem objSetTime_closed (C : MembershipCode O) :
    ∃ A e, ∀ N t n n', objSetTime C N t n n' ≤ A * (N + t + n + n' + 1) ^ e := by
  let sz : SizeFun (ℕ × ℕ × ℕ × ℕ) := fun p => p.1 + p.2.1 + p.2.2.1 + p.2.2.2
  have h₁ : PolyB sz (fun p => p.1) := PolyB.of_le_size fun p => by simp only [sz]; omega
  have h₂ : PolyB sz (fun p => p.2.1) := PolyB.of_le_size fun p => by simp only [sz]; omega
  have h₃ : PolyB sz (fun p => p.2.2.1) := PolyB.of_le_size fun p => by simp only [sz]; omega
  have h₄ : PolyB sz (fun p => p.2.2.2) := PolyB.of_le_size fun p => by simp only [sz]; omega
  obtain ⟨A, e, h⟩ : PolyB sz (fun p => objSetTime C p.1 p.2.1 p.2.2.1 p.2.2.2) := by
    fun_prop
  exact ⟨A, e, fun N t n n' => h (N, t, n, n')⟩

end ObjSetClosed

variable {O : MembershipOracle}

/-- The sizes of the bound of the set case are shaped: `N + t + n + n' ≤ 12 · 2^{3N} (s + 1)^3`
for a set of tree size at most `s ≥ N` with answers of at most `sizeGens N s` generators. -/
theorem objSet_sizes_le_costShape {N s : ℕ} (l : List (HFObj N)) (Λs : List (LCoset N))
    (hN : N ≤ s) (hl : Keys.objSize (HFObj.set l) ≤ s) (hlen : Λs.length = l.length)
    (hΛ : ∀ Λ ∈ Λs, Λ.2.length ≤ sizeGens N s) :
    N + l.length + Keys.objSize (HFObj.set l) + objSetSize' l Λs ≤ costShape 12 3 N s := by
  have ht : l.length ≤ s := (objSet_length_le_objSize l).trans hl
  have hg : (Λs.map fun Λ => Λ.2.length).sum ≤ s * sizeGens N s := by
    have h1 := List.sum_le_length_nsmul (Λs.map fun Λ => Λ.2.length) (sizeGens N s) (by
      intro x hx
      obtain ⟨Λ, hΛ', rfl⟩ := List.mem_map.1 hx
      exact hΛ Λ hΛ')
    rw [List.length_map, smul_eq_mul, hlen] at h1
    exact h1.trans (Nat.mul_le_mul_right _ ht)
  have hs1 : s ≤ costShape 1 3 N s :=
    (le_costShape_size (N := N) le_rfl).trans (costShape_mono le_rfl (by norm_num) N s)
  have hsg : s * sizeGens N s ≤ costShape 5 3 N s :=
    costShape_mul_le (le_costShape_size le_rfl) (sizeGens_le_costShape hN)
  have hc2 : 2 ≤ costShape 2 3 N s :=
    (le_costShape_const 2 N s).trans (costShape_mono le_rfl (by norm_num) N s)
  unfold objSetSize'
  unfold costShape at hs1 hsg hc2 ⊢
  rw [Nat.one_mul] at hs1
  omega

/-- **The cost fact of the set case of CL_Object** (`CostSetFinOK`, stage W7): the bound of
`objSetFin C` has one cost shape. -/
theorem costSetFinOK_objSetFin (C : MembershipCode O) : CostSetFinOK (objSetFin C) := by
  obtain ⟨A, e, hA⟩ := ObjSetClosed.objSetTime_closed C
  refine ⟨A * (12 + 1) ^ e, 3 * e, fun N s l Λs D hN hl _ hlen hΛ => ?_⟩
  rw [objSetFin_time]
  exact (hA _ _ _ _).trans (costShape_poly A e (objSet_sizes_le_costShape l Λs hN hl hlen hΛ))

/-- **The cost fact of CL_Object** with the set-final program `objSetFin C`. -/
theorem costProcOK_objFull (C : MembershipCode O) :
    CostProcOK O (objProc O).bound (objTransFull C) :=
  costProcOK_obj (objSetFin C) (costSetFinOK_objSetFin C)

end ShortestVectorLIP.WordRAM.SW19W
