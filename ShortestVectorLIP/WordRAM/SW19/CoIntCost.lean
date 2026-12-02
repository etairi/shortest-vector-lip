import ShortestVectorLIP.WordRAM.SW19.CoIntResume

/-!
# [SW19, Lemma 8] on the word RAM: closed forms of the costs of CL_Int (M9, W3)

The costs of the transitions of CL_Int (`IntStartW.cost`, `IntResumeW.cost`) are explicit
compositions of the library's cost functions (`DoubleW`, `AnsGetW`, `InduceVW`, `InduceMapW`). This
file puts them in closed form in the growth class `PolyB` of `Cost/PolyB.lean`
(`f a ≤ A (sz a + 1)^e` for constants `A`, `e`), by the `fun_prop` automation, in the style of
`WordRAM/SW19/ToolCost.lean`. For a fixed membership code `C`, the bounds are polynomial in the
degree `N` and the numbers of generators; the permutation entries are single words, so no bit
length enters. It proves no numbered statement of [SW19] or of the paper.

## Main results

* `@[fun_prop]` `PolyB` lemmas for every cost function of CL_Int;
* **`intStart_cost_closed`**: `∃ A e, ∀ N s₁ s₂, IntStartW.cost C N s₁ s₂ ≤ A (N + s₁ + s₂ + 1)^e`;
* **`intResume_cost_closed`**: `∃ A e, ∀ N s, IntResumeW.cost N s ≤ A (N + s + 1)^e`.
-/

namespace ShortestVectorLIP.WordRAM.SW19W

open ShortestVectorLIP.WordRAM

namespace IntClosed

variable {O : Algorithm.MembershipOracle} {α : Type*} {sz : SizeFun α}

/-- `AnsGetW.time` is `PolyB`. -/
@[fun_prop]
theorem ansGet_time_polyB {M : α → ℕ} (hM : PolyB sz M) :
    PolyB sz (fun a => AnsGetW.time (M a)) := by
  unfold AnsGetW.time; fun_prop

/-- `AnsGetW.alloc` is `PolyB`. -/
@[fun_prop]
theorem ansGet_alloc_polyB {M : α → ℕ} (hM : PolyB sz M) :
    PolyB sz (fun a => AnsGetW.alloc (M a)) := by
  unfold AnsGetW.alloc; fun_prop

/-- `InduceVW.time` is `PolyB`. -/
@[fun_prop]
theorem induce_time_polyB {N : α → ℕ} (hN : PolyB sz N) :
    PolyB sz (fun a => InduceVW.time (N a)) := by
  unfold InduceVW.time; fun_prop

/-- `InduceVW.alloc` is `PolyB`. -/
@[fun_prop]
theorem induce_alloc_polyB {N : α → ℕ} (hN : PolyB sz N) :
    PolyB sz (fun a => InduceVW.alloc (N a)) := by
  unfold InduceVW.alloc; fun_prop

/-- `InduceMapW.time` is `PolyB`. -/
@[fun_prop]
theorem induceMap_time_polyB {N n : α → ℕ} (hN : PolyB sz N) (hn : PolyB sz n) :
    PolyB sz (fun a => InduceMapW.time (N a) (n a)) := by
  unfold InduceMapW.time; fun_prop

/-- `InduceMapW.alloc` is `PolyB`. -/
@[fun_prop]
theorem induceMap_alloc_polyB {N n : α → ℕ} (hN : PolyB sz N) (hn : PolyB sz n) :
    PolyB sz (fun a => InduceMapW.alloc (N a) (n a)) := by
  unfold InduceMapW.alloc; fun_prop

/-- `IntStartW.time` is `PolyB`. -/
@[fun_prop]
theorem intStart_time_polyB (C : MembershipCode O) {N s₁ s₂ : α → ℕ} (hN : PolyB sz N)
    (hs₁ : PolyB sz s₁) (hs₂ : PolyB sz s₂) :
    PolyB sz (fun a => IntStartW.time C (N a) (s₁ a) (s₂ a)) := by
  unfold IntStartW.time; fun_prop

/-- `IntStartW.alloc` is `PolyB`. -/
@[fun_prop]
theorem intStart_alloc_polyB (C : MembershipCode O) {N s₁ s₂ : α → ℕ} (hN : PolyB sz N)
    (hs₁ : PolyB sz s₁) (hs₂ : PolyB sz s₂) :
    PolyB sz (fun a => IntStartW.alloc C (N a) (s₁ a) (s₂ a)) := by
  unfold IntStartW.alloc; fun_prop

/-- `IntStartW.cost` is `PolyB`. -/
@[fun_prop]
theorem intStart_cost_polyB (C : MembershipCode O) {N s₁ s₂ : α → ℕ} (hN : PolyB sz N)
    (hs₁ : PolyB sz s₁) (hs₂ : PolyB sz s₂) :
    PolyB sz (fun a => IntStartW.cost C (N a) (s₁ a) (s₂ a)) := by
  unfold IntStartW.cost; fun_prop

/-- `IntResumeW.time` is `PolyB`. -/
@[fun_prop]
theorem intResume_time_polyB {N s : α → ℕ} (hN : PolyB sz N) (hs : PolyB sz s) :
    PolyB sz (fun a => IntResumeW.time (N a) (s a)) := by
  unfold IntResumeW.time; fun_prop

/-- `IntResumeW.alloc` is `PolyB`. -/
@[fun_prop]
theorem intResume_alloc_polyB {N s : α → ℕ} (hN : PolyB sz N) (hs : PolyB sz s) :
    PolyB sz (fun a => IntResumeW.alloc (N a) (s a)) := by
  unfold IntResumeW.alloc; fun_prop

/-- `IntResumeW.cost` is `PolyB`. -/
@[fun_prop]
theorem intResume_cost_polyB {N s : α → ℕ} (hN : PolyB sz N) (hs : PolyB sz s) :
    PolyB sz (fun a => IntResumeW.cost (N a) (s a)) := by
  unfold IntResumeW.cost; fun_prop

/-- **Closed form of the start time of CL_Int**: polynomial in the degree `N` and the numbers
`s₁`, `s₂` of generators of `Δρ`, `Θτ` (for a fixed membership code `C`). -/
theorem intStart_cost_closed (C : MembershipCode O) :
    ∃ A e, ∀ N s₁ s₂, IntStartW.cost C N s₁ s₂ ≤ A * (N + s₁ + s₂ + 1) ^ e := by
  obtain ⟨A, e, h⟩ : PolyB (fun p : ℕ × ℕ × ℕ => p.1 + p.2.1 + p.2.2)
      (fun p => IntStartW.cost C p.1 p.2.1 p.2.2) := by
    have := ToolClosed.triple_fst_polyB; have := ToolClosed.triple_snd_polyB
    have := ToolClosed.triple_thd_polyB; fun_prop
  exact ⟨A, e, fun N s₁ s₂ => h (N, s₁, s₂)⟩

/-- **Closed form of the resumption time of CL_Int**: polynomial in the degree `N` and the number
`s` of generators of the answer read at `N + N`. -/
theorem intResume_cost_closed :
    ∃ A e, ∀ N s, IntResumeW.cost N s ≤ A * (N + s + 1) ^ e := by
  obtain ⟨A, e, h⟩ : PolyB (fun p : ℕ × ℕ => p.1 + p.2)
      (fun p => IntResumeW.cost p.1 p.2) := by
    have := ToolClosed.pair_fst_polyB; have := ToolClosed.pair_snd_polyB; fun_prop
  exact ⟨A, e, fun N s => h (N, s)⟩

end IntClosed

end ShortestVectorLIP.WordRAM.SW19W
