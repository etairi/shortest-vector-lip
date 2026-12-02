import ShortestVectorLIP.WordRAM.SW19.CoDiag5

/-!
# [SW19, Lemma 5] on the word RAM: the costs of CL_Diag (M9, W3)

The bounds of the transitions of CL_Diag (`diagTrans C`, `WordRAM/SW19/CoDiag5.lean`) are explicit
compositions of the cost functions of the library: `DiagW.startCost C n s ℓ` for the first
transition (parameter `n`, ground set `n + n`, `s` generators of `Δ`, `ℓ` branches of the
transitive case) and `DiagW.resumeCost C s a` for the resumption (`AnsGetW` for the kinds `0`, `1`,
`BranchResumeW C diagObjBuilder 1 2` for the branch loop, whose builder costs `DiagObjW.timeOf`,
`DiagObjW.allocOf`). This file states that the programs are fixed (they depend only on the
membership code), proves the monotonicity of the bounds and puts them in closed form in the growth
class `PolyB` of `Cost/PolyB.lean`, in the style of `WordRAM/SW19/ToolCost.lean`. It proves no
numbered statement of [SW19] or of the paper.

## Main results

* `diagTrans_startCode`, `diagTrans_resumeCode`, `diagObjBuilder_code`: the programs (by `rfl`);
  `diagTrans_startTime`, `diagTrans_resumeTime`, `diagObjBuilder_time`, `diagObjBuilder_alloc`.
* `diagEll_le_two_pow`: at most `2^{n+n}` branches; `length_branches_diag`.
* Monotonicity: `DiagW.startTimeOf_mono`, `DiagW.startAllocOf_mono`, `DiagW.startCost_mono`,
  `DiagW.finalTime_mono`, `DiagW.secondTime_mono`, and those of the scans.
* `@[fun_prop]` `PolyB` lemmas for every cost function (`DiagClosed`), and the closed forms
  `diag_startCost_closed` (`≤ A (n + s + ℓ + 1)^e`), `diag_startCost_closed_exp`
  (`≤ A 2^{(n+n) e} (n + n + s + 1)^e` for `ℓ ≤ 2^{n+n}`), `diag_objTime_closed`,
  `diag_objAlloc_closed`, `diag_finalCost_closed`, `diag_secondCost_closed`, and
  `diag_branchCost_eq` (the branch resumption is charged `BranchResumeW.time + alloc + 20`).
-/

namespace ShortestVectorLIP.WordRAM.SW19W

open ShortestVectorLIP.WordRAM Algorithm Algorithm.SW19

variable {O : MembershipOracle}

/-! ### The programs are fixed -/

section Fixed

variable (C : MembershipCode O)

/-- The first transition of CL_Diag is `DiagW.startCode C`. -/
theorem diagTrans_startCode : (diagTrans C).startCode = DiagW.startCode C := rfl

/-- The resumption of CL_Diag is `DiagW.resumeCode C`. -/
theorem diagTrans_resumeCode : (diagTrans C).resumeCode = DiagW.resumeCode C := rfl

/-- The CL_Diag builder runs `DiagObjW.program`. -/
theorem diagObjBuilder_code : diagObjBuilder.code = DiagObjW.program := rfl

/-- The bound of the first transition on a request of CL_Diag. -/
theorem diagTrans_startTime (w n : ℕ) (A : Finset (Fin n)) (D : LCoset (n + n)) :
    (diagTrans C).startTime w (.diag n A D) = DiagW.startCost C n D.2.length (diagEll D A) :=
  rfl

/-- The bound of the resumption. -/
theorem diagTrans_resumeTime (w : ℕ) (s : DiagSt) (a : Ans) :
    (diagTrans C).resumeTime w s a = DiagW.resumeCost C s a :=
  rfl

/-- The instruction bound of the builder on a request of CL_Diag. -/
theorem diagObjBuilder_time (n : ℕ) (A : Finset (Fin n)) (D : LCoset (n + n)) :
    diagObjBuilder.time (.diag n A D) = DiagObjW.timeOf n D.2.length :=
  rfl

/-- The cells of the builder on a request of CL_Diag. -/
theorem diagObjBuilder_alloc (n : ℕ) (A : Finset (Fin n)) (D : LCoset (n + n)) :
    diagObjBuilder.alloc (.diag n A D) = DiagObjW.allocOf n D.2.length :=
  rfl

end Fixed

/-! ### The number of branches -/

/-- **At most `2^{n+n}` branches** (`length_subsetOrbit_le_two_pow`). -/
theorem diagEll_le_two_pow {n : ℕ} (D : LCoset (n + n)) (A : Finset (Fin n)) :
    diagEll D A ≤ 2 ^ (n + n) :=
  length_subsetOrbit_le_two_pow _ _

/-- The branches of the transitive case are `diagEll D A` cosets. -/
theorem length_branches_diag (O : MembershipOracle) {n : ℕ} (D : LCoset (n + n))
    (A : Finset (Fin n)) : (branches O D (half D (liftV A))).length = diagEll D A :=
  length_branches O D _

/-! ### Monotonicity -/

theorem DiagScanW.time_mono {N N' : ℕ} (h : N ≤ N') : DiagScanW.time N ≤ DiagScanW.time N' := by
  unfold DiagScanW.time; omega

theorem DiagLiftW.time_mono {n n' : ℕ} (h : n ≤ n') : DiagLiftW.time n ≤ DiagLiftW.time n' := by
  unfold DiagLiftW.time; omega

theorem DiagEqW.time_mono {N N' : ℕ} (h : N ≤ N') : DiagEqW.time N ≤ DiagEqW.time N' := by
  unfold DiagEqW.time; omega

theorem DiagSplitW.time_mono {n n' : ℕ} (h : n ≤ n') : DiagSplitW.time n ≤ DiagSplitW.time n' := by
  unfold DiagSplitW.time; omega

namespace DiagW

variable (C : MembershipCode O)

/-- **The instruction bound of the first transition is monotone.** -/
theorem startTimeOf_mono {n n' s s' ℓ ℓ' : ℕ} (hn : n ≤ n') (hs : s ≤ s') (hℓ : ℓ ≤ ℓ') :
    startTimeOf C n s ℓ ≤ startTimeOf C n' s' ℓ' := by
  have hnn : n + n ≤ n' + n' := by omega
  have h1 := DiagScanW.time_mono hn
  have h2 := DiagLiftW.time_mono hn
  have h3 := MinOrbitW.time_mono hnn hs
  have h4 := DiagEqW.time_mono hnn
  have h5 := HalfW.time_mono hnn
  have h6 := BranchesW.time_mono C hnn hs hℓ
  have h7 := BranchStartW.time_mono hnn
  have h8 := DiagSplitW.time_mono hn
  unfold startTimeOf loadTime emptyTime singleTime bigTime bigATime transTime intransTime
  omega

/-- **The cells of the first transition are monotone.** -/
theorem startAllocOf_mono {n n' s s' ℓ ℓ' : ℕ} (hn : n ≤ n') (hs : s ≤ s') (hℓ : ℓ ≤ ℓ') :
    startAllocOf C n s ℓ ≤ startAllocOf C n' s' ℓ' := by
  have hnn : n + n ≤ n' + n' := by omega
  have h1 := MinOrbitW.alloc_mono hnn
  have h2 := HalfW.alloc_mono hnn
  have h3 := BranchesW.alloc_mono C hnn hs hℓ
  have h4 := BranchStartW.alloc_mono hnn
  unfold startAllocOf bigAlloc bigAAlloc transAlloc intransAlloc
  omega

/-- **The bound of the first transition is monotone.** -/
theorem startCost_mono {n n' s s' ℓ ℓ' : ℕ} (hn : n ≤ n') (hs : s ≤ s') (hℓ : ℓ ≤ ℓ') :
    startCost C n s ℓ ≤ startCost C n' s' ℓ' :=
  Nat.add_le_add (startTimeOf_mono C hn hs hℓ) (startAllocOf_mono C hn hs hℓ)

/-- The instruction bound of the kind `0` is monotone. -/
theorem finalTime_mono {n n' : ℕ} (hn : n ≤ n') : finalTime n ≤ finalTime n' := by
  have := AnsGetW.time_mono (show n + n ≤ n' + n' by omega)
  unfold finalTime; omega

/-- The instruction bound of the kind `1` is monotone. -/
theorem secondTime_mono {n n' : ℕ} (hn : n ≤ n') : secondTime n ≤ secondTime n' := by
  have := AnsGetW.time_mono (show n + n ≤ n' + n' by omega)
  unfold secondTime; omega

/-- The bound of the resumption of `final n` is monotone in `n`. -/
theorem resumeCost_final_mono {n n' : ℕ} (hn : n ≤ n') (a a' : Ans) :
    resumeCost C (.final n) a ≤ resumeCost C (.final n') a' := by
  have h1 := finalTime_mono hn
  have h2 := AnsGetW.alloc_mono (show n + n ≤ n' + n' by omega)
  show finalTime n + AnsGetW.alloc (n + n) + 10 ≤ finalTime n' + AnsGetW.alloc (n' + n') + 10
  omega

/-- The bound of the resumption of `second n A₂` is monotone in `n`. -/
theorem resumeCost_second_mono {n n' : ℕ} (hn : n ≤ n') (A₂ : Finset (Fin n))
    (A₂' : Finset (Fin n')) (a a' : Ans) :
    resumeCost C (.second n A₂) a ≤ resumeCost C (.second n' A₂') a' := by
  have h1 := secondTime_mono hn
  have h2 := AnsGetW.alloc_mono (show n + n ≤ n' + n' by omega)
  show secondTime n + AnsGetW.alloc (n + n) + 20 ≤ secondTime n' + AnsGetW.alloc (n' + n') + 20
  omega

end DiagW

/-! ### `PolyB` lemmas -/

namespace DiagClosed

variable {α : Type*} {sz : SizeFun α}

/-- `BranchStartW.time` is `PolyB`. -/
@[fun_prop]
theorem branchStart_time_polyB {N : α → ℕ} (hN : PolyB sz N) :
    PolyB sz (fun a => BranchStartW.time (N a)) := by
  unfold BranchStartW.time; fun_prop

/-- `BranchStartW.alloc` is `PolyB`. -/
@[fun_prop]
theorem branchStart_alloc_polyB {N : α → ℕ} (hN : PolyB sz N) :
    PolyB sz (fun a => BranchStartW.alloc (N a)) := by
  unfold BranchStartW.alloc; fun_prop

/-- `AnsGetW.time` is `PolyB`. -/
@[fun_prop]
theorem ansGet_time_polyB {N : α → ℕ} (hN : PolyB sz N) :
    PolyB sz (fun a => AnsGetW.time (N a)) := by
  unfold AnsGetW.time; fun_prop

/-- `AnsGetW.alloc` is `PolyB`. -/
@[fun_prop]
theorem ansGet_alloc_polyB {N : α → ℕ} (hN : PolyB sz N) :
    PolyB sz (fun a => AnsGetW.alloc (N a)) := by
  unfold AnsGetW.alloc; fun_prop

/-- `DiagScanW.time` is `PolyB`. -/
@[fun_prop]
theorem diagScan_time_polyB {N : α → ℕ} (hN : PolyB sz N) :
    PolyB sz (fun a => DiagScanW.time (N a)) := by
  unfold DiagScanW.time; fun_prop

/-- `DiagLiftW.time` is `PolyB`. -/
@[fun_prop]
theorem diagLift_time_polyB {N : α → ℕ} (hN : PolyB sz N) :
    PolyB sz (fun a => DiagLiftW.time (N a)) := by
  unfold DiagLiftW.time; fun_prop

/-- `DiagEqW.time` is `PolyB`. -/
@[fun_prop]
theorem diagEq_time_polyB {N : α → ℕ} (hN : PolyB sz N) :
    PolyB sz (fun a => DiagEqW.time (N a)) := by
  unfold DiagEqW.time; fun_prop

/-- `DiagSplitW.time` is `PolyB`. -/
@[fun_prop]
theorem diagSplit_time_polyB {N : α → ℕ} (hN : PolyB sz N) :
    PolyB sz (fun a => DiagSplitW.time (N a)) := by
  unfold DiagSplitW.time; fun_prop

/-- The instruction bound of the CL_Diag builder is `PolyB`. -/
@[fun_prop]
theorem diagObj_time_polyB {n s : α → ℕ} (hn : PolyB sz n) (hs : PolyB sz s) :
    PolyB sz (fun a => DiagObjW.timeOf (n a) (s a)) := by
  unfold DiagObjW.timeOf; fun_prop

/-- The cells of the CL_Diag builder are `PolyB`. -/
@[fun_prop]
theorem diagObj_alloc_polyB {n s : α → ℕ} (hn : PolyB sz n) (hs : PolyB sz s) :
    PolyB sz (fun a => DiagObjW.allocOf (n a) (s a)) := by
  unfold DiagObjW.allocOf; fun_prop

/-- The bound of the first transition of CL_Diag is `PolyB`. -/
@[fun_prop]
theorem diag_startCost_polyB (C : MembershipCode O) {n s ℓ : α → ℕ} (hn : PolyB sz n)
    (hs : PolyB sz s) (hℓ : PolyB sz ℓ) :
    PolyB sz (fun a => DiagW.startCost C (n a) (s a) (ℓ a)) := by
  unfold DiagW.startCost DiagW.startTimeOf DiagW.startAllocOf DiagW.loadTime DiagW.emptyTime
    DiagW.singleTime DiagW.bigTime DiagW.bigAlloc DiagW.bigATime DiagW.bigAAlloc DiagW.transTime
    DiagW.transAlloc DiagW.intransTime DiagW.intransAlloc
  fun_prop

/-- The instruction bound of the kind `0` is `PolyB`. -/
@[fun_prop]
theorem diag_finalTime_polyB {n : α → ℕ} (hn : PolyB sz n) :
    PolyB sz (fun a => DiagW.finalTime (n a)) := by
  unfold DiagW.finalTime; fun_prop

/-- The instruction bound of the kind `1` is `PolyB`. -/
@[fun_prop]
theorem diag_secondTime_polyB {n : α → ℕ} (hn : PolyB sz n) :
    PolyB sz (fun a => DiagW.secondTime (n a)) := by
  unfold DiagW.secondTime; fun_prop

/-! ### The closed forms -/

/-- **Closed form of the bound of the first transition of CL_Diag**: polynomial in the parameter
`n`, the number `s` of generators of `Δ` and the number `ℓ` of branches. -/
theorem diag_startCost_closed (C : MembershipCode O) :
    ∃ A e, ∀ n s ℓ, DiagW.startCost C n s ℓ ≤ A * (n + s + ℓ + 1) ^ e := by
  obtain ⟨A, e, h⟩ : PolyB (fun p : ℕ × ℕ × ℕ => p.1 + p.2.1 + p.2.2)
      (fun p => DiagW.startCost C p.1 p.2.1 p.2.2) := by
    have := ToolClosed.triple_fst_polyB; have := ToolClosed.triple_snd_polyB
    have := ToolClosed.triple_thd_polyB; fun_prop
  exact ⟨A, e, fun n s ℓ => h (n, s, ℓ)⟩

/-- **The first transition of CL_Diag is single exponential in the degree**: with at most
`2^{n+n}` branches (`diagEll_le_two_pow`), its bound is at most
`A 2^{(n+n) e} (n + n + s + 1)^e`. -/
theorem diag_startCost_closed_exp (C : MembershipCode O) :
    ∃ A e, ∀ n s ℓ, ℓ ≤ 2 ^ (n + n) →
      DiagW.startCost C n s ℓ ≤ A * 2 ^ ((n + n) * e) * (n + n + s + 1) ^ e := by
  obtain ⟨A, e, h⟩ := diag_startCost_closed C
  refine ⟨A * 2 ^ e, e, fun n s ℓ hℓ => (h n s ℓ).trans ?_⟩
  calc A * (n + s + ℓ + 1) ^ e ≤ A * (n + n + s + ℓ + 1) ^ e :=
        Nat.mul_le_mul_left A (Nat.pow_le_pow_left (by omega) e)
    _ ≤ A * (2 ^ e * 2 ^ ((n + n) * e) * (n + n + s + 1) ^ e) :=
        Nat.mul_le_mul_left A (ToolClosed.pow_le_of_le_two_pow hℓ e)
    _ = A * 2 ^ e * 2 ^ ((n + n) * e) * (n + n + s + 1) ^ e := by ring

/-- **The bound of the first transition on a request of CL_Diag** is single exponential in the
degree. -/
theorem diag_startTime_closed_exp (C : MembershipCode O) :
    ∃ A e, ∀ (w n : ℕ) (A' : Finset (Fin n)) (D : LCoset (n + n)),
      (diagTrans C).startTime w (.diag n A' D) ≤
        A * 2 ^ ((n + n) * e) * (n + n + D.2.length + 1) ^ e := by
  obtain ⟨A, e, h⟩ := diag_startCost_closed_exp C
  exact ⟨A, e, fun w n A' D => h n D.2.length (diagEll D A') (diagEll_le_two_pow D A')⟩

/-- **Closed form of the instruction bound of the CL_Diag builder.** -/
theorem diag_objTime_closed : ∃ A e, ∀ n s, DiagObjW.timeOf n s ≤ A * (n + s + 1) ^ e := by
  obtain ⟨A, e, h⟩ : PolyB (fun p : ℕ × ℕ => p.1 + p.2) (fun p => DiagObjW.timeOf p.1 p.2) := by
    have := ToolClosed.pair_fst_polyB; have := ToolClosed.pair_snd_polyB; fun_prop
  exact ⟨A, e, fun n s => h (n, s)⟩

/-- **Closed form of the cells of the CL_Diag builder.** -/
theorem diag_objAlloc_closed : ∃ A e, ∀ n s, DiagObjW.allocOf n s ≤ A * (n + s + 1) ^ e := by
  obtain ⟨A, e, h⟩ : PolyB (fun p : ℕ × ℕ => p.1 + p.2) (fun p => DiagObjW.allocOf p.1 p.2) := by
    have := ToolClosed.pair_fst_polyB; have := ToolClosed.pair_snd_polyB; fun_prop
  exact ⟨A, e, fun n s => h (n, s)⟩

/-- **Closed form of the bound of the resumption of `final n`.** -/
theorem diag_finalCost_closed (C : MembershipCode O) :
    ∃ A e, ∀ n a, DiagW.resumeCost C (.final n) a ≤ A * (n + 1) ^ e := by
  obtain ⟨A, e, h⟩ : PolyB (fun n : ℕ => n)
      (fun n => DiagW.finalTime n + AnsGetW.alloc (n + n) + 10) :=
    ((diag_finalTime_polyB ToolClosed.id_polyB).add
      (ansGet_alloc_polyB (ToolClosed.id_polyB.add ToolClosed.id_polyB))).add (PolyB.const 10)
  exact ⟨A, e, fun n _ => h n⟩

/-- **Closed form of the bound of the resumption of `second n A₂`.** -/
theorem diag_secondCost_closed (C : MembershipCode O) :
    ∃ A e, ∀ n (A₂ : Finset (Fin n)) a, DiagW.resumeCost C (.second n A₂) a ≤ A * (n + 1) ^ e := by
  obtain ⟨A, e, h⟩ : PolyB (fun n : ℕ => n)
      (fun n => DiagW.secondTime n + AnsGetW.alloc (n + n) + 20) :=
    ((diag_secondTime_polyB ToolClosed.id_polyB).add
      (ansGet_alloc_polyB (ToolClosed.id_polyB.add ToolClosed.id_polyB))).add (PolyB.const 20)
  exact ⟨A, e, fun n _ _ => h n⟩

/-- **The bound of a resumption of the branch loop** is that of `BranchResumeW` (instructions and
cells), with the builder `diagObjBuilder`, plus a constant. -/
theorem diag_branchCost_eq (C : MembershipCode O) (st : BranchSt) (a : Ans) :
    DiagW.resumeCost C (.branch st) a =
      BranchResumeW.time C diagObjBuilder st a + BranchResumeW.alloc C diagObjBuilder st a +
        20 := by
  show BranchResumeW.time C diagObjBuilder st a + 10 + BranchResumeW.alloc C diagObjBuilder st a +
    10 = _
  omega

end DiagClosed

end ShortestVectorLIP.WordRAM.SW19W
