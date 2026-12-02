import ShortestVectorLIP.WordRAM.SW19.CoHyperCost
import ShortestVectorLIP.WordRAM.SW19.CoCostProcs

/-!
# [SW19, Lemma 12] on the word RAM: the cost fact of CL_Hyper (M9, W7)

The cost fact `CostProcOK` (`WordRAM/SW19/CoCostBound.lean`) of the transitions `hyperTrans C` of
CL_Hyper (`WordRAM/SW19/CoHyperTrans.lean`): one cost shape `A · 2^{e N} · (s + 1)^e` bounds the
start time of every request `.hyper N x D` with `SizeOK N s` and the resume time of every suspended
state of such a request. The kinds of states are bounded as follows.

* The first transition (`HyperClosed.hyperStart_cost_closed`): polynomial in `N`,
  `|D.2| ≤ sizeGens`, `|K| ≤ sizeLen N s = s · 2^{3N}` and the number of branches
  `hyperEll D A ≤ 2^N` (`length_subsetOrbit_le_two_pow`).
* The kinds `0`–`2` (`HyperClosed.hyperResume_simple_closed`): polynomial in `N`.
* The branch loop (kind `3`): one resumption of `BranchResumeW` with the builder `hyperObjW`
  (`BranchCost.resume_time_le`, `resume_alloc_le`, `HyperClosed.hyperObj_time_closed`), at most
  `2^N` branches (`length_branches_le_two_pow_deg`) with answers of at most `(2N)²` generators
  (`GensOK`, `length_branches_snd_le`) and an object of tree size at most `sizeSerObj N s`
  (`SizeOK.objSize_hyperPair_le`). The resume time depends on the answer, so the request of the
  suspended state is needed: `cost_mem_suspensions_hyperCo` is `mem_suspensions_hyperCo` with the
  pair in the branch case (as `cost_mem_suspensions_diagCo`).
* The bundles (kind `4`): the explicit sums of `HyperW.mixedTime` and `HyperW.mixedAlloc` over the
  bundles `bs` (`HyperW.mixT`, `mixA`, `mixL`), bounded bundle by bundle by the closed form
  `CostHyper.mixStep_cost_closed` (polynomial in `N`, `|b|`, `hyperGens b` and the tree size of
  `hyperEmb ⟨b, A₂⟩`). Every bundle is a sublist of `K` (`sublist_of_mem_hyperBundles`), so
  `|bs| ≤ |K|`, `|b| ≤ |K|`, `hyperGens b ≤ |K| · sizeGens N s`, and the tree size is at most
  `sizeSerObj N s` (`SizeOK.objSize_hyperEmb_le`).

All bounds are in the degree `N` and the size `s` (permutation entries are single words). It proves
no numbered statement of [SW19] or of the paper.

## Main results

* `cost_mem_suspensions_hyperCo`: the suspended pairs of CL_Hyper.
* `CostHyper.mixStep_cost_closed`, **`CostHyper.cost_hyper_bund`** (the kind-`4` bound),
  `CostHyper.cost_hyper_branch`, `CostHyper.cost_hyper_simple`, `CostHyper.cost_hyper_start`,
  `CostHyper.cost_hyper_resume`.
* **`costProcOK_hyper C : CostProcOK O (hyperProc O).bound (hyperTrans C)`.**
-/

namespace ShortestVectorLIP.WordRAM.SW19W

open ShortestVectorLIP.WordRAM Algorithm Algorithm.SW19 Algorithm.SW19.CLHyper

variable {O : MembershipOracle}

/-! ### The suspended pairs -/

/-- **The suspended pairs of CL_Hyper** at `(x, Δρ)`: as `mem_suspensions_hyperCo`, with the request
of the branch loop in the branch case (waiting for the answer to branch `j`). -/
theorem cost_mem_suspensions_hyperCo (f : Req → Ans) (N : ℕ) (x : HyperInst N) (D : LCoset N)
    (p : Req × HyperSt)
    (hp : p ∈ GYield.suspensions (hyperCo O).resume f (hyperBound O (.hyper N x D))
      ((hyperCo O).start (.hyper N x D))) :
    p.2 = .final N ∨
      (∃ j < (hyperBaseList (liftLabel O) x).length,
        p.2 = .iterInt N ((hyperBaseList (liftLabel O) x).drop (j + 1))) ∨
      (∃ (j : ℕ) (hj : j < (branches O D (half D x.A)).length),
        p = (withD (.hyper N x D) (branches O D (half D x.A))[j],
          .branch (BranchCost.suspSt f (.hyper N x D) (branches O D (half D x.A)) j))) ∨
      (∃ j < (hyperBundles (minOrbit D x.A) x.K).length,
        p.2 = hyperBundSt f N D (minOrbit D x.A) (x.A \ minOrbit D x.A)
          (hyperBundles (minOrbit D x.A) x.K) j) ∨
      ∃ j < (hyperInstsOf f N D (minOrbit D x.A) (x.A \ minOrbit D x.A)
          (hyperBundles (minOrbit D x.A) x.K) O).length,
        p.2 = .iterHyp N ((hyperInstsOf f N D (minOrbit D x.A) (x.A \ minOrbit D x.A)
          (hyperBundles (minOrbit D x.A) x.K) O).drop (j + 1)) := by
  change p ∈ GYield.suspensions (hyperResume O) f (hyperBound O (.hyper N x D))
    (hyperStart O (.hyper N x D)) at hp
  rw [hyperStart_hyper] at hp
  have hb := hyperBound_hyper (O := O) N x D
  by_cases h₁ : x.K.isEmpty = true
  · rw [ite_eq_left h₁, GYield.suspensions_done] at hp
    exact absurd hp List.not_mem_nil
  · rw [ite_eq_right h₁] at hp
    by_cases h₂ : x.A.card ≤ 1
    · rw [ite_eq_left h₂] at hp
      have hle : (hyperBaseList (liftLabel O) x).length ≤ hyperBound O (.hyper N x D) := by
        rw [length_hyperBaseList, hb]; omega
      rw [hyperSusp_of_le (run_hyperIterInt f N _ D) hle] at hp
      exact Or.inr (Or.inl (mem_suspensions_hyperIterInt f N _ D p hp))
    · rw [ite_eq_right h₂] at hp
      by_cases h₃ : minOrbit D x.A = x.A
      · rw [ite_eq_left h₃, suspensions_coMapSt (fun st a => hyperResume_branch st a)] at hp
        obtain ⟨⟨q, st⟩, hq, rfl⟩ := List.mem_map.1 hp
        have hrun := run_branch (O := O) f (.hyper N x D) (branches O D (half D x.A))
        have hle : (branches O D (half D x.A)).length ≤ hyperBound O (.hyper N x D) := by
          rw [hb]; omega
        rw [hyperSusp_of_le hrun hle] at hq
        obtain ⟨j, hj, hqst⟩ := mem_suspensions_branch f (.hyper N x D) _ (q, st) hq
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hqst
        exact Or.inr (Or.inr (Or.inl ⟨j, hj, rfl⟩))
      · rw [ite_eq_right h₃, hyperIntransStart] at hp
        by_cases h₄ : (hyperBundles (minOrbit D x.A) x.K).length = x.K.length
        · rw [ite_eq_left h₄, hb, show (branches O D (half D x.A)).length +
            4 * x.K.length + 2 = ((branches O D (half D x.A)).length + 4 * x.K.length + 1) + 1
            by omega, GYield.suspensions_succ_call, List.mem_cons] at hp
          rcases hp with rfl | hp
          · exact Or.inl rfl
          · rw [show hyperResume O (.final N) (f (.hyper N ⟨x.K, minOrbit D x.A⟩ D)) =
              .done ⟨N, (f (.hyper N ⟨x.K, minOrbit D x.A⟩ D)).get N⟩ from rfl,
              GYield.suspensions_done] at hp
            exact absurd hp List.not_mem_nil
        · rw [ite_eq_right h₄] at hp
          by_cases h₅ : (hyperBundles (minOrbit D x.A) x.K).length = 1
          · rw [ite_eq_left h₅, hb, show (branches O D (half D x.A)).length +
              4 * x.K.length + 2 = ((branches O D (half D x.A)).length + 4 * x.K.length + 1) + 1
              by omega, GYield.suspensions_succ_call, List.mem_cons] at hp
            rcases hp with rfl | hp
            · exact Or.inl rfl
            · rw [show hyperResume O (.final N) (f (.hyper N ⟨x.K, x.A \ minOrbit D x.A⟩ D)) =
                .done ⟨N, (f (.hyper N ⟨x.K, x.A \ minOrbit D x.A⟩ D)).get N⟩ from rfl,
                GYield.suspensions_done] at hp
              exact absurd hp List.not_mem_nil
          · rw [ite_eq_right h₅,
              hyperSusp_of_le (run_hyperBundStart f N D _ _ _) (hyperBund_fuel_le f N x D _ _)]
              at hp
            exact Or.inr (Or.inr (Or.inr (mem_suspensions_hyperBundStart f N D _ _ _ p hp)))

namespace CostHyper

/-! ### Size facts -/

/-- `sizeLen N s = s · 2^{3N}` is shaped. -/
theorem sizeLen_le_costShape {N s : ℕ} : sizeLen N s ≤ costShape (3 ^ 3) 3 N s :=
  sizeLen_le_citedExpPolyBound.trans (citedExpPolyBound_eq_costShape 3 N s).le

/-- `sizeSerObj N s` is shaped. -/
theorem sizeSerObj_le_costShape {N s : ℕ} (hN : N ≤ s) : sizeSerObj N s ≤ costShape (3 ^ 3) 3 N s :=
  (sizeSerObj_le_citedExpPolyBound hN).trans (citedExpPolyBound_eq_costShape 3 N s).le

/-- The generators of the cosets of a hypergraph whose cosets have at most `g` generators each. -/
theorem hyperGens_le_mul {N g : ℕ} {K : List (LCoset N × Finset (Fin N))}
    (h : ∀ e ∈ K, e.1.2.length ≤ g) : hyperGens K ≤ K.length * g :=
  CLSet.sum_map_le_mul h

/-- **The bundles under the size invariant**: at most `sizeLen N s` of them, each with at most
`sizeLen N s` hyperedges and `sizeLen N s · sizeGens N s` generators, and relabeled objects of tree
size at most `sizeSerObj N s`. -/
theorem bundles_le {N s : ℕ} {x : HyperInst N} {D : LCoset N} (hs : SizeOK N s (.hyper N x D))
    (A₁ A₂ : Finset (Fin N)) :
    (hyperBundles A₁ x.K).length ≤ sizeLen N s ∧
      ∀ b ∈ hyperBundles A₁ x.K, b.length ≤ sizeLen N s ∧
        hyperGens b ≤ sizeLen N s * sizeGens N s ∧ HyperW.mixObjSize A₂ b ≤ sizeSerObj N s := by
  obtain ⟨-, hK, -, -, hE⟩ := hs.hyper_le
  refine ⟨(length_hyperBundles_le A₁ x.K).trans hK, fun b hb => ?_⟩
  have hsub := sublist_of_mem_hyperBundles hb
  have hbl : b.length ≤ sizeLen N s := hsub.length_le.trans hK
  refine ⟨hbl, ?_, SizeOK.objSize_hyperEmb_le hs hsub A₂⟩
  exact (hyperGens_le_mul fun e he => (hE e (hsub.subset he)).1).trans
    (Nat.mul_le_mul_right _ hbl)

/-! ### The bundles (kind `4`) -/

/-- **Closed form of one bundle**: `HyperEmbW`, `SerW` on the relabeled object and `HyperSplitW`,
polynomial in the degree, the hyperedges, the generators and the tree size. -/
theorem mixStep_cost_closed (C : MembershipCode O) :
    ∃ A e, ∀ (N : ℕ) (A₂ : Finset (Fin N)) (b : List (LCoset N × Finset (Fin N))),
      HyperW.mixStepTime C A₂ b + HyperW.mixStepAlloc C A₂ b ≤
        A * (N + b.length + hyperGens b + HyperW.mixObjSize A₂ b + 1) ^ e := by
  obtain ⟨A, e, h⟩ : PolyB (fun p : ℕ × ℕ × ℕ × ℕ => p.1 + p.2.1 + p.2.2.1 + p.2.2.2)
      (fun p => HyperEmbW.time p.1 p.2.1 p.2.2.1 + SerW.time C p.1 p.2.2.2 +
        HyperSplitW.time p.1 + 80 + (HyperEmbW.alloc p.1 p.2.1 p.2.2.1 +
          SerW.alloc C p.1 p.2.2.2 + HyperSplitW.alloc p.1 + 7)) := by
    have := HyperClosed.quad_fst_polyB; have := HyperClosed.quad_snd_polyB
    have := HyperClosed.quad_thd_polyB; have := HyperClosed.quad_fth_polyB; fun_prop
  exact ⟨A, e, fun N A₂ b => h (N, b.length, hyperGens b, HyperW.mixObjSize A₂ b)⟩

/-- **The resume bound of the bundle states** (kind `4`): the next bundle, or the classes of the
case `1 < s < t` after the last one (`HyperW.mixedTime`, `HyperW.mixedAlloc`), for at most
`sizeLen N s` bundles of at most `sizeLen N s` hyperedges, `sizeLen N s · sizeGens N s` generators
and relabeled objects of tree size at most `sizeSerObj N s`. -/
theorem cost_hyper_bund (C : MembershipCode O) :
    ∃ A e, ∀ (N s : ℕ) (D : LCoset N) (A₁ A₂ : Finset (Fin N))
      (bs : List (List (LCoset N × Finset (Fin N)))) (j : ℕ) (acc : List (LCoset N)) (a : Ans),
      N ≤ s → bs.length ≤ sizeLen N s →
      (∀ b ∈ bs, b.length ≤ sizeLen N s ∧ hyperGens b ≤ sizeLen N s * sizeGens N s ∧
        HyperW.mixObjSize A₂ b ≤ sizeSerObj N s) →
      HyperW.hyperResumeTime C (.bund N D A₁ A₂ bs j acc) a ≤ costShape A e N s := by
  obtain ⟨A1, e1, h1⟩ := mixStep_cost_closed C
  obtain ⟨A3, e3, h3⟩ : PolyB (fun p : ℕ × ℕ => p.1 + p.2)
      (fun p => CoSet.OrdClassesW.time p.1 p.2) := by
    have := ToolClosed.pair_fst_polyB; have := ToolClosed.pair_snd_polyB; fun_prop
  obtain ⟨A4, e4, h4⟩ : PolyB (fun p : ℕ × ℕ => p.1 + p.2)
      (fun p => CoSet.OrdClassesW.alloc p.1) := by
    have := ToolClosed.pair_fst_polyB; fun_prop
  obtain ⟨A5, e5, h5⟩ : PolyB (fun p : ℕ × ℕ => p.1 + p.2) (fun p => HyperW.bundLoadTime p.1 +
      HyperW.bundLoadAlloc p.1 + HyperW.bundNextTime + HyperW.bundNextAlloc) := by
    have := ToolClosed.pair_fst_polyB
    unfold HyperW.bundLoadTime HyperW.bundLoadAlloc HyperW.bundNextTime HyperW.bundNextAlloc
    fun_prop
  exact ⟨_, _, fun N s D A₁ A₂ bs j acc a hN hbs hb => by
    have hL : sizeLen N s ≤ costShape (3 ^ 3) 3 N s := sizeLen_le_costShape
    have hG : sizeGens N s ≤ costShape 5 2 N s := sizeGens_le_costShape hN
    have hS : sizeSerObj N s ≤ costShape (3 ^ 3) 3 N s := sizeSerObj_le_costShape hN
    have hN1 : N ≤ costShape 1 1 N s := le_costShape_size hN
    have hB := hbs.trans hL
    have hstep := fun (b : List (LCoset N × Finset (Fin N))) (hb' : b ∈ bs) =>
      (h1 N A₂ b).trans (costShape_poly A1 e1 (costShape_add_le (costShape_add_le
        (costShape_add_le hN1 ((hb b hb').1.trans hL))
        ((hb b hb').2.1.trans (costShape_mul_le hL hG)))
        ((hb b hb').2.2.trans hS)))
    have hMT := (CLSet.sum_map_le_mul (l := bs) (f := HyperW.mixStepTime C A₂)
      fun b hb' => (Nat.le_add_right _ _).trans (hstep b hb')).trans (costShape_mul_le hB le_rfl)
    have hMA := (CLSet.sum_map_le_mul (l := bs) (f := HyperW.mixStepAlloc C A₂)
      fun b hb' => (Nat.le_add_left _ _).trans (hstep b hb')).trans (costShape_mul_le hB le_rfl)
    have hML := (CLSet.sum_map_le_mul (l := bs)
      (f := fun b => (N * N * N + N + 3) * HyperW.mixObjSize A₂ b)
      fun b hb' => Nat.mul_le_mul_left _ (hb b hb').2.2).trans
        (costShape_mul_le hB (costShape_mul_le (costShape_add_le (costShape_add_le
          (costShape_mul_le (costShape_mul_le hN1 hN1) hN1) hN1) (le_costShape_const 3 N s)) hS))
    have hOC : CoSet.OrdClassesW.time bs.length (HyperW.mixL A₂ bs) ≤ _ :=
      (h3 (bs.length, HyperW.mixL A₂ bs)).trans (costShape_poly A3 e3 (costShape_add_le hB hML))
    have hOA : CoSet.OrdClassesW.alloc bs.length ≤ _ :=
      (h4 (bs.length, 0)).trans (costShape_poly A4 e4 hB)
    have hL5 : HyperW.bundLoadTime N + HyperW.bundLoadAlloc N + HyperW.bundNextTime +
        HyperW.bundNextAlloc ≤ _ := (h5 (N, 0)).trans (costShape_poly A5 e5 hN1)
    have hT : HyperW.mixedTime C A₂ bs ≤ _ :=
      costShape_add_le (costShape_add_le (costShape_add_le (costShape_add_le
        (costShape_mul_le hB (costShape_add_le hMT (le_costShape_const 2 N s)))
        (le_costShape_const 4 N s))
        (costShape_add_le (costShape_add_le (costShape_mul_le hB (le_costShape_const 25 N s)) hOC)
          (le_costShape_const 30 N s)))
        (costShape_add_le (costShape_mul_le hB (le_costShape_const 25 N s))
          (le_costShape_const 50 N s)))
        (le_costShape_const 4 N s)
    have hA : HyperW.mixedAlloc C A₂ bs ≤ _ :=
      costShape_add_le (costShape_add_le (costShape_mul_le hB hMA)
        (costShape_add_le (costShape_add_le (le_costShape_const 2 N s)
          (costShape_mul_le (le_costShape_const 3 N s) hB)) hOA))
        (costShape_add_le (costShape_mul_le (le_costShape_const 4 N s) hB)
          (le_costShape_const 12 N s))
    exact costShape_add_le (costShape_add_le (costShape_add_le hL5 hT) hA)
      (le_costShape_const 30 N s)⟩

/-! ### The branch loop (kind `3`), the kinds `0`–`2`, the first transition -/

/-- **The resume bound of the branch loop of CL_Hyper**: the builder `hyperObjW` on `(x, Δρ)`,
`SerW` on an object of tree size at most `sizeSerObj N s`, `LexCmpW` on its key, and `MergeW` on at
most `2^N` answers of at most `(2N)²` generators each. -/
theorem cost_hyper_branch (C : MembershipCode O) :
    ∃ A e, ∀ (N s : ℕ) (f : Req → Ans) (x : HyperInst N) (D : LCoset N) (j : ℕ)
      (hj : j < (branches O D (half D x.A)).length), N ≤ s → SizeOK N s (.hyper N x D) →
      (∀ t, GensOK f t) →
      HyperW.hyperResumeTime C
          (.branch (BranchCost.suspSt f (.hyper N x D) (branches O D (half D x.A)) j))
          (f (withD (.hyper N x D) (branches O D (half D x.A))[j])) ≤
        costShape A e N s := by
  obtain ⟨A1, e1, h1⟩ := BranchCost.resume_time_le C hyperObjW
  obtain ⟨A2, e2, h2⟩ := BranchCost.resume_alloc_le C hyperObjW
  obtain ⟨A3, e3, h3⟩ := HyperClosed.hyperObj_time_closed
  obtain ⟨A4, e4, h4⟩ := HyperClosed.hyperObj_alloc_closed
  exact ⟨_, _, fun N s f x D j hj hN hs hg => by
    obtain ⟨-, hK, -, hD, hE⟩ := hs.hyper_le
    have hN1 : N ≤ costShape 1 1 N s := le_costShape_size hN
    have hM : N + N ≤ costShape 2 1 N s := cost_le_costShape_two (by omega)
    have hL : (branches O D (half D x.A)).length ≤ costShape 1 1 N s :=
      le_costShape_two_pow ((length_branches_le_two_pow_deg O D _).trans_eq (by rw [one_mul]))
    have hno : Keys.objSize (reqObj (.hyper N x D)) ≤ sizeSerObj N s :=
      SizeOK.objSize_hyperPair_le hs
    have hnoS : sizeSerObj N s ≤ costShape (3 ^ 3) 3 N s := sizeSerObj_le_costShape hN
    have hgb : ∀ c ∈ branches O D (half D x.A),
        (branchAns f (.hyper N x D) c).2.length ≤ (N + N) * (N + N) := fun c hc =>
      (hg (.hyper N x c)).trans (max_le ((length_branches_snd_le O D _ hc).trans
        (Nat.mul_le_mul (Nat.le_add_right N N) (Nat.le_add_right N N))) le_rfl)
    have hG := costShape_succ_le (costShape_mul_le hM hM)
    have hKs : x.K.length ≤ costShape (3 ^ 3) 3 N s := hK.trans sizeLen_le_costShape
    have hKg : hyperGens x.K ≤ _ := (hyperGens_le_mul fun e he => (hE e he).1).trans
      (costShape_mul_le hKs (sizeGens_le_costShape hN))
    have hDs := hD.trans (sizeGens_le_costShape hN)
    have ht := h1 f (.hyper N x D) _ j hj _ _ hno hgb
    have ha := h2 f (.hyper N x D) _ j hj _ _ hno hgb
    have hx1 := costShape_add_le (costShape_add_le (costShape_add_le (costShape_add_le hN1 hnoS)
      (costShape_mul_le (costShape_add_le (costShape_add_le
        (costShape_mul_le (costShape_mul_le hN1 hN1) hN1) hN1) (le_costShape_const 3 N s)) hnoS))
        hL)
      (costShape_mul_le hL hG)
    have hx2 := costShape_add_le (costShape_add_le (costShape_add_le hN1 hnoS) hL)
      (costShape_mul_le hL hG)
    have hb3 : hyperObjW.time (.hyper N x D) ≤ _ :=
      (h3 N x D).trans (costShape_poly A3 e3
        (costShape_add_le (costShape_add_le (costShape_add_le hN1 hKs) hKg) hDs))
    have hb4 : hyperObjW.alloc (.hyper N x D) ≤ _ :=
      (h4 N x D).trans (costShape_poly A4 e4
        (costShape_add_le (costShape_add_le (costShape_add_le hN1 hKs) hKg) hDs))
    have hT := ht.trans (costShape_add_le hb3 (costShape_poly A1 e1 hx1))
    have hA := ha.trans (costShape_add_le hb4 (costShape_poly A2 e2 hx2))
    exact costShape_add_le (costShape_add_le hT hA) (le_costShape_const 30 N s)⟩

/-- The resume bound of the kinds `0`–`2` (`final`, `iterInt`, `iterHyp`): polynomial in the
degree. -/
theorem cost_hyper_simple (C : MembershipCode O) :
    ∃ A e, ∀ (N s : ℕ) (st : HyperSt) (a : Ans), N ≤ s →
      (st = .final N ∨ (∃ rest, st = .iterInt N rest) ∨ ∃ rest, st = .iterHyp N rest) →
      HyperW.hyperResumeTime C st a ≤ costShape A e N s := by
  obtain ⟨A, e, h⟩ := HyperClosed.hyperResume_simple_closed C
  refine ⟨A * (1 + 1) ^ e, 1 * e, fun N s st a hN hst => ?_⟩
  have hp := costShape_poly A e (le_costShape_size (N := N) hN)
  rcases hst with rfl | ⟨rest, rfl⟩ | ⟨rest, rfl⟩
  · exact (h N [] [] a).1.trans hp
  · exact (h N rest [] a).2.1.trans hp
  · exact (h N [] rest a).2.2.trans hp

/-- **The start bound of CL_Hyper**: polynomial in the degree, `|D.2| ≤ sizeGens N s`,
`|K| ≤ sizeLen N s` and at most `2^N` branches. -/
theorem cost_hyper_start (C : MembershipCode O) : ∃ A e, CostStartOK (hyperTrans C) A e := by
  obtain ⟨A, e, h⟩ := HyperClosed.hyperStart_cost_closed C
  exact ⟨_, _, fun w N s r hr hN hs => by
    cases r with
    | hyper M x D =>
      obtain ⟨hM, hD, hK, -⟩ := hs
      have h1 : M ≤ costShape 1 1 N s := le_costShape_size (by omega)
      have h2 := hD.trans (sizeGens_le_costShape hN)
      have h3 : x.K.length ≤ costShape (3 ^ 3) 3 N s := hK.trans sizeLen_le_costShape
      have h4 : HyperW.hyperEll D x.A ≤ costShape 1 1 N s :=
        le_costShape_two_pow ((length_subsetOrbit_le_two_pow _ _).trans_eq (by rw [one_mul, hM]))
      exact (h M D.2.length x.K.length (HyperW.hyperEll D x.A)).trans
        (costShape_poly A e (costShape_add_le (costShape_add_le (costShape_add_le h1 h2) h3) h4))
    | point N v D => simp [Req.rank] at hr
    | diag n A D => simp [Req.rank] at hr
    | int N T D => simp [Req.rank] at hr
    | set N x D => simp [Req.rank] at hr
    | obj N X D => simp [Req.rank] at hr⟩

/-- **The resume bound of CL_Hyper**: the kinds `0`–`2`, the branch loop and the bundles. -/
theorem cost_hyper_resume (C : MembershipCode O) :
    ∃ A e, CostResumeOK O (hyperProc O).bound (hyperTrans C) A e := by
  obtain ⟨As, es, hsi⟩ := cost_hyper_simple C
  obtain ⟨Ab, eb, hbr⟩ := cost_hyper_branch C
  obtain ⟨Au, eu, hbu⟩ := cost_hyper_bund C
  refine ⟨As + Ab + Au, max es (max eb eu), fun w N s f r r' st hr hN hs hg _ _ hp => ?_⟩
  cases r with
  | hyper M x D =>
    have hM : M = N := hs.1
    subst hM
    rcases cost_mem_suspensions_hyperCo f M x D (r', st) hp with
      h | ⟨j, hj, h⟩ | ⟨j, hj, h⟩ | ⟨j, hj, h⟩ | ⟨j, hj, h⟩
    · exact costShape_le_of_le (hsi M s st (f r') hN (Or.inl h)) (by omega) (by omega)
    · exact costShape_le_of_le (hsi M s st (f r') hN (Or.inr (Or.inl ⟨_, h⟩))) (by omega)
        (by omega)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact costShape_le_of_le (hbr M s f x D j hj hN hs hg) (by omega) (by omega)
    · dsimp only at h
      subst h
      obtain ⟨hbs, hb⟩ := bundles_le hs (minOrbit D x.A) (x.A \ minOrbit D x.A)
      exact costShape_le_of_le (hbu M s D (minOrbit D x.A) (x.A \ minOrbit D x.A)
        (hyperBundles (minOrbit D x.A) x.K) j (((hyperBundles (minOrbit D x.A) x.K).take j).map
          (hyperBundAns f M D (x.A \ minOrbit D x.A))).reverse (f r') hN hbs hb) (by omega)
        (by omega)
    · exact costShape_le_of_le (hsi M s st (f r') hN (Or.inr (Or.inr ⟨_, h⟩))) (by omega)
        (by omega)
  | point N v D => simp [Req.rank] at hr
  | diag n A D => simp [Req.rank] at hr
  | int N T D => simp [Req.rank] at hr
  | set N x D => simp [Req.rank] at hr
  | obj N X D => simp [Req.rank] at hr

end CostHyper

/-! ### The cost fact -/

/-- **The cost fact of CL_Hyper**: single exponential in the degree (the branches of the transitive
case, `|K| ≤ s · 2^{3N}`), polynomial in the size. -/
theorem costProcOK_hyper (C : MembershipCode O) :
    CostProcOK O (hyperProc O).bound (hyperTrans C) :=
  CostProcOK.of (CostHyper.cost_hyper_start C) (CostHyper.cost_hyper_resume C)

end ShortestVectorLIP.WordRAM.SW19W
