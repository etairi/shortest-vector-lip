import ShortestVectorLIP.WordRAM.SW19.CoCostBound
import ShortestVectorLIP.WordRAM.SW19.CoBranchCost
import ShortestVectorLIP.WordRAM.SW19.CoDiag6
import ShortestVectorLIP.WordRAM.SW19.CoIntCost
import ShortestVectorLIP.WordRAM.SW19.CoPoint

/-!
# [SW19, Lemmas 3, 5, 8] on the word RAM: the cost facts of CL_Point, CL_Diag, CL_Int (M9, W7)

The global bound of `WordRAM/SW19/CoCostBound.lean` needs, for each procedure, its calls fact
`CostCallsOK` (the coroutine issues F8's exact requests `sw19Calls`) and its cost fact `CostProcOK`
(one cost shape `A · 2^{e N} · (s + 1)^e` for the start and resume times on requests with
`SizeOK N s`). This file proves both for the three finished procedures: CL_Point (`pointTrans`),
CL_Diag (`diagTrans`, whose transitive case is the branch loop, bounded by
`WordRAM/SW19/CoBranchCost.lean`) and CL_Int (`intTrans`). The parameters are bounded through F8:
the degree is `N` or `2N` (`SizeOK`), cosets and answers have at most `sizeGens N s` generators
(`SizeOK.answer_gens_le`, `GensOK`), the branches are at most `2^{2N}` (`diagEll_le_two_pow`) with
at most `(2N)²` generators each (`length_branches_snd_le`), and the object of the canonical forms
has tree size at most `sizeSerObj N s ≤ citedExpPolyBound 3 N s` (`SizeOK.objSize_diagPair_le`). It
proves no numbered statement of [SW19] or of the paper.

## Main results

* `cost_mem_calls_of_mem_suspensions`: the request of a suspended state is a request of the run.
* `cost_mem_suspensions_diagCo`: the suspended pairs of CL_Diag (with the request of the branch
  loop, which `mem_suspensions_diagCo` omits).
* `costCallsOK_point`, `costCallsOK_diag`, `costCallsOK_int`.
* **`costProcOK_point`, `costProcOK_diag`, `costProcOK_int`.**
-/

namespace ShortestVectorLIP.WordRAM.SW19W

open ShortestVectorLIP.WordRAM Algorithm Algorithm.SW19

variable {O : MembershipOracle}

/-! ### Helpers -/

/-- The request of a suspended state is a request of the run. -/
theorem cost_mem_calls_of_mem_suspensions {σ : Type} {resume : σ → Ans → GYield σ Req Ans}
    {f : Req → Ans} {k : ℕ} {y : GYield σ Req Ans} {r' : Req} {st : σ}
    (h : (r', st) ∈ GYield.suspensions resume f k y) : r' ∈ GYield.calls resume f k y := by
  rw [← GYield.map_fst_suspensions]
  exact List.mem_map_of_mem h

/-- Twice a quantity of at most the size is shaped. -/
theorem cost_le_costShape_two {N s x : ℕ} (h : x ≤ s + s) : x ≤ costShape 2 1 N s := by
  have h1 := le_costShape_size (N := N) (le_refl s)
  have h2 := costShape_add_le h1 h1
  exact h.trans h2

/-! ### CL_Point -/

/-- **The calls of CL_Point** (none) are the exact requests. -/
theorem costCallsOK_point : CostCallsOK O 0 (pointProc O).co (pointProc O).bound := by
  intro f r hr
  cases r with
  | point N v D => rfl
  | diag n A D => simp [Req.rank] at hr
  | int N T D => simp [Req.rank] at hr
  | hyper N x D => simp [Req.rank] at hr
  | set N x D => simp [Req.rank] at hr
  | obj N X D => simp [Req.rank] at hr

/-- The start bound of CL_Point. -/
theorem cost_point_start (C : MembershipCode O) : ∃ A e, CostStartOK (pointTrans C) A e := by
  obtain ⟨A, e, h⟩ := PointClosed.pointStart_cost_closed C
  exact ⟨_, _, fun w N s r hr hN hs => by
    cases r with
    | point M v D =>
      obtain ⟨hM, hD⟩ := hs
      have h1 : M ≤ costShape 2 1 N s := cost_le_costShape_two (by omega)
      have h2 := hD.trans (sizeGens_le_costShape hN)
      exact (h M D.2.length).trans (costShape_poly A e (costShape_add_le h1 h2))
    | diag n A D => simp [Req.rank] at hr
    | int N T D => simp [Req.rank] at hr
    | hyper N x D => simp [Req.rank] at hr
    | set N x D => simp [Req.rank] at hr
    | obj N X D => simp [Req.rank] at hr⟩

/-- **The cost fact of CL_Point**: the start time is polynomial in the degree (`N` or `2N`) and the
generators of `Δρ`; there is no resumption. -/
theorem costProcOK_point (C : MembershipCode O) :
    CostProcOK O (pointProc O).bound (pointTrans C) :=
  CostProcOK.of (cost_point_start C) ⟨0, 0, fun _ _ _ _ _ _ st => Empty.elim st⟩

/-! ### CL_Int -/

/-- **The calls of CL_Int** (one request of CL_Diag) are the exact requests. -/
theorem costCallsOK_int : CostCallsOK O 2 (intProc O).co (intProc O).bound := by
  intro f r hr
  cases r with
  | int N T D => exact calls_intCo_eq_sw19Calls f N T D
  | point N v D => simp [Req.rank] at hr
  | diag n A D => simp [Req.rank] at hr
  | hyper N x D => simp [Req.rank] at hr
  | set N x D => simp [Req.rank] at hr
  | obj N X D => simp [Req.rank] at hr

/-- The start bound of CL_Int. -/
theorem cost_int_start (C : MembershipCode O) : ∃ A e, CostStartOK (intTrans C) A e := by
  obtain ⟨A, e, h⟩ := IntClosed.intStart_cost_closed C
  exact ⟨_, _, fun w N s r hr hN hs => by
    cases r with
    | int M T D =>
      obtain ⟨hM, hT, hD⟩ := hs
      have h1 : M ≤ costShape 1 1 N s := le_costShape_size (by omega)
      have h2 := hD.trans (sizeGens_le_costShape hN)
      have h3 := hT.trans (sizeGens_le_costShape hN)
      exact (h M D.2.length T.2.length).trans
        (costShape_poly A e (costShape_add_le (costShape_add_le h1 h2) h3))
    | point N v D => simp [Req.rank] at hr
    | diag n A D => simp [Req.rank] at hr
    | hyper N x D => simp [Req.rank] at hr
    | set N x D => simp [Req.rank] at hr
    | obj N X D => simp [Req.rank] at hr⟩

/-- The resume bound of CL_Int: the answer of CL_Diag has at most `sizeGens N s` generators. -/
theorem cost_int_resume (C : MembershipCode O) :
    ∃ A e, CostResumeOK O (intProc O).bound (intTrans C) A e := by
  obtain ⟨A, e, h⟩ := IntClosed.intResume_cost_closed
  exact ⟨_, _, fun w N s f r r' st hr hN hs hg _ hc hp => by
    cases r with
    | int M T D =>
      obtain ⟨hM, -, -⟩ := hs
      have hcall := cost_mem_calls_of_mem_suspensions hp
      obtain ⟨rfl, hst⟩ := Prod.mk.inj (mem_suspensions_intCo f M T D (r', st) hp)
      subst st
      have hgen := (hc _ hcall).answer_gens_le (hg _)
      have h1 : M ≤ costShape 1 1 N s := le_costShape_size (by omega)
      have h2 := hgen.trans (sizeGens_le_costShape hN)
      exact (h M _).trans (costShape_poly A e (costShape_add_le h1 h2))
    | point N v D => simp [Req.rank] at hr
    | diag n A D => simp [Req.rank] at hr
    | hyper N x D => simp [Req.rank] at hr
    | set N x D => simp [Req.rank] at hr
    | obj N X D => simp [Req.rank] at hr⟩

/-- **The cost fact of CL_Int**: polynomial in the degree and the generators of `Θτ`, `Δρ` and of
the answer of CL_Diag. -/
theorem costProcOK_int (C : MembershipCode O) : CostProcOK O (intProc O).bound (intTrans C) :=
  CostProcOK.of (cost_int_start C) (cost_int_resume C)

/-! ### CL_Diag -/

/-- **The suspended pairs of CL_Diag** at `(A, Δρ)`: the state `final n`, the state `second n A₂`,
or the branch loop waiting for the answer to branch `j`, with that branch's request (a refinement
of `mem_suspensions_diagCo`, which omits the request). -/
theorem cost_mem_suspensions_diagCo (f : Req → Ans) (n : ℕ) (A : Finset (Fin n))
    (D : LCoset (n + n)) (p : Req × DiagSt)
    (hp : p ∈ GYield.suspensions (diagCo O).resume f (diagBound O (.diag n A D))
      ((diagCo O).start (.diag n A D))) :
    p.2 = .final n ∨ p.2 = .second n (diagRest minOrbit A D) ∨
      ∃ (j : ℕ) (hj : j < (branches O D (half D (liftV A))).length),
        p = (withD (.diag n A D) (branches O D (half D (liftV A)))[j],
          .branch (BranchCost.suspSt f (.diag n A D) (branches O D (half D (liftV A))) j)) := by
  change p ∈ GYield.suspensions (diagResume O) f (diagBound O (.diag n A D))
    (diagStart O (.diag n A D)) at hp
  have hb : diagBound O (.diag n A D) = (branches O D (half D (liftV A))).length + 1 + 1 := rfl
  by_cases hA : A.Nonempty
  · by_cases h1 : A.card = 1
    · rw [diagStart_diag, dite_eq_left hA, ite_eq_left h1, hb, GYield.suspensions_succ_call,
        diagResume_final, GYield.suspensions_done, List.mem_singleton] at hp
      exact Or.inl (by rw [hp])
    · by_cases ht : minOrbit D (liftV A) = liftV A
      · rw [diagStart_diag, dite_eq_left hA, ite_eq_right h1, ite_eq_left ht,
          suspensions_coMapSt (fun st a => diagResume_branch st a)] at hp
        obtain ⟨⟨q, st⟩, hq, rfl⟩ := List.mem_map.1 hp
        have hrun := run_branch (O := O) f (.diag n A D) (branches O D (half D (liftV A)))
        obtain ⟨m, hm⟩ : ∃ m, diagBound O (.diag n A D) =
            (branches O D (half D (liftV A))).length + m := ⟨2, hb⟩
        rw [hm] at hq
        have hq' := cast (congrArg (fun L => (q, st) ∈ L) (coSuspensions_mono hrun m)) hq
        obtain ⟨j, hj, hqst⟩ := mem_suspensions_branch f (.diag n A D) _ (q, st) hq'
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hqst
        exact Or.inr (Or.inr ⟨j, hj, rfl⟩)
      · rw [diagStart_diag, dite_eq_left hA, ite_eq_right h1, ite_eq_right ht, hb,
          GYield.suspensions_succ_call, diagResume_second, GYield.suspensions_succ_call,
          diagResume_final, GYield.suspensions_done] at hp
        rcases List.mem_cons.1 hp with rfl | hp
        · exact Or.inr (Or.inl rfl)
        · rw [List.mem_singleton] at hp
          exact Or.inl (by rw [hp])
  · rw [diagStart_diag, dite_eq_right hA, GYield.suspensions_done] at hp
    exact absurd hp List.not_mem_nil

/-- **The calls of CL_Diag** are the exact requests. -/
theorem costCallsOK_diag : CostCallsOK O 1 (diagProc O).co (diagProc O).bound := by
  intro f r hr
  cases r with
  | diag n A D => exact calls_diagCo f n A D
  | point N v D => simp [Req.rank] at hr
  | int N T D => simp [Req.rank] at hr
  | hyper N x D => simp [Req.rank] at hr
  | set N x D => simp [Req.rank] at hr
  | obj N X D => simp [Req.rank] at hr

/-- The start bound of CL_Diag: at most `2^{2N}` branches. -/
theorem cost_diag_start (C : MembershipCode O) : ∃ A e, CostStartOK (diagTrans C) A e := by
  obtain ⟨A, e, h⟩ := DiagClosed.diag_startCost_closed C
  exact ⟨_, _, fun w N s r hr hN hs => by
    cases r with
    | diag n A' D =>
      obtain ⟨hn, hD⟩ := hs
      have h1 : n ≤ costShape 1 1 N s := le_costShape_size (by omega)
      have h2 := hD.trans (sizeGens_le_costShape hN)
      have h3 : diagEll D A' ≤ costShape 1 2 N s :=
        le_costShape_two_pow ((diagEll_le_two_pow D A').trans_eq (by rw [hn, two_mul]))
      exact (h n D.2.length (diagEll D A')).trans
        (costShape_poly A e (costShape_add_le (costShape_add_le h1 h2) h3))
    | point N v D => simp [Req.rank] at hr
    | int N T D => simp [Req.rank] at hr
    | hyper N x D => simp [Req.rank] at hr
    | set N x D => simp [Req.rank] at hr
    | obj N X D => simp [Req.rank] at hr⟩

/-- The resume bound of CL_Diag in the state `final n`. -/
theorem cost_diag_final (C : MembershipCode O) :
    ∃ A e, ∀ (N s n : ℕ) (a : Ans), N ≤ s → n = N →
      DiagW.resumeCost C (.final n) a ≤ costShape A e N s := by
  obtain ⟨A, e, h⟩ := DiagClosed.diag_finalCost_closed C
  exact ⟨_, _, fun N s n a hN hn =>
    (h n a).trans (costShape_poly A e (le_costShape_size (by omega)))⟩

/-- The resume bound of CL_Diag in the state `second n A₂`. -/
theorem cost_diag_second (C : MembershipCode O) :
    ∃ A e, ∀ (N s n : ℕ) (A₂ : Finset (Fin n)) (a : Ans), N ≤ s → n = N →
      DiagW.resumeCost C (.second n A₂) a ≤ costShape A e N s := by
  obtain ⟨A, e, h⟩ := DiagClosed.diag_secondCost_closed C
  exact ⟨_, _, fun N s n A₂ a hN hn =>
    (h n A₂ a).trans (costShape_poly A e (le_costShape_size (by omega)))⟩

/-- **The resume bound of the branch loop of CL_Diag**: the builder (`DiagObjW`), `SerW` on an
object of tree size at most `sizeSerObj N s`, `LexCmpW` on its key, and `MergeW` on at most
`2^{2N}` answers of at most `(2N)²` generators each. -/
theorem cost_diag_branch (C : MembershipCode O) :
    ∃ A e, ∀ (N s : ℕ) (f : Req → Ans) (n : ℕ) (A' : Finset (Fin n)) (D : LCoset (n + n))
      (j : ℕ) (hj : j < (branches O D (half D (liftV A'))).length), N ≤ s →
      SizeOK N s (.diag n A' D) → (∀ t, GensOK f t) →
      DiagW.resumeCost C
          (.branch (BranchCost.suspSt f (.diag n A' D) (branches O D (half D (liftV A'))) j))
          (f (withD (.diag n A' D) (branches O D (half D (liftV A')))[j])) ≤
        costShape A e N s := by
  obtain ⟨A1, e1, h1⟩ := BranchCost.resume_time_le C diagObjBuilder
  obtain ⟨A2, e2, h2⟩ := BranchCost.resume_alloc_le C diagObjBuilder
  obtain ⟨A3, e3, h3⟩ := DiagClosed.diag_objTime_closed
  obtain ⟨A4, e4, h4⟩ := DiagClosed.diag_objAlloc_closed
  exact ⟨_, _, fun N s f n A' D j hj hN hs hg => by
    have hn : n = N := hs.1
    have hD := hs.2
    have hM : n + n ≤ costShape 2 1 N s := cost_le_costShape_two (by omega)
    have hn1 : n ≤ costShape 1 1 N s := le_costShape_size (by omega)
    have hL : (branches O D (half D (liftV A'))).length ≤ costShape 1 2 N s := by
      refine le_costShape_two_pow ?_
      rw [length_branches_diag]
      exact (diagEll_le_two_pow D A').trans_eq (by rw [hn, two_mul])
    have hno : Keys.objSize (reqObj (.diag n A' D)) ≤ sizeSerObj N s :=
      SizeOK.objSize_diagPair_le hs
    have hnoS : sizeSerObj N s ≤ costShape (3 ^ 3) 3 N s :=
      (sizeSerObj_le_citedExpPolyBound hN).trans (citedExpPolyBound_eq_costShape 3 N s).le
    have hgb : ∀ c ∈ branches O D (half D (liftV A')),
        (branchAns f (.diag n A' D) c).2.length ≤ (n + n) * (n + n) := fun c hc =>
      (hg (.diag n A' c)).trans (max_le (length_branches_snd_le O D _ hc) le_rfl)
    have hG := costShape_succ_le (costShape_mul_le hM hM)
    have hD' := hD.trans (sizeGens_le_costShape hN)
    have ht := h1 f (.diag n A' D) _ j hj _ _ hno hgb
    have ha := h2 f (.diag n A' D) _ j hj _ _ hno hgb
    have hx1 := costShape_add_le (costShape_add_le (costShape_add_le (costShape_add_le hM hnoS)
      (costShape_mul_le (costShape_add_le (costShape_add_le
        (costShape_mul_le (costShape_mul_le hM hM) hM) hM) (le_costShape_const 3 N s)) hnoS)) hL)
      (costShape_mul_le hL hG)
    have hx2 := costShape_add_le (costShape_add_le (costShape_add_le hM hnoS) hL)
      (costShape_mul_le hL hG)
    have hb3 : diagObjBuilder.time (.diag n A' D) ≤ _ :=
      (h3 n D.2.length).trans (costShape_poly A3 e3 (costShape_add_le hn1 hD'))
    have hb4 : diagObjBuilder.alloc (.diag n A' D) ≤ _ :=
      (h4 n D.2.length).trans (costShape_poly A4 e4 (costShape_add_le hn1 hD'))
    have hT := ht.trans (costShape_add_le hb3 (costShape_poly A1 e1 hx1))
    have hA := ha.trans (costShape_add_le hb4 (costShape_poly A2 e2 hx2))
    rw [DiagClosed.diag_branchCost_eq]
    exact costShape_add_le (costShape_add_le hT hA) (le_costShape_const 20 N s)⟩

/-- The resume bound of CL_Diag. -/
theorem cost_diag_resume (C : MembershipCode O) :
    ∃ A e, CostResumeOK O (diagProc O).bound (diagTrans C) A e := by
  obtain ⟨Af, ef, hf⟩ := cost_diag_final C
  obtain ⟨As, es, hs'⟩ := cost_diag_second C
  obtain ⟨Ab, eb, hb⟩ := cost_diag_branch C
  refine ⟨Af + As + Ab, max ef (max es eb), fun w N s f r r' st hr hN hs hg _ _ hp => ?_⟩
  cases r with
  | diag n A D =>
    have hn : n = N := hs.1
    rcases cost_mem_suspensions_diagCo f n A D (r', st) hp with h | h | ⟨j, hj, h⟩
    · dsimp only at h
      subst h
      exact costShape_le_of_le (hf N s n (f r') hN hn) (by omega) (by omega)
    · dsimp only at h
      subst h
      exact costShape_le_of_le (hs' N s n (diagRest minOrbit A D) (f r') hN hn) (by omega) (by omega)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact costShape_le_of_le (hb N s f n A D j hj hN hs hg) (by omega) (by omega)
  | point N v D => simp [Req.rank] at hr
  | int N T D => simp [Req.rank] at hr
  | hyper N x D => simp [Req.rank] at hr
  | set N x D => simp [Req.rank] at hr
  | obj N X D => simp [Req.rank] at hr

/-- **The cost fact of CL_Diag**: single exponential in the degree (the branches of the transitive
case), polynomial in the size. -/
theorem costProcOK_diag (C : MembershipCode O) : CostProcOK O (diagProc O).bound (diagTrans C) :=
  CostProcOK.of (cost_diag_start C) (cost_diag_resume C)

end ShortestVectorLIP.WordRAM.SW19W
