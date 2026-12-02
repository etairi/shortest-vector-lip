import ShortestVectorLIP.WordRAM.SW19.CoApi

/-!
# [SW19, Lemma 5] on the word RAM: CL_Diag as a coroutine (M9, W3)

One step of CL_Match on the diagonal matching (`clDiag`, `Algorithm/SW19/CLDiag.lean`), as the
coroutine of procedure `1` of the one coroutine of [SW19] (`WordRAM/SW19/CoApi.lean`). It proves no
numbered statement of [SW19] or of the paper.

## The coroutine (`diagCo O`)

States (`DiagSt`):

* `final n`: waiting for an answer to return, read over `Fin (n + n)` (after the request of
  CL_Point in the case `|A| = 1`, and after the second request of the intransitive case);
* `second n A₂`: waiting for `Λ₁ = CL_Diag(A₁, Δρ)` in the intransitive case, before the request
  `(A₂, Λ₁)`;
* `branch st`: the branch loop of the transitive case (`BranchSt`, shared with CL_Hyper).

`diagStart O` makes the tests of `clDiag` (`A = ∅`, `|A| = 1`, `minOrbit D (liftV A) = liftV A`) and
issues the first request; `diagResume O` continues. Each answer is requested once.

## Main results

* `diagCo_computes`: `ProcComputes O 1 (diagCo O) (diagBound O)`, i.e. the coroutine returns
  `sw19Step O f (.diag n A D)` within `|branches| + 2` requests for every answering `f`;
  `diagProc O : ProcCo O 1`.
* `calls_diagCo`: **its requests are exactly the Level-F request lists** `diagPointCalls` (CL_Point)
  and `diagCalls` (CL_Diag, computed with the answers `f`), in this order.
* `mem_suspensions_diagCo`: the suspended states of a call (for the cost bounds of stage W7).
-/

namespace ShortestVectorLIP.WordRAM.SW19W

open Algorithm Algorithm.SW19

/-- **The states of CL_Diag** (first-order data). -/
inductive DiagSt where
  /-- Waiting for the answer to return, over `Fin (n + n)`. -/
  | final (n : ℕ)
  /-- Waiting for `Λ₁` in the intransitive case, then the request `(A₂, Λ₁)`. -/
  | second (n : ℕ) (A₂ : Finset (Fin n))
  /-- The branch loop of the transitive case. -/
  | branch (st : BranchSt)

variable (O : MembershipOracle)

/-- **The first transition of CL_Diag** on `(A, Δρ)`: the tests of `clDiag`, then the request of
CL_Point (`|A| = 1`), the first branch (transitive case) or `(A₁, Δρ)` (intransitive case); `Δρ`
itself for `A = ∅`. -/
def diagStart : Req → GYield DiagSt Req Ans
  | .diag n A D =>
    if hA : A.Nonempty then
      if A.card = 1 then .call (.point (n + n) (Fin.natAdd n (A.min' hA)) D) (.final n)
      else if minOrbit D (liftV A) = liftV A then
        coMapSt DiagSt.branch (branchStart O (.diag n A D) (branches O D (half D (liftV A))))
      else .call (.diag n (diagOrbit minOrbit A D) D) (.second n (diagRest minOrbit A D))
    else .done ⟨n + n, D⟩
  | _ => .done sw19Ans₀

/-- **Resuming CL_Diag** with the answer `a` to its last request. -/
def diagResume : DiagSt → Ans → GYield DiagSt Req Ans
  | .final n, a => .done ⟨n + n, a.get (n + n)⟩
  | .second n A₂, a => .call (.diag n A₂ (a.get (n + n))) (.final n)
  | .branch st, a => coMapSt DiagSt.branch (branchResume O st a)

/-- **CL_Diag as a coroutine.** -/
def diagCo : GStepCo Req Req Ans where
  σ := DiagSt
  start := diagStart O
  resume := diagResume O

/-- The bound on the requests of one call: the branches, or two. -/
def diagBound : Req → ℕ
  | .diag _ A D => (branches O D (half D (liftV A))).length + 2
  | _ => 0

variable {O}

/-- More fuel does not change the suspensions of a finished run. -/
theorem coSuspensions_mono {σ Q A : Type} {resume : σ → A → GYield σ Q A} {f : Q → A} {k : ℕ}
    {y : GYield σ Q A} {a : A} (h : GYield.run resume f k y = some a) (m : ℕ) :
    GYield.suspensions resume f (k + m) y = GYield.suspensions resume f k y := by
  induction k generalizing y with
  | zero =>
    cases y with
    | done a' => simp
    | call r s => simp at h
  | succ k ih =>
    cases y with
    | done a' => simp
    | call r s =>
      rw [show k + 1 + m = (k + m) + 1 by omega, GYield.suspensions_succ_call,
        GYield.suspensions_succ_call]
      exact congrArg _ (ih (by simpa using h))

/-- The first transition on a request of CL_Diag. -/
theorem diagStart_diag (n : ℕ) (A : Finset (Fin n)) (D : LCoset (n + n)) :
    diagStart O (.diag n A D) =
      if hA : A.Nonempty then
        if A.card = 1 then .call (.point (n + n) (Fin.natAdd n (A.min' hA)) D) (.final n)
        else if minOrbit D (liftV A) = liftV A then
          coMapSt DiagSt.branch (branchStart O (.diag n A D) (branches O D (half D (liftV A))))
        else .call (.diag n (diagOrbit minOrbit A D) D) (.second n (diagRest minOrbit A D))
      else .done ⟨n + n, D⟩ :=
  rfl

/-- Resuming the state `final n`. -/
theorem diagResume_final (n : ℕ) (a : Ans) :
    diagResume O (.final n) a = .done ⟨n + n, a.get (n + n)⟩ :=
  rfl

/-- Resuming the state `second n A₂`. -/
theorem diagResume_second (n : ℕ) (A₂ : Finset (Fin n)) (a : Ans) :
    diagResume O (.second n A₂) a = .call (.diag n A₂ (a.get (n + n))) (.final n) :=
  rfl

/-- The step of [SW19] on a request of CL_Diag. -/
theorem sw19Step_diag (f : Req → Ans) (n : ℕ) (A : Finset (Fin n)) (D : LCoset (n + n)) :
    sw19Step O f (.diag n A D) =
      ⟨n + n, clDiag (merge O) (branches O) half minOrbit (ser O) n (pointFn f (n + n))
        (diagFn f n) A D⟩ :=
  rfl

/-- The resumption of the branch states is the branch loop. -/
theorem diagResume_branch (st : BranchSt) (a : Ans) :
    diagResume O (.branch st) a = coMapSt DiagSt.branch (branchResume O st a) :=
  rfl

/-- The answers of the branch loop of the transitive case are the answers of CL_Diag on the
branches. -/
theorem map_branchAns_diag (f : Req → Ans) {n : ℕ} (A : Finset (Fin n)) (D : LCoset (n + n))
    (bs : List (LCoset (n + n))) :
    bs.map (branchAns f (.diag n A D)) = bs.map (diagFn f n A) :=
  rfl

/-- The result of the branch loop of the transitive case is the step of the transitive case. -/
theorem branchFinal_diag (f : Req → Ans) {n : ℕ} (A : Finset (Fin n)) (D : LCoset (n + n))
    (bs : List (LCoset (n + n))) :
    branchFinal O (.diag n A D) (bs.map (branchAns f (.diag n A D))) =
      ⟨n + n, merge O (minSel (cform (ser O) (HFObj.pair (diagEmb A) D.1 D.2))
        (bs.map (diagFn f n A)))⟩ :=
  rfl

/-- **CL_Diag computes the step on its requests.** -/
theorem diagCo_computes : ProcComputes O 1 (diagCo O) (diagBound O) := by
  intro f r hr
  cases r with
  | diag n A D =>
    show GYield.run (diagResume O) f (diagBound O (.diag n A D)) (diagStart O (.diag n A D)) = _
    rw [sw19Step_diag]
    have hb : diagBound O (.diag n A D) = (branches O D (half D (liftV A))).length + 1 + 1 := rfl
    by_cases hA : A.Nonempty
    · by_cases h1 : A.card = 1
      · rw [clDiag_of_card_eq_one hA h1, diagStart_diag, dite_eq_left hA, ite_eq_left h1, hb,
          GYield.run_succ_call, diagResume_final, GYield.run_done]
        rfl
      · by_cases ht : minOrbit D (liftV A) = liftV A
        · rw [clDiag_of_transitive hA h1 ht, diagStart_diag, dite_eq_left hA, ite_eq_right h1,
            ite_eq_left ht, run_coMapSt (fun st a => diagResume_branch st a)]
          have hle : (branches O D (half D (liftV A))).length ≤ diagBound O (.diag n A D) := by
            rw [hb]; omega
          rw [GYield.run_of_le (run_branch f (.diag n A D) (branches O D (half D (liftV A)))) hle]
          rfl
        · rw [clDiag_of_intransitive hA h1 ht, diagStart_diag, dite_eq_left hA, ite_eq_right h1,
            ite_eq_right ht, hb, GYield.run_succ_call, diagResume_second, GYield.run_succ_call,
            diagResume_final, GYield.run_done]
          rfl
    · rw [clDiag_of_not_nonempty hA, diagStart_diag, dite_eq_right hA, GYield.run_done]
  | point N v D => simp [Req.rank] at hr
  | int N T D => simp [Req.rank] at hr
  | hyper N x D => simp [Req.rank] at hr
  | set N x D => simp [Req.rank] at hr
  | obj N X D => simp [Req.rank] at hr

/-- **CL_Diag as procedure `1`.** -/
def diagProc (O : MembershipOracle) : ProcCo O 1 :=
  ⟨diagCo O, diagBound O, diagCo_computes⟩

/-- **The requests of CL_Diag are the Level-F request lists**: the call of CL_Point
(`diagPointCalls`), then the self-calls (`diagCalls`, computed with the answers `f`). -/
theorem calls_diagCo (f : Req → Ans) (n : ℕ) (A : Finset (Fin n)) (D : LCoset (n + n)) :
    GYield.calls (diagCo O).resume f (diagBound O (.diag n A D)) ((diagCo O).start (.diag n A D)) =
      (diagPointCalls n A D).map (fun q => Req.point (n + n) q.1 q.2) ++
        (diagCalls (branches O) half minOrbit n (diagFn f n) A D).map
          (fun q => Req.diag n q.1 q.2) := by
  show GYield.calls (diagResume O) f (diagBound O (.diag n A D)) (diagStart O (.diag n A D)) = _
  have hb : diagBound O (.diag n A D) = (branches O D (half D (liftV A))).length + 1 + 1 := rfl
  by_cases hA : A.Nonempty
  · by_cases h1 : A.card = 1
    · rw [diagCalls_of_card_eq_one hA h1, diagPointCalls, dite_eq_left hA, ite_eq_left h1,
        diagStart_diag, dite_eq_left hA, ite_eq_left h1, hb, GYield.calls_succ_call,
        diagResume_final, GYield.calls_done]
      rfl
    · have hp : diagPointCalls n A D = [] := by
        rw [diagPointCalls, dite_eq_left hA, ite_eq_right h1]
      rw [hp, List.map_nil, List.nil_append]
      by_cases ht : minOrbit D (liftV A) = liftV A
      · rw [diagCalls_of_transitive hA h1 ht, diagStart_diag, dite_eq_left hA, ite_eq_right h1,
          ite_eq_left ht, calls_coMapSt (fun st a => diagResume_branch st a)]
        have hrun := run_branch (O := O) f (.diag n A D) (branches O D (half D (liftV A)))
        obtain ⟨m, hm⟩ : ∃ m, diagBound O (.diag n A D) =
            (branches O D (half D (liftV A))).length + m := ⟨2, hb⟩
        rw [hm]
        refine ((GYield.calls_mono hrun m).trans (calls_branch f _ _)).trans ?_
        rw [List.map_map]
        rfl
      · rw [diagCalls_of_intransitive hA h1 ht, diagStart_diag, dite_eq_left hA, ite_eq_right h1,
          ite_eq_right ht, hb, GYield.calls_succ_call, diagResume_second, GYield.calls_succ_call,
          diagResume_final, GYield.calls_done]
        rfl
  · rw [diagCalls_of_not_nonempty hA, diagPointCalls, dite_eq_right hA, diagStart_diag,
      dite_eq_right hA, GYield.calls_done]
    rfl

/-- **The suspended states of CL_Diag** at `(A, Δρ)`, with the answers `f`: `final n`, the state
`second n A₂` of the intransitive case, or a state of the branch loop of the transitive case
(waiting for branch `j`, with the answers of the branches before it). -/
theorem mem_suspensions_diagCo (f : Req → Ans) (n : ℕ) (A : Finset (Fin n)) (D : LCoset (n + n))
    (p : Req × DiagSt)
    (hp : p ∈ GYield.suspensions (diagCo O).resume f (diagBound O (.diag n A D))
      ((diagCo O).start (.diag n A D))) :
    p.2 = .final n ∨ p.2 = .second n (diagRest minOrbit A D) ∨
      ∃ (j : ℕ) (_ : j < (branches O D (half D (liftV A))).length),
        p.2 = .branch ⟨.diag n A D, branches O D (half D (liftV A)), j,
          (((branches O D (half D (liftV A))).take j).map
            (branchAns f (.diag n A D))).reverse⟩ := by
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
        obtain ⟨-, rfl⟩ := Prod.mk.inj hqst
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

end ShortestVectorLIP.WordRAM.SW19W
