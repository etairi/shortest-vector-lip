import ShortestVectorLIP.WordRAM.SW19.CoSet

/-!
# [SW19, Lemma 12] on the word RAM: CL_Hyper as a coroutine (M9, W4)

One step of CL_Hyper (`clHyper`, `Algorithm/SW19/CLHyper.lean`), as the coroutine of procedure `3`
of the one coroutine of [SW19] (`WordRAM/SW19/CoApi.lean`). It proves no numbered statement of
[SW19] or of the paper.

## The coroutine (`hyperCo O`)

States (`HyperSt`, first-order data):

* `final N`: waiting for an answer to return, read over `Fin N` (the cases `s = t` and `s = 1` of
  the intransitive case);
* `iterInt N rest`: the iterated instance of CL_Int of the base case `|A| ≤ 1`, with the cosets
  `rest` still to request;
* `iterHyp N rest`: the iterated instance of CL_Hyper on the classes of the case `1 < s < t`, with
  the instances `rest` still to request;
* `branch st`: the branch loop of the transitive case (`BranchSt`, shared with CL_Diag);
* `bund N D A₁ A₂ bs j accRev`: the requests `(⟨b, A₂⟩, Δρ)` of the bundles `b ∈ bs` of the case
  `1 < s < t`, waiting for bundle `j`, with the answers to the bundles before it (most recent
  first).

Each answer is requested once. The instances of the classes are computed from the bundles and their
answers (`hyperMixedOf`), which equals the Level-F `hyperMixedInsts` (`hyperMixedOf_map`).

## Main results

* `hyperCo_computes : ProcComputes O 3 (hyperCo O) (hyperBound O)`; `hyperProc O : ProcCo O 3`.
* `calls_hyperCo`: **its requests are exactly the Level-F request lists** `hyperIntCalls`
  (CL_Int) and `hyperCalls` (CL_Hyper, computed with the answers `f`), in this order (F8's
  `sw19Calls` at `.hyper`).
* `mem_suspensions_hyperCo`: the suspended states of a call, explicitly (for the cost bounds of
  stage W7).
-/

namespace ShortestVectorLIP.WordRAM.SW19W

open Algorithm Algorithm.SW19 Algorithm.SW19.CLHyper

/-- **The states of CL_Hyper** (first-order data). -/
inductive HyperSt where
  /-- Waiting for the answer to return, over `Fin N`. -/
  | final (N : ℕ)
  /-- The iterated instance of CL_Int, with the cosets still to request. -/
  | iterInt (N : ℕ) (rest : List (LCoset N))
  /-- The iterated instance of CL_Hyper on the classes, with the instances still to request. -/
  | iterHyp (N : ℕ) (rest : List (HyperInst N))
  /-- The branch loop of the transitive case. -/
  | branch (st : BranchSt)
  /-- The bundle requests of the case `1 < s < t`: waiting for bundle `j`, with the answers to the
  bundles before it, most recent first. -/
  | bund (N : ℕ) (D : LCoset N) (A₁ A₂ : Finset (Fin N))
      (bs : List (List (LCoset N × Finset (Fin N)))) (j : ℕ) (accRev : List (LCoset N))

/-! ### The instances of the classes from the answers to the bundles -/

section Mixed

variable {N : ℕ}

/-- The key of a bundle `b` with its answer `Θ`: the canonical form `(b, A₂)^{Θ}`. -/
def hyperMixedKey (ser : ∀ {N : ℕ}, HFObj N → List ℕ) (A₂ : Finset (Fin N))
    (p : List (LCoset N × Finset (Fin N)) × LCoset N) : List ℕ :=
  cform ser (hyperEmb ⟨p.1, A₂⟩) p.2

/-- **The instances of the classes of the case `1 < s < t`** from the bundles `bs` and the list
`ans` of their answers: the ordered partition of the pairs (bundle, answer) by the canonical forms,
each class giving the instance `⟨[(Θᵢ, Rᵢ)], A₁⟩`. -/
def hyperMixedOf (ser : ∀ {N : ℕ}, HFObj N → List ℕ) (A₁ A₂ : Finset (Fin N))
    (bs : List (List (LCoset N × Finset (Fin N)))) (ans : List (LCoset N)) : List (HyperInst N) :=
  (ordClasses (hyperMixedKey ser A₂) (bs.zip ans)).map fun cl =>
    ⟨cl.map fun p => (p.2, hyperBundleKey A₁ p.1), A₁⟩

/-- **With the answers of the recursion, the instances of the classes are the Level-F ones.** -/
theorem hyperMixedOf_map (ser : ∀ {N : ℕ}, HFObj N → List ℕ) (hyperF : HyperFn N)
    (A₁ A₂ : Finset (Fin N)) (bs : List (List (LCoset N × Finset (Fin N)))) (D : LCoset N) :
    hyperMixedOf ser A₁ A₂ bs (bs.map fun b => hyperF ⟨b, A₂⟩ D) =
      hyperMixedInsts ser hyperF A₁ A₂ bs D := by
  rw [hyperMixedOf, CoSet.zip_map_self, CoSet.ordClasses_map, hyperMixedInsts, List.map_map]
  refine List.map_congr_left fun cl _ => ?_
  rw [Function.comp_apply, List.map_map]
  rfl

/-- The classes of no bundles. -/
theorem hyperMixedInsts_nil (ser : ∀ {N : ℕ}, HFObj N → List ℕ) (hyperF : HyperFn N)
    (A₁ A₂ : Finset (Fin N)) (D : LCoset N) : hyperMixedInsts ser hyperF A₁ A₂ [] D = [] := by
  simp [hyperMixedInsts, ordClasses, keyList]

/-- There are at most as many classes as bundles. -/
theorem length_hyperMixedInsts_le (ser : ∀ {N : ℕ}, HFObj N → List ℕ) (hyperF : HyperFn N)
    (A₁ A₂ : Finset (Fin N)) (bs : List (List (LCoset N × Finset (Fin N)))) (D : LCoset N) :
    (hyperMixedInsts ser hyperF A₁ A₂ bs D).length ≤ bs.length := by
  rw [hyperMixedInsts, List.length_map]
  exact length_ordClasses_le _ _

end Mixed

/-! ### The coroutine -/

section Co

/-- The iterated instance of CL_Int on `ts` relative to `D`: the request of the first coset, or
`D` itself for no coset (E3). -/
def hyperIterIntStart (N : ℕ) : List (LCoset N) → LCoset N → GYield HyperSt Req Ans
  | [], D => .done ⟨N, D⟩
  | T :: rest, D => .call (.int N T D) (.iterInt N rest)

/-- The iterated instance of CL_Hyper on `xs` relative to `D`. -/
def hyperIterHypStart (N : ℕ) : List (HyperInst N) → LCoset N → GYield HyperSt Req Ans
  | [], D => .done ⟨N, D⟩
  | y :: rest, D => .call (.hyper N y D) (.iterHyp N rest)

/-- The first bundle request of the case `1 < s < t` (no bundle cannot occur for `K ≠ []`; then the
iterated instance on no class returns `D`). -/
def hyperBundStart (N : ℕ) (D : LCoset N) (A₁ A₂ : Finset (Fin N)) :
    List (List (LCoset N × Finset (Fin N))) → GYield HyperSt Req Ans
  | [] => .done ⟨N, D⟩
  | b :: bs => .call (.hyper N ⟨b, A₂⟩ D) (.bund N D A₁ A₂ (b :: bs) 0 [])

/-- The intransitive case for the partition `A = A₁ ⊔ A₂`, by the number of bundles. -/
def hyperIntransStart (N : ℕ) (x : HyperInst N) (D : LCoset N) (A₁ A₂ : Finset (Fin N)) :
    GYield HyperSt Req Ans :=
  if (hyperBundles A₁ x.K).length = x.K.length then .call (.hyper N ⟨x.K, A₁⟩ D) (.final N)
  else if (hyperBundles A₁ x.K).length = 1 then .call (.hyper N ⟨x.K, A₂⟩ D) (.final N)
  else hyperBundStart N D A₁ A₂ (hyperBundles A₁ x.K)

variable (O : MembershipOracle)

/-- **The first transition of CL_Hyper** on `(x, Δρ)`: the tests of `clHyper`, then the first
request of the case (the first coset of the base case, the first branch, `(⟨K, A₁⟩, Δρ)`,
`(⟨K, A₂⟩, Δρ)` or the first bundle), or `Δρ` itself for `K = ∅`. -/
def hyperStart : Req → GYield HyperSt Req Ans
  | .hyper N x D =>
    if x.K.isEmpty then .done ⟨N, D⟩
    else if x.A.card ≤ 1 then hyperIterIntStart N (hyperBaseList (liftLabel O) x) D
    else if minOrbit D x.A = x.A then
      coMapSt HyperSt.branch (branchStart O (.hyper N x D) (branches O D (half D x.A)))
    else hyperIntransStart N x D (minOrbit D x.A) (x.A \ minOrbit D x.A)
  | _ => .done sw19Ans₀

/-- **Resuming CL_Hyper** with the answer `a` to its last request. -/
def hyperResume : HyperSt → Ans → GYield HyperSt Req Ans
  | .final N, a => .done ⟨N, a.get N⟩
  | .iterInt N rest, a => hyperIterIntStart N rest (a.get N)
  | .iterHyp N rest, a => hyperIterHypStart N rest (a.get N)
  | .branch st, a => coMapSt HyperSt.branch (branchResume O st a)
  | .bund N D A₁ A₂ bs j accRev, a =>
    if h : j + 1 < bs.length then
      .call (.hyper N ⟨bs[j + 1], A₂⟩ D) (.bund N D A₁ A₂ bs (j + 1) (a.get N :: accRev))
    else hyperIterHypStart N (hyperMixedOf (ser O) A₁ A₂ bs (a.get N :: accRev).reverse) D

/-- **CL_Hyper as a coroutine.** -/
def hyperCo : GStepCo Req Req Ans where
  σ := HyperSt
  start := hyperStart O
  resume := hyperResume O

/-- The bound on the requests of one call: the branches, or `4|K| + 2` (at most `2|K|` cosets in
the base case, at most `|K|` bundles and `|K|` classes, or one request). -/
def hyperBound : Req → ℕ
  | .hyper _ x D => (branches O D (half D x.A)).length + 4 * x.K.length + 2
  | _ => 0

end Co

/-! ### Unfolding -/

section Unfold

variable {O : MembershipOracle}

/-- The step of [SW19] on a request of CL_Hyper. -/
theorem hyperStep_eq (f : Req → Ans) (N : ℕ) (x : HyperInst N) (D : LCoset N) :
    sw19Step O f (.hyper N x D) =
      ⟨N, clHyper (merge O) (branches O) half minOrbit (liftLabel O) (ser O) N (intFn f N)
        (hyperFn f N) x D⟩ :=
  rfl

/-- The first transition on a request of CL_Hyper. -/
theorem hyperStart_hyper (N : ℕ) (x : HyperInst N) (D : LCoset N) :
    hyperStart O (.hyper N x D) =
      if x.K.isEmpty then .done ⟨N, D⟩
      else if x.A.card ≤ 1 then hyperIterIntStart N (hyperBaseList (liftLabel O) x) D
      else if minOrbit D x.A = x.A then
        coMapSt HyperSt.branch (branchStart O (.hyper N x D) (branches O D (half D x.A)))
      else hyperIntransStart N x D (minOrbit D x.A) (x.A \ minOrbit D x.A) :=
  rfl

/-- The resumption of the branch states is the branch loop. -/
theorem hyperResume_branch (st : BranchSt) (a : Ans) :
    hyperResume O (.branch st) a = coMapSt HyperSt.branch (branchResume O st a) :=
  rfl

theorem hyperBound_hyper (N : ℕ) (x : HyperInst N) (D : LCoset N) :
    hyperBound O (.hyper N x D) = (branches O D (half D x.A)).length + 4 * x.K.length + 2 :=
  rfl

end Unfold

/-! ### The iterated instances -/

section Iter

variable {O : MembershipOracle} (f : Req → Ans) (N : ℕ)

/-- **The run of the iterated instance of CL_Int**: `iterCL intF ts D`, within `|ts|` requests. -/
theorem run_hyperIterInt : ∀ (ts : List (LCoset N)) (D : LCoset N),
    GYield.run (hyperResume O) f ts.length (hyperIterIntStart N ts D) =
      some ⟨N, iterCL (intFn f N) ts D⟩
  | [], D => GYield.run_done _ _
  | T :: rest, D => by
    rw [List.length_cons, hyperIterIntStart, GYield.run_succ_call]
    exact run_hyperIterInt rest _

/-- The requests of the iterated instance of CL_Int: `iterCalls intF ts D`. -/
theorem calls_hyperIterInt : ∀ (ts : List (LCoset N)) (D : LCoset N),
    GYield.calls (hyperResume O) f ts.length (hyperIterIntStart N ts D) =
      (iterCalls (intFn f N) ts D).map fun r => Req.int N r.1 r.2
  | [], D => GYield.calls_done _ _
  | T :: rest, D => by
    rw [List.length_cons, hyperIterIntStart, GYield.calls_succ_call, iterCalls_cons, List.map_cons]
    exact congrArg _ (calls_hyperIterInt rest _)

/-- The suspended states of the iterated instance of CL_Int: the cosets after the one requested. -/
theorem mem_suspensions_hyperIterInt : ∀ (ts : List (LCoset N)) (D : LCoset N) (p : Req × HyperSt),
    p ∈ GYield.suspensions (hyperResume O) f ts.length (hyperIterIntStart N ts D) →
      ∃ j < ts.length, p.2 = .iterInt N (ts.drop (j + 1))
  | [], D, p, hp => by
    rw [hyperIterIntStart, GYield.suspensions_done] at hp
    exact absurd hp List.not_mem_nil
  | T :: rest, D, p, hp => by
    rw [List.length_cons, hyperIterIntStart, GYield.suspensions_succ_call, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact ⟨0, by simp, rfl⟩
    · obtain ⟨j, hj, h⟩ := mem_suspensions_hyperIterInt rest _ p hp
      exact ⟨j + 1, by simp only [List.length_cons]; omega, h⟩

/-- **The run of the iterated instance of CL_Hyper**: `iterCL hyperF xs D`, within `|xs|`
requests. -/
theorem run_hyperIterHyp : ∀ (xs : List (HyperInst N)) (D : LCoset N),
    GYield.run (hyperResume O) f xs.length (hyperIterHypStart N xs D) =
      some ⟨N, iterCL (hyperFn f N) xs D⟩
  | [], D => GYield.run_done _ _
  | y :: rest, D => by
    rw [List.length_cons, hyperIterHypStart, GYield.run_succ_call]
    exact run_hyperIterHyp rest _

/-- The requests of the iterated instance of CL_Hyper: `iterCalls hyperF xs D`. -/
theorem calls_hyperIterHyp : ∀ (xs : List (HyperInst N)) (D : LCoset N),
    GYield.calls (hyperResume O) f xs.length (hyperIterHypStart N xs D) =
      (iterCalls (hyperFn f N) xs D).map fun r => Req.hyper N r.1 r.2
  | [], D => GYield.calls_done _ _
  | y :: rest, D => by
    rw [List.length_cons, hyperIterHypStart, GYield.calls_succ_call, iterCalls_cons,
      List.map_cons]
    exact congrArg _ (calls_hyperIterHyp rest _)

/-- The suspended states of the iterated instance of CL_Hyper. -/
theorem mem_suspensions_hyperIterHyp :
    ∀ (xs : List (HyperInst N)) (D : LCoset N) (p : Req × HyperSt),
      p ∈ GYield.suspensions (hyperResume O) f xs.length (hyperIterHypStart N xs D) →
        ∃ j < xs.length, p.2 = .iterHyp N (xs.drop (j + 1))
  | [], D, p, hp => by
    rw [hyperIterHypStart, GYield.suspensions_done] at hp
    exact absurd hp List.not_mem_nil
  | y :: rest, D, p, hp => by
    rw [List.length_cons, hyperIterHypStart, GYield.suspensions_succ_call, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact ⟨0, by simp, rfl⟩
    · obtain ⟨j, hj, h⟩ := mem_suspensions_hyperIterHyp rest _ p hp
      exact ⟨j + 1, by simp only [List.length_cons]; omega, h⟩

end Iter

/-! ### The bundle requests of the case `1 < s < t` -/

section Bund

variable {O : MembershipOracle} (f : Req → Ans) (N : ℕ) (D : LCoset N) (A₁ A₂ : Finset (Fin N))
  (bs : List (List (LCoset N × Finset (Fin N))))

/-- The answer to the request of a bundle. -/
abbrev hyperBundAns (b : List (LCoset N × Finset (Fin N))) : LCoset N :=
  hyperFn f N ⟨b, A₂⟩ D

/-- The instances of the classes, from the answers of `f`. -/
abbrev hyperInstsOf (O : MembershipOracle) : List (HyperInst N) :=
  hyperMixedOf (ser O) A₁ A₂ bs (bs.map (hyperBundAns f N D A₂))

/-- The bundle state waiting for bundle `j`, with the answers to the bundles before it. -/
abbrev hyperBundSt (j : ℕ) : HyperSt :=
  .bund N D A₁ A₂ bs j ((bs.take j).map (hyperBundAns f N D A₂)).reverse

theorem hyperBund_acc_succ {j : ℕ} (hj : j < bs.length) :
    (f (.hyper N ⟨bs[j], A₂⟩ D)).get N :: ((bs.take j).map (hyperBundAns f N D A₂)).reverse =
      ((bs.take (j + 1)).map (hyperBundAns f N D A₂)).reverse := by
  rw [List.take_succ_eq_append_getElem hj, List.map_append, List.map_singleton,
    List.reverse_append, List.reverse_singleton, List.singleton_append]
  rfl

theorem hyperBund_acc_last {j : ℕ} (hj : j < bs.length) (hlast : ¬j + 1 < bs.length) :
    ((f (.hyper N ⟨bs[j], A₂⟩ D)).get N ::
        ((bs.take j).map (hyperBundAns f N D A₂)).reverse).reverse =
      bs.map (hyperBundAns f N D A₂) := by
  rw [hyperBund_acc_succ f N D A₂ bs hj, List.reverse_reverse,
    List.take_of_length_le (by omega)]

/-- The resumption of the bundle state `j`. -/
theorem hyperResume_bund (j : ℕ) (hj : j < bs.length) :
    hyperResume O (hyperBundSt f N D A₁ A₂ bs j) (f (.hyper N ⟨bs[j], A₂⟩ D)) =
      if h : j + 1 < bs.length then
        .call (.hyper N ⟨bs[j + 1], A₂⟩ D) (hyperBundSt f N D A₁ A₂ bs (j + 1))
      else hyperIterHypStart N (hyperInstsOf f N D A₁ A₂ bs O) D := by
  show (if h : j + 1 < bs.length then
      .call (.hyper N ⟨bs[j + 1], A₂⟩ D) (.bund N D A₁ A₂ bs (j + 1)
        ((f (.hyper N ⟨bs[j], A₂⟩ D)).get N :: ((bs.take j).map (hyperBundAns f N D A₂)).reverse))
    else hyperIterHypStart N (hyperMixedOf (ser O) A₁ A₂ bs ((f (.hyper N ⟨bs[j], A₂⟩ D)).get N ::
      ((bs.take j).map (hyperBundAns f N D A₂)).reverse).reverse) D) = _
  by_cases h : j + 1 < bs.length
  · rw [dite_eq_left h, dite_eq_left h, hyperBund_acc_succ f N D A₂ bs hj]
  · rw [dite_eq_right h, dite_eq_right h, hyperBund_acc_last f N D A₂ bs hj h]

/-- **The run of the bundle requests from bundle `j`**, followed by the iterated instance on the
classes. -/
theorem run_hyperBund_from : ∀ (k j : ℕ) (hj : j < bs.length), bs.length - j = k →
    GYield.run (hyperResume O) f (k + (hyperInstsOf f N D A₁ A₂ bs O).length)
        (.call (.hyper N ⟨bs[j], A₂⟩ D) (hyperBundSt f N D A₁ A₂ bs j)) =
      some ⟨N, iterCL (hyperFn f N) (hyperInstsOf f N D A₁ A₂ bs O) D⟩
  | 0, j, hj, hk => by omega
  | k + 1, j, hj, hk => by
    rw [show k + 1 + (hyperInstsOf f N D A₁ A₂ bs O).length =
      (k + (hyperInstsOf f N D A₁ A₂ bs O).length) + 1 by omega, GYield.run_succ_call,
      hyperResume_bund f N D A₁ A₂ bs j hj]
    by_cases h : j + 1 < bs.length
    · rw [dite_eq_left h]
      exact run_hyperBund_from k (j + 1) h (by omega)
    · rw [dite_eq_right h, show k = 0 by omega, Nat.zero_add]
      exact run_hyperIterHyp f N _ _

/-- The requests from bundle `j`: the remaining bundles, then the iterated instance. -/
theorem calls_hyperBund_from : ∀ (k j : ℕ) (hj : j < bs.length), bs.length - j = k →
    GYield.calls (hyperResume O) f (k + (hyperInstsOf f N D A₁ A₂ bs O).length)
        (.call (.hyper N ⟨bs[j], A₂⟩ D) (hyperBundSt f N D A₁ A₂ bs j)) =
      (bs.drop j).map (fun b => Req.hyper N ⟨b, A₂⟩ D) ++
        (iterCalls (hyperFn f N) (hyperInstsOf f N D A₁ A₂ bs O) D).map
          fun r => Req.hyper N r.1 r.2
  | 0, j, hj, hk => by omega
  | k + 1, j, hj, hk => by
    rw [show k + 1 + (hyperInstsOf f N D A₁ A₂ bs O).length =
      (k + (hyperInstsOf f N D A₁ A₂ bs O).length) + 1 by omega, GYield.calls_succ_call,
      hyperResume_bund f N D A₁ A₂ bs j hj, List.drop_eq_getElem_cons hj, List.map_cons,
      List.cons_append]
    congr 1
    by_cases h : j + 1 < bs.length
    · rw [dite_eq_left h]
      exact calls_hyperBund_from k (j + 1) h (by omega)
    · rw [dite_eq_right h, show k = 0 by omega, Nat.zero_add, List.drop_eq_nil_of_le (by omega),
        List.map_nil, List.nil_append]
      exact calls_hyperIterHyp f N _ _

/-- The suspended states from bundle `j`: bundle states, then states of the iterated instance. -/
theorem mem_suspensions_hyperBund_from : ∀ (k j : ℕ) (hj : j < bs.length), bs.length - j = k →
    ∀ p, p ∈ GYield.suspensions (hyperResume O) f (k + (hyperInstsOf f N D A₁ A₂ bs O).length)
        (.call (.hyper N ⟨bs[j], A₂⟩ D) (hyperBundSt f N D A₁ A₂ bs j)) →
      (∃ j' < bs.length, p.2 = hyperBundSt f N D A₁ A₂ bs j') ∨
        ∃ j' < (hyperInstsOf f N D A₁ A₂ bs O).length,
          p.2 = .iterHyp N ((hyperInstsOf f N D A₁ A₂ bs O).drop (j' + 1))
  | 0, j, hj, hk, _, _ => by omega
  | k + 1, j, hj, hk, p, hp => by
    rw [show k + 1 + (hyperInstsOf f N D A₁ A₂ bs O).length =
      (k + (hyperInstsOf f N D A₁ A₂ bs O).length) + 1 by omega, GYield.suspensions_succ_call,
      hyperResume_bund f N D A₁ A₂ bs j hj, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact Or.inl ⟨j, hj, rfl⟩
    · by_cases h : j + 1 < bs.length
      · rw [dite_eq_left h] at hp
        exact mem_suspensions_hyperBund_from k (j + 1) h (by omega) p hp
      · rw [dite_eq_right h, show k = 0 by omega, Nat.zero_add] at hp
        exact Or.inr (mem_suspensions_hyperIterHyp f N _ _ p hp)

end Bund

/-! ### CL_Hyper computes the step -/

section Computes

variable {O : MembershipOracle}

/-- More fuel does not change the suspensions of a finished run. -/
theorem hyperSusp_mono {σ Q A : Type} {resume : σ → A → GYield σ Q A} {f : Q → A} {k : ℕ}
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

/-- The answers of the branch loop of the transitive case are the answers of CL_Hyper on the
branches. -/
theorem map_branchAns_hyper (f : Req → Ans) {N : ℕ} (x : HyperInst N) (D : LCoset N)
    (bs : List (LCoset N)) : bs.map (branchAns f (.hyper N x D)) = bs.map (hyperFn f N x) :=
  rfl

/-- The result of the branch loop of the transitive case is the step of the transitive case. -/
theorem branchFinal_hyper (f : Req → Ans) {N : ℕ} (x : HyperInst N) (D : LCoset N) :
    branchFinal O (.hyper N x D) ((branches O D (half D x.A)).map (branchAns f (.hyper N x D))) =
      ⟨N, hyperTrans (merge O) (branches O) half (ser O) (hyperFn f N) x D⟩ :=
  rfl

/-- **The run of the case `1 < s < t`**: the bundle requests, then the iterated instance on the
classes; within `|bs| + |classes|` requests. -/
theorem run_hyperBundStart (f : Req → Ans) (N : ℕ) (D : LCoset N) (A₁ A₂ : Finset (Fin N))
    (bs : List (List (LCoset N × Finset (Fin N)))) :
    GYield.run (hyperResume O) f (bs.length + (hyperInstsOf f N D A₁ A₂ bs O).length)
        (hyperBundStart N D A₁ A₂ bs) =
      some ⟨N, iterCL (hyperFn f N) (hyperMixedInsts (ser O) (hyperFn f N) A₁ A₂ bs D) D⟩ := by
  cases bs with
  | nil =>
    rw [hyperBundStart, GYield.run_done, hyperMixedInsts_nil, iterCL_nil]
  | cons b bs' =>
    have h := run_hyperBund_from (O := O) f N D A₁ A₂ (b :: bs') (b :: bs').length 0 (by simp)
      (by simp)
    rw [← hyperMixedOf_map]
    exact h

/-- The requests of the case `1 < s < t`. -/
theorem calls_hyperBundStart (f : Req → Ans) (N : ℕ) (D : LCoset N) (A₁ A₂ : Finset (Fin N))
    (bs : List (List (LCoset N × Finset (Fin N)))) :
    GYield.calls (hyperResume O) f (bs.length + (hyperInstsOf f N D A₁ A₂ bs O).length)
        (hyperBundStart N D A₁ A₂ bs) =
      bs.map (fun b => Req.hyper N ⟨b, A₂⟩ D) ++
        (iterCalls (hyperFn f N) (hyperMixedInsts (ser O) (hyperFn f N) A₁ A₂ bs D) D).map
          fun r => Req.hyper N r.1 r.2 := by
  cases bs with
  | nil =>
    rw [hyperBundStart, GYield.calls_done, hyperMixedInsts_nil, iterCalls_nil, List.map_nil,
      List.map_nil, List.nil_append]
  | cons b bs' =>
    have h := calls_hyperBund_from (O := O) f N D A₁ A₂ (b :: bs') (b :: bs').length 0 (by simp)
      (by simp)
    rw [← hyperMixedOf_map]
    exact h

/-- The suspended states of the case `1 < s < t`. -/
theorem mem_suspensions_hyperBundStart (f : Req → Ans) (N : ℕ) (D : LCoset N)
    (A₁ A₂ : Finset (Fin N)) (bs : List (List (LCoset N × Finset (Fin N)))) (p : Req × HyperSt)
    (hp : p ∈ GYield.suspensions (hyperResume O) f
      (bs.length + (hyperInstsOf f N D A₁ A₂ bs O).length) (hyperBundStart N D A₁ A₂ bs)) :
    (∃ j < bs.length, p.2 = hyperBundSt f N D A₁ A₂ bs j) ∨
      ∃ j < (hyperInstsOf f N D A₁ A₂ bs O).length,
        p.2 = .iterHyp N ((hyperInstsOf f N D A₁ A₂ bs O).drop (j + 1)) := by
  cases bs with
  | nil =>
    rw [hyperBundStart, GYield.suspensions_done] at hp
    exact absurd hp List.not_mem_nil
  | cons b bs' =>
    exact mem_suspensions_hyperBund_from (O := O) f N D A₁ A₂ (b :: bs') (b :: bs').length 0
      (by simp) (by simp) p hp

/-- The number of requests of the case `1 < s < t` fits the bound. -/
theorem hyperBund_fuel_le (f : Req → Ans) (N : ℕ) (x : HyperInst N) (D : LCoset N)
    (A₁ A₂ : Finset (Fin N)) :
    (hyperBundles A₁ x.K).length + (hyperInstsOf f N D A₁ A₂ (hyperBundles A₁ x.K) O).length ≤
      hyperBound O (.hyper N x D) := by
  have h₁ := length_hyperBundles_le A₁ x.K
  have h₂ := length_hyperMixedInsts_le (ser O) (hyperFn f N) A₁ A₂ (hyperBundles A₁ x.K) D
  rw [← hyperMixedOf_map] at h₂
  rw [hyperBound_hyper]
  have : (hyperInstsOf f N D A₁ A₂ (hyperBundles A₁ x.K) O).length ≤
      (hyperBundles A₁ x.K).length := h₂
  omega

/-- **CL_Hyper computes the step on its requests.** -/
theorem hyperCo_computes : ProcComputes O 3 (hyperCo O) (hyperBound O) := by
  intro f r hr
  cases r with
  | hyper N x D =>
    show GYield.run (hyperResume O) f (hyperBound O (.hyper N x D))
      (hyperStart O (.hyper N x D)) = _
    rw [hyperStep_eq, hyperStart_hyper]
    have hb := hyperBound_hyper (O := O) N x D
    by_cases h₁ : x.K = []
    · rw [clHyper_of_nil h₁, ite_eq_left (List.isEmpty_iff.2 h₁), GYield.run_done]
    · have h₁' : ¬x.K.isEmpty = true := fun h => h₁ (List.isEmpty_iff.1 h)
      rw [ite_eq_right h₁']
      by_cases h₂ : x.A.card ≤ 1
      · rw [clHyper_of_card_le_one h₁ h₂, ite_eq_left h₂]
        have hle : (hyperBaseList (liftLabel O) x).length ≤ hyperBound O (.hyper N x D) := by
          rw [length_hyperBaseList, hb]; omega
        exact GYield.run_of_le (run_hyperIterInt f N _ D) hle
      · rw [ite_eq_right h₂]
        have h₂' : 2 ≤ x.A.card := by omega
        by_cases h₃ : minOrbit D x.A = x.A
        · rw [clHyper_of_trans h₁ h₂' h₃, ite_eq_left h₃,
            run_coMapSt (fun st a => hyperResume_branch st a)]
          have hle : (branches O D (half D x.A)).length ≤ hyperBound O (.hyper N x D) := by
            rw [hb]; omega
          rw [GYield.run_of_le (run_branch f (.hyper N x D) (branches O D (half D x.A))) hle]
          rfl
        · rw [clHyper_of_intrans h₁ h₂' h₃, ite_eq_right h₃, hyperIntransStart]
          by_cases h₄ : (hyperBundles (minOrbit D x.A) x.K).length = x.K.length
          · rw [hyperIntrans_of_eq h₄, ite_eq_left h₄, hb, show (branches O D (half D x.A)).length +
              4 * x.K.length + 2 = ((branches O D (half D x.A)).length + 4 * x.K.length + 1) + 1
              by omega, GYield.run_succ_call]
            rfl
          · rw [ite_eq_right h₄]
            by_cases h₅ : (hyperBundles (minOrbit D x.A) x.K).length = 1
            · rw [hyperIntrans_of_one h₄ h₅, ite_eq_left h₅, hb, show
                (branches O D (half D x.A)).length + 4 * x.K.length + 2 =
                ((branches O D (half D x.A)).length + 4 * x.K.length + 1) + 1 by omega,
                GYield.run_succ_call]
              rfl
            · rw [hyperIntrans_of_mixed h₄ h₅, ite_eq_right h₅]
              exact GYield.run_of_le (run_hyperBundStart f N D _ _ _)
                (hyperBund_fuel_le f N x D _ _)
  | point N v D => simp [Req.rank] at hr
  | diag n A D => simp [Req.rank] at hr
  | int N T D => simp [Req.rank] at hr
  | set N x D => simp [Req.rank] at hr
  | obj N X D => simp [Req.rank] at hr

/-- **CL_Hyper as procedure `3`.** -/
def hyperProc (O : MembershipOracle) : ProcCo O 3 :=
  ⟨hyperCo O, hyperBound O, hyperCo_computes⟩

end Computes

/-! ### The requests and the suspended states -/

section Calls

variable {O : MembershipOracle}

/-- Replacing the fuel of a finished run by a larger one keeps its requests. -/
theorem hyperCalls_of_le {σ Q A : Type} {resume : σ → A → GYield σ Q A} {f : Q → A} {k k' : ℕ}
    {y : GYield σ Q A} {a : A} (h : GYield.run resume f k y = some a) (hk : k ≤ k') :
    GYield.calls resume f k' y = GYield.calls resume f k y := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  exact GYield.calls_mono h m

/-- Replacing the fuel of a finished run by a larger one keeps its suspensions. -/
theorem hyperSusp_of_le {σ Q A : Type} {resume : σ → A → GYield σ Q A} {f : Q → A} {k k' : ℕ}
    {y : GYield σ Q A} {a : A} (h : GYield.run resume f k y = some a) (hk : k ≤ k') :
    GYield.suspensions resume f k' y = GYield.suspensions resume f k y := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  exact hyperSusp_mono h m

/-- **The requests of CL_Hyper are the Level-F request lists**: the calls of CL_Int
(`hyperIntCalls`), then the self-calls (`hyperCalls`, computed with the answers `f`). -/
theorem calls_hyperCo (f : Req → Ans) (N : ℕ) (x : HyperInst N) (D : LCoset N) :
    GYield.calls (hyperCo O).resume f (hyperBound O (.hyper N x D))
        ((hyperCo O).start (.hyper N x D)) =
      (hyperIntCalls (liftLabel O) N (intFn f N) x D).map (fun r => Req.int N r.1 r.2) ++
        (hyperCalls (branches O) half minOrbit (ser O) N (hyperFn f N) x D).map
          fun r => Req.hyper N r.1 r.2 := by
  show GYield.calls (hyperResume O) f (hyperBound O (.hyper N x D))
    (hyperStart O (.hyper N x D)) = _
  rw [hyperStart_hyper, hyperIntCalls, hyperCalls]
  have hb := hyperBound_hyper (O := O) N x D
  by_cases h₁ : x.K.isEmpty = true
  · rw [ite_eq_left h₁, ite_eq_left h₁, ite_eq_left h₁, GYield.calls_done]
    rfl
  · rw [ite_eq_right h₁, ite_eq_right h₁, ite_eq_right h₁]
    by_cases h₂ : x.A.card ≤ 1
    · rw [ite_eq_left h₂, ite_eq_left h₂, ite_eq_left h₂, List.map_nil, List.append_nil]
      have hle : (hyperBaseList (liftLabel O) x).length ≤ hyperBound O (.hyper N x D) := by
        rw [length_hyperBaseList, hb]; omega
      rw [hyperCalls_of_le (run_hyperIterInt f N _ D) hle]
      exact calls_hyperIterInt f N _ D
    · rw [ite_eq_right h₂, ite_eq_right h₂, ite_eq_right h₂, List.map_nil, List.nil_append]
      by_cases h₃ : minOrbit D x.A = x.A
      · rw [ite_eq_left h₃, ite_eq_left h₃, calls_coMapSt (fun st a => hyperResume_branch st a)]
        have hrun := run_branch (O := O) f (.hyper N x D) (branches O D (half D x.A))
        have hle : (branches O D (half D x.A)).length ≤ hyperBound O (.hyper N x D) := by
          rw [hb]; omega
        rw [hyperCalls_of_le hrun hle, calls_branch, List.map_map]
        rfl
      · rw [ite_eq_right h₃, ite_eq_right h₃, hyperIntransStart, hyperIntransCalls]
        by_cases h₄ : (hyperBundles (minOrbit D x.A) x.K).length = x.K.length
        · rw [ite_eq_left h₄, ite_eq_left h₄, hb, show (branches O D (half D x.A)).length +
            4 * x.K.length + 2 = ((branches O D (half D x.A)).length + 4 * x.K.length + 1) + 1
            by omega, GYield.calls_succ_call]
          rfl
        · rw [ite_eq_right h₄, ite_eq_right h₄]
          by_cases h₅ : (hyperBundles (minOrbit D x.A) x.K).length = 1
          · rw [ite_eq_left h₅, ite_eq_left h₅, hb, show (branches O D (half D x.A)).length +
              4 * x.K.length + 2 = ((branches O D (half D x.A)).length + 4 * x.K.length + 1) + 1
              by omega, GYield.calls_succ_call]
            rfl
          · rw [ite_eq_right h₅, ite_eq_right h₅,
              hyperCalls_of_le (run_hyperBundStart f N D _ _ _) (hyperBund_fuel_le f N x D _ _),
              calls_hyperBundStart, List.map_append, List.map_map]
            rfl

/-- **The suspended states of CL_Hyper** at `(x, Δρ)`, with the answers `f`: `final N`; a state of
the iterated instance of CL_Int (the base cosets after the one requested); a state of the branch
loop (waiting for branch `j`, with the answers of the branches before it); a bundle state (waiting
for bundle `j`, with the answers to the bundles before it); a state of the iterated instance of
CL_Hyper on the classes. -/
theorem mem_suspensions_hyperCo (f : Req → Ans) (N : ℕ) (x : HyperInst N) (D : LCoset N)
    (p : Req × HyperSt)
    (hp : p ∈ GYield.suspensions (hyperCo O).resume f (hyperBound O (.hyper N x D))
      ((hyperCo O).start (.hyper N x D))) :
    p.2 = .final N ∨
      (∃ j < (hyperBaseList (liftLabel O) x).length,
        p.2 = .iterInt N ((hyperBaseList (liftLabel O) x).drop (j + 1))) ∨
      (∃ (j : ℕ) (_ : j < (branches O D (half D x.A)).length),
        p.2 = .branch ⟨.hyper N x D, branches O D (half D x.A), j,
          (((branches O D (half D x.A)).take j).map (branchAns f (.hyper N x D))).reverse⟩) ∨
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
        obtain ⟨-, rfl⟩ := Prod.mk.inj hqst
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

end Calls

end ShortestVectorLIP.WordRAM.SW19W
