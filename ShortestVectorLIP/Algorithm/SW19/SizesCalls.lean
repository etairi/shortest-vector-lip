import ShortestVectorLIP.Algorithm.SW19.Oracle

/-!
# [SW19]: the exact requests of one step, their congruences and the node count (M9, F8)

Stage F8 collects the size and cost facts of Level F that the word-RAM stages W3–W7 need for the
canonical labeling of [SW19] (arXiv:1806.07466v2, Theorem 17; `sw19Step O`,
`Algorithm/SW19/Oracle.lean`). This file fixes **the requests of one step, with their allowed
cosets**, and proves that the step reads the recursion only there.

The relation `sw19Reads O F r s` of `Algorithm/SW19/Oracle.lean` lets the requests of CL_Int,
CL_Hyper and CL_Set made by CL_Set carry *any* allowed coset. That is enough for the fuel argument
(their potentials do not depend on it) but not for sizes: the allowed coset of a request of an
iterated instance is the answer to the previous request, and its number of generators must be
tracked. Here the requests are listed exactly, in the order the step evaluates them:

* `clSetReqs`, `clIntReqs`, `clHyperReqs`: the requests of CL_Set, CL_Int and CL_Hyper made by one
  step of CL_Set, with their allowed cosets (`Δρ`, or the answer to the previous request of an
  iterated instance); `map_fst_clSetReqs` (their instances are those of `clSetCalls`);
* `sw19Calls O g r : List Req`: all requests of the step at `r`, given the answers `g`, in order
  (for CL_Diag: CL_Point, then CL_Diag; for CL_Hyper: CL_Int, then CL_Hyper; for CL_Set: CL_Int,
  then CL_Set, then CL_Hyper; for CL_Object: CL_Point, then the entries, then CL_Int, then
  CL_Set). The coroutine of the step (stage W6) is meant to issue exactly these requests; then
  `execNodes_eq_sw19Nodes` and `sw19Tree_of_execCall` (`Algorithm/SW19/SizesSteps.lean`) transfer
  the node count and the size invariant to the executed call tree of the generic machine.

## Main results

* **Congruences of the request lists of CL_Set** (flagged by stage F7): `clSetCalls_congr`,
  `clHyperCalls_congr` (the lists recomputed with other answers are unchanged when the answers
  agree on the instances of `clSetCalls` with `Δρ`; `clIntCalls` does not depend on the answers at
  all), and the exact versions `clSetReqs_congr`, `clHyperReqs_congr`, `clIntReqs_congr`.
* `clSet_congr_reqs`: one step of CL_Set reads CL_Int, CL_Hyper and CL_Set only at its exact
  requests.
* `sw19Calls_reads`: every request of `sw19Calls O g r` is read in the sense of `sw19Reads O g r`;
  `sw19Step_congr_calls`: **the step reads the recursion only at `sw19Calls`**, and
  `sw19Calls_congr`: with the same answers there, the step makes the same requests.
* `sum_reqPot_sw19Calls_le`: **the node inequality on the exact requests**, for a valid request
  and the correct answers: `1 + Σ_{s ∈ sw19Calls O (sw19Fix O) r} reqPot s ≤ reqPot r`.
* `sw19Calls_fuelRec_eq`: with fuel above the potential, the requests computed with the answers of
  the fuel recursion are those computed with the correct answers; for CL_Set's own lists,
  `clSetCalls_fuelRec_eq` and `clHyperCalls_fuelRec_eq`.
* **The call tree**: `sw19Nodes O k r`, the number of nodes of the call tree of the fuel recursion
  (the children of `r` at fuel `k + 1` are `sw19Calls O (fuelRec … k) r`), and `sw19Nodes_le`:
  `sw19Nodes O k r ≤ reqPot r` for valid `r` and `k > reqPot r`; at the root,
  `sw19Nodes_obj_le`: at most `potObj N X` nodes with the fuel `sw19Fuel N X`.
-/

namespace ShortestVectorLIP.Algorithm.SW19

open Equiv CLObj CLSet

/-! ### Congruences of the request lists of CL_Set -/

section Congr

variable {N : ℕ} {branches : ∀ {N : ℕ}, LCoset N → Finset (Fin N) → List (LCoset N)}
  {half : ∀ {N : ℕ}, LCoset N → Finset (Fin N) → Finset (Fin N)}
  {minOrbit : ∀ {N : ℕ}, LCoset N → Finset (Fin N) → Finset (Fin N)}
  {liftLabel : ∀ {N : ℕ}, Finset (Fin N) → LCoset N}
  {liftRestr : ∀ {N : ℕ}, LCoset N → Finset (Fin N) → LCoset N}
  {ser : ∀ {N : ℕ}, HFObj N → List ℕ}

/-- **The instances of CL_Set of one step do not change** when the answers of CL_Set agree on them
with the allowed coset `Δρ` (only the bundle requests of the case `1 < s < t` are read, through
`eqClassInsts_congr`). -/
theorem clSetCalls_congr {setF setF' : SetFn N} {x : SetInst N} {D : LCoset N}
    (h : ∀ y ∈ clSetCalls branches half minOrbit liftRestr ser N setF x D, setF' y D = setF y D) :
    clSetCalls branches half minOrbit liftRestr ser N setF' x D =
      clSetCalls branches half minOrbit liftRestr ser N setF x D := by
  unfold clSetCalls at h ⊢
  split_ifs at h ⊢
  all_goals try rfl
  rw [eqClassInsts_congr (setF := setF') (setF' := setF) fun b hb =>
    h _ (List.mem_append_left _ (List.mem_map_of_mem hb))]

/-- **The instances of CL_Hyper of one step of CL_Set do not change** when the answers of CL_Set
agree on the instances of `clSetCalls` with the allowed coset `Δρ` (only the bundle requests of the
case "some `A_{i,1}` differ" are read, through `neHyperInsts_congr`). -/
theorem clHyperCalls_congr {setF setF' : SetFn N} {x : SetInst N} {D : LCoset N}
    (h : ∀ y ∈ clSetCalls branches half minOrbit liftRestr ser N setF x D, setF' y D = setF y D) :
    clHyperCalls minOrbit ser N setF' x D = clHyperCalls minOrbit ser N setF x D := by
  unfold clHyperCalls
  unfold clSetCalls at h
  split_ifs at h ⊢
  all_goals try rfl
  exact neHyperInsts_congr (setF := setF') (setF' := setF) fun b hb => h _ (List.mem_map_of_mem hb)

end Congr

/-! ### The exact requests of one step of CL_Set -/

section Reqs

variable {N : ℕ}

/-- **The requests of CL_Set made by one step of CL_Set** at `(x, D)`, with their allowed cosets,
in the order they are made: the iterated instance of the case "(D) fails"; one request per class of
the transitive case; one request (`s = t`, `s = 1`), or the bundles followed by the iterated
instance (`1 < s < t`); the bundles of the case "some `A_{i,1}` differ". Their instances are
`clSetCalls` (`map_fst_clSetReqs`). -/
def clSetReqs (branches : ∀ {N : ℕ}, LCoset N → Finset (Fin N) → List (LCoset N))
    (half : ∀ {N : ℕ}, LCoset N → Finset (Fin N) → Finset (Fin N))
    (minOrbit : ∀ {N : ℕ}, LCoset N → Finset (Fin N) → Finset (Fin N))
    (liftRestr : ∀ {N : ℕ}, LCoset N → Finset (Fin N) → LCoset N)
    (ser : ∀ {N : ℕ}, HFObj N → List ℕ) (N : ℕ) (setF : SetFn N) (x : SetInst N)
    (D : LCoset N) : List (SetInst N × LCoset N) :=
  if x.L.isEmpty = true then []
  else if x.A.card ≤ 1 then []
  else if 2 ≤ (ordClasses (fun p => ser (tripleObj x.A x.C p)) x.L).length then
    CLHyper.iterCalls setF (tripleInsts ser x) D
  else if minOrbit (setHd x).2 x.A = x.A then
    (transInsts branches half liftRestr ser x).map fun y => (y, D)
  else if x.L.all (fun p => decide (minOrbit p.2 x.A = minOrbit (setHd x).2 x.A)) = true then
    if (eqBundles minOrbit liftRestr ser x).length = x.L.length then [(eqInstT minOrbit x, D)]
    else if (eqBundles minOrbit liftRestr ser x).length = 1 then [(eqInstOne minOrbit x, D)]
    else (eqBundles minOrbit liftRestr ser x).map (fun b => (eqBundleInst minOrbit x b, D)) ++
      CLHyper.iterCalls setF (eqClassInsts minOrbit liftRestr ser setF x D) D
  else (neBundles minOrbit x).map fun b => (neInst x b, D)

/-- **The requests of CL_Int made by one step of CL_Set**, with their allowed cosets: the iterated
instance on `clIntCalls`. -/
def clIntReqs (liftLabel : ∀ {N : ℕ}, Finset (Fin N) → LCoset N)
    (ser : ∀ {N : ℕ}, HFObj N → List ℕ) (N : ℕ) (intF : IntFn N) (x : SetInst N)
    (D : LCoset N) : List (LCoset N × LCoset N) :=
  CLHyper.iterCalls intF (clIntCalls liftLabel ser x) D

/-- **The requests of CL_Hyper made by one step of CL_Set**, with their allowed cosets: the
iterated instance on `clHyperCalls`. -/
def clHyperReqs (minOrbit : ∀ {N : ℕ}, LCoset N → Finset (Fin N) → Finset (Fin N))
    (ser : ∀ {N : ℕ}, HFObj N → List ℕ) (N : ℕ) (hyperF : HyperFn N) (setF : SetFn N)
    (x : SetInst N) (D : LCoset N) : List (HyperInst N × LCoset N) :=
  CLHyper.iterCalls hyperF (clHyperCalls minOrbit ser N setF x D) D

variable {branches : ∀ {N : ℕ}, LCoset N → Finset (Fin N) → List (LCoset N)}
  {half : ∀ {N : ℕ}, LCoset N → Finset (Fin N) → Finset (Fin N)}
  {minOrbit : ∀ {N : ℕ}, LCoset N → Finset (Fin N) → Finset (Fin N)}
  {liftLabel : ∀ {N : ℕ}, Finset (Fin N) → LCoset N}
  {liftRestr : ∀ {N : ℕ}, LCoset N → Finset (Fin N) → LCoset N}
  {ser : ∀ {N : ℕ}, HFObj N → List ℕ}

/-- The instances of the exact requests of CL_Set are those of `clSetCalls`. -/
theorem map_fst_clSetReqs (setF : SetFn N) (x : SetInst N) (D : LCoset N) :
    (clSetReqs branches half minOrbit liftRestr ser N setF x D).map Prod.fst =
      clSetCalls branches half minOrbit liftRestr ser N setF x D := by
  unfold clSetReqs clSetCalls
  split_ifs
  all_goals simp [CLHyper.map_fst_iterCalls, List.map_map, Function.comp_def]

/-- The instance of an exact request of CL_Set is an instance of `clSetCalls`. -/
theorem fst_mem_clSetCalls_of_mem_clSetReqs {setF : SetFn N} {x : SetInst N} {D : LCoset N}
    {r : SetInst N × LCoset N}
    (hr : r ∈ clSetReqs branches half minOrbit liftRestr ser N setF x D) :
    r.1 ∈ clSetCalls branches half minOrbit liftRestr ser N setF x D := by
  rw [← map_fst_clSetReqs]
  exact List.mem_map_of_mem hr

/-- The instances of the exact requests of CL_Int are `clIntCalls`. -/
theorem map_fst_clIntReqs (intF : IntFn N) (x : SetInst N) (D : LCoset N) :
    (clIntReqs liftLabel ser N intF x D).map Prod.fst = clIntCalls liftLabel ser x :=
  CLHyper.map_fst_iterCalls _ _ _

/-- The instances of the exact requests of CL_Hyper are `clHyperCalls`. -/
theorem map_fst_clHyperReqs (hyperF : HyperFn N) (setF : SetFn N) (x : SetInst N)
    (D : LCoset N) :
    (clHyperReqs minOrbit ser N hyperF setF x D).map Prod.fst =
      clHyperCalls minOrbit ser N setF x D :=
  CLHyper.map_fst_iterCalls _ _ _

/-- The coset of an exact request of CL_Int is an entry of `clIntCalls`. -/
theorem fst_mem_clIntCalls_of_mem_clIntReqs {intF : IntFn N} {x : SetInst N} {D : LCoset N}
    {r : LCoset N × LCoset N} (hr : r ∈ clIntReqs liftLabel ser N intF x D) :
    r.1 ∈ clIntCalls liftLabel ser x :=
  CLHyper.fst_mem_of_mem_iterCalls hr

/-- The instance of an exact request of CL_Hyper is an instance of `clHyperCalls`. -/
theorem fst_mem_clHyperCalls_of_mem_clHyperReqs {hyperF : HyperFn N} {setF : SetFn N}
    {x : SetInst N} {D : LCoset N} {r : HyperInst N × LCoset N}
    (hr : r ∈ clHyperReqs minOrbit ser N hyperF setF x D) :
    r.1 ∈ clHyperCalls minOrbit ser N setF x D :=
  CLHyper.fst_mem_of_mem_iterCalls hr

/-- One exact request of CL_Int per entry of `clIntCalls`. -/
theorem length_clIntReqs (intF : IntFn N) (x : SetInst N) (D : LCoset N) :
    (clIntReqs liftLabel ser N intF x D).length = (clIntCalls liftLabel ser x).length :=
  CLHyper.length_iterCalls _ _ _

/-- One exact request of CL_Set per instance of `clSetCalls`. -/
theorem length_clSetReqs (setF : SetFn N) (x : SetInst N) (D : LCoset N) :
    (clSetReqs branches half minOrbit liftRestr ser N setF x D).length =
      (clSetCalls branches half minOrbit liftRestr ser N setF x D).length := by
  rw [← map_fst_clSetReqs, List.length_map]

/-- One exact request of CL_Hyper per instance of `clHyperCalls`. -/
theorem length_clHyperReqs (hyperF : HyperFn N) (setF : SetFn N) (x : SetInst N) (D : LCoset N) :
    (clHyperReqs minOrbit ser N hyperF setF x D).length =
      (clHyperCalls minOrbit ser N setF x D).length :=
  CLHyper.length_iterCalls _ _ _

/-- With the same answers at its exact requests, a step of CL_Set makes the same requests of
CL_Set. -/
theorem clSetReqs_congr {setF setF' : SetFn N} {x : SetInst N} {D : LCoset N}
    (hs : ∀ r ∈ clSetReqs branches half minOrbit liftRestr ser N setF x D,
      setF' r.1 r.2 = setF r.1 r.2) :
    clSetReqs branches half minOrbit liftRestr ser N setF' x D =
      clSetReqs branches half minOrbit liftRestr ser N setF x D := by
  unfold clSetReqs at hs ⊢
  split_ifs at hs ⊢
  · rfl
  · rfl
  · exact (CLHyper.iterCL_congr hs).2
  · rfl
  · rfl
  · rfl
  · rw [eqClassInsts_congr (setF := setF') (setF' := setF) fun b hb =>
      hs _ (List.mem_append_left _ (List.mem_map_of_mem hb))]
    rw [(CLHyper.iterCL_congr fun r hr => hs r (List.mem_append_right _ hr)).2]
  · rfl

/-- The instances of CL_Hyper of a step of CL_Set do not change when the answers of CL_Set agree
at the exact requests of CL_Set. -/
theorem clHyperCalls_congr_reqs {setF setF' : SetFn N} {x : SetInst N} {D : LCoset N}
    (hs : ∀ r ∈ clSetReqs branches half minOrbit liftRestr ser N setF x D,
      setF' r.1 r.2 = setF r.1 r.2) :
    clHyperCalls minOrbit ser N setF' x D = clHyperCalls minOrbit ser N setF x D := by
  unfold clHyperCalls
  unfold clSetReqs at hs
  split_ifs at hs ⊢
  all_goals try rfl
  exact neHyperInsts_congr (setF := setF') (setF' := setF) fun b hb =>
    hs _ (List.mem_map_of_mem hb)

/-- With the same answers at its exact requests, a step of CL_Set makes the same requests of
CL_Hyper. -/
theorem clHyperReqs_congr {hyperF hyperF' : HyperFn N} {setF setF' : SetFn N} {x : SetInst N}
    {D : LCoset N}
    (hh : ∀ r ∈ clHyperReqs minOrbit ser N hyperF setF x D, hyperF' r.1 r.2 = hyperF r.1 r.2)
    (hs : ∀ r ∈ clSetReqs branches half minOrbit liftRestr ser N setF x D,
      setF' r.1 r.2 = setF r.1 r.2) :
    clHyperReqs minOrbit ser N hyperF' setF' x D = clHyperReqs minOrbit ser N hyperF setF x D := by
  unfold clHyperReqs at hh ⊢
  rw [clHyperCalls_congr_reqs hs]
  exact (CLHyper.iterCL_congr hh).2

/-- With the same answers at its exact requests, a step of CL_Set makes the same requests of
CL_Int. -/
theorem clIntReqs_congr {intF intF' : IntFn N} {x : SetInst N} {D : LCoset N}
    (hi : ∀ r ∈ clIntReqs liftLabel ser N intF x D, intF' r.1 r.2 = intF r.1 r.2) :
    clIntReqs liftLabel ser N intF' x D = clIntReqs liftLabel ser N intF x D :=
  (CLHyper.iterCL_congr hi).2

/-- **One step of CL_Set reads CL_Int, CL_Hyper and CL_Set only at its exact requests**
(`clIntReqs`, `clHyperReqs`, `clSetReqs`, computed with the unprimed answers). -/
theorem clSet_congr_reqs {merge : ∀ {N : ℕ}, List (LCoset N) → LCoset N} {intF intF' : IntFn N}
    {hyperF hyperF' : HyperFn N} {setF setF' : SetFn N} {x : SetInst N} {D : LCoset N}
    (hi : ∀ r ∈ clIntReqs liftLabel ser N intF x D, intF' r.1 r.2 = intF r.1 r.2)
    (hh : ∀ r ∈ clHyperReqs minOrbit ser N hyperF setF x D, hyperF' r.1 r.2 = hyperF r.1 r.2)
    (hs : ∀ r ∈ clSetReqs branches half minOrbit liftRestr ser N setF x D,
      setF' r.1 r.2 = setF r.1 r.2) :
    clSet merge branches half minOrbit liftLabel liftRestr ser N intF' hyperF' setF' x D =
      clSet merge branches half minOrbit liftLabel liftRestr ser N intF hyperF setF x D := by
  unfold clIntReqs clIntCalls at hi
  unfold clHyperReqs clHyperCalls at hh
  unfold clSetReqs at hs
  unfold clSet CLSet.nilStep CLSet.smallStep CLSet.tripleStep CLSet.transStep CLSet.eqStep
    CLSet.neStep
  split_ifs at hi hh hs ⊢
  · exact (CLHyper.iterCL_congr hi).1
  · exact (CLHyper.iterCL_congr hi).1
  · exact (CLHyper.iterCL_congr hs).1
  · rw [List.map_congr_left fun y hy => hs (y, D) (List.mem_map_of_mem hy)]
  · exact hs _ (List.mem_singleton_self _)
  · exact hs _ (List.mem_singleton_self _)
  · rw [eqClassInsts_congr (setF := setF') (setF' := setF) fun b hb =>
      hs _ (List.mem_append_left _ (List.mem_map_of_mem hb))]
    exact (CLHyper.iterCL_congr fun r hr => hs r (List.mem_append_right _ hr)).1
  · rw [neHyperInsts_congr (setF := setF') (setF' := setF) fun b hb =>
      hs _ (List.mem_map_of_mem hb)]
    exact (CLHyper.iterCL_congr hh).1

end Reqs

/-! ### All requests of one step -/

section Calls

variable (O : MembershipOracle)

/-- **The requests of one step at `r`**, given the answers `g`, with their allowed cosets, in the
order the step makes them: CL_Point, then CL_Diag (CL_Diag); CL_Diag (CL_Int); CL_Int, then
CL_Hyper (CL_Hyper); CL_Int, then CL_Set, then CL_Hyper (CL_Set); CL_Point, the entries, CL_Int,
then CL_Set (CL_Object). -/
def sw19Calls (g : Req → Ans) : Req → List Req
  | .point _ _ _ => []
  | .diag n A D => (diagPointCalls n A D).map (fun q => Req.point (n + n) q.1 q.2) ++
      (diagCalls (branches O) half minOrbit n (diagFn g n) A D).map fun r => Req.diag n r.1 r.2
  | .int N T D => [Req.diag N Finset.univ (double O T D)]
  | .hyper N x D =>
      (hyperIntCalls (liftLabel O) N (intFn g N) x D).map (fun r => Req.int N r.1 r.2) ++
      (hyperCalls (branches O) half minOrbit (ser O) N (hyperFn g N) x D).map
        fun r => Req.hyper N r.1 r.2
  | .set N x D =>
      (clIntReqs (liftLabel O) (ser O) N (intFn g N) x D).map (fun r => Req.int N r.1 r.2) ++
      ((clSetReqs (branches O) half minOrbit (liftRestr O) (ser O) N (setFn g N) x D).map
        (fun r => Req.set N r.1 r.2) ++
      (clHyperReqs minOrbit (ser O) N (hyperFn g N) (setFn g N) x D).map
        fun r => Req.hyper N r.1 r.2)
  | .obj N X D => (objPointCalls X D).map (fun q => Req.point N q.1 q.2) ++
      ((objObjCalls X D).map (fun r => Req.obj N r.1 r.2) ++
      ((objIntCalls (objFn g N) (intFn g N) X D).map (fun r => Req.int N r.1 r.2) ++
      (objSetCalls (ser O) (objFn g N) (setFn g N) X D).map fun r => Req.set N r.1 r.2))

/-- **Every exact request is read** in the sense of `sw19Reads` (so the potential facts of
`Algorithm/SW19/Oracle.lean` apply to it). -/
theorem sw19Calls_reads {g : Req → Ans} {r s : Req} (hs : s ∈ sw19Calls O g r) :
    sw19Reads O g r s := by
  cases r with
  | point N v D => exact absurd hs List.not_mem_nil
  | diag n A D =>
    simp only [sw19Calls, List.mem_append, List.mem_map] at hs
    rcases hs with ⟨q, hq, rfl⟩ | ⟨r', hr', rfl⟩
    · exact Or.inl ⟨q, hq, rfl⟩
    · exact Or.inr ⟨r', hr', rfl⟩
  | int N T D =>
    simp only [sw19Calls, List.mem_singleton] at hs
    exact hs
  | hyper N x D =>
    simp only [sw19Calls, List.mem_append, List.mem_map] at hs
    rcases hs with ⟨r', hr', rfl⟩ | ⟨r', hr', rfl⟩
    · exact Or.inl ⟨r', hr', rfl⟩
    · exact Or.inr ⟨r', hr', rfl⟩
  | set N x D =>
    simp only [sw19Calls, List.mem_append, List.mem_map] at hs
    rcases hs with ⟨r', hr', rfl⟩ | ⟨r', hr', rfl⟩ | ⟨r', hr', rfl⟩
    · exact Or.inl ⟨r'.1, fst_mem_clIntCalls_of_mem_clIntReqs hr', r'.2, rfl⟩
    · exact Or.inr (Or.inr ⟨r'.1, fst_mem_clSetCalls_of_mem_clSetReqs hr', r'.2, rfl⟩)
    · exact Or.inr (Or.inl ⟨r'.1, fst_mem_clHyperCalls_of_mem_clHyperReqs hr', r'.2, rfl⟩)
  | obj N X D =>
    simp only [sw19Calls, List.mem_append, List.mem_map] at hs
    rcases hs with ⟨q, hq, rfl⟩ | ⟨r', hr', rfl⟩ | ⟨r', hr', rfl⟩ | ⟨r', hr', rfl⟩
    · exact Or.inl ⟨q, hq, rfl⟩
    · exact Or.inr (Or.inr (Or.inr ⟨r', hr', rfl⟩))
    · exact Or.inr (Or.inl ⟨r', hr', rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨r', hr', rfl⟩))

/-- **The step reads the recursion only at its exact requests** (computed with `g`). -/
theorem sw19Step_congr_calls {g g' : Req → Ans} (r : Req)
    (h : ∀ s ∈ sw19Calls O g r, g' s = g s) : sw19Step O g' r = sw19Step O g r := by
  cases r with
  | point N v D => rfl
  | diag n A D =>
    simp only [sw19Step, assemble]
    rw [clDiag_congr (pointF := pointFn g (n + n)) (pointF' := pointFn g' (n + n))
      (diagF := diagFn g n) (diagF' := diagFn g' n)
      (fun q hq => by
        simp only [pointFn, h _ (List.mem_append_left _ (List.mem_map_of_mem hq))])
      (fun r hr => by
        simp only [diagFn, h _ (List.mem_append_right _ (List.mem_map_of_mem hr))])]
  | int N T D =>
    simp only [sw19Step, assemble]
    rw [clInt_congr (diagF := diagFn g N) (diagF' := diagFn g' N) fun r hr => by
      rw [intCalls, List.mem_singleton] at hr
      subst hr
      simp only [diagFn, h _ (List.mem_singleton_self _)]]
  | hyper N x D =>
    exact assemble_hyper_congr (fun r hr => h _ (List.mem_append_left _ (List.mem_map_of_mem hr)))
      (fun r hr => h _ (List.mem_append_right _ (List.mem_map_of_mem hr)))
  | set N x D =>
    simp only [sw19Step, assemble]
    rw [clSet_congr_reqs (intF := intFn g N) (intF' := intFn g' N) (hyperF := hyperFn g N)
      (hyperF' := hyperFn g' N) (setF := setFn g N) (setF' := setFn g' N)
      (fun r hr => by
        simp only [intFn, h _ (List.mem_append_left _ (List.mem_map_of_mem hr))])
      (fun r hr => by
        simp only [hyperFn,
          h _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_map_of_mem hr)))])
      (fun r hr => by
        simp only [setFn,
          h _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_map_of_mem hr)))])]
  | obj N X D =>
    exact assemble_obj_congr (fun q hq => h _ (List.mem_append_left _ (List.mem_map_of_mem hq)))
      (fun r hr => h _ (List.mem_append_right _ (List.mem_append_right _
        (List.mem_append_left _ (List.mem_map_of_mem hr)))))
      (fun r hr => h _ (List.mem_append_right _ (List.mem_append_right _
        (List.mem_append_right _ (List.mem_map_of_mem hr)))))
      (fun r hr => h _ (List.mem_append_right _ (List.mem_append_left _
        (List.mem_map_of_mem hr))))

/-- **With the same answers at its exact requests, the step makes the same requests.** -/
theorem sw19Calls_congr {g g' : Req → Ans} (r : Req) (h : ∀ s ∈ sw19Calls O g r, g' s = g s) :
    sw19Calls O g' r = sw19Calls O g r := by
  cases r with
  | point N v D => rfl
  | diag n A D =>
    simp only [sw19Calls]
    rw [diagCalls_congr (diagF := diagFn g n) (diagF' := diagFn g' n) fun r hr => by
      simp only [diagFn, h _ (List.mem_append_right _ (List.mem_map_of_mem hr))]]
  | int N T D => rfl
  | hyper N x D =>
    simp only [sw19Calls]
    rw [hyperIntCalls_congr (intF := intFn g N) (intF' := intFn g' N) fun r hr => by
        simp only [intFn, h _ (List.mem_append_left _ (List.mem_map_of_mem hr))],
      hyperCalls_congr (hyperF := hyperFn g N) (hyperF' := hyperFn g' N) fun r hr => by
        simp only [hyperFn, h _ (List.mem_append_right _ (List.mem_map_of_mem hr))]]
  | set N x D =>
    simp only [sw19Calls]
    have hs : ∀ r ∈ clSetReqs (branches O) half minOrbit (liftRestr O) (ser O) N (setFn g N) x D,
        setFn g' N r.1 r.2 = setFn g N r.1 r.2 := fun r hr => by
      simp only [setFn,
        h _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_map_of_mem hr)))]
    rw [clIntReqs_congr (intF := intFn g N) (intF' := intFn g' N) fun r hr => by
        simp only [intFn, h _ (List.mem_append_left _ (List.mem_map_of_mem hr))],
      clSetReqs_congr hs,
      clHyperReqs_congr (hyperF := hyperFn g N) (hyperF' := hyperFn g' N) (fun r hr => by
        simp only [hyperFn,
          h _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_map_of_mem hr)))]) hs]
  | obj N X D =>
    simp only [sw19Calls]
    have ho : ∀ r ∈ objObjCalls X D, objFn g' N r.1 r.2 = objFn g N r.1 r.2 := fun r hr => by
      simp only [objFn, h _ (List.mem_append_right _ (List.mem_append_left _
        (List.mem_map_of_mem hr)))]
    rw [objIntCalls_congr (intF := intFn g N) (intF' := intFn g' N) (fun r hr => by
        simp only [intFn, h _ (List.mem_append_right _ (List.mem_append_right _
          (List.mem_append_left _ (List.mem_map_of_mem hr))))]) ho,
      objSetCalls_congr (setF := setFn g N) (setF' := setFn g' N) (fun r hr => by
        simp only [setFn, h _ (List.mem_append_right _ (List.mem_append_right _
          (List.mem_append_right _ (List.mem_map_of_mem hr))))]) ho]

/-! ### The node inequality on the exact requests -/

/-- A sum of ones is the length. -/
theorem sum_map_const_one {α : Type*} (l : List α) : (l.map fun _ => (1 : ℕ)).sum = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.map_cons, List.sum_cons, ih, List.length_cons, Nat.add_comm]

/-- A sum of a constant `c` is the length times `c`. -/
theorem sum_map_const_mul {α : Type*} (l : List α) (c : ℕ) :
    (l.map fun _ => c).sum = l.length * c := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, ih, List.length_cons]
    ring

/-- **The node inequality on the exact requests**: at a valid request, with the correct answers,
one plus the potentials of the requests of the step is at most the potential of the request. -/
theorem sum_reqPot_sw19Calls_le (r : Req) (hr : reqValid r) :
    1 + ((sw19Calls O (sw19Fix O) r).map reqPot).sum ≤ reqPot r := by
  cases r with
  | point N v D => simp [sw19Calls, reqPot]
  | diag n A D =>
    have hans : ∀ A' D', diagValid A' D' → diagMeasure n A' D' < diagMeasure n A D →
        (fixDiag O n A' D').group ≤ D'.group := fun A' D' hv' _ =>
      (isCL_fixDiag O n).group_le hv'
    have h := reqPot_diag_calls O hr hans
    have e : ((diagPointCalls n A D).map (fun q => Req.point (n + n) q.1 q.2)).map reqPot =
        (diagPointCalls n A D).map fun _ => 1 := by
      rw [List.map_map]
      rfl
    simp only [sw19Calls, diagFn_sw19Fix, List.map_append, List.sum_append, e,
      sum_map_const_one, List.map_map]
    exact le_of_eq_of_le (by simp only [Function.comp_def]; omega) h
  | int N T D =>
    have h := reqPot_int_calls O T D
    simp only [sw19Calls, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    exact h
  | hyper N x D =>
    have hhyp : IsCL hyperEmb (fun y D' => hyperValid y D' ∧ hyperMeasure N y D' <
        hyperMeasure N x D) (fixHyper O N) := (isCL_fixHyper O N).mono fun _ _ h => h.1
    have h := reqPot_hyper_calls O (intF := fixInt O N) hr hhyp
    have e : ((hyperIntCalls (liftLabel O) N (fixInt O N) x D).map
        (fun r => Req.int N r.1 r.2)).map reqPot =
        (hyperIntCalls (liftLabel O) N (fixInt O N) x D).map fun _ => potInt N := by
      rw [List.map_map]
      rfl
    simp only [sw19Calls, intFn_sw19Fix, hyperFn_sw19Fix, List.map_append, List.sum_append, e,
      List.map_const', List.sum_replicate, smul_eq_mul, List.map_map]
    exact le_of_eq_of_le (by simp only [Function.comp_def]; omega) h
  | set N x D =>
    have h := reqPot_set_calls O (setF := fixSet O N) (x := x) (D := D) hr
    have eI : (((clIntReqs (liftLabel O) (ser O) N (fixInt O N) x D).map
        (fun r => Req.int N r.1 r.2)).map reqPot).sum =
        (clIntCalls (liftLabel O) (ser O) x).length * potInt N := by
      rw [List.map_map, ← length_clIntReqs (intF := fixInt O N) x D]
      exact sum_map_const_mul _ _
    have eS : (((clSetReqs (branches O) half minOrbit (liftRestr O) (ser O) N (fixSet O N) x D).map
        (fun r => Req.set N r.1 r.2)).map reqPot).sum =
        ((clSetCalls (branches O) half minOrbit (liftRestr O) (ser O) N (fixSet O N) x D).map
          fun y => potSetOf N (CLSet.clSetMeasure N y D)).sum := by
      rw [← map_fst_clSetReqs, List.map_map, List.map_map]
      rfl
    have eH : (((clHyperReqs minOrbit (ser O) N (fixHyper O N) (fixSet O N) x D).map
        (fun r => Req.hyper N r.1 r.2)).map reqPot).sum ≤
        ((clHyperCalls minOrbit (ser O) N (fixSet O N) x D).map
          fun z => potHyperMax N z.K.length).sum := by
      calc (((clHyperReqs minOrbit (ser O) N (fixHyper O N) (fixSet O N) x D).map
            (fun r => Req.hyper N r.1 r.2)).map reqPot).sum
          = ((clHyperReqs minOrbit (ser O) N (fixHyper O N) (fixSet O N) x D).map
              fun r => reqPot (Req.hyper N r.1 r.2)).sum := by
            simp only [List.map_map, Function.comp_def]
        _ ≤ ((clHyperReqs minOrbit (ser O) N (fixHyper O N) (fixSet O N) x D).map
              fun r => potHyperMax N r.1.K.length).sum :=
            List.sum_le_sum fun (r : HyperInst N × LCoset N) _ => reqPot_hyper_le r.1 r.2
        _ = (((clHyperReqs minOrbit (ser O) N (fixHyper O N) (fixSet O N) x D).map
              Prod.fst).map fun z => potHyperMax N z.K.length).sum := by
            simp only [List.map_map, Function.comp_def]
        _ = _ := by rw [map_fst_clHyperReqs]
    simp only [sw19Calls, intFn_sw19Fix, hyperFn_sw19Fix, setFn_sw19Fix, List.map_append,
      List.sum_append, eI, eS]
    omega
  | obj N X D =>
    have h := reqPot_obj_calls O (fixObj O N) (fixInt O N) (fixSet O N) X D
    have eP : ((objPointCalls X D).map (fun q => Req.point N q.1 q.2)).map reqPot =
        (objPointCalls X D).map fun _ => 1 := by
      rw [List.map_map]
      rfl
    have eI : (((objIntCalls (fixObj O N) (fixInt O N) X D).map
        (fun r => Req.int N r.1 r.2)).map reqPot).sum =
        (objIntCalls (fixObj O N) (fixInt O N) X D).length * potInt N := by
      rw [List.map_map]
      exact sum_map_const_mul _ _
    have eO : ((objObjCalls X D).map (fun r => Req.obj N r.1 r.2)).map reqPot =
        (objObjCalls X D).map fun r => potObj N r.1 := by
      rw [List.map_map]
      rfl
    have eS : ((objSetCalls (ser O) (fixObj O N) (fixSet O N) X D).map
        (fun r => Req.set N r.1 r.2)).map reqPot =
        (objSetCalls (ser O) (fixObj O N) (fixSet O N) X D).map
          fun r => potSetOf N (CLSet.clSetMeasure N r.1 r.2) := by
      rw [List.map_map]
      rfl
    simp only [sw19Calls, objFn_sw19Fix, intFn_sw19Fix, setFn_sw19Fix, List.map_append,
      List.sum_append, eP, sum_map_const_one, eI, eO, eS]
    omega

/-! ### The call tree of the fuel recursion -/

/-- With fuel above the potential, the answers of the fuel recursion are the correct answers at
every exact request of the step (computed with the correct answers). -/
theorem fuelRec_eq_of_mem_sw19Calls {k : ℕ} {r s : Req} (hr : reqValid r) (hk : reqPot r ≤ k)
    (hs : s ∈ sw19Calls O (sw19Fix O) r) :
    GMachine.fuelRec sw19Ans₀ (sw19Step O) k s = sw19Fix O s := by
  obtain ⟨hv, hlt⟩ := sw19Reads_lt O r s hr (sw19Calls_reads O hs)
  exact fuelRec_sw19Step O k s hv (lt_of_lt_of_le hlt hk)

/-- **With fuel above the potential, the requests are the correct ones**: the exact requests
computed with the answers of the fuel recursion at fuel `k ≥ reqPot r` are those computed with the
correct answers. -/
theorem sw19Calls_fuelRec_eq {k : ℕ} {r : Req} (hr : reqValid r) (hk : reqPot r ≤ k) :
    sw19Calls O (GMachine.fuelRec sw19Ans₀ (sw19Step O) k) r = sw19Calls O (sw19Fix O) r :=
  sw19Calls_congr O r fun _ hs => fuelRec_eq_of_mem_sw19Calls O hr hk hs

/-- **The instances of CL_Set of a step of CL_Set, recomputed with the answers of the fuel
recursion**, are those computed with the correct answers, for fuel above the potential (stage F7's
flag; `clIntCalls` does not depend on the answers). -/
theorem clSetCalls_fuelRec_eq {k N : ℕ} {x : SetInst N} {D : LCoset N} (hx : setValid x D)
    (hk : reqPot (.set N x D) ≤ k) :
    clSetCalls (branches O) half minOrbit (liftRestr O) (ser O) N
        (setFn (GMachine.fuelRec sw19Ans₀ (sw19Step O) k) N) x D =
      clSetCalls (branches O) half minOrbit (liftRestr O) (ser O) N (setFn (sw19Fix O) N) x D :=
  clSetCalls_congr fun y hy => by
    obtain ⟨hv, hlt⟩ := sw19Reads_lt O (.set N x D) (.set N y D) hx
      (Or.inr (Or.inr ⟨y, hy, D, rfl⟩))
    simp only [setFn]
    rw [fuelRec_sw19Step O k _ hv (lt_of_lt_of_le hlt hk)]

/-- **The instances of CL_Hyper of a step of CL_Set, recomputed with the answers of the fuel
recursion**, are those computed with the correct answers, for fuel above the potential. -/
theorem clHyperCalls_fuelRec_eq {k N : ℕ} {x : SetInst N} {D : LCoset N} (hx : setValid x D)
    (hk : reqPot (.set N x D) ≤ k) :
    clHyperCalls minOrbit (ser O) N (setFn (GMachine.fuelRec sw19Ans₀ (sw19Step O) k) N) x D =
      clHyperCalls minOrbit (ser O) N (setFn (sw19Fix O) N) x D :=
  clHyperCalls_congr (branches := branches O) (half := half) (liftRestr := liftRestr O)
    fun y hy => by
      obtain ⟨hv, hlt⟩ := sw19Reads_lt O (.set N x D) (.set N y D) hx
        (Or.inr (Or.inr ⟨y, hy, D, rfl⟩))
      simp only [setFn]
      rw [fuelRec_sw19Step O k _ hv (lt_of_lt_of_le hlt hk)]

/-- **The number of nodes of the call tree** of the fuel recursion below the request `r` with fuel
`k`: one node for `r`, and the trees of its exact requests at fuel `k - 1`, computed with the
answers of the fuel recursion at fuel `k - 1` (a request with fuel `0` is a leaf). This is
`GMachine.execNodes` for a coroutine issuing the requests `sw19Calls`. -/
def sw19Nodes : ℕ → Req → ℕ
  | 0, _ => 1
  | k + 1, r => 1 +
      ((sw19Calls O (GMachine.fuelRec sw19Ans₀ (sw19Step O) k) r).map (sw19Nodes k)).sum

/-- **Potentials bound the call tree**: below a valid request `r` with fuel above `reqPot r`, the
call tree of the fuel recursion has at most `reqPot r` nodes. -/
theorem sw19Nodes_le : ∀ (k : ℕ) (r : Req), reqValid r → reqPot r < k → sw19Nodes O k r ≤ reqPot r
  | 0, _, _, hk => absurd hk (Nat.not_lt_zero _)
  | k + 1, r, hr, hk => by
    have hk' : reqPot r ≤ k := Nat.lt_succ_iff.1 hk
    rw [sw19Nodes, sw19Calls_fuelRec_eq O hr hk']
    have hsum := sum_reqPot_sw19Calls_le O r hr
    have hle : ((sw19Calls O (sw19Fix O) r).map (sw19Nodes O k)).sum ≤
        ((sw19Calls O (sw19Fix O) r).map reqPot).sum := by
      refine List.sum_le_sum fun s hs => ?_
      obtain ⟨hv, hlt⟩ := sw19Reads_lt O r s hr (sw19Calls_reads O hs)
      exact sw19Nodes_le k s hv (lt_of_lt_of_le hlt hk')
    omega

/-- **The call tree of the canonical labeling** at the root request `.obj N X D` with the fuel
`sw19Fuel N X` has at most `potObj N X` nodes. -/
theorem sw19Nodes_obj_le {N : ℕ} (X : HFObj N) (D : LCoset N) :
    sw19Nodes O (sw19Fuel N X) (.obj N X D) ≤ potObj N X :=
  sw19Nodes_le O _ (.obj N X D) trivial (Nat.lt_succ_self _)

end Calls

end ShortestVectorLIP.Algorithm.SW19
