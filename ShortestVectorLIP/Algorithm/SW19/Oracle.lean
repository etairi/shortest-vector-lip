import ShortestVectorLIP.Algorithm.SW19.CLObj
import ShortestVectorLIP.Algorithm.SW19.CLSetCost
import ShortestVectorLIP.Algorithm.SW19.CLInt
import ShortestVectorLIP.Algorithm.SW19.CLPoint
import ShortestVectorLIP.Algorithm.SW19.Knot
import ShortestVectorLIP.Algorithm.SW19.ToolkitCost

/-!
# [SW19]: the computable canonical labeling and its fuel (M9, F7)

The procedures of [SW19] (arXiv:1806.07466v2) with the toolkit of a membership oracle `O`
(stages F1, F2) are assembled into one step function on requests (plan, D2):

`sw19Step O = assemble (clPoint O) (clDiag …) (clInt (double O)) (clHyper …) (clSet …)
  (clObj (ser O))`.

The canonical labeling is the fuel recursion `GMachine.fuelRec sw19Ans₀ (sw19Step O)` at the request
`.obj N X D` with fuel `sw19Fuel N X = potObj N X + 1` (`sw19Run`). This file shows that it agrees
with the procedures tied by well-founded recursion (`Algorithm/SW19/Knot.lean`), hence satisfies
(CL1) and (CL2), and bounds the number of steps.

## The fixed point and the reads

* `fixDiag O`, `fixInt O`, `fixHyper O`, `fixSet O`, `fixObj O`: the procedures tied by well-founded
  recursion on the measures of the step specifications (`diagMeasure`, `hyperMeasure`,
  `CLSet.clSetMeasure`, `objMeasure`); they are canonical labelings (`isCL_fixObj`, …).
  `sw19Fix O : Req → Ans` answers every request with them.
* `reqValid`: the preconditions of [SW19] on a request (`diagValid`, `hyperValid`, `setValid`).
* `sw19Reads O F r s`: the request `s` is read by the step at `r` when the answers are `F`; the
  requests of CL_Int and CL_Hyper made by CL_Set are read with every allowed coset
  (`clSet_congr_calls`).
* `sw19Step_fix`: `sw19Fix O` is a fixed point of the step on valid requests (each step reads its
  own procedure only on requests of smaller measure: `diagCalls_valid_lt`, `hyperCalls_lt`,
  `clSetCalls_lt`, `objObjCalls_lt`); `sw19Step_guard`: the step at `r` reads only
  `sw19Reads O (sw19Fix O) r` (`clDiag_congr`, `clInt_congr`, `assemble_hyper_congr`,
  `clSet_congr_calls`, `assemble_obj_congr`).

## The potential (the node bound)

`reqPot` bounds the number of nodes of the call tree below a valid request:

* `.point`: `1`;
* `.diag n A D`: `2 · diagMeasure n A D` (`≤ 2 · 2^{6|A|} (|A| + 1)²`);
* `.int N T D`: `potInt N = 1 + 2 · 2^{6N} (N + 1)²`;
* `.hyper N x D`: `potHyperFactor N · hyperMeasure N x D` with `potHyperFactor N = 1 + 4 potInt N`;
* `.set N x D`: `potSetOf N M = M · potSetFactor N M`, `M = clSetMeasure N x D`, with
  `potSetFactor N M = 1 + 2 M potInt N + M potHyperMax N M`, where `potHyperMax N K` bounds the
  potential of a hypergraph request with at most `K` hyperedges uniformly in its allowed coset;
* `.obj N X D`: `potObj N X`, by recursion on `X`: `2` for a vertex, `1 + potInt N` for a coset,
  `1 + Σ potObj Xᵢ + t potInt N` for a tuple and `1 + Σ potObj Xᵢ + t potSetOf N (potSetCm N t)`
  for a set with `t` entries, `potSetCm N t = 2^{14N} (N + 1) (t + 1)³`.

**The node inequalities** (`reqPot_diag_calls`, `reqPot_int_calls`, `reqPot_hyper_calls`,
`reqPot_set_calls`, `reqPot_obj_calls`, with `reqPot_hyper_le`): one plus the potentials of the
requests read by a step is at most the potential of the step (the requests of CL_Hyper made by
CL_Set counted with `potHyperMax`). They come from the per-step sums of stages F4–F6
(`diagCalls_potential`, `sum_hyperMeasure_hyperCalls_lt`, `CLSet.sum_clSetMeasure_clSetCalls_lt`)
and imply that every request read has smaller potential (`sw19Reads_lt`). By induction on the
potential, the call tree below a valid request `r` has at most `reqPot r` nodes (stage F8 applies
this to the coroutine of stage W6).

## Main results

* `fuelRec_sw19Step`: **fuel suffices**: `fuelRec sw19Ans₀ (sw19Step O) k r = sw19Fix O r` for every
  valid `r` and `k > reqPot r` (`fuelRec_eq_of_fix`).
* `sw19Run_eq`: `sw19Run O X D = fixObj O N X D`, and `isCL_sw19Run`: the computable `sw19Run O` is
  a canonical labeling of all objects, for every membership oracle `O`.
* `length_sw19Run_snd_le`: its output has at most `max |D.2| (2N)²` generators (every procedure's
  output is pruned or inherits the bound; `fuelRec_sw19Step_gens_le`).
-/

namespace ShortestVectorLIP.Algorithm.SW19

open Equiv CLObj

/-! ### Generators of the outputs of one step -/

section Gens

variable {merge : ∀ {N : ℕ}, List (LCoset N) → LCoset N}
  {branches : ∀ {N : ℕ}, LCoset N → Finset (Fin N) → List (LCoset N)}
  {half : ∀ {N : ℕ}, LCoset N → Finset (Fin N) → Finset (Fin N)}
  {minOrbit : ∀ {N : ℕ}, LCoset N → Finset (Fin N) → Finset (Fin N)}
  {liftLabel : ∀ {N : ℕ}, Finset (Fin N) → LCoset N}
  {liftRestr : ∀ {N : ℕ}, LCoset N → Finset (Fin N) → LCoset N}
  {ser : ∀ {N : ℕ}, HFObj N → List ℕ}

/-- The generators of an answer read at another degree. -/
theorem Ans.length_get_snd_le (a : Ans) (M : ℕ) : (a.get M).2.length ≤ a.2.2.length := by
  obtain ⟨M', C⟩ := a
  unfold Ans.get
  split
  · rename_i h
    subst h
    exact le_rfl
  · exact Nat.zero_le _

/-- **The generators of CL_Diag's output**: bounded as those of the procedures it calls. -/
theorem length_clDiag_snd_le {n : ℕ} {pointF : PointFn (n + n)} {diagF : DiagFn n} {B : ℕ}
    (hm : ∀ l : List (LCoset (n + n)), (merge l).2.length ≤ B)
    (hp : ∀ v D, (pointF v D).2.length ≤ max D.2.length B)
    (hd : ∀ A D, (diagF A D).2.length ≤ max D.2.length B) (A : Finset (Fin n))
    (D : LCoset (n + n)) :
    (clDiag merge branches half minOrbit ser n pointF diagF A D).2.length ≤ max D.2.length B := by
  unfold clDiag
  split_ifs
  · exact hp _ D
  · exact (hm _).trans (le_max_right _ _)
  · exact (hd _ _).trans (max_le (hd _ _) (le_max_right _ _))
  · exact le_max_left _ _

/-- **The generators of CL_Hyper's output**: bounded as those of the procedures it calls. -/
theorem length_clHyper_snd_le {N : ℕ} {intF : IntFn N} {hyperF : HyperFn N} {B : ℕ}
    (hm : ∀ l : List (LCoset N), (merge l).2.length ≤ B)
    (hi : ∀ T D, (intF T D).2.length ≤ max D.2.length B)
    (hh : ∀ x D, (hyperF x D).2.length ≤ max D.2.length B) (x : HyperInst N) (D : LCoset N) :
    (clHyper merge branches half minOrbit liftLabel ser N intF hyperF x D).2.length ≤
      max D.2.length B := by
  unfold clHyper hyperTrans hyperIntrans
  split_ifs
  all_goals first
    | exact le_max_left _ _
    | exact length_iterCL_snd_le hi _ D
    | exact length_iterCL_snd_le hh _ D
    | exact hh _ D
    | exact (hm _).trans (le_max_right _ _)

/-- **The generators of CL_Set's output**: bounded as those of the procedures it calls. -/
theorem length_clSet_snd_le {N : ℕ} {intF : IntFn N} {hyperF : HyperFn N} {setF : SetFn N}
    {B : ℕ} (hm : ∀ l : List (LCoset N), (merge l).2.length ≤ B)
    (hi : ∀ T D, (intF T D).2.length ≤ max D.2.length B)
    (hh : ∀ x D, (hyperF x D).2.length ≤ max D.2.length B)
    (hs : ∀ x D, (setF x D).2.length ≤ max D.2.length B) (x : SetInst N) (D : LCoset N) :
    (clSet merge branches half minOrbit liftLabel liftRestr ser N intF hyperF setF x D).2.length ≤
      max D.2.length B := by
  unfold clSet CLSet.nilStep CLSet.smallStep CLSet.tripleStep CLSet.transStep CLSet.eqStep
    CLSet.neStep
  split_ifs
  all_goals first
    | exact length_iterCL_snd_le hi _ D
    | exact length_iterCL_snd_le hh _ D
    | exact length_iterCL_snd_le hs _ D
    | exact hs _ D
    | exact (hm _).trans (le_max_right _ _)

end Gens

/-! ### Potentials -/

section Pot

/-- **The potential of a request of CL_Int** on `Fin N`: one plus twice the largest measure
`2^{6N} (N + 1)²` of its request of CL_Diag over `Fin (N + N)` with focus `V`. -/
def potInt (N : ℕ) : ℕ :=
  1 + 2 * (2 ^ (6 * N) * (N + 1) ^ 2)

/-- The factor of the potential of CL_Hyper: one step and its at most four calls of CL_Int. -/
def potHyperFactor (N : ℕ) : ℕ :=
  1 + 4 * potInt N

/-- **A uniform bound on the potential of a request of CL_Hyper** with at most `K` hyperedges on
`Fin N`, for every focus and every allowed coset (`reqPot_hyper_le`). -/
def potHyperMax (N K : ℕ) : ℕ :=
  potHyperFactor N * (2 ^ (6 * N) * (N + 1) * (K + 1) ^ 3)

/-- The factor of the potential of CL_Set at measure `M`: one step, its at most `2M` calls of
CL_Int and its at most `M` calls of CL_Hyper (`|L| < M`). -/
def potSetFactor (N M : ℕ) : ℕ :=
  1 + 2 * (M * potInt N) + M * potHyperMax N M

/-- **The potential of a request of CL_Set** of measure `M = clSetMeasure N x D`. -/
def potSetOf (N M : ℕ) : ℕ :=
  M * potSetFactor N M

/-- A bound on the measure of the initial instances of CL_Set made by CL_Object on a set with `K`
entries (`CLSet.clSetMeasure_le`). -/
def potSetCm (N K : ℕ) : ℕ :=
  2 ^ (14 * N) * (N + 1) * (K + 1) ^ 3

variable {N : ℕ}

mutual

/-- **The potential of a request of CL_Object** at `X`, by recursion on `X`: the step, its requests
on the entries, and its calls of CL_Point, CL_Int and CL_Set. Computable. -/
def potObj (N : ℕ) : HFObj N → ℕ
  | .vertex _ => 2
  | .coset _ _ => 1 + potInt N
  | .tuple l => 1 + potObjList N l + l.length * potInt N
  | .set l => 1 + potObjList N l + l.length * potSetOf N (potSetCm N l.length)

/-- The total potential of a list of objects (mutual with `potObj`). -/
def potObjList (N : ℕ) : List (HFObj N) → ℕ
  | [] => 0
  | X :: l => potObj N X + potObjList N l

end

/-- The total potential of a list is the sum of the potentials of its entries. -/
theorem potObjList_eq_sum (l : List (HFObj N)) : potObjList N l = (l.map (potObj N)).sum := by
  induction l with
  | nil => rw [potObjList, List.map_nil, List.sum_nil]
  | cons X l ih => rw [potObjList, ih, List.map_cons, List.sum_cons]

/-- `potHyperMax N` is monotone in the number of hyperedges. -/
theorem potHyperMax_mono {K K' : ℕ} (h : K ≤ K') : potHyperMax N K ≤ potHyperMax N K' := by
  unfold potHyperMax
  gcongr

/-- `potSetFactor N` is monotone. -/
theorem potSetFactor_mono {M M' : ℕ} (h : M ≤ M') : potSetFactor N M ≤ potSetFactor N M' := by
  unfold potSetFactor
  exact Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h)) _)
    (Nat.mul_le_mul h (potHyperMax_mono h))

/-- `potSetFactor` is positive. -/
theorem one_le_potSetFactor (M : ℕ) : 1 ≤ potSetFactor N M := by
  unfold potSetFactor
  omega

/-- `potSetOf N` is monotone. -/
theorem potSetOf_mono {M M' : ℕ} (h : M ≤ M') : potSetOf N M ≤ potSetOf N M' :=
  Nat.mul_le_mul h (potSetFactor_mono h)

/-- `potSetOf N` is strictly monotone. -/
theorem potSetOf_lt {M M' : ℕ} (h : M < M') : potSetOf N M < potSetOf N M' :=
  calc potSetOf N M ≤ M * potSetFactor N M' := Nat.mul_le_mul_left _ (potSetFactor_mono h.le)
    _ < M' * potSetFactor N M' :=
      Nat.mul_lt_mul_of_pos_right h (one_le_potSetFactor M')

end Pot

/-! ### Requests: validity, potential, generators -/

/-- **The preconditions of [SW19]** on a request: `Δ ≤ Stab(Ṽ, A)` for CL_Diag, `Δ ≤ Stab(A)` and
(A) for CL_Hyper, `Θᵢ ≤ Stab(A, C)`, (C) and (AC) for CL_Set; none for the others. -/
def reqValid : Req → Prop
  | .point _ _ _ => True
  | .diag _ A D => diagValid A D
  | .int _ _ _ => True
  | .hyper _ x D => hyperValid x D
  | .set _ x D => setValid x D
  | .obj _ _ _ => True

/-- **The potential of a request**: an upper bound on the number of nodes of its call tree (the
node inequalities `reqPot_diag_calls`, …, `reqPot_obj_calls`). -/
noncomputable def reqPot : Req → ℕ
  | .point _ _ _ => 1
  | .diag n A D => 2 * diagMeasure n A D
  | .int N _ _ => potInt N
  | .hyper N x D => potHyperFactor N * hyperMeasure N x D
  | .set N x D => potSetOf N (CLSet.clSetMeasure N x D)
  | .obj N X _ => potObj N X

/-- The number of generators of the allowed coset of a request. -/
def reqDGens : Req → ℕ
  | .point _ _ D => D.2.length
  | .diag _ _ D => D.2.length
  | .int _ _ D => D.2.length
  | .hyper _ _ D => D.2.length
  | .set _ _ D => D.2.length
  | .obj _ _ D => D.2.length

/-- The bound on the generators of a pruned coset produced at a request: `N²` for CL_Point,
`(2n)²` for CL_Diag over `Fin (n + n)`, `(2N)²` otherwise (CL_Int returns the generators of an
answer of CL_Diag over `Fin (N + N)`, induced on `Fin N`). -/
def reqGensBound : Req → ℕ
  | .point N _ _ => N * N
  | .diag n _ _ => (n + n) * (n + n)
  | .int N _ _ => (N + N) * (N + N)
  | .hyper N _ _ => (N + N) * (N + N)
  | .set N _ _ => (N + N) * (N + N)
  | .obj N _ _ => (N + N) * (N + N)

/-! ### The procedures with the toolkit of `O` -/

section Fix

variable (O : MembershipOracle)

/-- **The one step function of [SW19]** with the toolkit of `O`: `assemble` over CL_Point,
CL_Diag, CL_Int, CL_Hyper, CL_Set and CL_Object (stages F4–F7). -/
def sw19Step : (Req → Ans) → Req → Ans :=
  assemble (clPoint O) (clDiag (merge O) (branches O) half minOrbit (ser O)) (clInt (double O))
    (clHyper (merge O) (branches O) half minOrbit (liftLabel O) (ser O))
    (clSet (merge O) (branches O) half minOrbit (liftLabel O) (liftRestr O) (ser O))
    (clObj (ser O))

/-- The answer at fuel `0` (never used with sufficient fuel). -/
def sw19Ans₀ : Ans :=
  ⟨0, (1, [])⟩

/-- **The fuel** of the request `.obj N X D`: one more than its potential. Computable. -/
def sw19Fuel (N : ℕ) (X : HFObj N) : ℕ :=
  potObj N X + 1

/-- **The canonical labeling of [SW19, Theorem 17]**, computed by the fuel recursion of the step
at `.obj N X D`. -/
def sw19Run {N : ℕ} (X : HFObj N) (D : LCoset N) : LCoset N :=
  (GMachine.fuelRec sw19Ans₀ (sw19Step O) (sw19Fuel N X) (.obj N X D)).get N

/-- CL_Match on the diagonal tied by well-founded recursion. -/
def fixDiag (n : ℕ) : DiagFn n :=
  diagKnot (clPoint O) (clDiag (merge O) (branches O) half minOrbit (ser O)) diagMeasure n

/-- CL_Int from the tied CL_Match. -/
def fixInt (N : ℕ) : IntFn N :=
  clInt (double O) N (fixDiag O N)

/-- CL_Hyper tied by well-founded recursion on `hyperMeasure`. -/
noncomputable def fixHyper (N : ℕ) : HyperFn N :=
  knot (hyperMeasure N) (clHyper (merge O) (branches O) half minOrbit (liftLabel O) (ser O) N
    (fixInt O N))

/-- CL_Set tied by well-founded recursion on `clSetMeasure`. -/
noncomputable def fixSet (N : ℕ) : SetFn N :=
  knot (CLSet.clSetMeasure N) (clSet (merge O) (branches O) half minOrbit (liftLabel O)
    (liftRestr O) (ser O) N (fixInt O N) (fixHyper O N))

/-- CL_Object tied by well-founded recursion on `objMeasure`. -/
noncomputable def fixObj (N : ℕ) : ObjFn N :=
  knot (objMeasure N) (clObj (ser O) N (clPoint O N) (fixInt O N) (fixSet O N))

/-- **The answers of the tied procedures** on all requests. -/
noncomputable def sw19Fix : Req → Ans
  | .point N v D => ⟨N, clPoint O N v D⟩
  | .diag n A D => ⟨n + n, fixDiag O n A D⟩
  | .int N T D => ⟨N, fixInt O N T D⟩
  | .hyper N x D => ⟨N, fixHyper O N x D⟩
  | .set N x D => ⟨N, fixSet O N x D⟩
  | .obj N X D => ⟨N, fixObj O N X D⟩

/-- The tied CL_Match on the diagonal is a canonical labeling ([SW19, Lemma 5]). -/
theorem isCL_fixDiag (n : ℕ) : IsCL diagEmb diagValid (fixDiag O n) :=
  isCL_diagKnot (pointSpec_clPoint O) (diagStepSpec_clDiag (mergeSpec_merge O)
    (branchesSpec_branches O) halfSpec_half minOrbitSpec_minOrbit (serSpec_ser O)) n

/-- The tied CL_Int is a canonical labeling ([SW19, Lemma 8]). -/
theorem isCL_fixInt (N : ℕ) : IsCL intEmb intValid (fixInt O N) :=
  intStepSpec_clInt (doubleSpec_double O) N _ (isCL_fixDiag O N)

/-- The tied CL_Hyper is a canonical labeling ([SW19, Lemma 12]). -/
theorem isCL_fixHyper (N : ℕ) : IsCL hyperEmb hyperValid (fixHyper O N) :=
  isCL_knot (hyperMeasure_inv N) fun g m hg =>
    (clHyper_spec (mergeSpec_merge O) (branchesSpec_branches O) halfSpec_half
      minOrbitSpec_minOrbit (liftLabelSpec_liftLabel O) (serSpec_ser O)).2 N _ g m
      (isCL_fixInt O N) hg

/-- The tied CL_Set is a canonical labeling ([SW19, Lemma 15]). -/
theorem isCL_fixSet (N : ℕ) : IsCL setEmb setValid (fixSet O N) :=
  isCL_knot (CLSet.clSetMeasure_inv N) fun g m hg =>
    (clSet_setStepSpec (mergeSpec_merge O) (branchesSpec_branches O) halfSpec_half
      minOrbitSpec_minOrbit (liftLabelSpec_liftLabel O) (liftRestrSpec_liftRestr O)
      (serSpec_ser O)).2 N _ _ g m (isCL_fixInt O N) (isCL_fixHyper O N) hg

/-- The tied CL_Object is a canonical labeling ([SW19, Theorem 17]). -/
theorem isCL_fixObj (N : ℕ) : IsCL objEmb objValid (fixObj O N) :=
  isCL_knot (measureInv_objMeasure N) fun g m hg =>
    (objStepSpec_clObj (serSpec_ser O)).2 N _ _ _ g m (pointSpec_clPoint O N) (isCL_fixInt O N)
      (isCL_fixSet O N) hg

/-- CL_Point induced by the tied procedures. -/
@[simp]
theorem pointFn_sw19Fix (N : ℕ) : pointFn (sw19Fix O) N = clPoint O N := by
  funext v D
  simp [pointFn, sw19Fix]

/-- CL_Match induced by the tied procedures. -/
@[simp]
theorem diagFn_sw19Fix (n : ℕ) : diagFn (sw19Fix O) n = fixDiag O n := by
  funext A D
  simp [diagFn, sw19Fix]

/-- CL_Int induced by the tied procedures. -/
@[simp]
theorem intFn_sw19Fix (N : ℕ) : intFn (sw19Fix O) N = fixInt O N := by
  funext T D
  simp [intFn, sw19Fix]

/-- CL_Hyper induced by the tied procedures. -/
@[simp]
theorem hyperFn_sw19Fix (N : ℕ) : hyperFn (sw19Fix O) N = fixHyper O N := by
  funext x D
  simp [hyperFn, sw19Fix]

/-- CL_Set induced by the tied procedures. -/
@[simp]
theorem setFn_sw19Fix (N : ℕ) : setFn (sw19Fix O) N = fixSet O N := by
  funext x D
  simp [setFn, sw19Fix]

/-- CL_Object induced by the tied procedures. -/
@[simp]
theorem objFn_sw19Fix (N : ℕ) : objFn (sw19Fix O) N = fixObj O N := by
  funext X D
  simp [objFn, sw19Fix]

/-! #### The tied procedures unfold one level on valid requests -/

/-- CL_Diag unfolds one level on valid requests (its self-calls have smaller measure). -/
theorem fixDiag_eq {n : ℕ} {A : Finset (Fin n)} {D : LCoset (n + n)} (hv : diagValid A D) :
    fixDiag O n A D = clDiag (merge O) (branches O) half minOrbit (ser O) n (clPoint O (n + n))
      (fixDiag O n) A D := by
  conv_lhs => rw [fixDiag, diagKnot, knot_eq]
  refine (clDiag_congr (fun _ _ => rfl) fun r hr => ?_).symm
  have h := (diagCalls_valid_lt (branchesSpec_branches O) halfSpec_half minOrbitSpec_minOrbit hv
    (fun A' D' hv' _ => (isCL_fixDiag O n).group_le hv') r hr).2
  exact (ite_eq_left h).symm

/-- CL_Hyper unfolds one level on valid requests. -/
theorem fixHyper_eq {N : ℕ} {x : HyperInst N} {D : LCoset N} (hv : hyperValid x D) :
    fixHyper O N x D = clHyper (merge O) (branches O) half minOrbit (liftLabel O) (ser O) N
      (fixInt O N) (fixHyper O N) x D := by
  conv_lhs => rw [fixHyper, knot_eq]
  refine clHyper_congr (fun _ _ => rfl) fun r hr => ?_
  have h := (hyperCalls_lt (ser := ser O) (branchesSpec_branches O) halfSpec_half
    minOrbitSpec_minOrbit hv ((isCL_fixHyper O N).mono fun _ _ h => h.1) r hr).2
  exact ite_eq_left h

/-- CL_Set unfolds one level on valid requests. -/
theorem fixSet_eq {N : ℕ} {x : SetInst N} {D : LCoset N} (hv : setValid x D) :
    fixSet O N x D = clSet (merge O) (branches O) half minOrbit (liftLabel O) (liftRestr O)
      (ser O) N (fixInt O N) (fixHyper O N) (fixSet O N) x D := by
  conv_lhs => rw [fixSet, knot_eq]
  refine (clSet_congr fun y hy D' => ?_).symm
  have h := (clSetCalls_lt (branchesSpec_branches O) halfSpec_half minOrbitSpec_minOrbit
    (liftRestrSpec_liftRestr O) (serSpec_ser O) hv hy D').2
  exact (ite_eq_left h).symm

/-- CL_Object unfolds one level (its self-calls are on the entries, of smaller depth). -/
theorem fixObj_eq {N : ℕ} (X : HFObj N) (D : LCoset N) :
    fixObj O N X D = clObj (ser O) N (clPoint O N) (fixInt O N) (fixSet O N) (fixObj O N) X D := by
  conv_lhs => rw [fixObj, knot_eq]
  refine clObj_congr (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) fun r hr => ?_
  obtain ⟨e, h⟩ := objObjCalls_lt hr
  rw [e]
  exact ite_eq_left h

/-! #### The fixed point -/

/-- **The tied procedures are a fixed point of the step on valid requests.** -/
theorem sw19Step_fix (r : Req) (hr : reqValid r) : sw19Step O (sw19Fix O) r = sw19Fix O r := by
  cases r with
  | point N v D => rfl
  | diag n A D =>
    simp only [sw19Step, assemble, pointFn_sw19Fix, diagFn_sw19Fix]
    rw [sw19Fix, fixDiag_eq O hr]
  | int N T D =>
    simp only [sw19Step, assemble, diagFn_sw19Fix]
    rfl
  | hyper N x D =>
    simp only [sw19Step, assemble, intFn_sw19Fix, hyperFn_sw19Fix]
    rw [sw19Fix, fixHyper_eq O hr]
  | set N x D =>
    simp only [sw19Step, assemble, intFn_sw19Fix, hyperFn_sw19Fix, setFn_sw19Fix]
    rw [sw19Fix, fixSet_eq O hr]
  | obj N X D =>
    simp only [sw19Step, assemble, pointFn_sw19Fix, intFn_sw19Fix, setFn_sw19Fix, objFn_sw19Fix]
    rw [sw19Fix, fixObj_eq O X D]

/-! #### The requests read by the step -/

/-- **The requests read by the step at `r`**, when the recursion answers with `F`: those of the
lists of stages F4–F7 (computed with the answers `F`); the calls of CL_Int, CL_Hyper and CL_Set
made by CL_Set with every allowed coset. -/
def sw19Reads (F : Req → Ans) : Req → Req → Prop
  | .point _ _ _, _ => False
  | .diag n A D, s => (∃ q ∈ diagPointCalls n A D, s = .point (n + n) q.1 q.2) ∨
      ∃ r ∈ diagCalls (branches O) half minOrbit n (diagFn F n) A D, s = .diag n r.1 r.2
  | .int N T D, s => s = .diag N Finset.univ (double O T D)
  | .hyper N x D, s => (∃ r ∈ hyperIntCalls (liftLabel O) N (intFn F N) x D, s = .int N r.1 r.2) ∨
      ∃ r ∈ hyperCalls (branches O) half minOrbit (ser O) N (hyperFn F N) x D,
        s = .hyper N r.1 r.2
  | .set N x D, s => (∃ T ∈ clIntCalls (liftLabel O) (ser O) x, ∃ D', s = .int N T D') ∨
      (∃ z ∈ clHyperCalls minOrbit (ser O) N (setFn F N) x D, ∃ D', s = .hyper N z D') ∨
      ∃ y ∈ clSetCalls (branches O) half minOrbit (liftRestr O) (ser O) N (setFn F N) x D,
        ∃ D', s = .set N y D'
  | .obj N X D, s => (∃ q ∈ objPointCalls X D, s = .point N q.1 q.2) ∨
      (∃ r ∈ objIntCalls (objFn F N) (intFn F N) X D, s = .int N r.1 r.2) ∨
      (∃ r ∈ objSetCalls (ser O) (objFn F N) (setFn F N) X D, s = .set N r.1 r.2) ∨
      ∃ r ∈ objObjCalls X D, s = .obj N r.1 r.2

/-- **The step reads only `sw19Reads`** (the obligation `hguard` of `fuelRec_eq_of_fix`). -/
theorem sw19Step_guard (r : Req) (_hr : reqValid r) (g : Req → Ans)
    (hg : ∀ s, sw19Reads O (sw19Fix O) r s → g s = sw19Fix O s) :
    sw19Step O g r = sw19Step O (sw19Fix O) r := by
  cases r with
  | point N v D => rfl
  | diag n A D =>
    simp only [sw19Step, assemble]
    rw [clDiag_congr (pointF := pointFn (sw19Fix O) (n + n)) (pointF' := pointFn g (n + n))
      (diagF := diagFn (sw19Fix O) n) (diagF' := diagFn g n)
      (fun q hq => by simp only [pointFn, hg _ (Or.inl ⟨q, hq, rfl⟩)])
      (fun r hr => by simp only [diagFn, hg _ (Or.inr ⟨r, hr, rfl⟩)])]
  | int N T D =>
    simp only [sw19Step, assemble]
    rw [clInt_congr (diagF := diagFn (sw19Fix O) N) (diagF' := diagFn g N) fun r hr => by
      rw [intCalls, List.mem_singleton] at hr
      subst hr
      simp only [diagFn, hg _ rfl]]
  | hyper N x D =>
    exact assemble_hyper_congr (fun r hr => hg _ (Or.inl ⟨r, hr, rfl⟩))
      (fun r hr => hg _ (Or.inr ⟨r, hr, rfl⟩))
  | set N x D =>
    simp only [sw19Step, assemble]
    rw [clSet_congr_calls (intF := intFn (sw19Fix O) N) (intF' := intFn g N)
      (hyperF := hyperFn (sw19Fix O) N) (hyperF' := hyperFn g N)
      (setF := setFn (sw19Fix O) N) (setF' := setFn g N)
      (fun T hT D' => by simp only [intFn, hg _ (Or.inl ⟨T, hT, D', rfl⟩)])
      (fun z hz D' => by simp only [hyperFn, hg _ (Or.inr (Or.inl ⟨z, hz, D', rfl⟩))])
      (fun y hy D' => by simp only [setFn, hg _ (Or.inr (Or.inr ⟨y, hy, D', rfl⟩))])]
  | obj N X D =>
    exact assemble_obj_congr (fun q hq => hg _ (Or.inl ⟨q, hq, rfl⟩))
      (fun r hr => hg _ (Or.inr (Or.inl ⟨r, hr, rfl⟩)))
      (fun r hr => hg _ (Or.inr (Or.inr (Or.inl ⟨r, hr, rfl⟩))))
      (fun r hr => hg _ (Or.inr (Or.inr (Or.inr ⟨r, hr, rfl⟩))))

/-! #### The node inequalities -/

/-- **The node inequality of CL_Diag** (`diagCalls_potential`, [SW19, p. 10] with E4), given answers
whose groups lie in the allowed groups on the valid requests of smaller measure. -/
theorem reqPot_diag_calls {n : ℕ} {diagF : DiagFn n} {A : Finset (Fin n)} {D : LCoset (n + n)}
    (hv : diagValid A D)
    (hans : ∀ A' D', diagValid A' D' → diagMeasure n A' D' < diagMeasure n A D →
      (diagF A' D').group ≤ D'.group) :
    1 + (diagPointCalls n A D).length +
        ((diagCalls (branches O) half minOrbit n diagF A D).map fun r =>
          reqPot (.diag n r.1 r.2)).sum ≤ reqPot (.diag n A D) := by
  have h₁ := diagCalls_potential (branchesSpec_branches O) halfSpec_half minOrbitSpec_minOrbit hv
    hans
  have h₂ := length_diagPointCalls_le A D
  have e : ((diagCalls (branches O) half minOrbit n diagF A D).map fun r =>
      reqPot (.diag n r.1 r.2)).sum =
      2 * ((diagCalls (branches O) half minOrbit n diagF A D).map fun r =>
        diagMeasure n r.1 r.2).sum := by
    simp only [reqPot]
    rw [List.sum_map_mul_left]
  rw [e]
  simp only [reqPot]
  omega

/-- **The node inequality of CL_Int**: one call of CL_Diag, of measure `≤ 2^{6N} (N + 1)²`. -/
theorem reqPot_int_calls {N : ℕ} (T D : LCoset N) :
    1 + reqPot (.diag N Finset.univ (double O T D)) ≤ reqPot (.int N T D) := by
  have h := intCalls_measure_le (doubleSpec_double O) T D (Finset.univ, double O T D)
    (List.mem_singleton_self _)
  dsimp only at h
  simp only [reqPot, potInt]
  omega

/-- **The node inequality of CL_Hyper** (`sum_hyperMeasure_hyperCalls_lt`, [SW19, p. 17] with E4),
given answers that are canonical labelings on the valid requests of smaller potential. -/
theorem reqPot_hyper_calls {N : ℕ} {intF : IntFn N} {hyperF : HyperFn N} {x : HyperInst N}
    {D : LCoset N} (hx : hyperValid x D)
    (hhyp : IsCL hyperEmb (fun y D' => hyperValid y D' ∧ hyperMeasure N y D' < hyperMeasure N x D)
      hyperF) :
    1 + (hyperIntCalls (liftLabel O) N intF x D).length * potInt N +
        ((hyperCalls (branches O) half minOrbit (ser O) N hyperF x D).map fun r =>
          reqPot (.hyper N r.1 r.2)).sum ≤ reqPot (.hyper N x D) := by
  have h₄ := length_hyperIntCalls_le_four (liftLabel := liftLabel O) (intF := intF) hx
  have hs := sum_hyperMeasure_hyperCalls_lt (ser := ser O) (branchesSpec_branches O) halfSpec_half
    minOrbitSpec_minOrbit hx hhyp
  have e : ((hyperCalls (branches O) half minOrbit (ser O) N hyperF x D).map fun r =>
      reqPot (.hyper N r.1 r.2)).sum = potHyperFactor N *
      ((hyperCalls (branches O) half minOrbit (ser O) N hyperF x D).map fun r =>
        hyperMeasure N r.1 r.2).sum := by
    simp only [reqPot]
    rw [List.sum_map_mul_left]
  rw [e]
  simp only [reqPot]
  generalize ((hyperCalls (branches O) half minOrbit (ser O) N hyperF x D).map fun r =>
    hyperMeasure N r.1 r.2).sum = S at hs ⊢
  generalize hyperMeasure N x D = M at hs ⊢
  generalize (hyperIntCalls (liftLabel O) N intF x D).length = c at h₄ ⊢
  have hc : c * potInt N ≤ 4 * potInt N := Nat.mul_le_mul_right _ h₄
  have hm : potHyperFactor N * (S + 1) ≤ potHyperFactor N * M := Nat.mul_le_mul_left _ hs
  have hH : potHyperFactor N = 1 + 4 * potInt N := rfl
  rw [Nat.mul_add, Nat.mul_one] at hm
  generalize potHyperFactor N * S = P at hm ⊢
  generalize potHyperFactor N * M = Q at hm ⊢
  generalize c * potInt N = R at hc ⊢
  omega

/-- **A request of CL_Hyper with at most `K` hyperedges has potential at most `potHyperMax N K`**,
for every focus and allowed coset (`hyperMeasure_le_ground`). -/
theorem reqPot_hyper_le {N : ℕ} (z : HyperInst N) (D : LCoset N) :
    reqPot (.hyper N z D) ≤ potHyperMax N z.K.length := by
  simp only [reqPot, potHyperMax]
  exact Nat.mul_le_mul_left _ (hyperMeasure_le_ground z D)

/-- **The node inequality of CL_Set** (`CLSet.sum_clSetMeasure_clSetCalls_lt`, [SW19, p. 22] with
E4 and E8): with `M = clSetMeasure`, at most `2M` calls of CL_Int, at most `M` calls of CL_Hyper of
potential at most `potHyperMax N M` each, and self-calls of total measure `< M`. The calls of
CL_Hyper and CL_Set are counted independently of their allowed cosets. -/
theorem reqPot_set_calls {N : ℕ} {setF : SetFn N} {x : SetInst N} {D : LCoset N}
    (hx : setValid x D) :
    1 + (clIntCalls (liftLabel O) (ser O) x).length * potInt N +
        ((clHyperCalls minOrbit (ser O) N setF x D).map fun z => potHyperMax N z.K.length).sum +
        ((clSetCalls (branches O) half minOrbit (liftRestr O) (ser O) N setF x D).map fun y =>
          potSetOf N (CLSet.clSetMeasure N y D)).sum ≤ reqPot (.set N x D) := by
  simp only [reqPot]
  set M := CLSet.clSetMeasure N x D with hMdef
  have hL : x.L.length + 1 ≤ M := by
    have h₁ : x.L.length + 1 ≤ (x.L.length + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
    have h₂ : (x.L.length + 1) ^ 3 ≤ M := by
      rw [hMdef, CLSet.clSetMeasure]
      exact Nat.le_mul_of_pos_left _ (by positivity)
    omega
  have hI : (clIntCalls (liftLabel O) (ser O) x).length * potInt N ≤ 2 * (M * potInt N) := by
    have h := CLSet.length_clIntCalls_le (liftLabel := liftLabel O) (serSpec_ser O) hx
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  have hH : ((clHyperCalls minOrbit (ser O) N setF x D).map fun z =>
      potHyperMax N z.K.length).sum ≤ M * potHyperMax N M := by
    obtain ⟨hlen, hsz⟩ := CLSet.clHyperCalls_sizes (minOrbit := minOrbit) (ser := ser O)
      (setF := setF) (x := x) (D := D)
    refine (CLSet.sum_map_le_mul fun z hz => potHyperMax_mono ((hsz z hz).2.trans
      (show x.L.length ≤ M by omega))).trans ?_
    exact Nat.mul_le_mul_right _ (show (clHyperCalls minOrbit (ser O) N setF x D).length ≤ M by
      omega)
  have hsig := CLSet.sum_clSetMeasure_clSetCalls_lt (setF := setF) (branchesSpec_branches O)
    halfSpec_half minOrbitSpec_minOrbit (liftRestrSpec_liftRestr O) (serSpec_ser O) hx D
  have hS : ((clSetCalls (branches O) half minOrbit (liftRestr O) (ser O) N setF x D).map fun y =>
      potSetOf N (CLSet.clSetMeasure N y D)).sum ≤
      ((clSetCalls (branches O) half minOrbit (liftRestr O) (ser O) N setF x D).map fun y =>
        CLSet.clSetMeasure N y D).sum * potSetFactor N M := by
    rw [← List.sum_map_mul_right]
    refine List.sum_le_sum fun y hy => ?_
    have hy' : CLSet.clSetMeasure N y D ≤ M := by
      have := List.le_sum_of_mem (List.mem_map_of_mem (f := fun y => CLSet.clSetMeasure N y D) hy)
      omega
    exact Nat.mul_le_mul_left _ (potSetFactor_mono hy')
  have hF : potSetFactor N M = 1 + 2 * (M * potInt N) + M * potHyperMax N M := rfl
  have hfin : (((clSetCalls (branches O) half minOrbit (liftRestr O) (ser O) N setF x D).map
      fun y => CLSet.clSetMeasure N y D).sum + 1) * potSetFactor N M ≤ M * potSetFactor N M :=
    Nat.mul_le_mul_right _ hsig
  rw [potSetOf, Nat.add_mul, Nat.one_mul] at *
  generalize ((clSetCalls (branches O) half minOrbit (liftRestr O) (ser O) N setF x D).map
    fun y => CLSet.clSetMeasure N y D).sum * potSetFactor N M = P at hS hfin
  generalize M * potSetFactor N M = Q at hfin ⊢
  generalize potSetFactor N M = F at hF hfin ⊢
  generalize M * potHyperMax N M = H at hH hF
  generalize M * potInt N = J at hI hF
  omega

/-- **The node inequality of CL_Object**: the step, its self-calls on the entries, and its calls
of CL_Point, CL_Int and CL_Set (at most one per entry, each of potential at most
`potSetOf N (potSetCm N t)`). It holds for all answers. -/
theorem reqPot_obj_calls {N : ℕ} (objF : ObjFn N) (intF : IntFn N) (setF : SetFn N)
    (X : HFObj N) (D : LCoset N) :
    1 + (objPointCalls X D).length + ((objObjCalls X D).map fun r => potObj N r.1).sum +
        (objIntCalls objF intF X D).length * potInt N +
        ((objSetCalls (ser O) objF setF X D).map fun r =>
          potSetOf N (CLSet.clSetMeasure N r.1 r.2)).sum ≤ reqPot (.obj N X D) := by
  simp only [reqPot]
  have hobj : ((objObjCalls X D).map fun r => potObj N r.1).sum = potObjList N (objEntries X) := by
    rw [objObjCalls, List.map_map, potObjList_eq_sum]
    rfl
  rw [hobj]
  cases X with
  | vertex v => simp [objPointCalls, objEntries, objIntCalls, objSetCalls, potObj, potObjList]
  | coset ρ S => simp [objPointCalls, objEntries, objIntCalls, objSetCalls, potObj, potObjList]
  | tuple l =>
    have hi : (objIntCalls objF intF (.tuple l) D).length = l.length := by
      show (CLHyper.iterCalls intF (l.map fun Y => objF Y D) D).length = l.length
      rw [CLHyper.length_iterCalls, List.length_map]
    have hp : (objPointCalls (.tuple l) D).length = 0 := rfl
    have hs : (objSetCalls (ser O) objF setF (.tuple l) D) = [] := rfl
    rw [hi, hp, hs, objEntries, potObj]
    simp
  | set l =>
    have hi : (objIntCalls objF intF (.set l) D).length = 0 := rfl
    have hp : (objPointCalls (.set l) D).length = 0 := rfl
    have hs : ((objSetCalls (ser O) objF setF (.set l) D).map fun r =>
        potSetOf N (CLSet.clSetMeasure N r.1 r.2)).sum ≤
        l.length * potSetOf N (potSetCm N l.length) := by
      refine (CLSet.sum_map_le_mul fun r hr => potSetOf_mono ?_).trans
        (Nat.mul_le_mul_right _ (length_objSetCalls_le objF setF (.set l) D))
      obtain ⟨-, -, hL⟩ := objSetCalls_sizes hr
      refine (CLSet.clSetMeasure_le r.1 r.2).trans ?_
      unfold potSetCm
      gcongr
      exact hL
    rw [hi, hp, objEntries, potObj]
    omega

/-! #### Every request read has smaller potential -/

/-- **Every request read by the step at a valid request is valid and has smaller potential** (the
obligation `hreads` of `fuelRec_eq_of_fix`), from the node inequalities. -/
theorem sw19Reads_lt (r s : Req) (hr : reqValid r) (hs : sw19Reads O (sw19Fix O) r s) :
    reqValid s ∧ reqPot s < reqPot r := by
  cases r with
  | point N v D => exact absurd hs id
  | diag n A D =>
    have hans : ∀ A' D', diagValid A' D' → diagMeasure n A' D' < diagMeasure n A D →
        (fixDiag O n A' D').group ≤ D'.group := fun A' D' hv' _ =>
      (isCL_fixDiag O n).group_le hv'
    have hsum := reqPot_diag_calls O hr hans
    simp only [sw19Reads, diagFn_sw19Fix] at hs
    rcases hs with ⟨q, hq, rfl⟩ | ⟨r', hr', rfl⟩
    · refine ⟨trivial, ?_⟩
      have := List.length_pos_of_mem hq
      simp only [reqPot] at hsum ⊢
      omega
    · refine ⟨(diagCalls_valid_lt (branchesSpec_branches O) halfSpec_half minOrbitSpec_minOrbit
        hr hans r' hr').1, ?_⟩
      have := List.le_sum_of_mem (List.mem_map_of_mem
        (f := fun r => reqPot (.diag n r.1 r.2)) hr')
      omega
  | int N T D =>
    simp only [sw19Reads] at hs
    subst hs
    exact ⟨diagValid_double O T D, by have := reqPot_int_calls O T D; omega⟩
  | hyper N x D =>
    have hhyp : IsCL hyperEmb (fun y D' => hyperValid y D' ∧ hyperMeasure N y D' <
        hyperMeasure N x D) (fixHyper O N) := (isCL_fixHyper O N).mono fun _ _ h => h.1
    have hsum := reqPot_hyper_calls O (intF := fixInt O N) hr hhyp
    simp only [sw19Reads, intFn_sw19Fix, hyperFn_sw19Fix] at hs
    rcases hs with ⟨r', hr', rfl⟩ | ⟨r', hr', rfl⟩
    · refine ⟨trivial, ?_⟩
      have h₁ := List.length_pos_of_mem hr'
      have h₂ : potInt N ≤ (hyperIntCalls (liftLabel O) N (fixInt O N) x D).length * potInt N :=
        Nat.le_mul_of_pos_left _ h₁
      simp only [reqPot] at hsum ⊢
      omega
    · refine ⟨(hyperCalls_lt (ser := ser O) (branchesSpec_branches O) halfSpec_half
        minOrbitSpec_minOrbit hr hhyp r' hr').1, ?_⟩
      have := List.le_sum_of_mem (List.mem_map_of_mem
        (f := fun r => reqPot (.hyper N r.1 r.2)) hr')
      omega
  | set N x D =>
    have hsum := reqPot_set_calls O (setF := fixSet O N) (x := x) (D := D) hr
    simp only [sw19Reads, setFn_sw19Fix] at hs
    rcases hs with ⟨T, hT, D', rfl⟩ | ⟨z, hz, D', rfl⟩ | ⟨y, hy, D', rfl⟩
    · refine ⟨trivial, ?_⟩
      have h₁ := List.length_pos_of_mem hT
      have h₂ : potInt N ≤ (clIntCalls (liftLabel O) (ser O) x).length * potInt N :=
        Nat.le_mul_of_pos_left _ h₁
      simp only [reqPot] at hsum ⊢
      omega
    · refine ⟨CLSet.clHyperCalls_valid hz D', ?_⟩
      have h₁ := reqPot_hyper_le z D'
      have h₂ := List.le_sum_of_mem (List.mem_map_of_mem
        (f := fun z : HyperInst N => potHyperMax N z.K.length) hz)
      omega
    · refine ⟨(clSetCalls_lt (branchesSpec_branches O) halfSpec_half minOrbitSpec_minOrbit
        (liftRestrSpec_liftRestr O) (serSpec_ser O) hr hy D').1, ?_⟩
      have h₁ := List.le_sum_of_mem (List.mem_map_of_mem
        (f := fun y => potSetOf N (CLSet.clSetMeasure N y D)) hy)
      have h₂ : reqPot (.set N y D') = potSetOf N (CLSet.clSetMeasure N y D) := rfl
      omega
  | obj N X D =>
    have hsum := reqPot_obj_calls O (fixObj O N) (fixInt O N) (fixSet O N) X D
    simp only [sw19Reads, objFn_sw19Fix, intFn_sw19Fix, setFn_sw19Fix] at hs
    rcases hs with ⟨q, hq, rfl⟩ | ⟨r', hr', rfl⟩ | ⟨r', hr', rfl⟩ | ⟨r', hr', rfl⟩
    · refine ⟨trivial, ?_⟩
      have := List.length_pos_of_mem hq
      simp only [reqPot] at hsum ⊢
      omega
    · refine ⟨trivial, ?_⟩
      have h₁ := List.length_pos_of_mem hr'
      have h₂ : potInt N ≤ (objIntCalls (fixObj O N) (fixInt O N) X D).length * potInt N :=
        Nat.le_mul_of_pos_left _ h₁
      simp only [reqPot] at hsum ⊢
      omega
    · refine ⟨objSetCalls_valid (serSpec_ser O) hr' r'.2, ?_⟩
      have := List.le_sum_of_mem (List.mem_map_of_mem
        (f := fun r : SetInst N × LCoset N => potSetOf N (CLSet.clSetMeasure N r.1 r.2)) hr')
      simp only [reqPot] at hsum ⊢
      omega
    · refine ⟨trivial, ?_⟩
      have := List.le_sum_of_mem (List.mem_map_of_mem
        (f := fun r : HFObj N × LCoset N => potObj N r.1) hr')
      simp only [reqPot] at hsum ⊢
      omega

/-! #### Fuel suffices -/

/-- **Fuel suffices**: with fuel above the potential, the fuel recursion of the step computes the
tied procedures at every valid request. -/
theorem fuelRec_sw19Step (k : ℕ) (r : Req) (hr : reqValid r) (hk : reqPot r < k) :
    GMachine.fuelRec sw19Ans₀ (sw19Step O) k r = sw19Fix O r :=
  fuelRec_eq_of_fix sw19Ans₀ (sw19Step O) (sw19Fix O) reqValid reqPot (sw19Reads O (sw19Fix O))
    (sw19Step_fix O) (sw19Step_guard O) (sw19Reads_lt O) k r hr hk

/-- **The computable canonical labeling is the tied CL_Object.** -/
theorem sw19Run_eq {N : ℕ} (X : HFObj N) (D : LCoset N) : sw19Run O X D = fixObj O N X D := by
  rw [sw19Run, fuelRec_sw19Step O (sw19Fuel N X) (.obj N X D) trivial (Nat.lt_succ_self _)]
  simp [sw19Fix]

/-- **[SW19, Theorem 17]**: the computable `sw19Run O` is a canonical labeling of all objects,
for every membership oracle `O`. -/
theorem isCL_sw19Run (N : ℕ) : IsCL (N := N) objEmb objValid fun X D => sw19Run O X D :=
  (isCL_fixObj O N).congr fun X D _ => by rw [sw19Run_eq]

/-! #### Generators of the output -/

/-- **Every answer of the fuel recursion has at most `max |D.2| B` generators**, `D` the allowed
coset of the request and `B = reqGensBound r` (pruned cosets, or inherited from the procedures
called). -/
theorem fuelRec_sw19Step_gens_le (k : ℕ) (r : Req) :
    ((GMachine.fuelRec sw19Ans₀ (sw19Step O) k r).get r.deg).2.length ≤
      max (reqDGens r) (reqGensBound r) := by
  induction k generalizing r with
  | zero =>
    refine (Ans.length_get_snd_le _ _).trans ?_
    exact Nat.zero_le _
  | succ k ih =>
    have hNN : ∀ N : ℕ, N * N ≤ (N + N) * (N + N) := fun N =>
      Nat.mul_le_mul (Nat.le_add_right N N) (Nat.le_add_right N N)
    rw [GMachine.fuelRec_succ]
    cases r with
    | point N v D =>
      simp only [sw19Step, assemble, Req.deg, Ans.get_mk, reqDGens, reqGensBound]
      exact (length_clPoint_gens_le O v D).trans (le_max_right _ _)
    | diag n A D =>
      simp only [sw19Step, assemble, Req.deg, Ans.get_mk, reqDGens, reqGensBound]
      exact length_clDiag_snd_le (length_merge_snd_le O) (fun v D' => ih (.point (n + n) v D'))
        (fun A' D' => ih (.diag n A' D')) A D
    | int N T D =>
      simp only [sw19Step, assemble, Req.deg, Ans.get_mk, reqDGens, reqGensBound]
      rw [length_clInt_gens]
      refine ((ih (.diag N Finset.univ (double O T D))).trans ?_).trans (le_max_right _ _)
      exact max_le (length_double_snd_le O T D) le_rfl
    | hyper N x D =>
      simp only [sw19Step, assemble, Req.deg, Ans.get_mk, reqDGens, reqGensBound]
      exact length_clHyper_snd_le (fun l => (length_merge_snd_le O l).trans (hNN N))
        (fun T D' => ih (.int N T D')) (fun y D' => ih (.hyper N y D')) x D
    | set N x D =>
      simp only [sw19Step, assemble, Req.deg, Ans.get_mk, reqDGens, reqGensBound]
      exact length_clSet_snd_le (fun l => (length_merge_snd_le O l).trans (hNN N))
        (fun T D' => ih (.int N T D')) (fun y D' => ih (.hyper N y D'))
        (fun y D' => ih (.set N y D')) x D
    | obj N X D =>
      simp only [sw19Step, assemble, Req.deg, Ans.get_mk, reqDGens, reqGensBound]
      exact length_clObj_snd_le
        (fun v D' => (ih (.point N v D')).trans (max_le_max le_rfl (hNN N)))
        (fun T D' => ih (.int N T D')) (fun y D' => ih (.set N y D')) X D

/-- **The output of `sw19Run` has at most `max |D.2| (2N)²` generators.** -/
theorem length_sw19Run_snd_le {N : ℕ} (X : HFObj N) (D : LCoset N) :
    (sw19Run O X D).2.length ≤ max D.2.length ((N + N) * (N + N)) :=
  fuelRec_sw19Step_gens_le O (sw19Fuel N X) (.obj N X D)

end Fix

end ShortestVectorLIP.Algorithm.SW19
