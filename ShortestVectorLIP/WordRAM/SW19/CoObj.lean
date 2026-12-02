import ShortestVectorLIP.WordRAM.SW19.CoApi
import ShortestVectorLIP.Algorithm.SW19.SizesCalls

/-!
# [SW19, Theorem 17] on the word RAM: CL_Object as a coroutine (M9, W6)

One step of CL_Object (`clObj`, `Algorithm/SW19/CLObj.lean`), as the coroutine of procedure `5` of
the one coroutine of [SW19] (`WordRAM/SW19/CoApi.lean`). It proves no numbered statement of [SW19]
or of the paper.

## The coroutine (`objCo O`)

States (`ObjSt`):

* `final N`: waiting for the answer of CL_Point (a vertex) or of CL_Int (a labeling coset), returned
  as it is, read over `Fin N`;
* `ent N X D i accRev`: the entries of the tuple or set `X` are canonized in order, each with the
  allowed labelings `D`; waiting for the answer to entry `i`, with the answers to the entries before
  it, most recent first;
* `iterInt N rest`: the iterated instance `CL_Int(Δ₁ρ₁, …, Δ_tρ_t; Δρ)` of a tuple; waiting for the
  answer to the current instance, `rest` the instances after it;
* `iterSet N rest`: the iterated instance of CL_Set on the classes of a set; the same.

`objStart O` issues the request of CL_Point, of CL_Int or of the first entry; `objResume O`
continues. After the last entry, the instances of CL_Set are computed from the entries and their
answers (`objSetInstsL`, equal to `objSetInsts` of the step, `objSetInstsL_map`).

## Main results

* `objCo_computes`: `ProcComputes O 5 (objCo O) objBound`: the coroutine returns
  `sw19Step O f (.obj N X D)` within `2 |entries| + 1` requests, for every answering `f`;
  `objProc O : ProcCo O 5`.
* `calls_objCo`: **its requests are exactly the Level-F request lists** `objPointCalls`,
  `objObjCalls`, `objIntCalls`, `objSetCalls` (computed with the answers `f`), in this order, i.e.
  the requests `sw19Calls O f (.obj N X D)` of stage F8 (`calls_objCo_eq_sw19Calls`).
* `mem_suspensions_objCo`: the suspended states of a call (for the cost bounds of stage W7).
-/

namespace ShortestVectorLIP.WordRAM.SW19W

open Algorithm Algorithm.SW19 Algorithm.SW19.CLObj

/-! ### The instances of CL_Set from the answers of the entries -/

section SetInsts

/-- The ordered partition of a mapped list is the mapped ordered partition. -/
theorem objOrdClasses_map {α β : Type} (key : β → List ℕ) (h : α → β) (l : List α) :
    ordClasses key (l.map h) = (ordClasses (key ∘ h) l).map (List.map h) := by
  unfold ordClasses keyList
  rw [List.map_map, List.map_map]
  refine List.map_congr_left fun k _ => ?_
  rw [List.filter_map]
  rfl

/-- Zipping a list with its image. -/
theorem objZip_map_self {α β : Type} (g : α → β) :
    ∀ l : List α, l.zip (l.map g) = l.map fun a => (a, g a)
  | [] => rfl
  | a :: l => by rw [List.map_cons, List.zip_cons_cons, objZip_map_self g l, List.map_cons]

/-- **The instances of CL_Set of the set case**, from the entries `l` and their answers `Λs`: the
ordered partition of the pairs (entry, answer) by the key `cform ser`, each class giving the initial
instance of CL_Set of its answers (`objClassInst`). -/
def objSetInstsL (ser : ∀ {N : ℕ}, HFObj N → List ℕ) {N : ℕ} (l : List (HFObj N))
    (Λs : List (LCoset N)) : List (SetInst N) :=
  (ordClasses (fun p : HFObj N × LCoset N => cform ser p.1 p.2) (l.zip Λs)).map
    fun c => objClassInst ser (c.map Prod.snd)

/-- **`objSetInstsL` computes `objSetInsts`** when the answers are those of the entries. -/
theorem objSetInstsL_map (ser : ∀ {N : ℕ}, HFObj N → List ℕ) {N : ℕ} (objF : ObjFn N)
    (l : List (HFObj N)) (D : LCoset N) :
    objSetInstsL ser l (l.map fun Y => objF Y D) = objSetInsts ser objF l D := by
  rw [objSetInstsL, objZip_map_self, objOrdClasses_map, List.map_map, objSetInsts]
  refine List.map_congr_left fun c _ => ?_
  rw [Function.comp_apply, List.map_map]
  rfl

/-- At most one instance per entry. -/
theorem length_objSetInstsL_le (ser : ∀ {N : ℕ}, HFObj N → List ℕ) {N : ℕ}
    (l : List (HFObj N)) (Λs : List (LCoset N)) : (objSetInstsL ser l Λs).length ≤ l.length := by
  rw [objSetInstsL, List.length_map]
  exact (length_ordClasses_le _ _).trans (by rw [List.length_zip]; omega)

end SetInsts

/-- More fuel does not change the suspensions of a finished run. -/
theorem objSuspensions_mono {σ Q A : Type} {resume : σ → A → GYield σ Q A} {f : Q → A} {k : ℕ}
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

/-! ### The coroutine -/

/-- **The states of CL_Object** (first-order data). -/
inductive ObjSt where
  /-- Waiting for the answer to return, over `Fin N`. -/
  | final (N : ℕ)
  /-- Waiting for the answer to entry `i` of `X` (with `D`), the earlier answers most recent
  first. -/
  | ent (N : ℕ) (X : HFObj N) (D : LCoset N) (i : ℕ) (accRev : List (LCoset N))
  /-- The iterated instance of CL_Int: the instances after the current one. -/
  | iterInt (N : ℕ) (rest : List (LCoset N))
  /-- The iterated instance of CL_Set: the instances after the current one. -/
  | iterSet (N : ℕ) (rest : List (SetInst N))

/-- The iterated instance of CL_Int on `Ts`, from the allowed coset `D`: the request of the first
instance, or `D` itself when there is none. -/
def objIntIter (N : ℕ) : List (LCoset N) → LCoset N → GYield ObjSt Req Ans
  | [], D => .done ⟨N, D⟩
  | T :: rest, D => .call (.int N T D) (.iterInt N rest)

/-- The iterated instance of CL_Set on `xs`, from the allowed coset `D`. -/
def objSetIter (N : ℕ) : List (SetInst N) → LCoset N → GYield ObjSt Req Ans
  | [], D => .done ⟨N, D⟩
  | x :: rest, D => .call (.set N x D) (.iterSet N rest)

variable (O : MembershipOracle)

/-- **After the entries** of `X` (answers `Λs`, in order): the iterated instance of CL_Int on the
answers (a tuple) or of CL_Set on the classes (a set). -/
def objAfter (N : ℕ) (X : HFObj N) (D : LCoset N) (Λs : List (LCoset N)) :
    GYield ObjSt Req Ans :=
  match X with
  | .tuple _ => objIntIter N Λs D
  | .set l => objSetIter N (objSetInstsL (ser O) l Λs) D
  | _ => .done ⟨N, D⟩

/-- The start of the entries of `X`: the request of the first entry, or what follows the entries
when there is none. -/
def objEntStart (N : ℕ) (X : HFObj N) (D : LCoset N) : GYield ObjSt Req Ans :=
  if h : 0 < (objEntries X).length then .call (.obj N (objEntries X)[0] D) (.ent N X D 0 [])
  else objAfter O N X D []

/-- **The first transition of CL_Object** on `(X, Δρ)`. -/
def objStart : Req → GYield ObjSt Req Ans
  | .obj N X D =>
    match X with
    | .vertex v => .call (.point N v D) (.final N)
    | .coset ρ S => .call (.int N (ρ, S) D) (.final N)
    | .tuple l => objEntStart O N (.tuple l) D
    | .set l => objEntStart O N (.set l) D
  | _ => .done sw19Ans₀

/-- **Resuming CL_Object** with the answer `a` to its last request. -/
def objResume : ObjSt → Ans → GYield ObjSt Req Ans
  | .final N, a => .done ⟨N, a.get N⟩
  | .ent N X D i acc, a =>
    if h : i + 1 < (objEntries X).length then
      .call (.obj N (objEntries X)[i + 1] D) (.ent N X D (i + 1) (a.get N :: acc))
    else objAfter O N X D (a.get N :: acc).reverse
  | .iterInt N rest, a => objIntIter N rest (a.get N)
  | .iterSet N rest, a => objSetIter N rest (a.get N)

/-- **CL_Object as a coroutine.** -/
def objCo : GStepCo Req Req Ans where
  σ := ObjSt
  start := objStart O
  resume := objResume O

/-- The bound on the requests of one call: the entries and the iterated instance, or one. -/
def objBound : Req → ℕ
  | .obj _ X _ => 2 * (objEntries X).length + 1
  | _ => 0

variable {O}

/-! ### Runs -/

section Runs

variable (f : Req → Ans) (N : ℕ)

/-- The run of the iterated instance of CL_Int. -/
theorem run_objIntIter : ∀ (Ts : List (LCoset N)) (D : LCoset N),
    GYield.run (objResume O) f Ts.length (objIntIter N Ts D) =
      some ⟨N, iterCL (intFn f N) Ts D⟩
  | [], D => by rw [objIntIter, GYield.run_done, iterCL_nil]
  | T :: rest, D => by
    rw [objIntIter, List.length_cons, GYield.run_succ_call, iterCL_cons]
    exact run_objIntIter rest _

/-- The requests of the iterated instance of CL_Int. -/
theorem calls_objIntIter : ∀ (Ts : List (LCoset N)) (D : LCoset N),
    GYield.calls (objResume O) f Ts.length (objIntIter N Ts D) =
      (CLHyper.iterCalls (intFn f N) Ts D).map fun r => Req.int N r.1 r.2
  | [], D => by rw [objIntIter, GYield.calls_done, CLHyper.iterCalls_nil, List.map_nil]
  | T :: rest, D => by
    rw [objIntIter, List.length_cons, GYield.calls_succ_call, CLHyper.iterCalls_cons,
      List.map_cons]
    exact congrArg _ (calls_objIntIter rest _)

/-- The suspended states of the iterated instance of CL_Int: `iterInt N (Ts.drop (j + 1))`. -/
theorem mem_suspensions_objIntIter : ∀ (Ts : List (LCoset N)) (D : LCoset N) (p : Req × ObjSt),
    p ∈ GYield.suspensions (objResume O) f Ts.length (objIntIter N Ts D) →
      ∃ j < Ts.length, p.2 = .iterInt N (Ts.drop (j + 1))
  | [], D, p, hp => by
    rw [objIntIter, GYield.suspensions_done] at hp
    exact absurd hp List.not_mem_nil
  | T :: rest, D, p, hp => by
    rw [objIntIter, List.length_cons, GYield.suspensions_succ_call, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact ⟨0, by simp, rfl⟩
    · obtain ⟨j, hj, e⟩ := mem_suspensions_objIntIter rest _ p hp
      exact ⟨j + 1, by simp; omega, by rw [e, List.drop_succ_cons]⟩

/-- The run of the iterated instance of CL_Set. -/
theorem run_objSetIter : ∀ (xs : List (SetInst N)) (D : LCoset N),
    GYield.run (objResume O) f xs.length (objSetIter N xs D) =
      some ⟨N, iterCL (setFn f N) xs D⟩
  | [], D => by rw [objSetIter, GYield.run_done, iterCL_nil]
  | x :: rest, D => by
    rw [objSetIter, List.length_cons, GYield.run_succ_call, iterCL_cons]
    exact run_objSetIter rest _

/-- The requests of the iterated instance of CL_Set. -/
theorem calls_objSetIter : ∀ (xs : List (SetInst N)) (D : LCoset N),
    GYield.calls (objResume O) f xs.length (objSetIter N xs D) =
      (CLHyper.iterCalls (setFn f N) xs D).map fun r => Req.set N r.1 r.2
  | [], D => by rw [objSetIter, GYield.calls_done, CLHyper.iterCalls_nil, List.map_nil]
  | x :: rest, D => by
    rw [objSetIter, List.length_cons, GYield.calls_succ_call, CLHyper.iterCalls_cons,
      List.map_cons]
    exact congrArg _ (calls_objSetIter rest _)

/-- The suspended states of the iterated instance of CL_Set: `iterSet N (xs.drop (j + 1))`. -/
theorem mem_suspensions_objSetIter : ∀ (xs : List (SetInst N)) (D : LCoset N) (p : Req × ObjSt),
    p ∈ GYield.suspensions (objResume O) f xs.length (objSetIter N xs D) →
      ∃ j < xs.length, p.2 = .iterSet N (xs.drop (j + 1))
  | [], D, p, hp => by
    rw [objSetIter, GYield.suspensions_done] at hp
    exact absurd hp List.not_mem_nil
  | x :: rest, D, p, hp => by
    rw [objSetIter, List.length_cons, GYield.suspensions_succ_call, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact ⟨0, by simp, rfl⟩
    · obtain ⟨j, hj, e⟩ := mem_suspensions_objSetIter rest _ p hp
      exact ⟨j + 1, by simp; omega, by rw [e, List.drop_succ_cons]⟩

/-- The answers of the entries are read at the degree `N`: the state after entry `i` holds the
answers to the first `i + 1` entries. -/
theorem objAcc_succ (X : HFObj N) (D : LCoset N) {i : ℕ} (hi : i < (objEntries X).length) :
    (f (.obj N (objEntries X)[i] D)).get N ::
        (((objEntries X).take i).map fun Y => objFn f N Y D).reverse =
      (((objEntries X).take (i + 1)).map fun Y => objFn f N Y D).reverse := by
  rw [List.take_succ_eq_append_getElem hi, List.map_append, List.reverse_append, List.map_singleton,
    List.reverse_singleton, List.singleton_append]
  rfl

/-- **The run of the entries** from the request of entry `i`: with the remaining fuel `m`, it is
the run of what follows the entries. -/
theorem run_objEnt (X : HFObj N) (D : LCoset N) (m : ℕ) :
    ∀ (k i : ℕ) (hi : i < (objEntries X).length), (objEntries X).length - i = k →
      GYield.run (objResume O) f (k + m)
          (.call (.obj N (objEntries X)[i] D)
            (.ent N X D i (((objEntries X).take i).map fun Y => objFn f N Y D).reverse)) =
        GYield.run (objResume O) f m
          (objAfter O N X D ((objEntries X).map fun Y => objFn f N Y D))
  | 0, i, hi, hk => by omega
  | k + 1, i, hi, hk => by
    rw [show k + 1 + m = (k + m) + 1 by omega, GYield.run_succ_call, objResume]
    rw [objAcc_succ f N X D hi]
    by_cases h : i + 1 < (objEntries X).length
    · rw [dite_eq_left h]
      exact run_objEnt X D m k (i + 1) h (by omega)
    · rw [dite_eq_right h, List.reverse_reverse,
        List.take_of_length_le (show (objEntries X).length ≤ i + 1 by omega)]
      have hk0 : k = 0 := by omega
      rw [hk0, Nat.zero_add]

/-- **The requests of the entries** from the request of entry `i`. -/
theorem calls_objEnt (X : HFObj N) (D : LCoset N) (m : ℕ) :
    ∀ (k i : ℕ) (hi : i < (objEntries X).length), (objEntries X).length - i = k →
      GYield.calls (objResume O) f (k + m)
          (.call (.obj N (objEntries X)[i] D)
            (.ent N X D i (((objEntries X).take i).map fun Y => objFn f N Y D).reverse)) =
        ((objEntries X).drop i).map (fun Y => Req.obj N Y D) ++
          GYield.calls (objResume O) f m
            (objAfter O N X D ((objEntries X).map fun Y => objFn f N Y D))
  | 0, i, hi, hk => by omega
  | k + 1, i, hi, hk => by
    rw [show k + 1 + m = (k + m) + 1 by omega, GYield.calls_succ_call, objResume,
      List.drop_eq_getElem_cons hi, List.map_cons, List.cons_append]
    congr 1
    rw [objAcc_succ f N X D hi]
    by_cases h : i + 1 < (objEntries X).length
    · rw [dite_eq_left h]
      exact calls_objEnt X D m k (i + 1) h (by omega)
    · rw [dite_eq_right h, List.reverse_reverse,
        List.take_of_length_le (show (objEntries X).length ≤ i + 1 by omega),
        List.drop_eq_nil_of_le (show (objEntries X).length ≤ i + 1 by omega), List.map_nil,
        List.nil_append]
      have hk0 : k = 0 := by omega
      rw [hk0, Nat.zero_add]

/-- **The suspended states of the entries** from the request of entry `i`: states `ent` of the
entries `j ≥ i`, then those of what follows the entries. -/
theorem mem_suspensions_objEnt (X : HFObj N) (D : LCoset N) (m : ℕ) :
    ∀ (k i : ℕ) (hi : i < (objEntries X).length), (objEntries X).length - i = k →
      ∀ p, p ∈ GYield.suspensions (objResume O) f (k + m)
          (.call (.obj N (objEntries X)[i] D)
            (.ent N X D i (((objEntries X).take i).map fun Y => objFn f N Y D).reverse)) →
        (∃ j < (objEntries X).length,
          p.2 = .ent N X D j (((objEntries X).take j).map fun Y => objFn f N Y D).reverse) ∨
          p ∈ GYield.suspensions (objResume O) f m
            (objAfter O N X D ((objEntries X).map fun Y => objFn f N Y D))
  | 0, i, hi, hk, _, _ => by omega
  | k + 1, i, hi, hk, p, hp => by
    rw [show k + 1 + m = (k + m) + 1 by omega, GYield.suspensions_succ_call, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact Or.inl ⟨i, hi, rfl⟩
    · rw [objResume] at hp
      rw [objAcc_succ f N X D hi] at hp
      by_cases h : i + 1 < (objEntries X).length
      · rw [dite_eq_left h] at hp
        exact mem_suspensions_objEnt X D m k (i + 1) h (by omega) p hp
      · rw [dite_eq_right h, List.reverse_reverse,
          List.take_of_length_le (show (objEntries X).length ≤ i + 1 by omega)] at hp
        have hk0 : k = 0 := by omega
        rw [hk0, Nat.zero_add] at hp
        exact Or.inr hp

end Runs

/-! ### Correctness, requests and suspensions -/

section Main

/-- The step of [SW19] on a request of CL_Object. -/
theorem sw19Step_obj (f : Req → Ans) (N : ℕ) (X : HFObj N) (D : LCoset N) :
    sw19Step O f (.obj N X D) =
      ⟨N, clObj (ser O) N (pointFn f N) (intFn f N) (setFn f N) (objFn f N) X D⟩ :=
  rfl

/-- The start on a tuple or a set: the request of the first entry (with no answers so far), or
what follows the entries. -/
theorem objEntStart_eq (N : ℕ) (X : HFObj N) (D : LCoset N) (f : Req → Ans) :
    objEntStart O N X D =
      if h : 0 < (objEntries X).length then
        .call (.obj N (objEntries X)[0] D)
          (.ent N X D 0 (((objEntries X).take 0).map fun Y => objFn f N Y D).reverse)
      else objAfter O N X D ((objEntries X).map fun Y => objFn f N Y D) := by
  unfold objEntStart
  by_cases h : 0 < (objEntries X).length
  · rw [dite_eq_left h, dite_eq_left h]
    rfl
  · rw [dite_eq_right h, dite_eq_right h,
      List.eq_nil_of_length_eq_zero (by omega : (objEntries X).length = 0), List.map_nil]

/-- The run of the entries and what follows them, from the start on a tuple or a set, with the
fuel `|entries| + m`. -/
theorem run_objEntStart (f : Req → Ans) (N : ℕ) (X : HFObj N) (D : LCoset N) (m : ℕ) :
    GYield.run (objResume O) f ((objEntries X).length + m) (objEntStart O N X D) =
      GYield.run (objResume O) f m
        (objAfter O N X D ((objEntries X).map fun Y => objFn f N Y D)) := by
  rw [objEntStart_eq N X D f]
  by_cases h : 0 < (objEntries X).length
  · rw [dite_eq_left h]
    exact run_objEnt f N X D m (objEntries X).length 0 h (by omega)
  · rw [dite_eq_right h, List.eq_nil_of_length_eq_zero (by omega : (objEntries X).length = 0)]
    simp

/-- The requests of the entries and of what follows them, from the start on a tuple or a set. -/
theorem calls_objEntStart (f : Req → Ans) (N : ℕ) (X : HFObj N) (D : LCoset N) (m : ℕ) :
    GYield.calls (objResume O) f ((objEntries X).length + m) (objEntStart O N X D) =
      (objEntries X).map (fun Y => Req.obj N Y D) ++
        GYield.calls (objResume O) f m
          (objAfter O N X D ((objEntries X).map fun Y => objFn f N Y D)) := by
  rw [objEntStart_eq N X D f]
  by_cases h : 0 < (objEntries X).length
  · rw [dite_eq_left h]
    have := calls_objEnt (O := O) f N X D m (objEntries X).length 0 h (by omega)
    rwa [List.drop_zero] at this
  · rw [dite_eq_right h]
    have e : objEntries X = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp only [e, List.length_nil, Nat.zero_add, List.map_nil, List.nil_append]

/-- The suspended states of the entries and of what follows them. -/
theorem mem_suspensions_objEntStart (f : Req → Ans) (N : ℕ) (X : HFObj N) (D : LCoset N)
    (m : ℕ) (p : Req × ObjSt)
    (hp : p ∈ GYield.suspensions (objResume O) f ((objEntries X).length + m)
      (objEntStart O N X D)) :
    (∃ j < (objEntries X).length,
      p.2 = .ent N X D j (((objEntries X).take j).map fun Y => objFn f N Y D).reverse) ∨
      p ∈ GYield.suspensions (objResume O) f m
        (objAfter O N X D ((objEntries X).map fun Y => objFn f N Y D)) := by
  rw [objEntStart_eq N X D f] at hp
  by_cases h : 0 < (objEntries X).length
  · rw [dite_eq_left h] at hp
    exact mem_suspensions_objEnt f N X D m (objEntries X).length 0 h (by omega) p hp
  · rw [dite_eq_right h] at hp
    have e : (objEntries X).length = 0 := by omega
    rw [e, Nat.zero_add] at hp
    exact Or.inr hp

/-- **CL_Object computes the step on its requests.** -/
theorem objCo_computes : ProcComputes O 5 (objCo O) objBound := by
  intro f r hr
  cases r with
  | obj N X D =>
    show GYield.run (objResume O) f (objBound (.obj N X D)) (objStart O (.obj N X D)) = _
    rw [sw19Step_obj]
    cases X with
    | vertex v => rfl
    | coset ρ S => rfl
    | tuple l =>
      have hb : objBound (.obj N (.tuple l) D) =
          (objEntries (.tuple l)).length + (l.length + 1) := by
        show 2 * l.length + 1 = l.length + (l.length + 1)
        omega
      show GYield.run (objResume O) f _ (objEntStart O N (.tuple l) D) = _
      rw [hb, run_objEntStart, clObj_tuple]
      show GYield.run (objResume O) f _ (objIntIter N (l.map fun Y => objFn f N Y D) D) = _
      exact GYield.run_of_le (run_objIntIter f N _ D) (by rw [List.length_map]; omega)
    | set l =>
      have hb : objBound (.obj N (.set l) D) = (objEntries (.set l)).length + (l.length + 1) := by
        show 2 * l.length + 1 = l.length + (l.length + 1)
        omega
      show GYield.run (objResume O) f _ (objEntStart O N (.set l) D) = _
      rw [hb, run_objEntStart, clObj_set]
      show GYield.run (objResume O) f _
        (objSetIter N (objSetInstsL (ser O) l (l.map fun Y => objFn f N Y D)) D) = _
      rw [objSetInstsL_map]
      refine GYield.run_of_le (run_objSetIter f N _ D) ?_
      have := length_objSetInstsL_le (ser O) l (l.map fun Y => objFn f N Y D)
      rw [objSetInstsL_map] at this
      omega
  | point N v D => simp [Req.rank] at hr
  | diag n A D => simp [Req.rank] at hr
  | int N T D => simp [Req.rank] at hr
  | hyper N x D => simp [Req.rank] at hr
  | set N x D => simp [Req.rank] at hr

/-- **CL_Object as procedure `5`.** -/
def objProc (O : MembershipOracle) : ProcCo O 5 :=
  ⟨objCo O, objBound, objCo_computes⟩

/-- **The requests of CL_Object are the Level-F request lists**: the call of CL_Point
(`objPointCalls`), the entries (`objObjCalls`), the calls of CL_Int (`objIntCalls`) and of CL_Set
(`objSetCalls`), computed with the answers `f`, in this order. -/
theorem calls_objCo (f : Req → Ans) (N : ℕ) (X : HFObj N) (D : LCoset N) :
    GYield.calls (objCo O).resume f (objBound (.obj N X D)) ((objCo O).start (.obj N X D)) =
      (objPointCalls X D).map (fun q => Req.point N q.1 q.2) ++
        ((objObjCalls X D).map (fun r => Req.obj N r.1 r.2) ++
        ((objIntCalls (objFn f N) (intFn f N) X D).map (fun r => Req.int N r.1 r.2) ++
        (objSetCalls (ser O) (objFn f N) (setFn f N) X D).map fun r => Req.set N r.1 r.2)) := by
  show GYield.calls (objResume O) f (objBound (.obj N X D)) (objStart O (.obj N X D)) = _
  cases X with
  | vertex v => rfl
  | coset ρ S => rfl
  | tuple l =>
    have hb : objBound (.obj N (.tuple l) D) = (objEntries (.tuple l)).length + (l.length + 1) := by
      show 2 * l.length + 1 = l.length + (l.length + 1)
      omega
    show GYield.calls (objResume O) f _ (objEntStart O N (.tuple l) D) = _
    rw [hb, calls_objEntStart]
    show (objEntries (.tuple l)).map (fun Y => Req.obj N Y D) ++
        GYield.calls (objResume O) f (l.length + 1)
          (objIntIter N (l.map fun Y => objFn f N Y D) D) = _
    have hrun := run_objIntIter (O := O) f N (l.map fun Y => objFn f N Y D) D
    rw [List.length_map] at hrun
    rw [GYield.calls_mono hrun 1]
    have hc := calls_objIntIter (O := O) f N (l.map fun Y => objFn f N Y D) D
    rw [List.length_map] at hc
    rw [hc]
    simp only [objPointCalls, objObjCalls, objIntCalls, objSetCalls, objEntries, List.map_nil,
      List.nil_append, List.append_nil, List.map_map]
    rfl
  | set l =>
    have hb : objBound (.obj N (.set l) D) = (objEntries (.set l)).length + (l.length + 1) := by
      show 2 * l.length + 1 = l.length + (l.length + 1)
      omega
    show GYield.calls (objResume O) f _ (objEntStart O N (.set l) D) = _
    rw [hb, calls_objEntStart]
    show (objEntries (.set l)).map (fun Y => Req.obj N Y D) ++
        GYield.calls (objResume O) f (l.length + 1)
          (objSetIter N (objSetInstsL (ser O) l (l.map fun Y => objFn f N Y D)) D) = _
    rw [objSetInstsL_map]
    have hlen := length_objSetInstsL_le (ser O) l (l.map fun Y => objFn f N Y D)
    rw [objSetInstsL_map] at hlen
    have hrun := run_objSetIter (O := O) f N (objSetInsts (ser O) (objFn f N) l D) D
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (show (objSetInsts (ser O) (objFn f N) l D).length ≤
      l.length + 1 by omega)
    rw [hm, GYield.calls_mono hrun m, calls_objSetIter]
    simp only [objPointCalls, objObjCalls, objIntCalls, objSetCalls, objEntries, List.map_nil,
      List.nil_append, List.map_map]
    rfl

/-- **The requests of CL_Object are those of stage F8** (`sw19Calls`). -/
theorem calls_objCo_eq_sw19Calls (f : Req → Ans) (N : ℕ) (X : HFObj N) (D : LCoset N) :
    GYield.calls (objCo O).resume f (objBound (.obj N X D)) ((objCo O).start (.obj N X D)) =
      sw19Calls O f (.obj N X D) :=
  calls_objCo f N X D

/-- **The suspended states of CL_Object** at `(X, Δρ)`, with the answers `f`: `final N`; a state
`ent` waiting for entry `j` with the answers to the entries before it; a state of the iterated
instance of CL_Int on the answers of the entries (a tuple), or of CL_Set on the classes (a set),
with the instances after the current one. -/
theorem mem_suspensions_objCo (f : Req → Ans) (N : ℕ) (X : HFObj N) (D : LCoset N)
    (p : Req × ObjSt)
    (hp : p ∈ GYield.suspensions (objCo O).resume f (objBound (.obj N X D))
      ((objCo O).start (.obj N X D))) :
    p.2 = .final N ∨
      (∃ j < (objEntries X).length,
        p.2 = .ent N X D j (((objEntries X).take j).map fun Y => objFn f N Y D).reverse) ∨
      (∃ j < (objEntries X).length,
        p.2 = .iterInt N (((objEntries X).map fun Y => objFn f N Y D).drop (j + 1))) ∨
      (∃ j < (objEntries X).length,
        p.2 = .iterSet N ((objSetInstsL (ser O) (objEntries X)
          ((objEntries X).map fun Y => objFn f N Y D)).drop (j + 1))) := by
  change p ∈ GYield.suspensions (objResume O) f (objBound (.obj N X D))
    (objStart O (.obj N X D)) at hp
  cases X with
  | vertex v =>
    rw [objStart] at hp
    simp only [objBound, objEntries, List.length_nil, Nat.mul_zero, Nat.zero_add,
      GYield.suspensions_succ_call, objResume, GYield.suspensions_done, List.mem_singleton] at hp
    exact Or.inl (by rw [hp])
  | coset ρ S =>
    rw [objStart] at hp
    simp only [objBound, objEntries, List.length_nil, Nat.mul_zero, Nat.zero_add,
      GYield.suspensions_succ_call, objResume, GYield.suspensions_done, List.mem_singleton] at hp
    exact Or.inl (by rw [hp])
  | tuple l =>
    have hb : objBound (.obj N (.tuple l) D) = (objEntries (.tuple l)).length + (l.length + 1) := by
      show 2 * l.length + 1 = l.length + (l.length + 1)
      omega
    change p ∈ GYield.suspensions (objResume O) f _ (objEntStart O N (.tuple l) D) at hp
    rw [hb] at hp
    rcases mem_suspensions_objEntStart f N (.tuple l) D _ p hp with h | hp
    · exact Or.inr (Or.inl h)
    · change p ∈ GYield.suspensions (objResume O) f (l.length + 1)
        (objIntIter N (l.map fun Y => objFn f N Y D) D) at hp
      have hrun := run_objIntIter (O := O) f N (l.map fun Y => objFn f N Y D) D
      rw [List.length_map] at hrun
      rw [objSuspensions_mono hrun 1] at hp
      have := mem_suspensions_objIntIter (O := O) f N (l.map fun Y => objFn f N Y D) D p
        (by rwa [List.length_map])
      obtain ⟨j, hj, e⟩ := this
      exact Or.inr (Or.inr (Or.inl ⟨j, (by simpa using hj : j < l.length), e⟩))
  | set l =>
    have hb : objBound (.obj N (.set l) D) = (objEntries (.set l)).length + (l.length + 1) := by
      show 2 * l.length + 1 = l.length + (l.length + 1)
      omega
    change p ∈ GYield.suspensions (objResume O) f _ (objEntStart O N (.set l) D) at hp
    rw [hb] at hp
    rcases mem_suspensions_objEntStart f N (.set l) D _ p hp with h | hp
    · exact Or.inr (Or.inl h)
    · change p ∈ GYield.suspensions (objResume O) f (l.length + 1)
        (objSetIter N (objSetInstsL (ser O) l (l.map fun Y => objFn f N Y D)) D) at hp
      have hlen := length_objSetInstsL_le (ser O) l (l.map fun Y => objFn f N Y D)
      have hrun := run_objSetIter (O := O) f N
        (objSetInstsL (ser O) l (l.map fun Y => objFn f N Y D)) D
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (show
        (objSetInstsL (ser O) l (l.map fun Y => objFn f N Y D)).length ≤ l.length + 1 by omega)
      rw [hm, objSuspensions_mono hrun m] at hp
      obtain ⟨j, hj, e⟩ := mem_suspensions_objSetIter (O := O) f N _ D p hp
      exact Or.inr (Or.inr (Or.inr ⟨j, by show j < l.length; omega, e⟩))

end Main

end ShortestVectorLIP.WordRAM.SW19W
