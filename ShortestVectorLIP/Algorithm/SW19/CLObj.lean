import ShortestVectorLIP.Algorithm.SW19.CLSet
import ShortestVectorLIP.Algorithm.SW19.CLHyperCost
import ShortestVectorLIP.Algorithm.SW19.KeysSer

/-!
# [SW19, Theorem 17]: CL_Object, the step function and its specification (M9, F7)

The canonical labeling of hereditarily finite objects of [SW19] (arXiv:1806.07466v2, Problem 16 and
Theorem 17, p. 23), one recursion level, as a computable function of the procedures it calls
(plan, D2):

`clObj ser N : PointFn N → IntFn N → SetFn N → ObjFn N → ObjFn N`.

It is parametric in the serialization `ser` (stage F2), and its correctness is proved from
`SerSpec ser` alone. The allowed labelings `D = Δρ` are the same in every call of CL_Object made by
a step ("in each recursive call to CL_Object the coset `Δρ` remains unchanged").

## The algorithm (Lean conventions of `Algorithm/SW19/Basic.lean`)

* a vertex `v`: `CL_Point(v, Δρ)`;
* a labeling coset `Θτ`: `CL_Int(Θτ, Δρ)`;
* a tuple `(X₁, …, X_t)`: `Δᵢρᵢ = CL_Object(Xᵢ, Δρ)` for every entry, then the iterated instance
  `CL_Int(Δ₁ρ₁, …, Δ_tρ_t; Δρ)`;
* a set `{X₁, …, X_t}`: `Δᵢρᵢ = CL_Object(Xᵢ, Δρ)` for every entry, then the ordered partition of
  the entries by their canonical forms `Xᵢ^{ρᵢ}` (`objKey`, compared in Mathlib's order on
  `List ℕ`), the classes in increasing order of the key. Each class becomes the initial instance of
  CL_Set ([SW19, p. 19]: `L = {(Δᵢρᵢ, Δᵢρᵢ)}`, `A = V`, `C = ∅`), its cosets taken once per set of
  labelings (`objDedup`, keyed by `ser`), and the iterated instance
  `CL_Set(X^Set_1, …, X^Set_s; Δρ)` is returned (`objSetInsts`).

## The measure

`objMeasure N X D = objDepth X`, the depth of the tree `X` (`0` for atoms). It is invariant under
relabeling, including re-encodings of a set by lists with other orders or repetitions
(`objDepth_eq_of_isoBy`), and the entries of a tuple or a set have smaller depth. A tree size is not
invariant under such re-encodings, so it cannot be the measure of `ObjStepSpec`; the number of
steps is bounded in `Algorithm/SW19/Oracle.lean` instead.

## Main results

* `objStepSpec_clObj`: **Theorem 17**, `ObjStepSpec (clObj ser) objMeasure`, from `SerSpec ser`.
  The two cases beyond the atoms are `CLObj.isCL_objTuple` (iterated instances, [SW19, Sec. 4])
  and `CLObj.isCL_objSet` (Lemma 9 relative to `Δρ`, plan §6 E5, and the parameters `A = V`,
  `C = ∅` of the initial instance of CL_Set, E6).
* The requests of a step (for stages F8, W6): `objPointCalls`, `objObjCalls` (the entries, with
  `Δρ`), `objIntCalls`, `objSetCalls` (the iterated instances, in order; each request after the
  first is relative to the previous answer). `clObj_congr`: the step reads its arguments only at
  these requests (the obligation `hguard` of `fuelRec_eq_of_fix`); `objIntCalls_congr`,
  `objSetCalls_congr`: with the same answers there, the requests are the same;
  `assemble_obj_congr`: the same for the one step function `assemble`.
* `objObjCalls_lt` (every self-call has smaller depth and the same `Δρ`: the obligation `hreads`
  for the self-calls), `objSetCalls_valid`, `objSetCalls_sizes`, and the call counts
  `length_objPointCalls_le`, `length_objObjCalls`, `length_objIntCalls_le`,
  `length_objSetCalls_le`.
* `length_clObj_snd_le`: the generators of the output are bounded as those of the procedures
  called (for the output-size bound of the oracle).

## Notes on [SW19]

* Order of the requests: in the tuple and set cases, CL_Object on the entries first, in the order of
  the list, then the iterated instance. The entries are canonized independently of each other.
* Entries encoding equal objects have equal canonical labeling cosets ((CL1) at `φ = 1`), and in one
  class of the ordered partition distinct objects have distinct cosets (Lemma 9 at `σ = 1`), so
  removing duplicate cosets of a class gives the set `X^Set_i` of [SW19]; it also makes the instance
  satisfy Condition (AC) (`CLSet.setValid_init`).
* (CL1) of the set case uses that the class keys are isomorphism invariant
  (`IsCL.cform_eq_of_isoBy`); (CL2) is Lemma 9 relative to `Δρ`: an automorphism of the tuple of
  classes maps every entry to an entry of its class with related canonical labeling coset, hence
  (equal canonical forms, `IsCL.isoBy_of_isoBy_coset`) to an entry related by the automorphism.
* No gap beyond plan §6 was found.
-/

namespace ShortestVectorLIP.Algorithm.SW19

open Equiv

namespace CLObj

/-! ### Helpers -/

section Helpers

variable {N : ℕ}

/-- `Forall₂` along an implication that may use membership. -/
theorem forall₂_imp_of_mem {α β : Type*} {R S : α → β → Prop} {l : List α} {l' : List β}
    (h : List.Forall₂ R l l') : (∀ a ∈ l, ∀ b ∈ l', R a b → S a b) → List.Forall₂ S l l' := by
  induction h with
  | nil => exact fun _ => List.Forall₂.nil
  | cons hab _ ih =>
    intro hRS
    exact List.Forall₂.cons (hRS _ List.mem_cons_self _ List.mem_cons_self hab)
      (ih fun a ha b hb => hRS a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))

/-- A vertex relabels to a vertex. -/
theorem eq_vertex_of_isoBy {φ : Perm (Fin N)} {v : Fin N} {Y : HFObj N}
    (h : HFObj.IsoBy φ (.vertex v) Y) : Y = .vertex (φ v) := by
  cases h
  rfl

/-- A labeling coset relabels to a labeling coset. -/
theorem exists_eq_coset_of_isoBy {φ ρ : Perm (Fin N)} {S : List (Perm (Fin N))} {Y : HFObj N}
    (h : HFObj.IsoBy φ (.coset ρ S) Y) : ∃ ρ' S', Y = .coset ρ' S' := by
  cases h
  exact ⟨_, _, rfl⟩

/-- A tuple relabels to a tuple. -/
theorem exists_eq_tuple_of_isoBy {φ : Perm (Fin N)} {l : List (HFObj N)} {Y : HFObj N}
    (h : HFObj.IsoBy φ (.tuple l) Y) : ∃ l', Y = .tuple l' := by
  cases h
  exact ⟨_, rfl⟩

/-- A set relabels to a set. -/
theorem exists_eq_set_of_isoBy {φ : Perm (Fin N)} {l : List (HFObj N)} {Y : HFObj N}
    (h : HFObj.IsoBy φ (.set l) Y) : ∃ l', Y = .set l' := by
  cases h
  exact ⟨_, rfl⟩

/-- An object and a labeling coset have the same canonical form as themselves. -/
theorem sameForm_self (X : HFObj N) (Λ : LCoset N) : SameForm X Λ X Λ :=
  ⟨Λ.1, LCoset.rep_mem Λ, Λ.1, LCoset.rep_mem Λ, by
    rw [inv_mul_cancel]
    exact HFObj.isoBy_one X⟩

/-- **Generators of iterated instances**: if every output of `f` has at most `max |D.2| B`
generators, where `D` is the input coset, so has every output of `iterCL f`. -/
theorem length_iterCL_snd_le {I : Type*} {f : I → LCoset N → LCoset N} {B : ℕ}
    (hf : ∀ x D, (f x D).2.length ≤ max D.2.length B) :
    ∀ (xs : List I) (D : LCoset N), (iterCL f xs D).2.length ≤ max D.2.length B
  | [], _ => le_max_left _ _
  | x :: xs, D =>
    (length_iterCL_snd_le hf xs (f x D)).trans (max_le (hf x D) (le_max_right _ _))

end Helpers

/-! ### The depth of an object -/

section Depth

variable {N : ℕ}

mutual

/-- **The depth of an encoded object**: `0` for an atom, one more than the largest depth of an
entry for a tuple or a set. -/
def objDepth : HFObj N → ℕ
  | .vertex _ => 0
  | .coset _ _ => 0
  | .tuple l => objListDepth l + 1
  | .set l => objListDepth l + 1

/-- The largest depth of an entry of a list, `0` for the empty list (mutual with `objDepth`). -/
def objListDepth : List (HFObj N) → ℕ
  | [] => 0
  | X :: l => max (objDepth X) (objListDepth l)

end

/-- The largest depth in a list is at most `k` iff every entry has depth at most `k`. -/
theorem objListDepth_le_iff {l : List (HFObj N)} {k : ℕ} :
    objListDepth l ≤ k ↔ ∀ X ∈ l, objDepth X ≤ k := by
  induction l with
  | nil => simp [objListDepth]
  | cons X l ih => rw [objListDepth, max_le_iff, ih, List.forall_mem_cons]

/-- An entry has depth at most the largest depth in its list. -/
theorem objDepth_le_objListDepth {l : List (HFObj N)} {X : HFObj N} (h : X ∈ l) :
    objDepth X ≤ objListDepth l :=
  objListDepth_le_iff.1 le_rfl X h

/-- The entries of a list of depth `< m` (a tuple or set of depth `≤ m`) have depth `< m`. -/
theorem objDepth_lt_of_mem {l : List (HFObj N)} {X : HFObj N} {m : ℕ} (hX : X ∈ l)
    (h : objListDepth l + 1 ≤ m) : objDepth X < m :=
  lt_of_le_of_lt (objDepth_le_objListDepth hX) (by omega)

/-- A vertex has depth `0`. -/
@[simp]
theorem objDepth_vertex (v : Fin N) : objDepth (.vertex v) = 0 := by
  rw [objDepth]

/-- A labeling coset has depth `0`. -/
@[simp]
theorem objDepth_coset (ρ : Perm (Fin N)) (S : List (Perm (Fin N))) :
    objDepth (.coset ρ S) = 0 := by
  rw [objDepth]

/-- A tuple has depth one more than the largest depth of an entry. -/
theorem objDepth_tuple (l : List (HFObj N)) : objDepth (.tuple l) = objListDepth l + 1 := by
  rw [objDepth]

/-- A set has depth one more than the largest depth of an entry. -/
theorem objDepth_set (l : List (HFObj N)) : objDepth (.set l) = objListDepth l + 1 := by
  rw [objDepth]

/-- Lists whose entries correspond under `φ` have the same largest depth, if corresponding entries
have the same depth. -/
theorem objListDepth_eq_of_corr {φ : Perm (Fin N)} {l l' : List (HFObj N)}
    (h₁ : ∀ X ∈ l, ∃ Y ∈ l', HFObj.IsoBy φ X Y) (h₂ : ∀ Y ∈ l', ∃ X ∈ l, HFObj.IsoBy φ X Y)
    (ih : ∀ X ∈ l, ∀ Y, HFObj.IsoBy φ X Y → objDepth X = objDepth Y) :
    objListDepth l = objListDepth l' := by
  refine le_antisymm (objListDepth_le_iff.2 fun X hX => ?_)
    (objListDepth_le_iff.2 fun Y hY => ?_)
  · obtain ⟨Y, hY, hXY⟩ := h₁ X hX
    rw [ih X hX Y hXY]
    exact objDepth_le_objListDepth hY
  · obtain ⟨X, hX, hXY⟩ := h₂ Y hY
    rw [← ih X hX Y hXY]
    exact objDepth_le_objListDepth hX

/-- **The depth is invariant under relabeling** (and under re-encoding a set by another list). -/
theorem objDepth_eq_of_isoBy {φ : Perm (Fin N)} {X Y : HFObj N} (h : HFObj.IsoBy φ X Y) :
    objDepth X = objDepth Y := by
  induction X using CanonTransporter.hfObj_induction generalizing Y with
  | vertex v => rw [eq_vertex_of_isoBy h, objDepth_vertex, objDepth_vertex]
  | coset ρ S =>
    obtain ⟨ρ', S', rfl⟩ := exists_eq_coset_of_isoBy h
    rw [objDepth_coset, objDepth_coset]
  | tuple l ih =>
    obtain ⟨l', rfl⟩ := exists_eq_tuple_of_isoBy h
    have hF := CanonTransporter.isoBy_tuple_iff.1 h
    rw [objDepth_tuple, objDepth_tuple,
      objListDepth_eq_of_corr (forall₂_exists_left hF) (forall₂_exists_right hF) ih]
  | set l ih =>
    obtain ⟨l', rfl⟩ := exists_eq_set_of_isoBy h
    obtain ⟨h₁, h₂⟩ := CanonTransporter.isoBy_set_iff.1 h
    rw [objDepth_set, objDepth_set, objListDepth_eq_of_corr h₁ h₂ ih]

end Depth

/-! ### The entries of an object -/

section Entries

variable {N : ℕ}

/-- The entries of a tuple or a set (none for an atom). -/
def objEntries : HFObj N → List (HFObj N)
  | .vertex _ => []
  | .coset _ _ => []
  | .tuple l => l
  | .set l => l

/-- The entries have smaller depth. -/
theorem objDepth_lt_of_mem_objEntries {X Y : HFObj N} (h : Y ∈ objEntries X) :
    objDepth Y < objDepth X := by
  cases X with
  | vertex v => exact absurd h List.not_mem_nil
  | coset ρ S => exact absurd h List.not_mem_nil
  | tuple l =>
    rw [objDepth_tuple]
    exact objDepth_lt_of_mem h le_rfl
  | set l =>
    rw [objDepth_set]
    exact objDepth_lt_of_mem h le_rfl

end Entries

end CLObj

open CLObj

/-! ### The measure -/

/-- **The measure of CL_Object**: the depth of the object. -/
def objMeasure (N : ℕ) (X : HFObj N) (_D : LCoset N) : ℕ :=
  objDepth X

/-- The measure of CL_Object is isomorphism invariant. -/
theorem measureInv_objMeasure (N : ℕ) : MeasureInv objEmb objValid (objMeasure N) :=
  fun _ _ _ _ _ _ _ h => objDepth_eq_of_isoBy (isoBy_pair_iff.1 h).1

/-! ### The step function -/

section Step

variable {N : ℕ}

/-- The cosets of a class, one per set of labelings, sorted by the key `ser (Δᵢρᵢ)`. -/
def objDedup (ser : ∀ {N : ℕ}, HFObj N → List ℕ) (Λs : List (LCoset N)) : List (LCoset N) :=
  Keys.sortDedupBy (fun c : LCoset N => ser c.obj) Λs

/-- **The initial instance of CL_Set** for a class of cosets ([SW19, p. 19]): `L = {(Λ, Λ)}` over
the cosets `Λ` of the class without repetitions, `A = V`, `C = ∅`. -/
def objClassInst (ser : ∀ {N : ℕ}, HFObj N → List ℕ) (Λs : List (LCoset N)) : SetInst N :=
  ⟨(objDedup ser Λs).map fun c => (c, c), Finset.univ, ∅⟩

/-- The key of the ordered partition of a set: the canonical form `X^ρ` of an entry under its
canonical labeling `CL_Object(X, Δρ)`. -/
def objKey (ser : ∀ {N : ℕ}, HFObj N → List ℕ) (objF : ObjFn N) (D : LCoset N) (X : HFObj N) :
    List ℕ :=
  cform ser X (objF X D)

/-- **The instances of CL_Set of the set case**: one per class of the ordered partition of the
entries by `objKey`, in increasing order of the key. -/
def objSetInsts (ser : ∀ {N : ℕ}, HFObj N → List ℕ) (objF : ObjFn N) (l : List (HFObj N))
    (D : LCoset N) : List (SetInst N) :=
  (ordClasses (objKey ser objF D) l).map fun c => objClassInst ser (c.map fun X => objF X D)

/-- **CL_Object** ([SW19, Theorem 17]), one recursion level: CL_Point is `pointF`, CL_Int is
`intF`, CL_Set is `setF`, and the recursive calls on the entries go to `objF`. Computable for
computable arguments. -/
def clObj (ser : ∀ {N : ℕ}, HFObj N → List ℕ) (N : ℕ) (pointF : PointFn N) (intF : IntFn N)
    (setF : SetFn N) (objF : ObjFn N) : ObjFn N := fun X D =>
  match X with
  | .vertex v => pointF v D
  | .coset ρ S => intF (ρ, S) D
  | .tuple l => iterCL intF (l.map fun Y => objF Y D) D
  | .set l => iterCL setF (objSetInsts ser objF l D) D

variable {ser : ∀ {N : ℕ}, HFObj N → List ℕ} {pointF : PointFn N} {intF : IntFn N}
  {setF : SetFn N} {objF : ObjFn N} {D : LCoset N}

/-- CL_Object on a vertex is CL_Point. -/
@[simp]
theorem clObj_vertex (v : Fin N) : clObj ser N pointF intF setF objF (.vertex v) D = pointF v D :=
  rfl

/-- CL_Object on a labeling coset is CL_Int. -/
@[simp]
theorem clObj_coset (ρ : Perm (Fin N)) (S : List (Perm (Fin N))) :
    clObj ser N pointF intF setF objF (.coset ρ S) D = intF (ρ, S) D :=
  rfl

/-- CL_Object on a tuple: the iterated instance of CL_Int on the canonical labelings of the
entries. -/
theorem clObj_tuple (l : List (HFObj N)) :
    clObj ser N pointF intF setF objF (.tuple l) D = iterCL intF (l.map fun Y => objF Y D) D :=
  rfl

/-- CL_Object on a set: the iterated instance of CL_Set on the classes of the entries. -/
theorem clObj_set (l : List (HFObj N)) :
    clObj ser N pointF intF setF objF (.set l) D = iterCL setF (objSetInsts ser objF l D) D :=
  rfl

end Step

/-! ### The instances of CL_Set -/

namespace CLObj

section ClassInst

variable {N : ℕ} {ser : ∀ {N : ℕ}, HFObj N → List ℕ}

/-- Removing duplicate cosets does not change the encoded set of cosets. -/
theorem isoBy_set_objDedup (hser : SerSpec ser) (Λs : List (LCoset N)) :
    HFObj.IsoBy 1 (.set ((objDedup ser Λs).map LCoset.obj)) (.set (Λs.map LCoset.obj)) := by
  rw [isoBy_set_map_iff]
  refine ⟨fun c hc => ⟨c, Keys.mem_of_mem_sortDedupBy hc, HFObj.isoBy_one _⟩, fun c hc => ?_⟩
  obtain ⟨d, hd, e⟩ := Keys.exists_mem_sortDedupBy (fun c : LCoset N => ser c.obj) hc
  exact ⟨d, hd, (hser N _ _).1 e⟩

/-- The cosets kept have pairwise distinct sets of labelings. -/
theorem pairwise_carrier_ne_objDedup (hser : SerSpec ser) (Λs : List (LCoset N)) :
    (objDedup ser Λs).Pairwise fun c d => c.carrier ≠ d.carrier :=
  (Keys.pairwise_ne_sortDedupBy (fun c : LCoset N => ser c.obj) Λs).imp fun hne e =>
    hne ((hser N _ _).2 (LCoset.isoBy_obj_iff.2 fun ℓ => by rw [mul_one, e]))

/-- Removing duplicate cosets does not lengthen the list. -/
theorem length_objDedup_le (Λs : List (LCoset N)) : (objDedup ser Λs).length ≤ Λs.length :=
  Keys.length_sortDedupBy_le _ Λs

/-- **The initial instance of CL_Set is valid** (Conditions (C), (AC) and `Θᵢ ≤ Stab(V, ∅)`). -/
theorem objClassInst_valid (hser : SerSpec ser) (Λs : List (LCoset N)) (D : LCoset N) :
    setValid (objClassInst ser Λs) D :=
  CLSet.setValid_init (List.pairwise_map.2 (pairwise_carrier_ne_objDedup hser Λs))

/-- **The initial instance of CL_Set relabels as the set of its cosets**: the parameters `A = V`
and `C = ∅` are fixed by every relabeling, and the pairs `(Λ, Λ)` relabel as the cosets `Λ`. -/
theorem isoBy_setEmb_objClassInst_iff (hser : SerSpec ser) {Λs Λs' : List (LCoset N)}
    {φ : Perm (Fin N)} :
    HFObj.IsoBy φ (setEmb (objClassInst ser Λs)) (setEmb (objClassInst ser Λs')) ↔
      HFObj.IsoBy φ (.set (Λs.map LCoset.obj)) (.set (Λs'.map LCoset.obj)) := by
  have hd := isoBy_set_objDedup hser Λs
  have hd' := isoBy_set_objDedup hser Λs'
  have hA : HFObj.IsoBy φ (vsetObj (Finset.univ : Finset (Fin N))) (vsetObj Finset.univ) :=
    isoBy_vsetObj_iff.2 (CLSet.map_perm_univ φ)
  have hC : HFObj.IsoBy φ (vsetObj (∅ : Finset (Fin N))) (vsetObj ∅) :=
    isoBy_vsetObj_iff.2 (Finset.map_empty _)
  show HFObj.IsoBy φ (.tuple [.set (((objDedup ser Λs).map fun c => (c, c)).map setPair),
      vsetObj Finset.univ, vsetObj ∅])
      (.tuple [.set (((objDedup ser Λs').map fun c => (c, c)).map setPair),
        vsetObj Finset.univ, vsetObj ∅]) ↔ _
  rw [isoBy_tuple_cons_iff, isoBy_tuple_cons_iff, isoBy_tuple_cons_iff,
    CLSet.isoBy_set_diag_iff]
  constructor
  · rintro ⟨h, -, -, -⟩
    exact isoBy_of_eq ((hd.symm.trans h).trans hd') (by group)
  · intro h
    exact ⟨isoBy_of_eq ((hd.trans h).trans hd'.symm) (by group), hA, hC, isoBy_tuple_nil φ⟩

/-- The sizes of an initial instance: `A = V`, `C = ∅`, and at most as many pairs as cosets. -/
theorem objClassInst_sizes (Λs : List (LCoset N)) :
    (objClassInst ser Λs).A = Finset.univ ∧ (objClassInst ser Λs).C = ∅ ∧
      (objClassInst ser Λs).L.length ≤ Λs.length := by
  refine ⟨rfl, rfl, ?_⟩
  show ((objDedup ser Λs).map fun c => (c, c)).length ≤ Λs.length
  rw [List.length_map]
  exact length_objDedup_le Λs

end ClassInst

/-! ### Correctness of the tuple and set cases -/

section Correctness

variable {N : ℕ} {ser : ∀ {N : ℕ}, HFObj N → List ℕ}

/-- **The tuple case** (iterated instances, [SW19, Sec. 4]): if `objF` canonizes the entries,
`CL_Int(CL_Object(X₁, Δρ), …, CL_Object(X_t, Δρ); Δρ)` canonizes `((X₁, …, X_t), Δρ)`. -/
theorem isCL_objTuple {intF : IntFn N} (hi : IsCL intEmb intValid intF)
    {Dom : HFObj N → LCoset N → Prop} {objF : ObjFn N} (ho : IsCL objEmb Dom objF) :
    IsCL (fun l : List (HFObj N) => HFObj.tuple l) (fun l D => ∀ X ∈ l, Dom X D)
      (fun l D => iterCL intF (l.map fun X => objF X D) D) := by
  refine (isCL_iterCL hi fun _ _ _ _ _ => trivial).transfer
    (fun (l : List (HFObj N)) (D : LCoset N) => l.map fun X => objF X D)
    (fun _ _ _ _ _ => trivial) ?_ ?_
  · intro φ l l' D D' hl hl' h
    obtain ⟨hll', hD⟩ := isoBy_pair_iff.1 h
    refine isoBy_pair_iff.2 ⟨?_, hD⟩
    rw [CanonTransporter.isoBy_tuple_iff] at hll' ⊢
    rw [List.map_map, List.map_map, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    exact forall₂_imp_of_mem hll' fun X hX Y hY hXY =>
      ho.isoBy_coset_of_isoBy (hl X hX) (hl' Y hY) hXY hD
  · intro l D hl σ hσ
    rw [mem_aut_pair_iff] at hσ ⊢
    refine ⟨?_, hσ.2⟩
    have h₁ := CanonTransporter.isoBy_tuple_iff.1 hσ.1
    rw [List.forall₂_same] at h₁
    rw [CanonTransporter.isoBy_tuple_iff, List.forall₂_same]
    intro X hX
    have h₂ : HFObj.IsoBy σ (objF X D).obj (objF X D).obj :=
      h₁ _ (List.mem_map_of_mem (f := intEmb) (List.mem_map_of_mem (f := fun X => objF X D) hX))
    exact ho.isoBy_of_isoBy_coset (hl X hX) (sameForm_self _ _) h₂

/-- **The set case** ([SW19, Theorem 17] with Lemma 9 relative to `Δρ`): if `objF` canonizes the
entries and `setF` canonizes the valid instances of CL_Set, the iterated instance of CL_Set on the
classes of the entries canonizes `({X₁, …, X_t}, Δρ)`. -/
theorem isCL_objSet (hser : SerSpec ser) {setF : SetFn N} (hs : IsCL setEmb setValid setF)
    {Dom : HFObj N → LCoset N → Prop} {objF : ObjFn N} (ho : IsCL objEmb Dom objF) :
    IsCL (fun l : List (HFObj N) => HFObj.set l) (fun l D => ∀ X ∈ l, Dom X D)
      (fun l D => iterCL setF (objSetInsts ser objF l D) D) := by
  refine (isCL_iterCL hs fun _ _ _ h hle => setValid_of_le h hle).transfer
    (fun (l : List (HFObj N)) (D : LCoset N) => objSetInsts ser objF l D) ?_ ?_ ?_
  · intro l D _ x hx
    obtain ⟨c, -, rfl⟩ := List.mem_map.1 hx
    exact objClassInst_valid hser _ D
  · intro φ l l' D D' hl hl' h
    obtain ⟨hll', hD⟩ := isoBy_pair_iff.1 h
    refine isoBy_pair_iff.2 ⟨?_, hD⟩
    obtain ⟨h₁, h₂⟩ := CanonTransporter.isoBy_set_iff.1 hll'
    have hcl := isoBy_ordClasses (e := objEmb) (e' := objEmb) (key := objKey ser objF D)
      (key' := objKey ser objF D') h₁ h₂ fun X hX Y hY hXY =>
        ho.cform_eq_of_isoBy hser (hl X hX) (hl' Y hY) (isoBy_pair_iff.2 ⟨hXY, hD⟩)
    rw [CanonTransporter.isoBy_tuple_iff, List.forall₂_map_left_iff,
      List.forall₂_map_right_iff] at hcl
    rw [CanonTransporter.isoBy_tuple_iff, objSetInsts, objSetInsts, List.map_map, List.map_map,
      List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    refine forall₂_imp_of_mem hcl fun c hc c' hc' hcc' => ?_
    show HFObj.IsoBy φ (setEmb (objClassInst ser (c.map fun X => objF X D)))
      (setEmb (objClassInst ser (c'.map fun X => objF X D')))
    rw [isoBy_setEmb_objClassInst_iff hser, List.map_map, List.map_map]
    exact CLHyper.isoBy_set_map_of_imp (fun X hX Y hY hXY =>
      ho.isoBy_coset_of_isoBy (hl X (mem_of_mem_ordClasses hc hX))
        (hl' Y (mem_of_mem_ordClasses hc' hY)) hXY hD) hcc'
  · intro l D hl σ hσ
    rw [mem_aut_pair_iff] at hσ ⊢
    obtain ⟨hσ₁, hσD⟩ := hσ
    refine ⟨?_, hσD⟩
    have hcls : ∀ c ∈ ordClasses (objKey ser objF D) l,
        HFObj.IsoBy σ (.set ((c.map fun X => objF X D).map LCoset.obj))
          (.set ((c.map fun X => objF X D).map LCoset.obj)) := by
      intro c hc
      have h₁ := CanonTransporter.isoBy_tuple_iff.1 hσ₁
      rw [List.forall₂_same] at h₁
      have hmem : setEmb (objClassInst ser (c.map fun X => objF X D)) ∈
          (objSetInsts ser objF l D).map setEmb :=
        List.mem_map_of_mem (f := setEmb)
          (List.mem_map_of_mem (f := fun c => objClassInst ser (c.map fun X => objF X D)) hc)
      exact (isoBy_setEmb_objClassInst_iff hser).1 (h₁ _ hmem)
    have hsame : ∀ c ∈ ordClasses (objKey ser objF D) l, ∀ X ∈ c, ∀ Y ∈ c,
        SameForm (objEmb X) (objF X D) (objEmb Y) (objF Y D) := fun c hc X hX Y hY =>
      (ho.sameForm_iff_cform_eq hser (hl X (mem_of_mem_ordClasses hc hX))
        (hl Y (mem_of_mem_ordClasses hc hY))).2 (key_eq_of_mem_ordClasses hc hX hY)
    rw [CanonTransporter.isoBy_set_iff]
    refine ⟨fun X hX => ?_, fun Y hY => ?_⟩
    · obtain ⟨c, hc, hXc⟩ := exists_mem_ordClasses (key := objKey ser objF D) hX
      have h := hcls c hc
      rw [List.map_map] at h
      obtain ⟨Y, hYc, hXY⟩ := (isoBy_set_map_iff.1 h).1 X hXc
      exact ⟨Y, mem_of_mem_ordClasses hc hYc,
        ho.isoBy_of_isoBy_coset (hl X hX) (hsame c hc X hXc Y hYc) hXY⟩
    · obtain ⟨c, hc, hYc⟩ := exists_mem_ordClasses (key := objKey ser objF D) hY
      have h := hcls c hc
      rw [List.map_map] at h
      obtain ⟨X, hXc, hXY⟩ := (isoBy_set_map_iff.1 h).2 Y hYc
      have hXl := mem_of_mem_ordClasses hc hXc
      exact ⟨X, hXl, ho.isoBy_of_isoBy_coset (hl X hXl) (hsame c hc X hXc Y hYc) hXY⟩

end Correctness

end CLObj

/-! ### Theorem 17 -/

section Spec

variable {ser : ∀ {N : ℕ}, HFObj N → List ℕ}

/-- **[SW19, Theorem 17] (CL_Object), one level**: from CL_Point, CL_Int, CL_Set and a canonical
labeling of the objects of depth `< m`, `clObj` canonizes the objects of depth `≤ m`; the measure
`objMeasure` (the depth) is isomorphism invariant. Only `SerSpec ser` is used. -/
theorem objStepSpec_clObj (hser : SerSpec ser) : ObjStepSpec (clObj ser) objMeasure := by
  refine ⟨measureInv_objMeasure, fun N pointF intF setF objF m hp hi hs ho => ?_⟩
  have hT := CLObj.isCL_objTuple hi ho
  have hS := CLObj.isCL_objSet hser hs ho
  have hdomT : ∀ {l : List (HFObj N)} {D : LCoset N}, objMeasure N (.tuple l) D ≤ m →
      ∀ X ∈ l, objValid X D ∧ objMeasure N X D < m := fun h X hX => by
    rw [objMeasure, objDepth_tuple] at h
    exact ⟨trivial, objDepth_lt_of_mem hX h⟩
  have hdomS : ∀ {l : List (HFObj N)} {D : LCoset N}, objMeasure N (.set l) D ≤ m →
      ∀ X ∈ l, objValid X D ∧ objMeasure N X D < m := fun h X hX => by
    rw [objMeasure, objDepth_set] at h
    exact ⟨trivial, objDepth_lt_of_mem hX h⟩
  refine ⟨fun φ X Y D D' hX hY h ℓ => ?_, fun X D hX => ?_⟩
  · have hXY := (isoBy_pair_iff.1 h).1
    cases X with
    | vertex v =>
      obtain rfl := eq_vertex_of_isoBy hXY
      exact hp.iso_invariant φ v (φ v) D D' trivial trivial h ℓ
    | coset ρ S =>
      obtain ⟨ρ', S', rfl⟩ := exists_eq_coset_of_isoBy hXY
      exact hi.iso_invariant φ (ρ, S) (ρ', S') D D' trivial trivial h ℓ
    | tuple l =>
      obtain ⟨l', rfl⟩ := exists_eq_tuple_of_isoBy hXY
      exact hT.iso_invariant φ l l' D D' (hdomT hX.2) (hdomT hY.2) h ℓ
    | set l =>
      obtain ⟨l', rfl⟩ := exists_eq_set_of_isoBy hXY
      exact hS.iso_invariant φ l l' D D' (hdomS hX.2) (hdomS hY.2) h ℓ
  · cases X with
    | vertex v => exact hp.aut_coset v D trivial
    | coset ρ S => exact hi.aut_coset (ρ, S) D trivial
    | tuple l => exact hT.aut_coset l D (hdomT hX.2)
    | set l => exact hS.aut_coset l D (hdomS hX.2)

end Spec

/-! ### The requests of a step (for stages F8, W6) -/

section Calls

variable {N : ℕ}

/-- **The call of CL_Point** made by CL_Object at `(X, Δρ)`: `(v, Δρ)` for a vertex `v`. -/
def objPointCalls (X : HFObj N) (D : LCoset N) : List (Fin N × LCoset N) :=
  match X with
  | .vertex v => [(v, D)]
  | _ => []

/-- **The self-calls of CL_Object** at `(X, Δρ)`: the entries of a tuple or a set, in order, each
with the same allowed labelings `Δρ`. They are made first. -/
def objObjCalls (X : HFObj N) (D : LCoset N) : List (HFObj N × LCoset N) :=
  (objEntries X).map fun Y => (Y, D)

/-- **The calls of CL_Int** made by CL_Object at `(X, Δρ)`, in order, given the answers `objF` on
the entries: `(Θτ, Δρ)` for a labeling coset `Θτ`, and the requests of the iterated instance
`CL_Int(Δ₁ρ₁, …, Δ_tρ_t; Δρ)` for a tuple. -/
def objIntCalls (objF : ObjFn N) (intF : IntFn N) (X : HFObj N) (D : LCoset N) :
    List (LCoset N × LCoset N) :=
  match X with
  | .coset ρ S => [((ρ, S), D)]
  | .tuple l => CLHyper.iterCalls intF (l.map fun Y => objF Y D) D
  | _ => []

/-- **The calls of CL_Set** made by CL_Object at `(X, Δρ)`, in order, given the answers `objF` on
the entries: the requests of the iterated instance on the classes of a set. -/
def objSetCalls (ser : ∀ {N : ℕ}, HFObj N → List ℕ) (objF : ObjFn N) (setF : SetFn N)
    (X : HFObj N) (D : LCoset N) : List (SetInst N × LCoset N) :=
  match X with
  | .set l => CLHyper.iterCalls setF (objSetInsts ser objF l D) D
  | _ => []

end Calls

/-! ### The step reads only its requests -/

section Reads

variable {N : ℕ} {ser : ∀ {N : ℕ}, HFObj N → List ℕ}

/-- The instances of the set case depend on the recursion only through the entries. -/
theorem objSetInsts_congr {objF objF' : ObjFn N} {l : List (HFObj N)} {D : LCoset N}
    (h : ∀ X ∈ l, objF' X D = objF X D) :
    objSetInsts ser objF' l D = objSetInsts ser objF l D := by
  have hkey : ∀ X ∈ l, objKey ser objF' D X = objKey ser objF D X := fun X hX => by
    rw [objKey, objKey, h X hX]
  rw [objSetInsts, objSetInsts, CLHyper.ordClasses_congr hkey]
  refine List.map_congr_left fun c hc => ?_
  rw [List.map_congr_left fun X hX => h X (mem_of_mem_ordClasses hc hX)]

/-- **CL_Object reads its arguments only at its requests** (`objPointCalls`, `objIntCalls`,
`objSetCalls`, `objObjCalls`, the lists computed with the unprimed functions): the obligation
`hguard` of `fuelRec_eq_of_fix`. -/
theorem clObj_congr {pointF pointF' : PointFn N} {intF intF' : IntFn N} {setF setF' : SetFn N}
    {objF objF' : ObjFn N} {X : HFObj N} {D : LCoset N}
    (hp : ∀ q ∈ objPointCalls X D, pointF' q.1 q.2 = pointF q.1 q.2)
    (hi : ∀ r ∈ objIntCalls objF intF X D, intF' r.1 r.2 = intF r.1 r.2)
    (hs : ∀ r ∈ objSetCalls ser objF setF X D, setF' r.1 r.2 = setF r.1 r.2)
    (ho : ∀ r ∈ objObjCalls X D, objF' r.1 r.2 = objF r.1 r.2) :
    clObj ser N pointF' intF' setF' objF' X D = clObj ser N pointF intF setF objF X D := by
  cases X with
  | vertex v => exact hp (v, D) (List.mem_singleton_self _)
  | coset ρ S => exact hi ((ρ, S), D) (List.mem_singleton_self _)
  | tuple l =>
    have hmap : (l.map fun Y => objF' Y D) = l.map fun Y => objF Y D :=
      List.map_congr_left fun Y hY => ho (Y, D) (List.mem_map_of_mem hY)
    rw [clObj_tuple, clObj_tuple, hmap]
    exact (CLHyper.iterCL_congr hi).1
  | set l =>
    have hins : objSetInsts ser objF' l D = objSetInsts ser objF l D :=
      objSetInsts_congr fun Y hY => ho (Y, D) (List.mem_map_of_mem hY)
    rw [clObj_set, clObj_set, hins]
    exact (CLHyper.iterCL_congr hs).1

/-- With the same answers at the requests, the step makes the same calls of CL_Int. -/
theorem objIntCalls_congr {intF intF' : IntFn N} {objF objF' : ObjFn N} {X : HFObj N}
    {D : LCoset N} (hi : ∀ r ∈ objIntCalls objF intF X D, intF' r.1 r.2 = intF r.1 r.2)
    (ho : ∀ r ∈ objObjCalls X D, objF' r.1 r.2 = objF r.1 r.2) :
    objIntCalls objF' intF' X D = objIntCalls objF intF X D := by
  cases X with
  | vertex v => rfl
  | coset ρ S => rfl
  | tuple l =>
    have hmap : (l.map fun Y => objF' Y D) = l.map fun Y => objF Y D :=
      List.map_congr_left fun Y hY => ho (Y, D) (List.mem_map_of_mem hY)
    show CLHyper.iterCalls intF' (l.map fun Y => objF' Y D) D =
      CLHyper.iterCalls intF (l.map fun Y => objF Y D) D
    rw [hmap]
    exact (CLHyper.iterCL_congr hi).2
  | set l => rfl

/-- With the same answers at the requests, the step makes the same calls of CL_Set. -/
theorem objSetCalls_congr {setF setF' : SetFn N} {objF objF' : ObjFn N} {X : HFObj N}
    {D : LCoset N} (hs : ∀ r ∈ objSetCalls ser objF setF X D, setF' r.1 r.2 = setF r.1 r.2)
    (ho : ∀ r ∈ objObjCalls X D, objF' r.1 r.2 = objF r.1 r.2) :
    objSetCalls ser objF' setF' X D = objSetCalls ser objF setF X D := by
  cases X with
  | vertex v => rfl
  | coset ρ S => rfl
  | tuple l => rfl
  | set l =>
    have hins : objSetInsts ser objF' l D = objSetInsts ser objF l D :=
      objSetInsts_congr fun Y hY => ho (Y, D) (List.mem_map_of_mem hY)
    show CLHyper.iterCalls setF' (objSetInsts ser objF' l D) D =
      CLHyper.iterCalls setF (objSetInsts ser objF l D) D
    rw [hins]
    exact (CLHyper.iterCL_congr hs).2

variable {point : ∀ N : ℕ, PointFn N} {diag : ∀ n : ℕ, PointFn (n + n) → DiagFn n → DiagFn n}
  {int : ∀ N : ℕ, DiagFn N → IntFn N} {hyper : ∀ N : ℕ, IntFn N → HyperFn N → HyperFn N}
  {set : ∀ N : ℕ, IntFn N → HyperFn N → SetFn N → SetFn N}

/-- **The requests read at `.obj N X D`** by the one step function `assemble` (for stages F7, F8):
the step depends on the recursion `g` only at the `.point`, `.int`, `.set` and `.obj` requests of
the four lists, computed with the answers of `g` (the obligation `hguard` of
`fuelRec_eq_of_fix`). -/
theorem assemble_obj_congr {g g' : Req → Ans} {X : HFObj N} {D : LCoset N}
    (hp : ∀ q ∈ objPointCalls X D, g' (.point N q.1 q.2) = g (.point N q.1 q.2))
    (hi : ∀ r ∈ objIntCalls (objFn g N) (intFn g N) X D,
      g' (.int N r.1 r.2) = g (.int N r.1 r.2))
    (hs : ∀ r ∈ objSetCalls ser (objFn g N) (setFn g N) X D,
      g' (.set N r.1 r.2) = g (.set N r.1 r.2))
    (ho : ∀ r ∈ objObjCalls X D, g' (.obj N r.1 r.2) = g (.obj N r.1 r.2)) :
    assemble point diag int hyper set (clObj ser) g' (.obj N X D) =
      assemble point diag int hyper set (clObj ser) g (.obj N X D) := by
  simp only [assemble]
  rw [clObj_congr (pointF := pointFn g N) (intF := intFn g N) (setF := setFn g N)
    (objF := objFn g N) (fun q hq => by simp only [pointFn, hp q hq])
    (fun r hr => by simp only [intFn, hi r hr]) (fun r hr => by simp only [setFn, hs r hr])
    (fun r hr => by simp only [objFn, ho r hr])]

end Reads

/-! ### The requests: measure, validity, sizes and counts -/

section Sizes

variable {N : ℕ} {ser : ∀ {N : ℕ}, HFObj N → List ℕ}

/-- **Every self-call has the same allowed labelings and smaller depth** (the obligation `hreads`
of `fuelRec_eq_of_fix` for the self-calls). -/
theorem objObjCalls_lt {X : HFObj N} {D : LCoset N} {r : HFObj N × LCoset N}
    (hr : r ∈ objObjCalls X D) : r.2 = D ∧ objDepth r.1 < objDepth X := by
  obtain ⟨Y, hY, rfl⟩ := List.mem_map.1 hr
  exact ⟨rfl, objDepth_lt_of_mem_objEntries hY⟩

/-- The calls of CL_Set are the initial instances of the classes of a set. -/
theorem mem_objSetCalls {objF : ObjFn N} {setF : SetFn N} {X : HFObj N} {D : LCoset N}
    {r : SetInst N × LCoset N} (hr : r ∈ objSetCalls ser objF setF X D) :
    ∃ l, X = .set l ∧ ∃ c ∈ ordClasses (objKey ser objF D) l,
      r.1 = objClassInst ser (c.map fun Y => objF Y D) := by
  cases X with
  | vertex v => exact absurd hr List.not_mem_nil
  | coset ρ S => exact absurd hr List.not_mem_nil
  | tuple l => exact absurd hr List.not_mem_nil
  | set l =>
    obtain ⟨c, hc, e⟩ := List.mem_map.1 (CLHyper.fst_mem_of_mem_iterCalls hr)
    exact ⟨l, rfl, c, hc, e.symm⟩

/-- **The calls of CL_Set are valid**, for every allowed labelings. -/
theorem objSetCalls_valid (hser : SerSpec ser) {objF : ObjFn N} {setF : SetFn N} {X : HFObj N}
    {D : LCoset N} {r : SetInst N × LCoset N} (hr : r ∈ objSetCalls ser objF setF X D)
    (D' : LCoset N) : setValid r.1 D' := by
  obtain ⟨l, -, c, -, e⟩ := mem_objSetCalls hr
  rw [e]
  exact CLObj.objClassInst_valid hser _ D'

/-- **The sizes of the calls of CL_Set**: focus `V`, `C = ∅`, and at most as many pairs as the set
has entries. -/
theorem objSetCalls_sizes {objF : ObjFn N} {setF : SetFn N} {X : HFObj N} {D : LCoset N}
    {r : SetInst N × LCoset N} (hr : r ∈ objSetCalls ser objF setF X D) :
    r.1.A = Finset.univ ∧ r.1.C = ∅ ∧ r.1.L.length ≤ (objEntries X).length := by
  obtain ⟨l, rfl, c, hc, e⟩ := mem_objSetCalls hr
  obtain ⟨hA, hC, hL⟩ := CLObj.objClassInst_sizes (ser := ser) (c.map fun Y => objF Y D)
  rw [e]
  refine ⟨hA, hC, hL.trans ?_⟩
  rw [List.length_map]
  exact (CLSet.sublist_of_mem_ordClasses hc).length_le

/-- At most one call of CL_Point per step. -/
theorem length_objPointCalls_le (X : HFObj N) (D : LCoset N) : (objPointCalls X D).length ≤ 1 := by
  cases X <;> simp [objPointCalls]

/-- One self-call per entry. -/
theorem length_objObjCalls (X : HFObj N) (D : LCoset N) :
    (objObjCalls X D).length = (objEntries X).length :=
  List.length_map _

/-- The calls of CL_Int: one for a labeling coset, one per entry for a tuple. -/
theorem length_objIntCalls_le (objF : ObjFn N) (intF : IntFn N) (X : HFObj N) (D : LCoset N) :
    (objIntCalls objF intF X D).length ≤ (objEntries X).length + 1 := by
  cases X with
  | vertex v => simp [objIntCalls]
  | coset ρ S => simp [objIntCalls, objEntries]
  | tuple l =>
    show (CLHyper.iterCalls intF (l.map fun Y => objF Y D) D).length ≤ l.length + 1
    rw [CLHyper.length_iterCalls, List.length_map]
    exact Nat.le_succ _
  | set l => simp [objIntCalls]

/-- The calls of CL_Set: at most one per entry (one per class of the ordered partition). -/
theorem length_objSetCalls_le (objF : ObjFn N) (setF : SetFn N) (X : HFObj N) (D : LCoset N) :
    (objSetCalls ser objF setF X D).length ≤ (objEntries X).length := by
  cases X with
  | vertex v => simp [objSetCalls]
  | coset ρ S => simp [objSetCalls]
  | tuple l => simp [objSetCalls]
  | set l =>
    show (CLHyper.iterCalls setF (objSetInsts ser objF l D) D).length ≤ l.length
    rw [CLHyper.length_iterCalls, objSetInsts, List.length_map]
    exact length_ordClasses_le _ _

/-- **The generators of the output** (for the output-size bound of the oracle): if every output of
CL_Point, CL_Int and CL_Set has at most `max |D.2| B` generators, where `D` is the allowed coset, so
has every output of CL_Object. -/
theorem length_clObj_snd_le {pointF : PointFn N} {intF : IntFn N} {setF : SetFn N}
    {objF : ObjFn N} {B : ℕ} (hp : ∀ v D, (pointF v D).2.length ≤ max D.2.length B)
    (hi : ∀ T D, (intF T D).2.length ≤ max D.2.length B)
    (hs : ∀ x D, (setF x D).2.length ≤ max D.2.length B) (X : HFObj N) (D : LCoset N) :
    (clObj ser N pointF intF setF objF X D).2.length ≤ max D.2.length B := by
  cases X with
  | vertex v => exact hp v D
  | coset ρ S => exact hi (ρ, S) D
  | tuple l => exact length_iterCL_snd_le hi _ D
  | set l => exact length_iterCL_snd_le hs _ D

end Sizes

end ShortestVectorLIP.Algorithm.SW19
