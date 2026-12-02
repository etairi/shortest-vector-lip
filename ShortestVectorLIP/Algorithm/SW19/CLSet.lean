import ShortestVectorLIP.Algorithm.SW19.CLSetBase
import ShortestVectorLIP.Algorithm.SW19.CLSetIntr
import ShortestVectorLIP.Algorithm.SW19.CLSetTrans

/-!
# [SW19, Lemma 15] CL_Set: the step function and its specification (M9, F6)

`clSet` is one level of the algorithm CL_Set of [SW19, Lemma 15] (arXiv:1806.07466v2,
pp. 18–22), as a function of CL_Int (`intF`), CL_Hyper (`hyperF`) and CL_Set itself (`setF`), and
of the toolkit (`merge`, `branches`, `half`, `minOrbit`, `liftLabel`, `liftRestr`; stage F1) and
the serialization `ser` (stage F2). It is computable whenever these are. The cases, in the order of
[SW19]:

1. `|L| = 0`: `nilStep` (`Algorithm/SW19/CLSetBase.lean`);
2. `|A| ≤ 1`: `smallStep` (same file);
3. the canonical triples `(A^{τᵢ}, C^{τᵢ}, Θᵢ^Can)` are not all equal: `tripleStep` (same file);
4. (D) holds and `Θᵢ` is transitive on `A`: `transStep` (`CLSetTrans.lean`);
5. (D) holds, `Θᵢ` intransitive, all canonical orbits `A_{i,1}` equal: `eqStep` (`CLSetIntr.lean`);
6. (D) holds, `Θᵢ` intransitive, some `A_{i,1}` differ: `neStep` (same file).

## Main results

* `clSet_setStepSpec`: **`SetStepSpec clSet clSetMeasure`**, from the frozen toolkit and key
  specifications only (`MergeSpec`, `BranchesSpec`, `HalfSpec`, `MinOrbitSpec`, `LiftLabelSpec`,
  `LiftRestrSpec`, `SerSpec`). The measure is [SW19]'s potential
  `2^{14 |A*|} (|A| + 1) (|L| + 1)³` (`clSetMeasure`, plan D7 with E4).
* For stage F8 (fuel and cost):
  - `clSetCalls`: the instances at which one step calls CL_Set;
  - `clSetCalls_lt`: **every self-call is on a valid instance of strictly smaller measure**, for
    every `intF`, `hyperF`, `setF` (correct answers are not even needed: validity and the measure
    do not depend on the allowed labelings or on the first cosets `Δᵢρᵢ`), including the
    transitive step of p. 22;
  - `clSet_congr`: the step reads `setF` only at these instances;
  - `clIntCalls`, `clHyperCalls`, `clSet_congr_calls`: the step reads CL_Int, CL_Hyper and CL_Set
    only at these instances (with any allowed labelings);
  - `length_clSetCalls_le`: at most `2 |L| 2^{|A|}` self-calls per step;
  - `clSetCalls_sizes`: **the sizes passed down** (plan §6, E8): the focus and the largest orbit
    in the focus never grow; `|L|` grows only in the transitive step, by at most `2^{|A|}`, and
    there the largest orbit drops from `|A|` to at most `⌈|A|/2⌉`;
  - the calls of CL_Int (`length_clIntCalls_le`: at most `2 (|L| + 1)`) and of CL_Hyper
    (`clHyperCalls_valid`; `clHyperCalls_sizes`: at most `|L|` instances, each with focus `V` and
    at most `|L|` hyperedges).

## Deviations from [SW19]

* The preprocessing of p. 22 (making the `Δᵢ`-orbits at most the `Δ`-orbits) is not done: the
  exponent of the bound is the size of the ground set (plan, D6).
* SW19's order `≺` is replaced by canonical keys (`ser`, `minOrbit`, `half`; plan §6, E9), and the
  partitions by restrictions use the keys `ser (liftRestr P B)` (`restrKey`).
* The canonical forms that order bundles and branches include the parameters `A`, `C` (E6).
-/

namespace ShortestVectorLIP.Algorithm.SW19

open Equiv CLSet

/-! ### The step function -/

section Step

variable {N : ℕ}

/-- **CL_Set** ([SW19, Lemma 15]), one level: the answer for `((L, A, C), Δρ)`, calling CL_Int
(`intF`), CL_Hyper (`hyperF`) and CL_Set on smaller instances (`setF`). -/
def clSet (merge : ∀ {N : ℕ}, List (LCoset N) → LCoset N)
    (branches : ∀ {N : ℕ}, LCoset N → Finset (Fin N) → List (LCoset N))
    (half : ∀ {N : ℕ}, LCoset N → Finset (Fin N) → Finset (Fin N))
    (minOrbit : ∀ {N : ℕ}, LCoset N → Finset (Fin N) → Finset (Fin N))
    (liftLabel : ∀ {N : ℕ}, Finset (Fin N) → LCoset N)
    (liftRestr : ∀ {N : ℕ}, LCoset N → Finset (Fin N) → LCoset N)
    (ser : ∀ {N : ℕ}, HFObj N → List ℕ) (N : ℕ) (intF : IntFn N) (hyperF : HyperFn N)
    (setF : SetFn N) : SetFn N := fun x D =>
  if x.L.isEmpty = true then nilStep liftLabel intF x D
  else if x.A.card ≤ 1 then smallStep ser intF x D
  else if 2 ≤ (ordClasses (fun p => ser (tripleObj x.A x.C p)) x.L).length then
    tripleStep ser setF x D
  else if minOrbit (setHd x).2 x.A = x.A then transStep merge branches half liftRestr ser setF x D
  else if x.L.all (fun p => decide (minOrbit p.2 x.A = minOrbit (setHd x).2 x.A)) = true then
    eqStep minOrbit liftRestr ser setF x D
  else neStep minOrbit ser hyperF setF x D

/-- The instances at which one step of CL_Set calls CL_Set (each with some allowed labelings;
in the iterated instances the allowed labelings are earlier answers). -/
def clSetCalls (branches : ∀ {N : ℕ}, LCoset N → Finset (Fin N) → List (LCoset N))
    (half : ∀ {N : ℕ}, LCoset N → Finset (Fin N) → Finset (Fin N))
    (minOrbit : ∀ {N : ℕ}, LCoset N → Finset (Fin N) → Finset (Fin N))
    (liftRestr : ∀ {N : ℕ}, LCoset N → Finset (Fin N) → LCoset N)
    (ser : ∀ {N : ℕ}, HFObj N → List ℕ) (N : ℕ) (setF : SetFn N) (x : SetInst N)
    (D : LCoset N) : List (SetInst N) :=
  if x.L.isEmpty = true then []
  else if x.A.card ≤ 1 then []
  else if 2 ≤ (ordClasses (fun p => ser (tripleObj x.A x.C p)) x.L).length then tripleInsts ser x
  else if minOrbit (setHd x).2 x.A = x.A then transInsts branches half liftRestr ser x
  else if x.L.all (fun p => decide (minOrbit p.2 x.A = minOrbit (setHd x).2 x.A)) = true then
    if (eqBundles minOrbit liftRestr ser x).length = x.L.length then [eqInstT minOrbit x]
    else if (eqBundles minOrbit liftRestr ser x).length = 1 then [eqInstOne minOrbit x]
    else (eqBundles minOrbit liftRestr ser x).map (eqBundleInst minOrbit x) ++
      eqClassInsts minOrbit liftRestr ser setF x D
  else (neBundles minOrbit x).map (neInst x)

/-- The instances at which one step of CL_Set calls CL_Int (each with some allowed labelings: `Δρ`,
then the earlier answers of the iterated instance). -/
def clIntCalls (liftLabel : ∀ {N : ℕ}, Finset (Fin N) → LCoset N)
    (ser : ∀ {N : ℕ}, HFObj N → List ℕ) (x : SetInst N) : List (LCoset N) :=
  if x.L.isEmpty = true then [liftLabel x.A, liftLabel x.C]
  else if x.A.card ≤ 1 then smallList ser x
  else []

/-- The instances at which one step of CL_Set calls CL_Hyper (each with some allowed labelings:
`Δρ`, then the earlier answers of the iterated instance). -/
def clHyperCalls (minOrbit : ∀ {N : ℕ}, LCoset N → Finset (Fin N) → Finset (Fin N))
    (ser : ∀ {N : ℕ}, HFObj N → List ℕ) (N : ℕ) (setF : SetFn N) (x : SetInst N)
    (D : LCoset N) : List (HyperInst N) :=
  if x.L.isEmpty = true then []
  else if x.A.card ≤ 1 then []
  else if 2 ≤ (ordClasses (fun p => ser (tripleObj x.A x.C p)) x.L).length then []
  else if minOrbit (setHd x).2 x.A = x.A then []
  else if x.L.all (fun p => decide (minOrbit p.2 x.A = minOrbit (setHd x).2 x.A)) = true then []
  else neHyperInsts minOrbit ser setF x D

end Step

/-! ### Invariance of the first case distinctions -/

namespace CLSet

section Invariance

variable {N : ℕ} {ser : ∀ {N : ℕ}, HFObj N → List ℕ}

theorem isEmpty_iff_of_isoBy {x y : SetInst N} {D D' : LCoset N} {φ : Perm (Fin N)}
    (h : HFObj.IsoBy φ (HFObj.pair (setEmb x) D.1 D.2) (HFObj.pair (setEmb y) D'.1 D'.2)) :
    x.L.isEmpty = true ↔ y.L.isEmpty = true := by
  obtain ⟨hL, -, -, -⟩ := isoBy_pair_setEmb_iff.1 h
  obtain ⟨h₁, h₂⟩ := corr_of_isoBy_set hL
  rw [List.isEmpty_iff, List.isEmpty_iff, List.eq_nil_iff_forall_not_mem,
    List.eq_nil_iff_forall_not_mem]
  constructor
  · intro hx q hq
    obtain ⟨p, hp, -⟩ := h₂ q hq
    exact hx p hp
  · intro hy p hp
    obtain ⟨q, hq, -⟩ := h₁ p hp
    exact hy q hq

theorem card_le_one_iff_of_isoBy {x y : SetInst N} {D D' : LCoset N} {φ : Perm (Fin N)}
    (h : HFObj.IsoBy φ (HFObj.pair (setEmb x) D.1 D.2) (HFObj.pair (setEmb y) D'.1 D'.2)) :
    x.A.card ≤ 1 ↔ y.A.card ≤ 1 := by
  obtain ⟨-, hA, -, -⟩ := isoBy_pair_setEmb_iff.1 h
  rw [← hA, Finset.card_map]

/-- The number of classes of canonical triples is invariant. -/
theorem length_tripleClasses_eq (hser : SerSpec ser) {x y : SetInst N} {D D' : LCoset N}
    {φ : Perm (Fin N)} (hx : setValid x D)
    (h : HFObj.IsoBy φ (HFObj.pair (setEmb x) D.1 D.2) (HFObj.pair (setEmb y) D'.1 D'.2)) :
    (ordClasses (fun p => ser (tripleObj x.A x.C p)) x.L).length =
      (ordClasses (fun p => ser (tripleObj y.A y.C p)) y.L).length := by
  obtain ⟨hL, hA, hC, -⟩ := isoBy_pair_setEmb_iff.1 h
  obtain ⟨h₁, h₂⟩ := isoBy_set_map_iff.1 hL
  have hcl := isoBy_ordClasses (key := fun p => ser (tripleObj x.A x.C p))
    (key' := fun p => ser (tripleObj y.A y.C p)) h₁ h₂ fun p hp q _ hpq => by
      rw [← hA, ← hC]
      exact tripleKey_isoBy hser (setValid_stab hx hp).1 (setValid_stab hx hp).2
        (isoBy_setPair_iff.1 hpq).2
  rw [isoBy_tuple_map_iff (e := fun c : List (LCoset N × LCoset N) => HFObj.set (c.map setPair))
    (e' := fun c : List (LCoset N × LCoset N) => HFObj.set (c.map setPair))] at hcl
  exact hcl.length_eq

/-- The hypotheses shared by the cases after the first three. -/
theorem sit_of_cases (hser : SerSpec ser) {x : SetInst N} (h0 : ¬x.L.isEmpty = true)
    (h1 : ¬x.A.card ≤ 1)
    (h2 : ¬2 ≤ (ordClasses (fun p => ser (tripleObj x.A x.C p)) x.L).length) :
    x.L ≠ [] ∧ 2 ≤ x.A.card ∧ CondD x :=
  ⟨fun e => h0 (List.isEmpty_iff.2 e), by omega, condD_of_length_ordClasses hser (by omega)⟩

end Invariance

end CLSet

/-! ### The specification -/

section Spec

variable {merge : ∀ {N : ℕ}, List (LCoset N) → LCoset N}
  {branches : ∀ {N : ℕ}, LCoset N → Finset (Fin N) → List (LCoset N)}
  {half : ∀ {N : ℕ}, LCoset N → Finset (Fin N) → Finset (Fin N)}
  {minOrbit : ∀ {N : ℕ}, LCoset N → Finset (Fin N) → Finset (Fin N)}
  {liftLabel : ∀ {N : ℕ}, Finset (Fin N) → LCoset N}
  {liftRestr : ∀ {N : ℕ}, LCoset N → Finset (Fin N) → LCoset N}
  {ser : ∀ {N : ℕ}, HFObj N → List ℕ}

/-- **[SW19, Lemma 15] (one level)**: from CL_Int, CL_Hyper and a canonical labeling of the valid
instances of smaller measure, `clSet` canonizes the valid instances `((L, A, C), Δρ)` of measure
`≤ m`; the measure `clSetMeasure` is isomorphism invariant. Only the frozen specifications of the
toolkit and of `ser` are used. -/
theorem clSet_setStepSpec (hmerge : MergeSpec merge) (hbr : BranchesSpec branches)
    (hhalf : HalfSpec half) (hmo : MinOrbitSpec minOrbit) (hll : LiftLabelSpec liftLabel)
    (hlr : LiftRestrSpec liftRestr) (hser : SerSpec ser) :
    SetStepSpec (clSet merge branches half minOrbit liftLabel liftRestr ser) clSetMeasure := by
  refine ⟨clSetMeasure_inv, fun N intF hyperF setF m hint hhyp hset => ?_⟩
  refine isCL_ite (fun x : SetInst N => x.L.isEmpty = true)
    (fun φ x y D D' _ _ h => isEmpty_iff_of_isoBy h)
    ((isCL_nilStep hll hint).mono fun x D h => ⟨h.1.1, List.isEmpty_iff.1 h.2⟩) ?_
  refine isCL_ite (fun x : SetInst N => x.A.card ≤ 1)
    (fun φ x y D D' _ _ h => card_le_one_iff_of_isoBy h)
    ((isCL_smallStep hser hint).mono fun x D h =>
      ⟨h.1.1.1, fun e => h.1.2 (List.isEmpty_iff.2 e), h.2⟩) ?_
  refine isCL_ite
    (fun x : SetInst N => 2 ≤ (ordClasses (fun p => ser (tripleObj x.A x.C p)) x.L).length)
    (fun φ x y D D' hx _ h => by rw [length_tripleClasses_eq hser hx.1.1.1 h])
    ((isCL_tripleStep hser hset).mono fun x D h => ⟨h.1.1.1, h.2⟩) ?_
  refine isCL_ite (fun x : SetInst N => minOrbit (setHd x).2 x.A = x.A)
    (fun φ x y D D' hx hy h => by
      obtain ⟨hxne, hx2, -⟩ := sit_of_cases hser hx.1.1.2 hx.1.2 hx.2
      obtain ⟨hyne, -, hyD⟩ := sit_of_cases hser hy.1.1.2 hy.1.2 hy.2
      exact transTest_iff hmo hx.1.1.1.1 hy.1.1.1.1 hxne hyne
        (Finset.card_pos.1 (by omega)) hyD h)
    ((isCL_transStep hmo hmerge hbr hhalf hser hlr hset).mono fun x D h => by
      obtain ⟨hne, h2, hD⟩ := sit_of_cases hser h.1.1.1.2 h.1.1.2 h.1.2
      exact ⟨⟨h.1.1.1.1.1, hne, h2, hD, h.2⟩, h.1.1.1.1.2⟩) ?_
  have hsit : ∀ x D, ((((setValid x D ∧ clSetMeasure N x D ≤ m) ∧ ¬x.L.isEmpty = true) ∧
      ¬x.A.card ≤ 1) ∧ ¬2 ≤ (ordClasses (fun p => ser (tripleObj x.A x.C p)) x.L).length) ∧
      ¬minOrbit (setHd x).2 x.A = x.A → IntrSit minOrbit x D ∧ clSetMeasure N x D ≤ m :=
    fun x D h => by
      obtain ⟨hne, h2, hD⟩ := sit_of_cases hser h.1.1.1.2 h.1.1.2 h.1.2
      exact ⟨⟨h.1.1.1.1.1, hne, h2, hD, h.2⟩, h.1.1.1.1.2⟩
  refine isCL_ite
    (fun x : SetInst N =>
      x.L.all (fun p => decide (minOrbit p.2 x.A = minOrbit (setHd x).2 x.A)) = true)
    (fun φ x y D D' hx hy h => by
      obtain ⟨hxs, -⟩ := hsit x D hx
      obtain ⟨hys, -⟩ := hsit y D' hy
      rw [← allEq_iff_all, ← allEq_iff_all]
      exact allEq_iff hmo hxs.valid hxs.ne hys.ne hxs.nonempty h)
    ((isCL_eqStep hmo hser hlr hset).mono fun x D h =>
      ⟨(hsit x D h.1).1, (hsit x D h.1).2, allEq_iff_all.2 h.2⟩)
    ((isCL_neStep hmo hser hhyp hset).mono fun x D h =>
      ⟨(hsit x D h.1).1, (hsit x D h.1).2, fun e => h.2 (allEq_iff_all.1 e)⟩)

end Spec

/-! ### For stage F8: the self-calls, their measure, and the sizes passed down -/

section Calls

variable {N : ℕ} {merge : ∀ {N : ℕ}, List (LCoset N) → LCoset N}
  {branches : ∀ {N : ℕ}, LCoset N → Finset (Fin N) → List (LCoset N)}
  {half : ∀ {N : ℕ}, LCoset N → Finset (Fin N) → Finset (Fin N)}
  {minOrbit : ∀ {N : ℕ}, LCoset N → Finset (Fin N) → Finset (Fin N)}
  {liftLabel : ∀ {N : ℕ}, Finset (Fin N) → LCoset N}
  {liftRestr : ∀ {N : ℕ}, LCoset N → Finset (Fin N) → LCoset N}
  {ser : ∀ {N : ℕ}, HFObj N → List ℕ}

/-- **Every self-call of CL_Set is on a valid instance of strictly smaller measure** (for every
`setF`; in particular for the correct answers), the transitive step of [SW19, p. 22] included. -/
theorem clSetCalls_lt (hbr : BranchesSpec branches) (hhalf : HalfSpec half)
    (hmo : MinOrbitSpec minOrbit) (hlr : LiftRestrSpec liftRestr) (hser : SerSpec ser)
    {setF : SetFn N} {x : SetInst N} {D : LCoset N} (hx : setValid x D) {y : SetInst N}
    (hy : y ∈ clSetCalls branches half minOrbit liftRestr ser N setF x D) (D' : LCoset N) :
    setValid y D' ∧ clSetMeasure N y D' < clSetMeasure N x D := by
  unfold clSetCalls at hy
  split_ifs at hy with h0 h1 h2 h3 h4 h5 h6
  · exact absurd hy List.not_mem_nil
  · exact absurd hy List.not_mem_nil
  · exact ⟨(tripleInsts_valid hx hy D').1, tripleInsts_lt h2 hy D D'⟩
  · obtain ⟨hne, htwo, hD⟩ := sit_of_cases hser h0 h1 h2
    have hs : TransSit minOrbit x D := ⟨hx, hne, htwo, hD, h3⟩
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hy
    exact ⟨transInst_valid hbr hhalf hser hlr hs hb D', transInst_lt hmo hbr hhalf hs hb D D'⟩
  · obtain ⟨hne, htwo, hD⟩ := sit_of_cases hser h0 h1 h2
    have hs : IntrSit minOrbit x D := ⟨hx, hne, htwo, hD, h3⟩
    rw [List.mem_singleton] at hy
    subst hy
    exact eqInstT_valid hmo hser hlr hs (allEq_iff_all.2 h4) h5 D'
  · obtain ⟨hne, htwo, hD⟩ := sit_of_cases hser h0 h1 h2
    have hs : IntrSit minOrbit x D := ⟨hx, hne, htwo, hD, h3⟩
    rw [List.mem_singleton] at hy
    subst hy
    exact eqInstOne_valid hmo hser hlr hs (allEq_iff_all.2 h4) h6 D'
  · obtain ⟨hne, htwo, hD⟩ := sit_of_cases hser h0 h1 h2
    have hs : IntrSit minOrbit x D := ⟨hx, hne, htwo, hD, h3⟩
    rcases List.mem_append.1 hy with hy | hy
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hy
      exact eqBundleInst_valid hmo hser hlr hs (allEq_iff_all.2 h4) hb D'
    · exact eqClassInsts_valid hmo hser hlr hs (allEq_iff_all.2 h4) h5 hy D'
  · obtain ⟨hne, htwo, hD⟩ := sit_of_cases hser h0 h1 h2
    have hs : IntrSit minOrbit x D := ⟨hx, hne, htwo, hD, h3⟩
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hy
    exact neInst_valid hs (fun e => h4 (allEq_iff_all.1 e)) hb D'

namespace CLSet

theorem iterCL_congr {I : Type*} {f f' : I → LCoset N → LCoset N} {xs : List I}
    (h : ∀ y ∈ xs, ∀ D', f y D' = f' y D') (D : LCoset N) : iterCL f xs D = iterCL f' xs D := by
  induction xs generalizing D with
  | nil => rfl
  | cons y ys ih =>
    rw [iterCL_cons, iterCL_cons, h y List.mem_cons_self D]
    exact ih (fun z hz => h z (List.mem_cons_of_mem _ hz)) _

theorem ordClasses_congr {α : Type*} {key key' : α → List ℕ} {l : List α}
    (h : ∀ a ∈ l, key a = key' a) : ordClasses key l = ordClasses key' l := by
  have hk : keyList key l = keyList key' l := by
    rw [keyList, keyList, List.map_congr_left h]
  rw [ordClasses, ordClasses, hk]
  refine List.map_congr_left fun k _ => List.filter_congr fun a ha => ?_
  rw [h a ha]

theorem eqClassInsts_congr {setF setF' : SetFn N} {x : SetInst N} {D : LCoset N}
    (h : ∀ b ∈ eqBundles minOrbit liftRestr ser x,
      setF (eqBundleInst minOrbit x b) D = setF' (eqBundleInst minOrbit x b) D) :
    eqClassInsts minOrbit liftRestr ser setF x D = eqClassInsts minOrbit liftRestr ser setF' x D := by
  have hk : ordClasses (eqFormKey minOrbit ser setF x D) (eqBundles minOrbit liftRestr ser x) =
      ordClasses (eqFormKey minOrbit ser setF' x D) (eqBundles minOrbit liftRestr ser x) :=
    ordClasses_congr fun b hb => by rw [eqFormKey, eqFormKey, h b hb]
  rw [eqClassInsts, eqClassInsts, hk]
  refine List.map_congr_left fun cl hcl => ?_
  have hsub := sublist_of_mem_ordClasses hcl
  rw [List.map_congr_left fun b hb => (show eqEntry minOrbit liftRestr setF' x D b =
    eqEntry minOrbit liftRestr setF x D b by rw [eqEntry, eqEntry, h b (hsub.subset hb)])]

theorem neHyperInsts_congr {setF setF' : SetFn N} {x : SetInst N} {D : LCoset N}
    (h : ∀ b ∈ neBundles minOrbit x, setF (neInst x b) D = setF' (neInst x b) D) :
    neHyperInsts minOrbit ser setF x D = neHyperInsts minOrbit ser setF' x D := by
  have hk : ordClasses (neFormKey ser setF x D) (neBundles minOrbit x) =
      ordClasses (neFormKey ser setF' x D) (neBundles minOrbit x) :=
    ordClasses_congr fun b hb => by rw [neFormKey, neFormKey, h b hb]
  rw [neHyperInsts, neHyperInsts, hk]
  refine List.map_congr_left fun cl hcl => ?_
  have hsub := sublist_of_mem_ordClasses hcl
  rw [List.map_congr_left fun b hb => (show neEdge minOrbit setF' x D b = neEdge minOrbit setF x D b by
    rw [neEdge, neEdge, h b (hsub.subset hb)])]

end CLSet

/-- **The step reads `setF` only at `clSetCalls`**: two recursions that agree there give the same
step (`fuelRec_eq_of_fix`'s guard, with the self-calls of `clSetCalls_lt`). -/
theorem clSet_congr {intF : IntFn N} {hyperF : HyperFn N} {setF setF' : SetFn N}
    {x : SetInst N} {D : LCoset N}
    (h : ∀ y ∈ clSetCalls branches half minOrbit liftRestr ser N setF x D, ∀ D',
      setF y D' = setF' y D') :
    clSet merge branches half minOrbit liftLabel liftRestr ser N intF hyperF setF x D =
      clSet merge branches half minOrbit liftLabel liftRestr ser N intF hyperF setF' x D := by
  unfold clSet eqStep
  unfold clSetCalls at h
  split_ifs at h ⊢ with h0 h1 h2 h3 h4 h5 h6
  · rfl
  · rfl
  · exact iterCL_congr h D
  · unfold transStep
    rw [List.map_congr_left fun y hy => h y hy D]
  · exact h _ (List.mem_singleton_self _) D
  · exact h _ (List.mem_singleton_self _) D
  · have hb : ∀ b ∈ eqBundles minOrbit liftRestr ser x, ∀ D',
        setF (eqBundleInst minOrbit x b) D' = setF' (eqBundleInst minOrbit x b) D' :=
      fun b hb D' => h _ (List.mem_append_left _ (List.mem_map_of_mem hb)) D'
    rw [← eqClassInsts_congr fun b hb' => hb b hb' D]
    exact iterCL_congr (fun y hy D' => h y (List.mem_append_right _ hy) D') D
  · unfold neStep
    rw [neHyperInsts_congr fun b hb => h _ (List.mem_map_of_mem hb) D]

/-- **The requests read by one step**: CL_Int only at `clIntCalls`, CL_Hyper only at
`clHyperCalls`, CL_Set only at `clSetCalls` (each with any allowed labelings). Recursions that agree
there give the same step (`fuelRec_eq_of_fix`'s guard; the lists are those of the left-hand side,
so put the correct answers on the left). -/
theorem clSet_congr_calls {intF intF' : IntFn N} {hyperF hyperF' : HyperFn N}
    {setF setF' : SetFn N} {x : SetInst N} {D : LCoset N}
    (hi : ∀ T ∈ clIntCalls liftLabel ser x, ∀ D', intF T D' = intF' T D')
    (hh : ∀ z ∈ clHyperCalls minOrbit ser N setF x D, ∀ D', hyperF z D' = hyperF' z D')
    (hs : ∀ y ∈ clSetCalls branches half minOrbit liftRestr ser N setF x D, ∀ D',
      setF y D' = setF' y D') :
    clSet merge branches half minOrbit liftLabel liftRestr ser N intF hyperF setF x D =
      clSet merge branches half minOrbit liftLabel liftRestr ser N intF' hyperF' setF' x D := by
  have e : clSet merge branches half minOrbit liftLabel liftRestr ser N intF hyperF setF x D =
      clSet merge branches half minOrbit liftLabel liftRestr ser N intF' hyperF' setF x D := by
    unfold clSet
    unfold clIntCalls at hi
    unfold clHyperCalls at hh
    split_ifs at hi hh ⊢ with h0 h1 h2 h3 h4
    · exact iterCL_congr hi D
    · exact iterCL_congr hi D
    · rfl
    · rfl
    · rfl
    · exact iterCL_congr hh D
  rw [e]
  exact clSet_congr hs

/-- **The number of self-calls of one step**: at most `2 |L| 2^{|A|}` (the transitive case has at
most `|L| 2^{|A|}`, the others at most `2 |L|`; `|L| ≥ 1` past the case `|L| = 0`). -/
theorem length_clSetCalls_le (hbr : BranchesSpec branches) (hhalf : HalfSpec half)
    (hser : SerSpec ser) {setF : SetFn N} {x : SetInst N} {D : LCoset N} (hx : setValid x D) :
    (clSetCalls branches half minOrbit liftRestr ser N setF x D).length ≤
      2 * (x.L.length * 2 ^ x.A.card) := by
  have hP : 1 ≤ 2 ^ x.A.card := Nat.one_le_two_pow
  have hL : x.L.length ≤ x.L.length * 2 ^ x.A.card := Nat.le_mul_of_pos_right _ hP
  have h2L : x.L.length ≤ 2 * (x.L.length * 2 ^ x.A.card) := by omega
  unfold clSetCalls
  split_ifs with h0 h1 h2 h3 h4 h5 h6
  · simp
  · simp
  · exact (length_tripleInsts_le x).trans h2L
  · obtain ⟨hne, htwo, hD⟩ := sit_of_cases hser h0 h1 h2
    exact (length_transInsts_le hbr hhalf (⟨hx, hne, htwo, hD, h3⟩ : TransSit minOrbit x D)).trans
      (by omega)
  · obtain ⟨hne, -, -⟩ := sit_of_cases hser h0 h1 h2
    have := List.length_pos_iff.2 hne
    rw [List.length_singleton]
    omega
  · obtain ⟨hne, -, -⟩ := sit_of_cases hser h0 h1 h2
    have := List.length_pos_iff.2 hne
    rw [List.length_singleton]
    omega
  · rw [List.length_append, List.length_map, eqClassInsts, List.length_map]
    exact (Nat.add_le_add (length_bundles_le _ _)
      ((length_ordClasses_le _ _).trans (length_bundles_le _ _))).trans (by omega)
  · rw [List.length_map]
    exact (length_bundles_le _ _).trans h2L

/-- **The sizes passed down to the self-calls** (plan §6, E8): the focus and the largest orbit in
the focus never grow; the number of pairs grows only in the transitive case, by at most
`2^{|A|}`, and there the largest orbit in the focus drops from `|A|` to at most `⌈|A|/2⌉`. -/
theorem clSetCalls_sizes (hbr : BranchesSpec branches) (hhalf : HalfSpec half)
    (hmo : MinOrbitSpec minOrbit) (hlr : LiftRestrSpec liftRestr) (hser : SerSpec ser)
    {setF : SetFn N} {x : SetInst N} {D : LCoset N} (hx : setValid x D) {y : SetInst N}
    (hy : y ∈ clSetCalls branches half minOrbit liftRestr ser N setF x D) :
    y.A.card ≤ x.A.card ∧ orbMax y ≤ orbMax x ∧
      (y.L.length ≤ x.L.length ∨
        (y.A = x.A ∧ orbMax x = x.A.card ∧ orbMax y ≤ (x.A.card + 1) / 2 ∧
          y.L.length ≤ x.L.length * 2 ^ x.A.card)) := by
  unfold clSetCalls at hy
  split_ifs at hy with h0 h1 h2 h3 h4 h5 h6
  · exact absurd hy List.not_mem_nil
  · exact absurd hy List.not_mem_nil
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hy
    have hsub := sublist_of_mem_ordClasses hc
    exact ⟨le_rfl, orbMax_sublist hsub, Or.inl hsub.length_le⟩
  · obtain ⟨hne, htwo, hD⟩ := sit_of_cases hser h0 h1 h2
    have hs : TransSit minOrbit x D := ⟨hx, hne, htwo, hD, h3⟩
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hy
    have ho := orbMax_transInst_le hbr hhalf hs hb
    have he := hs.orbMax_eq_card hmo
    refine ⟨le_rfl, by omega, Or.inr ⟨rfl, he, ho, transInst_length_le hbr hhalf hs hb⟩⟩
  · obtain ⟨hne, htwo, hD⟩ := sit_of_cases hser h0 h1 h2
    have hs : IntrSit minOrbit x D := ⟨hx, hne, htwo, hD, h3⟩
    rw [List.mem_singleton] at hy
    subst hy
    exact ⟨(hs.card_a1_lt hmo).le, orbMax_focus (hs.a1_subset hmo), Or.inl le_rfl⟩
  · obtain ⟨hne, htwo, hD⟩ := sit_of_cases hser h0 h1 h2
    have hs : IntrSit minOrbit x D := ⟨hx, hne, htwo, hD, h3⟩
    rw [List.mem_singleton] at hy
    subst hy
    exact ⟨(hs.card_a2_lt hmo).le, orbMax_focus Finset.sdiff_subset, Or.inl le_rfl⟩
  · obtain ⟨hne, htwo, hD⟩ := sit_of_cases hser h0 h1 h2
    have hs : IntrSit minOrbit x D := ⟨hx, hne, htwo, hD, h3⟩
    have hall := allEq_iff_all.2 h4
    rcases List.mem_append.1 hy with hy | hy
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hy
      have hsub := sublist_of_mem_bundles hb
      exact ⟨(hs.card_a2_lt hmo).le, orbMax_le fun p hp => (maxOrbit_mono Finset.sdiff_subset).trans
        (maxOrbit_le_orbMax (hsub.subset hp)), Or.inl hsub.length_le⟩
    · obtain ⟨cl, hcl, rfl⟩ := sublist_of_mem_eqClassInsts hy
      have hlt := length_lt_of_mem_eqClassInsts (minOrbit := minOrbit) h5 hy
      refine ⟨(hs.card_a1_lt hmo).le, orbMax_le fun e he => ?_, Or.inl hlt.le⟩
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 he
      exact maxOrbit_eqGamma_le hmo hlr hs hall ((sublist_of_mem_ordClasses hcl).subset hb)
  · obtain ⟨hne, htwo, hD⟩ := sit_of_cases hser h0 h1 h2
    have hs : IntrSit minOrbit x D := ⟨hx, hne, htwo, hD, h3⟩
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hy
    have hsub := sublist_of_mem_bundles hb
    exact ⟨le_rfl, orbMax_sublist hsub, Or.inl hsub.length_le⟩

namespace CLSet

theorem length_flatten_of_singletons {α : Type*} {cs : List (List α)}
    (h : ∀ c ∈ cs, c.length = 1) : cs.flatten.length = cs.length := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [List.flatten_cons, List.length_append, h c List.mem_cons_self,
      ih fun c' hc' => h c' (List.mem_cons_of_mem _ hc'), List.length_cons]
    omega

/-- **The calls of CL_Int** in the case `|A| ≤ 1`: `2 |L|` (one per coset `Δᵢρᵢ`, `Θᵢτᵢ`); the case
`|L| = 0` makes two calls (`nilStep`). -/
theorem length_smallList (hser : SerSpec ser) {x : SetInst N} {D : LCoset N} (hv : setValid x D)
    (hcard : x.A.card ≤ 1) : (smallList ser x).length = 2 * x.L.length := by
  have hnd := nodup_smallKey hser hv hcard
  have hlen : (ordClasses (smallKey ser x.A) x.L).length = x.L.length := by
    rw [ordClasses, List.length_map, keyList, List.length_mergeSort, List.dedup_eq_self.2 hnd,
      List.length_map]
  have hs : (smallSorted ser x).length = x.L.length := by
    rw [smallSorted, length_flatten_of_singletons fun c hc => by
      obtain ⟨a, rfl⟩ := singleton_of_mem_ordClasses hnd hc
      rfl, hlen]
  rw [smallList, List.length_append, List.length_map, List.length_map, hs]
  omega

/-- **The calls of CL_Hyper** in the case "some `A_{i,1}` differ": at most `|L|` instances, each
with focus `V` and at most `|L|` hyperedges. -/
theorem neHyperInsts_sizes {setF : SetFn N} {x : SetInst N} {D : LCoset N} :
    (neHyperInsts minOrbit ser setF x D).length ≤ x.L.length ∧
      ∀ z ∈ neHyperInsts minOrbit ser setF x D, z.A = Finset.univ ∧ z.K.length ≤ x.L.length := by
  have hb := length_bundles_le (fun p => minOrbit p.2 x.A) x.L
  refine ⟨?_, fun z hz => ?_⟩
  · rw [neHyperInsts, List.length_map]
    exact (length_ordClasses_le _ _).trans hb
  · obtain ⟨cl, hcl, rfl⟩ := List.mem_map.1 hz
    refine ⟨rfl, ?_⟩
    rw [List.length_map]
    exact (sublist_of_mem_ordClasses hcl).length_le.trans hb

/-- **The calls of CL_Int of one step**: two (`|L| = 0`, `nilStep`), `2 |L|` (`|A| ≤ 1`,
`length_smallList`), none otherwise. -/
theorem length_clIntCalls_le (hser : SerSpec ser) {x : SetInst N} {D : LCoset N}
    (hv : setValid x D) : (clIntCalls liftLabel ser x).length ≤ 2 * (x.L.length + 1) := by
  unfold clIntCalls
  split_ifs with h0 h1
  · simp
  · rw [length_smallList hser hv h1]
    omega
  · simp

/-- **The calls of CL_Hyper of one step are valid**, for every allowed labeling. -/
theorem clHyperCalls_valid {setF : SetFn N} {x : SetInst N} {D : LCoset N} {z : HyperInst N}
    (hz : z ∈ clHyperCalls minOrbit ser N setF x D) (D' : LCoset N) : hyperValid z D' := by
  unfold clHyperCalls at hz
  split_ifs at hz
  · exact absurd hz List.not_mem_nil
  · exact absurd hz List.not_mem_nil
  · exact absurd hz List.not_mem_nil
  · exact absurd hz List.not_mem_nil
  · exact absurd hz List.not_mem_nil
  · exact neHyperInsts_valid hz D'

/-- **The sizes of the calls of CL_Hyper of one step**: at most `|L|` instances, each with focus `V`
and at most `|L|` hyperedges. -/
theorem clHyperCalls_sizes {setF : SetFn N} {x : SetInst N} {D : LCoset N} :
    (clHyperCalls minOrbit ser N setF x D).length ≤ x.L.length ∧
      ∀ z ∈ clHyperCalls minOrbit ser N setF x D, z.A = Finset.univ ∧ z.K.length ≤ x.L.length := by
  unfold clHyperCalls
  split_ifs
  · exact ⟨Nat.zero_le _, fun z hz => absurd hz List.not_mem_nil⟩
  · exact ⟨Nat.zero_le _, fun z hz => absurd hz List.not_mem_nil⟩
  · exact ⟨Nat.zero_le _, fun z hz => absurd hz List.not_mem_nil⟩
  · exact ⟨Nat.zero_le _, fun z hz => absurd hz List.not_mem_nil⟩
  · exact ⟨Nat.zero_le _, fun z hz => absurd hz List.not_mem_nil⟩
  · exact neHyperInsts_sizes

/-! ### For stage F7: the initial instance of Theorem 17 -/

/-- **The initial instance of [SW19, Thm. 17]** (`A = V`, `C = ∅`, [SW19, p. 19]) is valid as soon as
the second cosets are pairwise distinct as sets of labelings (deduplicate by `ser` first). -/
theorem setValid_init {l : List (LCoset N × LCoset N)} {D : LCoset N}
    (hl : l.Pairwise fun p q => p.2.carrier ≠ q.2.carrier) : setValid ⟨l, Finset.univ, ∅⟩ D := by
  rw [setValid_iff]
  refine ⟨fun p _ => ⟨stabilizes_univ _, fun _ _ b hb => by simp at hb⟩, fun p _ q _ => ?_, ?_⟩
  · exact ⟨fun _ _ => ⟨q.2.1, LCoset.rep_mem _, fun b hb => by simp at hb⟩,
      fun _ _ => ⟨p.2.1, LCoset.rep_mem _, fun b hb => by simp at hb⟩⟩
  · refine hl.imp fun {p q} hne hr => hne ?_
    ext ℓ
    constructor
    · intro hℓ
      obtain ⟨ℓ', hℓ', e⟩ := hr.1 ℓ hℓ
      rwa [Equiv.ext fun b => e b (Finset.mem_union_left _ (Finset.mem_univ b))]
    · intro hℓ
      obtain ⟨ℓ', hℓ', e⟩ := hr.2 ℓ hℓ
      rwa [← Equiv.ext fun b => e b (Finset.mem_union_left _ (Finset.mem_univ b))]

/-- The set of pairs `(Λ, Λ)` relabels exactly as the set of cosets `Λ` (the initial instance of
Theorem 17 has `Θᵢτᵢ = Δᵢρᵢ`). -/
theorem isoBy_set_diag_iff {l l' : List (LCoset N)} {φ : Perm (Fin N)} :
    HFObj.IsoBy φ (.set ((l.map fun c => (c, c)).map setPair))
      (.set ((l'.map fun c => (c, c)).map setPair)) ↔
      HFObj.IsoBy φ (.set (l.map LCoset.obj)) (.set (l'.map LCoset.obj)) := by
  rw [List.map_map, List.map_map, isoBy_set_map_iff, isoBy_set_map_iff]
  simp only [Function.comp_apply, isoBy_setPair_iff, and_self]

end CLSet

end Calls

end ShortestVectorLIP.Algorithm.SW19
