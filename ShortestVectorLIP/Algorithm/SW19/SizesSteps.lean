import ShortestVectorLIP.Algorithm.SW19.SizesInv

/-!
# [SW19]: the sizes of the arguments of one step, and a summary for the word RAM (M9, F8)

At a request satisfying the size invariant `SizeOK N s` (`Algorithm/SW19/SizesInv.lean`), this file
bounds the arguments of the toolkit calls made by one step of the canonical labeling of [SW19]
(arXiv:1806.07466v2), the lengths of the lists the step ranges over, and the number of requests of
the step. Stage W7 multiplies these with the word-RAM costs of the toolkit programs (stages W1,
W2). All bounds are monotone in `N` and `s` and explicit:

* `sizeGens N s = s + (2N)²` (generators of every coset, `Algorithm/SW19/SizesInv.lean`);
* `sizeLen N s = s · 2^{3N}` (`|K|`, `|L|`);
* `sizeSerObj N s = (sizeLen N s + 1) (2 sizeGens N s + 2N + 8) + s`: the tree size of every object
  that a step serializes (directly or as a canonical form `cform`; `length_ser_le`,
  `length_cform_le` turn it into a key length `≤ (M³ + M + 3) · sizeSerObj N s` for degree `M`);
* `sizeCalls N s = 8 (sizeLen N s + s + 1) 2^{2N}`: the number of requests of one step
  (`length_sw19Calls_le`), and a bound on every list length below.

## The toolkit calls of one step and the bounds on their arguments

At a request `r` with `SizeOK N s r` every labeling coset in `r` has at most `sizeGens N s`
generators, every exact request of the step satisfies `SizeOK N s` (`sizeOK_of_mem_sw19Calls`), and
every answer the step reads has at most `sizeGens N s` generators (`SizeOK.answer_gens_le`). With
`M` the degree of `r` (`M = N`, or `2N` for CL_Diag and CL_Point):

* **CL_Point**: one orbit with transversal (`≤ M` points,
  `PermGroup.length_orbitTransversal_le`) and one point stabilizer, on `D.2`.
* **CL_Diag**: `minOrbit`, `half` and one call of `branches` on `D`, with at most `2^{2N}` branches
  of at most `(2N)²` generators (`length_branches_le_two_pow_deg`, `length_branches_snd_le`); one
  canonical form per branch answer, of the object `HFObj.pair (diagEmb A) D.1 D.2`
  (`SizeOK.objSize_diagPair_le`); `minSel` and `merge` on at most `2^{2N}` answers
  (`length_minSel_le`, `length_mergeGens_le_mul`).
* **CL_Int**: `double` on `|doubleGens T D| = |D.2| + |T.2| ≤ 2 sizeGens N s` generators
  (`length_doubleGens`), and the induced generators of one answer (`≤ (2N)²`).
* **CL_Hyper**: `|hyperBaseList| = 2|K|` cosets (`length_hyperBaseList`, one `liftLabel` per
  hyperedge); `minOrbit`, `half` and one call of `branches` on `D` (`≤ 2^N` branches); one canonical
  form per branch answer of `HFObj.pair (hyperEmb x) D.1 D.2` (`SizeOK.objSize_hyperPair_le`); the
  bundles by `Sᵢ ∩ A₁` (`≤ |K|`, `CLHyper.length_hyperBundles_le`), one canonical form per bundle
  answer of `hyperEmb ⟨b, A₂⟩` (`SizeOK.objSize_hyperEmb_le`), and an ordered partition of at most
  `|K|` bundles (`length_ordClasses_le`).
* **CL_Set**: one serialized triple per pair (`SizeOK.objSize_tripleObj_le`) or one serialized image
  `A^{τᵢ}` per pair (`objSize_vsetObj_le`), ordered partitions of at most `|L|` entries; `minOrbit`
  once per pair and once per bundle; in the transitive case one call of `branches` per pair
  (`≤ 2^N` branches each), `|transBr| ≤ |L| 2^N` pairs (`length_transBr_le_mul`), one restriction
  key (`liftRestr` on `≤ sizeGens N s + N²` generators, `length_liftRestr_gens_le`, then `ser` of a
  coset atom, `objSize_liftRestr_obj_le`) per pair of `transBr`, at most `|L| 2^N` classes
  (`length_transBundles_le`), one canonical form of `HFObj.pair (setEmb x) D.1 D.2` per answer
  (`SizeOK.objSize_setPair_le`), `minSel` and `merge` on at most `|L| 2^N` answers; in the
  intransitive cases one restriction key per pair, at most `|L|` bundles (`length_bundles_le`), one
  canonical form per bundle answer of `setEmb ⟨b, A', C'⟩` (`SizeOK.objSize_setEmb_le`), and one
  lifted restriction per bundle.
* **CL_Object**: one canonical form per entry, of tree size `< s` (`SizeOK.objSize_entry_le`), an
  ordered partition of the entries, and one serialized coset atom per answer in each class
  (`objSize_obj_le`).

## Main results

* Tree sizes: `objSize_pair`, `objSize_vsetObj`, `objSize_diagEmb`, `objSize_hyperEdge`,
  `objSize_hyperEmb`, `objSize_setPair`, `objSize_setEmb`, `objSize_tripleObj`,
  `objSize_coset_obj`, and their bounds by `sizeSerObj N s` under `SizeOK`.
* List lengths: `length_branches_le_two_pow_deg`, `length_transBr_le_mul`, `length_transBundles_le`,
  `length_mergeGens_le_mul`, `length_minSel_le`, `length_diagCalls_le_two_pow`,
  `length_hyperCalls_le_two_pow`, and **`length_sw19Calls_le`**: at most `sizeCalls N s` requests
  per step.
* Uniform list bounds: `SizeOK.diag_lists_le`, `SizeOK.hyper_lists_le`, `SizeOK.set_lists_le`,
  `SizeOK.obj_lists_le`: every list a step ranges over (branches, pairs, bundles, classes, answers,
  entries) has at most `sizeCalls N s` entries.
* Answers: `SizeOK.reqGensBound_le`, `SizeOK.answer_gens_le`.
* The bridge to the generic machine of `Algorithm/GenCoroutine.lean` (for stages W6, W7), for a
  coroutine whose requests are among (`sw19Tree_of_execCall`, `sizeOK_of_execCall_top`) or equal to
  (`execNodes_eq_sw19Nodes`, `execNodes_top_le`) the exact requests `sw19Calls`: every executed call
  satisfies `SizeOK N s`, and `execNodes ≤ citedExpPolyBound 84 N s` at the root.
* Closed forms: `sizeSerObj_le_citedExpPolyBound` (`≤ 2^{3N} (3 (s + 1))³` for `N ≤ s`),
  `sizeCalls_le_citedExpPolyBound` (`≤ 2^{5N} (5 (s + 1))⁵`); monotonicity `sizeSerObj_mono`,
  `sizeCalls_mono`.
* **`sw19_sizes_summary`**: for the root `.obj N X (ρ, S)` and every `s ≥ N + hfObjSize X + |S|`,
  the call tree of the fuel recursion with fuel `sw19Fuel N X` has at most
  `citedExpPolyBound 84 N s` nodes, and every node satisfies `SizeOK N s`, makes at most
  `sizeCalls N s` requests, each satisfying `SizeOK N s` and answered (at every fuel) with at most
  `sizeGens N s` generators.
-/

namespace ShortestVectorLIP.Algorithm.SW19

open Equiv CLObj CLSet

/-! ### Tree sizes of the objects that are serialized -/

section ObjSizes

variable {N : ℕ}

/-- The tree size of a coset atom. -/
theorem objSize_coset_obj (C : LCoset N) : Keys.objSize C.obj = C.2.length + 2 := by
  rw [LCoset.obj, Keys.objSize]

/-- The tree size of a set of vertices. -/
theorem objSize_vsetObj (A : Finset (Fin N)) : Keys.objSize (vsetObj A) = A.card + 1 := by
  rw [vsetObj, Keys.objSize, Keys.objListSize_eq_sum, List.map_map]
  have e : (Keys.objSize ∘ HFObj.vertex : Fin N → ℕ) = fun _ => 1 :=
    funext fun v => by rw [Function.comp_apply, Keys.objSize]
  rw [e, sum_map_const_one, length_vertexList]

/-- The tree size of a pair `(X, Δρ)`. -/
theorem objSize_pair (X : HFObj N) (ρ : Perm (Fin N)) (S : List (Perm (Fin N))) :
    Keys.objSize (HFObj.pair X ρ S) = Keys.objSize X + S.length + 3 := by
  simp only [HFObj.pair, Keys.objSize, Keys.objListSize]
  omega

/-- The tree size of the diagonal matching. -/
theorem objSize_diagEmb {n : ℕ} (A : Finset (Fin n)) :
    Keys.objSize (diagEmb A) = 3 * A.card + 1 := by
  rw [diagEmb, Keys.objSize, Keys.objListSize_eq_sum, List.map_map]
  have e : (Keys.objSize ∘ diagPair n : Fin n → ℕ) = fun _ => 3 :=
    funext fun a => by simp [diagPair, Keys.objSize, Keys.objListSize]
  rw [e, sum_map_const_mul, length_vertexList, Nat.mul_comm]

/-- The tree size of a hyperedge. -/
theorem objSize_hyperEdge (p : LCoset N × Finset (Fin N)) :
    Keys.objSize (hyperEdge p) = p.1.2.length + p.2.card + 4 := by
  simp only [hyperEdge, Keys.objSize, Keys.objListSize, objSize_coset_obj, objSize_vsetObj]
  omega

/-- The tree size of a hypergraph instance. -/
theorem objSize_hyperEmb (x : HyperInst N) :
    Keys.objSize (hyperEmb x) =
      (x.K.map fun e => e.1.2.length + e.2.card + 4).sum + x.A.card + 3 := by
  have e : (Keys.objSize ∘ hyperEdge : LCoset N × Finset (Fin N) → ℕ) =
      fun e => e.1.2.length + e.2.card + 4 := funext objSize_hyperEdge
  simp only [hyperEmb, Keys.objSize, Keys.objListSize, objSize_vsetObj]
  rw [Keys.objListSize_eq_sum, List.map_map, e]
  omega

/-- The tree size of a pair of cosets. -/
theorem objSize_setPair (p : LCoset N × LCoset N) :
    Keys.objSize (setPair p) = p.1.2.length + p.2.2.length + 5 := by
  simp only [setPair, Keys.objSize, Keys.objListSize, objSize_coset_obj]
  omega

/-- The tree size of an instance of CL_Set. -/
theorem objSize_setEmb (x : SetInst N) :
    Keys.objSize (setEmb x) =
      (x.L.map fun p => p.1.2.length + p.2.2.length + 5).sum + x.A.card + x.C.card + 4 := by
  have e : (Keys.objSize ∘ setPair : LCoset N × LCoset N → ℕ) =
      fun p => p.1.2.length + p.2.2.length + 5 := funext objSize_setPair
  simp only [setEmb, Keys.objSize, Keys.objListSize, objSize_vsetObj]
  rw [Keys.objListSize_eq_sum, List.map_map, e]
  omega

/-- The tree size of a canonical triple. -/
theorem objSize_tripleObj (A C : Finset (Fin N)) (p : LCoset N × LCoset N) :
    Keys.objSize (tripleObj A C p) = A.card + C.card + p.2.2.length + 5 := by
  simp only [tripleObj, Keys.objSize, Keys.objListSize, objSize_vsetObj, objSize_coset_obj,
    LCoset.relabel, List.length_map, Finset.card_map]
  omega

/-- **The length of a canonical form**: a relabeled object has the same tree size, so its
serialization has at most `(N³ + N + 3) · objSize P` entries. -/
theorem length_cform_le (O : MembershipOracle) (P : HFObj N) (Λ : LCoset N) :
    (cform (ser O) P Λ).length ≤ (N * N * N + N + 3) * Keys.objSize P := by
  unfold cform
  rw [← Keys.objSize_relabelObj Λ.1 P]
  exact length_ser_le O _

end ObjSizes

/-! ### The bounds -/

section Bounds

variable {N s : ℕ}

/-- `N² ≤ sizeGens N s` (pruned generator lists on `Fin N`). -/
theorem mul_self_le_sizeGens (N s : ℕ) : N * N ≤ sizeGens N s :=
  (Nat.mul_le_mul (Nat.le_add_right N N) (Nat.le_add_right N N)).trans (Nat.le_add_left _ _)

/-- `(2N)² ≤ sizeGens N s` (pruned generator lists on `Fin (N + N)`). -/
theorem sq_le_sizeGens (N s : ℕ) : (N + N) * (N + N) ≤ sizeGens N s :=
  Nat.le_add_left _ _

/-- `N ≤ sizeGens N s`. -/
theorem self_le_sizeGens (N s : ℕ) : N ≤ sizeGens N s :=
  (Nat.le_mul_self N).trans (mul_self_le_sizeGens N s)

/-- **The tree size bound of the serialized objects** of one step. -/
def sizeSerObj (N s : ℕ) : ℕ :=
  (sizeLen N s + 1) * (2 * sizeGens N s + 2 * N + 8) + s

/-- **The number of requests of one step** (and a bound on the lists it ranges over). -/
def sizeCalls (N s : ℕ) : ℕ :=
  8 * (sizeLen N s + s + 1) * 2 ^ (N + N)

/-- `s ≤ sizeSerObj N s` (the objects of CL_Object). -/
theorem le_sizeSerObj (N s : ℕ) : s ≤ sizeSerObj N s :=
  Nat.le_add_left _ _

/-- Objects of tree size at most `2 sizeGens N s + 2N + 8` are within `sizeSerObj N s`. -/
theorem le_sizeSerObj_of_le {a : ℕ} (h : a ≤ 2 * sizeGens N s + 2 * N + 8) :
    a ≤ sizeSerObj N s := by
  unfold sizeSerObj
  have : 2 * sizeGens N s + 2 * N + 8 ≤ (sizeLen N s + 1) * (2 * sizeGens N s + 2 * N + 8) :=
    Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  omega

/-- Objects with at most `K ≤ sizeLen N s` entries of tree size at most
`2 sizeGens N s + 2N + 8` each, plus a part of that size, are within `sizeSerObj N s`. -/
theorem le_sizeSerObj_of_le_len {a K : ℕ} (hK : K ≤ sizeLen N s)
    (h : a ≤ K * (2 * sizeGens N s + 2 * N + 8) + (2 * sizeGens N s + 2 * N + 8)) :
    a ≤ sizeSerObj N s := by
  unfold sizeSerObj
  generalize 2 * sizeGens N s + 2 * N + 8 = W at h ⊢
  have : K * W + W ≤ (sizeLen N s + 1) * W := by
    rw [Nat.add_mul, Nat.one_mul]
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hK) _
  omega

/-- `sizeSerObj` is monotone. -/
theorem sizeSerObj_mono {N N' s s' : ℕ} (hN : N ≤ N') (hs : s ≤ s') :
    sizeSerObj N s ≤ sizeSerObj N' s' := by
  unfold sizeSerObj
  have hG := sizeGens_mono hN hs
  have hL := sizeLen_mono hN hs
  exact Nat.add_le_add (Nat.mul_le_mul (by omega) (by omega)) hs

/-- `sizeCalls` is monotone. -/
theorem sizeCalls_mono {N N' s s' : ℕ} (hN : N ≤ N') (hs : s ≤ s') :
    sizeCalls N s ≤ sizeCalls N' s' := by
  unfold sizeCalls
  have hL := sizeLen_mono hN hs
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega))
    (Nat.pow_le_pow_right (by norm_num) (by omega))

/-- The allowed bound of the answers: `reqGensBound r ≤ sizeGens N s` under the invariant. -/
theorem SizeOK.reqGensBound_le {r : Req} (h : SizeOK N s r) : reqGensBound r ≤ sizeGens N s := by
  cases r with
  | point M v D =>
    show M * M ≤ sizeGens N s
    rcases h.1 with hM | hM
    · rw [hM]
      exact mul_self_le_sizeGens N s
    · rw [hM]
      exact sq_le_sizeGens N s
  | diag n A D =>
    show (n + n) * (n + n) ≤ sizeGens N s
    rw [h.1]
    exact sq_le_sizeGens N s
  | int M T D =>
    show (M + M) * (M + M) ≤ sizeGens N s
    rw [h.1]
    exact sq_le_sizeGens N s
  | hyper M x D =>
    show (M + M) * (M + M) ≤ sizeGens N s
    rw [h.1]
    exact sq_le_sizeGens N s
  | set M x D =>
    show (M + M) * (M + M) ≤ sizeGens N s
    rw [h.1]
    exact sq_le_sizeGens N s
  | obj M X D =>
    show (M + M) * (M + M) ≤ sizeGens N s
    rw [h.1]
    exact sq_le_sizeGens N s

/-- **The answer to a request satisfying the invariant** has at most `sizeGens N s` generators,
whenever it satisfies the generator bound (for instance, every answer of the fuel recursion). -/
theorem SizeOK.answer_gens_le {g : Req → Ans} {r : Req} (h : SizeOK N s r) (hg : GensOK g r) :
    ((g r).get r.deg).2.length ≤ sizeGens N s :=
  le_trans hg (max_le h.dGens_le h.reqGensBound_le)

/-! #### The serialized objects -/

/-- CL_Diag: the object of the canonical forms of the transitive case. -/
theorem SizeOK.objSize_diagPair_le {n : ℕ} {A : Finset (Fin n)} {D : LCoset (n + n)}
    (h : SizeOK N s (.diag n A D)) :
    Keys.objSize (HFObj.pair (diagEmb A) D.1 D.2) ≤ sizeSerObj N s := by
  obtain ⟨hn, hD⟩ := h
  have hA : A.card ≤ N := by
    rw [← hn]
    exact (Finset.card_le_univ A).trans_eq (Fintype.card_fin n)
  have hG := self_le_sizeGens N s
  rw [objSize_pair, objSize_diagEmb]
  exact le_sizeSerObj_of_le (by omega)

/-- CL_Hyper: the object of the canonical forms of the transitive case. -/
theorem SizeOK.objSize_hyperPair_le {M : ℕ} {x : HyperInst M} {D : LCoset M}
    (h : SizeOK N s (.hyper M x D)) :
    Keys.objSize (HFObj.pair (hyperEmb x) D.1 D.2) ≤ sizeSerObj N s := by
  obtain ⟨hM, hK, hA, hD, hE⟩ := h.hyper_le
  have hG := self_le_sizeGens N s
  have hsum : (x.K.map fun e => e.1.2.length + e.2.card + 4).sum ≤
      x.K.length * (2 * sizeGens N s + 2 * N + 8) :=
    sum_map_le_mul fun e he => by
      have := hE e he
      omega
  rw [objSize_pair, objSize_hyperEmb]
  exact le_sizeSerObj_of_le_len hK (by omega)

/-- CL_Hyper: the objects of the canonical forms of the bundles (`b` a sublist of `K`). -/
theorem SizeOK.objSize_hyperEmb_le {M : ℕ} {x : HyperInst M} {D : LCoset M}
    (h : SizeOK N s (.hyper M x D)) {b : List (LCoset M × Finset (Fin M))} (hb : b.Sublist x.K)
    (A' : Finset (Fin M)) : Keys.objSize (hyperEmb ⟨b, A'⟩) ≤ sizeSerObj N s := by
  obtain ⟨hM, hK, -, -, hE⟩ := h.hyper_le
  have hG := self_le_sizeGens N s
  have hA' : A'.card ≤ M := (Finset.card_le_univ A').trans_eq (Fintype.card_fin M)
  have hsum : (b.map fun e => e.1.2.length + e.2.card + 4).sum ≤
      b.length * (2 * sizeGens N s + 2 * N + 8) :=
    sum_map_le_mul fun e he => by
      have := hE e (hb.subset he)
      omega
  rw [objSize_hyperEmb]
  exact le_sizeSerObj_of_le_len (hb.length_le.trans hK) (by dsimp only; omega)

/-- CL_Set: the object of the canonical forms of the transitive case. -/
theorem SizeOK.objSize_setPair_le {M : ℕ} {x : SetInst M} {D : LCoset M}
    (h : SizeOK N s (.set M x D)) :
    Keys.objSize (HFObj.pair (setEmb x) D.1 D.2) ≤ sizeSerObj N s := by
  obtain ⟨hM, hL, hA, hC, hD, -, hE⟩ := h.set_le
  have hG := self_le_sizeGens N s
  have hsum : (x.L.map fun p => p.1.2.length + p.2.2.length + 5).sum ≤
      x.L.length * (2 * sizeGens N s + 2 * N + 8) :=
    sum_map_le_mul fun p hp => by
      have := hE p hp
      omega
  rw [objSize_pair, objSize_setEmb]
  exact le_sizeSerObj_of_le_len hL (by omega)

/-- CL_Set: the objects of the canonical forms of the bundles (`b` a sublist of `L`, with any
parameters). -/
theorem SizeOK.objSize_setEmb_le {M : ℕ} {x : SetInst M} {D : LCoset M}
    (h : SizeOK N s (.set M x D)) {b : List (LCoset M × LCoset M)} (hb : b.Sublist x.L)
    (A' C' : Finset (Fin M)) : Keys.objSize (setEmb ⟨b, A', C'⟩) ≤ sizeSerObj N s := by
  obtain ⟨hM, hL, -, -, -, -, hE⟩ := h.set_le
  have hG := self_le_sizeGens N s
  have hA' : A'.card ≤ M := (Finset.card_le_univ A').trans_eq (Fintype.card_fin M)
  have hC' : C'.card ≤ M := (Finset.card_le_univ C').trans_eq (Fintype.card_fin M)
  have hsum : (b.map fun p => p.1.2.length + p.2.2.length + 5).sum ≤
      b.length * (2 * sizeGens N s + 2 * N + 8) :=
    sum_map_le_mul fun p hp => by
      have := hE p (hb.subset hp)
      omega
  rw [objSize_setEmb]
  exact le_sizeSerObj_of_le_len (hb.length_le.trans hL) (by dsimp only; omega)

/-- CL_Set: the serialized canonical triples. -/
theorem SizeOK.objSize_tripleObj_le {M : ℕ} {x : SetInst M} {D : LCoset M}
    (h : SizeOK N s (.set M x D)) {p : LCoset M × LCoset M} (hp : p ∈ x.L) :
    Keys.objSize (tripleObj x.A x.C p) ≤ sizeSerObj N s := by
  obtain ⟨hM, -, hA, hC, -, -, hE⟩ := h.set_le
  have hG := self_le_sizeGens N s
  have := (hE p hp).2
  rw [objSize_tripleObj]
  exact le_sizeSerObj_of_le (by omega)

/-- Sets of vertices of a degree at most `2N` (the images `A^{τᵢ}` of the case `|A| ≤ 1`). -/
theorem objSize_vsetObj_le {M : ℕ} (hM : M ≤ N + N) (A : Finset (Fin M)) :
    Keys.objSize (vsetObj A) ≤ sizeSerObj N s := by
  have hA : A.card ≤ M := (Finset.card_le_univ A).trans_eq (Fintype.card_fin M)
  rw [objSize_vsetObj]
  exact le_sizeSerObj_of_le (by omega)

/-- Coset atoms with at most `sizeGens N s` generators (answers, lifted restrictions). -/
theorem objSize_obj_le {M : ℕ} {C : LCoset M} (hC : C.2.length ≤ sizeGens N s) :
    Keys.objSize C.obj ≤ sizeSerObj N s := by
  rw [objSize_coset_obj]
  exact le_sizeSerObj_of_le (by omega)

/-- The restriction keys of CL_Set serialize lifted restrictions (at most `N²` generators). -/
theorem objSize_liftRestr_obj_le (O : MembershipOracle) {M : ℕ} (hM : M = N) (P : LCoset M)
    (B : Finset (Fin M)) : Keys.objSize (liftRestr O P B).obj ≤ sizeSerObj N s :=
  objSize_obj_le ((length_liftRestr_snd_le O P B).trans
    (by rw [hM]; exact mul_self_le_sizeGens N s))

/-- CL_Object: the entries (whose canonical forms are serialized). -/
theorem SizeOK.objSize_entry_le {M : ℕ} {X : HFObj M} {D : LCoset M}
    (h : SizeOK N s (.obj M X D)) {Y : HFObj M} (hY : Y ∈ objEntries X) :
    Keys.objSize Y ≤ sizeSerObj N s :=
  ((objSize_lt_of_mem_objEntries hY).le.trans h.2.2).trans (le_sizeSerObj N s)

/-! #### List lengths -/

/-- **The number of branches** on `Fin M` is at most `2^M`, without any hypothesis (the orbit of
a set of `M` vertices). -/
theorem length_branches_le_two_pow_deg (O : MembershipOracle) {M : ℕ} (D : LCoset M)
    (B : Finset (Fin M)) : (branches O D B).length ≤ 2 ^ M :=
  (length_branches O D B).trans_le (length_subsetOrbit_le_two_pow _ _)

/-- **The pairs of the transitive case of CL_Set**: at most `|L| 2^N`, without any hypothesis. -/
theorem length_transBr_le_mul (O : MembershipOracle) {M : ℕ} (B : Finset (Fin M))
    (x : SetInst M) : (transBr (branches O) B x).length ≤ x.L.length * 2 ^ M := by
  rw [transBr, List.length_flatMap]
  refine sum_map_le_mul fun p _ => ?_
  simp only [List.length_map]
  exact length_branches_le_two_pow_deg O p.2 B

/-- The classes of the transitive case of CL_Set: at most `|L| 2^N`. -/
theorem length_transBundles_le (O : MembershipOracle) {M : ℕ}
    (half : ∀ {N : ℕ}, LCoset N → Finset (Fin N) → Finset (Fin N)) (x : SetInst M) :
    (transBundles (branches O) half (liftRestr O) (ser O) x).length ≤ x.L.length * 2 ^ M := by
  rw [transBundles]
  exact (length_bundles_le _ _).trans (length_transBr_le_mul O _ x)

/-- The pairs of the transitive case keep the first cosets and have branches (at most `M²`
generators) as second cosets. -/
theorem transBr_gens_le (O : MembershipOracle) {M G : ℕ} {B : Finset (Fin M)} {x : SetInst M}
    (hMM : M * M ≤ G) (hE : ∀ p ∈ x.L, p.1.2.length ≤ G) :
    ∀ e ∈ transBr (branches O) B x, e.1.2.length ≤ G ∧ e.2.2.length ≤ G := by
  intro e he
  obtain ⟨p, hp, c, hc, rfl⟩ := mem_transBr.1 he
  exact ⟨hE p hp, (length_branches_snd_le O p.2 B hc).trans hMM⟩

/-- **The list pruned by `merge`**: at most `|l| (G + 1)` permutations. -/
theorem length_mergeGens_le_mul {M : ℕ} {l : List (LCoset M)} {G : ℕ}
    (h : ∀ c ∈ l, c.2.length ≤ G) : (mergeGens l).length ≤ l.length * (G + 1) :=
  (length_mergeGens_le l).trans (sum_map_le_mul fun c hc => Nat.add_le_add_right (h c hc) 1)

/-- `minSel` keeps a sublist. -/
theorem length_minSel_le {α : Type*} (key : α → List ℕ) (l : List α) :
    (minSel key l).length ≤ l.length :=
  List.length_filter_le _ _

/-- **The self-calls of one step of CL_Diag**: at most `2^{2n} + 2`, without any hypothesis. -/
theorem length_diagCalls_le_two_pow (O : MembershipOracle) {n : ℕ} {diagF : DiagFn n}
    (A : Finset (Fin n)) (D : LCoset (n + n)) :
    (diagCalls (branches O) half minOrbit n diagF A D).length ≤ 2 ^ (n + n) + 2 := by
  unfold diagCalls
  split_ifs
  · simp
  · rw [List.length_map]
    exact (length_branches_le_two_pow_deg O D _).trans (Nat.le_add_right _ _)
  · simp
  · simp

/-- **The self-calls of one step of CL_Hyper**: at most `2^N + 2|K|`, without any hypothesis. -/
theorem length_hyperCalls_le_two_pow (O : MembershipOracle) {M : ℕ} {hyperF : HyperFn M}
    (x : HyperInst M) (D : LCoset M) :
    (hyperCalls (branches O) half minOrbit (ser O) M hyperF x D).length ≤
      2 ^ M + 2 * x.K.length := by
  have h₀ : 1 ≤ 2 ^ M := Nat.one_le_two_pow
  unfold hyperCalls
  split_ifs
  · simp
  · simp
  · rw [List.length_map]
    exact (length_branches_le_two_pow_deg O D _).trans (Nat.le_add_right _ _)
  · unfold hyperIntransCalls
    split_ifs
    · simp only [List.length_cons, List.length_nil]
      omega
    · simp only [List.length_cons, List.length_nil]
      omega
    · rw [List.length_append, List.length_map, CLHyper.length_iterCalls, hyperMixedInsts,
        List.length_map]
      refine le_trans (Nat.add_le_add (CLHyper.length_hyperBundles_le _ _)
        ((length_ordClasses_le _ _).trans (CLHyper.length_hyperBundles_le _ _))) ?_
      omega

/-- `sizeCalls N s`, expanded (for linear arithmetic). -/
theorem sizeCalls_eq (N s : ℕ) : sizeCalls N s =
    8 * (sizeLen N s * 2 ^ (N + N)) + 8 * (s * 2 ^ (N + N)) + 8 * 2 ^ (N + N) := by
  unfold sizeCalls
  ring

/-- **The number of requests of one step** at a request satisfying the invariant, for all answers:
at most `sizeCalls N s`. -/
theorem length_sw19Calls_le (O : MembershipOracle) {r : Req} (h : SizeOK N s r)
    (g : Req → Ans) : (sw19Calls O g r).length ≤ sizeCalls N s := by
  rw [sizeCalls_eq]
  have hQ : 1 ≤ 2 ^ (N + N) := Nat.one_le_two_pow
  have hLQ : sizeLen N s ≤ sizeLen N s * 2 ^ (N + N) := Nat.le_mul_of_pos_right _ hQ
  have hsQ : s ≤ s * 2 ^ (N + N) := Nat.le_mul_of_pos_right _ hQ
  cases r with
  | point M v D => simp [sw19Calls]
  | diag n A D =>
    obtain ⟨hn, -⟩ := h
    have h₁ := length_diagPointCalls_le A D
    have h₂ := length_diagCalls_le_two_pow O (diagF := diagFn g n) A D
    have hnn : 2 ^ (n + n) = 2 ^ (N + N) := by rw [hn]
    simp only [sw19Calls, List.length_append, List.length_map]
    omega
  | int M T D =>
    simp only [sw19Calls, List.length_singleton]
    omega
  | hyper M x D =>
    obtain ⟨hM, -, hK, -⟩ := h
    have h₁ := length_hyperIntCalls_le (liftLabel := liftLabel O) (intF := intFn g M) x D
    have h₂ := length_hyperCalls_le_two_pow O (hyperF := hyperFn g M) x D
    have hP : 2 ^ M ≤ 2 ^ (N + N) := Nat.pow_le_pow_right (by norm_num) (by omega)
    simp only [sw19Calls, List.length_append, List.length_map]
    omega
  | set M x D =>
    obtain ⟨hM, -, hv, hL, -⟩ := h
    have hLlen : x.L.length ≤ sizeLen N s :=
      (Nat.le_mul_of_pos_right _ (by positivity)).trans hL
    have h₁ := length_clIntCalls_le (liftLabel := liftLabel O) (serSpec_ser O) hv
    have h₂ := length_clSetCalls_le (minOrbit := minOrbit) (liftRestr := liftRestr O)
      (setF := setFn g M) (branchesSpec_branches O) halfSpec_half (serSpec_ser O) hv
    have h₃ := (clHyperCalls_sizes (minOrbit := minOrbit) (ser := ser O) (setF := setFn g M)
      (x := x) (D := D)).1
    have hA : x.A.card ≤ N + N :=
      ((Finset.card_le_univ _).trans_eq (Fintype.card_fin M)).trans (by omega)
    have h₄ : x.L.length * 2 ^ x.A.card ≤ sizeLen N s * 2 ^ (N + N) :=
      Nat.mul_le_mul hLlen (Nat.pow_le_pow_right (by norm_num) hA)
    simp only [sw19Calls, List.length_append, List.length_map, length_clIntReqs,
      length_clSetReqs, length_clHyperReqs]
    omega
  | obj M X D =>
    obtain ⟨hM, -, hX⟩ := h
    have h₁ := length_objPointCalls_le X D
    have h₂ := length_objObjCalls X D
    have h₃ := length_objIntCalls_le (objFn g M) (intFn g M) X D
    have h₄ := length_objSetCalls_le (ser := ser O) (objFn g M) (setFn g M) X D
    have h₅ := length_objEntries_lt X
    simp only [sw19Calls, List.length_append, List.length_map]
    omega

/-! #### Uniform bounds on the lists of one step -/

/-- **CL_Diag**: the branches (at most `2^{2n}`), their answers and canonical forms, and the
requests (at most `2^{2n} + 2`) are within `sizeCalls N s`. -/
theorem SizeOK.diag_lists_le {n : ℕ} {A : Finset (Fin n)} {D : LCoset (n + n)}
    (h : SizeOK N s (.diag n A D)) : 2 ^ (n + n) + 2 ≤ sizeCalls N s := by
  obtain ⟨hn, -⟩ := h
  rw [sizeCalls_eq, hn]
  have hQ : 1 ≤ 2 ^ (N + N) := Nat.one_le_two_pow
  omega

/-- **CL_Hyper**: the branches (at most `2^N`), the hyperedges, bundles and classes (at most
`|K|`), and the base list (`2|K|`) are within `sizeCalls N s`. -/
theorem SizeOK.hyper_lists_le {M : ℕ} {x : HyperInst M} {D : LCoset M}
    (h : SizeOK N s (.hyper M x D)) : 2 ^ M + 2 * x.K.length ≤ sizeCalls N s := by
  obtain ⟨hM, -, hK, -⟩ := h
  rw [sizeCalls_eq]
  have hQ : 1 ≤ 2 ^ (N + N) := Nat.one_le_two_pow
  have hP : 2 ^ M ≤ 2 ^ (N + N) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hLQ : sizeLen N s ≤ sizeLen N s * 2 ^ (N + N) := Nat.le_mul_of_pos_right _ hQ
  omega

/-- **CL_Set**: the pairs of `transBr`, the classes, answers and canonical forms of the transitive
case (at most `|L| 2^N`), and the pairs, bundles and classes of the other cases (at most `|L|`)
are within `sizeCalls N s`. -/
theorem SizeOK.set_lists_le {M : ℕ} {x : SetInst M} {D : LCoset M}
    (h : SizeOK N s (.set M x D)) : x.L.length * 2 ^ M + x.L.length ≤ sizeCalls N s := by
  obtain ⟨hM, -, -, hL, -⟩ := h
  have hLlen : x.L.length ≤ sizeLen N s := (Nat.le_mul_of_pos_right _ (by positivity)).trans hL
  rw [sizeCalls_eq]
  have hQ : 1 ≤ 2 ^ (N + N) := Nat.one_le_two_pow
  have h₁ : x.L.length * 2 ^ M ≤ sizeLen N s * 2 ^ (N + N) :=
    Nat.mul_le_mul hLlen (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hLQ : sizeLen N s ≤ sizeLen N s * 2 ^ (N + N) := Nat.le_mul_of_pos_right _ hQ
  omega

/-- **CL_Object**: the entries (and the classes of their ordered partition) are within
`sizeCalls N s`. -/
theorem SizeOK.obj_lists_le {M : ℕ} {X : HFObj M} {D : LCoset M}
    (h : SizeOK N s (.obj M X D)) : (objEntries X).length ≤ sizeCalls N s := by
  have h₁ := length_objEntries_lt X
  have h₂ := h.2.2
  rw [sizeCalls_eq]
  have hQ : 1 ≤ 2 ^ (N + N) := Nat.one_le_two_pow
  have hsQ : s ≤ s * 2 ^ (N + N) := Nat.le_mul_of_pos_right _ hQ
  omega

/-! #### Closed forms -/

/-- **The serialized objects in closed form**: `sizeSerObj N s ≤ 2^{3N} (3 (s + 1))³` for
`N ≤ s`. -/
theorem sizeSerObj_le_citedExpPolyBound (hN : N ≤ s) :
    sizeSerObj N s ≤ WordRAM.citedExpPolyBound 3 N s := by
  unfold sizeSerObj sizeLen sizeGens WordRAM.citedExpPolyBound
  have hP : 1 ≤ 2 ^ (3 * N) := Nat.one_le_two_pow
  generalize 2 ^ (3 * N) = P at hP ⊢
  have hNN : (N + N) * (N + N) ≤ (s + s) * (s + s) := Nat.mul_le_mul (by omega) (by omega)
  have e₁ : (s + s) * (s + s) = 4 * (s * s) := by ring
  have hW : 2 * (s + (N + N) * (N + N)) + 2 * N + 8 ≤ 8 * ((s + 1) * (s + 1)) := by
    have e₂ : (s + 1) * (s + 1) = s * s + 2 * s + 1 := by ring
    omega
  have hsP : s * P + 1 ≤ (s + 1) * P := by
    have : (s + 1) * P = s * P + P := by ring
    omega
  have hs : s ≤ (s + 1) * P * (s + 1) * (s + 1) := by
    have h₁ : s + 1 ≤ (s + 1) * P := Nat.le_mul_of_pos_right _ hP
    have h₂ : (s + 1) * P ≤ (s + 1) * P * (s + 1) := Nat.le_mul_of_pos_right _ (by omega)
    have h₃ : (s + 1) * P * (s + 1) ≤ (s + 1) * P * (s + 1) * (s + 1) :=
      Nat.le_mul_of_pos_right _ (by omega)
    omega
  calc (s * P + 1) * (2 * (s + (N + N) * (N + N)) + 2 * N + 8) + s
      ≤ ((s + 1) * P) * (8 * ((s + 1) * (s + 1))) + (s + 1) * P * (s + 1) * (s + 1) :=
        Nat.add_le_add (Nat.mul_le_mul hsP hW) hs
    _ = 9 * ((s + 1) * P * (s + 1) * (s + 1)) := by ring
    _ ≤ 27 * ((s + 1) * P * (s + 1) * (s + 1)) := Nat.mul_le_mul_right _ (by norm_num)
    _ = P * (3 * (s + 1)) ^ 3 := by ring

/-- **The number of requests in closed form**: `sizeCalls N s ≤ 2^{5N} (5 (s + 1))⁵`. -/
theorem sizeCalls_le_citedExpPolyBound (N s : ℕ) :
    sizeCalls N s ≤ WordRAM.citedExpPolyBound 5 N s := by
  unfold sizeCalls sizeLen WordRAM.citedExpPolyBound
  have hP : 1 ≤ 2 ^ (3 * N) := Nat.one_le_two_pow
  have hsplit : 2 ^ (5 * N) = 2 ^ (3 * N) * 2 ^ (N + N) := by
    rw [← pow_add]
    congr 1
    omega
  rw [hsplit]
  generalize 2 ^ (3 * N) = P at hP ⊢
  generalize 2 ^ (N + N) = Q
  have ha : s * P ≤ (s + 1) * P := Nat.mul_le_mul_right _ (Nat.le_succ s)
  have hb : s + 1 ≤ (s + 1) * P := Nat.le_mul_of_pos_right _ hP
  have h₁ : s * P + s + 1 ≤ 2 * ((s + 1) * P) := by omega
  have hu : 5 ≤ 5 * (s + 1) := by omega
  have h₂ : 5 * (5 * (s + 1)) ≤ (5 * (s + 1)) ^ 2 := by
    rw [sq]
    exact Nat.mul_le_mul_right _ hu
  have h₅ : (5 * (s + 1)) ^ 2 ≤ (5 * (s + 1)) ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h₁₆ : 16 * (s + 1) ≤ (5 * (s + 1)) ^ 5 := by omega
  calc 8 * (s * P + s + 1) * Q ≤ 8 * (2 * ((s + 1) * P)) * Q :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h₁)
    _ = (16 * (s + 1)) * (P * Q) := by ring
    _ ≤ (5 * (s + 1)) ^ 5 * (P * Q) := Nat.mul_le_mul_right _ h₁₆
    _ = P * Q * (5 * (s + 1)) ^ 5 := by ring

end Bounds

/-! ### Summary for the word RAM -/

section Summary

/-- `citedExpPolyBound` is monotone in the size. -/
theorem citedExpPolyBound_mono_size (c k : ℕ) {s s' : ℕ} (h : s ≤ s') :
    WordRAM.citedExpPolyBound c k s ≤ WordRAM.citedExpPolyBound c k s' := by
  unfold WordRAM.citedExpPolyBound
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (by omega)) _)

/-- **Summary of the size facts for the word RAM** (stage W7). For the root request
`.obj N X (ρ, S)` and every `s ≥ N + hfObjSize X + |S|`:

1. the call tree of the fuel recursion with the fuel `sw19Fuel N X` has at most
   `citedExpPolyBound 84 N s` nodes (`sw19Nodes_obj_le`, `potObj_le_citedExpPolyBound`);
2. every node `r'` of it satisfies `SizeOK N s` (degree `≤ 2N`, every coset with at most
   `sizeGens N s ≤ citedExpPolyBound 2 N s` generators, `|K|, |L| ≤ sizeLen N s ≤
   citedExpPolyBound 3 N s`, objects of tree size `≤ s`), makes at most
   `sizeCalls N s ≤ citedExpPolyBound 5 N s` requests for any answers, and for every fuel `k` each
   request of it computed with the answers of the fuel recursion at fuel `k` satisfies
   `SizeOK N s` and is answered with at most `sizeGens N s` generators. -/
theorem sw19_sizes_summary (O : MembershipOracle) {N s : ℕ} (X : HFObj N) (ρ : Perm (Fin N))
    (S : List (Perm (Fin N))) (hs : N + WordRAM.hfObjSize X + S.length ≤ s) :
    sw19Nodes O (sw19Fuel N X) (.obj N X (ρ, S)) ≤ WordRAM.citedExpPolyBound 84 N s ∧
      ∀ k' r', SW19Tree O (sw19Fuel N X) (.obj N X (ρ, S)) k' r' →
        SizeOK N s r' ∧ (∀ g, (sw19Calls O g r').length ≤ sizeCalls N s) ∧
          ∀ k, ∀ t ∈ sw19Calls O (GMachine.fuelRec sw19Ans₀ (sw19Step O) k) r',
            SizeOK N s t ∧
              ((GMachine.fuelRec sw19Ans₀ (sw19Step O) k t).get t.deg).2.length ≤ sizeGens N s := by
  refine ⟨?_, fun k' r' ht => ?_⟩
  · exact (sw19Nodes_obj_le O X (ρ, S)).trans ((potObj_le_citedExpPolyBound X S).trans
      (citedExpPolyBound_mono_size 84 N hs))
  · have hr' : SizeOK N s r' := (sizeOK_of_sw19Tree_top ht).mono hs
    refine ⟨hr', fun g => length_sw19Calls_le O hr' g, fun k t htk => ?_⟩
    have hts := sizeOK_of_mem_sw19Calls_fuelRec O hr' htk
    exact ⟨hts, hts.answer_gens_le (gensOK_fuelRec O k t)⟩

end Summary

/-! ### The bridge to the generic machine (for stages W6, W7) -/

section Exec

variable (O : MembershipOracle) {c : GStepCo Req Req Ans} {Nb : Req → ℕ}

/-- **Executed calls are nodes of the call tree** when the coroutine of the step issues only exact
requests (`hcalls`; stage W6 proves it for its coroutine). -/
theorem sw19Tree_of_execCall
    (hcalls : ∀ (f : Req → Ans) (r t : Req), t ∈ c.callsOf f Nb r → t ∈ sw19Calls O f r)
    {k : ℕ} {r : Req} {k' : ℕ} {r' : Req}
    (h : GMachine.ExecCall c sw19Ans₀ Nb (sw19Step O) k r k' r') : SW19Tree O k r k' r' := by
  induction h with
  | root => exact SW19Tree.root
  | child _ hr ih => exact SW19Tree.child ih (hcalls _ _ _ hr)

/-- **The executed call tree is the call tree** when the coroutine issues exactly the exact
requests: `execNodes = sw19Nodes`. -/
theorem execNodes_eq_sw19Nodes
    (hcalls : ∀ (f : Req → Ans) (r : Req), c.callsOf f Nb r = sw19Calls O f r) :
    ∀ (k : ℕ) (r : Req), GMachine.execNodes c sw19Ans₀ Nb (sw19Step O) k r = sw19Nodes O k r
  | 0, _ => rfl
  | k + 1, r => by
    rw [GMachine.execNodes_succ, hcalls, sw19Nodes]
    congr 1
    exact congrArg List.sum (List.map_congr_left fun t _ => execNodes_eq_sw19Nodes hcalls k t)

/-- **Every executed call of the canonical labeling satisfies the size invariant** of the root,
for a coroutine issuing only exact requests. -/
theorem sizeOK_of_execCall_top
    (hcalls : ∀ (f : Req → Ans) (r t : Req), t ∈ c.callsOf f Nb r → t ∈ sw19Calls O f r)
    {N k k' : ℕ} {X : HFObj N} {ρ : Perm (Fin N)} {S : List (Perm (Fin N))} {r' : Req}
    (h : GMachine.ExecCall c sw19Ans₀ Nb (sw19Step O) k (.obj N X (ρ, S)) k' r') :
    SizeOK N (N + WordRAM.hfObjSize X + S.length) r' :=
  sizeOK_of_sw19Tree_top (sw19Tree_of_execCall O hcalls h)

/-- **The executed call tree of the canonical labeling** with the fuel `sw19Fuel N X` has at most
`citedExpPolyBound 84 N (N + hfObjSize X + |S|)` nodes, for a coroutine issuing exactly the exact
requests. -/
theorem execNodes_top_le
    (hcalls : ∀ (f : Req → Ans) (r : Req), c.callsOf f Nb r = sw19Calls O f r) {N : ℕ}
    (X : HFObj N) (ρ : Perm (Fin N)) (S : List (Perm (Fin N))) :
    GMachine.execNodes c sw19Ans₀ Nb (sw19Step O) (sw19Fuel N X) (.obj N X (ρ, S)) ≤
      WordRAM.citedExpPolyBound 84 N (N + WordRAM.hfObjSize X + S.length) := by
  rw [execNodes_eq_sw19Nodes O hcalls]
  exact (sw19Nodes_obj_le O X (ρ, S)).trans (potObj_le_citedExpPolyBound X S)

end Exec

end ShortestVectorLIP.Algorithm.SW19
