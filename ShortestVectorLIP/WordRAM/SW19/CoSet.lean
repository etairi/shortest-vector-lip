import ShortestVectorLIP.WordRAM.SW19.CoApi
import ShortestVectorLIP.Algorithm.SW19.SizesCalls

/-!
# [SW19, Lemma 15] on the word RAM: CL_Set as a coroutine (M9, W5)

One step of CL_Set (`clSet`, `Algorithm/SW19/CLSet.lean`), as the coroutine of procedure `4` of
the one coroutine of [SW19] (`WordRAM/SW19/CoApi.lean`). It proves no numbered statement of [SW19]
or of the paper.

## Generic loops (`CoSet.iterStep`, `CoSet.collectStep`)

* An **iterated instance** `CL(X₁, …, X_t; Δρ)` (`iterCL`) requests `X₁` with `Δρ`, then each `X_{i+1}`
  with the answer to `X_i`, and returns the last answer: `iterStep mk xs emb i Λ` requests item `i`
  with the allowed coset `Λ` and waits in the state `emb i` (`run_iterStep`, `calls_iterStep`,
  `mem_suspensions_iterStep`).
* A **collection** of answers to a fixed list of requests `rs` (the bundles and branch classes of
  CL_Set, all with `Δρ`), followed by a continuation `k` on the answers: `collectStep rs emb k i acc`
  (`run_collectStep`, `calls_collectStep`, `mem_suspensions_collectStep`).

## The coroutine (`setCo O`)

States (`SetCoSt`): the three iterated loops (`iterInt`, `iterSet`, `iterHyper`: the items and the
index of the item awaited), and the three collections: `trans` (the transitive case: the answers
of the classes so far), `eqMix` (case `1 < s < t`: the answers of the bundles so far) and `ne` (some
`A_{i,1}` differ: the answers of the bundles so far). `setCoStart O` makes the tests of `clSet` in
its order; `setCoResume O` continues. Each answer is requested once: the bundle answers are read
twice by `eqClassInsts` and `neHyperInsts` (key and entry), and `eqClassInstsOf`, `neHyperInstsOf`
compute the same instances from the list of answers (`eqClassInstsOf_map`, `neHyperInstsOf_map`).

## Main results

* `setCo_computes`: `ProcComputes O 4 (setCo O) (setCoBound O)`; `setProc O : ProcCo O 4`.
* `calls_setCo`: **its requests are exactly the Level-F request lists** of stage F8: `clIntReqs`
  (CL_Int), then `clSetReqs` (CL_Set), then `clHyperReqs` (CL_Hyper), computed with the answers
  `f`; `calls_setCo_eq_sw19Calls`: they are `sw19Calls O f (.set N x D)`.
* `mem_suspensions_setCo`: the suspended states of a call (for the cost bounds of stage W7).
* Class lemmas shared with CL_Hyper (`CoSet.ordClasses_map`, `CoSet.bundles_map`,
  `CoSet.bundles_comp_injective`, `CoSet.keyList_eq_sortDedup`).
-/

namespace ShortestVectorLIP.WordRAM.SW19W

open Algorithm Algorithm.SW19 Algorithm.SW19.CLSet

namespace CoSet

/-! ### Ordered partitions and bundles under maps -/

section Classes

variable {α β γ δ : Type*}

/-- **Ordered partitions of a mapped list** are the mapped ordered partitions. -/
theorem ordClasses_map (key : β → List ℕ) (g : α → β) (l : List α) :
    ordClasses key (l.map g) = (ordClasses (key ∘ g) l).map (List.map g) := by
  unfold ordClasses keyList
  rw [List.map_map, List.map_map]
  refine List.map_congr_left fun k _ => ?_
  rw [Function.comp_apply, List.filter_map]
  rfl

/-- **Bundles of a mapped list** are the mapped bundles. -/
theorem bundles_map [DecidableEq γ] (key : β → γ) (g : α → β) (l : List α) :
    bundles key (l.map g) = (bundles (key ∘ g) l).map (List.map g) := by
  unfold bundles
  rw [List.map_map, List.map_map]
  refine List.map_congr_left fun k _ => ?_
  rw [Function.comp_apply, List.filter_map]
  rfl

/-- **Bundles by an injectively encoded key** are the bundles by the key. -/
theorem bundles_comp_injective [DecidableEq γ] [DecidableEq δ] {enc : γ → δ}
    (henc : Function.Injective enc) (key : α → γ) (l : List α) :
    bundles (enc ∘ key) l = bundles key l := by
  unfold bundles
  rw [← List.map_map, List.dedup_map_of_injective henc, List.map_map]
  refine List.map_congr_left fun k _ => ?_
  refine List.filter_congr fun a _ => ?_
  simp only [Function.comp_apply, henc.eq_iff]

/-- **The key list is the sorted list of the distinct keys** (`Keys.sortDedup`). -/
theorem keyList_eq_sortDedup (key : α → List ℕ) (l : List α) :
    keyList key l = Keys.sortDedup (l.map key) := by
  refine (Keys.eq_sortDedup_of ?_ fun s => ?_).symm
  · exact ((pairwise_keyList key l).and (nodup_keyList key l)).imp fun h => lt_of_le_of_ne h.1 h.2
  · rw [mem_keyList, List.mem_map]

/-- Zipping a list with its image. -/
theorem zip_map_self (g : α → β) : ∀ l : List α, l.zip (l.map g) = l.map fun a => (a, g a)
  | [] => rfl
  | a :: l => by rw [List.map_cons, List.zip_cons_cons, zip_map_self g l, List.map_cons]

end Classes

/-! ### Iterated instances -/

section Iter

variable {σ I : Type} {N : ℕ}

/-- **One step of an iterated instance**: the request of item `i` with the allowed coset `Λ`, waiting
in the state `emb i`, or the answer `Λ` after the last item. -/
def iterStep (mk : I → LCoset N → Req) (xs : List I) (emb : ℕ → σ) (i : ℕ) (Λ : LCoset N) :
    GYield σ Req Ans :=
  if h : i < xs.length then .call (mk xs[i] Λ) (emb i) else .done ⟨N, Λ⟩

/-- The answers to the requests `mk y Λ`, read over `Fin N`. -/
def iterFn (f : Req → Ans) (mk : I → LCoset N → Req) : I → LCoset N → LCoset N :=
  fun y Λ => (f (mk y Λ)).get N

variable {mk : I → LCoset N → Req} {xs : List I} {emb : ℕ → σ}
  {res : σ → Ans → GYield σ Req Ans}

/-- **The run of an iterated instance** from item `i`: the iterated answer on the items from `i`
on, within `|xs| - i` requests. -/
theorem run_iterStep (hres : ∀ i a, res (emb i) a = iterStep mk xs emb (i + 1) (a.get N))
    (f : Req → Ans) (k : ℕ) : ∀ (i : ℕ) (Λ : LCoset N), xs.length - i ≤ k →
      GYield.run res f k (iterStep mk xs emb i Λ) =
        some ⟨N, iterCL (iterFn f mk) (xs.drop i) Λ⟩ := by
  induction k with
  | zero =>
    intro i Λ hk
    have h : ¬i < xs.length := by omega
    rw [iterStep, dite_eq_right h, GYield.run_done, List.drop_eq_nil_of_le (by omega), iterCL_nil]
  | succ k ih =>
    intro i Λ hk
    by_cases h : i < xs.length
    · rw [iterStep, dite_eq_left h, GYield.run_succ_call, hres, ih (i + 1) _ (by omega),
        List.drop_eq_getElem_cons h, iterCL_cons]
      rfl
    · rw [iterStep, dite_eq_right h, GYield.run_done, List.drop_eq_nil_of_le (by omega),
        iterCL_nil]

/-- **The requests of an iterated instance** from item `i`. -/
theorem calls_iterStep (hres : ∀ i a, res (emb i) a = iterStep mk xs emb (i + 1) (a.get N))
    (f : Req → Ans) (k : ℕ) : ∀ (i : ℕ) (Λ : LCoset N), xs.length - i ≤ k →
      GYield.calls res f k (iterStep mk xs emb i Λ) =
        (CLHyper.iterCalls (iterFn f mk) (xs.drop i) Λ).map fun p => mk p.1 p.2 := by
  induction k with
  | zero =>
    intro i Λ hk
    have h : ¬i < xs.length := by omega
    rw [iterStep, dite_eq_right h, GYield.calls_done, List.drop_eq_nil_of_le (by omega),
      CLHyper.iterCalls_nil, List.map_nil]
  | succ k ih =>
    intro i Λ hk
    by_cases h : i < xs.length
    · rw [iterStep, dite_eq_left h, GYield.calls_succ_call, hres, ih (i + 1) _ (by omega),
        List.drop_eq_getElem_cons h, CLHyper.iterCalls_cons, List.map_cons]
      rfl
    · rw [iterStep, dite_eq_right h, GYield.calls_done, List.drop_eq_nil_of_le (by omega),
        CLHyper.iterCalls_nil, List.map_nil]

/-- **The suspended states of an iterated instance** from item `i`: waiting for item `j`. -/
theorem mem_suspensions_iterStep (hres : ∀ i a, res (emb i) a = iterStep mk xs emb (i + 1) (a.get N))
    (f : Req → Ans) (k : ℕ) : ∀ (i : ℕ) (Λ : LCoset N) (p : Req × σ),
      p ∈ GYield.suspensions res f k (iterStep mk xs emb i Λ) →
        ∃ j, i ≤ j ∧ j < xs.length ∧ p.2 = emb j := by
  induction k with
  | zero =>
    intro i Λ p hp
    unfold iterStep at hp
    split at hp
    · exact absurd hp (by simp)
    · exact absurd hp (by simp)
  | succ k ih =>
    intro i Λ p hp
    by_cases h : i < xs.length
    · rw [iterStep, dite_eq_left h, GYield.suspensions_succ_call, hres, List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact ⟨i, le_rfl, h, rfl⟩
      · obtain ⟨j, hj, hjl, e⟩ := ih (i + 1) _ p hp
        exact ⟨j, by omega, hjl, e⟩
    · rw [iterStep, dite_eq_right h, GYield.suspensions_done] at hp
      exact absurd hp List.not_mem_nil

end Iter

/-! ### Collections of answers -/

section Collect

variable {σ : Type} {M : ℕ}

/-- **One step of a collection**: the request `rs[i]`, waiting in the state `emb i acc` with the
answers so far `acc` (most recent first), or the continuation on all answers after the last. -/
def collectStep (rs : List Req) (emb : ℕ → List (LCoset M) → σ)
    (k : List (LCoset M) → GYield σ Req Ans) (i : ℕ) (acc : List (LCoset M)) : GYield σ Req Ans :=
  if h : i < rs.length then .call rs[i] (emb i acc) else k acc.reverse

/-- The answer to a request, read over `Fin M`. -/
def ansOf (f : Req → Ans) (M : ℕ) (r : Req) : LCoset M :=
  (f r).get M

variable {rs : List Req} {emb : ℕ → List (LCoset M) → σ} {kf : List (LCoset M) → GYield σ Req Ans}
  {res : σ → Ans → GYield σ Req Ans}

/-- The answers so far, most recent first, after one more answer. -/
theorem ansOf_cons_reverse (f : Req → Ans) {i : ℕ} (hi : i < rs.length) :
    ansOf f M rs[i] :: ((rs.take i).map (ansOf f M)).reverse =
      ((rs.take (i + 1)).map (ansOf f M)).reverse := by
  rw [List.take_succ_eq_append_getElem hi, List.map_append, List.map_singleton,
    List.reverse_append, List.reverse_singleton, List.singleton_append]

/-- **The run of a collection** from request `i`: after the remaining requests, the run of the
continuation on all answers. -/
theorem run_collectStep
    (hres : ∀ i acc a, res (emb i acc) a = collectStep rs emb kf (i + 1) (a.get M :: acc))
    (f : Req → Ans) (e : ℕ) : ∀ (n i : ℕ), rs.length - i = n → i ≤ rs.length →
      GYield.run res f (n + e) (collectStep rs emb kf i ((rs.take i).map (ansOf f M)).reverse) =
        GYield.run res f e (kf (rs.map (ansOf f M))) := by
  intro n
  induction n with
  | zero =>
    intro i hn hi
    have h : ¬i < rs.length := by omega
    rw [collectStep, dite_eq_right h, List.reverse_reverse, List.take_of_length_le (by omega),
      zero_add]
  | succ n ih =>
    intro i hn hi
    have h : i < rs.length := by omega
    rw [collectStep, dite_eq_left h, show n + 1 + e = (n + e) + 1 by omega, GYield.run_succ_call,
      hres]
    have e₁ : (f rs[i]).get M :: ((rs.take i).map (ansOf f M)).reverse =
        ((rs.take (i + 1)).map (ansOf f M)).reverse := ansOf_cons_reverse f h
    rw [e₁]
    exact ih (i + 1) (by omega) (by omega)

/-- **The requests of a collection** from request `i`: the remaining requests, then those of the
continuation on all answers. -/
theorem calls_collectStep
    (hres : ∀ i acc a, res (emb i acc) a = collectStep rs emb kf (i + 1) (a.get M :: acc))
    (f : Req → Ans) (e : ℕ) : ∀ (n i : ℕ), rs.length - i = n → i ≤ rs.length →
      GYield.calls res f (n + e) (collectStep rs emb kf i ((rs.take i).map (ansOf f M)).reverse) =
        rs.drop i ++ GYield.calls res f e (kf (rs.map (ansOf f M))) := by
  intro n
  induction n with
  | zero =>
    intro i hn hi
    have h : ¬i < rs.length := by omega
    rw [collectStep, dite_eq_right h, List.reverse_reverse, List.take_of_length_le (by omega),
      zero_add, List.drop_eq_nil_of_le (by omega), List.nil_append]
  | succ n ih =>
    intro i hn hi
    have h : i < rs.length := by omega
    rw [collectStep, dite_eq_left h, show n + 1 + e = (n + e) + 1 by omega, GYield.calls_succ_call,
      hres, List.drop_eq_getElem_cons h, List.cons_append]
    have e₁ : (f rs[i]).get M :: ((rs.take i).map (ansOf f M)).reverse =
        ((rs.take (i + 1)).map (ansOf f M)).reverse := ansOf_cons_reverse f h
    rw [e₁]
    exact congrArg _ (ih (i + 1) (by omega) (by omega))

/-- **The suspended states of a collection** from request `i`: waiting for request `j` with the
answers before it, or a suspended state of the continuation. -/
theorem mem_suspensions_collectStep
    (hres : ∀ i acc a, res (emb i acc) a = collectStep rs emb kf (i + 1) (a.get M :: acc))
    (f : Req → Ans) (e : ℕ) : ∀ (n i : ℕ), rs.length - i = n → i ≤ rs.length → ∀ p : Req × σ,
      p ∈ GYield.suspensions res f (n + e)
          (collectStep rs emb kf i ((rs.take i).map (ansOf f M)).reverse) →
        (∃ (j : ℕ) (hj : j < rs.length), i ≤ j ∧
            p = (rs[j], emb j ((rs.take j).map (ansOf f M)).reverse)) ∨
          p ∈ GYield.suspensions res f e (kf (rs.map (ansOf f M))) := by
  intro n
  induction n with
  | zero =>
    intro i hn hi p hp
    have h : ¬i < rs.length := by omega
    rw [collectStep, dite_eq_right h, List.reverse_reverse, List.take_of_length_le (by omega),
      zero_add] at hp
    exact Or.inr hp
  | succ n ih =>
    intro i hn hi p hp
    have h : i < rs.length := by omega
    rw [collectStep, dite_eq_left h, show n + 1 + e = (n + e) + 1 by omega,
      GYield.suspensions_succ_call, hres, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact Or.inl ⟨i, h, le_rfl, rfl⟩
    · have e₁ : (f rs[i]).get M :: ((rs.take i).map (ansOf f M)).reverse =
          ((rs.take (i + 1)).map (ansOf f M)).reverse := ansOf_cons_reverse f h
      rw [e₁] at hp
      rcases ih (i + 1) (by omega) (by omega) p hp with ⟨j, hj, hij, e₂⟩ | hp
      · exact Or.inl ⟨j, hj, by omega, e₂⟩
      · exact Or.inr hp

end Collect

/-! ### Request makers -/

/-- The requests of CL_Int over `Fin N`. -/
abbrev intMk (N : ℕ) : LCoset N → LCoset N → Req := fun T D => .int N T D

/-- The requests of CL_Set over `Fin N`. -/
abbrev setMk (N : ℕ) : SetInst N → LCoset N → Req := fun y D => .set N y D

/-- The requests of CL_Hyper over `Fin N`. -/
abbrev hyperMk (N : ℕ) : HyperInst N → LCoset N → Req := fun h D => .hyper N h D

end CoSet

open CoSet

/-! ### The states and the transitions -/

/-- **The states of CL_Set** (first-order data). -/
inductive SetCoSt where
  /-- An iterated instance of CL_Int: the items, waiting for the answer to item `i`. -/
  | iterInt (N : ℕ) (xs : List (LCoset N)) (i : ℕ)
  /-- An iterated instance of CL_Set. -/
  | iterSet (N : ℕ) (ys : List (SetInst N)) (i : ℕ)
  /-- An iterated instance of CL_Hyper. -/
  | iterHyper (N : ℕ) (hs : List (HyperInst N)) (i : ℕ)
  /-- The transitive case at `(x, D)`: the instances of the classes, waiting for class `i`, with the
  answers before it (most recent first). -/
  | trans (N : ℕ) (x : SetInst N) (D : LCoset N) (ys : List (SetInst N)) (i : ℕ)
      (accRev : List (LCoset N))
  /-- The case `1 < s < t` at `(x, D)`: the bundles, waiting for bundle `i`, with the answers before
  it. -/
  | eqMix (N : ℕ) (x : SetInst N) (D : LCoset N) (bs : List (List (LCoset N × LCoset N))) (i : ℕ)
      (accRev : List (LCoset N))
  /-- The case "some `A_{i,1}` differ" at `(x, D)`: the bundles, waiting for bundle `i`, with the
  answers before it. -/
  | ne (N : ℕ) (x : SetInst N) (D : LCoset N) (bs : List (List (LCoset N × LCoset N))) (i : ℕ)
      (accRev : List (LCoset N))

variable (O : MembershipOracle)

/-- **The instances of the case `1 < s < t`** from the bundles and their answers (in order): the
classes of `(b, Π_b)` by the canonical form `(b, A₂, A₁ ∪ C)^{Π_b}`, each with the entries
`(Π_b, Γ_b)`, the focus `A₁` and the parameter `C`. -/
def eqClassInstsOf {N : ℕ} (x : SetInst N) (bs : List (List (LCoset N × LCoset N)))
    (ans : List (LCoset N)) : List (SetInst N) :=
  (ordClasses (fun e : List (LCoset N × LCoset N) × LCoset N =>
      cform (ser O) (setEmb (eqBundleInst minOrbit x e.1)) e.2) (bs.zip ans)).map
    fun cl => ⟨cl.map fun e => (e.2, eqGamma minOrbit (liftRestr O) x e.1), eqA1 minOrbit x, x.C⟩

/-- **The CL_Hyper instances of the case "some `A_{i,1}` differ"** from the bundles and their
answers: the classes of `(b, Π_b)` by the canonical form `(b, A, C)^{Π_b}`, each with the hyperedges
`(Π_b, A_{b,1})` and the focus `V`. -/
def neHyperInstsOf {N : ℕ} (x : SetInst N) (bs : List (List (LCoset N × LCoset N)))
    (ans : List (LCoset N)) : List (HyperInst N) :=
  (ordClasses (fun e : List (LCoset N × LCoset N) × LCoset N =>
      cform (ser O) (setEmb (neInst x e.1)) e.2) (bs.zip ans)).map
    fun cl => ⟨cl.map fun e => (e.2, minOrbit (firstPair e.1).2 x.A), Finset.univ⟩

/-- The end of the transitive case: the merge of the answers of least canonical form. -/
def setTransFin {N : ℕ} (x : SetInst N) (D : LCoset N) (acc : List (LCoset N)) :
    GYield SetCoSt Req Ans :=
  .done ⟨N, merge O (minSel (cform (ser O) (HFObj.pair (setEmb x) D.1 D.2)) acc)⟩

/-- The end of the bundle requests of the case `1 < s < t`: the iterated instance on the classes. -/
def setEqFin {N : ℕ} (x : SetInst N) (D : LCoset N) (bs : List (List (LCoset N × LCoset N)))
    (acc : List (LCoset N)) : GYield SetCoSt Req Ans :=
  iterStep (setMk N) (eqClassInstsOf O x bs acc) (.iterSet N (eqClassInstsOf O x bs acc)) 0 D

/-- The end of the bundle requests of the case "some `A_{i,1}` differ": the iterated CL_Hyper
instance on the classes. -/
def setNeFin {N : ℕ} (x : SetInst N) (D : LCoset N) (bs : List (List (LCoset N × LCoset N)))
    (acc : List (LCoset N)) : GYield SetCoSt Req Ans :=
  iterStep (hyperMk N) (neHyperInstsOf O x bs acc) (.iterHyper N (neHyperInstsOf O x bs acc)) 0 D

/-- **The first transition of CL_Set** on `(x, Δρ)`: the tests of `clSet`, in its order, then the
first request of the case. -/
def setCoStart : Req → GYield SetCoSt Req Ans
  | .set N x D =>
    if x.L.isEmpty = true then
      iterStep (intMk N) [liftLabel O x.A, liftLabel O x.C]
        (.iterInt N [liftLabel O x.A, liftLabel O x.C]) 0 D
    else if x.A.card ≤ 1 then
      iterStep (intMk N) (smallList (ser O) x) (.iterInt N (smallList (ser O) x)) 0 D
    else if 2 ≤ (ordClasses (fun p => ser O (tripleObj x.A x.C p)) x.L).length then
      iterStep (setMk N) (tripleInsts (ser O) x) (.iterSet N (tripleInsts (ser O) x)) 0 D
    else if minOrbit (setHd x).2 x.A = x.A then
      collectStep ((transInsts (branches O) half (liftRestr O) (ser O) x).map fun y => setMk N y D)
        (.trans N x D (transInsts (branches O) half (liftRestr O) (ser O) x))
        (setTransFin O x D) 0 []
    else if x.L.all (fun p => decide (minOrbit p.2 x.A = minOrbit (setHd x).2 x.A)) = true then
      if (eqBundles minOrbit (liftRestr O) (ser O) x).length = x.L.length then
        iterStep (setMk N) [eqInstT minOrbit x] (.iterSet N [eqInstT minOrbit x]) 0 D
      else if (eqBundles minOrbit (liftRestr O) (ser O) x).length = 1 then
        iterStep (setMk N) [eqInstOne minOrbit x] (.iterSet N [eqInstOne minOrbit x]) 0 D
      else
        collectStep ((eqBundles minOrbit (liftRestr O) (ser O) x).map
            fun b => setMk N (eqBundleInst minOrbit x b) D)
          (.eqMix N x D (eqBundles minOrbit (liftRestr O) (ser O) x))
          (setEqFin O x D (eqBundles minOrbit (liftRestr O) (ser O) x)) 0 []
    else
      collectStep ((neBundles minOrbit x).map fun b => setMk N (neInst x b) D)
        (.ne N x D (neBundles minOrbit x)) (setNeFin O x D (neBundles minOrbit x)) 0 []
  | _ => .done sw19Ans₀

/-- **Resuming CL_Set** with the answer `a` to its last request. -/
def setCoResume : SetCoSt → Ans → GYield SetCoSt Req Ans
  | .iterInt N xs i, a => iterStep (intMk N) xs (.iterInt N xs) (i + 1) (a.get N)
  | .iterSet N ys i, a => iterStep (setMk N) ys (.iterSet N ys) (i + 1) (a.get N)
  | .iterHyper N hs i, a => iterStep (hyperMk N) hs (.iterHyper N hs) (i + 1) (a.get N)
  | .trans N x D ys i acc, a =>
    collectStep (ys.map fun y => setMk N y D) (.trans N x D ys) (setTransFin O x D) (i + 1)
      (a.get N :: acc)
  | .eqMix N x D bs i acc, a =>
    collectStep (bs.map fun b => setMk N (eqBundleInst minOrbit x b) D) (.eqMix N x D bs)
      (setEqFin O x D bs) (i + 1) (a.get N :: acc)
  | .ne N x D bs i acc, a =>
    collectStep (bs.map fun b => setMk N (neInst x b) D) (.ne N x D bs) (setNeFin O x D bs)
      (i + 1) (a.get N :: acc)

/-- **CL_Set as a coroutine.** -/
def setCo : GStepCo Req Req Ans where
  σ := SetCoSt
  start := setCoStart O
  resume := setCoResume O

/-- The bound on the requests of one call (a sum over the cases; the bundles bound the classes). -/
def setCoBound : Req → ℕ
  | .set N x _ =>
    2 + (smallList (ser O) x).length + (tripleInsts (ser O) x).length +
      (transInsts (branches O) half (liftRestr O) (ser O) x).length + 1 +
      2 * (eqBundles minOrbit (liftRestr O) (ser O) x).length +
      2 * (neBundles (N := N) minOrbit x).length
  | _ => 0

variable {O}

/-! ### Unfolding -/

section Unfold

variable {N : ℕ}

/-- The first transition on a request of CL_Set. -/
theorem setCoStart_set (x : SetInst N) (D : LCoset N) :
    setCoStart O (.set N x D) =
      if x.L.isEmpty = true then
        iterStep (intMk N) [liftLabel O x.A, liftLabel O x.C]
          (.iterInt N [liftLabel O x.A, liftLabel O x.C]) 0 D
      else if x.A.card ≤ 1 then
        iterStep (intMk N) (smallList (ser O) x) (.iterInt N (smallList (ser O) x)) 0 D
      else if 2 ≤ (ordClasses (fun p => ser O (tripleObj x.A x.C p)) x.L).length then
        iterStep (setMk N) (tripleInsts (ser O) x) (.iterSet N (tripleInsts (ser O) x)) 0 D
      else if minOrbit (setHd x).2 x.A = x.A then
        collectStep ((transInsts (branches O) half (liftRestr O) (ser O) x).map fun y => setMk N y D)
          (.trans N x D (transInsts (branches O) half (liftRestr O) (ser O) x))
          (setTransFin O x D) 0 []
      else if x.L.all (fun p => decide (minOrbit p.2 x.A = minOrbit (setHd x).2 x.A)) = true then
        if (eqBundles minOrbit (liftRestr O) (ser O) x).length = x.L.length then
          iterStep (setMk N) [eqInstT minOrbit x] (.iterSet N [eqInstT minOrbit x]) 0 D
        else if (eqBundles minOrbit (liftRestr O) (ser O) x).length = 1 then
          iterStep (setMk N) [eqInstOne minOrbit x] (.iterSet N [eqInstOne minOrbit x]) 0 D
        else
          collectStep ((eqBundles minOrbit (liftRestr O) (ser O) x).map
              fun b => setMk N (eqBundleInst minOrbit x b) D)
            (.eqMix N x D (eqBundles minOrbit (liftRestr O) (ser O) x))
            (setEqFin O x D (eqBundles minOrbit (liftRestr O) (ser O) x)) 0 []
      else
        collectStep ((neBundles minOrbit x).map fun b => setMk N (neInst x b) D)
          (.ne N x D (neBundles minOrbit x)) (setNeFin O x D (neBundles minOrbit x)) 0 [] :=
  rfl

/-- The step of [SW19] on a request of CL_Set. -/
theorem sw19Step_set (f : Req → Ans) (x : SetInst N) (D : LCoset N) :
    sw19Step O f (.set N x D) =
      ⟨N, clSet (merge O) (branches O) half minOrbit (liftLabel O) (liftRestr O) (ser O) N
        (intFn f N) (hyperFn f N) (setFn f N) x D⟩ :=
  rfl

/-- The bound on a request of CL_Set. -/
theorem setCoBound_set (x : SetInst N) (D : LCoset N) :
    setCoBound O (.set N x D) =
      2 + (smallList (ser O) x).length + (tripleInsts (ser O) x).length +
        (transInsts (branches O) half (liftRestr O) (ser O) x).length + 1 +
        2 * (eqBundles minOrbit (liftRestr O) (ser O) x).length +
        2 * (neBundles (N := N) minOrbit x).length :=
  rfl

/-- The answers of an iterated CL_Int instance are those of CL_Int. -/
theorem iterFn_intMk (f : Req → Ans) : iterFn f (intMk N) = intFn f N :=
  rfl

/-- The answers of an iterated CL_Set instance are those of CL_Set. -/
theorem iterFn_setMk (f : Req → Ans) : iterFn f (setMk N) = setFn f N :=
  rfl

/-- The answers of an iterated CL_Hyper instance are those of CL_Hyper. -/
theorem iterFn_hyperMk (f : Req → Ans) : iterFn f (hyperMk N) = hyperFn f N :=
  rfl

/-- The answers to the class requests of the transitive case. -/
theorem map_ansOf_trans (f : Req → Ans) (ys : List (SetInst N)) (D : LCoset N) :
    (ys.map fun y => setMk N y D).map (ansOf f N) = ys.map fun y => setFn f N y D := by
  rw [List.map_map]
  rfl

/-- The answers to the bundle requests of the case `1 < s < t`. -/
theorem map_ansOf_eq (f : Req → Ans) (x : SetInst N) (D : LCoset N)
    (bs : List (List (LCoset N × LCoset N))) :
    (bs.map fun b => setMk N (eqBundleInst minOrbit x b) D).map (ansOf f N) =
      bs.map fun b => setFn f N (eqBundleInst minOrbit x b) D := by
  rw [List.map_map]
  rfl

/-- The answers to the bundle requests of the case "some `A_{i,1}` differ". -/
theorem map_ansOf_ne (f : Req → Ans) (x : SetInst N) (D : LCoset N)
    (bs : List (List (LCoset N × LCoset N))) :
    (bs.map fun b => setMk N (neInst x b) D).map (ansOf f N) =
      bs.map fun b => setFn f N (neInst x b) D := by
  rw [List.map_map]
  rfl

/-- **The class instances from the bundle answers** are the instances `eqClassInsts` of the step. -/
theorem eqClassInstsOf_map (setF : SetFn N) (x : SetInst N) (D : LCoset N) :
    eqClassInstsOf O x (eqBundles minOrbit (liftRestr O) (ser O) x)
        ((eqBundles minOrbit (liftRestr O) (ser O) x).map
          fun b => setF (eqBundleInst minOrbit x b) D) =
      eqClassInsts minOrbit (liftRestr O) (ser O) setF x D := by
  rw [eqClassInstsOf, zip_map_self, ordClasses_map, List.map_map, eqClassInsts]
  refine List.map_congr_left fun cl _ => ?_
  simp only [Function.comp_apply, List.map_map]
  rfl

/-- **The hypergraph instances from the bundle answers** are the instances `neHyperInsts` of the
step. -/
theorem neHyperInstsOf_map (setF : SetFn N) (x : SetInst N) (D : LCoset N) :
    neHyperInstsOf O x (neBundles minOrbit x)
        ((neBundles minOrbit x).map fun b => setF (neInst x b) D) =
      neHyperInsts minOrbit (ser O) setF x D := by
  rw [neHyperInstsOf, zip_map_self, ordClasses_map, List.map_map, neHyperInsts]
  refine List.map_congr_left fun cl _ => ?_
  simp only [Function.comp_apply, List.map_map]
  rfl

/-- There are at most as many classes as entries. -/
theorem length_eqClassInstsOf_le (x : SetInst N) (bs : List (List (LCoset N × LCoset N)))
    (ans : List (LCoset N)) : (eqClassInstsOf O x bs ans).length ≤ bs.length := by
  rw [eqClassInstsOf, List.length_map]
  exact (length_ordClasses_le _ _).trans (by rw [List.length_zip]; omega)

/-- There are at most as many hypergraph instances as entries. -/
theorem length_neHyperInstsOf_le (x : SetInst N) (bs : List (List (LCoset N × LCoset N)))
    (ans : List (LCoset N)) : (neHyperInstsOf O x bs ans).length ≤ bs.length := by
  rw [neHyperInstsOf, List.length_map]
  exact (length_ordClasses_le _ _).trans (by rw [List.length_zip]; omega)

end Unfold

/-! ### The coroutine computes the step -/

section Computes

variable {N : ℕ}

/-- The resumption of an iterated CL_Int state. -/
theorem setCoResume_iterInt (xs : List (LCoset N)) (i : ℕ) (a : Ans) :
    setCoResume O (.iterInt N xs i) a = iterStep (intMk N) xs (.iterInt N xs) (i + 1) (a.get N) :=
  rfl

/-- The resumption of an iterated CL_Set state. -/
theorem setCoResume_iterSet (ys : List (SetInst N)) (i : ℕ) (a : Ans) :
    setCoResume O (.iterSet N ys i) a = iterStep (setMk N) ys (.iterSet N ys) (i + 1) (a.get N) :=
  rfl

/-- The resumption of an iterated CL_Hyper state. -/
theorem setCoResume_iterHyper (hs : List (HyperInst N)) (i : ℕ) (a : Ans) :
    setCoResume O (.iterHyper N hs i) a =
      iterStep (hyperMk N) hs (.iterHyper N hs) (i + 1) (a.get N) :=
  rfl

/-- The resumption of a state of the transitive case. -/
theorem setCoResume_trans (x : SetInst N) (D : LCoset N) (ys : List (SetInst N)) (i : ℕ)
    (acc : List (LCoset N)) (a : Ans) :
    setCoResume O (.trans N x D ys i acc) a =
      collectStep (ys.map fun y => setMk N y D) (.trans N x D ys) (setTransFin O x D) (i + 1)
        (a.get N :: acc) :=
  rfl

/-- The resumption of a state of the case `1 < s < t`. -/
theorem setCoResume_eqMix (x : SetInst N) (D : LCoset N) (bs : List (List (LCoset N × LCoset N)))
    (i : ℕ) (acc : List (LCoset N)) (a : Ans) :
    setCoResume O (.eqMix N x D bs i acc) a =
      collectStep (bs.map fun b => setMk N (eqBundleInst minOrbit x b) D) (.eqMix N x D bs)
        (setEqFin O x D bs) (i + 1) (a.get N :: acc) :=
  rfl

/-- The resumption of a state of the case "some `A_{i,1}` differ". -/
theorem setCoResume_ne (x : SetInst N) (D : LCoset N) (bs : List (List (LCoset N × LCoset N)))
    (i : ℕ) (acc : List (LCoset N)) (a : Ans) :
    setCoResume O (.ne N x D bs i acc) a =
      collectStep (bs.map fun b => setMk N (neInst x b) D) (.ne N x D bs) (setNeFin O x D bs)
        (i + 1) (a.get N :: acc) :=
  rfl

/-- The run of an iterated CL_Int instance from its first item. -/
theorem run_iterInt (f : Req → Ans) (xs : List (LCoset N)) (D : LCoset N) {k : ℕ}
    (hk : xs.length ≤ k) :
    GYield.run (setCoResume O) f k (iterStep (intMk N) xs (.iterInt N xs) 0 D) =
      some ⟨N, iterCL (intFn f N) xs D⟩ := by
  rw [run_iterStep (fun i a => setCoResume_iterInt xs i a) f k 0 D (by omega), List.drop_zero]
  rfl

/-- The run of an iterated CL_Set instance from its first item. -/
theorem run_iterSet (f : Req → Ans) (ys : List (SetInst N)) (D : LCoset N) {k : ℕ}
    (hk : ys.length ≤ k) :
    GYield.run (setCoResume O) f k (iterStep (setMk N) ys (.iterSet N ys) 0 D) =
      some ⟨N, iterCL (setFn f N) ys D⟩ := by
  rw [run_iterStep (fun i a => setCoResume_iterSet ys i a) f k 0 D (by omega), List.drop_zero]
  rfl

/-- The run of an iterated CL_Hyper instance from its first item. -/
theorem run_iterHyper (f : Req → Ans) (hs : List (HyperInst N)) (D : LCoset N) {k : ℕ}
    (hk : hs.length ≤ k) :
    GYield.run (setCoResume O) f k (iterStep (hyperMk N) hs (.iterHyper N hs) 0 D) =
      some ⟨N, iterCL (hyperFn f N) hs D⟩ := by
  rw [run_iterStep (fun i a => setCoResume_iterHyper hs i a) f k 0 D (by omega), List.drop_zero]
  rfl

/-- **CL_Set computes the step on its requests.** -/
theorem setCo_computes : ProcComputes O 4 (setCo O) (setCoBound O) := by
  intro f r hr
  cases r with
  | set N x D =>
    show GYield.run (setCoResume O) f (setCoBound O (.set N x D)) (setCoStart O (.set N x D)) = _
    rw [sw19Step_set, setCoStart_set, setCoBound_set]
    unfold clSet
    by_cases h0 : x.L.isEmpty = true
    · rw [ite_eq_left h0, ite_eq_left h0, run_iterInt f _ D (by simp; omega)]
      rfl
    rw [ite_eq_right h0, ite_eq_right h0]
    by_cases h1 : x.A.card ≤ 1
    · rw [ite_eq_left h1, ite_eq_left h1, run_iterInt f _ D (by omega)]
      rfl
    rw [ite_eq_right h1, ite_eq_right h1]
    by_cases h2 : 2 ≤ (ordClasses (fun p => ser O (tripleObj x.A x.C p)) x.L).length
    · rw [ite_eq_left h2, ite_eq_left h2, run_iterSet f _ D (by omega)]
      rfl
    rw [ite_eq_right h2, ite_eq_right h2]
    by_cases h3 : minOrbit (setHd x).2 x.A = x.A
    · rw [ite_eq_left h3, ite_eq_left h3]
      set ys := transInsts (branches O) half (liftRestr O) (ser O) x with hys
      obtain ⟨e, he⟩ : ∃ e, 2 + (smallList (ser O) x).length + (tripleInsts (ser O) x).length +
          ys.length + 1 + 2 * (eqBundles minOrbit (liftRestr O) (ser O) x).length +
          2 * (neBundles (N := N) minOrbit x).length =
          ((ys.map fun y => setMk N y D).length - 0) + e :=
        ⟨2 + (smallList (ser O) x).length + (tripleInsts (ser O) x).length + 1 +
          2 * (eqBundles minOrbit (liftRestr O) (ser O) x).length +
          2 * (neBundles (N := N) minOrbit x).length, by rw [List.length_map]; omega⟩
      rw [he]
      have := run_collectStep (rs := ys.map fun y => setMk N y D) (emb := .trans N x D ys)
        (kf := setTransFin O x D) (res := setCoResume O)
        (fun i acc a => setCoResume_trans x D ys i acc a) f e _ 0 rfl (Nat.zero_le _)
      rw [List.take_zero, List.map_nil, List.reverse_nil] at this
      rw [this, setTransFin, GYield.run_done, map_ansOf_trans]
      rfl
    rw [ite_eq_right h3, ite_eq_right h3]
    by_cases h4 : x.L.all (fun p => decide (minOrbit p.2 x.A = minOrbit (setHd x).2 x.A)) = true
    · rw [ite_eq_left h4, ite_eq_left h4]
      unfold eqStep
      set bs := eqBundles minOrbit (liftRestr O) (ser O) x with hbs
      by_cases h5 : bs.length = x.L.length
      · rw [ite_eq_left h5, ite_eq_left h5, run_iterSet f _ D (by simp; omega)]
        rfl
      rw [ite_eq_right h5, ite_eq_right h5]
      by_cases h6 : bs.length = 1
      · rw [ite_eq_left h6, ite_eq_left h6, run_iterSet f _ D (by simp; omega)]
        rfl
      rw [ite_eq_right h6, ite_eq_right h6]
      obtain ⟨e, he, hle⟩ : ∃ e, 2 + (smallList (ser O) x).length + (tripleInsts (ser O) x).length +
          (transInsts (branches O) half (liftRestr O) (ser O) x).length + 1 + 2 * bs.length +
          2 * (neBundles (N := N) minOrbit x).length =
          ((bs.map fun b => setMk N (eqBundleInst minOrbit x b) D).length - 0) + e ∧
          bs.length ≤ e :=
        ⟨2 + (smallList (ser O) x).length + (tripleInsts (ser O) x).length +
          (transInsts (branches O) half (liftRestr O) (ser O) x).length + 1 + bs.length +
          2 * (neBundles (N := N) minOrbit x).length, by rw [List.length_map]; omega, by omega⟩
      rw [he]
      have := run_collectStep (rs := bs.map fun b => setMk N (eqBundleInst minOrbit x b) D)
        (emb := .eqMix N x D bs) (kf := setEqFin O x D bs) (res := setCoResume O)
        (fun i acc a => setCoResume_eqMix x D bs i acc a) f e _ 0 rfl (Nat.zero_le _)
      rw [List.take_zero, List.map_nil, List.reverse_nil] at this
      rw [this, setEqFin, map_ansOf_eq,
        run_iterSet f _ D ((length_eqClassInstsOf_le x bs _).trans hle), hbs,
        eqClassInstsOf_map]
    · rw [ite_eq_right h4, ite_eq_right h4]
      unfold neStep
      set bs := neBundles (N := N) minOrbit x with hbs
      obtain ⟨e, he, hle⟩ : ∃ e, 2 + (smallList (ser O) x).length + (tripleInsts (ser O) x).length +
          (transInsts (branches O) half (liftRestr O) (ser O) x).length + 1 +
          2 * (eqBundles minOrbit (liftRestr O) (ser O) x).length + 2 * bs.length =
          ((bs.map fun b => setMk N (neInst x b) D).length - 0) + e ∧ bs.length ≤ e :=
        ⟨2 + (smallList (ser O) x).length + (tripleInsts (ser O) x).length +
          (transInsts (branches O) half (liftRestr O) (ser O) x).length + 1 +
          2 * (eqBundles minOrbit (liftRestr O) (ser O) x).length + bs.length,
          by rw [List.length_map]; omega, by omega⟩
      rw [he]
      have := run_collectStep (rs := bs.map fun b => setMk N (neInst x b) D)
        (emb := .ne N x D bs) (kf := setNeFin O x D bs) (res := setCoResume O)
        (fun i acc a => setCoResume_ne x D bs i acc a) f e _ 0 rfl (Nat.zero_le _)
      rw [List.take_zero, List.map_nil, List.reverse_nil] at this
      rw [this, setNeFin, map_ansOf_ne,
        run_iterHyper f _ D ((length_neHyperInstsOf_le x bs _).trans hle), hbs,
        neHyperInstsOf_map]
  | point N v D => simp [Req.rank] at hr
  | diag n A D => simp [Req.rank] at hr
  | int N T D => simp [Req.rank] at hr
  | hyper N x D => simp [Req.rank] at hr
  | obj N X D => simp [Req.rank] at hr

/-- **CL_Set as procedure `4`.** -/
def setProc (O : MembershipOracle) : ProcCo O 4 :=
  ⟨setCo O, setCoBound O, setCo_computes⟩

end Computes

/-! ### The requests and the suspended states -/

section Calls

variable {N : ℕ}

/-- The requests of an iterated CL_Int instance from its first item. -/
theorem calls_iterInt (f : Req → Ans) (xs : List (LCoset N)) (D : LCoset N) {k : ℕ}
    (hk : xs.length ≤ k) :
    GYield.calls (setCoResume O) f k (iterStep (intMk N) xs (.iterInt N xs) 0 D) =
      (CLHyper.iterCalls (intFn f N) xs D).map fun r => Req.int N r.1 r.2 := by
  rw [calls_iterStep (fun i a => setCoResume_iterInt xs i a) f k 0 D (by omega), List.drop_zero]
  rfl

/-- The requests of an iterated CL_Set instance from its first item. -/
theorem calls_iterSet (f : Req → Ans) (ys : List (SetInst N)) (D : LCoset N) {k : ℕ}
    (hk : ys.length ≤ k) :
    GYield.calls (setCoResume O) f k (iterStep (setMk N) ys (.iterSet N ys) 0 D) =
      (CLHyper.iterCalls (setFn f N) ys D).map fun r => Req.set N r.1 r.2 := by
  rw [calls_iterStep (fun i a => setCoResume_iterSet ys i a) f k 0 D (by omega), List.drop_zero]
  rfl

/-- The requests of an iterated CL_Hyper instance from its first item. -/
theorem calls_iterHyper (f : Req → Ans) (hs : List (HyperInst N)) (D : LCoset N) {k : ℕ}
    (hk : hs.length ≤ k) :
    GYield.calls (setCoResume O) f k (iterStep (hyperMk N) hs (.iterHyper N hs) 0 D) =
      (CLHyper.iterCalls (hyperFn f N) hs D).map fun r => Req.hyper N r.1 r.2 := by
  rw [calls_iterStep (fun i a => setCoResume_iterHyper hs i a) f k 0 D (by omega),
    List.drop_zero]
  rfl

/-- **The requests of CL_Set are the Level-F request lists** of stage F8: the requests of CL_Int
(`clIntReqs`), then those of CL_Set (`clSetReqs`), then those of CL_Hyper (`clHyperReqs`), computed
with the answers `f`. -/
theorem calls_setCo (f : Req → Ans) (N : ℕ) (x : SetInst N) (D : LCoset N) :
    GYield.calls (setCo O).resume f (setCoBound O (.set N x D)) ((setCo O).start (.set N x D)) =
      (clIntReqs (liftLabel O) (ser O) N (intFn f N) x D).map (fun r => Req.int N r.1 r.2) ++
        ((clSetReqs (branches O) half minOrbit (liftRestr O) (ser O) N (setFn f N) x D).map
          (fun r => Req.set N r.1 r.2) ++
        (clHyperReqs minOrbit (ser O) N (hyperFn f N) (setFn f N) x D).map
          fun r => Req.hyper N r.1 r.2) := by
  show GYield.calls (setCoResume O) f (setCoBound O (.set N x D)) (setCoStart O (.set N x D)) = _
  rw [setCoStart_set, setCoBound_set]
  unfold clIntReqs clSetReqs clHyperReqs clIntCalls clHyperCalls
  by_cases h0 : x.L.isEmpty = true
  · simp only [h0, ↓reduceIte, CLHyper.iterCalls_nil, List.map_nil, List.append_nil]
    exact calls_iterInt f _ D (by simp; omega)
  simp only [h0, Bool.false_eq_true, ↓reduceIte]
  by_cases h1 : x.A.card ≤ 1
  · simp only [h1, ↓reduceIte, CLHyper.iterCalls_nil, List.map_nil, List.append_nil]
    exact calls_iterInt f _ D (by omega)
  simp only [h1, ↓reduceIte, CLHyper.iterCalls_nil, List.map_nil, List.nil_append]
  by_cases h2 : 2 ≤ (ordClasses (fun p => ser O (tripleObj x.A x.C p)) x.L).length
  · simp only [h2, ↓reduceIte, CLHyper.iterCalls_nil, List.map_nil, List.append_nil]
    exact calls_iterSet f _ D (by omega)
  simp only [h2, ↓reduceIte]
  by_cases h3 : minOrbit (setHd x).2 x.A = x.A
  · simp only [h3, ↓reduceIte, CLHyper.iterCalls_nil, List.map_nil, List.append_nil]
    set ys := transInsts (branches O) half (liftRestr O) (ser O) x with hys
    obtain ⟨e, he⟩ : ∃ e, 2 + (smallList (ser O) x).length + (tripleInsts (ser O) x).length +
        ys.length + 1 + 2 * (eqBundles minOrbit (liftRestr O) (ser O) x).length +
        2 * (neBundles (N := N) minOrbit x).length =
        ((ys.map fun y => setMk N y D).length - 0) + e :=
      ⟨2 + (smallList (ser O) x).length + (tripleInsts (ser O) x).length + 1 +
        2 * (eqBundles minOrbit (liftRestr O) (ser O) x).length +
        2 * (neBundles (N := N) minOrbit x).length, by rw [List.length_map]; omega⟩
    rw [he]
    have := calls_collectStep (rs := ys.map fun y => setMk N y D) (emb := .trans N x D ys)
      (kf := setTransFin O x D) (res := setCoResume O)
      (fun i acc a => setCoResume_trans x D ys i acc a) f e _ 0 rfl (Nat.zero_le _)
    rw [List.take_zero, List.map_nil, List.reverse_nil] at this
    rw [this, setTransFin, GYield.calls_done, List.append_nil, List.drop_zero, List.map_map]
    rfl
  simp only [h3, ↓reduceIte]
  by_cases h4 : x.L.all (fun p => decide (minOrbit p.2 x.A = minOrbit (setHd x).2 x.A)) = true
  · simp only [h4, ↓reduceIte, CLHyper.iterCalls_nil, List.map_nil, List.append_nil]
    set bs := eqBundles minOrbit (liftRestr O) (ser O) x with hbs
    by_cases h5 : bs.length = x.L.length
    · simp only [h5, ↓reduceIte]
      exact calls_iterSet f _ D (by simp; omega)
    simp only [h5, ↓reduceIte]
    by_cases h6 : bs.length = 1
    · simp only [h6, ↓reduceIte]
      exact calls_iterSet f _ D (by simp; omega)
    simp only [h6, ↓reduceIte]
    obtain ⟨e, he, hle⟩ : ∃ e, 2 + (smallList (ser O) x).length + (tripleInsts (ser O) x).length +
        (transInsts (branches O) half (liftRestr O) (ser O) x).length + 1 + 2 * bs.length +
        2 * (neBundles (N := N) minOrbit x).length =
        ((bs.map fun b => setMk N (eqBundleInst minOrbit x b) D).length - 0) + e ∧
        bs.length ≤ e :=
      ⟨2 + (smallList (ser O) x).length + (tripleInsts (ser O) x).length +
        (transInsts (branches O) half (liftRestr O) (ser O) x).length + 1 + bs.length +
        2 * (neBundles (N := N) minOrbit x).length, by rw [List.length_map]; omega, by omega⟩
    rw [he]
    have := calls_collectStep (rs := bs.map fun b => setMk N (eqBundleInst minOrbit x b) D)
      (emb := .eqMix N x D bs) (kf := setEqFin O x D bs) (res := setCoResume O)
      (fun i acc a => setCoResume_eqMix x D bs i acc a) f e _ 0 rfl (Nat.zero_le _)
    rw [List.take_zero, List.map_nil, List.reverse_nil] at this
    rw [this, setEqFin, map_ansOf_eq,
      calls_iterSet f _ D ((length_eqClassInstsOf_le x bs _).trans hle), hbs,
      eqClassInstsOf_map, List.drop_zero, List.map_append, List.map_map]
    rfl
  · simp only [h4, Bool.false_eq_true, ↓reduceIte]
    set bs := neBundles (N := N) minOrbit x with hbs
    obtain ⟨e, he, hle⟩ : ∃ e, 2 + (smallList (ser O) x).length + (tripleInsts (ser O) x).length +
        (transInsts (branches O) half (liftRestr O) (ser O) x).length + 1 +
        2 * (eqBundles minOrbit (liftRestr O) (ser O) x).length + 2 * bs.length =
        ((bs.map fun b => setMk N (neInst x b) D).length - 0) + e ∧ bs.length ≤ e :=
      ⟨2 + (smallList (ser O) x).length + (tripleInsts (ser O) x).length +
        (transInsts (branches O) half (liftRestr O) (ser O) x).length + 1 +
        2 * (eqBundles minOrbit (liftRestr O) (ser O) x).length + bs.length,
        by rw [List.length_map]; omega, by omega⟩
    rw [he]
    have := calls_collectStep (rs := bs.map fun b => setMk N (neInst x b) D)
      (emb := .ne N x D bs) (kf := setNeFin O x D bs) (res := setCoResume O)
      (fun i acc a => setCoResume_ne x D bs i acc a) f e _ 0 rfl (Nat.zero_le _)
    rw [List.take_zero, List.map_nil, List.reverse_nil] at this
    rw [this, setNeFin, map_ansOf_ne,
      calls_iterHyper f _ D ((length_neHyperInstsOf_le x bs _).trans hle), hbs,
      neHyperInstsOf_map, List.drop_zero, List.map_map]
    rfl

/-- **The requests of CL_Set are those of `sw19Calls`** (stage F8), so the node inequalities of
stage F8 bound the executed call tree. -/
theorem calls_setCo_eq_sw19Calls (f : Req → Ans) (N : ℕ) (x : SetInst N) (D : LCoset N) :
    GYield.calls (setCo O).resume f (setCoBound O (.set N x D)) ((setCo O).start (.set N x D)) =
      sw19Calls O f (.set N x D) :=
  calls_setCo f N x D

/-- The answers before class `j` of the transitive case. -/
theorem take_map_ansOf_trans (f : Req → Ans) (ys : List (SetInst N)) (D : LCoset N) (j : ℕ) :
    ((ys.map fun y => setMk N y D).take j).map (ansOf f N) =
      (ys.take j).map fun y => setFn f N y D := by
  rw [← List.map_take, List.map_map]
  rfl

/-- The answers before bundle `j` of the case `1 < s < t`. -/
theorem take_map_ansOf_eq (f : Req → Ans) (x : SetInst N) (D : LCoset N)
    (bs : List (List (LCoset N × LCoset N))) (j : ℕ) :
    ((bs.map fun b => setMk N (eqBundleInst minOrbit x b) D).take j).map (ansOf f N) =
      (bs.take j).map fun b => setFn f N (eqBundleInst minOrbit x b) D := by
  rw [← List.map_take, List.map_map]
  rfl

/-- The answers before bundle `j` of the case "some `A_{i,1}` differ". -/
theorem take_map_ansOf_ne (f : Req → Ans) (x : SetInst N) (D : LCoset N)
    (bs : List (List (LCoset N × LCoset N))) (j : ℕ) :
    ((bs.map fun b => setMk N (neInst x b) D).take j).map (ansOf f N) =
      (bs.take j).map fun b => setFn f N (neInst x b) D := by
  rw [← List.map_take, List.map_map]
  rfl

/-- **The suspended states of CL_Set** at `(x, Δρ)`, with the answers `f`: a state of one of the
iterated instances (with its items and an index below their number), or a state of one of the
three collections (with the answers before the request awaited). -/
theorem mem_suspensions_setCo (f : Req → Ans) (N : ℕ) (x : SetInst N) (D : LCoset N)
    (p : Req × SetCoSt)
    (hp : p ∈ GYield.suspensions (setCo O).resume f (setCoBound O (.set N x D))
      ((setCo O).start (.set N x D))) :
    (∃ j, j < 2 ∧ p.2 = .iterInt N [liftLabel O x.A, liftLabel O x.C] j) ∨
    (∃ j, j < (smallList (ser O) x).length ∧ p.2 = .iterInt N (smallList (ser O) x) j) ∨
    (∃ j, j < (tripleInsts (ser O) x).length ∧ p.2 = .iterSet N (tripleInsts (ser O) x) j) ∨
    p.2 = .iterSet N [eqInstT minOrbit x] 0 ∨ p.2 = .iterSet N [eqInstOne minOrbit x] 0 ∨
    (∃ j, j < (eqClassInsts minOrbit (liftRestr O) (ser O) (setFn f N) x D).length ∧
      p.2 = .iterSet N (eqClassInsts minOrbit (liftRestr O) (ser O) (setFn f N) x D) j) ∨
    (∃ j, j < (neHyperInsts minOrbit (ser O) (setFn f N) x D).length ∧
      p.2 = .iterHyper N (neHyperInsts minOrbit (ser O) (setFn f N) x D) j) ∨
    (∃ j, j < (transInsts (branches O) half (liftRestr O) (ser O) x).length ∧
      p.2 = .trans N x D (transInsts (branches O) half (liftRestr O) (ser O) x) j
        (((transInsts (branches O) half (liftRestr O) (ser O) x).take j).map
          fun y => setFn f N y D).reverse) ∨
    (∃ j, j < (eqBundles minOrbit (liftRestr O) (ser O) x).length ∧
      p.2 = .eqMix N x D (eqBundles minOrbit (liftRestr O) (ser O) x) j
        (((eqBundles minOrbit (liftRestr O) (ser O) x).take j).map
          fun b => setFn f N (eqBundleInst minOrbit x b) D).reverse) ∨
    (∃ j, j < (neBundles (N := N) minOrbit x).length ∧
      p.2 = .ne N x D (neBundles minOrbit x) j
        (((neBundles (N := N) minOrbit x).take j).map fun b => setFn f N (neInst x b) D).reverse) := by
  change p ∈ GYield.suspensions (setCoResume O) f (setCoBound O (.set N x D))
    (setCoStart O (.set N x D)) at hp
  rw [setCoStart_set, setCoBound_set] at hp
  by_cases h0 : x.L.isEmpty = true
  · rw [ite_eq_left h0] at hp
    obtain ⟨j, -, hj, e⟩ :=
      mem_suspensions_iterStep (fun i a => setCoResume_iterInt _ i a) f _ 0 D p hp
    exact Or.inl ⟨j, by simpa using hj, e⟩
  rw [ite_eq_right h0] at hp
  by_cases h1 : x.A.card ≤ 1
  · rw [ite_eq_left h1] at hp
    obtain ⟨j, -, hj, e⟩ :=
      mem_suspensions_iterStep (fun i a => setCoResume_iterInt _ i a) f _ 0 D p hp
    exact Or.inr (Or.inl ⟨j, hj, e⟩)
  rw [ite_eq_right h1] at hp
  by_cases h2 : 2 ≤ (ordClasses (fun p => ser O (tripleObj x.A x.C p)) x.L).length
  · rw [ite_eq_left h2] at hp
    obtain ⟨j, -, hj, e⟩ :=
      mem_suspensions_iterStep (fun i a => setCoResume_iterSet _ i a) f _ 0 D p hp
    exact Or.inr (Or.inr (Or.inl ⟨j, hj, e⟩))
  rw [ite_eq_right h2] at hp
  by_cases h3 : minOrbit (setHd x).2 x.A = x.A
  · rw [ite_eq_left h3] at hp
    set ys := transInsts (branches O) half (liftRestr O) (ser O) x with hys
    obtain ⟨e, he⟩ : ∃ e, 2 + (smallList (ser O) x).length + (tripleInsts (ser O) x).length +
        ys.length + 1 + 2 * (eqBundles minOrbit (liftRestr O) (ser O) x).length +
        2 * (neBundles (N := N) minOrbit x).length =
        ((ys.map fun y => setMk N y D).length - 0) + e :=
      ⟨2 + (smallList (ser O) x).length + (tripleInsts (ser O) x).length + 1 +
        2 * (eqBundles minOrbit (liftRestr O) (ser O) x).length +
        2 * (neBundles (N := N) minOrbit x).length, by rw [List.length_map]; omega⟩
    rw [he] at hp
    have := mem_suspensions_collectStep (rs := ys.map fun y => setMk N y D)
      (emb := .trans N x D ys) (kf := setTransFin O x D) (res := setCoResume O)
      (fun i acc a => setCoResume_trans x D ys i acc a) f e _ 0 rfl (Nat.zero_le _)
    rw [List.take_zero, List.map_nil, List.reverse_nil] at this
    rcases this p hp with ⟨j, hj, -, e'⟩ | hp'
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, ?_, ?_⟩)))))))
      · simpa using hj
      · rw [e', take_map_ansOf_trans]
    · rw [setTransFin, GYield.suspensions_done] at hp'
      exact absurd hp' List.not_mem_nil
  rw [ite_eq_right h3] at hp
  by_cases h4 : x.L.all (fun p => decide (minOrbit p.2 x.A = minOrbit (setHd x).2 x.A)) = true
  · rw [ite_eq_left h4] at hp
    set bs := eqBundles minOrbit (liftRestr O) (ser O) x with hbs
    by_cases h5 : bs.length = x.L.length
    · rw [ite_eq_left h5] at hp
      obtain ⟨j, -, hj, e⟩ :=
        mem_suspensions_iterStep (fun i a => setCoResume_iterSet _ i a) f _ 0 D p hp
      have hj0 : j = 0 := by simpa using hj
      subst hj0
      exact Or.inr (Or.inr (Or.inr (Or.inl e)))
    rw [ite_eq_right h5] at hp
    by_cases h6 : bs.length = 1
    · rw [ite_eq_left h6] at hp
      obtain ⟨j, -, hj, e⟩ :=
        mem_suspensions_iterStep (fun i a => setCoResume_iterSet _ i a) f _ 0 D p hp
      have hj0 : j = 0 := by simpa using hj
      subst hj0
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e))))
    rw [ite_eq_right h6] at hp
    obtain ⟨e, he⟩ : ∃ e, 2 + (smallList (ser O) x).length + (tripleInsts (ser O) x).length +
        (transInsts (branches O) half (liftRestr O) (ser O) x).length + 1 + 2 * bs.length +
        2 * (neBundles (N := N) minOrbit x).length =
        ((bs.map fun b => setMk N (eqBundleInst minOrbit x b) D).length - 0) + e :=
      ⟨2 + (smallList (ser O) x).length + (tripleInsts (ser O) x).length +
        (transInsts (branches O) half (liftRestr O) (ser O) x).length + 1 + bs.length +
        2 * (neBundles (N := N) minOrbit x).length, by rw [List.length_map]; omega⟩
    rw [he] at hp
    have := mem_suspensions_collectStep (rs := bs.map fun b => setMk N (eqBundleInst minOrbit x b) D)
      (emb := .eqMix N x D bs) (kf := setEqFin O x D bs) (res := setCoResume O)
      (fun i acc a => setCoResume_eqMix x D bs i acc a) f e _ 0 rfl (Nat.zero_le _)
    rw [List.take_zero, List.map_nil, List.reverse_nil] at this
    rcases this p hp with ⟨j, hj, -, e'⟩ | hp'
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl ⟨j, ?_, ?_⟩))))))))
      · simpa using hj
      · rw [e', take_map_ansOf_eq]
    · rw [setEqFin, map_ansOf_eq, hbs, eqClassInstsOf_map] at hp'
      obtain ⟨j, -, hj, e'⟩ :=
        mem_suspensions_iterStep (fun i a => setCoResume_iterSet _ i a) f _ 0 D p hp'
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, hj, e'⟩)))))
  · rw [ite_eq_right h4] at hp
    set bs := neBundles (N := N) minOrbit x with hbs
    obtain ⟨e, he⟩ : ∃ e, 2 + (smallList (ser O) x).length + (tripleInsts (ser O) x).length +
        (transInsts (branches O) half (liftRestr O) (ser O) x).length + 1 +
        2 * (eqBundles minOrbit (liftRestr O) (ser O) x).length + 2 * bs.length =
        ((bs.map fun b => setMk N (neInst x b) D).length - 0) + e :=
      ⟨2 + (smallList (ser O) x).length + (tripleInsts (ser O) x).length +
        (transInsts (branches O) half (liftRestr O) (ser O) x).length + 1 +
        2 * (eqBundles minOrbit (liftRestr O) (ser O) x).length + bs.length,
        by rw [List.length_map]; omega⟩
    rw [he] at hp
    have := mem_suspensions_collectStep (rs := bs.map fun b => setMk N (neInst x b) D)
      (emb := .ne N x D bs) (kf := setNeFin O x D bs) (res := setCoResume O)
      (fun i acc a => setCoResume_ne x D bs i acc a) f e _ 0 rfl (Nat.zero_le _)
    rw [List.take_zero, List.map_nil, List.reverse_nil] at this
    rcases this p hp with ⟨j, hj, -, e'⟩ | hp'
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr ⟨j, ?_, ?_⟩))))))))
      · simpa using hj
      · rw [e', take_map_ansOf_ne]
    · rw [setNeFin, map_ansOf_ne, hbs, neHyperInstsOf_map] at hp'
      obtain ⟨j, -, hj, e'⟩ :=
        mem_suspensions_iterStep (fun i a => setCoResume_iterHyper _ i a) f _ 0 D p hp'
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, hj, e'⟩))))))

end Calls

end ShortestVectorLIP.WordRAM.SW19W
