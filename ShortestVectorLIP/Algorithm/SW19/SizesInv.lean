import ShortestVectorLIP.Algorithm.SW19.SizesCalls
import ShortestVectorLIP.Algorithm.CanonSW19

/-!
# [SW19]: the global size invariant of the call tree (M9, F8)

Every request in the call tree of the canonical labeling of [SW19] (arXiv:1806.07466v2,
Theorem 17), started at `.obj N X (ρ, S)`, has its sizes bounded by explicit functions of `N` and
`s = N + hfObjSize X + |S|`, single exponential in `N` and polynomial in `s`:

* the degree is `N` or `2N` (CL_Int doubles the ground set for CL_Diag and CL_Point);
* every labeling coset in a request (the allowed coset, the cosets of `K` and `L`, the coset of
  CL_Int) has at most `sizeGens N s = s + (2N)²` generators;
* `|K| ≤ sizeLen N s = s · 2^{3N}` for CL_Hyper and `|L| ≤ sizeLen N s` for CL_Set (the foci and
  the other sets are subsets of a ground set of size `N`);
* the objects of CL_Object have tree size at most `s`.

## The invariant

`SizeOK N s r` states these bounds for one request, and for CL_Set the validity of the instance
and the **halving potential** of plan §6, E8: `|L| · 2^{3 a} ≤ s · 2^{3N}` with `a = orbMax x` the
largest orbit of the groups `Θᵢ` within the focus. `|L|` grows only in the transitive steps, by at
most `2^{|A|}`, and there `a = |A| ≥ 2` drops to at most `⌈|A|/2⌉` (`clSetCalls_sizes`); since
`|A| + 3⌈|A|/2⌉ ≤ 3|A|` for `|A| ≥ 2`, the product never grows (`clSetCalls_lenOrb_le`). The
generator counts are preserved because every new coset is pruned (at most `(2N)²` generators) or
an answer, which has at most `max |D'.2| (2N)²` generators for its allowed coset `D'`
(`GensOK`; `fuelRec_sw19Step_gens_le`), and the allowed cosets of the requests of a step are its
own allowed coset or answers to its earlier requests (`iterCalls_gens_le`).

## Main results

* (a) `sizeOK_top`: the root request `.obj N X (ρ, S)` satisfies
  `SizeOK N (N + hfObjSize X + |S|)` (and `sizeOK_root` with `Keys.objSize`).
* (b) `sizeOK_of_mem_sw19Calls`: every exact request of the step at a request satisfying
  `SizeOK N s` satisfies it, for all answers with the generator bound `GensOK` at these requests;
  in particular for the answers of the fuel recursion at every fuel
  (`sizeOK_of_mem_sw19Calls_fuelRec`) and for the correct answers at a valid request
  (`sizeOK_of_mem_sw19Calls_fix`).
* The call tree: `SW19Tree O k r k' r'` (the nodes of the call tree of the fuel recursion, as
  `GMachine.ExecCall` for a coroutine issuing `sw19Calls`), `SW19Tree.sizeOK`, and
  `sizeOK_of_sw19Tree_top`: **every node of the call tree of the canonical labeling satisfies
  `SizeOK N (N + hfObjSize X + |S|)`**.
* (c) explicit bounds: `SizeOK.deg_le`, `SizeOK.dGens_le`, `SizeOK.int_le`, `SizeOK.hyper_le`,
  `SizeOK.set_le`, `SizeOK.obj_le`, monotonicity `SizeOK.mono`, and the closed forms
  `sizeGens_le_citedExpPolyBound` (`≤ 2^{2N} (2 (s + 1))²` for `N ≤ s`) and
  `sizeLen_le_citedExpPolyBound` (`≤ 2^{3N} (3 (s + 1))³`).
-/

namespace ShortestVectorLIP.Algorithm.SW19

open Equiv CLObj CLSet

/-! ### Generators along iterated instances -/

section Iter

variable {N : ℕ} {I : Type*}

/-- **The allowed cosets of an iterated instance** have at most `G` generators if the initial coset
has and every request with at most `G` generators in its allowed coset is answered with at most `G`
generators. -/
theorem iterCalls_gens_le {f : I → LCoset N → LCoset N} {G : ℕ} :
    ∀ (xs : List I) (D : LCoset N), D.2.length ≤ G →
      (∀ r ∈ CLHyper.iterCalls f xs D, r.2.2.length ≤ G → (f r.1 r.2).2.length ≤ G) →
      ∀ r ∈ CLHyper.iterCalls f xs D, r.2.2.length ≤ G
  | [], _, _, _, r, hr => absurd hr List.not_mem_nil
  | x :: xs, D, hD, hf, r, hr => by
    rw [CLHyper.iterCalls_cons] at hf hr
    rcases List.mem_cons.1 hr with rfl | hr
    · exact hD
    · exact iterCalls_gens_le xs (f x D) (hf (x, D) List.mem_cons_self hD)
        (fun r' hr' => hf r' (List.mem_cons_of_mem _ hr')) r hr

end Iter

/-! ### The generator bound of answers -/

/-- **The generator bound of an answer** at `t`: read at the degree of `t`, the answer has at most
`max |D.2| (reqGensBound t)` generators, `D` the allowed coset of `t`. The answers of the fuel
recursion satisfy it at every request and every fuel (`gensOK_fuelRec`), the correct answers at
every valid request (`gensOK_sw19Fix`). -/
def GensOK (g : Req → Ans) (t : Req) : Prop :=
  ((g t).get t.deg).2.length ≤ max (reqDGens t) (reqGensBound t)

/-- The answers of the fuel recursion satisfy the generator bound, at every fuel. -/
theorem gensOK_fuelRec (O : MembershipOracle) (k : ℕ) (t : Req) :
    GensOK (GMachine.fuelRec sw19Ans₀ (sw19Step O) k) t :=
  fuelRec_sw19Step_gens_le O k t

/-- The correct answers satisfy the generator bound at every valid request. -/
theorem gensOK_sw19Fix (O : MembershipOracle) {t : Req} (ht : reqValid t) :
    GensOK (sw19Fix O) t := by
  have h := fuelRec_sw19Step_gens_le O (reqPot t + 1) t
  rwa [fuelRec_sw19Step O (reqPot t + 1) t ht (Nat.lt_succ_self _)] at h

/-! ### The invariant -/

/-- **The bound on generator counts**: `s + (2N)²`. -/
def sizeGens (N s : ℕ) : ℕ :=
  s + (N + N) * (N + N)

/-- **The bound on `|K|` and `|L|`**: `s · 2^{3N}`. -/
def sizeLen (N s : ℕ) : ℕ :=
  s * 2 ^ (3 * N)

/-- **The size invariant** of a request of the call tree below `.obj N X (ρ, S)`, for
`s ≥ N + hfObjSize X + |S|`: the degree is `N` (`2N` for CL_Diag and possibly CL_Point), every
labeling coset has at most `sizeGens N s` generators, `|K| ≤ sizeLen N s` (CL_Hyper), the instance
is valid and `|L| · 2^{3 orbMax x} ≤ sizeLen N s` (CL_Set, the halving potential of plan §6, E8),
and the object has tree size at most `s` (CL_Object). -/
def SizeOK (N s : ℕ) : Req → Prop
  | .point M _ D => (M = N ∨ M = N + N) ∧ D.2.length ≤ sizeGens N s
  | .diag n _ D => n = N ∧ D.2.length ≤ sizeGens N s
  | .int M T D => M = N ∧ T.2.length ≤ sizeGens N s ∧ D.2.length ≤ sizeGens N s
  | .hyper M x D => M = N ∧ D.2.length ≤ sizeGens N s ∧ x.K.length ≤ sizeLen N s ∧
      ∀ e ∈ x.K, e.1.2.length ≤ sizeGens N s
  | .set M x D => M = N ∧ D.2.length ≤ sizeGens N s ∧ setValid x D ∧
      x.L.length * 2 ^ (3 * orbMax x) ≤ sizeLen N s ∧
      ∀ p ∈ x.L, p.1.2.length ≤ sizeGens N s ∧ p.2.2.length ≤ sizeGens N s
  | .obj M X D => M = N ∧ D.2.length ≤ sizeGens N s ∧ Keys.objSize X ≤ s

/-! ### Small facts -/

section Facts

variable {N : ℕ}

/-- The entries of an object are smaller. -/
theorem objSize_lt_of_mem_objEntries {X Y : HFObj N} (h : Y ∈ objEntries X) :
    Keys.objSize Y < Keys.objSize X := by
  cases X with
  | vertex v => exact absurd h List.not_mem_nil
  | coset ρ S => exact absurd h List.not_mem_nil
  | tuple l =>
    have := List.le_sum_of_mem (List.mem_map_of_mem (f := Keys.objSize) h)
    rw [Keys.objSize, Keys.objListSize_eq_sum]
    exact Nat.lt_succ_of_le this
  | set l =>
    have := List.le_sum_of_mem (List.mem_map_of_mem (f := Keys.objSize) h)
    rw [Keys.objSize, Keys.objListSize_eq_sum]
    exact Nat.lt_succ_of_le this

/-- An object has fewer entries than its tree size. -/
theorem length_objEntries_lt (X : HFObj N) : (objEntries X).length < Keys.objSize X := by
  cases X with
  | vertex v => simp [objEntries, Keys.objSize]
  | coset ρ S => simp [objEntries, Keys.objSize]
  | tuple l =>
    show l.length < Keys.objSize (.tuple l)
    rw [Keys.objSize]
    exact Nat.lt_succ_of_le (listLength_le_objListSize l)
  | set l =>
    show l.length < Keys.objSize (.set l)
    rw [Keys.objSize]
    exact Nat.lt_succ_of_le (listLength_le_objListSize l)

/-- The largest orbit within the focus is at most the size of the ground set. -/
theorem orbMax_le_ground (x : SetInst N) : orbMax x ≤ N :=
  orbMax_le fun p _ => maxOrbit_le fun v _ =>
    (Finset.card_le_univ (orbitSet p.2.group v)).trans_eq (Fintype.card_fin N)

/-- The call of CL_Point made by CL_Diag has the allowed coset of the step. -/
theorem diagPointCalls_snd {n : ℕ} {A : Finset (Fin n)} {D : LCoset (n + n)}
    {q : Fin (n + n) × LCoset (n + n)} (hq : q ∈ diagPointCalls n A D) : q.2 = D := by
  unfold diagPointCalls at hq
  split_ifs at hq
  · rw [List.mem_singleton] at hq
    rw [hq]
  · exact absurd hq List.not_mem_nil
  · exact absurd hq List.not_mem_nil

/-- The call of CL_Point made by CL_Object has the allowed coset of the step. -/
theorem objPointCalls_snd {X : HFObj N} {D : LCoset N} {q : Fin N × LCoset N}
    (hq : q ∈ objPointCalls X D) : q.2 = D := by
  cases X with
  | vertex v =>
    simp only [objPointCalls, List.mem_singleton] at hq
    rw [hq]
  | coset ρ S => simp [objPointCalls] at hq
  | tuple l => simp [objPointCalls] at hq
  | set l => simp [objPointCalls] at hq

/-- A step of CL_Set calls CL_Set only on a focus of size at least two. -/
theorem two_le_card_of_mem_clSetCalls
    {branches : ∀ {N : ℕ}, LCoset N → Finset (Fin N) → List (LCoset N)}
    {half : ∀ {N : ℕ}, LCoset N → Finset (Fin N) → Finset (Fin N)}
    {minOrbit : ∀ {N : ℕ}, LCoset N → Finset (Fin N) → Finset (Fin N)}
    {liftRestr : ∀ {N : ℕ}, LCoset N → Finset (Fin N) → LCoset N}
    {ser : ∀ {N : ℕ}, HFObj N → List ℕ} {setF : SetFn N} {x : SetInst N} {D : LCoset N}
    {y : SetInst N} (hy : y ∈ clSetCalls branches half minOrbit liftRestr ser N setF x D) :
    2 ≤ x.A.card := by
  unfold clSetCalls at hy
  split_ifs at hy
  · exact absurd hy List.not_mem_nil
  · exact absurd hy List.not_mem_nil
  all_goals omega

end Facts

/-! ### The cosets of the requests of one step -/

section Cosets

variable {N : ℕ} {branches : ∀ {N : ℕ}, LCoset N → Finset (Fin N) → List (LCoset N)}
  {half : ∀ {N : ℕ}, LCoset N → Finset (Fin N) → Finset (Fin N)}
  {minOrbit : ∀ {N : ℕ}, LCoset N → Finset (Fin N) → Finset (Fin N)}
  {liftLabel : ∀ {N : ℕ}, Finset (Fin N) → LCoset N}
  {liftRestr : ∀ {N : ℕ}, LCoset N → Finset (Fin N) → LCoset N}
  {ser : ∀ {N : ℕ}, HFObj N → List ℕ}

/-- **The allowed cosets of the self-calls of CL_Diag**: `Δρ`, a branch of `Δρ`, or the answer to
the first intransitive request. -/
theorem diagCalls_cosets {n : ℕ} {diagF : DiagFn n} {A : Finset (Fin n)} {D : LCoset (n + n)}
    {r : Finset (Fin n) × LCoset (n + n)} (hr : r ∈ diagCalls branches half minOrbit n diagF A D) :
    r.2 = D ∨ r.2 ∈ branches D (half D (liftV A)) ∨
      ((diagOrbit minOrbit A D, D) ∈ diagCalls branches half minOrbit n diagF A D ∧
        r.2 = diagF (diagOrbit minOrbit A D) D) := by
  by_cases hA : A.Nonempty
  · by_cases h1 : A.card = 1
    · rw [diagCalls_of_card_eq_one hA h1] at hr
      exact absurd hr List.not_mem_nil
    · by_cases ht : minOrbit D (liftV A) = liftV A
      · rw [diagCalls_of_transitive hA h1 ht] at hr
        obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hr
        exact Or.inr (Or.inl hc)
      · have hmem : (diagOrbit minOrbit A D, D) ∈ diagCalls branches half minOrbit n diagF A D := by
          rw [diagCalls_of_intransitive hA h1 ht]
          exact List.mem_cons_self
        rw [diagCalls_of_intransitive hA h1 ht] at hr
        rcases List.mem_cons.1 hr with rfl | hr
        · exact Or.inl rfl
        · rw [List.mem_singleton] at hr
          subst hr
          exact Or.inr (Or.inr ⟨hmem, rfl⟩)
  · rw [diagCalls_of_not_nonempty hA] at hr
    exact absurd hr List.not_mem_nil

/-- **The sizes of the self-calls of CL_Hyper** (without validity): the allowed cosets and the
cosets of the hyperedges have at most `G` generators and there are at most `Lm` hyperedges, if this
holds at the step, the branches have at most `G` generators, and answers keep the bound `G`. -/
theorem hyperCalls_sizeBounds {hyperF : HyperFn N} {x : HyperInst N} {D : LCoset N} {G Lm : ℕ}
    (hbr : ∀ c ∈ branches D (half D x.A), c.2.length ≤ G) (hD : D.2.length ≤ G)
    (hK : x.K.length ≤ Lm) (hE : ∀ e ∈ x.K, e.1.2.length ≤ G)
    (hans : ∀ r ∈ hyperCalls branches half minOrbit ser N hyperF x D, r.2.2.length ≤ G →
      (hyperF r.1 r.2).2.length ≤ G) :
    ∀ r ∈ hyperCalls branches half minOrbit ser N hyperF x D,
      r.2.2.length ≤ G ∧ r.1.K.length ≤ Lm ∧ ∀ e ∈ r.1.K, e.1.2.length ≤ G := by
  unfold hyperCalls at hans ⊢
  split_ifs at hans ⊢
  · intro r hr
    exact absurd hr List.not_mem_nil
  · intro r hr
    exact absurd hr List.not_mem_nil
  · intro r hr
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hr
    exact ⟨hbr c hc, hK, hE⟩
  · unfold hyperIntransCalls at hans ⊢
    split_ifs at hans ⊢
    · intro r hr
      rw [List.mem_singleton] at hr
      subst hr
      exact ⟨hD, hK, hE⟩
    · intro r hr
      rw [List.mem_singleton] at hr
      subst hr
      exact ⟨hD, hK, hE⟩
    · rintro ⟨y, D'⟩ hr
      rcases List.mem_append.1 hr with hr | hr
      · obtain ⟨b, hb, he⟩ := List.mem_map.1 hr
        cases he
        have hsub := CLHyper.sublist_of_mem_hyperBundles hb
        exact ⟨hD, hsub.length_le.trans hK, fun e he => hE e (hsub.subset he)⟩
      · refine ⟨iterCalls_gens_le _ D hD (fun r' hr' => hans r' (List.mem_append_right _ hr'))
          (y, D') hr, ?_⟩
        have hy := CLHyper.fst_mem_of_mem_iterCalls hr
        unfold hyperMixedInsts at hy
        obtain ⟨cl, hcl, rfl⟩ := List.mem_map.1 hy
        refine ⟨?_, fun e he => ?_⟩
        · show (cl.map _).length ≤ Lm
          rw [List.length_map]
          obtain ⟨k, -, rfl⟩ := mem_ordClasses_iff.1 hcl
          exact ((List.length_filter_le _ _).trans (CLHyper.length_hyperBundles_le _ _)).trans hK
        · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 he
          have hb' := mem_of_mem_ordClasses hcl hb
          exact hans (⟨b, x.A \ minOrbit D x.A⟩, D)
            (List.mem_append_left _ (List.mem_map_of_mem hb')) hD

/-- **The calls of CL_Int made by CL_Hyper** have at most `G` generators in both cosets. -/
theorem hyperIntCalls_gens_le {intF : IntFn N} {x : HyperInst N} {D : LCoset N} {G : ℕ}
    (hll : ∀ S : Finset (Fin N), (liftLabel S).2.length ≤ G) (hD : D.2.length ≤ G)
    (hE : ∀ e ∈ x.K, e.1.2.length ≤ G)
    (hans : ∀ r ∈ hyperIntCalls liftLabel N intF x D, r.2.2.length ≤ G →
      (intF r.1 r.2).2.length ≤ G) :
    ∀ r ∈ hyperIntCalls liftLabel N intF x D, r.1.2.length ≤ G ∧ r.2.2.length ≤ G := by
  intro r hr
  obtain ⟨⟨p, hp, h⟩, -⟩ := hyperIntCalls_provenance r hr
  refine ⟨?_, ?_⟩
  · rcases h with h | h
    · rw [h]
      exact hE p hp
    · rw [h]
      exact hll _
  · unfold hyperIntCalls at hans hr
    split_ifs at hans hr
    · exact absurd hr List.not_mem_nil
    · exact iterCalls_gens_le _ D hD hans r hr
    · exact absurd hr List.not_mem_nil

/-- **The cosets of the requests of CL_Set made by CL_Set** have at most `G` generators. -/
theorem clSetReqs_gens_le {setF : SetFn N} {x : SetInst N} {D : LCoset N} {G : ℕ}
    (hbr : ∀ p ∈ x.L, ∀ c ∈ branches p.2 (transB half x), c.2.length ≤ G)
    (hlr : ∀ (P : LCoset N) (B : Finset (Fin N)), (liftRestr P B).2.length ≤ G)
    (hD : D.2.length ≤ G) (hE : ∀ p ∈ x.L, p.1.2.length ≤ G ∧ p.2.2.length ≤ G)
    (hans : ∀ r ∈ clSetReqs branches half minOrbit liftRestr ser N setF x D, r.2.2.length ≤ G →
      (setF r.1 r.2).2.length ≤ G) :
    ∀ r ∈ clSetReqs branches half minOrbit liftRestr ser N setF x D,
      r.2.2.length ≤ G ∧ ∀ p ∈ r.1.L, p.1.2.length ≤ G ∧ p.2.2.length ≤ G := by
  unfold clSetReqs at hans ⊢
  split_ifs at hans ⊢
  · intro r hr
    exact absurd hr List.not_mem_nil
  · intro r hr
    exact absurd hr List.not_mem_nil
  · rintro ⟨y, D'⟩ hr
    refine ⟨iterCalls_gens_le _ D hD hans (y, D') hr, fun p hp => hE p ?_⟩
    have hy := CLHyper.fst_mem_of_mem_iterCalls hr
    unfold tripleInsts at hy
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hy
    exact (sublist_of_mem_ordClasses hc).subset hp
  · rintro ⟨y, D'⟩ hr
    obtain ⟨y', hy', he⟩ := List.mem_map.1 hr
    cases he
    refine ⟨hD, fun p hp => ?_⟩
    unfold transInsts at hy'
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hy'
    obtain ⟨q, hq, c, hc, rfl⟩ := mem_transBr.1 ((sublist_transBundles hb).subset hp)
    exact ⟨(hE q hq).1, hbr q hq c hc⟩
  · intro r hr
    rw [List.mem_singleton] at hr
    subst hr
    exact ⟨hD, hE⟩
  · intro r hr
    rw [List.mem_singleton] at hr
    subst hr
    exact ⟨hD, hE⟩
  · rintro ⟨y, D'⟩ hr
    rcases List.mem_append.1 hr with hr | hr
    · obtain ⟨b, hb, he⟩ := List.mem_map.1 hr
      cases he
      exact ⟨hD, fun p hp => hE p ((sublist_of_mem_bundles hb).subset hp)⟩
    · refine ⟨iterCalls_gens_le _ D hD (fun r' hr' => hans r' (List.mem_append_right _ hr'))
        (y, D') hr, ?_⟩
      have hy := CLHyper.fst_mem_of_mem_iterCalls hr
      unfold eqClassInsts at hy
      obtain ⟨cl, hcl, rfl⟩ := List.mem_map.1 hy
      intro p hp
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hp
      have hb' := (sublist_of_mem_ordClasses hcl).subset hb
      exact ⟨hans (eqBundleInst minOrbit x b, D)
        (List.mem_append_left _ (List.mem_map_of_mem hb')) hD, hlr _ _⟩
  · rintro ⟨y, D'⟩ hr
    obtain ⟨b, hb, he⟩ := List.mem_map.1 hr
    cases he
    exact ⟨hD, fun p hp => hE p ((sublist_of_mem_bundles hb).subset hp)⟩

/-- **The requests of CL_Hyper made by CL_Set**: at most `|L|` hyperedges, whose cosets (answers of
CL_Set at bundle requests) and allowed cosets have at most `G` generators. -/
theorem clHyperReqs_sizeBounds {hyperF : HyperFn N} {setF : SetFn N} {x : SetInst N}
    {D : LCoset N} {G Lm : ℕ} (hD : D.2.length ≤ G) (hL : x.L.length ≤ Lm)
    (hsans : ∀ r ∈ clSetReqs branches half minOrbit liftRestr ser N setF x D,
      r.2.2.length ≤ G → (setF r.1 r.2).2.length ≤ G)
    (hhans : ∀ r ∈ clHyperReqs minOrbit ser N hyperF setF x D, r.2.2.length ≤ G →
      (hyperF r.1 r.2).2.length ≤ G) :
    ∀ r ∈ clHyperReqs minOrbit ser N hyperF setF x D,
      r.2.2.length ≤ G ∧ r.1.K.length ≤ Lm ∧ ∀ e ∈ r.1.K, e.1.2.length ≤ G := by
  rintro ⟨z, D'⟩ hr
  refine ⟨iterCalls_gens_le _ D hD hhans (z, D') hr, ?_⟩
  have hz := fst_mem_clHyperCalls_of_mem_clHyperReqs hr
  obtain ⟨-, hK⟩ := clHyperCalls_sizes (minOrbit := minOrbit) (ser := ser) (setF := setF) (x := x)
    (D := D)
  refine ⟨(hK z hz).2.trans hL, ?_⟩
  unfold clHyperCalls at hz
  unfold clSetReqs at hsans
  split_ifs at hz hsans
  any_goals exact absurd hz List.not_mem_nil
  unfold neHyperInsts at hz
  obtain ⟨cl, hcl, rfl⟩ := List.mem_map.1 hz
  intro e he
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 he
  exact hsans (neInst x b, D) (List.mem_map_of_mem ((sublist_of_mem_ordClasses hcl).subset hb)) hD

/-- **The calls of CL_Int made by CL_Set** have at most `G` generators in both cosets. -/
theorem clIntReqs_gens_le {intF : IntFn N} {x : SetInst N} {D : LCoset N} {G : ℕ}
    (hll : ∀ S : Finset (Fin N), (liftLabel S).2.length ≤ G) (hD : D.2.length ≤ G)
    (hE : ∀ p ∈ x.L, p.1.2.length ≤ G ∧ p.2.2.length ≤ G)
    (hans : ∀ r ∈ clIntReqs liftLabel ser N intF x D, r.2.2.length ≤ G →
      (intF r.1 r.2).2.length ≤ G) :
    ∀ r ∈ clIntReqs liftLabel ser N intF x D, r.1.2.length ≤ G ∧ r.2.2.length ≤ G := by
  intro r hr
  refine ⟨?_, iterCalls_gens_le _ D hD hans r hr⟩
  have hT := fst_mem_clIntCalls_of_mem_clIntReqs hr
  unfold clIntCalls CLSet.smallList at hT
  split_ifs at hT
  · rcases List.mem_cons.1 hT with h | h
    · rw [h]
      exact hll _
    · rw [List.mem_singleton.1 h]
      exact hll _
  · rcases List.mem_append.1 hT with h | h
    · obtain ⟨p, hp, e⟩ := List.mem_map.1 h
      rw [← e]
      exact (hE p (mem_smallSorted.1 hp)).1
    · obtain ⟨p, hp, e⟩ := List.mem_map.1 h
      rw [← e]
      exact (hE p (mem_smallSorted.1 hp)).2
  · exact absurd hT List.not_mem_nil

/-- **The calls of CL_Int made by CL_Object** have at most `G` generators in both cosets. -/
theorem objIntCalls_gens_le {objF : ObjFn N} {intF : IntFn N} {X : HFObj N} {D : LCoset N}
    {G : ℕ} (hD : D.2.length ≤ G) (hX : Keys.objSize X ≤ G)
    (hobj : ∀ Y ∈ objEntries X, (objF Y D).2.length ≤ G)
    (hans : ∀ r ∈ objIntCalls objF intF X D, r.2.2.length ≤ G → (intF r.1 r.2).2.length ≤ G) :
    ∀ r ∈ objIntCalls objF intF X D, r.1.2.length ≤ G ∧ r.2.2.length ≤ G := by
  intro r hr
  cases X with
  | vertex v => exact absurd hr List.not_mem_nil
  | coset ρ S =>
    simp only [objIntCalls, List.mem_singleton] at hr
    subst hr
    refine ⟨?_, hD⟩
    simp only [Keys.objSize] at hX
    show S.length ≤ G
    omega
  | tuple l =>
    refine ⟨?_, iterCalls_gens_le _ D hD hans r hr⟩
    have h := CLHyper.fst_mem_of_mem_iterCalls (f := intF) (xs := l.map fun Y => objF Y D)
      (D := D) hr
    obtain ⟨Y, hY, e⟩ := List.mem_map.1 h
    rw [← e]
    exact hobj Y hY
  | set l => exact absurd hr List.not_mem_nil

/-- **The calls of CL_Set made by CL_Object**: the cosets of the pairs (answers on the entries)
and the allowed cosets have at most `G` generators. -/
theorem objSetCalls_gens_le {objF : ObjFn N} {setF : SetFn N} {X : HFObj N} {D : LCoset N}
    {G : ℕ} (hD : D.2.length ≤ G) (hobj : ∀ Y ∈ objEntries X, (objF Y D).2.length ≤ G)
    (hans : ∀ r ∈ objSetCalls ser objF setF X D, r.2.2.length ≤ G →
      (setF r.1 r.2).2.length ≤ G) :
    ∀ r ∈ objSetCalls ser objF setF X D,
      r.2.2.length ≤ G ∧ ∀ p ∈ r.1.L, p.1.2.length ≤ G ∧ p.2.2.length ≤ G := by
  intro r hr
  refine ⟨?_, ?_⟩
  · cases X with
    | vertex v => exact absurd hr List.not_mem_nil
    | coset ρ S => exact absurd hr List.not_mem_nil
    | tuple l => exact absurd hr List.not_mem_nil
    | set l => exact iterCalls_gens_le _ D hD hans r hr
  · obtain ⟨l, rfl, c, hc, e⟩ := mem_objSetCalls hr
    rw [e]
    intro p hp
    obtain ⟨c', hc', rfl⟩ := List.mem_map.1 hp
    obtain ⟨Y, hY, rfl⟩ := List.mem_map.1 (Keys.mem_of_mem_sortDedupBy hc')
    have hYl : Y ∈ objEntries (.set l) := mem_of_mem_ordClasses hc hY
    exact ⟨hobj Y hYl, hobj Y hYl⟩

end Cosets

/-! ### The halving potential (plan §6, E8) -/

section Halving

variable {N : ℕ}

/-- **The halving potential does not grow** along a self-call of CL_Set: if
`|L| · 2^{3 orbMax x} ≤ B` at a valid step, the same holds at every instance of `clSetCalls`. In
the transitive step `|L|` grows by at most `2^a` with `a = |A| = orbMax x ≥ 2`, and the largest
orbit drops to at most `⌈a/2⌉`, with `a + 3⌈a/2⌉ ≤ 3a`. -/
theorem clSetCalls_lenOrb_le (O : MembershipOracle) {setF : SetFn N} {x : SetInst N}
    {D : LCoset N} (hx : setValid x D) {y : SetInst N}
    (hy : y ∈ clSetCalls (branches O) half minOrbit (liftRestr O) (ser O) N setF x D) {B : ℕ}
    (hB : x.L.length * 2 ^ (3 * orbMax x) ≤ B) : y.L.length * 2 ^ (3 * orbMax y) ≤ B := by
  obtain ⟨-, ho, hcase⟩ := clSetCalls_sizes (branchesSpec_branches O) halfSpec_half
    minOrbitSpec_minOrbit (liftRestrSpec_liftRestr O) (serSpec_ser O) hx hy
  have h2 := two_le_card_of_mem_clSetCalls hy
  refine le_trans ?_ hB
  rcases hcase with hL | ⟨-, he, ho', hL⟩
  · exact Nat.mul_le_mul hL (Nat.pow_le_pow_right (by norm_num) (by omega))
  · rw [he]
    calc y.L.length * 2 ^ (3 * orbMax y)
        ≤ (x.L.length * 2 ^ x.A.card) * 2 ^ (3 * ((x.A.card + 1) / 2)) :=
          Nat.mul_le_mul hL (Nat.pow_le_pow_right (by norm_num) (by omega))
      _ = x.L.length * 2 ^ (x.A.card + 3 * ((x.A.card + 1) / 2)) := by
          rw [pow_add, Nat.mul_assoc]
      _ ≤ x.L.length * 2 ^ (3 * x.A.card) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))

end Halving

/-! ### (b) The invariant passes to the requests of a step -/

section Step

variable (O : MembershipOracle)

/-- **(b) The size invariant passes to the requests of a step**: if `r` satisfies `SizeOK N s` and
the answers `g` satisfy the generator bound at the exact requests of the step, every exact request
of the step satisfies `SizeOK N s`. -/
theorem sizeOK_of_mem_sw19Calls {N s : ℕ} {g : Req → Ans} {r t : Req} (hr : SizeOK N s r)
    (hg : ∀ u ∈ sw19Calls O g r, GensOK g u) (ht : t ∈ sw19Calls O g r) : SizeOK N s t := by
  have hGN : (N + N) * (N + N) ≤ sizeGens N s := Nat.le_add_left _ _
  have hNN : N * N ≤ sizeGens N s :=
    (Nat.mul_le_mul (Nat.le_add_right N N) (Nat.le_add_right N N)).trans hGN
  cases r with
  | point M v D => exact absurd ht List.not_mem_nil
  | diag n A D =>
    obtain ⟨rfl, hD⟩ := hr
    simp only [sw19Calls, List.mem_append, List.mem_map] at ht
    rcases ht with ⟨q, hq, rfl⟩ | ⟨r', hr', rfl⟩
    · refine ⟨Or.inr rfl, ?_⟩
      rw [diagPointCalls_snd hq]
      exact hD
    · refine ⟨rfl, ?_⟩
      rcases diagCalls_cosets hr' with h | h | ⟨hmem, h⟩
      · rw [h]
        exact hD
      · exact (length_branches_snd_le O D _ h).trans hGN
      · rw [h]
        exact le_trans (hg _ (List.mem_append_right _ (List.mem_map_of_mem hmem)))
          (max_le hD hGN)
  | int M T D =>
    obtain ⟨rfl, -, -⟩ := hr
    simp only [sw19Calls, List.mem_singleton] at ht
    subst ht
    exact ⟨rfl, (length_double_snd_le O T D).trans hGN⟩
  | hyper M x D =>
    obtain ⟨rfl, hD, hK, hE⟩ := hr
    simp only [sw19Calls, List.mem_append, List.mem_map] at ht
    rcases ht with ⟨r', hr', rfl⟩ | ⟨r', hr', rfl⟩
    · obtain ⟨h₁, h₂⟩ := hyperIntCalls_gens_le (fun S => (length_liftLabel_snd_le O S).trans hNN)
        hD hE (fun r hr hD' => le_trans (hg _ (List.mem_append_left _ (List.mem_map_of_mem hr)))
          (max_le hD' hGN)) r' hr'
      exact ⟨rfl, h₁, h₂⟩
    · obtain ⟨h₁, h₂, h₃⟩ := hyperCalls_sizeBounds
        (fun c hc => (length_branches_snd_le O D _ hc).trans hNN) hD hK hE
        (fun r hr hD' => le_trans (hg _ (List.mem_append_right _ (List.mem_map_of_mem hr)))
          (max_le hD' hGN)) r' hr'
      exact ⟨rfl, h₁, h₂, h₃⟩
  | set M x D =>
    obtain ⟨rfl, hD, hv, hL, hE⟩ := hr
    have hLlen : x.L.length ≤ sizeLen M s :=
      (Nat.le_mul_of_pos_right _ (by positivity)).trans hL
    have hsans : ∀ r ∈ clSetReqs (branches O) half minOrbit (liftRestr O) (ser O) M (setFn g M) x D,
        r.2.2.length ≤ sizeGens M s → (setFn g M r.1 r.2).2.length ≤ sizeGens M s :=
      fun r hr hD' => le_trans (hg _ (List.mem_append_right _ (List.mem_append_left _
        (List.mem_map_of_mem hr)))) (max_le hD' hGN)
    simp only [sw19Calls, List.mem_append, List.mem_map] at ht
    rcases ht with ⟨r', hr', rfl⟩ | ⟨r', hr', rfl⟩ | ⟨r', hr', rfl⟩
    · obtain ⟨h₁, h₂⟩ := clIntReqs_gens_le (fun S => (length_liftLabel_snd_le O S).trans hNN)
        hD hE (fun r hr hD' => le_trans (hg _ (List.mem_append_left _ (List.mem_map_of_mem hr)))
          (max_le hD' hGN)) r' hr'
      exact ⟨rfl, h₁, h₂⟩
    · obtain ⟨h₁, h₂⟩ := clSetReqs_gens_le
        (fun p _ c hc => (length_branches_snd_le O p.2 _ hc).trans hNN)
        (fun P B => (length_liftRestr_snd_le O P B).trans hNN) hD hE hsans r' hr'
      have hy := fst_mem_clSetCalls_of_mem_clSetReqs hr'
      exact ⟨rfl, h₁, (clSetCalls_lt (branchesSpec_branches O) halfSpec_half
        minOrbitSpec_minOrbit (liftRestrSpec_liftRestr O) (serSpec_ser O) hv hy r'.2).1,
        clSetCalls_lenOrb_le O hv hy hL, h₂⟩
    · obtain ⟨h₁, h₂, h₃⟩ := clHyperReqs_sizeBounds hD hLlen hsans
        (fun r hr hD' => le_trans (hg _ (List.mem_append_right _ (List.mem_append_right _
          (List.mem_map_of_mem hr)))) (max_le hD' hGN)) r' hr'
      exact ⟨rfl, h₁, h₂, h₃⟩
  | obj M X D =>
    obtain ⟨rfl, hD, hX⟩ := hr
    have hXG : Keys.objSize X ≤ sizeGens M s := hX.trans (Nat.le_add_right _ _)
    have hobj : ∀ Y ∈ objEntries X, (objFn g M Y D).2.length ≤ sizeGens M s := fun Y hY => by
      have hmem : (Y, D) ∈ objObjCalls X D := List.mem_map_of_mem hY
      exact le_trans (hg _ (List.mem_append_right _ (List.mem_append_left _
        (List.mem_map_of_mem hmem)))) (max_le hD hGN)
    simp only [sw19Calls, List.mem_append, List.mem_map] at ht
    rcases ht with ⟨q, hq, rfl⟩ | ⟨r', hr', rfl⟩ | ⟨r', hr', rfl⟩ | ⟨r', hr', rfl⟩
    · refine ⟨Or.inl rfl, ?_⟩
      rw [objPointCalls_snd hq]
      exact hD
    · obtain ⟨Y, hY, rfl⟩ := List.mem_map.1 hr'
      exact ⟨rfl, hD, (objSize_lt_of_mem_objEntries hY).le.trans hX⟩
    · obtain ⟨h₁, h₂⟩ := objIntCalls_gens_le hD hXG hobj
        (fun r hr hD' => le_trans (hg _ (List.mem_append_right _ (List.mem_append_right _
          (List.mem_append_left _ (List.mem_map_of_mem hr))))) (max_le hD' hGN)) r' hr'
      exact ⟨rfl, h₁, h₂⟩
    · obtain ⟨h₁, h₂⟩ := objSetCalls_gens_le hD hobj
        (fun r hr hD' => le_trans (hg _ (List.mem_append_right _ (List.mem_append_right _
          (List.mem_append_right _ (List.mem_map_of_mem hr))))) (max_le hD' hGN)) r' hr'
      obtain ⟨-, -, hLe⟩ := objSetCalls_sizes hr'
      have hlt := length_objEntries_lt X
      have ho := orbMax_le_ground r'.1
      refine ⟨rfl, h₁, objSetCalls_valid (serSpec_ser O) hr' r'.2, ?_, h₂⟩
      exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by norm_num) (by omega))

/-- (b) with the answers of the fuel recursion, at any fuel. -/
theorem sizeOK_of_mem_sw19Calls_fuelRec {N s k : ℕ} {r t : Req} (hr : SizeOK N s r)
    (ht : t ∈ sw19Calls O (GMachine.fuelRec sw19Ans₀ (sw19Step O) k) r) : SizeOK N s t :=
  sizeOK_of_mem_sw19Calls O hr (fun u _ => gensOK_fuelRec O k u) ht

/-- (b) with the correct answers, at a valid request (its requests are read, hence valid). -/
theorem sizeOK_of_mem_sw19Calls_fix {N s : ℕ} {r t : Req} (hr : SizeOK N s r)
    (hv : reqValid r) (ht : t ∈ sw19Calls O (sw19Fix O) r) : SizeOK N s t :=
  sizeOK_of_mem_sw19Calls O hr
    (fun u hu => gensOK_sw19Fix O (sw19Reads_lt O r u hv (sw19Calls_reads O hu)).1) ht

end Step

/-! ### (a) The root request -/

section Root

/-- **(a) The root request** satisfies the invariant with `s = N + objSize X + |D.2|`. -/
theorem sizeOK_root {N : ℕ} (X : HFObj N) (D : LCoset N) :
    SizeOK N (N + Keys.objSize X + D.2.length) (.obj N X D) := by
  refine ⟨rfl, ?_, by omega⟩
  unfold sizeGens
  omega

/-- **(a) The root request** `.obj N X (ρ, S)` satisfies `SizeOK N s` for the size
`s = N + hfObjSize X + |S|` of the word-RAM contract. -/
theorem sizeOK_top {N : ℕ} (X : HFObj N) (ρ : Perm (Fin N)) (S : List (Perm (Fin N))) :
    SizeOK N (N + WordRAM.hfObjSize X + S.length) (.obj N X (ρ, S)) := by
  have h := sizeOK_root X (ρ, S)
  rwa [sw19_objSize_eq_hfObjSize] at h

end Root

/-! ### The call tree -/

/-- **The nodes of the call tree** of the fuel recursion below the request `r` with fuel `k`:
`SW19Tree O k r k' r'` says that `r'` is answered with fuel `k'` in it (the children of a node `r'`
with fuel `k' + 1` are the exact requests `sw19Calls O (fuelRec … k') r'`). This is
`GMachine.ExecCall` for a coroutine issuing the requests `sw19Calls`. -/
inductive SW19Tree (O : MembershipOracle) (k : ℕ) (r : Req) : ℕ → Req → Prop
  /-- The root. -/
  | root : SW19Tree O k r k r
  /-- A request of a node with positive fuel. -/
  | child {k' : ℕ} {r' r'' : Req} (h : SW19Tree O k r (k' + 1) r')
      (hr : r'' ∈ sw19Calls O (GMachine.fuelRec sw19Ans₀ (sw19Step O) k') r') :
      SW19Tree O k r k' r''

/-- **Every node of the call tree satisfies the size invariant of the root.** -/
theorem SW19Tree.sizeOK {O : MembershipOracle} {N s k k' : ℕ} {r r' : Req} (h : SizeOK N s r)
    (ht : SW19Tree O k r k' r') : SizeOK N s r' := by
  induction ht with
  | root => exact h
  | child _ hr ih => exact sizeOK_of_mem_sw19Calls_fuelRec O ih hr

/-- **The size invariant on the call tree of the canonical labeling**: every node of the call tree
below `.obj N X (ρ, S)`, for any fuel, satisfies `SizeOK N (N + hfObjSize X + |S|)`. -/
theorem sizeOK_of_sw19Tree_top {O : MembershipOracle} {N k k' : ℕ} {X : HFObj N}
    {ρ : Perm (Fin N)} {S : List (Perm (Fin N))} {r' : Req}
    (ht : SW19Tree O k (.obj N X (ρ, S)) k' r') :
    SizeOK N (N + WordRAM.hfObjSize X + S.length) r' :=
  ht.sizeOK (sizeOK_top X ρ S)

/-! ### (c) Explicit bounds -/

section Bounds

variable {N s : ℕ}

/-- `sizeGens` is monotone. -/
theorem sizeGens_mono {N N' s s' : ℕ} (hN : N ≤ N') (hs : s ≤ s') :
    sizeGens N s ≤ sizeGens N' s' := by
  unfold sizeGens
  exact Nat.add_le_add hs (Nat.mul_le_mul (by omega) (by omega))

/-- `sizeLen` is monotone. -/
theorem sizeLen_mono {N N' s s' : ℕ} (hN : N ≤ N') (hs : s ≤ s') :
    sizeLen N s ≤ sizeLen N' s' := by
  unfold sizeLen
  exact Nat.mul_le_mul hs (Nat.pow_le_pow_right (by norm_num) (by omega))

/-- The invariant is monotone in the size. -/
theorem SizeOK.mono {r : Req} {s' : ℕ} (h : SizeOK N s r) (hs : s ≤ s') : SizeOK N s' r := by
  have hG := sizeGens_mono (N := N) le_rfl hs
  have hL := sizeLen_mono (N := N) le_rfl hs
  cases r with
  | point M v D => exact ⟨h.1, h.2.trans hG⟩
  | diag n A D => exact ⟨h.1, h.2.trans hG⟩
  | int M T D => exact ⟨h.1, h.2.1.trans hG, h.2.2.trans hG⟩
  | hyper M x D =>
    exact ⟨h.1, h.2.1.trans hG, h.2.2.1.trans hL, fun e he => (h.2.2.2 e he).trans hG⟩
  | set M x D =>
    exact ⟨h.1, h.2.1.trans hG, h.2.2.1, h.2.2.2.1.trans hL,
      fun p hp => ⟨(h.2.2.2.2 p hp).1.trans hG, (h.2.2.2.2 p hp).2.trans hG⟩⟩
  | obj M X D => exact ⟨h.1, h.2.1.trans hG, h.2.2.trans hs⟩

/-- **The degree** of a request satisfying the invariant is `N` or `2N`. -/
theorem SizeOK.deg_le {r : Req} (h : SizeOK N s r) : r.deg ≤ N + N := by
  cases r with
  | point M v D =>
    rcases h.1 with h₁ | h₁
    · show M ≤ N + N
      omega
    · show M ≤ N + N
      omega
  | diag n A D =>
    obtain ⟨rfl, -⟩ := h
    exact le_rfl
  | int M T D =>
    obtain ⟨rfl, -⟩ := h
    exact Nat.le_add_right _ _
  | hyper M x D =>
    obtain ⟨rfl, -⟩ := h
    exact Nat.le_add_right _ _
  | set M x D =>
    obtain ⟨rfl, -⟩ := h
    exact Nat.le_add_right _ _
  | obj M X D =>
    obtain ⟨rfl, -⟩ := h
    exact Nat.le_add_right _ _

/-- **The allowed coset** of a request satisfying the invariant has at most `sizeGens N s`
generators. -/
theorem SizeOK.dGens_le {r : Req} (h : SizeOK N s r) : reqDGens r ≤ sizeGens N s := by
  cases r with
  | point M v D => exact h.2
  | diag n A D => exact h.2
  | int M T D => exact h.2.2
  | hyper M x D => exact h.2.1
  | set M x D => exact h.2.1
  | obj M X D => exact h.2.1

/-- **CL_Int**: degree `N`, both cosets with at most `sizeGens N s` generators. -/
theorem SizeOK.int_le {M : ℕ} {T D : LCoset M} (h : SizeOK N s (.int M T D)) :
    M = N ∧ T.2.length ≤ sizeGens N s ∧ D.2.length ≤ sizeGens N s :=
  h

/-- **CL_Hyper**: degree `N`, at most `sizeLen N s` hyperedges, sets of at most `N` vertices, and
cosets with at most `sizeGens N s` generators. -/
theorem SizeOK.hyper_le {M : ℕ} {x : HyperInst M} {D : LCoset M} (h : SizeOK N s (.hyper M x D)) :
    M = N ∧ x.K.length ≤ sizeLen N s ∧ x.A.card ≤ M ∧ D.2.length ≤ sizeGens N s ∧
      ∀ e ∈ x.K, e.1.2.length ≤ sizeGens N s ∧ e.2.card ≤ M := by
  obtain ⟨hM, hD, hK, hE⟩ := h
  refine ⟨hM, hK, (Finset.card_le_univ _).trans_eq (Fintype.card_fin M), hD,
    fun e he => ⟨hE e he, (Finset.card_le_univ _).trans_eq (Fintype.card_fin M)⟩⟩

/-- **CL_Set**: degree `N`, at most `sizeLen N s` pairs, parameters of at most `N` vertices, cosets
with at most `sizeGens N s` generators, and a valid instance. -/
theorem SizeOK.set_le {M : ℕ} {x : SetInst M} {D : LCoset M} (h : SizeOK N s (.set M x D)) :
    M = N ∧ x.L.length ≤ sizeLen N s ∧ x.A.card ≤ M ∧ x.C.card ≤ M ∧
      D.2.length ≤ sizeGens N s ∧ setValid x D ∧
      ∀ p ∈ x.L, p.1.2.length ≤ sizeGens N s ∧ p.2.2.length ≤ sizeGens N s := by
  obtain ⟨hM, hD, hv, hL, hE⟩ := h
  refine ⟨hM, (Nat.le_mul_of_pos_right _ (by positivity)).trans hL,
    (Finset.card_le_univ _).trans_eq (Fintype.card_fin M),
    (Finset.card_le_univ _).trans_eq (Fintype.card_fin M), hD, hv, hE⟩

/-- **CL_Object**: degree `N`, tree size at most `s`, allowed coset with at most `sizeGens N s`
generators. -/
theorem SizeOK.obj_le {M : ℕ} {X : HFObj M} {D : LCoset M} (h : SizeOK N s (.obj M X D)) :
    M = N ∧ Keys.objSize X ≤ s ∧ D.2.length ≤ sizeGens N s :=
  ⟨h.1, h.2.2, h.2.1⟩

/-- **The generator bound in closed form**: `sizeGens N s ≤ 2^{2N} (2 (s + 1))²` for `N ≤ s`. -/
theorem sizeGens_le_citedExpPolyBound (hN : N ≤ s) :
    sizeGens N s ≤ WordRAM.citedExpPolyBound 2 N s := by
  unfold sizeGens WordRAM.citedExpPolyBound
  have h₁ : (2 * (s + 1)) ^ 2 ≤ 2 ^ (2 * N) * (2 * (s + 1)) ^ 2 :=
    Nat.le_mul_of_pos_left _ (by positivity)
  refine le_trans ?_ h₁
  have h₂ : (N + N) * (N + N) ≤ (s + s) * (s + s) := Nat.mul_le_mul (by omega) (by omega)
  have h₃ : (2 * (s + 1)) ^ 2 = (s + s) * (s + s) + (8 * s + 4) := by ring
  rw [h₃]
  omega

/-- **The length bound in closed form**: `sizeLen N s ≤ 2^{3N} (3 (s + 1))³`. -/
theorem sizeLen_le_citedExpPolyBound : sizeLen N s ≤ WordRAM.citedExpPolyBound 3 N s := by
  unfold sizeLen WordRAM.citedExpPolyBound
  rw [Nat.mul_comm s]
  refine Nat.mul_le_mul_left _ ?_
  calc s ≤ 3 * (s + 1) := by omega
    _ ≤ (3 * (s + 1)) ^ 3 := Nat.le_self_pow (by norm_num) _

end Bounds

end ShortestVectorLIP.Algorithm.SW19
