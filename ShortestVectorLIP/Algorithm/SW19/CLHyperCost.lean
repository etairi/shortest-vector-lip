import ShortestVectorLIP.Algorithm.SW19.CLHyperCorrect

/-!
# [SW19, Lemma 12]: the requests of CL_Hyper, their number, sizes and potentials (M9, F5)

Facts about one step of CL_Hyper (`clHyper`, `Algorithm/SW19/CLHyper.lean`) for the fuel and cost
analyses (stages F7, F8) and the word-RAM transitions (stage W4). The self-calls of the step at
`(x, D)` are listed by `hyperCalls … hyperF x D`, its calls of CL_Int by `hyperIntCalls … intF x D`
(`clHyper_congr`: the step reads its arguments only there).

"Given correct answers" means that `hyperF` canonizes the valid instances of smaller potential
(`IsCL hyperEmb (fun y D' => hyperValid y D' ∧ hyperMeasure N y D' < hyperMeasure N x D) hyperF`);
it is needed because the later requests of an iterated instance are made relative to earlier
answers (only `(hyperF y D').group ≤ D'.group` is used).

## Main results

* **Every self-call is valid and of strictly smaller potential** (`hyperCalls_valid`,
  `hyperCalls_lt`), and more strongly **the potentials of the self-calls of one step sum to less
  than the potential of the step** (`sum_hyperMeasure_hyperCalls_lt`). With SW19's recurrence (a
  step plus the steps of its self-calls), induction on the potential bounds the number of steps of
  the recursion of CL_Hyper by the potential (stage F8; SW19, p. 17: "the maximum number of
  recursive calls […] is at most `T := 2^{6|A*|}|A||K|³`", here with E4's shifts
  `2^{6a}(|A|+1)(|K|+1)³`). The transitive case uses `≤ 2^{|A|}` branches with orbits of size
  `≤ |A| - ⌊|A|/2⌋`; the case `1 < s < t` uses the cubic inequality `CLHyper.cube_sum_le`
  (SW19's "`|K|³ ≥ Σ|Kᵢ|³ + s³ + 3s² + 2s − 6`", shifted).
* **Number of calls per step**: `length_hyperCalls_le` (`≤ 2^{|A|} + 2|K|`: one per branch, or one
  per bundle plus one per class, or one), `length_hyperIntCalls_le` (`≤ 2|K|`),
  `length_hyperIntCalls_le_four` (`≤ 4` on valid instances, SW19's "`|K| ≤ 2`").
* **Sizes of the instances passed down**: `hyperCalls_sizes` (the focus shrinks to a subset, the
  number of hyperedges does not grow) and `hyperCalls_provenance`, `hyperIntCalls_provenance`
  (every coset in a request is an input coset, a branch of `D`, `Label(S)↑V` for a hyperedge `S`,
  or the answer to a request of the same step; every new set is a subset of `A`).
* **The requests read by the one step function** (`assemble_hyper_congr`): at `.hyper N x D`,
  `assemble` reads the recursion only at the `.int` and `.hyper` requests of these two lists.
-/

namespace ShortestVectorLIP.Algorithm.SW19

open Equiv

namespace CLHyper

/-! ### Arithmetic: the cubic inequality -/

section Arith

theorem cube_convex (p q : ℕ) : (p + 2) ^ 3 + (q + 2) ^ 3 ≤ (p + q + 2) ^ 3 + 8 := by
  have h : (p + q + 2) ^ 3 + 8 =
      (p + 2) ^ 3 + (q + 2) ^ 3 + (3 * p ^ 2 * q + 3 * p * q ^ 2 + 12 * p * q) := by ring
  rw [h]
  exact Nat.le_add_right _ _

theorem cube_shift (q e : ℕ) : (q + 2) ^ 3 + 8 * e ≤ (q + e + 2) ^ 3 := by
  have h : (q + e + 2) ^ 3 = (q + 2) ^ 3 + 8 * e +
      (3 * q ^ 2 * e + 12 * q * e + 4 * e + 3 * q * e ^ 2 + 6 * e ^ 2 + e ^ 3) := by ring
  rw [h]
  exact Nat.le_add_right _ _

theorem cube_two_parts (i j : ℕ) : (j + 3) ^ 3 + 8 * i + 8 + (i + 3) ^ 3 ≤ (i + j + 4) ^ 3 := by
  have h : (i + j + 4) ^ 3 = (j + 3) ^ 3 + 8 * i + 8 + (i + 3) ^ 3 + (3 * i ^ 2 * j +
      3 * i * j ^ 2 + 3 * i ^ 2 + 3 * j ^ 2 + 24 * i * j + 13 * i + 21 * j + 2) := by ring
  rw [h]
  exact Nat.le_add_right _ _

/-- Parts of size at least one: `Σ (xᵢ + 1)³ + 8 ≤ (q + 2)³ + 8k` for `k` parts of total
`k + q` (convexity: one large part and `k - 1` parts of size one is extremal). -/
theorem sum_cube_le : ∀ u : List ℕ, (∀ x ∈ u, 1 ≤ x) →
    ∃ q, u.sum = u.length + q ∧ (u.map fun x => (x + 1) ^ 3).sum + 8 ≤ (q + 2) ^ 3 + 8 * u.length
  | [], _ => ⟨0, by simp, by simp⟩
  | x :: u, hu => by
    obtain ⟨q, hq, h⟩ := sum_cube_le u fun y hy => hu y (List.mem_cons_of_mem _ hy)
    obtain ⟨p, rfl⟩ : ∃ p, x = p + 1 := ⟨x - 1, by have := hu x List.mem_cons_self; omega⟩
    refine ⟨p + q, by simp only [List.sum_cons, List.length_cons, hq]; omega, ?_⟩
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have hc := cube_convex p q
    rw [show p + 1 + 1 = p + 2 by omega]
    linarith

/-- **The cubic inequality of [SW19, p. 17]**, shifted as in plan §6, E4: for `s` bundles of sizes
`u` (at least one each, `2 ≤ s < t = Σ u`) and classes of sizes `v` (at least one each,
`Σ v = s`), `Σ (uᵢ + 1)³ + Σ (v_p + 1)³ ≤ (t + 1)³`. -/
theorem cube_sum_le (u v : List ℕ) (hu : ∀ x ∈ u, 1 ≤ x) (hv : ∀ y ∈ v, 1 ≤ y)
    (hvs : v.sum = u.length) (hs : 2 ≤ u.length) (hst : u.length < u.sum) :
    (u.map fun x => (x + 1) ^ 3).sum + (v.map fun y => (y + 1) ^ 3).sum ≤ (u.sum + 1) ^ 3 := by
  obtain ⟨q₁, hq₁, hSu⟩ := sum_cube_le u hu
  obtain ⟨q₂, hq₂, hSv⟩ := sum_cube_le v hv
  have hr : 1 ≤ v.length := by
    rcases v with _ | ⟨y, v⟩
    · simp only [List.sum_nil] at hvs
      omega
    · simp
  obtain ⟨e, he⟩ : ∃ e, v.length = 1 + e := ⟨v.length - 1, by omega⟩
  obtain ⟨i, hi⟩ : ∃ i, u.length = 2 + i := ⟨u.length - 2, by omega⟩
  obtain ⟨j, hj⟩ : ∃ j, q₁ = 1 + j := ⟨q₁ - 1, by omega⟩
  have h₁ : (q₂ + 2) ^ 3 + 8 * e ≤ (i + 3) ^ 3 := by
    have := cube_shift q₂ e
    rwa [show q₂ + e + 2 = i + 3 by omega] at this
  have h₂ := cube_two_parts i j
  rw [he] at hSv
  rw [hi, hj, show 1 + j + 2 = j + 3 by omega] at hSu
  rw [show u.sum + 1 = i + j + 4 by omega]
  linarith

end Arith

/-! ### Sizes of partitions -/

section Partitions

theorem length_filter_eq_count {α γ : Type*} [DecidableEq γ] (key : α → γ) (l : List α) (k : γ) :
    (l.filter fun x => decide (key x = k)).length = (l.map key).count k := by
  rw [List.count, List.countP_map, List.countP_eq_length_filter]
  rfl

/-- The bundles partition the list. -/
theorem sum_length_bundles {α γ : Type*} [DecidableEq γ] (key : α → γ) (l : List α) :
    ((bundles key l).map List.length).sum = l.length := by
  rw [bundles, List.map_map]
  have e : ((l.map key).dedup.map (List.length ∘ fun k => l.filter fun x => decide (key x = k))) =
      (l.map key).dedup.map fun k => (l.map key).count k :=
    List.map_congr_left fun k _ => length_filter_eq_count key l k
  rw [e, List.sum_map_count_dedup_eq_length, List.length_map]

/-- The classes of an ordered partition partition the list. -/
theorem sum_length_ordClasses {α : Type*} (key : α → List ℕ) (l : List α) :
    ((ordClasses key l).map List.length).sum = l.length := by
  rw [ordClasses, List.map_map, keyList,
    ((List.mergeSort_perm (l.map key).dedup fun a b => decide (a ≤ b)).map _).sum_eq]
  have e : ((l.map key).dedup.map (List.length ∘ fun k => l.filter fun x => decide (key x = k))) =
      (l.map key).dedup.map fun k => @List.count _ instBEqOfDecidableEq k (l.map key) :=
    List.map_congr_left fun k _ => length_filter_eq_count key l k
  rw [e, List.sum_map_count_dedup_eq_length, List.length_map]

end Partitions

/-! ### Iterated instances, given correct answers -/

section IterSpec

variable {N : ℕ} {I : Type*}

/-- The requests of an iterated instance are valid, relative to cosets inside the initial one, when
the answers are correct. -/
theorem iterCalls_spec {emb : I → HFObj N} {Valid : I → LCoset N → Prop}
    {f : I → LCoset N → LCoset N} (hf : IsCL emb Valid f)
    (hV : ∀ x D D', Valid x D → D'.group ≤ D.group → Valid x D') :
    ∀ {xs : List I} {D : LCoset N}, (∀ x ∈ xs, Valid x D) →
      ∀ r ∈ iterCalls f xs D, r.2.group ≤ D.group ∧ Valid r.1 r.2
  | [], _, _, r, hr => absurd hr List.not_mem_nil
  | x :: xs, D, hxs, r, hr => by
    rw [iterCalls_cons, List.mem_cons] at hr
    have hx : Valid x D := hxs x List.mem_cons_self
    have hle := hf.group_le hx
    rcases hr with rfl | hr
    · exact ⟨le_rfl, hx⟩
    · obtain ⟨h₁, h₂⟩ := iterCalls_spec hf hV (xs := xs) (D := f x D)
        (fun y hy => hV y D _ (hxs y (List.mem_cons_of_mem _ hy)) hle) r hr
      exact ⟨h₁.trans hle, h₂⟩

/-- Every request of an iterated instance is relative to the initial coset or to the answer of an
earlier request. -/
theorem iterCalls_answer (f : I → LCoset N → LCoset N) :
    ∀ (xs : List I) (D : LCoset N), ∀ r ∈ iterCalls f xs D,
      r.2 = D ∨ ∃ s ∈ iterCalls f xs D, r.2 = f s.1 s.2
  | [], _, r, hr => absurd hr List.not_mem_nil
  | x :: xs, D, r, hr => by
    rw [iterCalls_cons, List.mem_cons] at hr
    rcases hr with rfl | hr
    · exact Or.inl rfl
    · rcases iterCalls_answer f xs (f x D) r hr with h | ⟨s, hs, h⟩
      · exact Or.inr ⟨(x, D), List.mem_cons_self, h⟩
      · exact Or.inr ⟨s, List.mem_cons_of_mem _ hs, h⟩

theorem sum_map_iterCalls_fst (f : I → LCoset N → LCoset N) (g : I → ℕ) (xs : List I)
    (D : LCoset N) : ((iterCalls f xs D).map fun r => g r.1).sum = (xs.map g).sum := by
  conv_rhs => rw [← map_fst_iterCalls f xs D, List.map_map]
  rfl

end IterSpec

end CLHyper

open CLHyper

/-! ### Validity and potentials of the self-calls -/

section Calls

variable {N : ℕ} {branches : ∀ {N : ℕ}, LCoset N → Finset (Fin N) → List (LCoset N)}
  {half : ∀ {N : ℕ}, LCoset N → Finset (Fin N) → Finset (Fin N)}
  {minOrbit : ∀ {N : ℕ}, LCoset N → Finset (Fin N) → Finset (Fin N)}
  {liftLabel : ∀ {N : ℕ}, Finset (Fin N) → LCoset N} {ser : ∀ {N : ℕ}, HFObj N → List ℕ}

/-- Validity passes to smaller groups, and the potential does not grow (the hypothesis of
`isCL_iterCL` and `CLHyper.iterCalls_spec` for the domain of potential `< m`). -/
theorem hyperValid_lt_of_le {m : ℕ} (y : HyperInst N) {D D' : LCoset N}
    (h : hyperValid y D ∧ hyperMeasure N y D < m) (hle : D'.group ≤ D.group) :
    hyperValid y D' ∧ hyperMeasure N y D' < m :=
  ⟨hyperValid_of_le h.1 hle, lt_of_le_of_lt (hyperMeasure_mono_group y hle) h.2⟩

/-- **Every self-call is on a valid instance** (given correct answers). -/
theorem hyperCalls_valid (hbr : BranchesSpec branches) (hmo : MinOrbitSpec minOrbit)
    {hyperF : HyperFn N} {x : HyperInst N} {D : LCoset N} (hx : hyperValid x D)
    (hhyp : IsCL hyperEmb (fun y D' => hyperValid y D' ∧ hyperMeasure N y D' < hyperMeasure N x D)
      hyperF) :
    ∀ r ∈ hyperCalls branches half minOrbit ser N hyperF x D, hyperValid r.1 r.2 := by
  intro r hr
  unfold hyperCalls at hr
  split_ifs at hr with h₁ h₂ h₃
  · exact absurd hr List.not_mem_nil
  · exact absurd hr List.not_mem_nil
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hr
    exact hyperValid_of_le hx (group_le_of_mem_branches hbr hc)
  · have ctx := IntransCtx.mk' hmo hx (by omega) h₃
    unfold hyperIntransCalls at hr
    split_ifs at hr with h₄ h₅
    · rw [List.mem_singleton] at hr
      subst hr
      exact hyperValid_iff.2 ⟨ctx.stab₁, nodup_of_length_hyperBundles_eq h₄⟩
    · rw [List.mem_singleton] at hr
      subst hr
      exact hyperValid_iff.2 ⟨ctx.stab₂, nodup_map_of_imp ctx.nodup fun p hp q hq h =>
        inter_eq_of_inter_eq ctx.sub₁ (key_eq_of_length_hyperBundles_eq_one h₅ hp hq) h⟩
    · rcases List.mem_append.1 hr with hr | hr
      · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hr
        exact bundle_valid ctx hb
      · exact (iterCalls_spec hhyp (fun y _ _ h hle => hyperValid_lt_of_le y h hle)
          (fun y hy => ⟨mixedInst_valid ctx hy, mixedInst_measure_lt ctx hy⟩) r hr).2.1

/-- The potentials of the branch calls of the transitive case sum to less than the potential. -/
theorem sum_hyperMeasure_branches_lt (hbr : BranchesSpec branches) (hhalf : HalfSpec half)
    (hmo : MinOrbitSpec minOrbit) {x : HyperInst N} {D : LCoset N} (hx : hyperValid x D)
    (h2 : 2 ≤ x.A.card) (htr : minOrbit D x.A = x.A) :
    (((branches D (half D x.A)).map fun c => (x, c)).map
      fun r : HyperInst N × LCoset N => hyperMeasure N r.1 r.2).sum < hyperMeasure N x D := by
  rw [List.map_map]
  have hstab := (hyperValid_iff.1 hx).1
  have hA : x.A.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨a, ha, htr'⟩ := transitive_of_minOrbit_eq hmo hA hstab htr
  have he := hyperMaxOrb_eq_card ha htr'
  have hle : ∀ y ∈ (branches D (half D x.A)).map
      ((fun r : HyperInst N × LCoset N => hyperMeasure N r.1 r.2) ∘ fun c => (x, c)),
      y ≤ 2 ^ (6 * (x.A.card - x.A.card / 2)) * ((x.A.card + 1) * (x.K.length + 1) ^ 3) := by
    intro y hy
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hy
    have hmax := hyperMaxOrb_branch_le hbr hhalf hstab hc
    simp only [Function.comp_apply, hyperMeasure]
    rw [mul_assoc]
    gcongr
  have hcount : (branches D (half D x.A)).length ≤ 2 ^ x.A.card :=
    length_branches_le hbr hstab (half_spec hhalf hstab).1
  have hexp : x.A.card + 6 * (x.A.card - x.A.card / 2) < 6 * x.A.card := by omega
  calc _ ≤ (branches D (half D x.A)).length *
        (2 ^ (6 * (x.A.card - x.A.card / 2)) * ((x.A.card + 1) * (x.K.length + 1) ^ 3)) := by
        have := List.sum_le_length_nsmul _ _ hle
        rwa [List.length_map, smul_eq_mul] at this
    _ ≤ 2 ^ x.A.card *
        (2 ^ (6 * (x.A.card - x.A.card / 2)) * ((x.A.card + 1) * (x.K.length + 1) ^ 3)) := by
        gcongr
    _ = 2 ^ (x.A.card + 6 * (x.A.card - x.A.card / 2)) *
        ((x.A.card + 1) * (x.K.length + 1) ^ 3) := by rw [pow_add, mul_assoc]
    _ < 2 ^ (6 * x.A.card) * ((x.A.card + 1) * (x.K.length + 1) ^ 3) := by
        gcongr
        norm_num
    _ = hyperMeasure N x D := by rw [hyperMeasure, he, mul_assoc]

/-- The potentials of the calls of the case `1 < s < t` sum to less than the potential. -/
theorem sum_hyperMeasure_mixed_lt (hmo : MinOrbitSpec minOrbit) {hyperF : HyperFn N}
    {x : HyperInst N} {D : LCoset N} (ctx : IntransCtx minOrbit x D)
    (hhyp : IsCL hyperEmb (fun y D' => hyperValid y D' ∧ hyperMeasure N y D' < hyperMeasure N x D)
      hyperF)
    (h₄ : ¬(hyperBundles (minOrbit D x.A) x.K).length = x.K.length)
    (h₅ : ¬(hyperBundles (minOrbit D x.A) x.K).length = 1) :
    (((hyperBundles (minOrbit D x.A) x.K).map
        (fun b => ((⟨b, x.A \ minOrbit D x.A⟩ : HyperInst N), D)) ++
      iterCalls hyperF (hyperMixedInsts ser hyperF (minOrbit D x.A) (x.A \ minOrbit D x.A)
        (hyperBundles (minOrbit D x.A) x.K) D) D).map
      fun r : HyperInst N × LCoset N => hyperMeasure N r.1 r.2).sum < hyperMeasure N x D := by
  have _ := hmo
  set bs := hyperBundles (minOrbit D x.A) x.K with hbs
  set key := hyperBundleForm ser hyperF (x.A \ minOrbit D x.A) D with hkey
  set c := 2 ^ (6 * hyperMaxOrb D x.A) * x.A.card with hc
  -- the bundle calls
  have hsum₁ : ((bs.map fun b => ((⟨b, x.A \ minOrbit D x.A⟩ : HyperInst N), D)).map
      fun r : HyperInst N × LCoset N => hyperMeasure N r.1 r.2).sum ≤
      c * ((bs.map List.length).map fun z => (z + 1) ^ 3).sum := by
    rw [List.map_map, List.map_map, ← List.sum_map_mul_left]
    refine List.sum_le_sum fun b _ => ?_
    simp only [Function.comp_apply, hyperMeasure, hc]
    have h₁ := hyperMaxOrb_mono_set D (Finset.sdiff_subset (s := x.A) (t := minOrbit D x.A))
    have h₂ := ctx.lt₂
    gcongr
    omega
  -- the calls on the classes
  have hsum₂ : ((iterCalls hyperF (hyperMixedInsts ser hyperF (minOrbit D x.A)
      (x.A \ minOrbit D x.A) bs D) D).map
      fun r : HyperInst N × LCoset N => hyperMeasure N r.1 r.2).sum ≤
      c * (((ordClasses key bs).map List.length).map fun z => (z + 1) ^ 3).sum := by
    have hspec := iterCalls_spec hhyp (fun y _ _ h hle => hyperValid_lt_of_le y h hle)
      (xs := hyperMixedInsts ser hyperF (minOrbit D x.A) (x.A \ minOrbit D x.A) bs D) (D := D)
      (fun y hy => ⟨mixedInst_valid ctx hy, mixedInst_measure_lt ctx hy⟩)
    calc _ ≤ ((iterCalls hyperF (hyperMixedInsts ser hyperF (minOrbit D x.A)
          (x.A \ minOrbit D x.A) bs D) D).map fun r => c * (r.1.K.length + 1) ^ 3).sum := by
          refine List.sum_le_sum fun r hr => ?_
          have hA₁ : r.1.A = minOrbit D x.A := by
            obtain ⟨cl, -, hcl⟩ := List.mem_map.1 (fst_mem_of_mem_iterCalls hr)
            rw [← hcl]
          refine (hyperMeasure_mono_group r.1 (hspec r hr).1).trans ?_
          simp only [hyperMeasure, hc, hA₁]
          have h₁ := hyperMaxOrb_mono_set D ctx.sub₁
          have h₂ := ctx.lt₁
          gcongr
          omega
      _ = ((hyperMixedInsts ser hyperF (minOrbit D x.A) (x.A \ minOrbit D x.A) bs D).map
          fun y => c * (y.K.length + 1) ^ 3).sum :=
          sum_map_iterCalls_fst hyperF (fun y => c * (y.K.length + 1) ^ 3) _ D
      _ = c * (((ordClasses key bs).map List.length).map fun z => (z + 1) ^ 3).sum := by
          rw [hyperMixedInsts, List.map_map, List.map_map, ← List.sum_map_mul_left]
          refine congrArg List.sum (List.map_congr_left fun cl _ => ?_)
          simp only [Function.comp_apply, List.length_map]
  -- the cubic inequality
  have hKne : bs ≠ [] := by
    intro h
    apply h₄
    rw [h, List.length_nil]
    have : x.K = [] := by
      rw [hbs, hyperBundles, bundles] at h
      exact List.map_eq_nil_iff.1 ((List.dedup_eq_nil _).1 (List.map_eq_nil_iff.1 h))
    rw [this, List.length_nil]
  have hs : 2 ≤ bs.length := by
    have := List.length_pos_iff.2 hKne
    omega
  have hst : bs.length < x.K.length :=
    lt_of_le_of_ne (length_hyperBundles_le _ _) h₄
  have hcube := cube_sum_le (bs.map List.length) ((ordClasses key bs).map List.length)
    (fun z hz => by
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hz
      exact List.length_pos_iff.2 (ne_nil_of_mem_bundles hb))
    (fun z hz => by
      obtain ⟨cl, hcl, rfl⟩ := List.mem_map.1 hz
      exact List.length_pos_iff.2 (ne_nil_of_mem_ordClasses hcl))
    (by rw [sum_length_ordClasses, List.length_map])
    (by rw [List.length_map]; exact hs)
    (by rw [List.length_map, hbs, hyperBundles, sum_length_bundles]; exact hst)
  rw [hbs, hyperBundles, sum_length_bundles, ← hyperBundles, ← hbs] at hcube
  rw [List.map_append, List.sum_append]
  calc _ ≤ c * ((bs.map List.length).map fun z => (z + 1) ^ 3).sum +
        c * (((ordClasses key bs).map List.length).map fun z => (z + 1) ^ 3).sum :=
        Nat.add_le_add hsum₁ hsum₂
    _ ≤ c * (x.K.length + 1) ^ 3 := by rw [← Nat.mul_add]; exact Nat.mul_le_mul_left c hcube
    _ < hyperMeasure N x D := by
        rw [hyperMeasure, hc]
        have hpos : 0 < 2 ^ (6 * hyperMaxOrb D x.A) * (x.K.length + 1) ^ 3 := by positivity
        nlinarith

/-- **The potentials of the self-calls of one step sum to less than its potential** (given correct
answers): `Σ_{(y, D') ∈ hyperCalls} hyperMeasure y D' < hyperMeasure x D`. With SW19's recurrence
`R(x) ≤ 1 + Σ R(children)` this bounds the number of steps of the recursion of CL_Hyper started at
`(x, D)` by `hyperMeasure N x D ≤ 2^{6|A|}(|A| + 1)(|K| + 1)³` ([SW19, p. 17], with E4). -/
theorem sum_hyperMeasure_hyperCalls_lt (hbr : BranchesSpec branches) (hhalf : HalfSpec half)
    (hmo : MinOrbitSpec minOrbit) {hyperF : HyperFn N} {x : HyperInst N} {D : LCoset N}
    (hx : hyperValid x D)
    (hhyp : IsCL hyperEmb (fun y D' => hyperValid y D' ∧ hyperMeasure N y D' < hyperMeasure N x D)
      hyperF) :
    ((hyperCalls branches half minOrbit ser N hyperF x D).map
      fun r => hyperMeasure N r.1 r.2).sum < hyperMeasure N x D := by
  unfold hyperCalls
  split_ifs with h₁ h₂ h₃
  · simpa using hyperMeasure_pos x D
  · simpa using hyperMeasure_pos x D
  · exact sum_hyperMeasure_branches_lt hbr hhalf hmo hx (by omega) h₃
  · have ctx := IntransCtx.mk' hmo hx (by omega) h₃
    unfold hyperIntransCalls
    split_ifs with h₄ h₅
    · have h := hyperMeasure_lt_of_card_lt (x := x) (y := ⟨x.K, minOrbit D x.A⟩) (D := D)
        (D' := D) (hyperMaxOrb_mono_set D ctx.sub₁) ctx.lt₁ le_rfl
      rw [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      exact h
    · have h := hyperMeasure_lt_of_card_lt (x := x) (y := ⟨x.K, x.A \ minOrbit D x.A⟩) (D := D)
        (D' := D) (hyperMaxOrb_mono_set D (Finset.sdiff_subset (s := x.A) (t := minOrbit D x.A)))
        ctx.lt₂ le_rfl
      rw [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      exact h
    · exact sum_hyperMeasure_mixed_lt hmo ctx hhyp h₄ h₅

/-- **Every self-call is on a valid instance of strictly smaller potential** (given correct
answers): the obligation `hreads` of `fuelRec_eq_of_fix` for CL_Hyper. -/
theorem hyperCalls_lt (hbr : BranchesSpec branches) (hhalf : HalfSpec half)
    (hmo : MinOrbitSpec minOrbit) {hyperF : HyperFn N} {x : HyperInst N} {D : LCoset N}
    (hx : hyperValid x D)
    (hhyp : IsCL hyperEmb (fun y D' => hyperValid y D' ∧ hyperMeasure N y D' < hyperMeasure N x D)
      hyperF) :
    ∀ r ∈ hyperCalls branches half minOrbit ser N hyperF x D,
      hyperValid r.1 r.2 ∧ hyperMeasure N r.1 r.2 < hyperMeasure N x D := by
  intro r hr
  have hsum := sum_hyperMeasure_hyperCalls_lt (ser := ser) hbr hhalf hmo hx hhyp
  have hmem : hyperMeasure N r.1 r.2 ∈ (hyperCalls branches half minOrbit ser N hyperF x D).map
      fun r : HyperInst N × LCoset N => hyperMeasure N r.1 r.2 :=
    List.mem_map_of_mem (f := fun r : HyperInst N × LCoset N => hyperMeasure N r.1 r.2) hr
  exact ⟨hyperCalls_valid (half := half) (ser := ser) hbr hmo hx hhyp r hr,
    lt_of_le_of_lt (List.le_sum_of_mem hmem) hsum⟩

end Calls

/-! ### Number and sizes of the requests -/

section Sizes

variable {N : ℕ} {branches : ∀ {N : ℕ}, LCoset N → Finset (Fin N) → List (LCoset N)}
  {half : ∀ {N : ℕ}, LCoset N → Finset (Fin N) → Finset (Fin N)}
  {minOrbit : ∀ {N : ℕ}, LCoset N → Finset (Fin N) → Finset (Fin N)}
  {liftLabel : ∀ {N : ℕ}, Finset (Fin N) → LCoset N} {ser : ∀ {N : ℕ}, HFObj N → List ℕ}

/-- **Number of self-calls per step**: at most `2^{|A|}` in the transitive case (one per branch),
at most `2|K|` in the case `1 < s < t` (one per bundle and one per class), one or none otherwise. -/
theorem length_hyperCalls_le (hbr : BranchesSpec branches) (hhalf : HalfSpec half)
    {hyperF : HyperFn N} {x : HyperInst N} {D : LCoset N} (hx : hyperValid x D) :
    (hyperCalls branches half minOrbit ser N hyperF x D).length ≤
      2 ^ x.A.card + 2 * x.K.length := by
  have h₀ := Nat.one_le_two_pow (n := x.A.card)
  unfold hyperCalls
  split_ifs with h₁ h₂ h₃
  · simp
  · simp
  · rw [List.length_map]
    have h : (branches D (half D x.A)).length ≤ 2 ^ x.A.card :=
      length_branches_le hbr (hyperValid_iff.1 hx).1 (half_spec hhalf (hyperValid_iff.1 hx).1).1
    exact h.trans (Nat.le_add_right _ _)
  · unfold hyperIntransCalls
    split_ifs with h₄ h₅
    · simp only [List.length_cons, List.length_nil]
      omega
    · simp only [List.length_cons, List.length_nil]
      omega
    · rw [List.length_append, List.length_map, length_iterCalls, hyperMixedInsts, List.length_map]
      have h₆ : (ordClasses (hyperBundleForm ser hyperF (x.A \ minOrbit D x.A) D)
          (hyperBundles (minOrbit D x.A) x.K)).length ≤
            (hyperBundles (minOrbit D x.A) x.K).length :=
        length_ordClasses_le _ _
      have h₇ : (hyperBundles (minOrbit D x.A) x.K).length ≤ x.K.length :=
        length_hyperBundles_le _ _
      calc _ ≤ x.K.length + x.K.length := Nat.add_le_add h₇ (h₆.trans h₇)
        _ ≤ 2 ^ x.A.card + 2 * x.K.length := by omega

/-- The base list has two cosets per hyperedge. -/
theorem length_hyperBaseList (x : HyperInst N) :
    (hyperBaseList liftLabel x).length = 2 * x.K.length := by
  unfold hyperBaseList
  rw [List.length_flatMap, List.length_eq_length_filter_add (l := x.K)
    (fun p => decide (p.2 ∩ x.A = ∅))]
  have h : ∀ l : List (LCoset N × Finset (Fin N)),
      (l.map fun p => ([p.1, liftLabel p.2] : List (LCoset N)).length).sum = 2 * l.length := by
    intro l
    induction l with
    | nil => rfl
    | cons p l ih =>
      rw [List.map_cons, List.sum_cons, ih, List.length_cons]
      simp only [List.length_cons, List.length_nil]
      ring
  rw [h, List.length_append]

/-- **Number of calls of CL_Int per step**: two per hyperedge in the base case, none otherwise. -/
theorem length_hyperIntCalls_le {intF : IntFn N} (x : HyperInst N) (D : LCoset N) :
    (hyperIntCalls liftLabel N intF x D).length ≤ 2 * x.K.length := by
  unfold hyperIntCalls
  split_ifs
  · simp
  · rw [length_iterCalls, length_hyperBaseList]
  · simp

/-- On valid instances CL_Hyper makes at most four calls of CL_Int per step ([SW19]: "Because of
Property (A), it holds that `|K| ≤ 2`"). -/
theorem length_hyperIntCalls_le_four {intF : IntFn N} {x : HyperInst N} {D : LCoset N}
    (hx : hyperValid x D) : (hyperIntCalls liftLabel N intF x D).length ≤ 4 := by
  unfold hyperIntCalls
  split_ifs with h₁ h₂
  · simp
  · rw [length_iterCalls, length_hyperBaseList,
      List.length_eq_length_filter_add (l := x.K) (fun p => decide (p.2 ∩ x.A = ∅))]
    have hnd := (hyperValid_iff.1 hx).2
    have e₁ := length_filter_empty_le_one hnd
    have e₂ := length_filter_nonempty_le_one hnd h₂
    omega
  · simp

/-- **Sizes of the instances passed down**: the focus of every self-call is a subset of `A`, and its
number of hyperedges is at most `|K|` (CL_Hyper never enlarges `K`; plan §6, E8). -/
theorem hyperCalls_sizes (hmo : MinOrbitSpec minOrbit) {hyperF : HyperFn N} {x : HyperInst N}
    {D : LCoset N} (hx : hyperValid x D) :
    ∀ r ∈ hyperCalls branches half minOrbit ser N hyperF x D,
      r.1.A ⊆ x.A ∧ r.1.K.length ≤ x.K.length := by
  intro r hr
  unfold hyperCalls at hr
  split_ifs at hr with h₁ h₂ h₃
  · exact absurd hr List.not_mem_nil
  · exact absurd hr List.not_mem_nil
  · obtain ⟨c, -, rfl⟩ := List.mem_map.1 hr
    exact ⟨Finset.Subset.refl _, le_rfl⟩
  · have ctx := IntransCtx.mk' hmo hx (by omega) h₃
    unfold hyperIntransCalls at hr
    split_ifs at hr with h₄ h₅
    · rw [List.mem_singleton] at hr
      subst hr
      exact ⟨ctx.sub₁, le_rfl⟩
    · rw [List.mem_singleton] at hr
      subst hr
      exact ⟨Finset.sdiff_subset, le_rfl⟩
    · rcases List.mem_append.1 hr with hr | hr
      · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hr
        exact ⟨Finset.sdiff_subset, (sublist_of_mem_hyperBundles hb).length_le⟩
      · obtain ⟨cl, hcl, hy⟩ := List.mem_map.1 (fst_mem_of_mem_iterCalls hr)
        rw [← hy]
        refine ⟨ctx.sub₁, ?_⟩
        dsimp only
        rw [List.length_map]
        obtain ⟨k, -, rfl⟩ := mem_ordClasses_iff.1 hcl
        exact (List.length_filter_le _ _).trans (length_hyperBundles_le _ _)

/-- **Provenance of the cosets and sets passed down**: the allowed labelings of a self-call are `D`,
a branch of `D`, or the answer to an earlier self-call of the step; every hyperedge of a self-call
is a hyperedge of `x`, or a pair `(Λ, R)` with `R ⊆ A` and `Λ` the answer to a self-call of the
step. -/
theorem hyperCalls_provenance (hmo : MinOrbitSpec minOrbit) {hyperF : HyperFn N}
    {x : HyperInst N} {D : LCoset N} (hx : hyperValid x D) :
    ∀ r ∈ hyperCalls branches half minOrbit ser N hyperF x D,
      (r.2 = D ∨ r.2 ∈ branches D (half D x.A) ∨
        ∃ s ∈ hyperCalls branches half minOrbit ser N hyperF x D, r.2 = hyperF s.1 s.2) ∧
      ∀ e ∈ r.1.K, e ∈ x.K ∨
        (e.2 ⊆ x.A ∧ ∃ s ∈ hyperCalls branches half minOrbit ser N hyperF x D,
          e.1 = hyperF s.1 s.2) := by
  intro r hr
  have hr' := hr
  unfold hyperCalls at hr
  split_ifs at hr with h₁ h₂ h₃
  · exact absurd hr List.not_mem_nil
  · exact absurd hr List.not_mem_nil
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hr
    exact ⟨Or.inr (Or.inl hc), fun e he => Or.inl he⟩
  · have ctx := IntransCtx.mk' hmo hx (by omega) h₃
    have hcalls : hyperCalls branches half minOrbit ser N hyperF x D =
        hyperIntransCalls ser hyperF (minOrbit D x.A) (x.A \ minOrbit D x.A) x D := by
      unfold hyperCalls
      rw [ite_eq_right h₁, ite_eq_right h₂, ite_eq_right h₃]
    rw [hcalls]
    unfold hyperIntransCalls at hr ⊢
    split_ifs at hr ⊢ with h₄ h₅
    · rw [List.mem_singleton] at hr
      subst hr
      exact ⟨Or.inl rfl, fun e he => Or.inl he⟩
    · rw [List.mem_singleton] at hr
      subst hr
      exact ⟨Or.inl rfl, fun e he => Or.inl he⟩
    · rcases List.mem_append.1 hr with hr | hr
      · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hr
        exact ⟨Or.inl rfl, fun e he => Or.inl ((sublist_of_mem_hyperBundles hb).subset he)⟩
      · refine ⟨?_, fun e he => Or.inr ?_⟩
        · rcases iterCalls_answer hyperF _ D r hr with h | ⟨s, hs, h⟩
          · exact Or.inl h
          · exact Or.inr (Or.inr ⟨s, List.mem_append_right _ hs, h⟩)
        · obtain ⟨cl, hcl, hy⟩ := List.mem_map.1 (fst_mem_of_mem_iterCalls hr)
          rw [← hy] at he
          obtain ⟨b, hb, rfl⟩ := List.mem_map.1 he
          have hb' := mem_of_mem_ordClasses hcl hb
          exact ⟨(hyperBundleKey_subset _ b).trans ctx.sub₁, (⟨b, x.A \ minOrbit D x.A⟩, D),
            List.mem_append_left _ (List.mem_map_of_mem hb'), rfl⟩

/-- **Provenance of the calls of CL_Int**: each is on the coset `Δᵢρᵢ` or on `Label(Sᵢ)↑V` of a
hyperedge of `x`, relative to `D` or to the answer of an earlier call of CL_Int of the step. -/
theorem hyperIntCalls_provenance {intF : IntFn N} {x : HyperInst N} {D : LCoset N} :
    ∀ r ∈ hyperIntCalls liftLabel N intF x D,
      (∃ p ∈ x.K, r.1 = p.1 ∨ r.1 = liftLabel p.2) ∧
        (r.2 = D ∨ ∃ s ∈ hyperIntCalls liftLabel N intF x D, r.2 = intF s.1 s.2) := by
  intro r hr
  have hr' := hr
  unfold hyperIntCalls at hr ⊢
  split_ifs at hr ⊢ with h₁ h₂
  · exact absurd hr List.not_mem_nil
  · refine ⟨?_, iterCalls_answer intF _ D r hr⟩
    have h := fst_mem_of_mem_iterCalls hr
    unfold hyperBaseList at h
    obtain ⟨p, hp, hrp⟩ := List.mem_flatMap.1 h
    have hpK : p ∈ x.K := by
      rcases List.mem_append.1 hp with hp | hp
      · exact (List.mem_filter.1 hp).1
      · exact (List.mem_filter.1 hp).1
    rcases List.mem_cons.1 hrp with e | e
    · exact ⟨p, hpK, Or.inl e⟩
    · exact ⟨p, hpK, Or.inr (List.mem_singleton.1 e)⟩
  · exact absurd hr List.not_mem_nil

end Sizes

/-! ### The requests read by the one step function -/

section Assemble

variable {merge : ∀ {N : ℕ}, List (LCoset N) → LCoset N}
  {branches : ∀ {N : ℕ}, LCoset N → Finset (Fin N) → List (LCoset N)}
  {half : ∀ {N : ℕ}, LCoset N → Finset (Fin N) → Finset (Fin N)}
  {minOrbit : ∀ {N : ℕ}, LCoset N → Finset (Fin N) → Finset (Fin N)}
  {liftLabel : ∀ {N : ℕ}, Finset (Fin N) → LCoset N} {ser : ∀ {N : ℕ}, HFObj N → List ℕ}
  {point : ∀ N : ℕ, PointFn N} {diag : ∀ n : ℕ, PointFn (n + n) → DiagFn n → DiagFn n}
  {int : ∀ N : ℕ, DiagFn N → IntFn N}
  {set : ∀ N : ℕ, IntFn N → HyperFn N → SetFn N → SetFn N}
  {obj : ∀ N : ℕ, PointFn N → IntFn N → SetFn N → ObjFn N → ObjFn N}

/-- **The requests read at `.hyper N x D`** by the one step function `assemble` (for stages F7, F8):
the step depends on the recursion `g` only at `.int N T D'` for `(T, D') ∈ hyperIntCalls` and at
`.hyper N y D'` for `(y, D') ∈ hyperCalls`, both computed with the answers of `g` (the obligation
`hguard` of `fuelRec_eq_of_fix`, with `Reads` given by these lists at the fixed point). -/
theorem assemble_hyper_congr {g g' : Req → Ans} {N : ℕ} {x : HyperInst N} {D : LCoset N}
    (hi : ∀ r ∈ hyperIntCalls liftLabel N (intFn g N) x D,
      g' (.int N r.1 r.2) = g (.int N r.1 r.2))
    (hh : ∀ r ∈ hyperCalls branches half minOrbit ser N (hyperFn g N) x D,
      g' (.hyper N r.1 r.2) = g (.hyper N r.1 r.2)) :
    assemble point diag int (clHyper merge branches half minOrbit liftLabel ser) set obj g'
        (.hyper N x D) =
      assemble point diag int (clHyper merge branches half minOrbit liftLabel ser) set obj g
        (.hyper N x D) := by
  simp only [assemble]
  rw [clHyper_congr (intF := intFn g N) (hyperF := hyperFn g N)
    (fun r hr => by simp only [intFn, hi r hr]) (fun r hr => by simp only [hyperFn, hh r hr])]

end Assemble

end ShortestVectorLIP.Algorithm.SW19
