import ShortestVectorLIP.Algorithm.SW19.CLSet
import ShortestVectorLIP.Algorithm.SW19.CLHyperCost

/-!
# [SW19, Lemma 15] CL_Set: the potentials of the self-calls (M9, F6, for F8)

**The potentials of the self-calls of one step of CL_Set sum to less than the potential of the
step** (`sum_clSetMeasure_clSetCalls_lt`). With [SW19]'s recurrence for the number of recursive
calls ("`R(|A*|, |A|, |L|) ≤ 1 + Σ R(…)`", p. 22), induction on the potential bounds the number of
steps of the recursion of CL_Set by the potential `2^{14 |A*|} (|A| + 1) (|L| + 1)³` (stage F8;
SW19's `T = 2^{14|A*|} |A| |L|³` with the shifts of plan §6, E4). The partition sizes
(`CLHyper.sum_length_bundles`, `CLHyper.sum_length_ordClasses`) and the cubic inequality come from
stage F5 (`Algorithm/SW19/CLHyperCost.lean`). `clSetMeasure_le` bounds the potential by sizes
alone, `2^{14 N} (N + 1) (|L| + 1)³`, for fuel bounds.

The cases (`clSetCalls`):

* unequal canonical triples, and "some `A_{i,1}` differ": at least two parts of total `|L|`, so
  `Σ (|Lᵢ| + 1)³ < (|L| + 1)³` (`sum_cube_lt_of_two_le`);
* `s = t`, `s = 1`: one call, with a smaller focus;
* `1 < s < t`: bundles of total `|L|` with focus `A₂` and classes of total `s` with focus `A₁`, both
  `|Aᵢ| + 1 ≤ |A|`; [SW19]'s cubic inequality `Σ (uᵢ + 1)³ + Σ (v_p + 1)³ ≤ (|L| + 1)³`
  (`CLHyper.cube_sum_le` of `Algorithm/SW19/CLHyperCost.lean`, plan §6, E4);
* transitive: the groups have total `≤ 2^{|A|} |L|` (`length_transBr_le`), so
  `Σ (|Lᵢ| + 1)³ ≤ (2^{|A|} |L| + 1)³` (`sum_cube_le_cube`), and the largest orbit drops to
  `⌈|A|/2⌉`: `2^{14⌈a/2⌉} (2^a t + 1)³ < 2^{14 a} (t + 1)³` for `a ≥ 2` (`pot_halving_lt`).
-/

namespace ShortestVectorLIP.Algorithm.SW19

open Equiv

namespace CLSet

/-! ### Arithmetic -/

section Arith

/-- Strict superadditivity of `n ↦ (n + 1)³` on parts of size at least one. -/
theorem cube_add_lt (a b : ℕ) : (a + 2) ^ 3 + (b + 2) ^ 3 < (a + b + 3) ^ 3 := by
  have h₁ := CLHyper.cube_convex a b
  have h₂ : (a + b + 3) ^ 3 = (a + b + 2) ^ 3 + 8 +
      (3 * (a + b) ^ 2 + 15 * (a + b) + 11) := by ring
  rw [h₂]
  omega

/-- Strict superadditivity of `n ↦ (n + 1)³` on parts of size at least one. -/
theorem cube_add_lt' {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (a + 1) ^ 3 + (b + 1) ^ 3 < (a + b + 1) ^ 3 := by
  obtain ⟨p, rfl⟩ : ∃ p, a = p + 1 := ⟨a - 1, by omega⟩
  obtain ⟨q, rfl⟩ : ∃ q, b = q + 1 := ⟨b - 1, by omega⟩
  have h := cube_add_lt p q
  have e1 : p + 1 + 1 = p + 2 := by omega
  have e2 : q + 1 + 1 = q + 2 := by omega
  have e3 : p + 1 + (q + 1) + 1 = p + q + 3 := by omega
  rw [e1, e2, e3]
  exact h

theorem one_le_sum_cons {y : ℕ} {u : List ℕ} (hu : ∀ x ∈ y :: u, 1 ≤ x) : 1 ≤ (y :: u).sum := by
  have := hu y List.mem_cons_self
  simp only [List.sum_cons]
  omega

/-- Superadditivity: `Σ (xᵢ + 1)³ ≤ (Σ xᵢ + 1)³` for parts of size at least one. -/
theorem sum_cube_le_cube : ∀ u : List ℕ, (∀ x ∈ u, 1 ≤ x) →
    (u.map fun x => (x + 1) ^ 3).sum ≤ (u.sum + 1) ^ 3
  | [], _ => by simp
  | x :: u, hu => by
    have ih := sum_cube_le_cube u fun z hz => hu z (List.mem_cons_of_mem _ hz)
    have hx := hu x List.mem_cons_self
    simp only [List.map_cons, List.sum_cons]
    rcases u with _ | ⟨y, u'⟩
    · simp
    · have hc := cube_add_lt' hx (one_le_sum_cons fun z hz => hu z (List.mem_cons_of_mem _ hz))
      linarith

/-- Strict superadditivity for at least two parts of size at least one. -/
theorem sum_cube_lt_of_two_le : ∀ u : List ℕ, (∀ x ∈ u, 1 ≤ x) → 2 ≤ u.length →
    (u.map fun x => (x + 1) ^ 3).sum < (u.sum + 1) ^ 3
  | [], _, h => by simp at h
  | x :: u, hu, h2 => by
    have ih := sum_cube_le_cube u fun z hz => hu z (List.mem_cons_of_mem _ hz)
    have hx := hu x List.mem_cons_self
    simp only [List.map_cons, List.sum_cons]
    rcases u with _ | ⟨y, u'⟩
    · simp at h2
    · have hc := cube_add_lt' hx (one_le_sum_cons fun z hz => hu z (List.mem_cons_of_mem _ hz))
      linarith

end Arith

/-! ### The potentials of the self-calls -/

section Pot

variable {N : ℕ}

theorem clSetMeasure_pos (x : SetInst N) (D : LCoset N) : 0 < clSetMeasure N x D := by
  unfold clSetMeasure
  positivity

/-- **The potential is bounded by sizes alone** (for fuel bounds; `clSetMeasure` itself is not
computable): `2^{14 N} (N + 1) (|L| + 1)³`. -/
theorem clSetMeasure_le (x : SetInst N) (D : LCoset N) :
    clSetMeasure N x D ≤ 2 ^ (14 * N) * (N + 1) * (x.L.length + 1) ^ 3 := by
  have ho : orbMax x ≤ N := orbMax_le fun p _ => maxOrbit_le fun v _ =>
    (Finset.card_le_univ (orbitSet p.2.group v)).trans_eq (Fintype.card_fin N)
  have hA : x.A.card ≤ N := (Finset.card_le_univ x.A).trans_eq (Fintype.card_fin N)
  have h₁ : 2 ^ (14 * orbMax x) ≤ 2 ^ (14 * N) := Nat.pow_le_pow_right (by norm_num) (by omega)
  unfold clSetMeasure
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul h₁ (by omega))

/-- Bounding the potentials of a list of instances by a common orbit bound `O`, a common focus
bound `c`, and the cubes of their sizes. -/
theorem sum_measure_le {ys : List (SetInst N)} {O c : ℕ} (D' : LCoset N)
    (ho : ∀ y ∈ ys, orbMax y ≤ O) (hc : ∀ y ∈ ys, y.A.card + 1 ≤ c) :
    (ys.map fun y => clSetMeasure N y D').sum ≤
      2 ^ (14 * O) * c * (ys.map fun y => (y.L.length + 1) ^ 3).sum := by
  rw [← List.sum_map_mul_left]
  refine List.sum_le_sum fun y hy => ?_
  have h₁ : 2 ^ (14 * orbMax y) ≤ 2 ^ (14 * O) := Nat.pow_le_pow_right (by norm_num) (by
    have := ho y hy
    omega)
  unfold clSetMeasure
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul h₁ (hc y hy))

variable {merge : ∀ {N : ℕ}, List (LCoset N) → LCoset N}
  {branches : ∀ {N : ℕ}, LCoset N → Finset (Fin N) → List (LCoset N)}
  {half : ∀ {N : ℕ}, LCoset N → Finset (Fin N) → Finset (Fin N)}
  {minOrbit : ∀ {N : ℕ}, LCoset N → Finset (Fin N) → Finset (Fin N)}
  {liftRestr : ∀ {N : ℕ}, LCoset N → Finset (Fin N) → LCoset N}
  {ser : ∀ {N : ℕ}, HFObj N → List ℕ}

/-- At least two nonempty parts of `L`, same focus, no larger orbits: the potentials sum to less. -/
theorem sum_measure_parts_lt {x : SetInst N} {D D' : LCoset N}
    {cs : List (List (LCoset N × LCoset N))}
    (hsum : (cs.map List.length).sum = x.L.length) (hne : ∀ c ∈ cs, c ≠ [])
    (h2 : 2 ≤ cs.length) (ho : ∀ c ∈ cs, orbMax ⟨c, x.A, x.C⟩ ≤ orbMax x) :
    ((cs.map fun c => (⟨c, x.A, x.C⟩ : SetInst N)).map fun y => clSetMeasure N y D').sum <
      clSetMeasure N x D := by
  have h₁ := sum_measure_le (ys := cs.map fun c => (⟨c, x.A, x.C⟩ : SetInst N))
    (O := orbMax x) (c := x.A.card + 1) D'
    (fun y hy => by obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hy; exact ho c hc)
    (fun y hy => by obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hy; exact le_rfl)
  have e : ((cs.map fun c => (⟨c, x.A, x.C⟩ : SetInst N)).map fun y => (y.L.length + 1) ^ 3) =
      (cs.map List.length).map fun n => (n + 1) ^ 3 := by
    rw [List.map_map, List.map_map]
    rfl
  rw [e] at h₁
  have h₂ := sum_cube_lt_of_two_le (cs.map List.length)
    (fun n hn => by
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hn
      exact List.length_pos_iff.2 (hne c hc))
    (by rw [List.length_map]; exact h2)
  rw [hsum] at h₂
  calc _ ≤ _ := h₁
    _ < 2 ^ (14 * orbMax x) * (x.A.card + 1) * (x.L.length + 1) ^ 3 :=
      Nat.mul_lt_mul_of_pos_left h₂ (by positivity)

/-- **The potentials of the self-calls of one step sum to less than the potential of the step**
([SW19, p. 22], with plan §6, E4 and the halving of E8 in the transitive case). -/
theorem sum_clSetMeasure_clSetCalls_lt (hbr : BranchesSpec branches) (hhalf : HalfSpec half)
    (hmo : MinOrbitSpec minOrbit) (hlr : LiftRestrSpec liftRestr) (hser : SerSpec ser)
    {setF : SetFn N} {x : SetInst N} {D : LCoset N} (hx : setValid x D) (D' : LCoset N) :
    ((clSetCalls branches half minOrbit liftRestr ser N setF x D).map fun y =>
      clSetMeasure N y D').sum < clSetMeasure N x D := by
  have hpos := clSetMeasure_pos x D
  unfold clSetCalls
  split_ifs with h0 h1 h2 h3 h4 h5 h6
  · simpa using hpos
  · simpa using hpos
  · -- unequal canonical triples
    exact sum_measure_parts_lt (CLHyper.sum_length_ordClasses _ _)
      (fun c hc => ne_nil_of_mem_ordClasses hc) h2
      fun c hc => orbMax_sublist (sublist_of_mem_ordClasses hc)
  · -- the transitive case
    obtain ⟨hne, htwo, hD⟩ := sit_of_cases hser h0 h1 h2
    have hs : TransSit minOrbit x D := ⟨hx, hne, htwo, hD, h3⟩
    have h₁ := sum_measure_le (ys := transInsts branches half liftRestr ser x)
      (O := (x.A.card + 1) / 2) (c := x.A.card + 1) D'
      (fun y hy => by
        obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hy
        exact orbMax_transInst_le hbr hhalf hs hb)
      (fun y hy => by obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hy; exact le_rfl)
    have hlen : (transInsts branches half liftRestr ser x).map (fun y => (y.L.length + 1) ^ 3) =
        ((transBundles branches half liftRestr ser x).map List.length).map
          fun n => (n + 1) ^ 3 := by
      rw [transInsts, List.map_map, List.map_map]
      rfl
    rw [hlen] at h₁
    have h₂ := sum_cube_le_cube ((transBundles branches half liftRestr ser x).map List.length)
      fun n hn => by
        obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hn
        exact List.length_pos_iff.2 (ne_nil_of_mem_bundles hb)
    have hk : ((transBundles branches half liftRestr ser x).map List.length).sum ≤
        x.L.length * 2 ^ x.A.card := by
      rw [transBundles, CLHyper.sum_length_bundles]
      exact length_transBr_le hbr hhalf hs
    have h₃ := pot_halving_lt htwo hk le_rfl (hs.card_le_orbMax hmo)
      (by omega : 0 < x.A.card + 1)
    calc _ ≤ _ := h₁
      _ ≤ 2 ^ (14 * ((x.A.card + 1) / 2)) * (x.A.card + 1) *
          (((transBundles branches half liftRestr ser x).map List.length).sum + 1) ^ 3 :=
        Nat.mul_le_mul_left _ h₂
      _ < _ := h₃
  · -- `s = t`
    obtain ⟨hne, htwo, hD⟩ := sit_of_cases hser h0 h1 h2
    have hs : IntrSit minOrbit x D := ⟨hx, hne, htwo, hD, h3⟩
    simpa using (eqInstT_valid hmo hser hlr hs (allEq_iff_all.2 h4) h5 D').2
  · -- `s = 1`
    obtain ⟨hne, htwo, hD⟩ := sit_of_cases hser h0 h1 h2
    have hs : IntrSit minOrbit x D := ⟨hx, hne, htwo, hD, h3⟩
    simpa using (eqInstOne_valid hmo hser hlr hs (allEq_iff_all.2 h4) h6 D').2
  · -- `1 < s < t`
    obtain ⟨hne, htwo, hD⟩ := sit_of_cases hser h0 h1 h2
    have hs : IntrSit minOrbit x D := ⟨hx, hne, htwo, hD, h3⟩
    have hall := allEq_iff_all.2 h4
    have hbu := sum_measure_le
      (ys := (eqBundles minOrbit liftRestr ser x).map (eqBundleInst minOrbit x))
      (O := orbMax x) (c := x.A.card) D'
      (fun y hy => by
        obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hy
        exact orbMax_le fun p hp => (maxOrbit_mono Finset.sdiff_subset).trans
          (maxOrbit_le_orbMax ((sublist_of_mem_bundles hb).subset hp)))
      (fun y hy => by
        obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hy
        exact hs.card_a2_lt hmo)
    have hcl := sum_measure_le (ys := eqClassInsts minOrbit liftRestr ser setF x D)
      (O := orbMax x) (c := x.A.card) D'
      (fun y hy => by
        obtain ⟨cl, hcl, rfl⟩ := sublist_of_mem_eqClassInsts hy
        refine orbMax_le fun e he => ?_
        obtain ⟨b, hb, rfl⟩ := List.mem_map.1 he
        exact maxOrbit_eqGamma_le hmo hlr hs hall ((sublist_of_mem_ordClasses hcl).subset hb))
      (fun y hy => by
        obtain ⟨cl, hcl, rfl⟩ := sublist_of_mem_eqClassInsts hy
        exact hs.card_a1_lt hmo)
    have hu : ((eqBundles minOrbit liftRestr ser x).map (eqBundleInst minOrbit x)).map
        (fun y => (y.L.length + 1) ^ 3) =
        ((eqBundles minOrbit liftRestr ser x).map List.length).map fun n => (n + 1) ^ 3 := by
      rw [List.map_map, List.map_map]
      rfl
    have hv : (eqClassInsts minOrbit liftRestr ser setF x D).map (fun y => (y.L.length + 1) ^ 3) =
        ((ordClasses (eqFormKey minOrbit ser setF x D) (eqBundles minOrbit liftRestr ser x)).map
          List.length).map fun n => (n + 1) ^ 3 := by
      rw [eqClassInsts, List.map_map, List.map_map]
      exact List.map_congr_left fun cl _ => by simp only [Function.comp_apply, List.length_map]
    rw [hu] at hbu
    rw [hv] at hcl
    have hsumu : ((eqBundles minOrbit liftRestr ser x).map List.length).sum = x.L.length :=
      CLHyper.sum_length_bundles _ _
    have hsumv : ((ordClasses (eqFormKey minOrbit ser setF x D)
        (eqBundles minOrbit liftRestr ser x)).map List.length).sum =
        (eqBundles minOrbit liftRestr ser x).length :=
      CLHyper.sum_length_ordClasses _ _
    have hpos : 0 < (eqBundles minOrbit liftRestr ser x).length := by
      obtain ⟨b, hb, -⟩ := exists_mem_bundles (key := eqKey minOrbit liftRestr ser x) hs.hd_mem
      exact List.length_pos_iff.2 (List.ne_nil_of_mem hb)
    have hslen : 2 ≤ (eqBundles minOrbit liftRestr ser x).length :=
      Nat.lt_of_le_of_ne hpos fun e => h6 e.symm
    have hst : (eqBundles minOrbit liftRestr ser x).length < x.L.length :=
      lt_of_le_of_ne (length_bundles_le _ _) h5
    have hcube := CLHyper.cube_sum_le ((eqBundles minOrbit liftRestr ser x).map List.length)
      ((ordClasses (eqFormKey minOrbit ser setF x D)
        (eqBundles minOrbit liftRestr ser x)).map List.length)
      (fun n hn => by
        obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hn
        exact List.length_pos_iff.2 (ne_nil_of_mem_bundles hb))
      (fun n hn => by
        obtain ⟨cl, hcl, rfl⟩ := List.mem_map.1 hn
        exact List.length_pos_iff.2 (ne_nil_of_mem_ordClasses hcl))
      (by rw [hsumv, List.length_map]) (by rw [List.length_map]; exact hslen)
      (by rw [List.length_map, hsumu]; exact hst)
    rw [hsumu] at hcube
    rw [List.map_append, List.sum_append]
    calc _ ≤ 2 ^ (14 * orbMax x) * x.A.card *
          (((eqBundles minOrbit liftRestr ser x).map List.length).map fun n => (n + 1) ^ 3).sum +
          2 ^ (14 * orbMax x) * x.A.card * (((ordClasses (eqFormKey minOrbit ser setF x D)
            (eqBundles minOrbit liftRestr ser x)).map List.length).map
              fun n => (n + 1) ^ 3).sum :=
          Nat.add_le_add hbu hcl
      _ = 2 ^ (14 * orbMax x) * x.A.card *
          ((((eqBundles minOrbit liftRestr ser x).map List.length).map fun n => (n + 1) ^ 3).sum +
          (((ordClasses (eqFormKey minOrbit ser setF x D)
            (eqBundles minOrbit liftRestr ser x)).map List.length).map
              fun n => (n + 1) ^ 3).sum) := (Nat.mul_add _ _ _).symm
      _ ≤ 2 ^ (14 * orbMax x) * x.A.card * (x.L.length + 1) ^ 3 := Nat.mul_le_mul_left _ hcube
      _ < 2 ^ (14 * orbMax x) * (x.A.card + 1) * (x.L.length + 1) ^ 3 := by
          apply Nat.mul_lt_mul_of_pos_right _ (by positivity)
          exact Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) (by positivity)
  · -- some `A_{i,1}` differ
    obtain ⟨hne, htwo, hD⟩ := sit_of_cases hser h0 h1 h2
    have hs : IntrSit minOrbit x D := ⟨hx, hne, htwo, hD, h3⟩
    exact sum_measure_parts_lt (CLHyper.sum_length_bundles _ _)
      (fun c hc => ne_nil_of_mem_bundles hc)
      (two_le_length_neBundles hs fun e => h4 (allEq_iff_all.1 e))
      fun c hc => orbMax_sublist (sublist_of_mem_bundles hc)

end Pot

end CLSet

end ShortestVectorLIP.Algorithm.SW19
