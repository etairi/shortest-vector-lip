import ShortestVectorLIP.WordRAM.SW19.CoSetCostR

/-!
# [SW19, Lemma 15] on the word RAM: the requests of the suspended transitive states (M9, W5)

`mem_suspensions_setCo` (`WordRAM/SW19/CoSet.lean`) describes the suspended states of CL_Set. The
cost of resuming a state of the transitive case depends on the answer to its request (its key and its
generators, `SetCostR.resumeCost_trans_eq`); this file adds the request: a suspension of the
transitive case is the pair (request of class `j`, state waiting for class `j` with the answers to the
classes before it). It proves no numbered statement of [SW19] or of the paper.

## Main results

* **`mem_suspensions_setCo_trans`**: every suspension `p` of CL_Set at `(x, Δρ)` whose state is of
  the transitive kind is `(.set N ys[j] Δρ, .trans N x Δρ ys j acc_j)` with `ys = transInsts …`,
  `j < |ys|` and `acc_j` the answers to the classes `0, …, j - 1` (most recent first).
-/

namespace ShortestVectorLIP.WordRAM.SW19W

open Algorithm Algorithm.SW19 Algorithm.SW19.CLSet

namespace CoSet

variable {O : MembershipOracle}

/-- **The suspensions of the transitive case of CL_Set, with their requests.** -/
theorem mem_suspensions_setCo_trans (f : Req → Ans) (N : ℕ) (x : SetInst N) (D : LCoset N)
    (p : Req × SetCoSt)
    (hp : p ∈ GYield.suspensions (setCo O).resume f (setCoBound O (.set N x D))
      ((setCo O).start (.set N x D)))
    {N' : ℕ} {x' : SetInst N'} {D' : LCoset N'} {ys' : List (SetInst N')} {j' : ℕ}
    {acc' : List (LCoset N')} (h2 : p.2 = .trans N' x' D' ys' j' acc') :
    ∃ (j : ℕ) (hj : j < (transInsts (branches O) half (liftRestr O) (ser O) x).length),
      p = (.set N (transInsts (branches O) half (liftRestr O) (ser O) x)[j] D,
        .trans N x D (transInsts (branches O) half (liftRestr O) (ser O) x) j
          (((transInsts (branches O) half (liftRestr O) (ser O) x).take j).map
            fun y => setFn f N y D).reverse) := by
  change p ∈ GYield.suspensions (setCoResume O) f (setCoBound O (.set N x D))
    (setCoStart O (.set N x D)) at hp
  rw [setCoStart_set, setCoBound_set] at hp
  by_cases h0 : x.L.isEmpty = true
  · rw [ite_eq_left h0] at hp
    obtain ⟨j, -, -, e⟩ :=
      mem_suspensions_iterStep (fun i a => setCoResume_iterInt _ i a) f _ 0 D p hp
    rw [h2] at e
    cases e
  rw [ite_eq_right h0] at hp
  by_cases h1 : x.A.card ≤ 1
  · rw [ite_eq_left h1] at hp
    obtain ⟨j, -, -, e⟩ :=
      mem_suspensions_iterStep (fun i a => setCoResume_iterInt _ i a) f _ 0 D p hp
    rw [h2] at e
    cases e
  rw [ite_eq_right h1] at hp
  by_cases h2' : 2 ≤ (ordClasses (fun p => ser O (tripleObj x.A x.C p)) x.L).length
  · rw [ite_eq_left h2'] at hp
    obtain ⟨j, -, -, e⟩ :=
      mem_suspensions_iterStep (fun i a => setCoResume_iterSet _ i a) f _ 0 D p hp
    rw [h2] at e
    cases e
  rw [ite_eq_right h2'] at hp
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
    · have hj' : j < ys.length := by simpa using hj
      refine ⟨j, hj', ?_⟩
      rw [e', take_map_ansOf_trans, List.getElem_map]
    · rw [setTransFin, GYield.suspensions_done] at hp'
      exact absurd hp' List.not_mem_nil
  rw [ite_eq_right h3] at hp
  by_cases h4 : x.L.all (fun p => decide (minOrbit p.2 x.A = minOrbit (setHd x).2 x.A)) = true
  · rw [ite_eq_left h4] at hp
    set bs := eqBundles minOrbit (liftRestr O) (ser O) x with hbs
    by_cases h5 : bs.length = x.L.length
    · rw [ite_eq_left h5] at hp
      obtain ⟨j, -, -, e⟩ :=
        mem_suspensions_iterStep (fun i a => setCoResume_iterSet _ i a) f _ 0 D p hp
      rw [h2] at e
      cases e
    rw [ite_eq_right h5] at hp
    by_cases h6 : bs.length = 1
    · rw [ite_eq_left h6] at hp
      obtain ⟨j, -, -, e⟩ :=
        mem_suspensions_iterStep (fun i a => setCoResume_iterSet _ i a) f _ 0 D p hp
      rw [h2] at e
      cases e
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
    · have e₂ := congrArg Prod.snd e'
      rw [h2] at e₂
      cases e₂
    · rw [setEqFin] at hp'
      obtain ⟨j, -, -, e'⟩ :=
        mem_suspensions_iterStep (fun i a => setCoResume_iterSet _ i a) f _ 0 D p hp'
      rw [h2] at e'
      cases e'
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
    · have e₂ := congrArg Prod.snd e'
      rw [h2] at e₂
      cases e₂
    · rw [setNeFin] at hp'
      obtain ⟨j, -, -, e'⟩ :=
        mem_suspensions_iterStep (fun i a => setCoResume_iterHyper _ i a) f _ 0 D p hp'
      rw [h2] at e'
      cases e'

end CoSet

end ShortestVectorLIP.WordRAM.SW19W
