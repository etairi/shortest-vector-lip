import ShortestVectorLIP.WordRAM.SW19.CoCostSet

/-!
# [SW19, Lemma 15] on the word RAM: the cost fact of CL_Set (M9, W7)

The resume bound of the transitions `setTrans C` of CL_Set in the cost shape of
`WordRAM/SW19/CoCostBound.lean`, at every suspended state of a request of `SizeOK N s`
(`mem_suspensions_setCo`, `mem_suspensions_setCo_trans`): the iterated states
(`SetCostR.iterCost_closed`), the collections of kinds `4`, `5` (`SetCostR.resumeCost_eqMix_le`,
`resumeCost_ne_le`, `bundle_params_le`, `collectCost_closed`) and the transitive states
(`SetCostR.resumeCost_trans_eq`, `BranchCost.resumeTimeOf_closed`, `resumeAllocOf_closed`, the
builder `setObjW`; the answers obey `GensOK`). With the start bound (`CostSet.cost_set_start`) this
gives `costProcOK_set`. It proves no numbered statement of [SW19] or of the paper.

* **`costProcOK_set`**: `CostProcOK O (setProc O).bound (setTrans C)`.
-/

namespace ShortestVectorLIP.WordRAM.SW19W

open ShortestVectorLIP.WordRAM Algorithm Algorithm.SW19 Algorithm.SW19.CLSet CoSet

variable {O : MembershipOracle}

namespace CostSet

/-- The generators of the list of a CL_Set request of `SizeOK N s`. -/
theorem setGens_le_spb {N s : ℕ} {xs : SetInst N} {D : LCoset N}
    (hs : SizeOK N s (.set N xs D)) :
    setGens xs.L ≤ setParamBound N s * (2 * setParamBound N s) := by
  obtain ⟨-, hL, -, -, -, -, hE⟩ := hs.set_le
  have h1 : setGens xs.L ≤ xs.L.length * (2 * sizeGens N s) := by
    unfold setGens
    exact sum_map_le_mul fun p hp => by have := hE p hp; omega
  have hLm : sizeLen N s ≤ sizeLen N s * 2 ^ N := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos N)
  exact h1.trans (Nat.mul_le_mul (hL.trans (hLm.trans le_spb1)) (Nat.mul_le_mul_left 2 le_spb2))

/-- The entries of a CL_Set request of `SizeOK N s`. -/
theorem length_le_spb {N s : ℕ} {xs : SetInst N} {D : LCoset N}
    (hs : SizeOK N s (.set N xs D)) : xs.L.length ≤ setParamBound N s := by
  obtain ⟨-, hL, -⟩ := hs.set_le
  exact hL.trans ((Nat.le_mul_of_pos_right _ (Nat.two_pow_pos N)).trans le_spb1)

/-- Quantities bounded by `P`, `P (P + 1)` and `P (2P)` for a shaped `P` are shaped. -/
theorem shaped_of_le_spb : ∃ c d, ∀ N s : ℕ, N ≤ s → ∀ x : ℕ,
    x ≤ 5 * (N + setParamBound N s) + (N + setParamBound N s) * (2 * (N + setParamBound N s)) +
      (N + setParamBound N s) * ((N + setParamBound N s) + 1) → x ≤ costShape c d N s := by
  obtain ⟨c, d, h⟩ := setParamBound_le
  exact ⟨_, _, fun N s hN x hx => by
    have hP := h N s hN
    have h1 : 1 ≤ costShape 1 0 N s := le_costShape_const 1 N s
    have h2 : 2 ≤ costShape 2 0 N s := le_costShape_const 2 N s
    have h5 : 5 ≤ costShape 5 0 N s := le_costShape_const 5 N s
    exact hx.trans (costShape_add_le (costShape_add_le (costShape_mul_le h5 hP)
      (costShape_mul_le hP (costShape_mul_le h2 hP))) (costShape_mul_le hP (costShape_add_le hP h1)))⟩

/-! ### The iterated states -/

theorem cost_set_iter : ∃ A e, ∀ N s : ℕ, N ≤ s → SetCostR.iterCostOf N ≤ costShape A e N s := by
  obtain ⟨A, e, h⟩ := SetCostR.iterCost_closed
  exact ⟨_, _, fun N s hN => (h N).trans (costShape_poly A e (le_costShape_size hN))⟩

/-! ### The collections -/

theorem cost_set_collect (C : MembershipCode O) :
    ∃ A e, ∀ (N s : ℕ) (xs : SetInst N) (D : LCoset N) (bs : List (List (LCoset N × LCoset N)))
      (mk : List (LCoset N × LCoset N) → SetInst N), N ≤ s → SizeOK N s (.set N xs D) →
      (∀ b ∈ bs, b.Sublist xs.L) → (∀ b, (mk b).L = b) →
      (∀ b, b.Sublist xs.L → Keys.objSize (setEmb (mk b)) ≤ sizeSerObj N s) →
      bs.length ≤ xs.L.length →
      SetCostR.collectCostOf C N bs.length (CollectResumeW.tmOf (bs.map mk))
        (CollectResumeW.gmOf (bs.map mk)) (CollectResumeW.nmOf (bs.map mk)) ≤ costShape A e N s := by
  obtain ⟨A, e, h⟩ := SetCostR.collectCost_closed C
  obtain ⟨c, d, hcd⟩ := shaped_of_le_spb
  exact ⟨_, _, fun N s xs D bs mk hN hs hbs hmk hB hlen => by
    obtain ⟨htm, hgm, hnm⟩ := SetCostR.bundle_params_le xs bs hbs mk hmk (sizeSerObj N s) hB
    obtain ⟨P, hP⟩ : ∃ P, P = N + setParamBound N s := ⟨_, rfl⟩
    have hL := length_le_spb hs
    have hG := setGens_le_spb hs
    have hS : sizeSerObj N s ≤ setParamBound N s := le_spb3
    have hPP : setParamBound N s * (2 * setParamBound N s) ≤ P * (2 * P) :=
      Nat.mul_le_mul (by omega) (by omega)
    have hx : N + bs.length + CollectResumeW.tmOf (bs.map mk) + CollectResumeW.gmOf (bs.map mk) +
        CollectResumeW.nmOf (bs.map mk) ≤ 5 * P + P * (2 * P) + P * (P + 1) := by
      have := Nat.zero_le (P * (P + 1))
      omega
    rw [hP] at hx
    exact (h _ _ _ _ _).trans (costShape_poly A e (hcd N s hN _ hx))⟩

/-! ### The transitive states -/

theorem cost_set_trans (C : MembershipCode O) :
    ∃ A e, ∀ (N s : ℕ) (f : Req → Ans) (xs : SetInst N) (D : LCoset N) (j : ℕ)
      (hj : j < (transInsts (branches O) half (liftRestr O) (ser O) xs).length), N ≤ s →
      SizeOK N s (.set N xs D) → (∀ t, GensOK f t) →
      SetResumeW.resumeCost C (.trans N xs D (transInsts (branches O) half (liftRestr O) (ser O) xs)
          j (((transInsts (branches O) half (liftRestr O) (ser O) xs).take j).map
            fun y => setFn f N y D).reverse)
        (f (.set N (transInsts (branches O) half (liftRestr O) (ser O) xs)[j] D)) ≤
        costShape A e N s := by
  obtain ⟨A1, e1, h1⟩ := BranchCost.resumeTimeOf_closed C
  obtain ⟨A2, e2, h2⟩ := BranchCost.resumeAllocOf_closed C
  obtain ⟨A3, e3, h3⟩ := SetCostR.setObj_time_closed
  obtain ⟨A4, e4, h4⟩ := SetCostR.setObj_alloc_closed
  obtain ⟨c, d, hcd⟩ := shaped_of_le_spb
  exact ⟨_, _, fun N s f xs D j hj hN hs hg => by
    set ys := transInsts (branches O) half (liftRestr O) (ser O) xs with hys
    set r : Req := .set N xs D with hr
    set acc := ((ys.take j).map fun y => setFn f N y D).reverse with hacc
    set a := f (.set N ys[j] D) with ha
    rw [SetCostR.resumeCost_trans_eq]
    obtain ⟨P, hP⟩ : ∃ P, P = N + setParamBound N s := ⟨_, rfl⟩
    obtain ⟨-, -, -, -, hD, -, -⟩ := hs.set_le
    have hL := length_le_spb hs
    have hG := setGens_le_spb hs
    have hgs : sizeGens N s ≤ setParamBound N s := le_spb2
    have hPP : setParamBound N s * (2 * setParamBound N s) ≤ P * (2 * P) :=
      Nat.mul_le_mul (by omega) (by omega)
    -- the object, the key
    have hn : Keys.objSize (reqObj r) ≤ sizeSerObj N s := hs.objSize_setPair_le
    have hn' : Keys.objSize (reqObj r) ≤ setParamBound N s := hn.trans le_spb3
    have hκ : (brKey O r (a.get N)).length ≤ setParamBound N s :=
      (BranchCost.key_length_le (O := O) r (a.get N)).trans
        ((Nat.mul_le_mul_left _ hn).trans le_spb4)
    -- the answers of least key
    have hacc_len : acc.length = j := by
      rw [hacc, List.length_reverse, List.length_map, List.length_take]; omega
    have hys_len : ys.length ≤ setParamBound N s := by
      have e : ys.length = (transBundles (branches O) half (liftRestr O) (ser O) xs).length := by
        rw [hys, transInsts, List.length_map]
      have h5 := length_transBundles_le O half xs
      have h6 : xs.L.length * 2 ^ N ≤ sizeLen N s * 2 ^ N :=
        Nat.mul_le_mul_right _ (hs.set_le.2.1)
      have h7 : sizeLen N s * 2 ^ N ≤ setParamBound N s := le_spb1
      omega
    have hLs : (minSel (brKey O r) (a.get N :: acc)).length ≤ setParamBound N s := by
      refine (ShortestVectorLIP.WordRAM.SW19W.length_minSel_le (key := brKey O r)
        (a.get N :: acc)).trans ?_
      show acc.length + 1 ≤ setParamBound N s
      omega
    have hgen : ∀ c ∈ minSel (brKey O r) (a.get N :: acc), c.2.length ≤ setParamBound N s := by
      intro c hc
      have hc' := mem_of_mem_minSel hc
      have hb : ∀ y : SetInst N, ((f (.set N y D)).get N).2.length ≤ setParamBound N s := fun y => by
        have := hg (.set N y D)
        unfold GensOK reqDGens reqGensBound at this
        have hsq := sq_le_sizeGens N s
        exact this.trans (max_le (hD.trans hgs) (hsq.trans hgs))
      rcases List.mem_cons.1 hc' with rfl | hc'
      · exact hb _
      · obtain ⟨y, -, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hc')
        exact hb y
    have hGs : (((minSel (brKey O r) (a.get N :: acc)).reverse.map fun c => c.2.length + 1).sum) ≤
        P * (P + 1) := by
      refine (sum_map_le_mul (c := setParamBound N s + 1) fun c hc => ?_).trans ?_
      · have := hgen c (List.mem_reverse.1 hc); omega
      · rw [List.length_reverse]
        exact Nat.mul_le_mul (by omega) (by omega)
    -- the four polynomial terms
    have x1 : N + Keys.objSize (reqObj r) + (brKey O r (a.get N)).length +
        (minSel (brKey O r) (a.get N :: acc)).length +
        (((minSel (brKey O r) (a.get N :: acc)).reverse.map fun c => c.2.length + 1).sum) ≤
        5 * P + P * (2 * P) + P * (P + 1) := by
      have := Nat.zero_le (P * (2 * P)); omega
    have x2 : N + Keys.objSize (reqObj r) + (minSel (brKey O r) (a.get N :: acc)).length +
        (((minSel (brKey O r) (a.get N :: acc)).reverse.map fun c => c.2.length + 1).sum) ≤
        5 * P + P * (2 * P) + P * (P + 1) := by
      have := Nat.zero_le (P * (2 * P)); omega
    have x3 : N + xs.L.length + setGens xs.L + D.2.length ≤
        5 * P + P * (2 * P) + P * (P + 1) := by
      have := Nat.zero_le (P * (P + 1)); omega
    rw [hP] at x1 x2 x3
    have t1 := (h1 (setObjW.time r) _ _ _ _ _).trans (costShape_add_le ((h3 N xs D).trans
      (costShape_poly A3 e3 (hcd N s hN _ x3))) (costShape_poly A1 e1 (hcd N s hN _ x1)))
    have t2 := (h2 (setObjW.alloc r) _ _ _ _).trans (costShape_add_le ((h4 N xs D).trans
      (costShape_poly A4 e4 (hcd N s hN _ x3))) (costShape_poly A2 e2 (hcd N s hN _ x2)))
    exact costShape_add_le (costShape_add_le t1 t2) (le_costShape_const 30 N s)⟩

/-! ### The cost fact -/

/-- The resume bound of CL_Set. -/
theorem cost_set_resume (C : MembershipCode O) :
    ∃ A e, CostResumeOK O (setProc O).bound (setTrans C) A e := by
  obtain ⟨Ai, ei, hi⟩ := cost_set_iter
  obtain ⟨Ac, ec, hc⟩ := cost_set_collect C
  obtain ⟨At, et, ht⟩ := cost_set_trans C
  refine ⟨Ai + Ac + At, max ei (max ec et), fun w N s f r r' st hr hN hs hg _ _ hp => ?_⟩
  cases r with
  | set M xs D =>
    obtain ⟨hM, -⟩ := hs.set_le
    subst hM
    show SetResumeW.resumeCost C st (f r') ≤ _
    have hit : SetCostR.iterCostOf M ≤ costShape (Ai + Ac + At) (max ei (max ec et)) M s :=
      costShape_le_of_le (hi M s hN) (by omega) (by omega)
    have hcol : ∀ (bs : List (List (LCoset M × LCoset M)))
        (mk : List (LCoset M × LCoset M) → SetInst M), (∀ b, (mk b).L = b) →
        (∀ b, b.Sublist xs.L → Keys.objSize (setEmb (mk b)) ≤ sizeSerObj M s) →
        (∀ b ∈ bs, b.Sublist xs.L) → bs.length ≤ xs.L.length →
        SetCostR.collectCostOf C M bs.length (CollectResumeW.tmOf (bs.map mk))
          (CollectResumeW.gmOf (bs.map mk)) (CollectResumeW.nmOf (bs.map mk)) ≤
          costShape (Ai + Ac + At) (max ei (max ec et)) M s :=
      fun bs mk hmk hB hbs hlen => costShape_le_of_le
        (hc M s xs D bs mk hN hs hbs hmk hB hlen) (by omega) (by omega)
    rcases mem_suspensions_setCo f M xs D (r', st) hp with ⟨j, -, h⟩ | ⟨j, -, h⟩ | ⟨j, -, h⟩ |
      h | h | ⟨j, -, h⟩ | ⟨j, -, h⟩ | ⟨j, hj, h⟩ | ⟨j, hj, h⟩ | ⟨j, hj, h⟩
    · dsimp only at h; subst h; exact hit
    · dsimp only at h; subst h; exact hit
    · dsimp only at h; subst h; exact hit
    · dsimp only at h; subst h; exact hit
    · dsimp only at h; subst h; exact hit
    · dsimp only at h; subst h; exact hit
    · dsimp only at h; subst h; exact hit
    · obtain ⟨j', hj', e⟩ := mem_suspensions_setCo_trans f M xs D (r', st) hp h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      exact costShape_le_of_le (ht M s f xs D j' hj' hN hs hg) (by omega) (by omega)
    · dsimp only at h; subst h
      exact (SetCostR.resumeCost_eqMix_le C xs D _ _ _ _).trans
        (hcol _ _ (fun _ => rfl) (fun b hb => hs.objSize_setEmb_le hb _ _)
          (fun b hb => SetCostR.sublist_of_mem_bundles hb) (length_bundles_le _ _))
    · dsimp only at h; subst h
      exact (SetCostR.resumeCost_ne_le C xs D _ _ _ _).trans
        (hcol _ _ (fun _ => rfl) (fun b hb => hs.objSize_setEmb_le hb _ _)
          (fun b hb => SetCostR.sublist_of_mem_bundles hb) (length_bundles_le _ _))
  | point N v D => simp [Req.rank] at hr
  | diag n A D => simp [Req.rank] at hr
  | int N T D => simp [Req.rank] at hr
  | hyper N x D => simp [Req.rank] at hr
  | obj N X D => simp [Req.rank] at hr

end CostSet

/-- **The cost fact of CL_Set**: single exponential in the degree (the branches of the transitive
case), polynomial in the size. -/
theorem costProcOK_set (C : MembershipCode O) : CostProcOK O (setProc O).bound (setTrans C) :=
  CostProcOK.of (CostSet.cost_set_start C) (CostSet.cost_set_resume C)

end ShortestVectorLIP.WordRAM.SW19W
