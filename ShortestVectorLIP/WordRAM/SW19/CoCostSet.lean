import ShortestVectorLIP.WordRAM.SW19.CoSetCost
import ShortestVectorLIP.WordRAM.SW19.CoCostProcs

/-!
# [SW19, Lemma 15] on the word RAM: the start bound of CL_Set (M9, W7)

The start bound of the transitions `setTrans C` of CL_Set in the cost shape of
`WordRAM/SW19/CoCostBound.lean`: for every request `.set N x D` with `SizeOK N s`, the parameters
of `x` (`CoSet.SetCostS.StartParamsLE`) are at most `|L| 2^N + sizeGens + sizeSerObj +
(N³ + N + 3) sizeSerObj + 2^N` by the bounds of F8 (`SizeOK.set_le`, `objSize_vsetObj_le`,
`SizeOK.objSize_tripleObj_le`, `length_transBr_le_mul`, `transBr_gens_le`,
`objSize_liftRestr_obj_le`, `length_ser_le`, `length_subsetOrbit_le_two_pow`), so
`startCost_closed` gives a single-exponential bound. It proves no numbered statement of [SW19] or
of the paper.

* `CostSet.keyMax_le`, `CostSet.objSize_tripleRelObj`.
* **`CostSet.cost_set_start`**: `∃ A e, CostStartOK (setTrans C) A e`.
-/

namespace ShortestVectorLIP.WordRAM.SW19W

open ShortestVectorLIP.WordRAM Algorithm Algorithm.SW19 Algorithm.SW19.CLSet CoSet

variable {O : MembershipOracle}

namespace CostSet

/-- A bound on all keys bounds their largest length. -/
theorem keyMax_le {ks : List (List ℕ)} {B : ℕ} (h : ∀ s ∈ ks, s.length ≤ B) : keyMax ks ≤ B := by
  induction ks with
  | nil => simp [keyMax]
  | cons k ks ih =>
    simp only [keyMax, List.map_cons, List.foldr_cons] at ih ⊢
    exact max_le (h k List.mem_cons_self) (ih fun s hs => h s (List.mem_cons_of_mem _ hs))

/-- The relabeled triple has the tree size of the canonical triple. -/
theorem objSize_tripleRelObj {N : ℕ} (A C : Finset (Fin N)) (p : LCoset N × LCoset N) :
    Keys.objSize (tripleRelObj A C p) = Keys.objSize (tripleObj A C p) := by
  rw [objSize_tripleObj]
  simp only [tripleRelObj, Keys.objSize, Keys.objListSize, SW19W.objSize_relabelObj,
    objSize_vsetObj, objSize_coset_obj, hyperRelCoset, List.length_map]
  omega

/-- The parameter bound of a CL_Set request of `SizeOK N s`. -/
def setParamBound (N s : ℕ) : ℕ :=
  sizeLen N s * 2 ^ N + sizeGens N s + sizeSerObj N s +
    (N * N * N + N + 3) * sizeSerObj N s + 2 ^ N

section Bound

variable {N s : ℕ}

theorem le_spb1 : sizeLen N s * 2 ^ N ≤ setParamBound N s := by
  unfold setParamBound; exact le_add_right (le_add_right (le_add_right (le_add_right le_rfl)))

theorem le_spb2 : sizeGens N s ≤ setParamBound N s := by
  unfold setParamBound; exact le_add_right (le_add_right (le_add_right (le_add_left le_rfl)))

theorem le_spb3 : sizeSerObj N s ≤ setParamBound N s := by
  unfold setParamBound; exact le_add_right (le_add_right (le_add_left le_rfl))

theorem le_spb4 : (N * N * N + N + 3) * sizeSerObj N s ≤ setParamBound N s := by
  unfold setParamBound; exact le_add_right (le_add_left le_rfl)

theorem le_spb5 : 2 ^ N ≤ setParamBound N s := by
  unfold setParamBound; exact le_add_left le_rfl

end Bound

/-- **The parameters of a CL_Set request of `SizeOK N s`** are at most `setParamBound N s`. -/
theorem startParamsLE_of_sizeOK {N s : ℕ} {xs : SetInst N} {D : LCoset N}
    (hs : SizeOK N s (.set N xs D)) : SetCostS.StartParamsLE O xs (setParamBound N s) := by
  obtain ⟨-, hL, -, -, -, -, hE⟩ := hs.set_le
  have hLm : sizeLen N s ≤ sizeLen N s * 2 ^ N := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos N)
  have hK : ∀ X : HFObj N, Keys.objSize X ≤ sizeSerObj N s →
      (ser O X).length ≤ setParamBound N s := fun X hX =>
    ((length_ser_le O X).trans (Nat.mul_le_mul_left _ hX)).trans le_spb4
  refine ⟨hL.trans (hLm.trans le_spb1), (objSize_vsetObj_le (by omega) _).trans le_spb3,
    keyMax_le fun k hk => ?_, keyMax_le fun k hk => ?_, fun p hp => (hE p hp).2.trans le_spb2,
    fun p hp => ?_, fun p _ => (length_subsetOrbit_le_two_pow _ _).trans le_spb5,
    ((length_transBr_le_mul O (transB half xs) xs).trans
      ((Nat.mul_le_mul_right _ hL).trans le_spb1)),
    fun e he => (transBr_gens_le O (mul_self_le_sizeGens N s) (fun p hp => (hE p hp).1) e
      he).2.trans le_spb2,
    fun e _ => (objSize_liftRestr_obj_le O rfl _ _).trans le_spb3, keyMax_le fun k hk => ?_,
    fun p _ => (objSize_liftRestr_obj_le O rfl _ _).trans le_spb3, keyMax_le fun k hk => ?_⟩
  · obtain ⟨p, -, rfl⟩ := List.mem_map.1 hk
    exact hK _ (objSize_vsetObj_le (by omega) _)
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hk
    exact hK _ (hs.objSize_tripleObj_le hp)
  · rw [objSize_tripleRelObj]; exact (hs.objSize_tripleObj_le hp).trans le_spb3
  · obtain ⟨e, -, rfl⟩ := List.mem_map.1 hk
    exact hK _ (objSize_liftRestr_obj_le O rfl _ _)
  · obtain ⟨p, -, rfl⟩ := List.mem_map.1 hk
    exact hK _ (objSize_liftRestr_obj_le O rfl _ _)

/-- **The parameter bound is shaped**: `N + setParamBound N s ≤ costShape c d N s` for `N ≤ s`. -/
theorem setParamBound_le : ∃ c d, ∀ N s : ℕ, N ≤ s → N + setParamBound N s ≤ costShape c d N s :=
  ⟨_, _, fun N s hN => by
    have hM := le_costShape_size (N := N) hN
    have hs : s ≤ costShape 1 1 N s := le_costShape_size le_rfl
    have h3 : 2 ^ (3 * N) ≤ costShape 1 3 N s := le_costShape_two_pow le_rfl
    have h1 : 2 ^ N ≤ costShape 1 1 N s := le_costShape_two_pow (by rw [Nat.one_mul])
    have hL : sizeLen N s * 2 ^ N ≤ costShape (1 * 1 * 1) (1 + 3 + 1) N s :=
      costShape_mul_le (costShape_mul_le hs h3) h1
    have hG := sizeGens_le_costShape hN
    have hS : sizeSerObj N s ≤ costShape 27 3 N s :=
      (sizeSerObj_le_citedExpPolyBound hN).trans (citedExpPolyBound_eq_costShape 3 N s).le
    have hc : 3 ≤ costShape 3 0 N s := le_costShape_const 3 N s
    have hK := costShape_mul_le (costShape_add_le (costShape_add_le
      (costShape_mul_le (costShape_mul_le hM hM) hM) hM) hc) hS
    unfold setParamBound
    exact costShape_add_le hM (costShape_add_le (costShape_add_le (costShape_add_le
      (costShape_add_le hL hG) hS) hK) h1)⟩

/-- **The start bound of CL_Set**: single exponential in the degree, polynomial in the size. -/
theorem cost_set_start (C : MembershipCode O) : ∃ A e, CostStartOK (setTrans C) A e := by
  obtain ⟨A, e, h⟩ := SetCostS.startCost_closed C
  obtain ⟨c, d, hcd⟩ := setParamBound_le
  exact ⟨_, _, fun w N s r hr hN hs => by
    cases r with
    | set M xs D =>
      obtain ⟨hM, -⟩ := hs.set_le
      subst hM
      show SetStartW.startCost C xs ≤ _
      exact (h M _ xs (startParamsLE_of_sizeOK hs)).trans
        (costShape_poly A e (hcd M s hN))
    | point N v D => simp [Req.rank] at hr
    | diag n A D => simp [Req.rank] at hr
    | int N T D => simp [Req.rank] at hr
    | hyper N x D => simp [Req.rank] at hr
    | obj N X D => simp [Req.rank] at hr⟩

end CostSet

end ShortestVectorLIP.WordRAM.SW19W
